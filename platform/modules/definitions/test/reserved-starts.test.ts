/**
 * A start that is stored and not yet sent, at a platform whose deployment cannot send it: the settings of a server, the
 * limits it reads with and the population it asks are none of the version's and none of the request's, so they keep the
 * start and never end it. The engine runs in process, and every start goes through the real gateway.
 */
import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { test } from "node:test";

import { ArtifactPutStatus } from "@bpmn-lean/platform-artifact-store";
import { DiagnosedFailure, FailureDiagnosis, definitionVersionStartPath, messageStartPublicationPath } from "@bpmn-lean/platform-contracts";
import {
  BpmnDefinitionMessageStartGateway,
  BpmnEngineGateway,
  DefinitionCompilationStatus,
  EnginePopulationTrouble,
  gatewayContext,
  messageStartPublicationCommandId,
  messageStartPublicationProcessInstanceId,
  messageStartPublicationWorkflowId,
  populationTrouble,
} from "@bpmn-lean/platform-engine-gateway";
import type { EngineHostRuntime, ProfileRelations } from "@bpmn-lean/platform-engine-gateway";
import { createMemoryEngineHostRuntime } from "@bpmn-lean/platform-engine-gateway/testing";
import {
  ConfirmedProcessInstancePublicationService,
  DefinitionHttpRoutes,
  DefinitionStartService,
  InMemoryConfirmedProcessInstanceRepository,
  MessageStartPublicationHttpRoutes,
  MessageStartPublicationService,
  PostgresqlDefinitionsRecoveryStepKind,
  PostgresqlDirectStartRecoveryStep,
  PostgresqlMessageStartRecoveryStep,
  SqliteMessageStartPublicationRepository,
  UnsentStarts,
} from "@bpmn-lean/platform-definitions";
import type { DefinitionDeploymentService, DefinitionMetadata, DefinitionRepository } from "@bpmn-lean/platform-definitions";

import { recoveryRuntime, rowRuntime, workerPass } from "./support/local-recovery-runtime.ts";

type Host = EngineHostRuntime["host"];
/** How one server is deployed: what it serves, what it reads and which engine it asks. */
type Settings = Readonly<{ host: Host; maxSourceBytes: number; relations: ProfileRelations }>;

const profile = "reserved-starts";
const parserDeadlineMs = 5_000;
const allServed = { timers: true, messages: true, effects: true, userTasks: true, calls: true } as const;

const engine = (): Host => createMemoryEngineHostRuntime({ taskQueue: "reserved-starts", now: () => 1_000 }).host;

/** One stored row of either family, `needsUserTasks` or not, whose server died before it sent the start. */
type Family = Readonly<{
  model: string;
  platform: (definitions: ReadonlyMap<string, Stored>) => Platform;
}>;
type Stored = Readonly<{ definition: DefinitionMetadata; bytes: Uint8Array }>;
type Platform = Readonly<{
  /** Stores a start of the version `processId` as a server with good settings does, which dies before it sends it. */
  reserve: (processId: string, settings: Settings) => Promise<string>;
  /** The start of a local server, which recovers every row and reports what it could not. */
  serverStart: (settings: Settings) => Promise<unknown[]>;
  /** What a local server's round does with one start that it kept. */
  sendReserved: (id: string, settings: Settings) => Promise<void>;
  /** Whether the database takes no change of a stored start, as while another program locks it. */
  lock: (isLocked: boolean) => void;
  /** A local server's round over the starts that its requests kept. */
  round: (settings: Settings) => Promise<void>;
  /** One pass of the shared worker over one row, ending in the kind of step it answers. */
  workerPass: (id: string, settings: Settings, ends: PostgresqlDefinitionsRecoveryStepKind) => Promise<void>;
  state: (id: string) => Promise<string | undefined>;
}>;

const artifacts = (stored: ReadonlyMap<string, Stored>) => ({
  put: async () => ({ status: ArtifactPutStatus.Stored }),
  get: async (sha256: string) => [...stored.values()].find(({ definition }) => definition.source.sha256 === sha256)?.bytes ?? null,
});

const catalog = (stored: ReadonlyMap<string, Stored>): DefinitionRepository => ({
  allocateNext: async () => { throw new Error("deployment is outside this fixture"); },
  listLatest: async () => [],
  decisionFiles: async () => [], decisionsElsewhere: async () => [], listVersions: async () => [],
  get: async ({ processId }) => structuredClone(stored.get(processId)?.definition ?? null),
});

const confirmed = (repository = new InMemoryConfirmedProcessInstanceRepository(), unsent = new UnsentStarts()) => new ConfirmedProcessInstancePublicationService({
  unsent,
  reportFailure: () => undefined,
  repository,
  operate: { recordConfirmedProcessInstance: async () => undefined },
  work: { recordConfirmedProcessInstance: async () => undefined },
});

const gatewayOf = ({ host, maxSourceBytes, relations }: Settings) =>
  new BpmnEngineGateway({ host, maxSourceBytes, parserDeadlineMs, profileRelations: relations });

const crash = "the server died before it sent the start";
const locked = "the database is locked";
const noFailure = { reportFailure: (error: unknown) => { throw error; } };

const direct = {
  model: "user-task-preserved-notation",
  platform: (stored: ReadonlyMap<string, Stored>) => {
    class Rows extends InMemoryConfirmedProcessInstanceRepository {
      dies = false;
      override async reserveDirect(...reservation: Parameters<InMemoryConfirmedProcessInstanceRepository["reserveDirect"]>) {
        const reserved = await super.reserveDirect(...reservation);
        if (this.dies) throw new Error(crash);
        return reserved;
      }
      isLocked = false;
      override async compareAndSetState(...change: Parameters<InMemoryConfirmedProcessInstanceRepository["compareAndSetState"]>) {
        if (this.isLocked) throw new Error(locked);
        return await super.compareAndSetState(...change);
      }
    }
    const rows = new Rows();
    const unsent = new UnsentStarts();
    const service = (settings: Settings, id = "unused") =>
      new DefinitionStartService(gatewayOf(settings), artifacts(stored), catalog(stored), () => id, confirmed(rows, unsent));
    return {
      reserve: async (processId: string, settings: Settings) => {
        const id = `start of ${processId}`;
        rows.dies = true;
        await assert.rejects(service(settings, id).start({ processId, version: 1, startId: "start" }, { initialVariables: [] }), new RegExp(crash, "u"));
        rows.dies = false;
        return id;
      },
      serverStart: async (settings: Settings) => {
        const reported: unknown[] = [];
        await service(settings).reconcileAll({ reportFailure: (error) => { reported.push(error); } });
        return reported;
      },
      sendReserved: async (id: string, settings: Settings) => { await service(settings).sendReserved(id); },
      lock: (isLocked: boolean) => { rows.isLocked = isLocked; },
      round: async (settings: Settings) => { await unsent.sendAll((id) => service(settings).sendReserved(id), noFailure); },
      workerPass: async (id: string, settings: Settings, ends: PostgresqlDefinitionsRecoveryStepKind) => {
        const runtime = recoveryRuntime(rows);
        await workerPass(new PostgresqlDirectStartRecoveryStep({ runtime, host: service(settings).directStartRecoveryHost() }), runtime, id, ends);
      },
      state: async (id: string) => (await rows.get(id))?.state,
      /** What a caller is answered to the same request made again. */
      asked: async (processId: string, settings: Settings, body = '{"initialVariables":[]}') => {
        const reported: unknown[] = [];
        const routes = new DefinitionHttpRoutes({} as DefinitionDeploymentService, service(settings, `start of ${processId}`),
          { maxSourceBytes: 1_000, reportInternalFailure: ({ error }) => { reported.push(error); } });
        const answer = await routes.handle(new Request(`http://test${definitionVersionStartPath(processId, 1, "start")}`,
          { method: "PUT", headers: { "content-type": "application/json" }, body })) ?? assert.fail("no route");
        return { status: answer.status, retryAfter: answer.headers.get("retry-after"), body: await answer.json() as unknown, reported };
      },
    };
  },
} satisfies Family;

const message = {
  model: "message-start-event",
  platform: (stored: ReadonlyMap<string, Stored>) => {
    class Rows extends SqliteMessageStartPublicationRepository {
      dies = false;
      override async reserve(...reservation: Parameters<SqliteMessageStartPublicationRepository["reserve"]>) {
        const reserved = await super.reserve(...reservation);
        if (this.dies) throw new Error(crash);
        return reserved;
      }
      isLocked = false;
      override async compareAndSet(...change: Parameters<SqliteMessageStartPublicationRepository["compareAndSet"]>) {
        if (this.isLocked) throw new Error(locked);
        return await super.compareAndSet(...change);
      }
    }
    const rows = new Rows(":memory:");
    const unsent = new UnsentStarts();
    const reader = ({ host, maxSourceBytes, relations }: Settings) => ({
      artifacts: artifacts(stored),
      definitions: catalog(stored),
      host: new BpmnDefinitionMessageStartGateway(gatewayContext({ maxSourceBytes, parserDeadlineMs }, host, relations)),
      identities: {
        processInstanceId: messageStartPublicationProcessInstanceId,
        commandId: messageStartPublicationCommandId,
        workflowId: (id: string) => messageStartPublicationWorkflowId("reserved-starts", id),
      },
      locators: { canonicalLocator: (id: string) => `locator:${id}` },
    });
    const service = (settings: Settings) =>
      new MessageStartPublicationService({ reportFailure: () => undefined, ...reader(settings), publications: rows, confirmedInstances: confirmed(), unsent });
    return {
      reserve: async (processId: string, settings: Settings) => {
        const id = `publication-to-${processId}`;
        const messageStart = stored.get(processId)?.definition.startCapabilities.messageStarts[0];
        assert.ok(messageStart !== undefined);
        rows.dies = true;
        await assert.rejects(service(settings).put(id, { definition: { processId, version: 1 }, messageStart, businessKey: "4711" }), new RegExp(crash, "u"));
        rows.dies = false;
        return id;
      },
      serverStart: async (settings: Settings) => {
        const reported: unknown[] = [];
        await service(settings).reconcileAll({ reportFailure: (error) => { reported.push(error); } });
        return reported;
      },
      sendReserved: async (id: string, settings: Settings) => { await service(settings).sendReserved(id); },
      lock: (isLocked: boolean) => { rows.isLocked = isLocked; },
      round: async (settings: Settings) => { await unsent.sendAll((id) => service(settings).sendReserved(id), noFailure); },
      workerPass: async (id: string, settings: Settings, ends: PostgresqlDefinitionsRecoveryStepKind) => {
        const runtime = rowRuntime(rows, id);
        await workerPass(new PostgresqlMessageStartRecoveryStep({ ...reader(settings), runtime }), runtime, id, ends);
      },
      state: async (id: string) => (await rows.get(id))?.state,
      /** What the first request of a publication to `processId` is answered, or any repeat of it. */
      put: async (processId: string, settings: Settings) => {
        const messageStart = stored.get(processId)?.definition.startCapabilities.messageStarts[0];
        const routes = new MessageStartPublicationHttpRoutes(service(settings), () => undefined);
        const answer = await routes.handle(new Request(`http://test${messageStartPublicationPath(`publication-to-${processId}`)}`, {
          method: "PUT", headers: { "content-type": "application/json" }, body: JSON.stringify({ definition: { processId, version: 1 }, messageStart, businessKey: "4711" }),
        })) ?? assert.fail("no route");
        return { status: answer.status, body: await answer.json() as unknown };
      },
      /** What a caller reads of the publication, and is answered to the same request made again. */
      asked: async (id: string, settings: Settings) => {
        const { definition, messageStart } = await rows.get(id) ?? assert.fail("no such row");
        const request = { definition: { processId: definition.processId, version: definition.version }, messageStart, businessKey: "4711" };
        const reported: unknown[] = [];
        const routes = new MessageStartPublicationHttpRoutes(service(settings), ({ error }) => { reported.push(error); });
        const ask = async (init: RequestInit) => {
          const answer = await routes.handle(new Request(`http://test${messageStartPublicationPath(id)}`, init)) ?? assert.fail("no route");
          return { status: answer.status, retryAfter: answer.headers.get("retry-after"), body: await answer.json() as unknown };
        };
        const answers = [await ask({ method: "GET" }), await ask({ method: "PUT", headers: { "content-type": "application/json" }, body: JSON.stringify(request) })];
        return { answers, reported: reported.map((error) => error instanceof DiagnosedFailure ? error.diagnosis : populationTrouble(error)) };
      },
    };
  },
} satisfies Family;

/** The settings the rows were stored under, and two deployed versions, the first of which needs User Tasks. */
async function deployed(model: string) {
  const good: Settings = { host: engine(), maxSourceBytes: 1_048_576, relations: (id) => id === profile ? [] : null };
  const source = await readFile(new URL(`../../../../scenarios/${model}/process.bpmn`, import.meta.url), "utf8");
  const stored = new Map<string, Stored>();
  const deploy = async (text: string): Promise<string> => {
    const bytes = new TextEncoder().encode(text);
    const gateway = gatewayOf(good);
    const compiled = await gateway.compileDefinition({ bytes, resources: [], sourceId: "source", expectedSha256: undefined, semanticProfile: profile });
    if (compiled.status !== DefinitionCompilationStatus.Accepted) throw new Error(JSON.stringify(compiled.diagnostics));
    const { processId } = compiled.definition;
    stored.set(processId, { bytes, definition: {
      processId, version: 1, source: compiled.source, semanticProfile: profile, startCapabilities: compiled.startCapabilities, sourceOverlay: null,
    } });
    const registered = await gateway.registerDefinitionVersion({ bytes, resources: [], sourceId: "source", expectedSha256: compiled.source.sha256,
      semanticProfile: profile, expectedProcessId: processId, version: 1 });
    assert.equal(registered.status, "registered");
    return processId;
  };
  const processId = /<(?:\w+:)?process [^>]*\bid="([^"]+)"/u.exec(source)?.[1] ?? assert.fail("the model names no Process");
  const needing = await deploy(source);
  const free = await deploy(source.replaceAll(processId, `${processId}_Free`).replaceAll("userTask", "task"));
  return { good, stored, needing, free };
}

const { Complete, Undecided } = PostgresqlDefinitionsRecoveryStepKind;
const sent: ReadonlyArray<string | undefined> = ["confirmed", "accepted"];

/** What of a deployment, and of nothing else, keeps a stored start from being sent. */
const causes: ReadonlyArray<readonly [string, (good: Settings) => Settings]> = [
  ["serves none of what the version needs", (good) =>
    ({ ...good, host: { ...good.host, served: { timers: false, messages: false, effects: false, userTasks: false, calls: false } } })],
  ["reads only smaller sources", (good) => ({ ...good, maxSourceBytes: 10 })],
  ["asks an engine that holds no registration", (good) => ({ ...good, host: engine() })],
];

for (const [family, { model, platform }] of [["a direct start", direct], ["a Message start", message]] as const) {
  for (const [cause, changed] of causes) {
    test(`${family} reserved at a local server that ${cause} stays reserved, is told once per server start, and starts under good settings`, async () => {
      const { good, stored, needing } = await deployed(model);
      const { reserve, serverStart, state } = platform(stored);
      const id = await reserve(needing, good);
      for (const start of ["first", "second"]) {
        const reported = await serverStart(changed(good));
        assert.equal(await state(id), "reserved");
        assert.deepEqual(reported.map((error) => error instanceof DiagnosedFailure && error.diagnosis), [FailureDiagnosis.EngineStartUndecided], start);
      }
      assert.deepEqual(await serverStart(good), []);
      assert.ok(sent.includes(await state(id)));
    });

    test(`${family} reserved at a shared platform whose worker ${cause} stays reserved, waits longer each time, and starts under good settings`, async () => {
      const { good, stored, needing } = await deployed(model);
      const { reserve, workerPass, state } = platform(stored);
      const id = await reserve(needing, good);
      await workerPass(id, changed(good), Undecided);
      assert.equal(await state(id), "reserved");
      await workerPass(id, good, Complete);
      assert.ok(sent.includes(await state(id)));
    });
  }

  test(`${family} that stays reserved holds up no other one`, async () => {
    const { good, stored, needing, free } = await deployed(model);
    const { reserve, serverStart, state } = platform(stored);
    const [kept, other] = [await reserve(needing, good), await reserve(free, good)];
    const noUserTasks = { ...good, host: { ...good.host, served: { ...allServed, userTasks: false } } };

    assert.equal((await serverStart(noUserTasks)).length, 1);
    assert.equal(await state(kept), "reserved");
    assert.ok(sent.includes(await state(other)));
    assert.deepEqual(await serverStart(good), []);
    assert.ok(sent.includes(await state(kept)));
  });

  for (const recovery of ["local", "shared"] as const) {
    test(`${family} of a version that now compiles to another program ends for good in ${recovery} recovery`, async () => {
      const { good, stored, needing } = await deployed(model);
      const { reserve, serverStart, workerPass, state } = platform(stored);
      const id = await reserve(needing, good);
      const changed: Settings = { ...good, relations: () => ["CIB-OP-0016"] };
      if (recovery === "local") assert.equal((await serverStart(changed)).length, 1);
      else await workerPass(id, changed, Complete);
      assert.equal(await state(id), "integrityFailure");
    });
  }
}

const keptBack = /"operatorNeeded".*stored and was not sent.*tell whoever runs the platform.*sends (?:it|the start) by itself.*second instance/u;
const without = (good: Settings): Settings => ({ ...good, host: createMemoryEngineHostRuntime({ taskQueue: "reserved-starts", now: () => 1_000, created: false }).host });

test("a request for a publication that stays reserved is told, as often as it asks, that it is kept back until somebody acts", async () => {
  const { good, stored, needing } = await deployed(message.model);
  const { reserve, asked } = message.platform(stored);
  const id = await reserve(needing, good);
  for (const [changed, diagnosis] of [...causes.map(([, change]) => [change, FailureDiagnosis.EngineStartUndecided] as const), [without, EnginePopulationTrouble.Gone] as const]) {
    const { answers, reported } = await asked(id, changed(good));
    for (const { status, retryAfter, body } of answers) {
      assert.deepEqual([status, retryAfter], [503, null]);
      assert.match(JSON.stringify(body), keptBack);
    }
    assert.deepEqual(reported, [diagnosis, diagnosis]);
  }
  assert.deepEqual((await asked(id, good)).answers.map(({ status, body }) => [status, (body as Readonly<{ status: string }>).status]), [[200, "accepted"], [200, "accepted"]]);
});

test("a direct start that was stored and never sent asks for no repeat after a pause while only an operator can end what keeps it back, and is sent after that", async () => {
  const { good, stored, needing } = await deployed(direct.model);
  const { asked, reserve, state } = direct.platform(stored);
  const id = await reserve(needing, good);
  for (const changed of [without, ...causes.map(([, change]) => change)]) {
    const answer = await asked(needing, changed(good));
    assert.deepEqual([answer.status, answer.retryAfter, answer.reported], [503, null, []]);
    assert.match(JSON.stringify(answer.body), keptBack);
    assert.equal(await state(id), "reserved");
  }
  assert.match(JSON.stringify((await asked(needing, without(good))).body), /no population/u);
  assert.deepEqual([(await asked(needing, good)).status, await state(id)], [201, "confirmed"]);
});

/** Both families as a caller meets them: one request, made as often as wanted, of which each answer tells what became of its start. */
const callers = [
  ["a direct start", direct.model, (stored: ReadonlyMap<string, Stored>) => {
    const { asked, ...rest } = direct.platform(stored);
    return { ...rest, ask: asked, isStarted: ({ status, body }: Answered) => (status === 200 || status === 201) && (body as Readonly<{ status: string }>).status === "started" };
  }],
  ["a Message start", message.model, (stored: ReadonlyMap<string, Stored>) => {
    const { put, ...rest } = message.platform(stored);
    return { ...rest, ask: put, isStarted: ({ status, body }: Answered) => (status === 200 || status === 201) && (body as Readonly<{ status: string }>).status === "accepted" };
  }],
] as const;
type Answered = Readonly<{ status: number; body: unknown }>;

/** The population gone while the chains it began stay, as after somebody ended it. */
const gone = (good: Settings): Settings => ({ ...good, host: { ...good.host, population: without(good).host.population } });

/** The same, where the first question waits until `lose` is called; `asked` ends as soon as it waits. */
function losing(good: Settings) {
  const { waiting, asked, release } = held(gone(good).host.population, () => true);
  return { settings: { ...good, host: { ...good.host, population: waiting } }, asked, lose: release };
}

/** `target` whose calls named by `isHeld` wait until `release` is called; `asked` ends as soon as one waits. */
function held<Target extends object>(target: Target, isHeld: (name: string) => boolean) {
  const { promise: asked, resolve: reached } = Promise.withResolvers<void>();
  const { promise: released, resolve: release } = Promise.withResolvers<void>();
  const waiting = new Proxy(target, { get: (of, name) => {
    const value: unknown = Reflect.get(of, name);
    if (typeof value !== "function") return value;
    return !isHeld(String(name)) ? value.bind(of) as unknown : async (...given: unknown[]): Promise<unknown> => {
      reached();
      await released;
      return await Reflect.apply(value, of, given) as unknown;
    };
  } });
  return { waiting, asked, release };
}

const firstRequestOnly = /"operatorNeeded".*This request stored and started nothing\. An earlier one with the same ID may have/u;

for (const [family, model, caller] of callers) {
  test(`${family} whose request loses the population while another request of it goes through is told as started, and not as nothing`, async () => {
    const { good, stored, needing } = await deployed(model);
    const { ask, isStarted } = caller(stored);
    const { settings, asked, lose } = losing(good);
    const first = ask(needing, settings);
    await asked;
    assert.ok(isStarted(await ask(needing, good)));
    lose();
    const answer = await first;
    assert.ok(isStarted(answer), JSON.stringify(answer));
  });

  test(`${family} that another request sends while this one asks for its registration is told as started, and not as unsent`, async () => {
    const { good, stored, needing } = await deployed(model);
    const { ask, reserve, isStarted } = caller(stored);
    await reserve(needing, good);
    const { settings, asked, lose } = losing(good);
    const first = ask(needing, settings);
    await asked;
    assert.ok(isStarted(await ask(needing, good)));
    lose();
    const answer = await first;
    assert.ok(isStarted(answer), JSON.stringify(answer));
  });

  test(`${family} that a request is sending is left alone by the server's round, which sends one that nobody has sent`, async () => {
    const { good, stored, needing, free } = await deployed(model);
    const { ask, reserve, sendReserved, state, isStarted } = caller(stored);
    const [id, unsent] = [await reserve(needing, good), await reserve(free, good)];
    const { waiting, asked, release } = held(good.host.processes, (name) => name === "start");
    const sending = { ...good, host: { ...good.host, processes: waiting } };
    const answer = ask(needing, sending);
    await asked;
    await sendReserved(id, sending);
    assert.equal(await state(id), "starting");
    release();
    assert.ok(isStarted(await answer));
    await sendReserved(unsent, good);
    assert.ok(sent.includes(await state(unsent)));
  });

  for (const asker of ["a request", "a server's start"] as const) {
    test(`${family} that ${asker} could not mark as being sent goes out with a later round`, async () => {
      const { good, stored, needing } = await deployed(model);
      const { ask, reserve, serverStart, state, lock, round, isStarted } = caller(stored);
      const id = await reserve(needing, good);
      lock(true);
      if (asker === "a request") assert.ok(!isStarted(await ask(needing, good)));
      else assert.equal((await serverStart(good)).length, 1);
      assert.equal(await state(id), "reserved");
      lock(false);
      await round(good);
      assert.ok(sent.includes(await state(id)));
    });
  }

  test(`${family} that a restored database lacks is told, without the population, as one an earlier request may have made`, async () => {
    const { good, stored, needing } = await deployed(model);
    assert.ok(caller(stored).isStarted(await caller(stored).ask(needing, good)));
    const restored = caller(stored);
    const { status, body } = await restored.ask(needing, gone(good));
    assert.equal(status, 503);
    assert.match(JSON.stringify(body), firstRequestOnly);
    assert.doesNotMatch(JSON.stringify(body), /[Nn]othing was stored/u);
    assert.ok(restored.isStarted(await restored.ask(needing, good)), "the same request finds the instance");
  });

  test(`${family} that nobody stored and the engine does not hold is told as one that neither knows`, async () => {
    const { good, stored, needing } = await deployed(model);
    const { status, body } = await caller(stored).ask(needing, gone(good));
    assert.equal(status, 503);
    assert.match(JSON.stringify(body), /"operatorNeeded".*neither the platform nor the engine knows a start with this ID\. Use the same ID.*no population/u);
  });
}

test("a direct start of other values than the stored one is told without the population that only its own request did nothing", async () => {
  const { good, stored, needing } = await deployed(direct.model);
  const { asked, reserve } = direct.platform(stored);
  await reserve(needing, good);
  const { status, body } = await asked(needing, gone(good), '{"initialVariables":[],"businessKey":"4711"}');
  assert.equal(status, 503);
  assert.match(JSON.stringify(body), firstRequestOnly);
});
