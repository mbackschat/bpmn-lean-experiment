/**
 * What may end a stored Message Start publication. Run against every publication store, through the service every request
 * and the local start use and through the recovery that store runs on its own, so both judge one row alike.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

import {
  ConfirmedProcessInstancePublicationService,
  DefinitionsRecoveryFamily,
  InMemoryConfirmedProcessInstanceRepository,
  KeptBackStart,
  MessageStartPublicationConflictError,
  MessageStartPublicationIntegrityError,
  MessageStartPublicationService,
  MessageStartPublicationState,
  PostgresqlDefinitionsRecoveryIntermediateResult,
  PostgresqlDefinitionsRecoveryStepKind,
  PostgresqlMessageStartRecoveryStep,
  StartKeptBackError,
  encodeDefinitionsRecoveryCandidateKey,
} from "@bpmn-lean/platform-definitions";
import type {
  DefinitionMetadata,
  DefinitionRepository,
  ExactArtifactStore,
  MessageStartPublicationDescriptionResult,
  MessageStartPublicationHost,
  MessageStartPublicationHostStartResult,
  MessageStartPublicationIdentityPolicy,
  MessageStartPublicationRepository,
  NewMessageStartPublicationRecord,
} from "@bpmn-lean/platform-definitions";
import { judgedIn } from "./judged-row.ts";

export type MessageStartRowReader = Readonly<{
  definitions: Pick<DefinitionRepository, "decisionFiles" | "get">;
  host: MessageStartPublicationHost;
  identities: MessageStartPublicationIdentityPolicy;
}>;

/** One publication store holding the deployed version `definition`, whose `recover` takes one row a step on its own. */
export type MessageStartRowStore = Readonly<{
  definition: DefinitionMetadata;
  definitions: DefinitionRepository;
  artifacts: ExactArtifactStore;
  publications: MessageStartPublicationRepository;
  recover: (publicationId: string, reader: MessageStartRowReader, service: MessageStartPublicationService) => Promise<void>;
  close: () => Promise<void>;
}>;

/** One pass of the shared recovery worker over the row, its writes applied under its lease. */
export async function recoverThroughWorker(
  runtime: PostgresqlRuntime,
  artifacts: ExactArtifactStore,
  id: string,
  reader: MessageStartRowReader,
): Promise<void> {
  const recovery = new PostgresqlMessageStartRecoveryStep({
    runtime, artifacts, ...reader, locators: { canonicalLocator: (instance) => `locator:${instance}` },
  });
  let step = await recovery.prepare(
    encodeDefinitionsRecoveryCandidateKey({ family: DefinitionsRecoveryFamily.MessageStart, publicationId: id }));
  if (step.kind === PostgresqlDefinitionsRecoveryStepKind.Intermediate) {
    const { applyWhileOwned } = step;
    const fenced = await runtime.transaction(async (session) => await applyWhileOwned(session));
    if (fenced === PostgresqlDefinitionsRecoveryIntermediateResult.LeaseLost) return;
    step = await step.continue();
  }
  if ("apply" in step) {
    const { apply } = step;
    await runtime.transaction(async (session) => await apply(session));
  }
}

const { Reserved, Starting, Accepted, Indeterminate, IntegrityFailure, AddressTaken } = MessageStartPublicationState;
const publicationId = "publication";

const identities: MessageStartPublicationIdentityPolicy = {
  processInstanceId: (id) => `instance:${id}`,
  commandId: (id) => `command:${id}`,
  workflowId: (id) => `workflow:${id}`,
};

/** An engine whose every answer a test sets, counting what it is asked. */
class ScriptedHost implements MessageStartPublicationHost {
  readonly calls: string[] = [];
  digest = "1";
  description: MessageStartPublicationDescriptionResult["status"] = "matching";
  answers: { -readonly [Call in keyof MessageStartPublicationHost]?: MessageStartPublicationHost[Call] } & {
    start?: () => Promise<MessageStartPublicationHostStartResult>;
  } = {};

  prepare: MessageStartPublicationHost["prepare"] = async (request) => {
    this.calls.push("prepare");
    return await this.answers.prepare?.(request) ??
      { status: "admitted", intent: { protocol: "message-start-v1", intentSha256: this.digest.repeat(64) } };
  };

  ready: MessageStartPublicationHost["ready"] = async (request) => {
    this.calls.push("ready");
    const answer = await this.answers.ready?.(request);
    if (answer !== undefined) return answer;
    if (request.expectedIntent.intentSha256 !== this.digest.repeat(64)) return refusedStart("integrityFailure", "drift");
    return {
      status: "ready",
      send: async () => {
        this.calls.push("start");
        return await this.answers.start?.() ?? { status: "started" };
      },
    };
  };

  describe: MessageStartPublicationHost["describe"] = async (request) => {
    this.calls.push("describe");
    return await this.answers.describe?.(request) ?? { status: this.description };
  };
}

/** A process whose catalog holds the definition under every number. */
function anyVersion({ reader, store }: Fixture): MessageStartRowReader {
  return reader({ definitions: { decisionFiles: async () => [], get: async ({ version }) => ({ ...store.definition, version }) } });
}

function refusedStart(
  status: "undecided" | "rejected" | "integrityFailure",
  code: string,
): Awaited<ReturnType<MessageStartPublicationHost["ready"]>> {
  return { status, failure: { code, evidence: "the engine made no start ready" } };
}

type Fixture = Readonly<{
  store: MessageStartRowStore;
  host: ScriptedHost;
  /** A platform process over the store; its reads and identities may differ from the first one's. */
  reader: (changed?: Partial<MessageStartRowReader>) => MessageStartRowReader;
  put: (reader?: MessageStartRowReader, version?: number) => ReturnType<MessageStartPublicationService["put"]>;
  get: (reader?: MessageStartRowReader) => Promise<Awaited<ReturnType<MessageStartPublicationService["get"]>>>;
  recover: (reader?: MessageStartRowReader) => Promise<void>;
  state: () => Promise<MessageStartPublicationState | undefined>;
  /** Stores the publication and leaves it in `state`, sent at most once. */
  leaveIn: (state: MessageStartPublicationState, stored?: Partial<NewMessageStartPublicationRecord>) => Promise<void>;
  /** Another process moves the row along `states`. */
  move: (...states: MessageStartPublicationState[]) => Promise<void>;
}>;

export function registerMessageStartSentRowsContract(name: string, open: () => Promise<MessageStartRowStore>): void {
  const scenario = (title: string, run: (fixture: Fixture) => Promise<void>) => {
    test(`${name}: ${title}`, async () => {
      const store = await open();
      try {
        await run(fixtureOver(store));
      } finally {
        await store.close();
      }
    });
  };

  const readings: ReadonlyArray<readonly [string, (fixture: Fixture) => MessageStartRowReader]> = [
    ["the catalog cannot be read", ({ reader }) => reader({ definitions: { decisionFiles: async () => [], get: async () => { throw new Error("temporary read failure"); } } })],
    ["the catalog no longer holds the version", ({ reader }) => reader({ definitions: { decisionFiles: async () => [], get: async () => null } })],
    ["the engine compiles the version differently", ({ reader, host }) => { host.digest = "2"; return reader(); }],
    ["the engine refuses the version", ({ reader, host }) => {
      host.answers.prepare = async () => ({ status: "rejected", evidence: "the compiler changed" });
      host.answers.ready = async () => refusedStart("rejected", "the compiler changed");
      return reader();
    }],
  ];
  for (const [reading, read] of readings) {
    scenario(`an accepted start keeps its receipt when ${reading}`, async (fixture) => {
      await fixture.leaveIn(Accepted);
      const reader = read(fixture);
      fixture.host.calls.length = 0;
      assert.equal((await fixture.get(reader))?.instance?.processInstanceId, `instance:${publicationId}`);
      await fixture.put(reader);
      await fixture.recover(reader);
      assert.equal(await fixture.state(), Accepted);
      assert.deepEqual(fixture.host.calls, [], "an accepted row asks the engine nothing");
    });

    for (const state of [Starting, Indeterminate] as const) {
      scenario(`a start left ${state} is accepted or stays open, never ended, when ${reading}`, async (fixture) => {
        await fixture.leaveIn(state);
        const reader = read(fixture);
        fixture.host.calls.length = 0;
        fixture.host.description = "pending";
        for (const step of [fixture.get, fixture.put, fixture.recover]) await step(reader).catch(() => undefined);
        assert.equal(await fixture.state(), state);
        assert.ok(!fixture.host.calls.includes("start"));
        fixture.host.description = "matching";
        await fixture.get(fixture.reader());
        assert.equal(await fixture.state(), Accepted);
      });
    }
  }

  for (const [step, judge] of [["a request", "put"], ["recovery", "recover"]] as const) {
    scenario(`${step} that sends a start whose address another one holds ends it as that, and the holder takes its place`, async (fixture) => {
      const { definitions, definition } = fixture.store;
      const { version: heldVersion } = await definitions.allocateNext(definition, null, []);
      await fixture.leaveIn(Reserved);
      fixture.host.answers.start = async () => ({ status: "addressTaken" });
      fixture.host.description = "divergent";
      const sent = fixture[judge]();
      await (judge === "put" ? assert.rejects(sent, MessageStartPublicationConflictError) : sent.catch(() => undefined));
      assert.equal(await fixture.state(), AddressTaken);
      assert.equal(await fixture.get(), null);
      fixture.host.calls.length = 0;
      await fixture.recover();
      fixture.host.description = "matching";
      const held = await fixture.put(anyVersion(fixture), heldVersion) as Readonly<{ created: boolean; publication: Readonly<{ definition: Readonly<{ version: number }> }> }>;
      assert.deepEqual([held.created, held.publication.definition.version, await fixture.state()], [false, heldVersion, Accepted]);
      await assert.rejects(fixture.put(), MessageStartPublicationConflictError);
      assert.deepEqual(fixture.host.calls, ["prepare", "describe"]);
    });
  }

  scenario("no start is sent to an address that was seen with another one, also after the engine forgot that one", async (fixture) => {
    await fixture.leaveIn(AddressTaken);
    fixture.host.calls.length = 0;
    fixture.host.description = "missing";
    for (const version of [0, 1]) {
      await assert.rejects(fixture.put(anyVersion(fixture), fixture.store.definition.version + version), { name: "MessageStartPublicationConflictError", held: "gone" });
    }
    fixture.host.description = "unavailable";
    await assert.rejects(fixture.put(), { name: "MessageStartPublicationDeliveryUnavailableError" });
    assert.deepEqual([await fixture.state(), fixture.host.calls.includes("start")], [AddressTaken, false]);
  });

  scenario("a failed row says what the engine tells of its address, and conflicts only then", async (fixture) => {
    await fixture.leaveIn(IntegrityFailure);
    fixture.host.description = "missing";
    const { publication } = await fixture.put();
    assert.ok(publication.status === "refused" && publication.refusal === null, "nothing was started, and nobody can tell why any more");
    assert.equal(await fixture.state(), IntegrityFailure);
    fixture.host.description = "divergent";
    await assert.rejects(fixture.put(), MessageStartPublicationConflictError);
    assert.equal(await fixture.state(), AddressTaken);
  });

  for (const late of ["notCommitted", "divergent", "missing"] as const) {
    scenario(`a late ${late} description does not end the start another process saw accepted`, async (fixture) => {
      await fixture.leaveIn(Starting);
      fixture.host.answers.describe = async () => {
        if (await fixture.state() === Starting) await fixture.move(Starting, Accepted);
        return { status: late };
      };
      assert.equal((await fixture.get())?.status, "accepted");
      assert.equal(await fixture.state(), Accepted);
    });

    scenario(`recovery's late ${late} description does not end the start another process saw accepted`, async (fixture) => {
      await fixture.leaveIn(Starting);
      fixture.host.answers.describe = async () => {
        if (await fixture.state() === Starting) await fixture.move(Starting, Accepted);
        return { status: late };
      };
      await fixture.recover();
      assert.equal(await fixture.state(), Accepted);
    });
  }

  scenario("a negative description is asked again once the row it judged moved", async (fixture) => {
    await fixture.leaveIn(Starting);
    let first = true;
    fixture.host.answers.describe = async () => {
      if (!first) return { status: "matching" };
      first = false;
      await fixture.move(Starting, Indeterminate);
      return { status: "notCommitted" };
    };
    assert.equal((await fixture.get())?.status, "accepted");
  });

  const refusals: ReadonlyArray<readonly [string, (host: ScriptedHost, first: () => Promise<void>) => void]> = [
    ["a refused start", (host, first) => {
      host.answers.ready = async () => { await first(); return refusedStart("rejected", "refused"); };
    }],
    ["another prepared start", (host, first) => {
      host.answers.ready = async () => { await first(); return refusedStart("integrityFailure", "drift"); };
    }],
  ];
  for (const [refusal, answer] of refusals) {
    scenario(`${refusal} ends a reserved row, and not one sent meanwhile`, async (fixture) => {
      await fixture.leaveIn(Reserved);
      answer(fixture.host, async () => {
        if (await fixture.state() === Reserved) await fixture.move(Reserved, Starting, Accepted);
      });
      assert.equal((await fixture.get())?.status, "accepted");
      await fixture.recover();
      assert.equal(await fixture.state(), Accepted);
    });

    scenario(`${refusal} ends a row nobody sent`, async (fixture) => {
      await fixture.leaveIn(Reserved);
      answer(fixture.host, async () => undefined);
      await assert.rejects(fixture.get(), MessageStartPublicationIntegrityError);
      assert.equal(await fixture.state(), IntegrityFailure);
      assert.ok(!fixture.host.calls.includes("start"));
    });
  }

  scenario("a fresh publication that loses its reservation to an accepted one answers with that receipt", async (fixture) => {
    const { publications } = fixture.store;
    let raced = false;
    fixture.host.answers.prepare = async () => {
      if (raced) return { status: "admitted", intent: { protocol: "message-start-v1", intentSha256: "2".repeat(64) } };
      raced = true;
      fixture.host.digest = "2";
      await fixture.put();
      fixture.host.digest = "1";
      return { status: "admitted", intent: { protocol: "message-start-v1", intentSha256: "1".repeat(64) } };
    };
    const lost = await fixture.put() as Awaited<ReturnType<MessageStartPublicationService["put"]>>;
    assert.equal(lost.created, false);
    assert.equal(lost.publication.status, "accepted");
    assert.equal((await publications.get(publicationId))?.intent.intentSha256, "2".repeat(64));
    assert.equal(fixture.host.calls.filter((call) => call === "start").length, 1);
  });

  scenario("a start the engine refuses to build after the row was taken ends the row, unlike a later preparation", async (fixture) => {
    await fixture.leaveIn(Reserved);
    fixture.host.answers.start = async () => ({ status: "integrityFailure", evidence: "the constructor drifted" });
    await assert.rejects(fixture.get(), MessageStartPublicationIntegrityError);
    assert.equal(await fixture.state(), IntegrityFailure);
  });

  for (const [step, judge] of [["a request", "get"], ["recovery", "recover"]] as const) {
    for (const status of ["rejected", "integrityFailure"] as const) {
      scenario(`the ${status} answer to the one dispatch of ${step} ends a row a reader left indeterminate meanwhile`, async (fixture) => {
        await fixture.leaveIn(Reserved);
        fixture.host.description = "missing";
        fixture.host.answers.start = async () => {
          assert.equal((await fixture.get())?.status, "indeterminate");
          return { status, evidence: "refused" };
        };
        await fixture[judge]().catch((error: unknown) => assert.ok(error instanceof MessageStartPublicationIntegrityError));
        assert.equal(await fixture.state(), IntegrityFailure);
      });
    }

    scenario(`the one dispatch of ${step} that started accepts a row a reader left indeterminate meanwhile, asking nothing more`, async (fixture) => {
      await fixture.leaveIn(Reserved);
      fixture.host.description = "missing";
      fixture.host.answers.start = async () => {
        assert.equal((await fixture.get())?.status, "indeterminate");
        return { status: "started" };
      };
      await fixture[judge]();
      assert.equal(await fixture.state(), Accepted);
      assert.equal(fixture.host.calls.filter((call) => call === "describe").length, 1, "only the reader asked");
    });

    scenario(`a refused dispatch of ${step} does not end a row another process saw accepted`, async (fixture) => {
      await fixture.leaveIn(Reserved);
      fixture.host.answers.start = async () => {
        await fixture.move(Starting, Indeterminate, Accepted);
        return { status: "rejected", evidence: "refused" };
      };
      await fixture[judge]();
      assert.equal(await fixture.state(), Accepted);
    });
  }

  scenario("a reserved row the engine leaves undecided is answered as kept back and waits until the engine decides", async (fixture) => {
    await fixture.leaveIn(Reserved);
    fixture.host.answers.ready = async () => refusedStart("undecided", "definition-not-deployed");
    const isKeptBack = (error: unknown): boolean => error instanceof StartKeptBackError && error.start === KeptBackStart.Unsent;
    await assert.rejects(async () => await fixture.get(), isKeptBack);
    await assert.rejects(async () => await fixture.put(), isKeptBack);
    await fixture.recover().catch(() => undefined);
    assert.equal(await fixture.state(), Reserved);
    assert.ok(!fixture.host.calls.includes("start"));
    delete fixture.host.answers.ready;
    await fixture.recover();
    assert.equal(await fixture.state(), Accepted);
    assert.equal(fixture.host.calls.filter((call) => call === "start").length, 1);
  });

  for (const state of [Starting, Indeterminate, Accepted] as const) {
    for (const [step, judge] of [["a request", "get"], ["recovery", "recover"]] as const) {
      scenario(`${step} ends a row left ${state} whose stored command identity is not its publication's`, async (fixture) => {
        await fixture.leaveIn(state);
        const reader = fixture.reader({ identities: { ...identities, commandId: (id) => `other:${id}` } });
        await fixture[judge](reader).catch(() => undefined);
        assert.equal(await fixture.state(), IntegrityFailure);
      });

      scenario(`${step} refuses, and leaves ${state}, a row addressed in another population`, async (fixture) => {
        await fixture.leaveIn(state);
        const reader = fixture.reader({ identities: { ...identities, workflowId: (id) => `elsewhere:${id}` } });
        fixture.host.calls.length = 0;
        fixture.host.description = "divergent";
        await fixture[judge](reader).catch(() => undefined);
        assert.equal(await fixture.state(), state);
        assert.deepEqual(fixture.host.calls, []);
      });
    }
  }

  for (const state of [Reserved, Starting, Indeterminate, Accepted] as const) {
    scenario(`a request for a row left ${state} that contradicts itself ends it, whatever it asks for`, async (fixture) => {
      const { definition } = fixture.store;
      const [published] = definition.startCapabilities.messageStarts;
      assert(published !== undefined);
      await fixture.leaveIn(state, { messageStart: { ...published, startEventId: "Unpublished" } });
      await assert.rejects(fixture.put(), MessageStartPublicationIntegrityError);
      assert.equal(await fixture.state(), IntegrityFailure);
    });

    scenario(`another request for a valid row left ${state} conflicts and changes nothing`, async (fixture) => {
      await fixture.leaveIn(state);
      fixture.host.description = "missing";
      await assert.rejects(fixture.put(anyVersion(fixture), fixture.store.definition.version + 1), MessageStartPublicationConflictError);
      assert.equal(await fixture.state(), state);
      // Only a start that is not accepted may have been stored in the place of the one the engine holds.
      assert.deepEqual(fixture.host.calls, state === Accepted ? [] : ["prepare", "describe"]);
    });
  }

  for (const [step, judge] of [["a request", "get"], ["recovery", "recover"]] as const) {
    scenario(`${step} ends an open row whose stored definition is not the catalog's`, async (fixture) => {
      await fixture.leaveIn(Starting);
      const { definition } = fixture.store;
      const reader = fixture.reader({
        definitions: { decisionFiles: async () => [], get: async () => ({ ...definition, source: { ...definition.source, sha256: "e".repeat(64) } }) },
      });
      await fixture[judge](reader).catch(() => undefined);
      assert.equal(await fixture.state(), IntegrityFailure);
    });
  }
}

function fixtureOver(store: MessageStartRowStore): Fixture {
  const host = new ScriptedHost();
  const { publications, definition } = store;
  const messageStart = definition.startCapabilities.messageStarts[0];
  assert(messageStart !== undefined);
  const request = { definition: { processId: definition.processId, version: definition.version }, messageStart };
  const reader = (changed: Partial<MessageStartRowReader> = {}): MessageStartRowReader =>
    ({ definitions: store.definitions, host, identities, ...changed });
  const service = (own: MessageStartRowReader) => new MessageStartPublicationService({
    reportFailure: () => undefined,
    artifacts: store.artifacts,
    definitions: { ...unusedCatalog, get: (reference) => own.definitions.get(reference) },
    publications,
    host: own.host,
    identities: own.identities,
    confirmedInstances: new ConfirmedProcessInstancePublicationService({
      reportFailure: () => undefined,
      repository: new InMemoryConfirmedProcessInstanceRepository(),
      operate: { recordConfirmedProcessInstance: async () => undefined },
      work: { recordConfirmedProcessInstance: async () => undefined },
    }),
    locators: { canonicalLocator: (id) => `locator:${id}` },
  });
  const state = async () => (await publications.get(publicationId))?.state;
  const move = async (...states: MessageStartPublicationState[]) => {
    for (const [index, next] of states.slice(1).entries()) {
      assert.notEqual(await publications.compareAndSet(await judgedIn(states[index]!, publications.get(publicationId)), next), null);
    }
  };
  return {
    store, host, reader, state, move,
    put: async (own = reader(), version = definition.version) =>
      await service(own).put(publicationId, { ...request, definition: { ...request.definition, version } }),
    get: async (own = reader()) => await service(own).get(publicationId),
    recover: async (own = reader()) => await store.recover(publicationId, own, service(own)),
    leaveIn: async (wanted, stored = {}) => {
      await publications.reserve({
        publicationId, definition, messageStart,
        identity: {
          processInstanceId: identities.processInstanceId(publicationId),
          commandId: identities.commandId(publicationId),
          workflowId: identities.workflowId(identities.processInstanceId(publicationId)),
        },
        intent: { protocol: "message-start-v1", intentSha256: "1".repeat(64) },
        ...stored,
      });
      if (wanted !== Reserved) await move(Reserved, Starting, ...wanted === Starting ? [] : [wanted]);
    },
  };
}

const unusedCatalog: Omit<DefinitionRepository, "get"> = {
  allocateNext: async () => { throw new Error("deployment is outside this contract"); },
  listLatest: async () => [],
  decisionFiles: async () => [], decisionsElsewhere: async () => [], listVersions: async () => [],
};
