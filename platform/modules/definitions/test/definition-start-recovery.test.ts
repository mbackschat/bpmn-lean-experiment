import assert from "node:assert/strict";
import { mkdtemp, readFile, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";

import { ArtifactPutStatus } from "@bpmn-lean/platform-artifact-store";
import { DiagnosedFailure, FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import {
  BpmnEngineGateway,
  BpmnProcessWorkGateway,
  DefinitionCompilationStatus,
  DefinitionRegistrationStatus,
  DefinitionStartDescriptionStatus,
  DefinitionStartReadinessStatus,
  DefinitionStartStatus as EngineDefinitionStartStatus,
  ProcessWorkObservationStatus,
} from "@bpmn-lean/platform-engine-gateway";
import type {
  DefinitionStartDescriptionResult,
  DefinitionVersionStarter,
  EngineHostRuntime,
} from "@bpmn-lean/platform-engine-gateway";
import { ChainState, EngineFailingReason, createMemoryEngineHostRuntime } from "@bpmn-lean/platform-engine-gateway/testing";
import {
  ConfirmedProcessInstancePublicationService,
  ConfirmedProcessInstanceState,
  DefinitionStartFailingError,
  DefinitionStartIntegrityError,
  DefinitionStartUndecidedError,
  DefinitionStartService,
  DefinitionVersionStartStatus,
  InMemoryConfirmedProcessInstanceRepository,
  SqliteConfirmedProcessInstanceRepository,
} from "@bpmn-lean/platform-definitions";
import {
  PostgresqlDefinitionsRecoveryStepKind,
  PostgresqlDirectStartRecoveryStep,
} from "@bpmn-lean/platform-definitions";
import type {
  ConfirmedProcessInstanceReservationResult,
  DirectProcessInstanceReservation,
  DefinitionMetadata,
  DefinitionRepository,
  ExactArtifactStore,
  NewDefinitionMetadata,
} from "@bpmn-lean/platform-definitions";
import { testDeployment } from "./support/direct-start-host.ts";
import { recoveryRuntime, runRecoveryStep } from "./support/local-recovery-runtime.ts";

const source = new TextEncoder().encode("direct start recovery");
const definition: DefinitionMetadata = {
  processId: "Process_Direct_Recovery",
  version: 1,
  source: {
    kind: "bpmnSource",
    id: "direct-recovery-source",
    sha256: "c".repeat(64),
    byteLength: source.byteLength,
    declaredEncoding: null,
    decodedAs: "UTF-8",
  },
  semanticProfile: "direct-recovery-profile",
  startCapabilities: { messageStarts: [], timerStarts: [] },
  sourceOverlay: null,
};

test("recovers a lost direct-start response by describing without redispatch", async () => {
  const fixture = createFixture("matching");

  const result = await fixture.service.start(reference(), { initialVariables: [] });

  assert.equal(result.status, DefinitionVersionStartStatus.Started);
  assert.equal(fixture.preparedStarts, 1);
  assert.equal(fixture.describes, 1);
});

test("restart reconciliation describes an uncertain direct start without redispatch", async () => {
  const fixture = createFixture("missing");

  await assert.rejects(
    fixture.service.start(reference(), { initialVariables: [] }),
    (error: unknown) => error instanceof DefinitionStartUndecidedError,
  );
  fixture.setDescription("matching");
  await fixture.restartedService().reconcileAll({ reportFailure: (error) => assert.fail(String(error)) });

  assert.equal(fixture.preparedStarts, 1);
  assert.equal(fixture.describes, 2);
});

test("restart dispatches one durable reserved direct start and never redispatches starting", async () => {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-reserved-direct-recovery-"));
  const databaseFile = join(root, "definitions.sqlite");
  const reservation = {
    instance: {
      processInstanceId: "reserved-direct-instance",
      definition: {
        processId: definition.processId,
        version: definition.version,
        source: structuredClone(definition.source),
        semanticProfile: definition.semanticProfile,
        startCapabilities: { messageStarts: [], timerStarts: [] },
        sourceOverlay: null,
      },
    },
    locator: "private-reserved-direct-locator",
    intent: {
      protocol: "bpmn-direct-start-v1",
      intentSha256: "e".repeat(64),
    },
    startCommandBytes: new TextEncoder().encode('{"initialVariables":[]}'),
  } as const;
  let starts = 0;
  let describes = 0;
  try {
    const initial = new SqliteConfirmedProcessInstanceRepository(databaseFile);
    await initial.reserveDirect(reservation);
    initial.close();

    const reopened = new SqliteConfirmedProcessInstanceRepository(databaseFile);
    const publications = new ConfirmedProcessInstancePublicationService({
      reportFailure: () => undefined,
      repository: reopened,
      operate: { recordConfirmedProcessInstance: async () => undefined },
      work: { recordConfirmedProcessInstance: async () => undefined },
    });
    const starter: DefinitionVersionStarter = {
      prepareDefinitionVersion: async () => {
        throw new Error("restart must use the durable reservation");
      },
      readyDefinitionVersionStart: async (request) => ({
        status: DefinitionStartReadinessStatus.Ready,
        send: async () => {
          starts += 1;
          return {
            status: EngineDefinitionStartStatus.Started,
            source: structuredClone(definition.source),
            definition: {
            sourceOverlay: null,
              processId: definition.processId,
              semanticProfile: definition.semanticProfile,
            },
            processInstanceId: request.processInstanceId,
          };
        },
      }),
      describeDefinitionVersionStart: async () => {
        describes += 1;
        return {
          status: "matching" as DefinitionStartDescriptionResult["status"],
        };
      },
      startDefinitionVersion: async () => {
        throw new Error("legacy single-call direct start must not be used");
      },
    };
    const service = new DefinitionStartService(
      starter,
      artifactStore(),
      definitionRepository(),
      () => "unused-restart-id",
      publications,
    );

    await service.reconcileProcessInstance(reservation.instance.processInstanceId);
    await service.reconcileAll({ reportFailure: (error) => assert.fail(String(error)) });

    assert.equal(starts, 1);
    assert.equal(describes, 0);
    assert.equal(
      (await reopened.get(reservation.instance.processInstanceId))?.state,
      ConfirmedProcessInstanceState.Confirmed,
    );
    reopened.close();
  } finally {
    await rm(root, { recursive: true, force: true });
  }
});

test("restart dispatches the exact command captured before a caller mutation", async () => {
  const repository = new CrashAfterDirectReservationRepository();
  const dispatchedVariables: unknown[] = [];
  const publications = new ConfirmedProcessInstancePublicationService({
    reportFailure: () => undefined,
    repository,
    operate: { recordConfirmedProcessInstance: async () => undefined },
    work: { recordConfirmedProcessInstance: async () => undefined },
  });
  const starter: DefinitionVersionStarter = {
    prepareDefinitionVersion: async (request) => ({
      status: EngineDefinitionStartStatus.Admitted,
      source: structuredClone(definition.source),
      definition: {
      sourceOverlay: null,
        processId: definition.processId,
        semanticProfile: definition.semanticProfile,
      },
      processInstanceId: request.processInstanceId,
      locator: "captured-command-locator",
      intent: {
        protocol: "bpmn-direct-start-v1",
        intentSha256: "9".repeat(64),
      },
      deployment: testDeployment,
    }),
    readyDefinitionVersionStart: async (request) => ({
      status: DefinitionStartReadinessStatus.Ready,
      send: async () => {
        dispatchedVariables.push(structuredClone(request.initialVariables), request.businessKey);
        return {
          status: EngineDefinitionStartStatus.Started,
          source: structuredClone(definition.source),
          definition: {
          sourceOverlay: null,
            processId: definition.processId,
            semanticProfile: definition.semanticProfile,
          },
          processInstanceId: request.processInstanceId,
        };
      },
    }),
    describeDefinitionVersionStart: async () => {
      throw new Error("a reserved recovery must dispatch before describe");
    },
    startDefinitionVersion: async () => {
      throw new Error("legacy single-call direct start must not be used");
    },
  };
  const dependencies = [
    starter,
    artifactStore(),
    definitionRepository(),
    () => "captured-command-instance",
    publications,
  ] as const;
  const mutableCommand = {
    businessKey: "4711",
    initialVariables: [{
      name: "DataObject_InputItems",
      value: {
        kind: "stringList" as const,
        value: ["contract", "invoice", "receipt"],
      },
    }],
  };

  const interrupted = new DefinitionStartService(...dependencies).start(
    reference(),
    mutableCommand,
  );
  mutableCommand.initialVariables[0]!.value.value[0] = "mutated-after-capture";
  await assert.rejects(interrupted, /simulated crash after durable reservation/u);

  await new DefinitionStartService(...dependencies).reconcileProcessInstance(
    "captured-command-instance",
  );

  assert.deepEqual(dispatchedVariables, [[{
    name: "DataObject_InputItems",
    value: {
      kind: "stringList",
      value: ["contract", "invoice", "receipt"],
    },
  }], "4711"]);
});

test("composition obtains the artifact-validating direct recovery host", async () => {
  let starts = 0;
  let describes = 0;
  const starter: DefinitionVersionStarter = {
    prepareDefinitionVersion: async () => {
      throw new Error("recovery must not prepare the retained intent again");
    },
    readyDefinitionVersionStart: async (request) => ({
      status: DefinitionStartReadinessStatus.Ready,
      send: async () => {
        starts += 1;
        assert.deepEqual(request.bytes, source);
        return {
          status: EngineDefinitionStartStatus.Started,
          source: structuredClone(definition.source),
          definition: {
          sourceOverlay: null,
            processId: definition.processId,
            semanticProfile: definition.semanticProfile,
          },
          processInstanceId: request.processInstanceId,
        };
      },
    }),
    describeDefinitionVersionStart: async () => {
      describes += 1;
      return { status: DefinitionStartDescriptionStatus.Matching };
    },
    startDefinitionVersion: async () => {
      throw new Error("legacy start must not be used");
    },
  };
  const service = new DefinitionStartService(
    starter,
    artifactStore(),
    definitionRepository(),
    () => "unused",
    new ConfirmedProcessInstancePublicationService({
      reportFailure: () => undefined,
      repository: new InMemoryConfirmedProcessInstanceRepository(),
      operate: { recordConfirmedProcessInstance: async () => undefined },
      work: { recordConfirmedProcessInstance: async () => undefined },
    }),
  );
  const host = service.directStartRecoveryHost();
  const reservation = {
    instance: {
      processInstanceId: "composition-instance",
      definition: structuredClone(definition),
    },
    locator: "composition-locator",
    intent: {
      protocol: "bpmn-direct-start-v1",
      intentSha256: "e".repeat(64),
    },
    startCommandBytes: new TextEncoder().encode('{"initialVariables":[]}'),
  };

  const readiness = await host.ready(reservation);
  assert.equal(starts, 0);
  assert.ok(readiness.status === "ready");
  assert.deepEqual(await readiness.start(), { status: "started" });
  assert.deepEqual(await host.describe(reservation), { status: "matching" });
  assert.equal(starts, 1);
  assert.equal(describes, 1);
  assert.ok(new PostgresqlDirectStartRecoveryStep({ runtime: {} as never, host }));
});

// The recovery worker polls fresh rows while the live start is still in flight, before or after the host committed it,
// so its pass over the engine's own intent must leave that start's verdict to the start.
for (const [hold, ends] of [
  ["beforeHostStart", PostgresqlDefinitionsRecoveryStepKind.Undecided],
  ["afterHostCommit", PostgresqlDefinitionsRecoveryStepKind.Complete],
] as const) {
  test(`recovery observing a live engine start held ${hold} leaves it to commit as started`, async () => {
    const engine = await engineStartFixture();
    const held = holdStart(engine.processes, hold);
    const service = engine.service(held.processes, () => "live-engine-instance");

    const live = service.start(engine.reference, { initialVariables: [] });
    await held.reached;
    const step = new PostgresqlDirectStartRecoveryStep({
      runtime: recoveryRuntime(engine.repository),
      host: engine.service(engine.processes, () => "unused").directStartRecoveryHost(),
    });
    await runRecoveryStep(step, engine.repository, "live-engine-instance", ends);
    assert.notEqual(
      (await engine.repository.get("live-engine-instance"))?.state,
      ConfirmedProcessInstanceState.IntegrityFailure,
    );
    held.release();

    assert.equal((await live).status, DefinitionVersionStartStatus.Started);
    assert.equal(
      (await engine.repository.get("live-engine-instance"))?.state,
      ConfirmedProcessInstanceState.Confirmed,
    );
  });
}

// The recovery worker may find a row between the request's reservation and its dispatch, and send the start in its place.
test("a request that recovery overtakes answers with the instance that recovery starts", async () => {
  const repository = new OvertakenRepository();
  const engine = await engineStartFixture(repository);
  const held = holdStart(engine.processes, "beforeHostStart");
  const step = new PostgresqlDirectStartRecoveryStep({
    runtime: recoveryRuntime(repository),
    host: engine.service(held.processes, () => "unused").directStartRecoveryHost(),
  });
  let recovery = Promise.resolve();
  repository.overtake = async () => {
    recovery = runRecoveryStep(step, repository, "overtaken-engine-instance");
    await held.reached;
    setTimeout(held.release, 20);
  };

  const answer = await engine.service(engine.processes, () => "overtaken-engine-instance").start(engine.reference, { initialVariables: [] });

  assert.ok(answer.status === DefinitionVersionStartStatus.Started && !answer.created && answer.instance.processInstanceId === "overtaken-engine-instance");
  await recovery;
  assert.equal((await repository.get("overtaken-engine-instance"))?.state, ConfirmedProcessInstanceState.Confirmed);
});

// The local server has no recovery beside it: until its next start only the repeats themselves can ask the engine.
test("a repeat settles a start whose outcome its request could not store, without a restart or a second instance", async () => {
  const repository = new OvertakenRepository();
  const engine = await engineStartFixture(repository, "registered", 0);
  const start = () => engine.service(engine.processes, () => "unstored-engine-instance").start(engine.reference, { initialVariables: [] });
  repository.failures = [ConfirmedProcessInstanceState.Confirmed, ConfirmedProcessInstanceState.Confirmed];
  await assert.rejects(start(), /the database is away/u);
  assert.equal((await repository.get("unstored-engine-instance"))?.state, ConfirmedProcessInstanceState.Starting);

  const repeated = await start();

  assert.ok(repeated.status === DefinitionVersionStartStatus.Started && !repeated.created && repeated.instance.processInstanceId === "unstored-engine-instance");
  assert.equal((await repository.get("unstored-engine-instance"))?.state, ConfirmedProcessInstanceState.Confirmed);
});

test("each start that is answered as undecided has one line that names its instance or its cause", async () => {
  const lines: unknown[] = [];
  const repository = new InMemoryConfirmedProcessInstanceRepository();
  const engine = await engineStartFixture(repository, "registered", 0, (error) => { lines.push(error); });
  const held = unansweredStart(engine.processes);
  const start = () => engine.service(held.processes, () => "undecided-line").start(engine.reference, { initialVariables: [] });
  await assert.rejects(start(), DefinitionStartUndecidedError);
  assert.equal(lines.length, 1, "why the sending failed");
  await assert.rejects(start(), DefinitionStartUndecidedError);
  const line = lines[1];
  assert.ok(line instanceof DiagnosedFailure);
  assert.deepEqual([lines.length, line.diagnosis, line.processInstanceId], [2, FailureDiagnosis.DirectStartUndecided, "undecided-line"]);
});

// A recovery pass may read the chain while its start's first Workflow task still runs: the chain retains the start's
// intent, yet only the kernel's verdict decides whether the row is confirmed.
for (const verdict of ["commits", "refuses"] as const) {
  test(`recovery racing an undecided engine start leaves it to its dispatcher when the kernel ${verdict}`, async () => {
    const engine = await engineStartFixture();
    const held = undecidedStart(engine.processes);
    const live = engine.service(held.processes, () => "undecided-engine-instance").start(engine.reference, { initialVariables: [] });
    await held.reached;
    const step = new PostgresqlDirectStartRecoveryStep({
      runtime: recoveryRuntime(engine.repository),
      host: engine.service(held.processes, () => "unused").directStartRecoveryHost(),
    });
    await runRecoveryStep(step, engine.repository, "undecided-engine-instance", PostgresqlDefinitionsRecoveryStepKind.Undecided);
    assert.equal((await engine.repository.get("undecided-engine-instance"))?.state, ConfirmedProcessInstanceState.Starting);
    held.release(verdict);

    if (verdict === "commits") {
      assert.equal((await live).status, DefinitionVersionStartStatus.Started);
    } else {
      const answer = await live;
      assert.ok(answer.status === DefinitionVersionStartStatus.Refused);
      assert.deepEqual(answer.refusal, { outcome: "rejected", code: "undecided-start-refused" });
    }
    assert.equal(
      (await engine.repository.get("undecided-engine-instance"))?.state,
      verdict === "commits" ? ConfirmedProcessInstanceState.Confirmed : ConfirmedProcessInstanceState.IntegrityFailure,
    );
  });
}

// The instance is there and waits, yet a broadcast would miss it: nobody may read the start as confirmed.
test("an engine start its chain has not answered for is confirmed by neither the service nor the recovery worker", async () => {
  const engine = await engineStartFixture();
  const held = unansweredStart(engine.processes);
  const service = engine.service(held.processes, () => "unanswered-engine-start");
  const step = new PostgresqlDirectStartRecoveryStep({ runtime: recoveryRuntime(engine.repository), host: service.directStartRecoveryHost() });
  const state = async () => (await engine.repository.get("unanswered-engine-start"))?.state;

  await assert.rejects(service.start(engine.reference, { initialVariables: [] }), (error: unknown) => error instanceof DefinitionStartUndecidedError);
  assert.equal(await state(), ConfirmedProcessInstanceState.Indeterminate);
  await service.reconcileProcessInstance("unanswered-engine-start");
  assert.equal(await state(), ConfirmedProcessInstanceState.Indeterminate);
  await runRecoveryStep(step, engine.repository, "unanswered-engine-start", PostgresqlDefinitionsRecoveryStepKind.Undecided);
  assert.equal(await state(), ConfirmedProcessInstanceState.Indeterminate);

  held.answer();
  await runRecoveryStep(step, engine.repository, "unanswered-engine-start");
  assert.equal(await state(), ConfirmedProcessInstanceState.Confirmed);
});

// Its chain answers nobody meanwhile, so a start without an answer would otherwise read like a server without a Worker.
test("a start whose engine step fails again and again says so, stays open, and is confirmed once the step succeeds", async () => {
  const engine = await engineStartFixture();
  const held = failingStart(engine.processes);
  const service = engine.service(held.processes, () => "failing-engine-start");
  const step = new PostgresqlDirectStartRecoveryStep({ runtime: recoveryRuntime(engine.repository), host: service.directStartRecoveryHost() });
  const start = () => service.start(engine.reference, { initialVariables: [] });
  const state = async () => (await engine.repository.get("failing-engine-start"))?.state;

  await assert.rejects(start(), (error: unknown) => error instanceof DefinitionStartFailingError &&
    error.cause instanceof Error && error.cause.message === "the start's response was lost");
  await assert.rejects(start(), DefinitionStartFailingError);
  await runRecoveryStep(step, engine.repository, "failing-engine-start", PostgresqlDefinitionsRecoveryStepKind.Undecided);
  assert.equal(await state(), ConfirmedProcessInstanceState.Indeterminate);

  held.repair();
  const started = await start();
  assert.ok(started.status === DefinitionVersionStartStatus.Started && !started.created);
  assert.equal(await state(), ConfirmedProcessInstanceState.Confirmed);
});

test("a lost response over an engine start the kernel refused is told as refused, never as a confirmed start", async () => {
  const engine = await engineStartFixture();
  const held = undecidedStart(engine.processes);
  held.release("refuses", "lost");

  const service = engine.service(held.processes, () => "refused-engine-instance");
  for (const _ of ["first", "repeated"]) {
    const { status } = await service.start(engine.reference, { initialVariables: [] });
    assert.equal(status, DefinitionVersionStartStatus.Refused);
  }
  assert.equal(
    (await engine.repository.get("refused-engine-instance"))?.state,
    ConfirmedProcessInstanceState.IntegrityFailure,
  );
});

test("recovery records an engine start the kernel refused, whose dispatcher never answered, as an integrity failure", async () => {
  const engine = await engineStartFixture();
  const held = undecidedStart(engine.processes);
  void engine.service(held.processes, () => "unanswered-engine-instance").start(engine.reference, { initialVariables: [] });
  await held.reached;
  held.release("refuses", "withheld");
  const step = new PostgresqlDirectStartRecoveryStep({
    runtime: recoveryRuntime(engine.repository),
    host: engine.service(held.processes, () => "unused").directStartRecoveryHost(),
  });

  await runRecoveryStep(step, engine.repository, "unanswered-engine-instance");

  assert.equal(
    (await engine.repository.get("unanswered-engine-instance"))?.state,
    ConfirmedProcessInstanceState.IntegrityFailure,
  );
});

test("recovery dispatches a reserved engine start the crashed API left behind", async () => {
  const engine = await engineStartFixture(new CrashAfterDirectReservationRepository());
  await assert.rejects(
    engine.service(engine.processes, () => "crashed-engine-instance")
      .start(engine.reference, { initialVariables: [] }),
    /simulated crash after durable reservation/u,
  );
  const step = new PostgresqlDirectStartRecoveryStep({
    runtime: recoveryRuntime(engine.repository),
    host: engine.service(engine.processes, () => "unused").directStartRecoveryHost(),
  });

  await runRecoveryStep(step, engine.repository, "crashed-engine-instance");

  assert.equal(
    (await engine.repository.get("crashed-engine-instance"))?.state,
    ConfirmedProcessInstanceState.Confirmed,
  );
  const work = new BpmnProcessWorkGateway(engine.host);
  assert.equal((await work.observeOpenWork({
    locator: work.canonicalLocator("crashed-engine-instance"),
    hostingProcessInstanceId: "crashed-engine-instance",
  })).status, ProcessWorkObservationStatus.Open);
});

test("a start before its version is registered reserves nothing, and the version starts once it is registered", async () => {
  const repository = new InMemoryConfirmedProcessInstanceRepository();
  const engine = await engineStartFixture(repository, "unregistered");
  const service = engine.service(engine.processes, () => "early-engine-instance");

  const early = await service.start(engine.reference, { initialVariables: [] });
  assert.equal(early.status, DefinitionVersionStartStatus.Rejected);
  if (early.status === DefinitionVersionStartStatus.Rejected) assert.equal(early.failure.code, "definition-not-deployed");
  assert.equal(await repository.get("early-engine-instance"), null);

  await engine.register();
  assert.equal((await service.start(engine.reference, { initialVariables: [] })).status, DefinitionVersionStartStatus.Started);
});

// A stored start is dispatched once only, so nothing that can fail without having sent it may come after its dispatch.
test("a prepared start is sent although the registry cannot be read any more once it is stored", async () => {
  const engine = await engineStartFixture();
  let readings = 0;
  const service = engine.service(engine.processes, () => "prepared-engine-instance",
    registryReadable(engine.population, () => { readings += 1; return readings === 1; }));

  assert.equal((await service.start(engine.reference, { initialVariables: [] })).status, DefinitionVersionStartStatus.Started);
});

for (const unreadable of ["registry", "source"] as const) {
  for (const recovery of ["worker", "server"] as const) {
    test(`${recovery} recovery that cannot read the ${unreadable} leaves the start reserved, and a later one sends it`, async () => {
      const engine = await engineStartFixture(new CrashAfterDirectReservationRepository());
      const instanceId = "unsent-engine-instance";
      await assert.rejects(
        engine.service(engine.processes, () => instanceId).start(engine.reference, { initialVariables: [] }),
        /simulated crash after durable reservation/u,
      );
      let readable = false;
      const service = engine.service(engine.processes, () => "unused",
        registryReadable(engine.population, () => readable || unreadable === "source"), () => {
          if (!readable && unreadable === "source") throw new Error("the artifact store could not be read");
          return Uint8Array.from(engine.bytes);
        });
      const reported: string[] = [];
      const recover = async (ends: PostgresqlDefinitionsRecoveryStepKind): Promise<void> => {
        if (recovery === "server") return await service.reconcileAll({ reportFailure: (error) => reported.push(String(error)) });
        const step = new PostgresqlDirectStartRecoveryStep({
          runtime: recoveryRuntime(engine.repository), host: service.directStartRecoveryHost(),
        });
        await runRecoveryStep(step, engine.repository, instanceId, ends);
      };

      await recover(PostgresqlDefinitionsRecoveryStepKind.Undecided);
      assert.equal((await engine.repository.get(instanceId))?.state, ConfirmedProcessInstanceState.Reserved);
      if (recovery === "server") assert.match(reported.join("\n"), /^Error: .*could not be read$/u, "the operator is told once");
      reported.length = 0;

      readable = true;
      await recover(PostgresqlDefinitionsRecoveryStepKind.Complete);
      assert.equal((await engine.repository.get(instanceId))?.state, ConfirmedProcessInstanceState.Confirmed);
      assert.deepEqual(reported, []);
    });
  }
}

test("recovery leaves an intent the engine does not compute to the engine's refusal", async () => {
  const engine = await engineStartFixture();
  await engine.repository.reserveDirect({
    instance: { processInstanceId: "foreign-intent-instance", definition: structuredClone(engine.stored) },
    locator: "foreign-intent-locator",
    intent: { protocol: "foreign-start-protocol", intentSha256: "e".repeat(64) },
    startCommandBytes: new TextEncoder().encode('{"initialVariables":[]}'),
  });
  const step = new PostgresqlDirectStartRecoveryStep({
    runtime: recoveryRuntime(engine.repository),
    host: engine.service(engine.processes, () => "unused").directStartRecoveryHost(),
  });

  await runRecoveryStep(step, engine.repository, "foreign-intent-instance");

  assert.equal(
    (await engine.repository.get("foreign-intent-instance"))?.state,
    ConfirmedProcessInstanceState.IntegrityFailure,
  );
  const work = new BpmnProcessWorkGateway(engine.host);
  assert.equal((await work.observeOpenWork({
    locator: work.canonicalLocator("foreign-intent-instance"),
    hostingProcessInstanceId: "foreign-intent-instance",
  })).status, ProcessWorkObservationStatus.Unknown);
});

/** Runs `overtake` once, just before a request takes the right to send its reserved start. */
class OvertakenRepository extends InMemoryConfirmedProcessInstanceRepository {
  overtake: (() => Promise<void>) | null = null;
  /** The states that cannot be stored, each once. */
  failures: ConfirmedProcessInstanceState[] = [];

  override async compareAndSetState(...given: Parameters<InMemoryConfirmedProcessInstanceRepository["compareAndSetState"]>) {
    const overtake = this.overtake;
    this.overtake = null;
    await overtake?.();
    if (this.failures[0] === given[1]) {
      this.failures.shift();
      throw new Error("the database is away");
    }
    return await super.compareAndSetState(...given);
  }
}

type EngineProcesses = EngineHostRuntime["host"]["processes"];
type EnginePopulation = EngineHostRuntime["host"]["population"];

/** `population` whose registry reading answers only while `readable` does. */
function registryReadable(population: EnginePopulation, readable: () => boolean): EnginePopulation {
  return {
    ...population,
    deployment: async (deploymentRequestId) => {
      if (!readable()) throw new Error("the registry could not be read");
      return await population.deployment(deploymentRequestId);
    },
  };
}

/** A real engine gateway on the in-process host, with one stored version and the platform's own lifecycle. */
async function engineStartFixture(
  repository: InMemoryConfirmedProcessInstanceRepository = new InMemoryConfirmedProcessInstanceRepository(),
  version: "registered" | "unregistered" = "registered",
  waitForSenderMs = 5_000,
  reportFailure: (error: unknown) => void = () => undefined,
) {
  const bytes = new Uint8Array(await readFile(new URL(
    "../../../../scenarios/user-task-preserved-notation/process.bpmn",
    import.meta.url,
  )));
  const runtime = createMemoryEngineHostRuntime({ taskQueue: "direct-recovery-engine", now: () => 1_000 });
  const limits = { maxSourceBytes: 1_048_576 } as const;
  const profileRelations = (profile: string) => profile === "direct-recovery-standard" ? [] : null;
  const registrar = new BpmnEngineGateway({ ...limits, host: runtime.host, profileRelations });
  const compiled = await registrar.compileDefinition({
    bytes,
    resources: [],
    sourceId: "direct-recovery-engine-source",
    expectedSha256: undefined,
    semanticProfile: "direct-recovery-standard",
  });
  if (compiled.status !== DefinitionCompilationStatus.Accepted) {
    throw new Error("the witness model must compile");
  }
  const stored: DefinitionMetadata = {
    processId: compiled.definition.processId,
    version: 1,
    source: structuredClone(compiled.source),
    semanticProfile: compiled.definition.semanticProfile,
    startCapabilities: structuredClone(compiled.startCapabilities),
    sourceOverlay: null,
  };
  const register = async (): Promise<void> => {
    const registered = await registrar.registerDefinitionVersion({
      bytes,
      resources: [],
      sourceId: stored.source.id,
      expectedSha256: stored.source.sha256,
      semanticProfile: stored.semanticProfile,
      expectedProcessId: stored.processId,
      version: stored.version,
    });
    if (registered.status !== DefinitionRegistrationStatus.Registered) {
      throw new Error("the witness version must register");
    }
  };
  if (version === "registered") await register();
  const publications = new ConfirmedProcessInstancePublicationService({
    waitForSenderMs,
    reportFailure,
    repository,
    operate: { recordConfirmedProcessInstance: async () => undefined },
    work: { recordConfirmedProcessInstance: async () => undefined },
  });
  return {
    repository,
    register,
    bytes,
    host: runtime.host,
    processes: runtime.host.processes,
    population: runtime.host.population,
    stored,
    reference: { processId: stored.processId, version: stored.version, startId: "start" },
    service: (
      processes: EngineProcesses,
      processInstanceId: () => string,
      population: EnginePopulation = runtime.host.population,
      readSource: () => Uint8Array = () => Uint8Array.from(bytes),
    ) =>
      new DefinitionStartService(
        new BpmnEngineGateway({ ...limits, host: { ...runtime.host, processes, population }, profileRelations }),
        {
          put: async () => ({ status: ArtifactPutStatus.Stored }),
          get: async () => readSource(),
        },
        {
          allocateNext: async () => {
            throw new Error("deployment is outside this fixture");
          },
          listLatest: async () => [structuredClone(stored)],
          decisionFiles: async () => [], decisionsElsewhere: async () => [], listVersions: async () => [structuredClone(stored)],
          get: async () => structuredClone(stored),
        },
        processInstanceId,
        publications,
      ),
  };
}

/**
 * The live start held open at `hold`: before the host saw it, or after the host committed it while its answer, as the
 * Temporal client's settle Update, is still on its way.
 */
function holdStart(processes: EngineProcesses, hold: "beforeHostStart" | "afterHostCommit") {
  let reach!: () => void;
  let release!: () => void;
  const reached = new Promise<void>((resolve) => {
    reach = resolve;
  });
  const released = new Promise<void>((resolve) => {
    release = resolve;
  });
  const held: EngineProcesses = {
    start: async (request) => {
      if (hold === "beforeHostStart") {
        reach();
        await released;
        return await processes.start(request);
      }
      const result = await processes.start(request);
      reach();
      await released;
      return result;
    },
    command: (...given) => processes.command(...given),
    deliver: (...given) => processes.deliver(...given),
    release: (...given) => processes.release(...given),
    observation: (workflowId) => processes.observation(workflowId),
    taskObservation: (...given) => processes.taskObservation(...given),
    hostView: (workflowId) => processes.hostView(workflowId),
    publication: (workflowId, afterRevision, limit) => processes.publication(workflowId, afterRevision, limit),
    failing: (taskQueue) => processes.failing(taskQueue),
    instancesSince: (...given) => processes.instancesSince(...given), endedSince: (...given) => processes.endedSince(...given),
    startVerdict: (workflowId) => processes.startVerdict(workflowId),
    retentionMs: () => processes.retentionMs(),
    describe: (workflowId) => processes.describe(workflowId),
  };
  return { processes: held, reached, release };
}

/**
 * The live start held undecided as Temporal shows it while the start's first Workflow task runs: the chain and its
 * memo are retained and the chain runs, with no committed view. Released, the kernel commits it, or refuses it and the
 * chain ends with no committed view; the dispatcher's answer arrives, is lost, or is withheld as by a crashed caller.
 */
function undecidedStart(processes: EngineProcesses) {
  let reach!: () => void;
  let decide!: (decision: Readonly<{ verdict: "commits" | "refuses"; response: "answered" | "lost" | "withheld" }>) => void;
  const reached = new Promise<void>((resolve) => {
    reach = resolve;
  });
  const decided = new Promise<Parameters<typeof decide>[0]>((resolve) => {
    decide = resolve;
  });
  let phase: "inFlight" | "commits" | "refuses" | null = null;
  const hidden = (): boolean => phase === "inFlight" || phase === "refuses";
  const held: EngineProcesses = {
    start: async (request) => {
      const result = await processes.start(request);
      if (phase !== null) return result;
      phase = "inFlight";
      reach();
      const { verdict, response } = await decided;
      phase = verdict;
      if (response === "lost") throw new Error("the host decided the start but its response was lost");
      if (response === "withheld") return await new Promise<never>(() => undefined);
      return verdict === "commits" ? result : { outcome: "rejected", code: "undecided-start-refused", revision: null };
    },
    command: (...given) => processes.command(...given),
    deliver: (...given) => processes.deliver(...given),
    release: (...given) => processes.release(...given),
    observation: (workflowId) => processes.observation(workflowId),
    taskObservation: (...given) => processes.taskObservation(...given),
    hostView: async (workflowId) => {
      const snapshot = await processes.hostView(workflowId);
      return hidden() ? { ...snapshot, view: null } : snapshot;
    },
    publication: (workflowId, afterRevision, limit) => processes.publication(workflowId, afterRevision, limit),
    failing: (taskQueue) => processes.failing(taskQueue),
    instancesSince: (...given) => processes.instancesSince(...given), endedSince: (...given) => processes.endedSince(...given),
    startVerdict: (workflowId) => processes.startVerdict(workflowId),
    retentionMs: () => processes.retentionMs(),
    describe: async (workflowId) => {
      const described = await processes.describe(workflowId);
      return described === null || !hidden() ? described : { ...described, chain: phase === "inFlight" ? ChainState.Running : ChainState.Ended };
    },
  };
  return {
    processes: held,
    reached,
    release: (verdict: "commits" | "refuses", response: "answered" | "lost" | "withheld" = "answered") =>
      decide({ verdict, response }),
  };
}

/** A start whose answer is lost while its committed chain still registers its waits, until `answer` says it did. */
function unansweredStart(processes: EngineProcesses) {
  let startAnswered = false;
  const held: EngineProcesses = {
    start: async (request) => {
      await processes.start(request);
      throw new Error("the start's response was lost");
    },
    command: (...given) => processes.command(...given),
    deliver: (...given) => processes.deliver(...given),
    release: (...given) => processes.release(...given),
    observation: (workflowId) => processes.observation(workflowId),
    taskObservation: (...given) => processes.taskObservation(...given),
    hostView: async (workflowId) => ({ ...await processes.hostView(workflowId), startAnswered }),
    publication: (...given) => processes.publication(...given),
    describe: (workflowId) => processes.describe(workflowId),
    failing: (taskQueue) => processes.failing(taskQueue),
    instancesSince: (...given) => processes.instancesSince(...given), endedSince: (...given) => processes.endedSince(...given),
    startVerdict: (workflowId) => processes.startVerdict(workflowId),
    retentionMs: () => processes.retentionMs(),
  };
  return { processes: held, answer: () => { startAnswered = true; } };
}

/** A start whose answer is lost and whose chain fails at its step, answering no Query, until `repair` lets it succeed. */
function failingStart(processes: EngineProcesses) {
  const { processes: unanswered, answer } = unansweredStart(processes);
  let failing = true;
  const held: EngineProcesses = {
    ...unanswered,
    hostView: async (workflowId) => {
      if (failing) throw new Error("the chain answers no Query while its step fails");
      return await unanswered.hostView(workflowId);
    },
    describe: async (workflowId) => {
      const described = await processes.describe(workflowId);
      return described && { ...described, failing: failing ? EngineFailingReason.Failed : null };
    },
  };
  return { processes: held, repair: () => { failing = false; answer(); } };
}

function createFixture(initialDescription: "missing" | "matching") {
  let description = initialDescription;
  let preparedStarts = 0;
  let describes = 0;
  const publications = new ConfirmedProcessInstancePublicationService({
    reportFailure: () => undefined,
    repository: new InMemoryConfirmedProcessInstanceRepository(),
    operate: { recordConfirmedProcessInstance: async () => undefined },
    work: { recordConfirmedProcessInstance: async () => undefined },
  });
  const starter: DefinitionVersionStarter = {
    prepareDefinitionVersion: async (request) => ({
      status: EngineDefinitionStartStatus.Admitted,
      source: structuredClone(definition.source),
      definition: {
      sourceOverlay: null,
        processId: definition.processId,
        semanticProfile: definition.semanticProfile,
      },
      processInstanceId: request.processInstanceId,
      locator: "private-direct-recovery-locator",
      intent: {
        protocol: "bpmn-direct-start-v1",
        intentSha256: "f".repeat(64),
      },
      deployment: testDeployment,
    }),
    readyDefinitionVersionStart: async () => ({
      status: DefinitionStartReadinessStatus.Ready,
      send: async () => {
        preparedStarts += 1;
        throw new Error("host accepted but its response was lost");
      },
    }),
    describeDefinitionVersionStart: async () => {
      describes += 1;
      return {
        status: description as DefinitionStartDescriptionResult["status"],
      };
    },
    startDefinitionVersion: async () => {
      throw new Error("legacy single-call direct start must not be used");
    },
  };
  const dependencies = [
    starter,
    artifactStore(),
    definitionRepository(),
    () => "direct-recovery-instance",
    publications,
  ] as const;
  return {
    service: new DefinitionStartService(...dependencies),
    restartedService: () => new DefinitionStartService(...dependencies),
    setDescription: (next: "missing" | "matching") => {
      description = next;
    },
    get preparedStarts() {
      return preparedStarts;
    },
    get describes() {
      return describes;
    },
  };
}

function artifactStore(): ExactArtifactStore {
  return {
    put: async () => ({ status: ArtifactPutStatus.Stored }),
    get: async () => Uint8Array.from(source),
  };
}

function definitionRepository(): DefinitionRepository {
  return {
    allocateNext: async (_metadata: NewDefinitionMetadata) => {
      throw new Error("deployment is outside this fixture");
    },
    listLatest: async () => [structuredClone(definition)],
    decisionFiles: async () => [], decisionsElsewhere: async () => [], listVersions: async () => [structuredClone(definition)],
    get: async (selected) =>
      selected.processId === definition.processId &&
        selected.version === definition.version
        ? structuredClone(definition)
        : null,
  };
}

function reference() {
  return { processId: definition.processId, version: definition.version, startId: "start" };
}

class CrashAfterDirectReservationRepository
  extends InMemoryConfirmedProcessInstanceRepository {
  #failReservation = true;

  override async reserveDirect(
    reservation: DirectProcessInstanceReservation,
  ): Promise<ConfirmedProcessInstanceReservationResult> {
    const result = await super.reserveDirect(reservation);
    if (this.#failReservation) {
      this.#failReservation = false;
      throw new Error("simulated crash after durable reservation");
    }
    return result;
  }
}
