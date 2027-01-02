/**
 * A Schedule reserved or created before the engine compiles its version to another program is recovered and cancelled
 * as if nothing had changed: it fires the registered program. Run against every Schedule store with the real engine
 * gateway on the in-process host.
 */
import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { test } from "node:test";

import {
  BpmnDefinitionScheduleGateway,
  BpmnEngineGateway,
  DefinitionCompilationStatus,
  DefinitionRegistrationStatus,
} from "@bpmn-lean/platform-engine-gateway";
import type { EngineHostRuntime } from "@bpmn-lean/platform-engine-gateway";
import { createMemoryEngineHostRuntime } from "@bpmn-lean/platform-engine-gateway/testing";
import { withoutPerson } from "@bpmn-lean/platform-contracts";
import {
  ConfirmedProcessInstancePublicationService,
  DefinitionScheduleService,
  DefinitionScheduleState,
  DefinitionsRecoveryFamily,
  InMemoryConfirmedProcessInstanceRepository,
  PostgresqlDefinitionScheduleRecoveryStep,
  PostgresqlDefinitionsRecoveryStepKind,
  definitionScheduleUnconfirmed,
  encodeDefinitionsRecoveryCandidateKey,
} from "@bpmn-lean/platform-definitions";
import type {
  DefinitionMetadata,
  DefinitionRepository,
  DefinitionScheduleHost,
  DefinitionScheduleReference,
  DefinitionScheduleRepository,
  ExactArtifactStore,
  NewDefinitionMetadata,
} from "@bpmn-lean/platform-definitions";
import type { PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

type Schedules = EngineHostRuntime["host"]["schedules"];

/** One Schedule store holding the deployed version `metadata`, whose recovery is the one that store runs on its own. */
export type EngineChangeScheduleStore = Readonly<{
  definition: DefinitionMetadata;
  definitions: DefinitionRepository;
  artifacts: ExactArtifactStore;
  schedules: DefinitionScheduleRepository;
  /** Recovers every open row once, a worker in at most `steps` steps, and returns what it reported as failed. */
  recover: (service: DefinitionScheduleService, host: DefinitionScheduleHost, steps?: number) => Promise<readonly unknown[]>;
  close: () => Promise<void>;
}>;

/** Recovers one row as the shared platform's worker does, step by step, and returns the step that failed. */
export async function recoverScheduleThroughWorker(
  runtime: PostgresqlRuntime,
  artifacts: ExactArtifactStore,
  host: DefinitionScheduleHost,
  reference: DefinitionScheduleReference,
  /** Each step settles one transition; no row of the contracts needs more than these. */
  steps = 4,
): Promise<readonly unknown[]> {
  const recovery = new PostgresqlDefinitionScheduleRecoveryStep({ runtime, artifacts, host });
  const key = encodeDefinitionsRecoveryCandidateKey({ family: DefinitionsRecoveryFamily.Schedule, reference });
  for (let step = 0; step < steps; step += 1) {
    const prepared = await recovery.prepare(key);
    // Without a cause nothing failed: the engine is not done yet, and the worker asks again later.
    if (prepared.kind === PostgresqlDefinitionsRecoveryStepKind.Undecided && prepared.cause === null) return [];
    if (prepared.kind !== PostgresqlDefinitionsRecoveryStepKind.Complete) return [prepared];
    await runtime.transaction(prepared.apply);
  }
  return [];
}

const profile = "schedule-engine-change";
const dueAt = new Date(2_000).toISOString();
/** The one schedule of every contract that opens an `EngineChangeScheduleStore`. */
export const contractScheduleId = "s";
/** Where the platform stops after it reserved the row: before its host call, after it, or not at all. */
type Interruption = "before" | "after" | "none";

export function registerScheduleEngineChangeContract(
  name: string,
  open: (metadata: NewDefinitionMetadata, bytes: Uint8Array) => Promise<EngineChangeScheduleStore>,
): void {
  for (const engine of ["changed", "unchanged"] as const) {
    for (const interruption of ["before", "after", "none"] as const) {
      const row = `a row interrupted ${interruption === "none" ? "nowhere" : `${interruption} its host call`}`;

      test(`${name}: with the engine ${engine}, ${row} is recovered as scheduled`, async () => {
        const fixture = await scheduleFixture(open, interruption, engine);
        try {
          assert.deepEqual(await fixture.recover(), []);
          assert.deepEqual(await fixture.observed(), [DefinitionScheduleState.Scheduled, "running"]);
          await fixture.service().delete(fixture.reference);
          assert.deepEqual(await fixture.observed(), [DefinitionScheduleState.Cancelled, "paused"]);
        } finally {
          await fixture.close();
        }
      });

      test(`${name}: with the engine ${engine}, the cancellation of ${row} is recovered`, async () => {
        const fixture = await scheduleFixture(open, interruption, engine);
        try {
          await fixture.schedules.requestCancellation(fixture.reference);
          assert.deepEqual(await fixture.recover(), []);
          assert.deepEqual(await fixture.observed(), [DefinitionScheduleState.Cancelled, "paused"]);
        } finally {
          await fixture.close();
        }
      });
    }
  }

  test(`${name}: an identical request finds its row after the engine changed`, async () => {
    const fixture = await scheduleFixture(open, "after", "changed");
    try {
      const answer = await fixture.service().put({ ...fixture.reference, dueAt });
      assert.deepEqual([answer.created, answer.schedule.status], [false, DefinitionScheduleState.Scheduled]);
    } finally {
      await fixture.close();
    }
  });

  for (const cancelled of [false, true]) {
    test(`${name}: a host Schedule that is not the row's is reported and left running${cancelled ? ", cancelled or not" : ""}`, async () => {
      const fixture = await scheduleFixture(open, "after", "changed");
      try {
        fixture.drift();
        if (cancelled) await fixture.schedules.requestCancellation(fixture.reference);
        const state = (await fixture.schedules.get(fixture.reference))?.state;
        assert.equal((await fixture.recover()).length, 1, "the recovery ends, reports the row and goes on");
        const told = await fixture.service().get(fixture.reference);
        assert.deepEqual([told?.status, told !== null && "cancelling" in told && told.cancelling], [definitionScheduleUnconfirmed, cancelled]);
        assert.deepEqual(await fixture.observed(), [state, "running"]);
      } finally {
        await fixture.close();
      }
    });
  }
}

/** A version registered by one engine, a row reserved for its one occurrence, and then the engine that recovers it. */
async function scheduleFixture(
  open: (metadata: NewDefinitionMetadata, bytes: Uint8Array) => Promise<EngineChangeScheduleStore>,
  interruption: Interruption,
  engine: "changed" | "unchanged",
) {
  const bytes = new Uint8Array(await readFile(new URL("../../../../../scenarios/timer-start-event/process.bpmn", import.meta.url)));
  const runtime = createMemoryEngineHostRuntime({ taskQueue: "schedule-engine-change", now: () => 1_000 });
  let drifted = false;
  const schedules: Schedules = {
    ...runtime.host.schedules,
    describe: async (id) => {
      const stored = await runtime.host.schedules.describe(id);
      return stored !== null && drifted ? { ...stored, memo: { intent: "another Schedule's" } } : stored;
    },
  };
  let relations: readonly string[] = [];
  const options = {
    maxSourceBytes: 1_048_576,
    host: { ...runtime.host, schedules }, profileRelations: () => relations,
  };
  const definitions = new BpmnEngineGateway(options);
  const compiled = await definitions.compileDefinition({ bytes, resources: [], sourceId: "timer.bpmn", expectedSha256: undefined, semanticProfile: profile });
  if (compiled.status !== DefinitionCompilationStatus.Accepted) throw new Error("the witness model must compile");
  const store = await open({
    processId: compiled.definition.processId, source: compiled.source, semanticProfile: profile,
    startCapabilities: compiled.startCapabilities, sourceOverlay: null,
  }, bytes);
  const { definition } = store;
  const registered = await definitions.registerDefinitionVersion({
    bytes, resources: [], sourceId: definition.source.id, expectedSha256: definition.source.sha256, semanticProfile: profile,
    expectedProcessId: definition.processId, version: definition.version,
  });
  if (registered.status !== DefinitionRegistrationStatus.Registered) throw new Error("the witness version must register");

  const gateway = new BpmnDefinitionScheduleGateway({
    limits: { maxBytes: options.maxSourceBytes },
    host: options.host, profileRelations: options.profileRelations,
  });
  const service = (host: DefinitionScheduleHost = gateway) => new DefinitionScheduleService({
    reportFailure: () => undefined,
    artifacts: store.artifacts,
    definitions: store.definitions,
    schedules: store.schedules, inPersonsTime: withoutPerson,
    host,
    identities: { hostScheduleId: () => "host-schedule" },
    now: () => 1_000,
    confirmedInstances: new ConfirmedProcessInstancePublicationService({
      reportFailure: () => undefined,
      repository: new InMemoryConfirmedProcessInstanceRepository(),
      operate: { recordConfirmedProcessInstance: async () => undefined },
      work: { recordConfirmedProcessInstance: async () => undefined },
    }),
    locators: { canonicalLocator: () => assert.fail("a Schedule mints no locator") },
  });
  const reference = { processId: definition.processId, version: definition.version, scheduleId: contractScheduleId };
  const interrupted: DefinitionScheduleHost = {
    validateDefinition: (request) => gateway.validateDefinition(request),
    occurrences: (request) => gateway.occurrences(request),
    createOrCompare: async (request) => {
      if (interruption === "before") throw new Error("interrupted");
      const answer = await gateway.createOrCompare(request);
      if (interruption === "after") throw new Error("interrupted");
      return answer;
    },
    inspect: (request) => gateway.inspect(request),
    pause: (request) => gateway.pause(request),
    hold: (request) => gateway.hold(request),
    delete: (request) => gateway.delete(request),
  };
  const put = service(interrupted).put({ ...reference, dueAt });
  if (interruption === "none") await put;
  else await assert.rejects(put, /interrupted/u);
  if (engine === "changed") relations = ["CIB-OP-0016"];

  return {
    reference,
    schedules: store.schedules,
    service: () => service(),
    recover: () => store.recover(service(), gateway),
    drift: () => { drifted = true; },
    observed: async () => {
      const host = await runtime.host.schedules.describe("host-schedule");
      return [(await store.schedules.get(reference))?.state, host === null ? "absent" : host.paused ? "paused" : "running"];
    },
    close: store.close,
  };
}
