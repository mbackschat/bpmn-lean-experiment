import assert from "node:assert/strict";
import { after, before, test } from "node:test";

import type {
  PostgresqlQuery,
  PostgresqlQueryResult,
  PostgresqlRow,
  PostgresqlRuntime,
} from "@bpmn-lean/platform-postgresql-runtime";

import {
  PostgresqlIncidentSnapshotGeneration,
} from "@bpmn-lean/platform-operate";
import {
  PostgresqlIncidentSnapshotReader,
} from "@bpmn-lean/platform-operate";
import {
  PostgresqlIncidentSnapshotRecoveryStep,
} from "@bpmn-lean/platform-operate";
import {
  PostgresqlIncidentSnapshotService,
} from "@bpmn-lean/platform-operate";
import {
  OperatePostgresqlRecoveryFamily,
  PostgresqlOperateRecoveryCandidateSource,
  decodeOperateRecoveryCandidateKey,
} from "@bpmn-lean/platform-operate";
import {
  PostgresqlOperateRecoveryStepKind,
} from "@bpmn-lean/platform-operate";
import {
  PostgresqlProcessInstanceRepository,
} from "@bpmn-lean/platform-operate";
import type { ListCeiling } from "@bpmn-lean/platform-contracts";
import { IncidentSnapshotUnavailableError } from "@bpmn-lean/platform-operate";

import { processPublication } from "../support/process-instance-repository-contract.ts";
import {
  createOperateTestRuntime,
  migrateOperateDatabase,
  resetOperateDatabase,
} from "./postgresql-operate-test-support.ts";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;
const attempt = { get deadlineEpochMs() { return Date.now() + 10_000; } };

if (baseUrl === undefined) {
  test("PostgreSQL incident snapshot requires the explicit real-database witness", {
    skip: "BPMN_TEST_POSTGRES_URL is not set",
  });
} else {
  const runtime = createOperateTestRuntime(baseUrl, "operate-incident-snapshot", 20);

  before(async () => {
    await migrateOperateDatabase(baseUrl);
  });

  after(async () => {
    await runtime.close();
  });

  test("zero and terminal populations complete without Product 1", async () => {
    await resetOperateDatabase(runtime);
    const source = candidates(runtime);
    assert.deepEqual(await list(source, 10), []);
    assert.deepEqual((await reader(runtime).read()).value, { incidents: [] });

    await resetOperateDatabase(runtime);
    const repository = new PostgresqlProcessInstanceRepository(runtime);
    await repository.recordConfirmed(processPublication("terminal\u0000process"));
    await repository.recordObservation("terminal\u0000process", "closed");
    let gatewayCalls = 0;
    assert.deepEqual(await list(source, 10), []);
    const step = recovery(runtime, async () => {
      gatewayCalls += 1;
      return { status: "observed", incidents: [], heldSteps: [], untakenSteps: { known: true, untaken: [] }, unsupportedIncidents: [] };
    });
    assert.ok(step);
    assert.equal(gatewayCalls, 0);
    assert.deepEqual((await reader(runtime).read()).value, { incidents: [] });
  });

  test("materializes a bounded contiguous population and returns exact byte-sorted keys", async () => {
    await resetOperateDatabase(runtime);
    const repository = new PostgresqlProcessInstanceRepository(runtime);
    for (const processInstanceId of ["é😀\u0000z", "a\u0000z", "a"]) {
      await repository.recordConfirmed(processPublication(processInstanceId));
    }
    const source = candidates(runtime);
    const first = await list(source, 2);
    assert.deepEqual(first.map(decodeOperateRecoveryCandidateKey), ["a\u0000z", "é😀\u0000z"]);
    assert.equal(await scalar(runtime, `
      SELECT materialized_through::text AS value
      FROM bpmn_platform.operate_incident_snapshot_generations WHERE state = 'building'
    `), "2");
    first[0]![0] = 0;
    assert.deepEqual((await list(source, 2)).map(decodeOperateRecoveryCandidateKey), [
      "a",
      "a\u0000z",
    ]);
    const all = await list(source, 10);
    assert.deepEqual(all.map(decodeOperateRecoveryCandidateKey), ["a", "a\u0000z", "é😀\u0000z"]);
    await completeCandidates(runtime, all, "final");
    assert.equal((await reader(runtime).read()).value.incidents.length, 3);
  });

  test("committed duplicates, rollback, and concurrent registrations keep a gap-free population", async () => {
    await resetOperateDatabase(runtime);
    const repository = new PostgresqlProcessInstanceRepository(runtime);
    await Promise.all(Array.from({ length: 6 }, async () =>
      await repository.recordConfirmed(processPublication("duplicate"))));
    await assert.rejects(runtime.transaction(async (session) => {
      await repository.recordConfirmed(session, processPublication("rolled-back"));
      throw new Error("rollback");
    }), /rollback/u);
    await Promise.all(["one", "two", "three"].map(async (id) =>
      await repository.recordConfirmed(processPublication(id))));
    const result = await runtime.query({
      text: `
        SELECT population_ordinal::text AS value
        FROM bpmn_platform.operate_process_instances
        ORDER BY population_ordinal ASC
      `,
    });
    assert.deepEqual(result.rows.map(({ value }) => value), ["1", "2", "3", "4"]);
    assert.equal(await scalar(runtime, `
      SELECT population_head::text AS value
      FROM bpmn_platform.operate_incident_snapshot_control
    `), "4");
  });

  test("discarded and stale callbacks write nothing while closed-during-observation is absorbing", async () => {
    await resetOperateDatabase(runtime);
    const repository = new PostgresqlProcessInstanceRepository(runtime);
    await repository.recordConfirmed(processPublication("closing"));
    const source = candidates(runtime);
    const [key] = await list(source, 10);
    assert.ok(key);
    const prepared = await recovery(runtime, async () => ({
      status: "observed",
      heldSteps: [], untakenSteps: { known: true, untaken: [] }, unsupportedIncidents: [notice("closing")],
      incidents: [operationsIncident("closing", "Service\u0000Task")],
    })).prepare(key, attempt);
    assert.equal(prepared.kind, PostgresqlOperateRecoveryStepKind.Complete);
    assert.equal(await scalar(runtime, `
      SELECT count(*)::text AS value FROM bpmn_platform.operate_incident_snapshot_incidents
    `), "0");
    await repository.recordObservation("closing", "closed");
    if (prepared.kind !== PostgresqlOperateRecoveryStepKind.Complete) assert.fail("unreachable");
    await runtime.transaction(prepared.apply);
    assert.deepEqual((await reader(runtime).read()).value, { incidents: [] });
    await runtime.transaction(prepared.apply);
    assert.equal(await scalar(runtime, `
      SELECT count(*)::text AS value FROM bpmn_platform.operate_incident_snapshot_incidents
    `), "0");
  });

  test("an instance that is not answered for stays undecided, and an unreadable answer settles its item without counting as read", async () => {
    for (const [result, kind] of [
      [{ status: "unknown" }, PostgresqlOperateRecoveryStepKind.Undecided],
      [{ status: "unavailable" }, PostgresqlOperateRecoveryStepKind.Undecided],
      [{ status: "unreadable", cause: new TypeError("damaged") }, PostgresqlOperateRecoveryStepKind.Complete],
      [{ status: "observed", incidents: [{}], heldSteps: [], untakenSteps: { known: true, untaken: [] }, unsupportedIncidents: [] },
        PostgresqlOperateRecoveryStepKind.Complete],
      [{ status: "observed", incidents: [], heldSteps: [], untakenSteps: { known: true, untaken: [] }, unsupportedIncidents: [{ ...notice("retry"), reason: "weather" }] }, PostgresqlOperateRecoveryStepKind.Complete],
    ] as const) {
      await resetOperateDatabase(runtime);
      await new PostgresqlProcessInstanceRepository(runtime)
        .recordConfirmed(processPublication("retry"));
      const [key] = await list(candidates(runtime), 10);
      assert.ok(key);
      const prepared = await recovery(runtime, async () => result).prepare(key, attempt);
      assert.equal(prepared.kind, kind);
      if (!("apply" in prepared) || prepared.apply === undefined) return assert.fail("the step wrote nothing down");
      await runtime.transaction(prepared.apply);
      const answered = kind === PostgresqlOperateRecoveryStepKind.Complete;
      assert.equal(await scalar(runtime, `
        SELECT state || ' ' || unread_cause || ' ' || (observed_at IS NOT NULL) AS value
        FROM bpmn_platform.operate_incident_snapshot_generation_items
      `), answered ? "unread unreadable true" : `pending ${result.status === "unknown" ? "unknown" : "unanswered"} false`);
      assert.equal(await scalar(runtime, `
        SELECT succeeded_count::text AS value
        FROM bpmn_platform.operate_incident_snapshot_generations
      `), answered ? "1" : "0");
    }
  });

  test("closed registrations do not count toward the Process ceiling, which still bounds the open ones", async () => {
    await resetOperateDatabase(runtime);
    const repository = new PostgresqlProcessInstanceRepository(runtime);
    for (const id of ["open-1", "closed-1", "closed-2", "open-2"]) {
      await repository.recordConfirmed(processPublication(id));
      if (id.startsWith("closed")) await repository.recordObservation(id, "closed");
    }
    const keys = await list(candidates(runtime), 10);
    assert.deepEqual(keys.map(decodeOperateRecoveryCandidateKey), ["open-1", "open-2"]);
    await completeCandidates(runtime, keys, "open");
    const read = await reader(runtime, { processes: 2 }).read();
    assert.deepEqual(read.value.incidents.map(({ hostingInstance }) => hostingInstance.processInstanceId), ["open-1", "open-2"]);
    await assert.rejects(reader(runtime, { processes: 1 }).read(), exceeding({ counted: "openInstances", limit: 1 }));
  });

  test("the ceilings count what is open when the list is read, not when the generation was built", async () => {
    await resetOperateDatabase(runtime);
    const repository = new PostgresqlProcessInstanceRepository(runtime);
    const ids = Array.from({ length: 101 }, (_, index) => `host-${String(index).padStart(3, "0")}`);
    for (const id of ids) await repository.recordConfirmed(processPublication(id));
    await completeCandidates(runtime, await list(candidates(runtime), 200), "open");
    const read = async () => await reader(runtime, { processes: 100, total: 100 }).read();
    const exceeded = exceeding({ counted: "openInstances", limit: 100 });
    await assert.rejects(read(), exceeded);
    const answeredEarlier = async (difference: string) => {
      await runtime.query({ text: `UPDATE bpmn_platform.operate_incident_snapshot_generation_items SET observed_at = observed_at ${difference}` });
    };
    await answeredEarlier("- interval '1 day'");
    await assert.rejects(read(), exceeding(null), "an engine silent for so long tells nobody how many have ended");
    await answeredEarlier("+ interval '1 day'");
    await repository.recordObservation("host-050", "closed");
    assert.deepEqual((await read()).value.incidents.map(({ hostingInstance }) => hostingInstance.processInstanceId),
      ids.filter((id) => id !== "host-050"));
    // A start leaves the generation behind the registrations, and the list is above its ceiling all the same.
    await repository.recordConfirmed(processPublication("host-101"));
    await assert.rejects(read(), exceeded);
  });

  test("an open registration left out as closed, and content of a closed one, fail the read", async () => {
    const markClosed = "UPDATE bpmn_platform.operate_incident_snapshot_generation_items SET expected_observation = 'closed'";
    const close = "UPDATE bpmn_platform.operate_process_instances SET observation = 'closed'";
    const forget = "UPDATE bpmn_platform.operate_incident_snapshot_generation_items SET untaken_steps_json = NULL";
    const incident = operationsIncident("damaged", "Task");
    for (const [incidents, unsupportedIncidents, damages, unavailable] of [
      // Even the reading that every step was taken is content; the rows that forget it fail by what they name besides.
      [[], [], [markClosed, close], true],
      [[], [], [markClosed, forget], true],
      [[], [], [markClosed, close, forget], false],
      [[], [notice("damaged")], [], false],
      [[], [notice("damaged")], [markClosed], true],
      [[], [notice("damaged")], [markClosed, close, forget], true],
      [[incident], [], [markClosed, close, forget], true],
      [[incident], [notice("damaged")], [close], false],
    ] as const) {
      await resetOperateDatabase(runtime);
      await completeOne(async () => ({ status: "observed", incidents, unsupportedIncidents, heldSteps: [], untakenSteps: { known: true, untaken: [] } }));
      for (const text of damages) await runtime.query({ text });
      const read = reader(runtime).read();
      if (unavailable) {
        await assert.rejects(read, (error: unknown) => error instanceof IncidentSnapshotUnavailableError && error.cause instanceof TypeError);
      } else {
        assert.equal((await read).value.unsupportedIncidents?.length, damages.length === 0 ? 1 : undefined);
      }
    }
  });

  test("notices count toward the ceiling of their Process in the reader as in the writer", async () => {
    for (const [incidents, notices, fits] of [[0, 1, true], [1, 0, true], [1, 1, false], [0, 2, false]] as const) {
      await resetOperateDatabase(runtime);
      const observed = {
        status: "observed",
        incidents: Array.from({ length: incidents }, (_, index) => operationsIncident("damaged", `Task-${String(index)}`)),
        heldSteps: [], untakenSteps: { known: true, untaken: [] }, unsupportedIncidents: Array.from({ length: notices }, (_, index) => ({ ...notice("damaged"), elementId: `Timer-${String(index)}` })),
      };
      await completeOne(async () => observed);
      const read = reader(runtime, { perProcess: 1, total: 100 }).read();
      if (fits) await read;
      else await assert.rejects(read, IncidentSnapshotUnavailableError);
      const [key] = await list(candidates(runtime), 10, 1);
      assert.ok(key);
      const prepared = await recovery(runtime, async () => observed, 1).prepare(key, attempt);
      if (prepared.kind !== PostgresqlOperateRecoveryStepKind.Complete) return assert.fail("the engine answered");
      await runtime.transaction(prepared.apply);
      assert.equal(await scalar(runtime, `
        SELECT state AS value FROM bpmn_platform.operate_incident_snapshot_generation_items ORDER BY generation DESC LIMIT 1
      `), fits ? "succeeded" : "unread");
    }
  });

  /** Registers the instance `damaged` and completes a generation with this one observation of it. */
  async function completeOne(observe: () => Promise<unknown>): Promise<void> {
    await new PostgresqlProcessInstanceRepository(runtime).recordConfirmed(processPublication("damaged"));
    const [key] = await list(candidates(runtime), 10);
    assert.ok(key);
    const prepared = await recovery(runtime, observe).prepare(key, attempt);
    if (prepared.kind !== PostgresqlOperateRecoveryStepKind.Complete) assert.fail("the item did not complete");
    await runtime.transaction(prepared.apply);
  }

  test("a complete H tells H+1 as not read yet by one query, and becomes unavailable after nonclosed registration drift", async () => {
    await resetOperateDatabase(runtime);
    const repository = new PostgresqlProcessInstanceRepository(runtime);
    await repository.recordConfirmed(processPublication("generation-H"));
    await completeCandidates(runtime, await list(candidates(runtime), 10), "H");
    await reader(runtime).read();
    await repository.recordConfirmed(processPublication("generation-H-plus-1"));
    const counted = countingRuntime(runtime);
    const { value, freshness } = await reader(counted.runtime).read();
    assert.equal(counted.queries(), 1);
    assert.deepEqual(value.incidents.map(({ hostingInstance }) => hostingInstance.processInstanceId), ["generation-H"]);
    assert.deepEqual(value.unread?.instances, [{
      hostingInstance: processPublication("generation-H-plus-1").instance, cause: "notReadYet", sinceEpochMs: freshness?.observedAfterEpochMs,
    }]);
    await assert.rejects(reader(runtime, { processes: 1 }).read(), exceeding({ counted: "openInstances", limit: 1 }));

    await resetOperateDatabase(runtime);
    await repository.recordConfirmed(processPublication("observation-drift"));
    await completeCandidates(runtime, await list(candidates(runtime), 10), "drift");
    await repository.recordObservation("observation-drift", "indeterminate");
    await assert.rejects(reader(runtime).read(), IncidentSnapshotUnavailableError);
  });

  test("reader rejects canonical, redundant, item, head, and timestamp corruption", async () => {
    const damages = [
      `UPDATE bpmn_platform.operate_incident_snapshot_incidents SET incident_json = '{}';`,
      `UPDATE bpmn_platform.operate_incident_snapshot_incidents SET incident_element_id = decode('78', 'hex');`,
      `UPDATE bpmn_platform.operate_incident_snapshot_generation_items SET expected_process_locator = decode('78', 'hex');`,
      `UPDATE bpmn_platform.operate_incident_snapshot_generation_items SET held_steps_json = '[ ]';`,
      `UPDATE bpmn_platform.operate_incident_snapshot_generation_items SET untaken_steps_json = '{ "known": true, "untaken": [] }';`,
      `UPDATE bpmn_platform.operate_incident_snapshot_control SET population_head = population_head + 1;`,
      `UPDATE bpmn_platform.operate_incident_snapshot_generation_items SET observed_at = clock_timestamp() + interval '1 day';`,
    ];
    for (const damage of damages) {
      await resetOperateDatabase(runtime);
      await new PostgresqlProcessInstanceRepository(runtime)
        .recordConfirmed(processPublication("corruption"));
      await completeCandidates(runtime, await list(candidates(runtime), 10), "corrupt");
      await runtime.query({ text: damage });
      await assert.rejects(reader(runtime).read(), IncidentSnapshotUnavailableError);
    }
  });

  test("an item stored before the untaken steps were asked for tells them as not known, until its instance is read again", async () => {
    await resetOperateDatabase(runtime);
    await new PostgresqlProcessInstanceRepository(runtime).recordConfirmed(processPublication("earlier"));
    await completeCandidates(runtime, await list(candidates(runtime), 10), "earlier");
    assert.equal((await reader(runtime).read()).value.untakenSteps, undefined);
    await runtime.query({ text: "UPDATE bpmn_platform.operate_incident_snapshot_generation_items SET untaken_steps_json = NULL" });
    const { incidents, untakenSteps } = (await reader(runtime).read()).value;
    assert.deepEqual([incidents.length, untakenSteps], [1, { handlers: [], moreHandlers: 0, unknownInstances: 1 }]);
  });

  test("reader enforces both ceilings, detaches results, uses one query, and leaves runtime open", async () => {
    await resetOperateDatabase(runtime);
    await new PostgresqlProcessInstanceRepository(runtime)
      .recordConfirmed(processPublication("ceiling"));
    const held = {
      id: { life: "life-1", number: 3, occurrence: { processInstanceId: "called", elementId: "Held\u0000Step", activation: 1, role: "job" } },
      heldAt: "2026-12-28T00:00:00.000Z", reason: "answerTooLarge", received: "answer",
    };
    const waiting = { handler: { protocol: "demo", operation: "ship\u0000it" }, reason: "notTaken", steps: 2, since: "2026-12-28T00:00:00.000Z" } as const;
    const untakenSteps = { known: true, untaken: [{ ...waiting, elements: [{ elementId: "Ship", calledProcessId: "Delivery" }], among: false }] };
    const [key] = await list(candidates(runtime), 10);
    assert.ok(key);
    const prepared = await recovery(runtime, async () => ({
      status: "observed",
      heldSteps: [held], untakenSteps, unsupportedIncidents: [notice("ceiling")],
      incidents: [
        operationsIncident("ceiling", "A"),
        operationsIncident("ceiling", "B"),
      ],
    }), 4).prepare(key, attempt);
    assert.equal(prepared.kind, PostgresqlOperateRecoveryStepKind.Complete);
    if (prepared.kind !== PostgresqlOperateRecoveryStepKind.Complete) assert.fail("unreachable");
    await runtime.transaction(prepared.apply);
    await assert.rejects(reader(runtime, { perProcess: 3 }).read(), IncidentSnapshotUnavailableError);
    await assert.rejects(reader(runtime, { total: 3 }).read(), exceeding({ counted: "entries", limit: 3 }));
    await assert.rejects(reader(runtime, { total: 1 }).read(), exceeding({ counted: "entries", limit: 1 }));

    const counted = countingRuntime(runtime);
    const projectionReader = reader(counted.runtime);
    const read = await projectionReader.read();
    assert.equal(counted.queries(), 1);
    assert.equal(read.value.incidents.length, 2);
    assert.deepEqual(read.value.unsupportedIncidents?.map(({ hostingInstance, entry }) => [hostingInstance.processInstanceId, entry]),
      [["ceiling", notice("ceiling")]]);
    assert.deepEqual(read.value.heldSteps?.map(({ hostingInstance, heldStep }) => [hostingInstance.processInstanceId, heldStep]), [["ceiling", held]]);
    assert.deepEqual(read.value.untakenSteps, { moreHandlers: 0, unknownInstances: 0, handlers: [{ ...waiting, instances: 1, morePlaces: 0,
      places: [{ processId: "Process_Operate", version: 1, calledProcessId: "Delivery", elementId: "Ship", among: false }], example: processPublication("ceiling").instance }] });
    const original = read.value.incidents[0]!.incident.effect.descriptor.operation;
    (read.value.incidents[0]!.incident.effect.descriptor as { operation: string }).operation = "mutated";
    assert.equal(
      (await projectionReader.read()).value.incidents[0]!.incident.effect.descriptor.operation,
      original,
    );
    const service = new PostgresqlIncidentSnapshotService(projectionReader);
    assert.equal((await service.currentSnapshot()).value.incidents.length, 2);
    assert.equal((await runtime.query({ text: "SELECT 1 AS value" })).rows[0]?.value, 1);
    assert.equal(counted.closes(), 0);
  });
}

function candidates(runtime: PostgresqlRuntime) {
  return new PostgresqlOperateRecoveryCandidateSource(runtime);
}

async function list(
  source: PostgresqlOperateRecoveryCandidateSource,
  limit: number,
  maxAgeMs = 60_000,
): Promise<ReadonlyArray<Uint8Array>> {
  return await source.listCandidateKeys(
    OperatePostgresqlRecoveryFamily.IncidentSnapshot,
    limit,
    maxAgeMs,
  );
}

function recovery(
  runtime: PostgresqlRuntime,
  observeIncidents: () => Promise<unknown>,
  maxIncidentsPerProcess = 10,
) {
  return new PostgresqlIncidentSnapshotRecoveryStep({
    runtime,
    gateway: { observeIncidents },
    maxIncidentsPerProcess,
  });
}

async function completeCandidates(
  runtime: PostgresqlRuntime,
  keys: readonly Uint8Array[],
  suffix: string,
): Promise<void> {
  for (const key of keys) {
    const processInstanceId = decodeOperateRecoveryCandidateKey(key);
    const prepared = await recovery(runtime, async () => ({
      status: "observed",
      heldSteps: [], untakenSteps: { known: true, untaken: [] }, unsupportedIncidents: [],
      incidents: [operationsIncident(processInstanceId, `Task-${suffix}`)],
    })).prepare(key, attempt);
    assert.equal(prepared.kind, PostgresqlOperateRecoveryStepKind.Complete);
    if (prepared.kind !== PostgresqlOperateRecoveryStepKind.Complete) assert.fail("unreachable");
    await runtime.transaction(prepared.apply);
  }
}

function notice(processInstanceId: string) {
  return { processInstanceId, elementId: "Timer\u0000Event", reason: "timer" };
}

function operationsIncident(processInstanceId: string, elementId: string) {
  const effectId = { processInstanceId, elementId, activation: 1 } as const;
  const incidentId = { effectId, generation: 1 } as const;
  return {
    incident: {
      kind: "effectExecutionFailed",
      id: incidentId,
      effect: {
        id: effectId,
        descriptor: { protocol: "demo", operation: "invoke" },
        arguments: [],
      },
    },
    interactions: [{ kind: "retryIncident", incidentId }],
  } as const;
}

function reader(
  runtime: PostgresqlRuntime,
  ceilings: Readonly<{ processes?: number; perProcess?: number; total?: number }> = {},
) {
  return new PostgresqlIncidentSnapshotReader({
    runtime,
    maxAgeMs: 60_000,
    maxProcesses: ceilings.processes ?? 100,
    maxIncidentsPerProcess: ceilings.perProcess ?? 10,
    maxIncidents: ceilings.total ?? 100,
  });
}

async function scalar(runtime: PostgresqlRuntime, text: string): Promise<unknown> {
  return (await runtime.query({ text })).rows[0]?.value;
}

function countingRuntime(delegate: PostgresqlRuntime) {
  let queryCount = 0;
  let closeCount = 0;
  const runtime: PostgresqlRuntime = {
    query: async <Row extends PostgresqlRow = PostgresqlRow>(
      query: PostgresqlQuery,
    ): Promise<PostgresqlQueryResult<Row>> => {
      queryCount += 1;
      return await delegate.query<Row>(query);
    },
    transaction: async (run) => await delegate.transaction(run),
    withDedicatedSession: async (run) => await delegate.withDedicatedSession(run),
    databaseClockEpochMs: async () => await delegate.databaseClockEpochMs(),
    close: async () => {
      closeCount += 1;
    },
  };
  return { runtime, queries: () => queryCount, closes: () => closeCount };
}

/** The refusal of a list that holds more than `ceiling`, or of one that names no ceiling, which no failure caused. */
function exceeding(ceiling: ListCeiling | null): (error: unknown) => boolean {
  return (error) => {
    assert.ok(error instanceof IncidentSnapshotUnavailableError);
    assert.deepEqual([error.ceiling, error.cause], [ceiling, undefined]);
    return true;
  };
}
