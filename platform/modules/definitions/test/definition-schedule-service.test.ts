import assert from "node:assert/strict";
import { test } from "node:test";
import { isDeepStrictEqual } from "node:util";

import { DiagnosedFailure, FailureDiagnosis, withoutPerson } from "@bpmn-lean/platform-contracts";
import type { InPersonsTime } from "@bpmn-lean/platform-contracts";
import {
  ConfirmedProcessInstancePublicationService,
  DefinitionArtifactIntegrityError,
  DefinitionScheduleConflict,
  DefinitionScheduleConflictError,
  DefinitionScheduleHostPhase,
  DefinitionScheduleIntegrityError,
  DefinitionScheduleNotFoundError,
  DefinitionScheduleNotInForceError,
  DefinitionScheduleService,
  DefinitionScheduleState,
  DefinitionScheduleUnansweredError,
  DefinitionScheduleValidationError,
  InMemoryConfirmedProcessInstanceRepository,
  KeptBackStart,
  StartKeptBackError,
  definitionScheduleIdTaken,
  definitionScheduleOutcomeUnknown,
  definitionScheduleUnconfirmed,
  definitionScheduleUnserved,
} from "@bpmn-lean/platform-definitions";
import type {
  DefinitionMetadata,
  DefinitionReference,
  DefinitionRepository,
  DefinitionScheduleHost,
  DefinitionScheduleHostRequest,
  DefinitionScheduleHostResult,
  DefinitionScheduleRecord,
  DefinitionScheduleReference,
  DefinitionScheduleRepository,
  DefinitionScheduleReservation,
  DefinitionScheduleTransition,
  DefinitionScheduleValidationRequest,
  DefinitionTimerOccurrencesHostRequest,
  DefinitionTimerOccurrencesHostResult,
  ExactArtifactStore,
  NewDefinitionMetadata,
  NewDefinitionScheduleRecord,
} from "@bpmn-lean/platform-definitions";

const encoder = new TextEncoder();
const bytes = encoder.encode("exact timer definition");
/** An occurrence the engine lists, with a millisecond part: occurrences count from the deploy time. */
const dueAt = "2026-08-11T12:00:01.250Z";
/** The engine's identity of the instance the occurrence starts; the platform only stores it. */
const instanceId = "timer:engine-derived-instance";

test("DELETE winning before creatingHost causes zero Schedule host calls", async () => {
  const fixture = createFixture();
  fixture.schedules.beforeFirstCreatingHost = async () => {
    await fixture.service.delete(reference());
  };

  const result = await fixture.service.put({ ...reference(), dueAt });

  assert.equal(result.created, false);
  assert.equal(result.schedule.status, DefinitionScheduleState.Cancelled);
  assert.deepEqual(fixture.host.scheduleCalls, []);
});

test("restart resumes durable cancelling after a crash following pause", async () => {
  const fixture = createFixture();
  await fixture.service.put({ ...reference(), dueAt });
  fixture.host.failNextPause = true;

  await assert.rejects(fixture.service.delete(reference()), /pause crash/u);
  assert.equal(
    (await fixture.schedules.get(reference()))?.state,
    DefinitionScheduleState.Cancelling,
  );

  const restarted = fixture.restartedService();
  await restarted.reconcileAll({ reportFailure: assert.ifError });
  const recovered = await restarted.get(reference());
  assert.equal(recovered?.status, DefinitionScheduleState.Cancelled);
  assert.equal(fixture.host.pauseCalls.length, 2);
});

test("accepted response lost after action exhaustion persists one started instance", async () => {
  const fixture = createFixture();
  fixture.host.createResults.push({
    phase: DefinitionScheduleHostPhase.Started,
    processInstanceId: instanceId,
    processLocator: "bpmn-process-work-v1:opaque-workflow",
  });

  const first = await fixture.service.put({ ...reference(), dueAt });
  fixture.setNow("2026-08-11T12:00:02.000Z");
  const retry = await fixture.service.put({ ...reference(), dueAt });

  assert.equal(first.schedule.status, DefinitionScheduleState.Started);
  assert.deepEqual(first.schedule, retry.schedule);
  assert.equal(first.schedule.instance?.processInstanceId, "timer:engine-derived-instance");
  assert.equal(fixture.host.createCalls.length, 1);
  assert.equal(fixture.schedules.records.size, 1);
  assert.deepEqual(fixture.confirmedPublications, [{
    instance: {
      processInstanceId: "timer:engine-derived-instance",
      definition: timerDefinition(),
    },
    locator: "bpmn-process-work-v1:opaque-workflow",
  }]);

  const hostCalls = fixture.host.scheduleCalls.length;
  await fixture.service.reconcileSchedule(reference());
  assert.equal(fixture.host.scheduleCalls.length, hostCalls);
  assert.equal(fixture.confirmedPublications.length, 1);
});

test("an unanswered call whose Schedule then cannot be deleted tells its own failure beside the thrown one", async () => {
  const fixture = createFixture();
  await fixture.service.put({ ...reference(), dueAt });
  fixture.host.inspect = async () => {
    const [[key, record] = assert.fail("nothing is scheduled")] = [...fixture.schedules.records];
    fixture.schedules.records.set(key, { ...record, state: DefinitionScheduleState.Missed });
    throw new Error("inspection lost");
  };
  fixture.host.failNextDeleteAfterSuccess = true;

  await assert.rejects(fixture.service.reconcileSchedule(reference()), /delete response lost/u);
  assert.deepEqual(fixture.failures.map(String), ["Error: inspection lost"]);
});

test("restart completes terminal cleanup after a successful delete response is lost", async () => {
  const fixture = createFixture();
  fixture.host.createResults.push({
    phase: DefinitionScheduleHostPhase.Started,
    processInstanceId: instanceId,
    processLocator: "bpmn-process-work-v1:opaque-workflow",
  });
  fixture.host.failNextDeleteAfterSuccess = true;

  assert.equal((await fixture.service.put({ ...reference(), dueAt })).schedule.status, DefinitionScheduleState.Started, "what the engine did not answer changes nothing about the start");
  assert.deepEqual(fixture.failures.map(String), ["Error: delete response lost"]);
  assert.equal((await fixture.schedules.get(reference()))?.cleanupComplete, false);

  await fixture.restartedService().reconcileAll({ reportFailure: assert.ifError });

  assert.equal((await fixture.schedules.get(reference()))?.cleanupComplete, true);
  assert.equal(fixture.host.deleteCalls.length, 2);
});

test("a start recovers every schedule but the one whose row does not decode, which it reports", async () => {
  const fixture = createFixture();
  await fixture.service.put({ ...reference(), dueAt });
  fixture.host.failNextPause = true;
  await assert.rejects(fixture.service.delete(reference()), /pause crash/u);
  const undecodable = new TypeError("the row does not decode");
  fixture.schedules.undecodable = { reference: { ...reference(), scheduleId: "broken" }, error: undecodable };

  const reported: unknown[] = [];
  await fixture.restartedService().reconcileAll({ reportFailure: (error) => reported.push(error) });

  assert.deepEqual(reported, [undecodable]);
  assert.equal((await fixture.schedules.get(reference()))?.state, DefinitionScheduleState.Cancelled);
});

/** Whoever waits is told after `waits` that the time is over; what goes on then is in `going`. */
function impatient(waits: () => Promise<unknown>) {
  const going: Promise<unknown>[] = [];
  const inPersonsTime: InPersonsTime = async (work, late) => {
    const working = work(Infinity);
    going.push(working.catch(() => undefined));
    const isLate = Symbol("late");
    const first = await Promise.race([working, waits().then(() => isLate)]);
    return typeof first === "symbol" ? late() : first as Awaited<typeof working>;
  };
  return { inPersonsTime, going };
}
/** How the connection to Temporal ends a request that nobody answered (gRPC UNAVAILABLE). */
const connectionLost = (message: string): Error => Object.assign(new Error(message), { code: 14, details: message, metadata: {} });
const unanswered = (isStored: boolean, cause?: RegExp) => (error: unknown): boolean => error instanceof DefinitionScheduleUnansweredError
  && (error.record !== null) === isStored && (cause === undefined ? error.cause === undefined : cause.test(String(error.cause)));

test("an engine that fails to answer is told as such, with whether the planned start is stored", async () => {
  const fixture = createFixture();
  fixture.host.occurrencesOnce = async () => { throw connectionLost("dates lost"); };
  await assert.rejects(fixture.service.put({ ...reference(), dueAt }), unanswered(false, /dates lost/u));
  assert.equal(await fixture.schedules.get(reference()), null);
  const { createOrCompare, inspect } = fixture.host;
  fixture.host.createOrCompare = async () => { throw connectionLost("creation lost"); };
  await assert.rejects(fixture.service.put({ ...reference(), dueAt }), unanswered(true, /creation lost/u));
  fixture.host.createOrCompare = createOrCompare;
  assert.equal((await fixture.service.put({ ...reference(), dueAt })).schedule.status, DefinitionScheduleState.Scheduled);
  fixture.host.inspect = async () => { throw connectionLost("inspection lost"); };
  await assert.rejects(fixture.service.list(reference()), unanswered(true, /inspection lost/u));
  fixture.host.inspect = inspect;
  assert.deepEqual(fixture.failures, [], "the route tells them, which knows the request");
});

test("a planned start that is stored goes on once its person was told that its end is open, and a failure of it then is reported", async () => {
  const gate = Promise.withResolvers<void>();
  const stored = Promise.withResolvers<void>();
  const { inPersonsTime, going } = impatient(async () => await stored.promise);
  const fixture = createFixture(timerDefinition(), inPersonsTime);
  const { createOrCompare } = fixture.host;
  fixture.host.createOrCompare = async (request) => {
    stored.resolve();
    await gate.promise;
    return await createOrCompare.call(fixture.host, request);
  };
  await assert.rejects(fixture.service.put({ ...reference(), dueAt }), unanswered(true));
  assert.equal((await fixture.schedules.get(reference()))?.state, DefinitionScheduleState.CreatingHost);
  gate.resolve();
  await Promise.all(going);
  assert.deepEqual([(await fixture.schedules.get(reference()))?.state, fixture.host.createCalls.length], [DefinitionScheduleState.Scheduled, 1]);
  const lost = Promise.withResolvers<void>();
  fixture.host.inspect = async () => {
    await lost.promise;
    throw connectionLost("inspection lost");
  };
  await assert.rejects(fixture.service.get(reference()), unanswered(true));
  lost.resolve();
  await Promise.all(going);
  assert.deepEqual(fixture.failures.map(String), ["Error: inspection lost"]);
});

test("a planned start that has its outcome by the time its person is told something is told with it", async () => {
  const over = Promise.withResolvers<void>();
  const { inPersonsTime } = impatient(async () => await over.promise);
  const fixture = createFixture(timerDefinition(), inPersonsTime);
  await fixture.service.put({ ...reference(), dueAt });
  fixture.host.delete = async () => {
    over.resolve();
    return await new Promise<never>(() => undefined);
  };
  assert.equal((await fixture.service.delete(reference()))?.status, DefinitionScheduleState.Cancelled);
});

/** A planned start whose creation the engine never answers: `meanwhile` happens before whoever planned it is told something. */
async function plannedLate(meanwhile: (fixture: ReturnType<typeof createFixture>) => Promise<unknown>, cause?: Error) {
  const told = Promise.withResolvers<void>();
  const { inPersonsTime } = impatient(async () => await told.promise);
  const fixture = createFixture(timerDefinition(), inPersonsTime);
  fixture.host.createOrCompare = async () => {
    await meanwhile(fixture);
    if (cause !== undefined) throw cause;
    told.resolve();
    return await new Promise<never>(() => undefined);
  };
  return { fixture, answer: fixture.service.put({ ...reference(), dueAt }) };
}

test("a planned start that somebody cancels while it waits for the engine is told as it stands then", async () => {
  for (const cause of [undefined, connectionLost("creation lost")]) {
    const { answer } = await plannedLate((fixture) => fixture.schedules.requestCancellation(reference()), cause);
    await assert.rejects(answer, (error: unknown) => unanswered(true, cause && /creation lost/u)(error)
      && (error as DefinitionScheduleUnansweredError).record?.state === DefinitionScheduleState.Cancelling);
  }
});

test("a planned start that is taken away while it waits for the engine is not told as stored", async () => {
  for (const cause of [undefined, connectionLost("creation lost")]) {
    for (const another of [false, true]) {
      const { answer, fixture } = await plannedLate(async ({ schedules }) => {
        const [[key, record] = assert.fail("nothing is stored")] = [...schedules.records];
        schedules.records.delete(key);
        if (another) schedules.records.set(key, { ...record, dueAt: "2026-08-12T12:00:01.250Z" });
      }, cause);
      await assert.rejects(answer, conflictOf(DefinitionScheduleConflict.Removed));
      assert.deepEqual(fixture.failures, cause === undefined ? [] : [cause]);
    }
  }
});

test("a cancellation whose planned start is taken away while it waits for the engine finds none", async () => {
  const told = Promise.withResolvers<void>();
  const { inPersonsTime } = impatient(async () => await told.promise);
  const fixture = createFixture(timerDefinition(), inPersonsTime);
  await fixture.service.put({ ...reference(), dueAt });
  fixture.host.pause = async () => {
    fixture.schedules.records.clear();
    told.resolve();
    return await new Promise<never>(() => undefined);
  };
  assert.equal(await fixture.service.delete(reference()), null);
});

test("a fault of the program and credentials that the engine refuses are told as such, except of a wish that is stored, which is told as stored", async () => {
  for (const fault of [new TypeError("a fault"), Object.assign(new Error("refused"), { code: 16, details: "unauthorized", metadata: {} })]) {
    const isFault = (error: unknown): boolean => error === fault;
    const isStored = (state: DefinitionScheduleState) => (error: unknown): boolean =>
      error instanceof DefinitionScheduleUnansweredError && error.record?.state === state && error.cause === fault;
    const fixture = createFixture();
    fixture.host.occurrencesOnce = async () => { throw fault; };
    await assert.rejects(fixture.service.put({ ...reference(), dueAt }), isFault);
    fixture.host.createOrCompare = async () => { throw fault; };
    await assert.rejects(fixture.service.put({ ...reference(), dueAt }), isStored(DefinitionScheduleState.CreatingHost));
    await assert.rejects(fixture.service.get(reference()), isFault);
    await assert.rejects(fixture.service.list(reference()), isFault);
    fixture.host.hold = async () => { throw fault; };
    await assert.rejects(fixture.service.delete(reference()), isStored(DefinitionScheduleState.Cancelling));
  }
});

test("a changed occurrence under one public key conflicts without a Schedule host call", async () => {
  const fixture = createFixture();
  await fixture.service.put({ ...reference(), dueAt });
  fixture.host.scheduleCalls.length = 0;

  await assert.rejects(
    fixture.service.put({
      ...reference(),
      dueAt: "2026-08-11T13:00:01.250Z",
    }),
    conflictOf(DefinitionScheduleConflict.IdUsed),
  );
  assert.deepEqual(fixture.host.scheduleCalls, []);
});

test("binds the engine's occurrence and the instance identity it starts, and forwards the immutable binding", async () => {
  const fixture = createFixture();

  const result = await fixture.service.put({ ...reference(), dueAt });

  assert.equal(result.schedule.dueAt, dueAt);
  assert.deepEqual(fixture.host.occurrenceCalls.map(({ from, limit }) => ({ from, limit })), [{ from: dueAt, limit: 1 }]);
  assert.equal((await fixture.schedules.get(reference()))?.identity.processInstanceId, instanceId);
  assert.equal(fixture.host.createCalls[0]?.dueAt, dueAt);
  assert.equal(fixture.host.createCalls[0]?.processInstanceId, instanceId);
  assert.deepEqual(fixture.host.createCalls[0]?.timerStart, {
    startEventId: "TimerStart",
    durationMs: 1_000,
  });
  assert.equal(fixture.host.createCalls[0]?.definition.version, 1);
});

test("rejects malformed, noncanonical, and past due instants before host entry", async () => {
  for (const candidate of [
    "not-an-instant",
    "2026-08-11T12:00:01Z",
    "2026-08-11T12:00:00.000+00:00",
    "2026-08-11T11:58:00.000Z",
  ]) {
    const fixture = createFixture();
    await assert.rejects(
      fixture.service.put({ ...reference(), dueAt: candidate }),
      (error: unknown) => error instanceof DefinitionScheduleValidationError,
    );
    assert.equal(fixture.host.validationCalls.length, 0, candidate);
    assert.deepEqual(fixture.host.scheduleCalls, [], candidate);
  }
});

test("an instant the engine lists no occurrence at, or a version it refuses, reserves nothing", async () => {
  for (const listed of [
    { kind: "listed", occurrences: [] },
    { kind: "listed", occurrences: [{ dueAt: "2026-08-11T13:00:01.250Z", processInstanceId: "timer:later" }] },
    { kind: "refused", code: "definition-not-deployed", evidence: "pending registration" },
  ] as const) {
    const fixture = createFixture();
    fixture.host.occurrenceResults.push(listed);
    await assert.rejects(
      fixture.service.put({ ...reference(), dueAt }),
      (error: unknown) => error instanceof DefinitionScheduleValidationError,
    );
    assert.deepEqual(fixture.host.scheduleCalls, []);
    assert.equal(await fixture.schedules.get(reference()), null);
  }
});

test("a request that loses the engine's population answers with the schedule another request stored meanwhile, and otherwise speaks for itself alone", async () => {
  const fixture = createFixture();
  const gone = new DiagnosedFailure(FailureDiagnosis.EnginePopulationGone);
  fixture.host.occurrencesOnce = async () => { throw gone; };
  await assert.rejects(fixture.service.put({ ...reference(), dueAt }), (error: unknown) => error instanceof StartKeptBackError && error.start === KeptBackStart.Unknown);
  assert.equal(await fixture.schedules.get(reference()), null);

  fixture.host.occurrencesOnce = async () => {
    await fixture.service.put({ ...reference(), dueAt });
    throw gone;
  };
  const { created, schedule } = await fixture.service.put({ ...reference(), dueAt });
  assert.deepEqual([created, schedule.status], [false, DefinitionScheduleState.Scheduled]);
});

test("a second schedule identity of an occurrence already scheduled conflicts", async () => {
  const fixture = createFixture();
  await fixture.service.put({ ...reference(), dueAt });
  fixture.host.scheduleCalls.length = 0;

  await assert.rejects(
    fixture.service.put({ ...reference(), scheduleId: "schedule-2", dueAt }),
    conflictOf(DefinitionScheduleConflict.DateHeld),
  );
  assert.deepEqual(fixture.host.scheduleCalls, []);
  assert.equal(await fixture.schedules.get({ ...reference(), scheduleId: "schedule-2" }), null);
});

test("a Timer Start without a resolved delay is scheduled by the engine's occurrence", async () => {
  const unresolved = timerDefinition();
  const fixture = createFixture({
    ...unresolved,
    startCapabilities: { messageStarts: [], timerStarts: [{ startEventId: "TimerStart", durationMs: null }] },
  });

  const result = await fixture.service.put({ ...reference(), dueAt });

  assert.equal(result.schedule.status, DefinitionScheduleState.Scheduled);
  assert.deepEqual(result.schedule.timerStart, { startEventId: "TimerStart", durationMs: null });
});

test("lists the engine's occurrences from now by default, without reserving anything", async () => {
  const fixture = createFixture();

  const listed = await fixture.service.occurrences({ processId: "Process_Timer", version: 1 }, null, 3);

  assert.deepEqual(listed.occurrences, [{ dueAt }]);
  assert.deepEqual(listed.timerStart, { startEventId: "TimerStart", durationMs: 1_000 });
  assert.deepEqual(fixture.host.occurrenceCalls.map(({ from, limit }) => ({ from, limit })),
    [{ from: "2026-08-11T11:59:00.000Z", limit: 3 }]);
  assert.deepEqual(fixture.host.scheduleCalls, []);
  assert.equal(await fixture.schedules.get(reference()), null);
});

test("a refused firing is terminal, cleaned up, and public with the engine's code", async () => {
  const fixture = createFixture();
  await fixture.service.put({ ...reference(), dueAt });
  fixture.host.inspectResults.push({ phase: DefinitionScheduleHostPhase.Refused, code: "timer-start-superseded" });

  const refused = await fixture.service.get(reference());

  assert.deepEqual(refused && { status: refused.status, instance: refused.instance, refusal: "refusal" in refused ? refused.refusal : null },
    { status: DefinitionScheduleState.Refused, instance: null, refusal: "timer-start-superseded" });
  const stored = await fixture.schedules.get(reference());
  assert.equal(stored?.cleanupComplete, true);
  assert.equal(stored?.processLocator, null);
  await assert.rejects(
    fixture.service.delete(reference()),
    conflictOf(DefinitionScheduleConflict.PastCancelling),
  );
});

test("an unanswered firing keeps the schedule scheduled, and a cancellation it won conflicts until it answers", async () => {
  const fixture = createFixture();
  await fixture.service.put({ ...reference(), dueAt });
  fixture.host.inspectResults.push({ phase: DefinitionScheduleHostPhase.Firing, paused: false });
  assert.equal((await fixture.service.get(reference()))?.status, DefinitionScheduleState.Scheduled);

  fixture.host.pauseResults.push({ phase: DefinitionScheduleHostPhase.Firing, paused: true });
  await assert.rejects(
    fixture.service.delete(reference()),
    conflictOf(DefinitionScheduleConflict.PastCancelling),
  );
  assert.equal((await fixture.schedules.get(reference()))?.state, DefinitionScheduleState.Cancelling);
  // The conflict changed nothing public: item GET and the list still answer what they answered before the DELETE.
  fixture.host.pauseResults.push({ phase: DefinitionScheduleHostPhase.Firing, paused: true });
  assert.equal((await fixture.service.get(reference()))?.status, DefinitionScheduleState.Scheduled);
  fixture.host.pauseResults.push({ phase: DefinitionScheduleHostPhase.Firing, paused: true });
  assert.deepEqual((await fixture.service.list({ processId: "Process_Timer", version: 1 })).schedules.map((schedule) => schedule.status),
    [DefinitionScheduleState.Scheduled]);

  fixture.host.pauseResults.push({
    phase: DefinitionScheduleHostPhase.Started,
    processInstanceId: instanceId,
    processLocator: "bpmn-process-work-v1:opaque-fired",
  });
  await fixture.restartedService().reconcileAll({ reportFailure: assert.ifError });
  assert.equal((await fixture.schedules.get(reference()))?.state, DefinitionScheduleState.Started);
});

test("a started instance other than the occurrence's is an integrity failure", async () => {
  const fixture = createFixture();
  await fixture.service.put({ ...reference(), dueAt });
  fixture.host.inspectResults.push({
    phase: DefinitionScheduleHostPhase.Started,
    processInstanceId: "timer:another-instance",
    processLocator: "bpmn-process-work-v1:opaque-other",
  });

  assert.equal((await fixture.service.get(reference()))?.status, definitionScheduleUnconfirmed);
  assert.equal((await fixture.schedules.get(reference()))?.state, DefinitionScheduleState.Scheduled);
});

test("rechecks a future due instant after asynchronous definition validation", async () => {
  const fixture = createFixture();
  fixture.host.beforeValidationResult = () => fixture.setNow(dueAt);

  await assert.rejects(
    fixture.service.put({ ...reference(), dueAt }),
    (error: unknown) => error instanceof DefinitionScheduleValidationError,
  );

  assert.equal(fixture.host.validationCalls.length, 1);
  assert.deepEqual(fixture.host.scheduleCalls, []);
  assert.equal(await fixture.schedules.get(reference()), null);
});

test("started host action wins a cancellation race and remains privately addressed", async () => {
  const fixture = createFixture();
  await fixture.service.put({ ...reference(), dueAt });
  fixture.host.pauseResults.push({
    phase: DefinitionScheduleHostPhase.Started,
    processInstanceId: instanceId,
    processLocator: "bpmn-process-work-v1:opaque-race-workflow",
  });

  await assert.rejects(
    fixture.service.delete(reference()),
    conflictOf(DefinitionScheduleConflict.PastCancelling),
  );
  const stored = await fixture.schedules.get(reference());
  assert.equal(stored?.state, DefinitionScheduleState.Started);
  assert.equal(
    stored?.processLocator,
    "bpmn-process-work-v1:opaque-race-workflow",
  );
  const visible = await fixture.service.get(reference());
  assert.equal(visible?.status, DefinitionScheduleState.Started);
  assert.doesNotMatch(JSON.stringify(visible), /opaque-race/u);
});

test("requires pause-confirmed pending before cancellation can become cancelled", async () => {
  const fixture = createFixture();
  await fixture.service.put({ ...reference(), dueAt });
  fixture.host.pauseResults.push({
    phase: DefinitionScheduleHostPhase.Pending,
    paused: false,
  });

  await assert.rejects(
    fixture.service.delete(reference()),
    (error: unknown) => error instanceof DefinitionScheduleNotInForceError && error.cause instanceof DefinitionScheduleIntegrityError,
  );
  assert.equal(
    (await fixture.schedules.get(reference()))?.state,
    DefinitionScheduleState.Cancelling,
  );
});

test("divergent scheduled host is integrity failure and is never recreated", async () => {
  const fixture = createFixture();
  await fixture.service.put({ ...reference(), dueAt });
  fixture.host.createCalls.length = 0;
  fixture.host.inspectResults.push({
    phase: DefinitionScheduleHostPhase.IntegrityFailure,
    evidence: "host Schedule is missing or divergent",
  });

  assert.equal((await fixture.service.get(reference()))?.status, definitionScheduleUnconfirmed);
  assert.deepEqual(fixture.host.createCalls, []);
  assert.equal(
    (await fixture.schedules.get(reference()))?.state,
    DefinitionScheduleState.Scheduled,
  );
});

test("a schedule whose outcome nobody can tell any more leaves the others of its version readable", async () => {
  const fixture = createFixture();
  await fixture.service.put({ ...reference(), dueAt });
  fixture.host.occurrenceResults.push({ kind: "listed", occurrences: [{ dueAt: "2026-08-11T12:00:02.250Z", processInstanceId: "timer:later" }] });
  await fixture.service.put({ ...reference(), scheduleId: "schedule-2", dueAt: "2026-08-11T12:00:02.250Z" });
  const forgotten = { phase: DefinitionScheduleHostPhase.OutcomeUnknown, evidence: "No Temporal Schedule holds the identifier.", firingFailed: false };
  const statuses = async () => (await fixture.service.list(reference())).schedules.map(({ scheduleId, status }) => [scheduleId, status]);

  fixture.host.inspectResults.push(forgotten);
  assert.deepEqual(await statuses(), [["schedule-1", definitionScheduleUnconfirmed], ["schedule-2", DefinitionScheduleState.Scheduled]], "its instant is still to come");
  fixture.failures.length = 0;
  fixture.setNow(dueAt);
  fixture.host.inspectResults.push(forgotten);
  assert.deepEqual(await statuses(), [["schedule-1", definitionScheduleOutcomeUnknown], ["schedule-2", DefinitionScheduleState.Scheduled]]);
  const told = () => fixture.failures.map((error) => error instanceof DiagnosedFailure ? [error.diagnosis, error.processInstanceId] : error);
  assert.deepEqual(told(), [[FailureDiagnosis.PlannedStartForgotten, instanceId]], "the operator log says why, and of which instance");
  assert.equal((await fixture.schedules.get(reference()))?.state, DefinitionScheduleState.Scheduled);
  assert.deepEqual(await statuses(), [["schedule-1", DefinitionScheduleState.Scheduled], ["schedule-2", DefinitionScheduleState.Scheduled]],
    "nothing is concluded from one answer: the next one is asked for anew");
});

for (const [what, answer, status, diagnosis] of [
  ["whose ID another installation holds", { phase: DefinitionScheduleHostPhase.IdTaken }, definitionScheduleIdTaken, FailureDiagnosis.PlannedStartIdTaken],
  ["that the deployment does not serve", { phase: DefinitionScheduleHostPhase.Unserved, evidence: "private: no such capability" }, definitionScheduleUnserved, FailureDiagnosis.PlannedStartUnserved],
  ["that does not fit the engine's", { phase: DefinitionScheduleHostPhase.IntegrityFailure, evidence: "private: divergent" }, definitionScheduleUnconfirmed, FailureDiagnosis.PlannedStartUnconfirmed],
] as const) {
  test(`a schedule ${what} is told so in its place and leaves the others of its version readable`, async () => {
    const fixture = createFixture();
    await fixture.service.put({ ...reference(), dueAt });
    fixture.host.occurrenceResults.push({ kind: "listed", occurrences: [{ dueAt: "2026-08-11T12:00:02.250Z", processInstanceId: "timer:later" }] });
    await fixture.service.put({ ...reference(), scheduleId: "schedule-2", dueAt: "2026-08-11T12:00:02.250Z" });
    fixture.host.inspectResults.push(answer);
    const { schedules: listed } = await fixture.service.list(reference());
    assert.deepEqual(listed.map((entry) => [entry.scheduleId, entry.status, "cancelling" in entry && entry.cancelling]),
      [["schedule-1", status, false], ["schedule-2", DefinitionScheduleState.Scheduled, false]]);
    assert.doesNotMatch(JSON.stringify(listed), /private/u);
    assert.deepEqual(fixture.failures.map((error) => error instanceof DiagnosedFailure ? [error.diagnosis, error.processInstanceId] : error), [[diagnosis, instanceId]]);
    assert.equal((await fixture.schedules.get(reference()))?.state, DefinitionScheduleState.Scheduled, "told and not stored");
  });
}

test("a schedule that has its outcome keeps it while its stored file cannot be read, and hides no other", async () => {
  const fixture = createFixture();
  await fixture.service.put({ ...reference(), dueAt });
  fixture.host.deleteResults.push(false);
  assert.equal((await fixture.service.delete(reference()))?.status, DefinitionScheduleState.Cancelled);
  fixture.loseArtifacts();
  const failed = fixture.failures.length;
  assert.deepEqual((await fixture.service.list(reference())).schedules.map(({ status }) => status), [DefinitionScheduleState.Cancelled]);
  assert.equal(fixture.failures.length, failed + 1);
  assert.equal(fixture.failures.at(-1) instanceof DefinitionArtifactIntegrityError, true, "the operator log is told what keeps it from being cleaned up");
});

test("a start of the platform tells an unknown outcome once, with its reason", async () => {
  const fixture = createFixture();
  await fixture.service.put({ ...reference(), dueAt });
  fixture.setNow(dueAt);
  fixture.host.inspectResults.push({ phase: DefinitionScheduleHostPhase.OutcomeUnknown, evidence: "closed as FAILED", firingFailed: true });
  const reported: unknown[] = [];
  await fixture.restartedService().reconcileAll({ reportFailure: (error: unknown) => { reported.push(error); } });
  assert.deepEqual([...reported, ...fixture.failures].map((error) => error instanceof DiagnosedFailure && error.diagnosis), [FailureDiagnosis.PlannedStartFailed]);
});

test("rejection while recompiling stored admitted bytes is integrity failure", async () => {
  const fixture = createFixture();
  fixture.host.validationResults.push({
    status: "rejected",
    evidence: "stored admitted bytes no longer compile",
  });

  await assert.rejects(
    fixture.service.put({ ...reference(), dueAt }),
    (error: unknown) => error instanceof DefinitionScheduleIntegrityError,
  );
  assert.deepEqual(fixture.host.scheduleCalls, []);
  assert.equal(await fixture.schedules.get(reference()), null);
});

test("reconciliation uses the snapshotted definition and never resolves latest", async () => {
  const fixture = createFixture();
  await fixture.service.put({ ...reference(), dueAt });
  assert.equal(fixture.definitions.gets, 1);

  await fixture.service.get(reference());

  assert.equal(fixture.definitions.gets, 1);
  assert.equal(fixture.host.inspectCalls[0]?.definition.version, 1);
});

test("missing exact definition remains distinct from validation failure", async () => {
  const fixture = createFixture();
  fixture.definitions.missing = true;

  await assert.rejects(
    fixture.service.put({ ...reference(), dueAt }),
    (error: unknown) => error instanceof DefinitionScheduleNotFoundError,
  );
  assert.equal(fixture.host.validationCalls.length, 0);
  assert.deepEqual(fixture.host.scheduleCalls, []);
});

function createFixture(definition: DefinitionMetadata = timerDefinition(), inPersonsTime: InPersonsTime = withoutPerson) {
  const definitions = new MemoryDefinitionRepository(definition);
  const schedules = new MemoryScheduleRepository();
  const host = new MemoryHost(definition);
  const artifacts: ExactArtifactStore = {
    put: async () => ({ status: "stored" }),
    get: async () => isLost ? null : Uint8Array.from(bytes),
  };
  let isLost = false;
  let now = Date.parse("2026-08-11T11:59:00.000Z");
  const confirmedPublications: Array<Readonly<{
    instance: Readonly<{ processInstanceId: string; definition: DefinitionMetadata }>;
    locator: string;
  }>> = [];
  const confirmedInstances = new ConfirmedProcessInstancePublicationService({
    reportFailure: () => undefined,
    repository: new InMemoryConfirmedProcessInstanceRepository(),
    operate: { recordConfirmedProcessInstance: async () => undefined },
    work: {
      recordConfirmedProcessInstance: async (publication) => {
        confirmedPublications.push(structuredClone(publication));
      },
    },
  });
  const failures: unknown[] = [];
  const dependencies = {
    reportFailure: (error: unknown) => {
      failures.push(error);
      throw new Error("no schedule may depend on its report");
    },
    inPersonsTime,
    artifacts,
    definitions,
    schedules,
    host,
    identities: {
      hostScheduleId: (selected: DefinitionScheduleReference) => `host-${selected.scheduleId}`,
    },
    now: () => now,
    confirmedInstances,
    locators: {
      canonicalLocator: () => {
        throw new Error("Schedule must not mint a canonical Process locator");
      },
    },
  } as const;
  const service = new DefinitionScheduleService(dependencies);
  return {
    service,
    definitions,
    schedules,
    host,
    confirmedPublications,
    failures,
    setNow: (value: string) => {
      now = Date.parse(value);
    },
    loseArtifacts: () => { isLost = true; },
    restartedService: () => new DefinitionScheduleService(dependencies),
  };
}

function timerDefinition(): DefinitionMetadata {
  return {
    processId: "Process_Timer",
    version: 1,
    source: {
      kind: "bpmnSource",
      id: "timer-source",
      sha256: "1".repeat(64),
      byteLength: bytes.byteLength,
      declaredEncoding: null,
      decodedAs: "UTF-8",
    },
    semanticProfile: "timer-profile",
    startCapabilities: {
      messageStarts: [],
      timerStarts: [{ startEventId: "TimerStart", durationMs: 1_000 }],
    },
    sourceOverlay: null,
  };
}

function reference(): DefinitionScheduleReference {
  return { processId: "Process_Timer", version: 1, scheduleId: "schedule-1" };
}

class MemoryDefinitionRepository implements DefinitionRepository {
  readonly value: DefinitionMetadata;
  gets = 0;
  missing = false;

  constructor(value: DefinitionMetadata) {
    this.value = value;
  }
  async allocateNext(_metadata: NewDefinitionMetadata): Promise<DefinitionMetadata> {
    throw new Error("not used");
  }
  async listLatest(): Promise<ReadonlyArray<DefinitionMetadata>> {
    return [this.value];
  }
  async decisionsElsewhere(): Promise<readonly []> {
    return [];
  }

  async decisionFiles(): Promise<readonly []> {
    return [];
  }

  async listVersions(
    _processId: string,
  ): Promise<ReadonlyArray<DefinitionMetadata>> {
    return [this.value];
  }
  async get(selected: DefinitionReference): Promise<DefinitionMetadata | null> {
    this.gets += 1;
    if (this.missing) {
      return null;
    }
    return selected.processId === this.value.processId &&
      selected.version === this.value.version
      ? this.value
      : null;
  }
}

const conflictOf = (conflict: DefinitionScheduleConflict) => (error: unknown): boolean =>
  error instanceof DefinitionScheduleConflictError && error.conflict === conflict;

class MemoryScheduleRepository implements DefinitionScheduleRepository {
  readonly records = new Map<string, DefinitionScheduleRecord>();
  beforeFirstCreatingHost: (() => Promise<void>) | null = null;
  undecodable: Readonly<{ reference: DefinitionScheduleReference; error: Error }> | null = null;

  async reserve(
    value: NewDefinitionScheduleRecord,
  ): Promise<DefinitionScheduleReservation> {
    const key = scheduleKey(value.reference);
    const found = this.records.get(key);
    if (found !== undefined) {
      return { inserted: false, record: found };
    }
    if ([...this.records.values()].some((held) => held.identity.processInstanceId === value.identity.processInstanceId && held.state !== DefinitionScheduleState.Cancelled)) {
      throw new DefinitionScheduleConflictError("the occurrence is already scheduled", DefinitionScheduleConflict.DateHeld, null);
    }
    const record: DefinitionScheduleRecord = {
      ...structuredClone(value),
      state: DefinitionScheduleState.Creating,
      cleanupComplete: false,
      cancellationOrigin: null,
      processLocator: null,
      refusalCode: null,
    };
    this.records.set(key, record);
    return { inserted: true, record: structuredClone(record) };
  }

  async get(
    selected: DefinitionScheduleReference,
  ): Promise<DefinitionScheduleRecord | null> {
    if (this.undecodable !== null && scheduleKey(this.undecodable.reference) === scheduleKey(selected)) throw this.undecodable.error;
    return structuredClone(this.records.get(scheduleKey(selected)) ?? null);
  }

  async listForDefinition(
    selected: DefinitionReference,
  ): Promise<ReadonlyArray<DefinitionScheduleRecord>> {
    return [...this.records.values()]
      .filter(({ reference: item }) =>
        item.processId === selected.processId && item.version === selected.version)
      .sort((left, right) => compareStrings(
        left.reference.scheduleId,
        right.reference.scheduleId,
      ))
      .map((record) => structuredClone(record));
  }

  async listForReconciliation(): Promise<ReadonlyArray<DefinitionScheduleReference>> {
    return [this.undecodable, ...this.records.values()].flatMap((held) => held === null ? [] : [{ ...held.reference }]);
  }

  async compareAndSet(
    judged: DefinitionScheduleRecord,
    transition: DefinitionScheduleTransition,
  ): Promise<DefinitionScheduleRecord | null> {
    if (
      judged.state === DefinitionScheduleState.Creating &&
      transition.state === DefinitionScheduleState.CreatingHost &&
      this.beforeFirstCreatingHost !== null
    ) {
      const hook = this.beforeFirstCreatingHost;
      this.beforeFirstCreatingHost = null;
      await hook();
    }
    const key = scheduleKey(judged.reference);
    if (!isDeepStrictEqual(this.records.get(key), judged)) {
      return null;
    }
    const next = { ...judged, ...transition };
    this.records.set(key, next);
    return structuredClone(next);
  }

  async requestCancellation(
    selected: DefinitionScheduleReference,
  ): Promise<DefinitionScheduleRecord | null> {
    const current = this.records.get(scheduleKey(selected));
    if (current === undefined) {
      return null;
    }
    switch (current.state) {
      case DefinitionScheduleState.Creating:
        return this.replace(current, {
          state: DefinitionScheduleState.Cancelled,
          cleanupComplete: true,
        });
      case DefinitionScheduleState.CreatingHost:
      case DefinitionScheduleState.Scheduled:
        return this.replace(current, {
          state: DefinitionScheduleState.Cancelling,
          cancellationOrigin: current.state,
        });
      default:
        return structuredClone(current);
    }
  }

  async remove(judged: DefinitionScheduleRecord): Promise<boolean> {
    const key = scheduleKey(judged.reference);
    return isDeepStrictEqual(this.records.get(key), judged) && this.records.delete(key);
  }

  private replace(
    current: DefinitionScheduleRecord,
    transition: DefinitionScheduleTransition,
  ): DefinitionScheduleRecord {
    const next = { ...current, ...transition };
    this.records.set(scheduleKey(current.reference), next);
    return structuredClone(next);
  }
}

class MemoryHost implements DefinitionScheduleHost {
  readonly createResults: DefinitionScheduleHostResult[] = [];
  readonly createCalls: DefinitionScheduleHostRequest[] = [];
  readonly inspectCalls: DefinitionScheduleHostRequest[] = [];
  readonly pauseCalls: DefinitionScheduleHostRequest[] = [];
  readonly deleteCalls: DefinitionScheduleHostRequest[] = [];
  readonly scheduleCalls: string[] = [];
  readonly validationCalls: DefinitionScheduleValidationRequest[] = [];
  readonly validationResults: Awaited<ReturnType<
    DefinitionScheduleHost["validateDefinition"]
  >>[] = [];
  readonly inspectResults: DefinitionScheduleHostResult[] = [];
  readonly pauseResults: DefinitionScheduleHostResult[] = [];
  readonly occurrenceCalls: DefinitionTimerOccurrencesHostRequest[] = [];
  readonly occurrenceResults: DefinitionTimerOccurrencesHostResult[] = [];
  /** Answers the next question for occurrences instead, once. */
  occurrencesOnce: (() => Promise<never>) | null = null;
  failNextPause = false;
  failNextDeleteAfterSuccess = false;
  readonly deleteResults: boolean[] = [];
  beforeValidationResult: (() => void) | null = null;
  paused = false;

  readonly definition: DefinitionMetadata;

  constructor(definition: DefinitionMetadata) {
    this.definition = definition;
  }

  async validateDefinition(request: DefinitionScheduleValidationRequest) {
    this.validationCalls.push({
      ...request,
      bytes: Uint8Array.from(request.bytes),
    });
    this.beforeValidationResult?.();
    this.beforeValidationResult = null;
    return this.validationResults.shift() ?? {
      status: "accepted" as const,
      source: structuredClone(this.definition.source),
      processId: this.definition.processId,
      semanticProfile: this.definition.semanticProfile,
      startCapabilities: structuredClone(this.definition.startCapabilities),
      sourceOverlay: null,
    };
  }

  async occurrences(request: DefinitionTimerOccurrencesHostRequest): Promise<DefinitionTimerOccurrencesHostResult> {
    this.occurrenceCalls.push(structuredClone(request));
    const once = this.occurrencesOnce;
    this.occurrencesOnce = null;
    if (once !== null) await once();
    return this.occurrenceResults.shift() ?? {
      kind: "listed",
      occurrences: [{ dueAt, processInstanceId: instanceId }]
        .filter((occurrence) => Date.parse(occurrence.dueAt) >= Date.parse(request.from)).slice(0, request.limit),
    };
  }

  async createOrCompare(request: DefinitionScheduleHostRequest) {
    this.scheduleCalls.push("createOrCompare");
    this.createCalls.push(structuredClone(request));
    return this.createResults.shift() ?? {
      phase: DefinitionScheduleHostPhase.Pending,
      paused: false,
    };
  }

  async inspect(request: DefinitionScheduleHostRequest) {
    this.scheduleCalls.push("inspect");
    this.inspectCalls.push(structuredClone(request));
    return this.inspectResults.shift() ?? {
      phase: DefinitionScheduleHostPhase.Pending,
      paused: this.paused,
    } as const;
  }

  async pause(request: DefinitionScheduleHostRequest): Promise<DefinitionScheduleHostResult> {
    this.scheduleCalls.push("pause");
    this.pauseCalls.push(structuredClone(request));
    this.paused = true;
    if (this.failNextPause) {
      this.failNextPause = false;
      throw new Error("pause crash");
    }
    return this.pauseResults.shift() ?? {
      phase: DefinitionScheduleHostPhase.Pending,
      paused: true,
    };
  }

  async hold(): Promise<DefinitionScheduleHostResult> {
    throw new Error("an answered creation is paused, not held");
  }

  async delete(request: DefinitionScheduleHostRequest): Promise<boolean> {
    this.scheduleCalls.push("delete");
    this.deleteCalls.push(structuredClone(request));
    if (this.failNextDeleteAfterSuccess) {
      this.failNextDeleteAfterSuccess = false;
      throw new Error("delete response lost");
    }
    return this.deleteResults.shift() ?? true;
  }
}

function scheduleKey(value: DefinitionScheduleReference): string {
  return `${value.processId}\u0000${value.version}\u0000${value.scheduleId}`;
}

function compareStrings(left: string, right: string): number {
  const leftScalars = Array.from(left, (value) => value.codePointAt(0)!);
  const rightScalars = Array.from(right, (value) => value.codePointAt(0)!);
  for (let index = 0; index < Math.min(leftScalars.length, rightScalars.length); index += 1) {
    const leftScalar = leftScalars[index]!;
    const rightScalar = rightScalars[index]!;
    if (leftScalar !== rightScalar) {
      return leftScalar < rightScalar ? -1 : 1;
    }
  }
  return leftScalars.length - rightScalars.length;
}
