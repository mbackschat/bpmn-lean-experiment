/**
 * Timer start Schedules: an occurrence of the selected Timer start, counted from the registered deployment's deploy
 * time, is fired once through the population, and every read compares the stored Schedule with what the stored
 * definition produces now before reporting its phase and, once the action ran, the firing's verdict.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { timerInstanceId } from "@bpmn-lean/kernel";
import { ChainState, processInstanceWorkflowId, sendLimitEpochMs, sendingBefore, type CommandAnswer, type TimerFiringOutcome } from "@bpmn-lean/temporal-host/host";
import {
  EngineDefinitionCompilationStatus,
  EngineDefinitionScheduleIntegrityCode,
  EngineDefinitionScheduleStatus,
  EngineOpenWorkStatus,
  EngineTimerStartOccurrencesStatus,
  EngineTimerState,
  EngineTimerStatus,
  changeEngineTimer,
  readEngineTimer,
  compileBpmnDefinition,
  createBpmnDefinitionSchedule,
  deleteBpmnDefinitionSchedule,
  engineDefinitionScheduleId,
  engineProcessLocatorForCanonicalProcess,
  holdBpmnDefinitionSchedule,
  inspectBpmnDefinitionSchedule,
  listEngineTimerStartOccurrences,
  observeOpenWork,
  recoverBpmnDefinitionSchedule,
  pauseBpmnDefinitionSchedule,
  type EngineDefinitionScheduleBindingRequest,
  type EngineDefinitionScheduleResult,
  type EngineReservedDefinitionScheduleRequest,
} from "@bpmn-lean/engine-api";

import { deployed, firingWorkflowId, limits, pendingSchedule, scenarioBytes, sha256, standardProfile, testHost, testPopulation, type TestHost } from "./support.ts";

/** The memory host deploys at 1,000 ms, so the PT1S start's one occurrence is due at 2,000 ms. */
const due = 2_000;
const startEvent = "TimerStart_PT1S";

type ScheduleRequest = EngineDefinitionScheduleBindingRequest & EngineReservedDefinitionScheduleRequest;

async function request(host: TestHost, path = "timer-start-event/process.bpmn", version = 1, register = true):
  Promise<ScheduleRequest> {
  const bytes = await scenarioBytes(path);
  const compiled = await compileBpmnDefinition({ bytes, sourceId: "t", profile: standardProfile, limits });
  if (compiled.status !== EngineDefinitionCompilationStatus.Accepted) throw new Error("not admitted");
  const [start] = compiled.capabilities.starts;
  if (start?.schedule == null) throw new Error("no Timer start");
  const built: ScheduleRequest = {
    host,
    bytes,
    sourceId: "t",
    expectedSha256: await sha256(bytes),
    expectedByteLength: bytes.byteLength,
    profile: standardProfile,
    expectedProcessId: compiled.definition.ref.definitionKey,
    version,
    expectedStarts: compiled.capabilities.starts,
    timerStart: { startEventId: start.startEventId, schedule: start.schedule },
    scheduleId: engineDefinitionScheduleId({ processId: compiled.definition.ref.definitionKey, version, scheduleId: "s" }),
    dueAtEpochMs: due,
    processInstanceId: timerInstanceId(version, start.startEventId, due),
    limits,
  };
  return register ? deployed(built) : built;
}

test("creation stores one firing of the occurrence under the registered deployment and reports it pending", async () => {
  const host = testHost();
  const created = await createBpmnDefinitionSchedule(await request(host));
  assert.deepEqual(created, { status: EngineDefinitionScheduleStatus.Pending, paused: false });
  const [stored] = host.schedules.created;
  assert.deepEqual(stored?.firing, {
    population: host.population.population,
    config: { scheduling: "durable", historyEventBudget: null },
    deploymentId: 1,
    startEvent,
    dueMs: due,
  });
  assert.deepEqual(await createBpmnDefinitionSchedule(await request(host)), created);
  assert.equal(host.schedules.created.length, 1);
});

test("an instant that is no occurrence and an unregistered version create no Schedule", async () => {
  const host = testHost();
  const unknown = await createBpmnDefinitionSchedule({ ...await request(host), dueAtEpochMs: due + 1 });
  assert.equal(unknown.status, EngineDefinitionScheduleStatus.Rejected);
  if (unknown.status === EngineDefinitionScheduleStatus.Rejected) assert.equal(unknown.failure.code, "timer-occurrence-unknown");
  const unregistered = await createBpmnDefinitionSchedule(await request(testHost(), undefined, 1, false));
  assert.equal(unregistered.status, EngineDefinitionScheduleStatus.Rejected);
  if (unregistered.status === EngineDefinitionScheduleStatus.Rejected) assert.equal(unregistered.failure.code, "definition-not-deployed");
  assert.deepEqual(host.schedules.created, []);
});

test("occurrences are the kernel's, counted from the deploy time, each with the instance identity it starts", async () => {
  const host = testHost();
  const cycle = await request(host, "open-rows/timer-start-forms/cycle-start.bpmn");
  const hour = 3_600_000;
  const listed = await listEngineTimerStartOccurrences({ ...cycle, fromEpochMs: 1_000 + hour + 1, limit: 2 });
  assert.deepEqual(listed, {
    status: EngineTimerStartOccurrencesStatus.Listed,
    occurrences: [1_000 + 2 * hour, 1_000 + 3 * hour].map((dueAtEpochMs) =>
      ({ dueAtEpochMs, processInstanceId: timerInstanceId(1, "StartEveryHour", dueAtEpochMs) })),
  });
  const once = await listEngineTimerStartOccurrences({ ...await request(testHost()), fromEpochMs: 0, limit: 3 });
  assert.deepEqual(once, {
    status: EngineTimerStartOccurrencesStatus.Listed,
    occurrences: [{ dueAtEpochMs: due, processInstanceId: timerInstanceId(1, startEvent, due) }],
  });
  await assert.rejects(listEngineTimerStartOccurrences({ ...cycle, fromEpochMs: 0, limit: 101 }), RangeError);
});

test("a fired occurrence reports the instance the kernel started under its derived identity", async () => {
  let now = 1_000;
  const host = testHost(undefined, () => now);
  const selected = await request(host);
  await createBpmnDefinitionSchedule(selected);
  await assert.rejects(host.schedules.fire(selected.scheduleId), /not due/);
  now = due;
  await host.schedules.fire(selected.scheduleId);
  const processInstanceId = timerInstanceId(1, startEvent, due);
  assert.deepEqual(await inspectBpmnDefinitionSchedule(selected), {
    status: EngineDefinitionScheduleStatus.Started,
    paused: false,
    processInstanceId,
    locator: engineProcessLocatorForCanonicalProcess(testPopulation, processInstanceId),
  });
  assert.equal((await host.processes.describe(processInstanceWorkflowId(testPopulation, processInstanceId)))?.chain, ChainState.Running,
    "the population started the instance's chain");
  const work = await observeOpenWork({
    host, locator: engineProcessLocatorForCanonicalProcess(testPopulation, processInstanceId), hostingProcessInstanceId: processInstanceId,
  });
  assert.equal(work.status, EngineOpenWorkStatus.Open, "the started instance is observable by its locator");
  const other = await observeOpenWork({
    host, locator: engineProcessLocatorForCanonicalProcess(testPopulation, processInstanceId), hostingProcessInstanceId: "another",
  });
  assert.equal(other.status, EngineOpenWorkStatus.Unknown, "a chain hosting another instance is unknown");
});

for (const first of ["the timer", "the Schedule"]) {
  test(`a Schedule and the version's active timer start one instance for the same date, whose first asker is ${first}`, async () => {
    let now = 1_000;
    const host = testHost(undefined, () => now);
    const selected = await request(host);
    await createBpmnDefinitionSchedule(selected);
    const { expectedSha256, expectedProcessId, version, profile } = selected;
    const timer = { host, startEventId: startEvent, definition: { ref: { definitionKey: expectedProcessId, version, sha256: expectedSha256 }, profile: profile.id, sourceOverlay: null } };
    await changeEngineTimer({ ...timer, state: EngineTimerState.Active, revision: 0 });
    await host.timers.run();
    now = due;
    if (first === "the timer") await host.timers.run();
    await host.schedules.fire(selected.scheduleId);
    await host.timers.run();
    const processInstanceId = timerInstanceId(1, startEvent, due);
    const fired = await inspectBpmnDefinitionSchedule(selected);
    assert.deepEqual([fired.status, "processInstanceId" in fired && fired.processInstanceId], [EngineDefinitionScheduleStatus.Started, processInstanceId]);
    const read = await readEngineTimer(timer);
    assert.ok(read.status === EngineTimerStatus.Known);
    assert.deepEqual([read.timer.state, read.timer.lastStart?.processInstanceId, read.timer.notMade], ["finished", processInstanceId, []]);
  });
}

test("a Schedule of a version a later registration superseded fires and is refused", async () => {
  let now = 1_000;
  const host = testHost(undefined, () => now);
  const first = await request(host);
  await createBpmnDefinitionSchedule(first);
  await request(host, undefined, 2);
  now = due;
  await host.schedules.fire(first.scheduleId);
  const refused = await inspectBpmnDefinitionSchedule(first);
  assert.equal(refused.status, EngineDefinitionScheduleStatus.Refused);
  if (refused.status === EngineDefinitionScheduleStatus.Refused) assert.equal(refused.failure.code, "timer-start-superseded");
});

test("a taken action is firing until its firing answers, and unanswered when no firing is retained", async () => {
  const host = testHost();
  const selected = await request(host);
  host.schedules.stored = (created) => ({
    ...pendingSchedule(created, host.taskQueue),
    remainingActions: 0,
    actionsTaken: 1,
    nextActionEpochMs: [],
    recentWorkflowIds: ["firing-2026-11-09T12:00:01Z"],
  });
  const unanswered = await createBpmnDefinitionSchedule(selected);
  assert.equal(unanswered.status, EngineDefinitionScheduleStatus.OutcomeUnknown);
  if (unanswered.status === EngineDefinitionScheduleStatus.OutcomeUnknown) {
    assert.equal(unanswered.failure.code, EngineDefinitionScheduleIntegrityCode.FiringUnanswered);
  }
  host.schedules.firing = async () => ({ kind: "running" });
  assert.deepEqual(await inspectBpmnDefinitionSchedule(selected), { status: EngineDefinitionScheduleStatus.Firing, paused: false });
});

test("a Schedule read while its action runs is firing, and unanswered for good only once that start cannot be under way", async () => {
  let now = 1_000;
  const host = testHost(undefined, () => now);
  const selected = await request(host);
  await createBpmnDefinitionSchedule(selected);
  now = due;
  // Temporal spends the remaining action before it starts the firing Workflow, and counts it as taken only after.
  host.schedules.stored = (created) => ({ ...pendingSchedule(created, host.taskQueue), remainingActions: 0, nextActionEpochMs: [] });
  assert.deepEqual(await inspectBpmnDefinitionSchedule(selected), { status: EngineDefinitionScheduleStatus.Firing, paused: false });
  now = due + 600_000;
  const lost = await inspectBpmnDefinitionSchedule(selected);
  assert.equal(lost.status, EngineDefinitionScheduleStatus.IntegrityFailure);
  if (lost.status === EngineDefinitionScheduleStatus.IntegrityFailure) {
    assert.equal(lost.failure.code, EngineDefinitionScheduleIntegrityCode.InvalidSchedulePhase);
  }
});

/** Two minutes after its action instant a Schedule can record its firing no longer. */
const late = due + 600_000;

/**
 * Two live Schedules of one date. Temporal gives their firing Workflow's one ID once, so the action of the one that comes
 * second is taken up and counted nowhere, however late it is read (hosted reading of Server 1.31.2, 2027-01-01).
 */
async function twins() {
  const clock = { now: 1_000 };
  const host = testHost(undefined, () => clock.now);
  const first = await request(host);
  const second = { ...first, scheduleId: `${first.scheduleId}-twin` };
  for (const planned of [first, second]) await createBpmnDefinitionSchedule(planned);
  const { stored } = host.schedules;
  host.schedules.stored = (created) => {
    const record = stored(created);
    return record === null || created.scheduleId === first.scheduleId || clock.now < due ? record : { ...record, remainingActions: 0, nextActionEpochMs: [] };
  };
  return { clock, host, first, second };
}

const withoutInstances = (host: TestHost) => ({ ...host, processes: { ...host.processes, describe: async () => null } });

/** What a reading tells where nothing says what became of the date. */
async function assertUnconfirmed(answer: Promise<EngineDefinitionScheduleResult>, why?: string): Promise<void> {
  const told = await answer;
  assert.equal(told.status === EngineDefinitionScheduleStatus.IntegrityFailure && told.failure.code, EngineDefinitionScheduleIntegrityCode.InvalidSchedulePhase, why);
}

test("two Schedules of one date both end as started with its one instance, and the reading changes nothing", async () => {
  const { clock, host, first, second } = await twins();
  clock.now = due;
  await host.schedules.fire(first.scheduleId);
  assert.deepEqual(await inspectBpmnDefinitionSchedule(second), { status: EngineDefinitionScheduleStatus.Firing, paused: false }, "its own start may be under way still");
  clock.now = late;
  host.population.command = async () => assert.fail("a reading starts nothing");
  const before = [[...host.schedules.created], [...host.schedules.paused], [...host.schedules.deleted]];
  for (const planned of [first, second]) {
    const told = await inspectBpmnDefinitionSchedule({ ...planned, host: withoutInstances(host) });
    assert.equal(told.status === EngineDefinitionScheduleStatus.Started && told.processInstanceId, first.processInstanceId, "the firing's own answer, whatever became of the instance");
  }
  assert.deepEqual([host.schedules.created, host.schedules.paused, host.schedules.deleted], before);
});

test("a Schedule whose date the other one's firing is still asking about is firing, however late that is", async () => {
  const { clock, host, second } = await twins();
  clock.now = late + 30 * 24 * 3_600_000;
  const asked: string[] = [];
  host.schedules.firing = async (workflowId) => { asked.push(workflowId); return { kind: "running" }; };
  assert.deepEqual(await inspectBpmnDefinitionSchedule(second), { status: EngineDefinitionScheduleStatus.Firing, paused: false });
  const [created] = host.schedules.created;
  assert.ok(created !== undefined);
  assert.deepEqual(asked, [firingWorkflowId(created)], "the Workflow ID that Temporal gives both actions");
});

test("a date that the population refused the other Schedule is refused for both", async () => {
  const { clock, host, first, second } = await twins();
  await request(host, undefined, 2);
  clock.now = due;
  await host.schedules.fire(first.scheduleId);
  clock.now = late;
  const refused = await inspectBpmnDefinitionSchedule(second);
  assert.equal(refused.status === EngineDefinitionScheduleStatus.Refused && refused.failure.code, "timer-start-superseded");
});

for (const began of [true, false]) {
  test(`a date whose firing failed, was terminated, answered nothing readable or is forgotten is ${began ? "told by its instance" : "not confirmed without one"}`, async () => {
    const { clock, host, first, second } = await twins();
    clock.now = due;
    if (began) await host.schedules.fire(first.scheduleId);
    clock.now = late;
    const outcomes: readonly (TimerFiringOutcome | null)[] = [
      { kind: "failed", evidence: "The firing Workflow closed as FAILED." },
      { kind: "failed", evidence: "The firing Workflow closed as TERMINATED." },
      { kind: "answered", answer: { commandId: "c", resolution: { kind: "other" } } as unknown as CommandAnswer },
      { kind: "answered", answer: undefined as unknown as CommandAnswer },
      null,
    ];
    for (const outcome of outcomes) {
      host.schedules.firing = async () => outcome;
      const why = JSON.stringify(outcome);
      if (!began) await assertUnconfirmed(inspectBpmnDefinitionSchedule(second), why);
      else {
        const told = await inspectBpmnDefinitionSchedule(second);
        assert.equal(told.status === EngineDefinitionScheduleStatus.Started && told.processInstanceId, second.processInstanceId, why);
      }
    }
  });
}

test("a date that Temporal does not answer for is no finding, and the next reading asks again", async () => {
  const { clock, host, first, second } = await twins();
  clock.now = due;
  await host.schedules.fire(first.scheduleId);
  clock.now = late;
  const { firing } = host.schedules;
  host.schedules.firing = () => Promise.reject(new Error("Temporal does not answer"));
  await assert.rejects(inspectBpmnDefinitionSchedule(second), /does not answer/u);
  host.schedules.firing = async () => null;
  const unread = { ...host, processes: { ...host.processes, describe: () => Promise.reject(new Error("Temporal does not answer")) } };
  await assert.rejects(inspectBpmnDefinitionSchedule({ ...second, host: unread }), /does not answer/u, "nor for the instance");
  host.schedules.firing = firing;
  assert.equal((await inspectBpmnDefinitionSchedule(second)).status, EngineDefinitionScheduleStatus.Started);
});

test("a cancellation that came after the date tells the same of it, and stays unconfirmed where nothing tells", async () => {
  const { clock, host, first, second } = await twins();
  clock.now = due;
  await host.schedules.fire(first.scheduleId);
  clock.now = late;
  const { firing } = host.schedules;
  for (const stop of [pauseBpmnDefinitionSchedule, holdBpmnDefinitionSchedule]) {
    host.schedules.firing = firing;
    const told = await stop(second);
    assert.equal(told.status === EngineDefinitionScheduleStatus.Started && told.processInstanceId, second.processInstanceId);
    host.schedules.firing = async () => ({ kind: "running" });
    assert.deepEqual(await stop(second), { status: EngineDefinitionScheduleStatus.Firing, paused: true });
    host.schedules.firing = async () => null;
    await assertUnconfirmed(stop({ ...second, host: withoutInstances(host) }));
  }
  assert.deepEqual(host.schedules.paused, [second.scheduleId], "once, as its cancellation asks, and never the other's");
});

for (const actionsMissed of [0, 1]) {
  test(`a date that its own Schedule ${actionsMissed === 0 ? "came too late for" : "missed"} is missed only where no other one fires or began its instance`, async () => {
    const { clock, host, first, second } = await twins();
    clock.now = due;
    const { stored } = host.schedules;
    host.schedules.stored = (created) => created.scheduleId === first.scheduleId ? stored(created)
      : { ...pendingSchedule(created, host.taskQueue), actionsMissed, nextActionEpochMs: [] };
    assert.deepEqual(await inspectBpmnDefinitionSchedule(second), { status: EngineDefinitionScheduleStatus.Missed, paused: false });
    const { firing } = host.schedules;
    host.schedules.firing = async () => ({ kind: "running" });
    assert.deepEqual(await inspectBpmnDefinitionSchedule(second), { status: EngineDefinitionScheduleStatus.Firing, paused: false },
      "its instance can still begin");
    host.schedules.firing = firing;
    await host.schedules.fire(first.scheduleId);
    for (const reader of [host, withoutInstances(host)]) {
      const told = await inspectBpmnDefinitionSchedule({ ...second, host: reader });
      assert.equal(told.status === EngineDefinitionScheduleStatus.Started && told.processInstanceId, second.processInstanceId);
    }
    host.schedules.firing = () => Promise.reject(new Error("Temporal does not answer"));
    await assert.rejects(inspectBpmnDefinitionSchedule(second), /does not answer/u, "nor for the firing");
    host.schedules.firing = async () => null;
    const unread = { ...host, processes: { ...host.processes, describe: () => Promise.reject(new Error("Temporal does not answer")) } };
    await assert.rejects(inspectBpmnDefinitionSchedule({ ...second, host: unread }), /does not answer/u, "so nobody is told that it was missed");
  });
}

/** A Schedule past its date whose action nothing took up. */
const unspent = (host: TestHost, created: Parameters<typeof pendingSchedule>[0]) => ({ ...pendingSchedule(created, host.taskQueue), nextActionEpochMs: [] });

/** What the second Schedule of a date can be read as, other than one whose own firing answers, each with the operation that reads it. */
const twinReadings = {
  "took its action up and recorded nothing": async ({ second }) => await inspectBpmnDefinitionSchedule(second),
  "missed it": async ({ host, second }) => {
    const { stored } = host.schedules;
    host.schedules.stored = (created) => created.scheduleId !== second.scheduleId ? stored(created) : { ...unspent(host, created), actionsMissed: 1 };
    return await inspectBpmnDefinitionSchedule(second);
  },
  "is gone": async ({ host, second }) => {
    await host.schedules.delete(second.scheduleId);
    return await inspectBpmnDefinitionSchedule(second);
  },
  "was made anew more than seven days after it": async ({ clock, host, second }) => {
    clock.now = due + 8 * 24 * 3_600_000;
    await host.schedules.delete(second.scheduleId);
    host.schedules.stored = (created) => unspent(host, created);
    return await recoverBpmnDefinitionSchedule(second);
  },
} satisfies Record<string, (date: Awaited<ReturnType<typeof twins>>) => Promise<EngineDefinitionScheduleResult>>;

for (const [what, read] of [["fired itself", async ({ first }) => await inspectBpmnDefinitionSchedule(first)], ...Object.entries(twinReadings)] as ReadonlyArray<
  readonly [string, (date: Awaited<ReturnType<typeof twins>>) => Promise<EngineDefinitionScheduleResult>]>) {
  for (const began of [true, false]) {
    test(`a date refused as too early is ${began ? "started with the instance that the active timer's next command began" : "refused without an instance"}, where its Schedule ${what}`, async () => {
      const date = await twins();
      const { clock, host, first } = date;
      const [created] = host.schedules.created;
      assert.ok(created !== undefined);
      const { deploymentId, startEvent: started, dueMs } = created.firing;
      const ask = async (commandId: string) => await host.population.command("timerStart", { commandId, deploymentId, startEvent: started, dueMs });
      clock.now = due - 1;
      await ask(firingWorkflowId(created));
      clock.now = due;
      if (began) await ask(`${firingWorkflowId(created)}-2`);
      const firing = await host.schedules.fire(first.scheduleId);
      assert.deepEqual(firing.resolution, { kind: "rejected", code: "timer-not-due" }, "the refusal of a command stands for good");
      clock.now = late;
      const told = await read(date);
      if (began) assert.equal(told.status === EngineDefinitionScheduleStatus.Started && told.processInstanceId, first.processInstanceId);
      else assert.equal(told.status === EngineDefinitionScheduleStatus.Refused && told.failure.code, "timer-not-due");
    });
  }
}

for (const [what, read] of Object.entries(twinReadings)) {
  test(`a date whose firing runs is firing, where its Schedule ${what}`, async () => {
    const date = await twins();
    date.clock.now = late;
    date.host.schedules.firing = async () => ({ kind: "running" });
    assert.deepEqual(await read(date), { status: EngineDefinitionScheduleStatus.Firing, paused: false });
  });
}

for (const began of [true, false]) {
  test(`a missed date whose other firing failed is ${began ? "started with its instance" : "missed without one"}`, async () => {
    const date = await twins();
    const { clock, host, first } = date;
    clock.now = due;
    if (began) await host.schedules.fire(first.scheduleId);
    clock.now = late;
    host.schedules.firing = async () => ({ kind: "failed", evidence: "The firing Workflow closed as FAILED." });
    const told = await twinReadings["missed it"](date);
    if (began) assert.equal(told.status === EngineDefinitionScheduleStatus.Started && told.processInstanceId, first.processInstanceId);
    else assert.deepEqual(told, { status: EngineDefinitionScheduleStatus.Missed, paused: false });
  });
}

test("a stored Schedule whose action no longer matches the definition is drift; an absent one is missing", async () => {
  const host = testHost();
  host.schedules.stored = (created) => ({ ...pendingSchedule(created, host.taskQueue), memo: { intent: "other" } });
  const drift = await createBpmnDefinitionSchedule(await request(host));
  assert.deepEqual(drift.status, EngineDefinitionScheduleStatus.IntegrityFailure);
  if (drift.status === EngineDefinitionScheduleStatus.IntegrityFailure) {
    assert.equal(drift.failure.code, EngineDefinitionScheduleIntegrityCode.ScheduleDrift);
  }
  const missing = await inspectBpmnDefinitionSchedule(await request(testHost()));
  assert.equal(missing.status, EngineDefinitionScheduleStatus.OutcomeUnknown);
  if (missing.status === EngineDefinitionScheduleStatus.OutcomeUnknown) {
    assert.equal(missing.failure.code, EngineDefinitionScheduleIntegrityCode.ScheduleMissing);
  }
});

test("a reservation of another instance identity is neither read, stopped nor created", async () => {
  const host = testHost();
  const selected = await request(host);
  await createBpmnDefinitionSchedule(selected);
  const foreign = { ...selected, processInstanceId: "timer:another" };
  for (const operation of [inspectBpmnDefinitionSchedule, pauseBpmnDefinitionSchedule, holdBpmnDefinitionSchedule, recoverBpmnDefinitionSchedule]) {
    const answer = await operation(foreign);
    assert.equal("failure" in answer && answer.failure.code, EngineDefinitionScheduleIntegrityCode.OccurrenceDrift);
  }
  assert.deepEqual([host.schedules.created.length, host.schedules.paused], [1, []]);
});

test("a stopped Schedule stays until the service passed its instant, and one created after that has nothing to fire", async () => {
  let now = 1_000;
  const host = testHost(undefined, () => now);
  const selected = await request(host);
  const { scheduleId } = selected;
  assert.deepEqual(await holdBpmnDefinitionSchedule(selected), { status: EngineDefinitionScheduleStatus.Pending, paused: true });
  assert.deepEqual(await holdBpmnDefinitionSchedule(selected), { status: EngineDefinitionScheduleStatus.Pending, paused: true });
  assert.deepEqual([host.schedules.created.length, host.schedules.paused], [1, []], "created paused, so it never could fire");
  now = due + 120_000;
  assert.equal(await deleteBpmnDefinitionSchedule({ host, scheduleId }), false);
  now += 1;
  assert.equal(await deleteBpmnDefinitionSchedule({ host, scheduleId }), true);
  assert.deepEqual(host.schedules.paused, [scheduleId], "woken once, to process the time it spent paused");
  assert.deepEqual(await createBpmnDefinitionSchedule(selected), { status: EngineDefinitionScheduleStatus.Missed, paused: false });
  assert.deepEqual(await pauseBpmnDefinitionSchedule(selected), { status: EngineDefinitionScheduleStatus.Pending, paused: true });
});

test("a stopped Schedule whose instant the service has not passed is kept, whatever the reader's clock says", async () => {
  let now = 1_000;
  const host = testHost(undefined, () => now);
  const selected = await request(host);
  await holdBpmnDefinitionSchedule(selected);
  now = due + 600_000;
  host.schedules.stored = (created) => pendingSchedule(created, host.taskQueue, true);
  assert.equal(await deleteBpmnDefinitionSchedule({ host, scheduleId: selected.scheduleId }), false);
  assert.deepEqual(host.schedules.deleted, []);
});

test("a Schedule of another installation is neither stopped nor deleted, and its identifier counts as given up", async () => {
  const host = testHost();
  const selected = await request(host);
  const { scheduleId } = selected;
  await createBpmnDefinitionSchedule(selected);
  for (const [paused, passed] of [[false, false], [true, false], [true, true]]) {
    host.schedules.stored = (created) => ({ ...pendingSchedule(created, "another-queue", paused), ...(passed ? { observedAtEpochMs: due + 86_400_000 } : {}) });
    const answer = await pauseBpmnDefinitionSchedule(selected);
    assert.ok(answer.status === EngineDefinitionScheduleStatus.IntegrityFailure &&
      answer.failure.code === EngineDefinitionScheduleIntegrityCode.ScheduleIdTaken);
    assert.equal(await deleteBpmnDefinitionSchedule({ host, scheduleId }), true, "nothing of this installation is left there");
  }
  host.schedules.stored = () => { throw new Error("Temporal does not answer"); };
  await assert.rejects(deleteBpmnDefinitionSchedule({ host, scheduleId }), /does not answer/u, "so the caller asks again");
  assert.deepEqual([host.schedules.paused, host.schedules.deleted], [[], []]);
});

test("a caller whose time ends creates no Schedule after it, and removes one nobody needs all the same", async () => {
  const host = testHost();
  const limits: string[] = [];
  const telling = Object.assign(Object.create(host.schedules), Object.fromEntries((["create", "pause", "delete"] as const).map((sent) =>
    [sent, (request: never) => { limits.push(`${sent} ${String(sendLimitEpochMs())}`); return host.schedules[sent](request); }]))) as typeof host.schedules;
  const selected = { ...await request(host), host: { ...host, schedules: telling } };
  await sendingBefore(7, async () => {
    await recoverBpmnDefinitionSchedule(selected);
    await deleteBpmnDefinitionSchedule(selected);
    await holdBpmnDefinitionSchedule(selected);
  });
  assert.deepEqual(limits, ["create 7", "delete Infinity", "create 7"]);
});

test("a missing Schedule is created only while the deployment serves the registered program", async () => {
  const host = testHost();
  const reduced = { ...host, served: { ...host.served, timers: false } };
  const selected = await request(host);
  const missing = await recoverBpmnDefinitionSchedule({ ...selected, host: reduced });
  assert.equal(missing.status === EngineDefinitionScheduleStatus.Unserved && missing.failure.code, "host.timers");
  assert.deepEqual(host.schedules.created, []);
  await createBpmnDefinitionSchedule(selected);
  assert.deepEqual(await recoverBpmnDefinitionSchedule({ ...selected, host: reduced }), { status: EngineDefinitionScheduleStatus.Pending, paused: false });
  assert.deepEqual(await pauseBpmnDefinitionSchedule({ ...selected, host: reduced }), { status: EngineDefinitionScheduleStatus.Pending, paused: true });
});

test("a missing Schedule of a deployment Temporal no longer holds is not created, whatever other deployment is lost beside it", async () => {
  const host = testHost();
  const reserved = await request(host);
  const losing = (lost: number) => ({ ...host, population: { ...host.population,
    deployments: () => Promise.reject(new Error("one Schedule reads one deployment")),
    registered: async (id: number) => id === lost ? null : host.population.registered(id) } });
  for (const operation of [createBpmnDefinitionSchedule, recoverBpmnDefinitionSchedule]) {
    const refused = await operation({ ...reserved, host: losing(1) });
    assert.equal(refused.status === EngineDefinitionScheduleStatus.Rejected && refused.failure.code, "host.population.deploymentLost");
    assert.deepEqual(host.schedules.created, []);
  }
  const pending = { status: EngineDefinitionScheduleStatus.Pending, paused: false };
  assert.deepEqual(await recoverBpmnDefinitionSchedule({ ...reserved, host: losing(2) }), pending);
  assert.deepEqual(await createBpmnDefinitionSchedule({ ...reserved, host: losing(1) }), pending, "one that exists is told, whatever is lost since");
});

test("a retry that finds its Schedule creates none, though that one is deleted before the retry learns of it", async () => {
  for (const operation of [createBpmnDefinitionSchedule, recoverBpmnDefinitionSchedule]) {
    const host = testHost();
    const reserved = await request(host);
    await createBpmnDefinitionSchedule(reserved);
    const { scheduleId } = reserved;
    let deleted = 0;
    const schedules: typeof host.schedules = Object.assign(Object.create(host.schedules), {
      describe: async (asked: string) => {
        const found = await host.schedules.describe(asked);
        if (deleted === 0) {
          deleted = 1;
          assert.equal(await deleteBpmnDefinitionSchedule({ host, scheduleId }), true);
        }
        return found;
      },
    });
    const population = { ...host.population, registered: async () => assert.fail("a Schedule that exists needs no program") };
    const answer = await operation({ ...reserved, host: { ...host, schedules, population } });
    assert.equal(answer.status === EngineDefinitionScheduleStatus.OutcomeUnknown && answer.failure.code,
      EngineDefinitionScheduleIntegrityCode.ScheduleMissing);
    assert.equal(deleted, 1);
    assert.equal(host.schedules.created.length, 1, "the first request's alone");
    assert.equal(await host.schedules.describe(scheduleId), null);
  }
});

test("pause expects the Schedule paused afterwards; delete removes one that is not held", async () => {
  const host = testHost();
  await createBpmnDefinitionSchedule(await request(host));
  assert.deepEqual(await pauseBpmnDefinitionSchedule(await request(host)), { status: EngineDefinitionScheduleStatus.Pending, paused: true });
  const other = { ...await request(host), scheduleId: "running" };
  await createBpmnDefinitionSchedule(other);
  assert.equal(await deleteBpmnDefinitionSchedule({ host, scheduleId: other.scheduleId }), true);
  assert.deepEqual(host.schedules.deleted, [other.scheduleId]);
});

for (const began of [true, false]) {
  test(`a firing that failed ${began ? "after its instance began is told by the instance" : "without an instance is unknown"}, though Temporal paused its Schedule`, async () => {
    let now = 1_000;
    const host = testHost(undefined, () => now);
    const selected = await request(host);
    await createBpmnDefinitionSchedule(selected);
    now = due;
    const { command } = host.population;
    host.population.command = async (...sent) => {
      if (began) await command(...sent);
      return { refused: "the answer was lost" };
    };
    await assert.rejects(host.schedules.fire(selected.scheduleId), /the answer was lost/u);
    assert.equal((await host.schedules.describe(selected.scheduleId))?.paused, true, "as `pauseOnFailure` does");
    for (const operation of [inspectBpmnDefinitionSchedule, recoverBpmnDefinitionSchedule, pauseBpmnDefinitionSchedule, holdBpmnDefinitionSchedule]) {
      const told = await operation(selected);
      if (began) assert.equal(told.status === EngineDefinitionScheduleStatus.Started && told.processInstanceId, selected.processInstanceId);
      else assert.equal(told.status === EngineDefinitionScheduleStatus.OutcomeUnknown && told.failure.code, EngineDefinitionScheduleIntegrityCode.FiringFailed);
    }
    assert.equal(await deleteBpmnDefinitionSchedule({ host, scheduleId: selected.scheduleId }), true, "Temporal keeps a paused Schedule for good");
  });
}

test("a firing under way is firing, whether Temporal paused its Schedule or nobody did", async () => {
  const host = testHost();
  const selected = await request(host);
  for (const paused of [false, true]) {
    host.schedules.stored = (created) => ({ ...pendingSchedule(created, host.taskQueue), paused, remainingActions: 0, actionsTaken: 1,
      nextActionEpochMs: [], recentWorkflowIds: ["firing-2026-11-09T12:00:01Z"] });
    host.schedules.firing = async () => ({ kind: "running" });
    assert.deepEqual(await createBpmnDefinitionSchedule(selected), { status: EngineDefinitionScheduleStatus.Firing, paused: false });
  }
});

for (const retained of [true, false]) {
  test(`a firing whose Schedule Temporal forgot is ${retained ? "found by the instance it started" : "uncertain once its Workflow and its instance are forgotten too"}`, async () => {
    let now = 1_000;
    const host = testHost(undefined, () => now);
    const selected = await request(host);
    await createBpmnDefinitionSchedule(selected);
    now = due;
    await host.schedules.fire(selected.scheduleId);
    now += 8 * 24 * 3_600_000;
    await host.schedules.delete(selected.scheduleId);
    const asked = retained ? selected
      : { ...selected, host: withoutInstances(host) };
    host.schedules.firing = async () => null;
    const expect = async (answer: Promise<EngineDefinitionScheduleResult>, code: EngineDefinitionScheduleIntegrityCode) => {
      const result = await answer;
      if (retained) assert.equal(result.status === EngineDefinitionScheduleStatus.Started && result.processInstanceId, selected.processInstanceId);
      else assert.equal(result.status === EngineDefinitionScheduleStatus.OutcomeUnknown && result.failure.code, code);
    };
    await expect(inspectBpmnDefinitionSchedule(asked), EngineDefinitionScheduleIntegrityCode.ScheduleMissing);
    await expect(pauseBpmnDefinitionSchedule(asked), EngineDefinitionScheduleIntegrityCode.ScheduleMissing);
    await expect(recoverBpmnDefinitionSchedule(asked), EngineDefinitionScheduleIntegrityCode.FiringUnwitnessed);
    await host.schedules.delete(selected.scheduleId);
    await expect(holdBpmnDefinitionSchedule(asked), EngineDefinitionScheduleIntegrityCode.FiringUnwitnessed);
  });
}

test("a selected Timer start the definition does not publish is capability drift", async () => {
  const host = testHost();
  const result = await createBpmnDefinitionSchedule({ ...await request(host), timerStart: { startEventId: "Other", schedule: { durationMs: 1_000 } } });
  assert.equal(result.status, EngineDefinitionScheduleStatus.IntegrityFailure);
  if (result.status === EngineDefinitionScheduleStatus.IntegrityFailure) {
    assert.equal(result.failure.code, EngineDefinitionScheduleIntegrityCode.CapabilityDrift);
  }
  assert.deepEqual(host.schedules.created, []);
});
