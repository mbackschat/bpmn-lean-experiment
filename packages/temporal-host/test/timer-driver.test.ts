/**
 * The driver of a Timer start as Temporal runs it (`temporal-stand-in.ts`): the compiled Workflow and its client over dates
 * due every ten seconds and a population that answers what the test says.
 */
import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { test } from "node:test";

import { ApplicationFailure } from "@temporalio/client";

import { TemporalStandIn, inOrder, type Scheduler } from "./temporal-stand-in.ts";

const load = async (name: string): Promise<unknown> => await import(new URL(`../dist/${name}.js`, import.meta.url).href) as unknown;
const { driveTimer } = await load("timer-driving") as typeof import("../src/timer-driving.ts");
const { TimerClient } = await load("timer-client") as typeof import("../src/timer-client.ts");
const { timerDates, timerCommandId } = await load("timer-dates") as typeof import("../src/timer-dates.ts");
const { TimerDriverState, answered, asked: askedFor, beginDriver, nextStep, ordered } = await load("timer-driver") as typeof import("../src/timer-driver.ts");
const { TimerVerdictKind } = await load("port") as typeof import("../src/port.ts");
const { timerDriverWorkflowId } = await load("population-address") as typeof import("../src/population-address.ts");
const { populationPort } = await load("population-port") as typeof import("../src/population-port.ts");
const { Scheduling } = await load("protocol") as typeof import("../src/protocol.ts");
type Contract = import("../src/population-contract.ts").PopulationActivities;
type Asked = Parameters<Contract["askForTimerDate"]>[0];
type Answer = Awaited<ReturnType<Contract["askForTimerDate"]>>;

const { Active, Held, Finished, Replaced, Stopped } = TimerDriverState;
const config = { scheduling: Scheduling.Durable, historyEventBudget: null };
const name = { population: "P", deploymentId: 1, startEvent: "Start" };
const id = timerDriverWorkflowId("P", 1, "Start");
const start = 1_000_000;
const periodMs = 10_000;
const dueMs = (period: number) => start + period * periodMs;
const instance = (due: number) => `timer:${String(due)}`;
const started = ({ dueMs: due }: Pick<Asked, "dueMs">): Answer => ({ kind: TimerVerdictKind.Started, processInstanceId: instance(due) });
const refused = (code: string): Answer => ({ kind: TimerVerdictKind.Refused, code });

/** A server with a population that answers each question by `answers`, and a driver whose schedule has `periods` dates. */
function server({ answers = started, reads = started, periods = Infinity, scheduler = inOrder }: {
  readonly answers?: (request: Asked, question: number) => Answer | Promise<Answer>;
  readonly reads?: (request: Parameters<Contract["readTimerDate"]>[0]) => Answer;
  readonly periods?: number;
  readonly scheduler?: Scheduler;
} = {}) {
  const questions: Asked[] = [];
  const readings: number[] = [];
  const schedule = {
    timerStartIndex: () => 0,
    nextTimerOccurrence: (_summary: unknown, _start: string, afterMs: number | null) => {
      const period = Math.max(1, Math.floor(((afterMs ?? start) - start) / periodMs) + 1);
      return period > periods ? null : dueMs(period);
    },
  };
  const temporal: TemporalStandIn = new TemporalStandIn({
    now: start,
    scheduler,
    workflows: { runTimerDriver: driveTimer },
    activities: {
      lookForTimerDate: async ({ look, ...named }: Parameters<Contract["lookForTimerDate"]>[0]) => timerDates(schedule, null as never, named, look),
      askForTimerDate: async (request: Asked) => {
        questions.push(request);
        return answers(request, questions.length);
      },
      readTimerDate: async (request: Parameters<Contract["readTimerDate"]>[0]) => {
        readings.push(request.reads);
        return reads(request);
      },
    } as unknown as ConstructorParameters<typeof TemporalStandIn>[0]["activities"],
  });
  const client = new TimerClient(temporal.client(), "q", config);
  /** Brings `work` of a caller to its end, no more of the server's time passing than it takes. */
  const call = async <T>(work: () => Promise<T>): Promise<T> => {
    let settled = false;
    const result = temporal.as("caller", work).finally(() => { settled = true; });
    result.catch(() => undefined);
    await temporal.settle(() => settled);
    return result;
  };
  const view = () => temporal.peek(id, "timerView") as Awaited<ReturnType<typeof client.read>>;
  return {
    temporal, questions, readings, view,
    order: (state: Parameters<typeof client.order>[1]["state"], revision: number) => call(() => client.order(name, { state, revision })),
    read: () => call(() => client.read(name)),
    /** Lets everything happen that happens until `epochMs`. */
    until: async (epochMs: number) => { await temporal.settle(() => temporal.now >= epochMs); await temporal.settle(() => false, { patient: false }); },
    asked: () => questions.map((question) => (question.dueMs - start) / periodMs),
  };
}

test("a driver sleeps until each date, asks for it once and ends after its last", async () => {
  const at: number[] = [];
  const { temporal, order, asked, read } = server({ periods: 3, answers: (request) => { at.push(temporal.now); return started(request); } });
  assert.deepEqual((await order(Active, 0))?.taken, true);
  await temporal.settle();
  assert.deepEqual([asked(), at], [[1, 2, 3], [dueMs(1), dueMs(2), dueMs(3)]]);
  const view = await read();
  assert.deepEqual([view?.state, view?.lastStart, view?.notMade], [Finished, { dueMs: dueMs(3), processInstanceId: instance(dueMs(3)) }, []]);
});

test("a date that is refused, or whose question fails for good, is counted and never holds back the next one", async () => {
  const { order, until, asked, view } = server({ answers: (request, question) => {
    if (question === 2) throw ApplicationFailure.nonRetryable("an operator failed it");
    return question === 4 ? started(request) : refused("host.population.timerLedgerCapacity");
  } });
  await order(Active, 0);
  await until(dueMs(4));
  assert.deepEqual(asked(), [1, 2, 3, 4]);
  const { lastStart, notMade } = view()!;
  assert.equal(lastStart?.dueMs, dueMs(4));
  assert.deepEqual(notMade.map(({ reason, refusal, count, firstDueMs, lastDueMs }) => [reason, refusal, count, firstDueMs, lastDueMs]), [
    ["refused", "host.population.timerLedgerCapacity", 2, dueMs(1), dueMs(3)],
    ["answerLost", null, 1, dueMs(2), dueMs(2)],
  ]);
});

test("a date judged too early is asked for again a second later under a command of its own", async () => {
  const at: number[] = [];
  const { temporal, order, questions, until, view } = server({ periods: 1, answers: (request, question) => {
    at.push(temporal.now - dueMs(1));
    return question < 3 ? { kind: TimerVerdictKind.TooEarly } : started(request);
  } });
  await order(Active, 0);
  await until(dueMs(1) + 5_000);
  assert.deepEqual(at, [0, 1_000, 3_000]);
  const first = timerCommandId(name, dueMs(1));
  assert.deepEqual(questions.map(({ commandId }) => commandId), [first, `${first}-2`, `${first}-3`]);
  assert.deepEqual([view()!.lastStart?.dueMs, view()!.notMade], [dueMs(1), []]);
});

test("while no Worker runs the dates pass, and then the oldest is asked for once and the others are skipped", async () => {
  const { temporal, order, until, asked, view } = server();
  await order(Active, 0);
  await until(dueMs(1));
  temporal.stopPolling("q");
  temporal.now = dueMs(5) + 1;
  temporal.startPolling("q");
  await until(dueMs(6));
  assert.deepEqual(asked(), [1, 2, 6]);
  assert.deepEqual(view()!.notMade, [{ reason: "skipped", refusal: null, count: 3, atLeast: false, firstDueMs: dueMs(3), lastDueMs: dueMs(5) }]);
});

test("a pending answer is read by the Workflow, and a Run told to continue goes on with the same command", async () => {
  let suggested = false;
  const scheduler: Scheduler = { ...inOrder, suggests: () => { const tells = suggested; suggested = false; return tells; } };
  const { temporal, order, until, questions, readings, view } = server({
    scheduler,
    periods: 1,
    answers: () => ({ kind: "pending" }),
    reads: (request) => {
      if (questions.length === 1 && request.reads === 2) suggested = true;
      return questions.length === 2 && request.reads === 1 ? started(request) : { kind: "pending" };
    },
  });
  await order(Active, 0);
  await until(dueMs(1) + 9_000);
  assert.deepEqual(readings, [1, 2, 1]);
  assert.deepEqual([temporal.executions.get(id)!.length, questions.length, new Set(questions.map(({ commandId }) => commandId)).size], [2, 2, 1]);
  assert.deepEqual([view()!.lastStart?.dueMs, view()!.underWayDueMs], [dueMs(1), null]);
});

test("a driver with a date a year ahead sleeps in pieces of thirty days", async () => {
  const dayMs = 24 * 60 * 60 * 1_000;
  const { temporal, order, asked } = server({ periods: 0 });
  assert.ok(temporal);
  const far = new TemporalStandIn({
    now: start,
    workflows: { runTimerDriver: driveTimer },
    activities: {
      lookForTimerDate: async ({ look }: Parameters<Contract["lookForTimerDate"]>[0]) =>
        ({ next: look.afterMs === null ? { dueMs: start + 365 * dayMs, commandId: "year" } : null, passed: null }),
      askForTimerDate: async (request: Asked) => started(request),
    } as unknown as ConstructorParameters<typeof TemporalStandIn>[0]["activities"],
  });
  void far.as("caller", () => new TimerClient(far.client(), "q", config).order(name, { state: Active, revision: 0 }));
  await far.settle();
  assert.equal(far.run(id)!.status, "COMPLETED");
  assert.equal(far.history.filter((label) => label.startsWith("timer of")).length, 13);
  await order(Active, 0);
  await temporal.settle();
  assert.deepEqual(asked(), []);
});

test("a hold wakes the sleeping driver at once, stops its dates, and a release goes on with the first date after it", async () => {
  const { order, until, asked, read, view } = server();
  await order(Active, 0);
  await until(dueMs(1));
  assert.deepEqual(await order(Held, 1), { taken: true, view: { ...view(), state: Held, revision: 2, nextDueMs: null } });
  await until(dueMs(1));
  assert.equal((await order(Active, 2))?.view.state, Active);
  await until(dueMs(2));
  assert.deepEqual([asked(), (await read())?.notMade], [[1, 2], []]);
});

test("a hold does not take back the start under way, and nothing follows it until the release", async () => {
  let answer: (answer: Answer) => void = () => undefined;
  const { temporal, order, until, asked, view } = server({ answers: (request, question) =>
    question === 1 ? new Promise<Answer>((resolve) => { answer = resolve; }) : started(request) });
  await order(Active, 0);
  await temporal.settle(() => asked().length === 1);
  const held = await order(Held, 1);
  assert.deepEqual([held?.view.state, held?.view.underWayDueMs], [Held, dueMs(1)]);
  answer({ kind: TimerVerdictKind.Started, processInstanceId: "late" });
  await temporal.settle(() => view()!.underWayDueMs === null);
  assert.deepEqual([view()!.state, view()!.lastStart?.processInstanceId], [Held, "late"]);
  temporal.now = dueMs(3) + 1;
  await order(Active, 2);
  await until(dueMs(4));
  assert.deepEqual([asked(), view()!.notMade], [[1, 4], []]);
});

test("a superseded driver ends as replaced and one without a deployment as stopped, and both are read after their end", async () => {
  for (const [answer, state, stoppedBy] of [
    [{ kind: TimerVerdictKind.Superseded }, Replaced, null],
    [{ kind: TimerVerdictKind.Undeployed, code: "definition-not-deployed" }, Stopped, "definition-not-deployed"],
  ] as const) {
    const { temporal, order, read } = server({ answers: () => answer });
    await order(Active, 0);
    await temporal.settle();
    assert.equal(temporal.run(id)!.status, "COMPLETED");
    const view = await read();
    assert.deepEqual([view?.state, view?.stoppedBy], [state, stoppedBy]);
    assert.equal((await order(Held, 1))?.taken, false);
    assert.equal((await order(Active, 0))?.taken, false);
    assert.equal((await order(Replaced, 1))?.taken, state === Replaced, "it ended by itself as the order wants it");
  }
});

test("the order that ended a driver is taken when it is sent again after the end", async () => {
  const { temporal, order } = server();
  await order(Active, 0);
  await order(Replaced, 1);
  await temporal.settle(() => temporal.run(id)!.status === "COMPLETED");
  const again = await order(Replaced, 1);
  assert.deepEqual([again?.taken, again?.view.revision], [true, 2]);
});

test("a driver without a deployment stops, and the date it asked for is counted with the reason", async () => {
  const { temporal, order, read } = server({ answers: () => ({ kind: TimerVerdictKind.Undeployed, code: "definition-not-deployed" }) });
  await order(Active, 0);
  await temporal.settle();
  assert.deepEqual((await read())?.notMade.map(({ reason, refusal, count }) => [reason, refusal, count]), [["refused", "definition-not-deployed", 1]]);
});

test("a release while a start is under way goes on with the first date after it and counts none of the hold", async () => {
  for (const verdict of [{ kind: TimerVerdictKind.Started, processInstanceId: "late" }, { kind: TimerVerdictKind.Used }, refused("r")] as const) {
    let answer: (answer: Answer) => void = () => undefined;
    const { temporal, order, until, asked, view } = server({ answers: (request, question) =>
      question === 1 ? new Promise<Answer>((resolve) => { answer = resolve; }) : started(request) });
    await order(Active, 0);
    await temporal.settle(() => asked().length === 1);
    await order(Held, 1);
    temporal.now = dueMs(3) + 1;
    await order(Active, 2);
    assert.equal(view()!.underWayDueMs, dueMs(1));
    answer(verdict);
    await until(dueMs(4));
    assert.deepEqual([asked(), view()!.notMade.filter(({ reason }) => reason === "skipped")], [[1, 4], []], verdict.kind);
  }
});

test("the dates that pass while a start takes long are counted up to the hold that comes meanwhile", async () => {
  let answer: (answer: Answer) => void = () => undefined;
  const { temporal, order, until, asked, view } = server({ answers: (request, question) =>
    question === 1 ? new Promise<Answer>((resolve) => { answer = resolve; }) : started(request) });
  await order(Active, 0);
  await temporal.settle(() => asked().length === 1);
  temporal.now = dueMs(3) + 1;
  await order(Held, 1);
  temporal.now = dueMs(5) + 1;
  await order(Active, 2);
  answer({ kind: TimerVerdictKind.Started, processInstanceId: "late" });
  await until(dueMs(6));
  assert.deepEqual([asked(), view()!.notMade], [[1, 6], [{ reason: "skipped", refusal: null, count: 2, atLeast: false, firstDueMs: dueMs(2), lastDueMs: dueMs(3) }]]);
});

test("a date judged too early that a hold drops is counted, and is not asked for again after the release", async () => {
  let answer: (answer: Answer) => void = () => undefined;
  for (const released of [false, true]) {
    const { temporal, order, until, asked, view } = server({ answers: (request, question) =>
      question === 1 ? new Promise<Answer>((resolve) => { answer = resolve; }) : started(request) });
    await order(Active, 0);
    await temporal.settle(() => asked().length === 1);
    await order(Held, 1);
    if (released) await order(Active, 2);
    answer({ kind: TimerVerdictKind.TooEarly });
    await temporal.settle(() => view()!.underWayDueMs === null);
    if (!released) await order(Active, 2);
    await until(dueMs(2));
    assert.deepEqual([asked(), view()!.notMade.map(({ reason, count, firstDueMs }) => [reason, count, firstDueMs])], [[1, 2], [["skipped", 1, dueMs(1)]]]);
  }
});

test("a release at the very moment of a date goes on with the next one", async () => {
  const { temporal, order, until, asked, view } = server();
  await order(Held, 0);
  temporal.now = dueMs(2);
  await order(Active, 1);
  await until(dueMs(3));
  assert.deepEqual([asked(), view()!.notMade], [[3], []]);
});

test("an order on another revision changes nothing, and one sent again is taken as it was", async () => {
  const { order } = server();
  assert.equal((await order(Held, 0))?.taken, true);
  assert.equal((await order(Held, 0))?.taken, true);
  assert.deepEqual([(await order(Active, 0))?.taken, (await order(Active, 0))?.view.revision], [false, 1]);
  assert.equal((await order(Active, 1))?.view.revision, 2);
  assert.equal((await order(Active, 1))?.view.revision, 2);
});

/** A population that starts each date once and refuses the first; a repeat gets the first answer while its command's record is kept. */
function remembering(records: "kept" | "gone") {
  const first = new Map<number, Answer>();
  const startedOf: number[] = [];
  const answers = (request: Asked): Answer => {
    const before = first.get(request.dueMs);
    if (before !== undefined && records === "kept") return before;
    if (before?.kind === TimerVerdictKind.Started) return { kind: TimerVerdictKind.Used };
    const answer = before === undefined && request.dueMs === dueMs(1) ? refused("busy") : started(request);
    if (answer.kind === TimerVerdictKind.Started) startedOf.push((request.dueMs - start) / periodMs);
    first.set(request.dueMs, answer);
    return answer;
  };
  return { answers, startedOf };
}

test("a driver that nobody began is none, and one that ended in Temporal is begun anew as held and then released, which goes on in the future", async () => {
  for (const records of ["kept", "gone"] as const) {
    const { answers, startedOf } = remembering(records);
    const { temporal, order, read, until, view } = server({ answers });
    assert.deepEqual([await read(), await order(Held, 1), await order(Replaced, 0)], [null, null, null]);
    await order(Active, 0);
    await until(dueMs(4));
    temporal.terminate(id);
    assert.equal(await read(), null);
    assert.equal((await order(Held, 0))?.taken, true);
    assert.equal((await order(Active, 1))?.taken, true);
    await temporal.settle(() => view()!.lastStart?.dueMs === dueMs(5));
    assert.deepEqual([startedOf, view()!.lastStart?.dueMs, view()!.notMade], [[2, 3, 4, 5], dueMs(5), []], records);
  }
});

test("a driver begun anew as active takes the dates since the deployment for its own: it starts none twice, but one that was refused, and counts the others", async () => {
  const outcome = async (records: "kept" | "gone") => {
    const { answers, startedOf } = remembering(records);
    const { temporal, order, until, view } = server({ answers });
    await order(Active, 0);
    await until(dueMs(4));
    temporal.terminate(id);
    await order(Active, 0);
    await temporal.settle(() => view()!.lastStart?.dueMs === dueMs(5));
    return [startedOf, view()!.notMade.map(({ reason, count, firstDueMs }) => [reason, count, (firstDueMs - start) / periodMs])];
  };
  assert.deepEqual(await outcome("kept"), [[2, 3, 4, 5], [["refused", 1, 1], ["skipped", 3, 2]]]);
  assert.deepEqual(await outcome("gone"), [[2, 3, 4, 1, 5], [["skipped", 3, 2]]]);
});

test("dates that an earlier driver used are passed over uncounted", async () => {
  const { temporal, order, until, asked, view } = server({ answers: (request, question) => question === 1 ? { kind: TimerVerdictKind.Used } : started(request) });
  temporal.now = dueMs(4) + 1;
  await order(Active, 0);
  await until(dueMs(5));
  assert.deepEqual([asked(), view()!.notMade], [[1, 5], []]);
});

test("a hold and a release right after a date that an earlier driver used count none of its dates", () => {
  let driver = askedFor(beginDriver(Active), { dueMs: dueMs(1), commandId: "date", tooEarly: 0, askMs: dueMs(1) });
  driver = answered(driver, { kind: TimerVerdictKind.Used }, dueMs(4));
  driver = ordered(driver, { state: Held, revision: 1 }, dueMs(4))!;
  driver = ordered(driver, { state: Active, revision: 2 }, dueMs(5))!;
  assert.deepEqual(nextStep(driver, dueMs(5)), { kind: "look", look: { afterMs: dueMs(5), leftOut: [] } });
});

test("an answer of the kernel is read for what it says of the driver", () => {
  const verdict = (resolution: unknown) => populationPort.timerVerdict(resolution as never);
  assert.deepEqual(verdict({ kind: "fanOut", entries: [{ kind: "started", instanceId: "i" }] }), { kind: "started", processInstanceId: "i" });
  // A failed start is one date's, though its code may read as one that says more of a command.
  assert.deepEqual(verdict({ kind: "fanOut", entries: [{ kind: "failed", code: "no-start-event" }] }), { kind: "refused", code: "no-start-event" });
  for (const [code, kind] of [["timer-not-due", "tooEarly"], ["timer-start-superseded", "superseded"], ["timer-start-occurrence-consumed", "used"],
    ["host.population.timerOccurrenceClosed", "used"], ["definition-not-deployed", "undeployed"], ["no-start-event", "undeployed"],
    ["host.population.deploymentLost", "undeployed"], ["timer-occurrence-unknown", "refused"]] as const) {
    assert.equal(verdict({ kind: "rejected", code }).kind, kind);
  }
});

test("a driver that is held goes on in a new Run once an order that changes nothing brings the word to end", async () => {
  const { temporal, order } = server();
  await order(Active, 0);
  assert.equal((await order(Held, 1))?.taken, true);
  temporal.run(id)!.info.continueAsNewSuggested = true;
  assert.equal((await order(Active, 7))?.taken, false);
  await temporal.settle(() => false, { patient: false });
  assert.deepEqual(temporal.executions.get(id)!.map(({ status }) => status), ["CONTINUED_AS_NEW", "RUNNING"]);
});

test("the driver's Workflow reaches no kernel, so no change of it can break the history of one that sleeps", async () => {
  const reached = new Set<string>();
  const packages = new Set<string>();
  for (const open = ["timer-driving"]; open.length > 0;) {
    const module = open.pop()!;
    if (reached.has(module)) continue;
    reached.add(module);
    const text = await readFile(new URL(`../dist/${module}.js`, import.meta.url), "utf8");
    for (const [, specifier] of text.matchAll(/^(?:import|export)\b(?:[^;"]*\bfrom)?\s*"([^"]+)";/gmu)) {
      if (specifier!.startsWith("./")) open.push(specifier!.slice(2, -3));
      else packages.add(specifier!);
    }
  }
  assert.ok(reached.has("timer-driver") && reached.has("protocol"));
  assert.deepEqual([...packages], ["@temporalio/workflow"]);
});
