/**
 * Which steps no Worker has taken (`untaken-steps.ts`): what each state of a pending Activity says, from when it counts,
 * and that two answers of the server around one of the instance name no step that ended or opened between them.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { scriptProtocol } from "@bpmn-lean/kernel";

import type { HeldStep, HostSnapshot } from "../src/host-contract.ts";
import type { PendingStep } from "../src/untaken-steps.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const { PendingStand, UntakenReason, readUntakenSteps, untakenAfterMs } = await load("untaken-steps") as typeof import("../src/untaken-steps.ts");
const { pendingSteps } = await load("pending-steps") as typeof import("../src/pending-steps.ts");
const { transportRetry } = await load("activity-retry") as typeof import("../src/activity-retry.ts");
const { pausedBeforeMs } = await load("retry-pauses") as typeof import("../src/retry-pauses.ts");
const { handlerQueue, scriptQueue } = await load("handler-queue") as typeof import("../src/handler-queue.ts");

const now = Date.parse("2026-12-28T12:00:00.000Z");
const old = now - untakenAfterMs;
const [ship, bill] = ["ship", "bill"].map((operation) => ({ protocol: "urn:p", operation })) as [{ protocol: string; operation: string }, { protocol: string; operation: string }];

const pending = (id: string, over: Partial<PendingStep> = {}): PendingStep =>
  ({ id, activity: "executeEffect", taskQueue: handlerQueue("engine", ship), stand: PendingStand.Waiting, attempt: 1, scheduledAtMs: old, notBegun: false, unanswered: false, lost: false, ...over });
const open = (elementId: string, key = ship, dueMs: number | null = null, activation = 1, called: string | null = null) => ({
  id: { processInstanceId: called ?? "I", elementId, activation }, ...(called === null ? {} : { definition: { key: called, version: activation } }),
  ends: { by: "host", input: "effectResult", effect: { ...key, arguments: [], failures: 0, retries: null, dueMs } } });
const snapshot = (openWaits: readonly object[], holds: readonly HeldStep[] = [], givenBack: HostSnapshot["slots"]["givenBack"] = []): HostSnapshot =>
  ({ firstRunId: "r", revision: 1, view: { openWaits }, halt: null, holds, slots: { waiting: 0, givenBack }, owed: null, startAnswered: true }) as unknown as HostSnapshot;
const never = (): Promise<never> => Promise.reject(new Error("nothing to ask again"));
/** What a chain that runs no more answers. */
const ended = Symbol("ended");
const read = (first: readonly PendingStep[] | null, waits: readonly object[], again: readonly PendingStep[] | null | typeof ended = first, holds?: readonly HeldStep[]) =>
  readUntakenSteps(first, snapshot(waits, holds), "engine", now, async () => again === ended ? undefined : again);
/** Steps of the hosting instance's own Process. */
const own = (...elementIds: readonly string[]) => elementIds.map((elementId) => ({ elementId, calledProcessId: null }));
const line = { handler: ship, reason: UntakenReason.NotTaken, steps: 1, sinceMs: old, elements: own("Ship"), among: false };
const none = { known: true, untaken: [] };

test("a step counts from exactly five minutes on, and neither in a retry pause nor while the server's clock is ahead", async () => {
  assert.equal(untakenAfterMs, 300_000);
  assert.deepEqual(await read([pending("1")], [open("Ship")]), { known: true, untaken: [line] });
  for (const scheduledAtMs of [old + 1, now, now + 60_000]) {
    assert.deepEqual(await readUntakenSteps([pending("1", { scheduledAtMs, attempt: 3 })], snapshot([open("Ship")]), "engine", now, never), none, "and nothing is asked again");
  }
});

test("a later attempt nobody took is told apart from a step nobody took since it became due", async () => {
  assert.deepEqual((await read([pending("1", { attempt: 2 })], [open("Ship")])).untaken, [{ ...line, reason: UntakenReason.NextAttemptNotTaken }]);
});

test("each state of the server reads as what it says of the Workers, and one it does not name as not known", async () => {
  const raw = (state: number | null) => ({ activityId: "7", activityType: { name: "executeEffect" }, state, attempt: 2,
    scheduledTime: { seconds: { toNumber: () => 1_700_000_000 }, nanos: 5_999_999 }, activityOptions: { taskQueue: { name: "q" } } });
  const stands = [null, 0, 1, 2, 3, 4, 5, 99].map((state) => pendingSteps([raw(state)] as never)?.[0]?.stand);
  const { Unknown, Waiting, Taken, Over } = PendingStand;
  assert.deepEqual(stands, [Unknown, Unknown, Waiting, Taken, Over, Unknown, Taken, Unknown]);
  assert.deepEqual(pendingSteps([raw(1)] as never), [{ id: "7", activity: "executeEffect", taskQueue: "q", stand: Waiting, attempt: 2, scheduledAtMs: 1_700_000_000_005, notBegun: false, unanswered: false, lost: false }]);
  assert.deepEqual(await read([pending("1", { stand: Taken }), pending("2", { stand: Over })], [open("Ship")]), none);
  assert.deepEqual(await read([pending("1", { stand: Unknown }), pending("2")], [open("Ship")]), { known: false, untaken: [line] }, "a paused step hides no other");
  assert.deepEqual(await readUntakenSteps([pending("1", { stand: Unknown })], snapshot([open("Ship")]), "engine", now, never), { known: false, untaken: [] }, "and alone it does not pass for none");
});

test("the population's own Activities are no steps, and an answer without a queue, a time or a known kind is not known", async () => {
  const whole = { activityId: "7", activityType: { name: "evaluateScript" }, state: 1, attempt: 1, scheduledTime: { seconds: { toNumber: () => 1 } }, activityOptions: { taskQueue: { name: "q" } } };
  assert.deepEqual(pendingSteps([{ ...whole, activityType: { name: "registerPopulation" }, scheduledTime: null }] as never), []);
  assert.deepEqual([pendingSteps(null), pendingSteps([])], [[], []], "protobuf leaves an empty list out");
  for (const lacking of [{ activityOptions: null }, { activityOptions: { taskQueue: { name: "" } } }, { scheduledTime: null }, { activityType: { name: "another" } }, { activityId: "" }, { attempt: 0 }, { attempt: null }]) {
    assert.equal(pendingSteps([{ ...whole, ...lacking }] as never), null, JSON.stringify(lacking));
  }
  assert.deepEqual(await read(null, [open("Ship")]), { known: false, untaken: [] });
});

test("a step that ended after the first answer is not told, whether or not another of its handler opened since", async () => {
  assert.deepEqual(await read([pending("1")], [], []), none);
  assert.deepEqual(await read([pending("1")], [open("Again")], [pending("2", { scheduledAtMs: now })]), none);
  assert.deepEqual(await read([pending("1")], [open("Ship")], [pending("1", { stand: PendingStand.Taken })]), none);
  assert.deepEqual(await read([pending("1")], [open("Ship")], [pending("1", { attempt: 2, scheduledAtMs: now + 1_000 })]), none);
  assert.deepEqual(await read([pending("1")], [open("Ship")], ended), none, "the chain itself ended");
});

test("a step that opened after the first answer is not counted, and the line says that it is one among several", async () => {
  assert.deepEqual(await read([], [open("Ship")]), none);
  assert.deepEqual(await read([pending("1")], [open("Ship"), open("Later")], [pending("1"), pending("2", { scheduledAtMs: now })]),
    { known: true, untaken: [{ ...line, elements: own("Later", "Ship"), among: true }] });
});

test("what cannot be matched, or was not answered again, is not known and names no step", async () => {
  assert.deepEqual(await read([pending("1")], [open("Bill", bill)]), { known: false, untaken: [] });
  assert.deepEqual(await read([pending("1"), pending("2")], [open("Ship")]), { known: false, untaken: [] });
  assert.deepEqual(await read([pending("1")], [open("Ship")], null), { known: false, untaken: [] });
  assert.deepEqual(await read([pending("1"), pending("2")], [open("Ship"), open("Other")], [pending("1"), pending("2", { stand: PendingStand.Unknown })]),
    { known: false, untaken: [{ ...line, elements: own("Other", "Ship"), among: true }] });
});

test("a step of a called Process is told as one of that Process, and is no other Process's step of the same name", async () => {
  const delivery = { elementId: "Ship", calledProcessId: "Delivery" };
  assert.deepEqual(await read([pending("1")], [open("Ship", ship, null, 1, "Delivery")]), { known: true, untaken: [{ ...line, elements: [delivery] }] });
  const beside = [open("Ship"), open("Ship", ship, null, 1, "Delivery")];
  assert.deepEqual(await read([pending("1"), pending("2", { stand: PendingStand.Taken })], beside), { known: true, untaken: [{ ...line, elements: [...own("Ship"), delivery], among: true }] });
});

test("steps are told as certain where all that are open wait, and where one step is open more than once", async () => {
  assert.deepEqual((await read([pending("1"), pending("2")], [open("Ship"), open("Pack")])).untaken, [{ ...line, steps: 2, elements: own("Pack", "Ship") }]);
  assert.deepEqual((await read([pending("1")], [open("Ship"), open("Ship", ship, null, 2)])).untaken, [line]);
});

test("one handler is one line with its longest wait, and Scripts are a line of their own", async () => {
  const script = { protocol: scriptProtocol, operation: "javascript" };
  assert.deepEqual(await read(
    [pending("1"), pending("2", { scheduledAtMs: old - 5 }), pending("3", { taskQueue: handlerQueue("engine", bill), scheduledAtMs: old - 9 }), pending("4", { activity: "evaluateScript", taskQueue: scriptQueue("engine") })],
    [open("Ship"), open("Ship", ship, null, 2), open("Bill", bill), open("Sum", script)],
  ), { known: true, untaken: [
    { ...line, handler: bill, sinceMs: old - 9, elements: own("Bill") },
    { ...line, steps: 2, sinceMs: old - 5 },
    { ...line, handler: null, elements: own("Sum") },
  ] });
});

test("a Service Task bound to the protocol of Scripts waits for its handler, and the Script beside it for one of the engine", async () => {
  const script = { protocol: scriptProtocol, operation: "javascript" };
  const waits = [open("Bound", script), open("Sum", script)];
  const bound = pending("1", { taskQueue: handlerQueue("engine", script) });
  const both = { ...line, elements: own("Bound", "Sum"), among: true };
  assert.deepEqual(await read([bound], waits), { known: true, untaken: [{ ...both, handler: script }] });
  assert.deepEqual(await read([pending("2", { activity: "evaluateScript", taskQueue: scriptQueue("engine") })], waits), { known: true, untaken: [{ ...both, handler: null }] });
});

test("a step that is held or whose run is due later has no Activity, so it is not taken for the one that waits", async () => {
  const held = { occurrence: { processInstanceId: "I", elementId: "Held", activation: 1 } } as HeldStep;
  assert.deepEqual(await read([pending("1")], [open("Ship"), open("Held"), open("Due", ship, now + 1)], [pending("1")], [held]), { known: true, untaken: [line] });
});

test("a step that gave its slot back is told at once and since its first turn, whether it waits for a slot or has one again", async () => {
  const waits = [open("Ship"), open("Pack")];
  const back = waits.map(({ id }, index) => ({ occurrence: id, sinceMs: old - 100 + index, taken: false }));
  const told = (first: readonly PendingStep[], again = first) => readUntakenSteps(first, snapshot(waits, [], back), "engine", now, async () => again);
  const fresh = pending("1", { scheduledAtMs: now });
  const both = { ...line, steps: 2, sinceMs: old - 100, elements: own("Pack", "Ship") };
  assert.deepEqual(await told([]), { known: true, untaken: [both] });
  assert.deepEqual(await told([fresh]), { known: true, untaken: [both] }, "one of them stands in the queue again");
  assert.deepEqual(await told([pending("1"), pending("2")]), { known: true, untaken: [both] }, "none is counted twice");
  const one = { ...both, steps: 1, sinceMs: old - 99, among: true };
  assert.deepEqual(await told([{ ...fresh, stand: PendingStand.Taken }]), { known: true, untaken: [one] }, "a Worker has one of them, perhaps the older");
  assert.deepEqual(await told([fresh], [{ ...fresh, stand: PendingStand.Taken }]), { known: true, untaken: [one] });
  assert.deepEqual(await told([fresh], []), { known: true, untaken: [one] }, "one ended meanwhile, so a Worker had it");
  assert.deepEqual((await told([pending("1", { attempt: 2 })])).untaken, [{ ...one, reason: UntakenReason.NextAttemptNotTaken, sinceMs: old }, one].sort((left, right) => left.sinceMs - right.sinceMs));
});

test("a step that a Worker had before it gave its slot back never reads as one that nobody took, though its new Activity counts attempts from one", async () => {
  const waits = [open("Ship"), open("Pack")];
  const told = async (taken: readonly boolean[], first: readonly PendingStep[], of = waits) => (await readUntakenSteps(first,
    snapshot(of, [], of.map(({ id }, index) => ({ occurrence: id, sinceMs: old - 100 + index, taken: taken[index]! }))), "engine", now, async () => first))
    .untaken.map(({ reason, steps, sinceMs }) => [reason, steps, sinceMs]);
  const { NotTaken, NextAttemptNotTaken } = UntakenReason;
  assert.deepEqual(await told([true, false], []), [[NextAttemptNotTaken, 1, old - 100], [NotTaken, 1, old - 99]]);
  assert.deepEqual(await told([true, false], [pending("1"), pending("2")]), [[NextAttemptNotTaken, 1, old - 100], [NotTaken, 1, old - 99]]);
  assert.deepEqual(await told([true, true], [pending("1")]), [[NextAttemptNotTaken, 2, old - 100]]);
  assert.deepEqual(await told([true, false], [pending("1", { stand: PendingStand.Taken })]), [[NextAttemptNotTaken, 1, old - 100]], "a Worker has either of them");
  assert.deepEqual(await told([true], [pending("1", { stand: PendingStand.Taken })], [open("Ship")]), []);
  assert.deepEqual(await told([true], [pending("1", { activity: "evaluateScript", taskQueue: scriptQueue("engine") })], [open("Ship", { protocol: scriptProtocol, operation: "javascript" })]), [[NextAttemptNotTaken, 1, old - 100]]);
});

test("a step that nobody took once is untaken no more when its new Activity had a first attempt, though it waits for the next", async () => {
  const waits = [open("Ship")];
  const back = [{ occurrence: waits[0]!.id, sinceMs: old - 100, taken: false }];
  const told = async (over: Partial<PendingStep>) => (await readUntakenSteps([pending("1", over)], snapshot(waits, [], back), "engine", now, async () => [pending("1", over)])).untaken
    .map(({ reason, sinceMs }) => [reason, sinceMs]);
  assert.deepEqual(await told({ scheduledAtMs: now }), [[UntakenReason.NotTaken, old - 100]]);
  assert.deepEqual(await told({ scheduledAtMs: now + 50_000, attempt: 2 }), [], "it is in the pause after an attempt");
  assert.deepEqual(await told({ attempt: 2 }), [[UntakenReason.NextAttemptNotTaken, old]], "and untaken since that one, once it lasted");
});

test("a step that gave its slot back for lack of an answer reads as one that nobody takes only once its new Activity waited for five minutes", async () => {
  const waits = [open("Ship"), open("Pack")];
  const back = [{ occurrence: waits[0]!.id, sinceMs: null, taken: true }];
  const told = async (first: readonly PendingStep[]) => (await readUntakenSteps(first, snapshot(waits, [], back), "engine", now, async () => first)).untaken
    .map(({ reason, steps, sinceMs }) => [reason, steps, sinceMs]);
  const { NotTaken, NextAttemptNotTaken, Unanswered } = UntakenReason;
  assert.deepEqual((await told([pending("1", { scheduledAtMs: old + 1 })])).map(([reason]) => reason), [Unanswered]);
  assert.deepEqual(await told([pending("1")]), [[NextAttemptNotTaken, 1, old]]);
  assert.deepEqual(await told([pending("1"), pending("2", { scheduledAtMs: old - 7 })]), [[NotTaken, 1, old - 7], [NextAttemptNotTaken, 1, old]], "one of the two, and the time told is not too early");
  assert.equal((await readUntakenSteps([], snapshot(waits, [], back), "engine", now, never)).untaken.length, 1, "and the server is not asked again for it alone");
});

test("a step that nobody took is told beside one that gave its slot back for lack of an answer, and never disappears behind it", async () => {
  const waits = [open("Ship"), open("Pack")];
  const since = now - 20 * 3_600_000;
  const back = [{ occurrence: waits[0]!.id, sinceMs: since, taken: false }, { occurrence: waits[1]!.id, sinceMs: null, taken: true }];
  const told = async (...first: readonly PendingStep[]) => (await readUntakenSteps(first, snapshot(waits, [], back), "engine", now, async () => first)).untaken
    .map(({ reason, steps, sinceMs }) => [reason, steps, sinceMs]);
  const { NotTaken, NextAttemptNotTaken } = UntakenReason;
  const both = [[NotTaken, 1, since], [NextAttemptNotTaken, 1, old - 60_000]];
  const called = pending("2", { scheduledAtMs: old - 60_000 });
  assert.deepEqual(await told(called), both, "the first waits in the line");
  assert.deepEqual(await told(called, pending("3", { scheduledAtMs: old + 60_000 })), both, "it has a new Activity");
  assert.deepEqual(await told(called, pending("3", { scheduledAtMs: old - 120_000 })), both, "and so for long, which counts it once");
  assert.deepEqual(await told(), [[NotTaken, 1, since], [UntakenReason.Unanswered, 1, now - 3_600_000]], "neither has an Activity");
});

test("a step whose handler lets call after call run out is told from the sixth on, while one is under way as in the pause before it", async () => {
  // The pauses before the sixth attempt: 1, 2, 4, 8 and 16 s.
  const silent = pending("1", { attempt: 6, scheduledAtMs: now + 5_000, unanswered: true });
  const told = async (step: PendingStep, waits = [open("Ship")]) => readUntakenSteps([step], snapshot(waits), "engine", now, never);
  const row = { ...line, reason: UntakenReason.Unanswered, sinceMs: now - 26_000 };
  assert.deepEqual(await told(silent), { known: true, untaken: [row] }, "and the server is not asked again for it");
  assert.deepEqual(await told({ ...silent, stand: PendingStand.Taken, scheduledAtMs: now - 5_000 }), { known: true, untaken: [{ ...row, sinceMs: now - 36_000 }] });
  assert.deepEqual(await told(silent, [open("Ship"), open("Pack")]), { known: true, untaken: [{ ...row, elements: own("Pack", "Ship"), among: true }] });
  for (const over of [{ attempt: 5 }, { unanswered: false }, { stand: PendingStand.Over }]) assert.deepEqual(await told({ ...silent, ...over }), none, JSON.stringify(over));
  assert.deepEqual(await told(silent, []), none, "it ended between the two answers");
  assert.deepEqual((await read([{ ...silent, scheduledAtMs: old }], [open("Ship")])).untaken, [{ ...line, reason: UntakenReason.NextAttemptNotTaken }], "nobody takes it any more");
  assert.deepEqual((await read([silent, pending("2")], [open("Ship"), open("Pack")])).untaken.map(({ reason, steps }) => [reason, steps]), [[UntakenReason.NotTaken, 1], [UntakenReason.Unanswered, 1]]);
});

test("a step whose last call was lost with its Worker is told from the sixth on as that, beside one whose service is silent", async () => {
  const lost = pending("1", { attempt: 6, scheduledAtMs: now + 5_000, lost: true });
  const told = async (first: readonly PendingStep[], waits = [open("Ship")], back = false) => (await readUntakenSteps(first,
    snapshot(waits, [], back ? [{ occurrence: waits[0]!.id, sinceMs: null, taken: true }] : []), "engine", now, async () => first)).untaken.map(({ reason, steps, sinceMs }) => [reason, steps, sinceMs]);
  const { NextAttemptNotTaken, Unanswered, WorkerLost } = UntakenReason;
  const row = [WorkerLost, 1, now - 26_000];
  assert.deepEqual(await told([lost]), [row], "in the pause before a call");
  assert.deepEqual(await told([{ ...lost, stand: PendingStand.Taken, scheduledAtMs: now - 5_000 }]), [[WorkerLost, 1, now - 36_000]], "and while one is under way");
  for (const over of [{ attempt: 5 }, { lost: false }, { stand: PendingStand.Over }]) assert.deepEqual(await told([{ ...lost, ...over }]), [], JSON.stringify(over));
  assert.deepEqual(await told([{ ...lost, scheduledAtMs: old }]), [[NextAttemptNotTaken, 1, old]], "nobody takes it any more");
  const silent = pending("2", { attempt: 7, scheduledAtMs: now, unanswered: true });
  assert.deepEqual(await told([lost, silent], [open("Ship"), open("Pack")]), [[Unanswered, 1, now - 63_000], row]);
  for (const waits of [[open("Ship")], [open("Ship"), open("Pack")]]) assert.deepEqual(await told([lost], waits, true), [row], "one line for a step whose service was silent before");
});

test("a step that gave its slot back for lack of an answer stays told, by its new Activity's time and the hour before it", async () => {
  const waits = [open("Ship")];
  const hour = 3_600_000;
  const told = async (first: readonly PendingStep[], of = waits) => (await readUntakenSteps(first,
    snapshot(of, [], waits.map(({ id }) => ({ occurrence: id, sinceMs: null, taken: true }))), "engine", now, async () => first)).untaken.map(({ reason, steps, sinceMs }) => [reason, steps, sinceMs]);
  const { NotTaken, NextAttemptNotTaken, Unanswered } = UntakenReason;
  assert.deepEqual(await told([pending("1", { stand: PendingStand.Taken, scheduledAtMs: now - 9_000 })]), [[Unanswered, 1, now - 9_000 - hour]]);
  assert.deepEqual(await told([pending("1", { attempt: 3, scheduledAtMs: now + 1_000 })]), [[Unanswered, 1, now - 2_000 - hour]], "before the pauses of a second and of two");
  assert.deepEqual(await told([]), [[Unanswered, 1, now - hour]], "it waits for a slot, and when it gave the last one back is not known");
  assert.deepEqual(await told([pending("1", { attempt: 7, unanswered: true, scheduledAtMs: now })]), [[Unanswered, 1, now - 63_000 - hour]], "counted once");
  assert.deepEqual(await told([pending("1", { attempt: 2, unanswered: true })]), [[NextAttemptNotTaken, 1, old]], "one line for a step that nobody takes any more");
  const lost = pending("1", { attempt: 2, scheduledAtMs: old - 300_000 });
  for (const other of [[], [pending("2", { scheduledAtMs: now - 60_000 })]]) {
    assert.deepEqual(await told([lost, ...other], [...waits, open("Pack")]), [[NextAttemptNotTaken, 1, old - 300_000]], "one line too where its Worker was lost since");
  }
  assert.deepEqual(await told([pending("2", { scheduledAtMs: old - 7 }), pending("1")], [...waits, open("Pack")]), [[NotTaken, 1, old - 7], [NextAttemptNotTaken, 1, old]]);
  assert.deepEqual(await told([pending("2", { scheduledAtMs: now })], [...waits, open("Pack")]), [[Unanswered, 1, now - hour]], "the Activity may be the other's");
});

const notBegun = (attempt: number, scheduledAtMs: number): PendingStep =>
  pending("1", { activity: "evaluateScript", taskQueue: scriptQueue("engine"), attempt, scheduledAtMs, notBegun: true });

test("a Script that Workers take again and again without a process for it is told once its pauses alone make five minutes", async () => {
  const waits = [open("Sum", { protocol: scriptProtocol, operation: "javascript" })];
  // The pauses before the eleventh attempt: 1, 2, 4, 8, 16 and 32 s, then four of a minute.
  const due = now + 60_000;
  const since = due - 303_000;
  const later = since + untakenAfterMs;
  const told = { handler: null, reason: UntakenReason.NotBegun, steps: 1, sinceMs: since, elements: own("Sum"), among: false };
  const at = (nowMs: number, step = notBegun(11, due), again = step) => readUntakenSteps([step], snapshot(waits), "engine", nowMs, async () => [again]);
  assert.deepEqual(await at(later), { known: true, untaken: [told] }, "though the pause is not over");
  assert.deepEqual(await at(later - 1), none);
  assert.deepEqual(await at(later, notBegun(11, due), { ...notBegun(11, due), stand: PendingStand.Taken }), none, "a Worker may have begun it now");
  assert.deepEqual(await at(later, { ...notBegun(11, due), notBegun: false }), none, "its last attempt was begun");
  assert.deepEqual(await at(due + untakenAfterMs), { known: true, untaken: [{ ...told, reason: UntakenReason.NextAttemptNotTaken, sinceMs: due }] }, "and nobody takes it any more");
});

test("only the last failure of an Activity says how the attempt before ended, and only that of its own kind", () => {
  const raw = (name: string, type: string | null) => pendingSteps([{ activityId: "7", activityType: { name }, state: 1, attempt: 2, scheduledTime: { seconds: { toNumber: () => 1 } },
    activityOptions: { taskQueue: { name: "q" } }, lastFailure: type === null ? null : { applicationFailureInfo: { type } } }] as never)?.[0];
  assert.deepEqual([raw("evaluateScript", "ScriptNotBegun"), raw("evaluateScript", "WorkerStopped"), raw("evaluateScript", null), raw("executeEffect", "ScriptNotBegun")].map((step) => step?.notBegun), [true, false, false, false]);
  assert.deepEqual([raw("executeEffect", "HandlerTimeout"), raw("executeEffect", "Error"), raw("executeEffect", null), raw("evaluateScript", "HandlerTimeout")].map((step) => step?.unanswered), [true, false, false, false]);
});

test("only a missed sign of life of a service's call says that its Worker was lost", () => {
  // `temporal.api.enums.v1.TimeoutType`: 1 the time of the attempt, 2 and 3 the times in the queue, 4 the sign of life.
  const lost = (name: string, lastFailure: object | null) => pendingSteps([{ activityId: "7", activityType: { name }, state: 1, attempt: 2, scheduledTime: { seconds: { toNumber: () => 1 } },
    activityOptions: { taskQueue: { name: "q" } }, lastFailure }] as never)?.[0]?.lost;
  assert.deepEqual([1, 2, 3, 4].map((timeoutType) => lost("executeEffect", { timeoutFailureInfo: { timeoutType } })), [false, false, false, true]);
  assert.deepEqual([lost("executeEffect", { applicationFailureInfo: { type: "HandlerTimeout" } }), lost("executeEffect", null), lost("evaluateScript", { timeoutFailureInfo: { timeoutType: 4 } })], [false, false, false]);
});

test("the pauses reckoned with are those Temporal is told to make", () => {
  const { initialInterval, backoffCoefficient, maximumInterval } = transportRetry;
  for (let attempt = 1, paused = 0; attempt < 20; attempt += 1) {
    assert.equal(pausedBeforeMs(attempt), paused, String(attempt));
    paused += Math.min(maximumInterval, initialInterval * backoffCoefficient ** (attempt - 1));
  }
});
