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
  ({ id, activity: "executeEffect", taskQueue: handlerQueue("engine", ship), stand: PendingStand.Waiting, attempt: 1, scheduledAtMs: old, notBegun: false, ...over });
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
  assert.deepEqual(pendingSteps([raw(1)] as never), [{ id: "7", activity: "executeEffect", taskQueue: "q", stand: Waiting, attempt: 2, scheduledAtMs: 1_700_000_000_005, notBegun: false }]);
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

test("a step that gave its slot back for lack of an answer is untaken only once nobody took its new Activity for five minutes, and reads as one that a Worker had", async () => {
  const waits = [open("Ship"), open("Pack")];
  const back = [{ occurrence: waits[0]!.id, sinceMs: null, taken: true }];
  const told = async (first: readonly PendingStep[]) => (await readUntakenSteps(first, snapshot(waits, [], back), "engine", now, async () => first)).untaken
    .map(({ reason, steps, sinceMs }) => [reason, steps, sinceMs]);
  const { NotTaken, NextAttemptNotTaken } = UntakenReason;
  assert.deepEqual(await told([]), [], "it waits for a slot");
  assert.deepEqual(await told([pending("1", { scheduledAtMs: old + 1 })]), []);
  assert.deepEqual(await told([pending("1")]), [[NextAttemptNotTaken, 1, old]]);
  assert.deepEqual(await told([pending("1"), pending("2", { scheduledAtMs: old - 7 })]), [[NotTaken, 1, old - 7], [NextAttemptNotTaken, 1, old]], "one of the two, and the time told is not too early");
  assert.deepEqual(await readUntakenSteps([], snapshot(waits, [], back), "engine", now, never), none, "and the server is not asked again for it alone");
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
  assert.deepEqual(await told(), [[NotTaken, 1, since]]);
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

test("only the last failure of a Script's own Activity says that it was not begun", () => {
  const raw = (name: string, type: string | null) => pendingSteps([{ activityId: "7", activityType: { name }, state: 1, attempt: 2, scheduledTime: { seconds: { toNumber: () => 1 } },
    activityOptions: { taskQueue: { name: "q" } }, lastFailure: type === null ? null : { applicationFailureInfo: { type } } }] as never)?.[0]?.notBegun;
  assert.deepEqual([raw("evaluateScript", "ScriptNotBegun"), raw("evaluateScript", "WorkerStopped"), raw("evaluateScript", null), raw("executeEffect", "ScriptNotBegun")], [true, false, false, false]);
});

test("the pauses reckoned with are those Temporal is told to make", () => {
  const { initialInterval, backoffCoefficient, maximumInterval } = transportRetry;
  for (let attempt = 1, paused = 0; attempt < 20; attempt += 1) {
    assert.equal(pausedBeforeMs(attempt), paused, String(attempt));
    paused += Math.min(maximumInterval, initialInterval * backoffCoefficient ** (attempt - 1));
  }
});
