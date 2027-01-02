/**
 * The schedule oracle's fast lane: admission's `flow.concurrentWrite` and `flow.concurrentInterference` refusals under
 * `BranchSchedule.orderInvariant` against every queue order of the closures they judge (`schedule-oracle.ts`), read
 * through the gate policy (`schedule-oracle-gate.ts`). Fixed rows pin the A5 review's five witness pairs, issue #211's
 * pair, two races only the adaptive Signal broadcast and removal reach, the B1 loop-item twin and the over-refusal B5 makes of its undeclared control, the two over-refusal
 * classes R1 and R2 the spike found after the A5 correction, the documented Signal-resumption bound the first hosted
 * hunt drew (seed 1008), the documented bounds the widened generator's hunts drew (a Call's output while its called
 * instance waits, the work after an Inclusive join, a value-blind equality or opening), and two refusals the narrowed entries "work
 * after a join" and "held body release" must not explain; one row pins the failures the order still chooses between; a seeded row shows
 * the gate fails F7, the loop-item under-refusal of the uncorrected A5 design; and a fixed seed's generated shapes must
 * hold no admitted race, those that end a compensating Event Sub-Process beside its handlers, those that open a
 * Conditional subscription beside a write of the name it reads, those whose handlers contest one input and those with a standing job included, nor must the joins
 * of one round commit two results when the order they fire in is drawn (DC16). The shapes whose data tell the compensation order must run it so.
 * One row per kind of command pins that a command the kernel's own order fails stays in the search, and two that the own order's result is compared with the explored ones.
 * One row broadcasts a Signal to what each of 302 drawn orders committed, since the population lists one State's receivers by their positions (CIB-INT-0030), which no proof covers.
 * The hosted job (`schedule-oracle.hosted-test.ts`) rotates seeds and runs the scenario corpus.
 */
import assert from "node:assert/strict";
import { test, type TestContext } from "node:test";

import {
  activity, base, boundary, callWork, catchEvent, definitionRef, duration, end, eventSubProcess, flow, gateway, hears, literalValue, loop, mapping, model, scope, serviceWork, signal,
  signalThrow, start, terminateThrow,
  text as literalText, throwing, throws, userWork, variable, wired, withOptions, writer,
} from "../../kernel/test/admission-refusal-support.ts";
import {
  bodyBesideWriters, boundariesInLine, boundaryOfHeld, completedBesideRemoval, conditionalsInLine, contestedPaths, disjointConditions, heldBeforeConditional, hostsBesideWriter, loopItemRedeclared, openedBesideWriter,
  unevaluatedHandler, whenPresent,
} from "../../kernel/test/a5-pairing-witnesses.ts";
import { compensateAll, handlerTask, userTask } from "../../kernel/test/compensation-support.ts";
import { arrivalBesideRound, jobReachesJoin, writeBesideCondition } from "../../kernel/test/join-round-witnesses.ts";
import type { Program } from "@bpmn-lean/kernel";
// guard-exception(16): lean-law Kernel.Step.Schedule: a broadcast over the states the closure commits under other schedules than the default, which Lean's runner never runs
import { hooks, itemList, reachOccurrence, referenceJson, signalReceiversOf, type State } from "@bpmn-lean/kernel";
import { FailureTag, HaltTag, SignalAddressTag } from "../../kernel/test/lean-paired.ts";
import { Action, admissionOf, checkedCodes, classify, failureOf, type Classified } from "./schedule-oracle-gate.ts";
import { atBounds, checkModel, commandsFor, declaringAll, everyOrder, kindOf, outcomeUnder, programOf, RaceTier, unforeseenRecords, type Bounds, type ModelVerdict, type Stimulus, vocabularyOf } from "./schedule-oracle.ts";
import { seededPick } from "./schedule-agreement.ts";
import { chainShapes, undoing } from "./schedule-oracle-chains.ts";
import { occurrenceBounds, occurrenceShapes } from "./schedule-oracle-occurrences.ts";
import { exitPlaces, exitShapes } from "./schedule-oracle-exits.ts";
import { instancePlaces, instanceShapes } from "./schedule-oracle-instances.ts";
import { outlivingPlaces, outlivingShapes } from "./schedule-oracle-outliving.ts";
import { coverageOf, emptyFamilies, hunt, type Family } from "./schedule-oracle-families.ts";
import { mergeKinds, meets, mergeShapes, type MergeShape } from "./schedule-oracle-merges.ts";
import { readinessShapes } from "./schedule-oracle-readiness.ts";
import { recordShapes } from "./schedule-oracle-records.ts";
import { cancelledHostWaits, resultShapes } from "./schedule-oracle-results.ts";
import { runShapes } from "./schedule-oracle-runs.ts";
import { contestedShapes, openedBounds, openedShapes, roundShapes, shapes, standingShapes, undoneShapes, type Shape } from "./schedule-oracle-shapes.ts";

type Json = Record<string, unknown>;
type Model = (program: Json) => Json;

const fixedBounds: Bounds = { depth: 3, cap: 5040, total: 50_000 };

/** Admission's verdict on `json`, the oracle's, and the gate's reading of both. */
function judged(json: Json, bounds: Bounds, scripted: readonly (readonly Stimulus[])[] = []): Readonly<{
  code: string | null; verdict: ModelVerdict; classified: Classified;
}> {
  const admission = admissionOf(programOf(json));
  const verdict = checkModel(json, bounds, scripted);
  return { code: admission.code, verdict, classified: classify(json, admission, verdict) };
}

const declared = (shape: Model): Json => wired(declaringAll(shape(base())));
const at = (elementId: string): Json => ({ processInstanceId: "I", elementId, activation: 1 });
const text = (value: string): Json => ({ kind: "string", value });

const pairs: ReadonlyArray<readonly [string, Model, Model, string]> = [
  ["F1 a parallel Multi-Instance body beside a writer chain", bodyBesideWriters("other"), bodyBesideWriters("items"), Action.Allowlisted],
  ["F2 Conditional catches in line", conditionalsInLine(false), conditionalsInLine(true), Action.Agree],
  ["F2 User Tasks with Conditional boundaries in line", boundariesInLine(false), boundariesInLine(true), Action.Agree],
  ["F3 a held task before a Conditional path writing its source", heldBeforeConditional(false), heldBeforeConditional(true), Action.Agree],
  ["F3 a held task with its own Conditional boundary writing its source", boundaryOfHeld(true), boundaryOfHeld(false), Action.Agree],
  ["#211 two Conditional boundaries on disjoint names one command fires", disjointConditions(false), disjointConditions(true), Action.Agree],
];

for (const [name, control, twin, twinAction] of pairs) {
  test(`schedule oracle: ${name}: admission admits the control, which races in no order, and refuses the twin`, () => {
    const admitted = judged(declared(control), fixedBounds);
    assert.equal(admitted.code, null);
    assert.equal(admitted.verdict.tier, RaceTier.None, admitted.verdict.racing ?? "");
    assert.equal(admitted.verdict.truncated, false);
    const refused = judged(declared(twin), fixedBounds);
    assert.equal(refused.classified.action, twinAction, JSON.stringify(refused.classified));
    assert.equal(refused.code, "flow.concurrentWrite");
  });
}

test("schedule oracle: a root start standing as its job leaves a Conditional handler unevaluated, which any write fires, so admission refuses it", () => {
  const bounds: Bounds = { depth: 1, cap: 5040, total: 50_000 };
  const began = judged(declared(unevaluatedHandler(false)), bounds);
  assert.equal(began.code, null);
  assert.equal(began.verdict.tier, RaceTier.None, began.verdict.racing ?? "");
  const stands = declared(unevaluatedHandler(true));
  const { code, verdict, classified } = judged(stands, bounds);
  assert.equal(code, "flow.concurrentInterference");
  assert.equal(verdict.tier, RaceTier.Data);
  assert.equal(classified.action, Action.Agree);
  // The search reaches states past a standing job, which only the job's own run leaves.
  const program = programOf(stands);
  const opened = outcomeUnder(program, [{ kind: "start", instanceId: "I", variables: [] }], () => 0);
  assert.ok(opened.ok);
  assert.deepEqual(commandsFor(program, stands, vocabularyOf(stands), opened.value, 1).map(([command]) => command).filter((command) => command.kind === "timerFire")
    .map((command) => (command.occurrence as Json).elementId), ["S"]);
});

/**
 * A write that can only make a condition true fires it whether the boundary opens before the write or after, but under
 * another unit (`hostsBesideWriter`): the order two such firings' work is numbered in then depends on the schedule.
 */
test("schedule oracle: two Conditional boundaries opened beside a write that can only make them true number their work by the schedule", () => {
  const bounds: Bounds = { depth: 1, cap: 5040, total: 50_000 };
  const admitted = judged(declared(hostsBesideWriter("other")), bounds);
  assert.equal(admitted.code, null);
  assert.equal(admitted.verdict.tier, RaceTier.None, admitted.verdict.racing ?? "");
  assert.equal(admitted.verdict.truncated, false);
  for (const refused of [judged(declared(hostsBesideWriter("go")), bounds), judged(declared(openedBesideWriter(2, "go")), { depth: 0, cap: 400, total: 400 })]) {
    assert.equal(refused.code, "flow.concurrentWrite");
    assert.equal(refused.verdict.tier, RaceTier.Journal);
  }
});

test("schedule oracle: F1's twin races in no order while A5b holds the body for good", () => {
  // A5 defers a held Multi-Instance body's release to stage A5b, so no write releases the twin's body and the refusal
  // guards a race the runtime cannot reach yet: the allowlist names it.
  const { classified } = judged(declared(bodyBesideWriters("items")), fixedBounds);
  assert.ok(classified.allowlisted.includes("held body release"), JSON.stringify(classified));
});

/**
 * A Signal catch `K` before a fork into `W1` and `W2`, writers of `a`, or of `a` and `b` when not `racing`: only a
 * broadcast to `K` begins the branches, so only the adaptive Signal command reaches the race.
 */
const signalBeforeSplit = (racing: boolean): Model => (program) => {
  const [first, firstInner] = writer("W1", "a", "one");
  const [second, secondInner] = writer("W2", racing ? "a" : "b", "two");
  return model([start("S"), catchEvent("K", signal()), gateway("F", "parallel"), ...first, ...second, end("E1"), end("E2")],
    [flow("s", "S", "K"), flow("k", "K", "F"), flow("f1", "F", "W1"), flow("f2", "F", "W2"), flow("w1", "W1", "E1"), flow("w2", "W2", "E2"),
      ...firstInner, ...secondInner])(program);
};

test("schedule oracle: a Signal catch before a split writing one name: admission refuses it and a broadcast reaches its race", () => {
  const admitted = judged(declared(signalBeforeSplit(false)), fixedBounds);
  assert.equal(admitted.code, null);
  assert.equal(admitted.verdict.tier, RaceTier.None, admitted.verdict.racing ?? "");
  const refused = judged(declared(signalBeforeSplit(true)), fixedBounds);
  assert.equal(refused.code, "flow.concurrentWrite");
  assert.equal(refused.verdict.tier, RaceTier.Data);
  assert.equal(refused.classified.action, Action.Agree);
  assert.match(refused.verdict.racing ?? "", /broadcast\(K\)/);
});

/**
 * The Signal Event Sub-Process `K` beside the User Task `U`, held while `a` is unset; its release runs a writer of `b` when
 * `writes`. One that does not interrupt is held once per broadcast, and one write of `a` releases both occurrences.
 */
const heldHandler = (writes: boolean): Model => (program) => {
  const [written, inner] = writer("KW", "b", "v", "K");
  return model([start("S"), activity("U", userWork()), end("E"),
    scope("K", eventSubProcess(signal(), false), {}, { inputs: [mapping("in", variable("a"), "dataAssociation")] }), start("KS", signal(), [], "K"),
    ...(writes ? written : []), end("KE", "none", "K")],
  [flow("s", "S", "U"), flow("u", "U", "E"), ...(writes ? [flow("k", "KS", "KW"), flow("kw", "KW", "KE"), ...inner] : [flow("k", "KS", "KE")])])(program);
};

test("schedule oracle: a handler held twice and released by one write: admission refuses one that writes and its two runs race", () => {
  const admitted = judged(declared(heldHandler(false)), fixedBounds);
  assert.equal(admitted.code, null);
  assert.equal(admitted.verdict.tier, RaceTier.None, admitted.verdict.racing ?? "");
  const refused = judged(declared(heldHandler(true)), fixedBounds);
  assert.equal(refused.code, "flow.concurrentWrite");
  assert.equal(refused.verdict.tier, RaceTier.Journal);
  assert.equal(refused.classified.action, Action.Agree);
  assert.match(refused.verdict.racing ?? "", /broadcast\(KS\) ; broadcast\(KS\)/);
});

test("schedule oracle: a Sub-Process one broadcast completes beside a Terminate End: admission refuses it and its output races", () => {
  const admitted = judged(declared(completedBesideRemoval("none")), fixedBounds);
  assert.equal(admitted.code, null);
  assert.equal(admitted.verdict.tier, RaceTier.None, admitted.verdict.racing ?? "");
  const refused = judged(declared(completedBesideRemoval(terminateThrow)), fixedBounds);
  assert.equal(refused.verdict.tier, RaceTier.Data);
  assert.equal(refused.code, "flow.concurrentInterference");
  assert.equal(refused.classified.action, Action.Agree);
});

test("schedule oracle: the paths two contested boundaries start: admission refuses them where one goes on beside the other, and a ranking reaches their race", () => {
  for (const control of [contestedPaths([true, true]), contestedPaths([false, true], false)]) {
    const admitted = judged(declared(control), fixedBounds);
    assert.equal(admitted.code, null);
    assert.equal(admitted.verdict.tier, RaceTier.None, admitted.verdict.racing ?? "");
  }
  for (const interrupts of [[false, true], [true, false]] as const) {
    const refused = judged(declared(contestedPaths(interrupts)), fixedBounds);
    assert.equal(refused.verdict.tier, RaceTier.Data);
    assert.match(refused.verdict.racing ?? "", interrupts[0] ? / ranking M,N/ : / ranking N,M/);
    assert.equal(refused.code, "flow.concurrentWrite");
    assert.equal(refused.classified.action, Action.Agree);
  }
});

/**
 * A fork into `W1` and `W2`, writers of the list `a`: `W1` leaves it `[x, y]`, `W2` `[x, y]` when not `reversed`, else
 * `[y, x]`, so the order the writers run in decides which order of the list the instance ends with.
 */
const listWriters = (reversed: boolean): Model => (program) => {
  const listWriter = (id: string, items: string[]): [Json[], Json[]] => [[
    scope(id, "embedded", {}, { outputs: [mapping("a", literalValue({ kind: "stringList", value: items }))] }, null),
    start(`${id}S`, null, [], id), end(`${id}E`, "none", id),
  ], [flow(`${id}s`, `${id}S`, `${id}E`)]];
  const [first, firstInner] = listWriter("W1", ["x", "y"]);
  const [second, secondInner] = listWriter("W2", reversed ? ["y", "x"] : ["x", "y"]);
  return model([start("S"), gateway("F", "parallel"), ...first, ...second, end("E1"), end("E2")],
    [flow("s", "S", "F"), flow("f1", "F", "W1"), flow("f2", "F", "W2"), flow("w1", "W1", "E1"), flow("w2", "W2", "E2"), ...firstInner, ...secondInner])(program);
};

test("schedule oracle: two writers leaving a list in opposite orders race in data, and a list is ordered data", () => {
  const same = judged(declared(listWriters(false)), fixedBounds);
  assert.equal(same.code, "flow.concurrentWrite");
  // The list is the same either way, but the writer that runs first creates the variable and the other updates it.
  assert.equal(same.verdict.tier, RaceTier.Journal);
  const reversed = judged(declared(listWriters(true)), fixedBounds);
  assert.equal(reversed.code, "flow.concurrentWrite");
  assert.equal(reversed.verdict.tier, RaceTier.Data);
  assert.equal(reversed.classified.action, Action.Agree);
  const admittedClaim = classify(declared(listWriters(true)), { code: null, refusals: [] }, reversed.verdict);
  assert.equal(admittedClaim.action, Action.Fail);
});

/**
 * B1's mechanism on a plain variable: `WX` installs `x`, then `U`, then a fork into `H`, a writer of `o` whose Data
 * Input Association reads `x`, and `U2` before the Conditional catch `C` on `go`, then `O2`, a writer of `o`. `H` holds
 * only once a command removed `x`, so a later write of `go` and `x` releases `H` beside `C`'s firing.
 */
const removedBeforeRelease: Model = (program) => {
  const [installed, installedInner] = writer("WX", "x", "v");
  const [held, heldInner] = writer("H", "o", "one", null, { inputs: [mapping("in", variable("x"), "dataAssociation")] });
  const [written, writtenInner] = writer("O2", "o", "two");
  return model([start("S"), ...installed, activity("U", userWork()), gateway("F", "parallel"), ...held, end("E1"), activity("U2", userWork()),
    catchEvent("C", whenPresent("go")), ...written, end("E2")],
  [flow("s", "S", "WX"), flow("wx", "WX", "U"), flow("u", "U", "F"), flow("fh", "F", "H"), flow("h", "H", "E1"), flow("fu", "F", "U2"),
    flow("u2", "U2", "C"), flow("c", "C", "O2"), flow("o2", "O2", "E2"), ...installedInner, ...heldInner, ...writtenInner])(program);
};

test("schedule oracle: a name the model installs, removed and written again, releases a held writer beside a Conditional path: refused, and a removal reaches its race", () => {
  const { code, verdict, classified } = judged(declared(removedBeforeRelease), { depth: 4, cap: 5040, total: 50_000 });
  assert.equal(code, "flow.concurrentWrite");
  assert.equal(verdict.tier, RaceTier.Data);
  assert.equal(classified.action, Action.Agree);
  assert.match(verdict.racing ?? "", /remove\([^)]*x[^)]*\)/);
});

/**
 * A fork into `A`, a Call whose called process `Q` waits at `QW`, and `X`, a Signal throw: `QW` is a User Task, or a
 * Signal catch the throw resumes when the Call's branch runs first and misses when it runs second.
 */
const callBesideSignalThrow = (catches: boolean): Model => (program) => ({
  ...model([start("S"), gateway("F", "parallel"), activity("A", callWork({ calledElement: literalText("Q") })), end("E1"), throwing("X", signalThrow),
    end("E2"), start("QS"), catches ? catchEvent("QW", signal()) : activity("QW", userWork()), end("QE")],
  [flow("s", "S", "F"), flow("fa", "F", "A"), flow("a", "A", "E1"), flow("fx", "F", "X"), flow("x", "X", "E2"), flow("q1", "QS", "QW"),
    flow("q2", "QW", "QE")])(program),
  processes: [{ definition: definitionRef("Q"), children: ["QS", "QW", "QE"], variables: [], executable: true, declarations: [], priorities: { job: null, task: null }, listeners: [] }],
});

test("schedule oracle: a Call whose called process waits at a Signal catch beside a Signal throw: admission refuses the twin it races in", () => {
  const admitted = judged(declared(callBesideSignalThrow(false)), fixedBounds);
  assert.equal(admitted.code, null);
  assert.equal(admitted.verdict.tier, RaceTier.None, admitted.verdict.racing ?? "");
  const twin = judged(declared(callBesideSignalThrow(true)), fixedBounds);
  assert.equal(twin.verdict.tier, RaceTier.Data);
  assert.equal(twin.classified.action, Action.Agree, `admission admits a model whose orders race: ${twin.verdict.racing ?? ""}`);
  assert.equal(twin.code, "flow.concurrentInterference");
});

// B1's twin races only after four commands, one a removal, which the adaptive search reaches at depth 4 in about two
// minutes and its control's whole depth 4 in about three (2026-12-09), so these rows run the review's sequence and
// `removedBeforeRelease` above pins the adaptive removal on the mechanism's smallest form.
const b1Script: readonly Stimulus[] = [
  { kind: "start", instanceId: "I", variables: [{ name: "items", value: { kind: "list", value: [text("one")] } }] },
  { kind: "command", occurrence: at("Y"), action: { kind: "completeUserTask", values: [] } },
  { kind: "command", occurrence: at("U"), action: { kind: "removeVariables", names: ["item"] } },
  { kind: "command", occurrence: at("U"), action: { kind: "completeUserTask", values: [] } },
  { kind: "command", occurrence: at("B"), action: { kind: "setVariables", values: [{ name: "go", value: text("cmd") }, { name: "item", value: text("x") }] } },
];

// B5 of the third K5b review: admission counts a loop's item as one a command may delete and a write may supply again
// (`packages/kernel/test/held-loop-item.test.ts`), declared or not, so it refuses the undeclared twin too, though under
// this profile's options no write lands a deleted undeclared item again and no scripted order races. No allowlist entry
// names the class: every generated shape declares its names (`declaringAll`), so this row is its one witness.
test("schedule oracle: B1, a loop item no declaration supplies again, is refused though no order races", () => {
  const { code, verdict, classified } = judged(wired(loopItemRedeclared(false)(base())), { depth: 1, cap: 5040, total: 50_000 }, [b1Script]);
  assert.equal(code, "flow.concurrentWrite");
  assert.equal(verdict.tier, RaceTier.None, verdict.racing ?? "");
  assert.equal(classified.action, Action.Report);
});

test("schedule oracle: B1, a loop item a process declares, is refused and its release races", () => {
  const { code, verdict, classified } = judged(wired(loopItemRedeclared(true)(base())), { depth: 0, cap: 5040, total: 50_000 }, [b1Script]);
  assert.equal(verdict.tier, RaceTier.Data);
  assert.equal(classified.action, Action.Agree);
  assert.equal(code, "flow.concurrentWrite");
});

/** R1's minimal witness: `S → C(a) → T → E`, `T`'s non-interrupting Conditional boundary on `b` leading to a writer of `a`. */
const sequenceBeforeNonInterrupting: Model = (program) => {
  const [written, inner] = writer("Tw", "a", "Tw");
  return model([start("S"), catchEvent("C", whenPresent("a")), activity("T", userWork(), { boundaries: [boundary("Tb", whenPresent("b"), { interrupting: false })] }),
    ...written, end("Te"), end("E")],
  [flow("l0", "S", "C"), flow("l1", "C", "T"), flow("l2", "T", "E"), flow("t1", "Tb", "Tw"), flow("t2", "Tw", "Te"), ...inner])(program);
};

/** R2's minimal witness: `S → F`, `F → U → J` and `F → C(a) → WB → J`, `WB` a writer of `b`, then `J → H → E`, `H` held on `b`. */
const anchorsAcrossJoin: Model = (program) => {
  const [written, inner] = writer("WB", "b", "WB");
  return model([start("S"), gateway("F", "parallel"), activity("U", userWork()), catchEvent("C", whenPresent("a")), ...written, gateway("J", "parallel"),
    activity("H", userWork(), { inputs: [mapping("input", variable("b"), "dataAssociation")] }), end("E")],
  [flow("s", "S", "F"), flow("f1", "F", "U"), flow("f2", "F", "C"), flow("u", "U", "J"), flow("c", "C", "WB"), flow("cw", "WB", "J"),
    flow("j", "J", "H"), flow("h", "H", "E"), ...inner])(program);
};

/** The hunt's seed-1008 shape: `S → F`, `F → K1 → W(a) → E1` and `F → K2 → X → E2`, `K1` and `K2` Signal catches, `X` a Signal throw. */
const signalPathWrites: Model = (program) => {
  const [written, inner] = writer("W", "a", "W");
  return model([start("S"), gateway("F", "parallel"), catchEvent("K1", signal()), ...written, end("E1"), catchEvent("K2", signal()),
    throwing("X", signalThrow), end("E2")],
  [flow("s", "S", "F"), flow("f1", "F", "K1"), flow("k1", "K1", "W"), flow("w", "W", "E1"), flow("f2", "F", "K2"), flow("k2", "K2", "X"),
    flow("x", "X", "E2"), ...inner])(program);
};

/**
 * A Call's output counted as written while its called process waits at a User Task (FLOW-SEMANTICS-SPEC
 * `orderInvariant` restriction), beside a held reader of the name it writes: the fork `F` into `H`, a User Task whose Data
 * Input Association reads `b`, and `A`, a Call whose output writes `b` while `Q` waits at `QU`. `parts` adds what the
 * narrowed allowlist entries must not take for the refusal's site.
 */
const callOutputBesideHeld = (parts: Json[], flows: Json[], ends: boolean): Model => (program) => ({
  ...model([start("S"), gateway("F", "parallel"), activity("H", userWork(), { inputs: [mapping("in", variable("b"), "dataAssociation")] }),
    activity("A", callWork({ calledElement: literalText("Q"), outputs: [mapping("b", literalValue({ kind: "string", value: "A" }))] })),
    ...(ends ? [end("E1"), end("E2")] : []), ...parts, start("QS"), activity("QU", userWork()), end("QE")],
  [flow("s", "S", "F"), flow("fh", "F", "H"), flow("fa", "F", "A"), ...(ends ? [flow("h", "H", "E1"), flow("a", "A", "E2")] : []), ...flows,
    flow("q1", "QS", "QU"), flow("q2", "QU", "QE")])(program),
  processes: [{ definition: definitionRef("Q"), children: ["QS", "QU", "QE"], variables: [], executable: true, declarations: [], priorities: { job: null, task: null }, listeners: [] }],
});

/** `H` and `A` meet at the join `J`, then a User Task `U` whose begin counts nothing. */
const joinBeforeInertTask = callOutputBesideHeld([gateway("J", "parallel"), activity("U", userWork()), end("E")],
  [flow("h", "H", "J"), flow("a", "A", "J"), flow("j", "J", "U"), flow("u", "U", "E")], false);

/** A third branch `U3`, then a sequential Multi-Instance Sub-Process held on `items`, which no split refusal names. */
const bodyOnAQuietBranch: Model = (program) => {
  const [written, inner] = writer("Mw", "c", "Mw", "M");
  return callOutputBesideHeld([activity("U3", userWork()), scope("M", "embedded", {}, { multiInstance: loop({ outputDataItem: null, mode: "sequential" }) }),
    start("Ms", null, [], "M"), ...written, end("Me", "none", "M"), end("E3")],
  [flow("fu", "F", "U3"), flow("u3", "U3", "M"), flow("m", "M", "E3"), flow("m1", "Ms", "Mw"), flow("m2", "Mw", "Me"), ...inner], true)(program);
};

for (const [name, shape, depth, entry] of [
  ["work after a join whose work counts nothing", joinBeforeInertTask, 3, "work after a join"],
  ["a held Multi-Instance body on a branch no split refusal names", bodyOnAQuietBranch, 2, "held body release"],
] as const) {
  test(`schedule oracle: ${name} beside another refusal: the entry "${entry}" does not explain it`, () => {
    const { code, verdict, classified } = judged(declared(shape), { depth, cap: 5040, total: 50_000 });
    assert.equal(code, "flow.concurrentWrite");
    assert.equal(verdict.tier, RaceTier.None, verdict.racing ?? "");
    assert.equal(verdict.truncated, false);
    assert.ok(!classified.allowlisted.includes(entry), JSON.stringify(classified));
  });
}

/**
 * The hunt's seed-2 shape: an Inclusive split `O` whose branch on `b` present writes `b`, whose branch on `b` present
 * waits at a User Task, and whose default flow goes straight to the Inclusive join `J`, then `WA`, a writer of `a`.
 */
const workAfterInclusiveJoin: Model = (program) => {
  const [first, firstInner] = writer("WB", "b", "WB");
  const [after, afterInner] = writer("WA", "a", "WA");
  const present = { simpleBoolean: { body: { isPresent: { name: "b" } } } };
  return model([start("S"), gateway("O", { inclusive: { candidates: ["c1", "c2"], default: "d" } }), ...first, activity("U", userWork()),
    gateway("J", { inclusive: { candidates: [], default: null } }), ...after, end("E")],
  [flow("s", "S", "O"), flow("c1", "O", "WB", present), flow("c2", "O", "U", present), flow("d", "O", "J"), flow("wb", "WB", "J"), flow("u", "U", "J"),
    flow("j", "J", "WA"), flow("wa", "WA", "E"), ...firstInner, ...afterInner])(program);
};

/** The hunts' value-blind equality: `S → U → E` and a non-interrupting Event Sub-Process on `b = cmd` whose body writes `b`. */
const equalityHandlerWrites: Model = (program) => {
  const [written, inner] = writer("VW", "b", "VW", "V");
  const equals = { condition: { payload: { condition: { simpleBoolean: { body: { stringEquals: { name: "b", value: "cmd" } } } }, variableName: null, variableEvents: [] } } };
  return model([start("S"), activity("U", userWork()), end("E"), scope("V", eventSubProcess(equals, false)), start("VS", equals, [], "V"), ...written,
    end("VE", "none", "V")],
  [flow("s", "S", "U"), flow("u", "U", "E"), flow("v1", "VS", "VW"), flow("v2", "VW", "VE"), ...inner])(program);
};

for (const [name, shape, entry, owner] of [
  ["R1, a Conditional catch before a host with a non-interrupting Conditional boundary", sequenceBeforeNonInterrupting,
    "R1: a non-interrupting Conditional boundary's host held or in sequence with another wake", "PLAN:A5b"],
  ["R2, a Conditional path and a held task a Parallel join orders", anchorsAcrossJoin, "R2: two wake anchors ordered through a Parallel join", "PLAN:A5b"],
  ["a Signal catch whose path writes beside another Signal catch", signalPathWrites, "Signal subscription as a resumption", "FLOW-SEMANTICS-SPEC"],
  ["a Call writing the name a held task beside it reads while its called process waits", callOutputBesideHeld([], [], true),
    "Call output while the called instance waits", "FLOW-SEMANTICS-SPEC"],
  ["a writer after the Inclusive join of a conditioned writer and a User Task", workAfterInclusiveJoin, "work after a join", "#162"],
  ["a Conditional boundary opened once beside a write that can only make it true", openedBesideWriter(1, "go"), "value-blind Conditional",
    "FLOW-SEMANTICS-SPEC"],
  ["a non-interrupting Event Sub-Process on an equality its own body's literal never meets", equalityHandlerWrites, "value-blind Conditional",
    "FLOW-SEMANTICS-SPEC"],
] as const) {
  test(`schedule oracle: ${name}, is refused though no order races, and the allowlist names it (${owner})`, () => {
    const { code, verdict, classified } = judged(declared(shape), fixedBounds);
    assert.equal(code, "flow.concurrentWrite");
    assert.equal(verdict.tier, RaceTier.None, verdict.racing ?? "");
    assert.equal(classified.action, Action.Allowlisted);
    assert.ok(classified.allowlisted.includes(entry), JSON.stringify(classified));
  });
}

test("schedule oracle: a deadline stops a model's exploration mid-enumeration and marks it truncated", () => {
  // B1's twin explores for about two minutes before its race (2026-12-09); one order's run is milliseconds.
  const started = performance.now();
  const verdict = checkModel(wired(loopItemRedeclared(true)(base())), { depth: 4, cap: 5040, total: 400_000, deadline: started + 200 });
  const elapsed = performance.now() - started;
  assert.equal(verdict.truncated, true);
  assert.ok(elapsed < 2_000, `the exploration overran its deadline by ${String(Math.round(elapsed - 200))} ms`);
});

/**
 * F7, the A5 review's loop-item probe: a parallel Multi-Instance body's writer, held on the instance's `item`, beside a
 * Conditional on `item` leading to a writer of the same name, under `undeclaredWrite = atInstanceRoot`, where a deleted
 * item written again lands at the instance root.
 */
const loopItemAtRoot: Model = (program) => {
  const [held, heldInner] = writer("B", "outcome", "released", "M", { inputs: [mapping("in_item", variable("item"), "dataAssociation")] });
  const [written, inner] = writer("W", "outcome", "conditional");
  return withOptions(model([start("S"), gateway("P", "parallel"), scope("M", "embedded", {}, { multiInstance: loop({ outputDataItem: null }) }),
    start("MS", null, [], "M"), activity("U", userWork(), {}, "M"), ...held, end("ME", "none", "M"), end("E1"), activity("U2", userWork()),
    catchEvent("C", whenPresent("item")), ...written, end("E2")],
  [flow("f", "S", "P"), flow("pm", "P", "M"), flow("pc", "P", "U2"), flow("u2", "U2", "C"), flow("m1", "MS", "U"), flow("m2", "U", "B"),
    flow("m3", "B", "ME"), flow("e1", "M", "E1"), flow("c", "C", "W"), flow("w", "W", "E2"), ...heldInner, ...inner])(program),
  { branchSchedule: "orderInvariant", undeclaredWrite: "atInstanceRoot", multiInstanceInputFailure: "rollback" });
};

const f7Script: readonly Stimulus[] = [
  { kind: "start", instanceId: "I", variables: [{ name: "items", value: { kind: "list", value: [text("one")] } }] },
  { kind: "command", occurrence: at("U2"), action: { kind: "completeUserTask", values: [] } },
  { kind: "command", occurrence: at("U"), action: { kind: "removeVariables", names: ["item"] } },
  { kind: "command", occurrence: at("U"), action: { kind: "completeUserTask", values: [] } },
  { kind: "command", occurrence: at("B"), action: { kind: "setVariables", values: [{ name: "item", value: text("x") }] } },
];

test("schedule oracle: F7's race fails the gate under the uncorrected A5 design's admission, and admission refuses its options beside orderInvariant", () => {
  const json = wired(loopItemAtRoot(base()));
  const verdict = checkModel(json, { depth: 0, cap: 5040, total: 50_000 }, [f7Script]);
  assert.equal(verdict.tier, RaceTier.Data);
  // The uncorrected design counted the item as installed under `atInstanceRoot` and admitted F7 (A5 review, 2026-12-09):
  // its verdict is injected, since the kernel keeps no switch back to it.
  assert.equal(classify(json, { code: null, refusals: [] }, verdict).action, Action.Fail);
  assert.equal(admissionOf(programOf(json)).code, "profile.branchSchedule.orderInvariant");
});

/**
 * `S -> T -> F`, the fork's `A` failing for want of a satisfied outgoing flow and its `B` arming a Timer whose deadline
 * leaves the representable range, so each branch fails the closure and the order decides which failure ends the attempt.
 */
function failingBranches(continuationFailure: string): Json {
  const never = { simpleBoolean: { body: { isPresent: { name: "go" } } } };
  const shape = model([
    start("S"), catchEvent("T", duration("PT2S")), gateway("F", "parallel"), activity("A", "none"), end("AE"), end("AX"),
    catchEvent("B", duration("P300000Y")), end("BE"),
  ], [
    flow("s", "S", "T"), flow("t", "T", "F"), flow("f1", "F", "A"), flow("f2", "F", "B"), flow("a", "A", "AE", never), flow("ax", "A", "AX", never),
    flow("b", "B", "BE"),
  ]);
  return wired(declaringAll(withOptions(shape(base()), { branchSchedule: "orderInvariant", continuationFailure, incidentProcessCancellation: continuationFailure === "incident" })));
}

test("schedule oracle: which of two failing branches runs first decides an admitted job's failure, and would decide whether a job that keeps incidents commits", () => {
  const stimuli: Stimulus[] = [
    { kind: "start", commandId: "start", instanceId: "I", variables: [] },
    { kind: "timerFire", commandId: "fire", occurrence: at("T"), logicalTimeMs: 2000, at: 2000 },
  ];
  const ends = (continuationFailure: string, code: string | null): string[] => {
    const program = programOf(failingBranches(continuationFailure));
    assert.equal(admissionOf(program).code, code);
    return [() => 0, (options: number) => options - 1].map((pick) => {
      const outcome = outcomeUnder(program, stimuli, pick);
      return outcome.ok ? "commits" : JSON.stringify(outcome.failure);
    }).sort();
  };
  const unrepresentable = JSON.stringify({ tag: FailureTag.Unsupported, code: "timer-deadline" });
  // An incident keeps a rolled-back attempt and refuses an unsupported one, so one order commits where the other refuses:
  // a reason admission refuses `continuationFailure = incident` beside `orderInvariant`.
  assert.deepEqual(ends("incident", "profile.branchSchedule.orderInvariant"), ["commits", unrepresentable]);
  // A rollback names the element whose micro-step failed (`HaltTag.Located`), so the order also decides the failed activity.
  const rolledBack = { tag: HaltTag.Located, element: "A", failure: { tag: FailureTag.RolledBack, code: "activity-no-outgoing-flow" } };
  assert.deepEqual(ends("rolledBack", null), [JSON.stringify(rolledBack), unrepresentable]);
});

/** One generated model the oracle checked, with admission's code. */
type Judged<S extends Shape> = Readonly<{ shape: S; code: string | null; verdict: ModelVerdict }>;

/** Holds `drawn` to the gate policy: no admitted race, and at least `least` of them checked, some racing, each of `codes` met. Returns what it checked. */
function holdNoAdmittedRace<S extends Shape>(t: TestContext, drawn: readonly S[], least: number, expected: readonly string[], bounds: Bounds = generatedBounds): Judged<S>[] {
  const all: Judged<S>[] = [];
  const tally = new Map<string, number>();
  const failures: string[] = [];
  const codes = new Map<string | null, number>();
  let checked = 0;
  let races = 0;
  for (const shape of drawn) {
    const admission = admissionOf(programOf(shape.json));
    const { code } = admission;
    if (code !== null && !checkedCodes.includes(code)) continue;
    const verdict = checkModel(shape.json, bounds, shape.scripted);
    const { action, allowlisted } = classify(shape.json, admission, verdict);
    checked += 1;
    all.push({ shape, code, verdict });
    codes.set(code, (codes.get(code) ?? 0) + 1);
    if (verdict.tier === RaceTier.Data || verdict.tier === RaceTier.Journal) races += 1;
    tally.set(action, (tally.get(action) ?? 0) + 1);
    if (action === Action.Fail) failures.push(`${shape.tag}: ${failureOf(verdict)}`);
    if (action === Action.Report) t.diagnostic(`report: ${code ?? ""} refuses ${shape.tag}, no race in ${String(verdict.orders)} orders`);
    if (action === Action.Allowlisted) t.diagnostic(`allowlisted: ${shape.tag}: ${allowlisted.join(", ")}`);
  }
  t.diagnostic(JSON.stringify(Object.fromEntries(tally)));
  // A lane whose shapes never race, or whose commands never reach a choice, would pass vacuously.
  assert.ok(checked >= least, `only ${String(checked)} shapes reached the oracle`);
  assert.ok(races > 0, "no generated shape raced in any order");
  for (const code of expected) assert.ok((codes.get(code) ?? 0) > 0, `no generated shape was refused with ${code}`);
  assert.deepEqual(failures, []);
  return all;
}

/** How many of `of`, admitted or refused as `admitted` says, `holds` of. */
const counted = <S extends Shape>(of: readonly Judged<S>[], admitted: boolean, holds: (one: Judged<S>) => boolean): number =>
  of.filter((one) => (one.code === null) === admitted && holds(one)).length;

/**
 * The fast lane's generated rows: a fixed seed, so a failure replays. One seed in four draws no shape refused with
 * `flow.concurrentInterference` (16 seeds, 2026-12-16), so after a change of the generator the seed may need one that does.
 */
const generatedSeed = 3;
const generatedCount = 60;
const generatedBounds: Bounds = { depth: 2, cap: 720, total: 5_000 };

test(`schedule oracle: ${String(generatedCount)} shapes of seed ${String(generatedSeed)} hold no admitted race`, (t) => {
  holdNoAdmittedRace(t, shapes(generatedSeed, generatedCount), generatedCount / 2, checkedCodes);
});

/**
 * The fast lane's shapes that end an Event Sub-Process beside the handlers it began: a fixed seed, so a failure replays,
 * and one that draws a Signal resuming both the catch before its Terminate End and a catch in a handler, a race admission
 * let through until it counted the handler as removed (8 of 119 seeds draw it, 2026-12-17).
 */
const undoneSeed = 20;
const undoneCount = 24;

test(`schedule oracle: ${String(undoneCount)} shapes of seed ${String(undoneSeed)} that end a compensating Event Sub-Process hold no admitted race`, (t) => {
  holdNoAdmittedRace(t, undoneShapes(undoneSeed, undoneCount), undoneCount / 2, ["flow.concurrentInterference"]);
});

/** The fast lane's shapes that open a Conditional subscription beside a write: a fixed seed, so a failure replays. */
const openedSeed = 2;
const openedCount = 16;

test(`schedule oracle: ${String(openedCount)} shapes of seed ${String(openedSeed)} that open a Conditional beside a write hold no admitted race`, (t) => {
  holdNoAdmittedRace(t, openedShapes(openedSeed, openedCount), openedCount / 2, ["flow.concurrentWrite"], openedBounds);
});

/** The fast lane's shapes whose handlers contest one input: a fixed seed, so a failure replays, of which it draws races admission let through until it compared the paths of a contest that both go on (2026-12-24). */
const contestedSeed = 1;
const contestedCount = 60;

test(`schedule oracle: ${String(contestedCount)} shapes of seed ${String(contestedSeed)} whose handlers contest one input hold no admitted race`, (t) => {
  holdNoAdmittedRace(t, contestedShapes(contestedSeed, contestedCount), contestedCount / 2, checkedCodes, openedBounds);
});

/**
 * The fast lane's shapes whose race needs two open occurrences of one element or two joins of one round: a fixed seed, so a
 * failure replays, and one that draws a race of two copies, of two Calls, of a Scope around one of two callers and of a path
 * that strays into another copy, each of which admission let through until 2026-12-24, within a third of the orders the hosted
 * lane runs (2 of 170 seeds do).
 */
const occurrenceSeed = 137;
const occurrenceCount = 40;
const fastOccurrenceBounds: Bounds = { ...occurrenceBounds, cap: 100, total: 400 };

test(`schedule oracle: ${String(occurrenceCount)} shapes of seed ${String(occurrenceSeed)} with two open occurrences or two joins of one round hold no admitted race`, (t) => {
  holdNoAdmittedRace(t, occurrenceShapes(occurrenceSeed, occurrenceCount), occurrenceCount / 2, checkedCodes, fastOccurrenceBounds);
});

/**
 * The fast lane's shapes in which one closure completes two compensable Activities: a fixed seed, so a failure replays, and one
 * that draws three races admission let through until it counted what a Signal or a write resumes as completed, and one it let through
 * while a loop excused a subject open twice (2026-12-24; 33 and 11 of 61 seeds draw one).
 */
const recordSeed = 19;
const recordCount = 40;

test(`schedule oracle: ${String(recordCount)} shapes of seed ${String(recordSeed)} whose records one closure leaves hold no admitted race`, (t) => {
  holdNoAdmittedRace(t, recordShapes(recordSeed, recordCount), recordCount / 2, checkedCodes, fastOccurrenceBounds);
});

/**
 * The fast lane's shapes whose records stand in several compensation runs, or in one closure a parked join or a returning token ran
 * on: fixed seeds, so a failure replays, which draw five races admission let through while it trusted an order between runs and
 * between two tokens, and that an element that waits for an input is never completed without one (2026-12-24).
 */
const runCount = 40;

for (const runSeed of [6, 17]) {
  test(`schedule oracle: ${String(runCount)} shapes of seed ${String(runSeed)} whose records several compensation runs hold keep no admitted race`, (t) => {
    holdNoAdmittedRace(t, runShapes(runSeed, runCount), runCount / 2, ["flow.concurrentInterference", "flow.concurrentWrite"], fastOccurrenceBounds);
  });
}

/** Holds that each of the `places` of the generator `name` has an admitted model with a choice of orders and a refused one that races. */
function holdEachPlace(all: readonly Judged<Shape>[], name: string, places: readonly string[]): void {
  for (const place of places) {
    const from = ({ shape }: Judged<Shape>): boolean => shape.tag.startsWith(`${name} ${place}:`);
    assert.ok(counted(all, true, (one) => from(one) && one.verdict.chosen.size > 0) >= 1, `no admitted model with a choice in ${name} ${place}`);
    assert.ok(counted(all, false, (one) => from(one) && [RaceTier.Data, RaceTier.Journal].some((tier) => tier === one.verdict.tier)) >= 1, `no refused model races in ${name} ${place}`);
  }
}

/**
 * The fast lane's shapes in which a raise leaves a handler, an Event Sub-Process or a Scope: a fixed seed, so a failure replays, which
 * draws races of five places admission let through while it trusted a catcher the run does not offer (2026-12-28).
 */
const exitSeed = 13;
const exitCount = 60;

test(`schedule oracle: ${String(exitCount)} shapes of seed ${String(exitSeed)} whose raise leaves the place it is made in hold no admitted race`, (t) => {
  const all = holdNoAdmittedRace(t, exitShapes(exitSeed, exitCount), exitCount / 2, checkedCodes, fastOccurrenceBounds);
  holdEachPlace(all, "exits", exitPlaces);
});

/**
 * The fast lane's shapes in which a compensation handler runs on after its Sub-Process has completed: a fixed seed, so a failure
 * replays, which draws a race in each of the six places admission let one through while it took a handler to run where it is declared
 * (2026-12-28).
 */
const outlivingSeed = 7;
const outlivingCount = 40;

test(`schedule oracle: ${String(outlivingCount)} shapes of seed ${String(outlivingSeed)} whose handler outlives its Sub-Process hold no admitted race`, (t) => {
  const all = holdNoAdmittedRace(t, outlivingShapes(outlivingSeed, outlivingCount), outlivingCount / 2, checkedCodes, fastOccurrenceBounds);
  holdEachPlace(all, "outliving", outlivingPlaces);
});

/**
 * The fast lane's shapes in which the instances of one loop begin different work, by an Event Sub-Process whose condition reads the item:
 * a fixed seed, so a failure replays (2026-12-28). The check of the instances against each other refuses with a code of its own, so the
 * refused model that races is looked for among those. Admission let such a model through while that check left out what an entry fires.
 */
const instanceSeed = 4;
const instanceCount = 60;

test(`schedule oracle: ${String(instanceCount)} shapes of seed ${String(instanceSeed)} whose instances differ hold no admitted race`, (t) => {
  const drawn = instanceShapes(instanceSeed, instanceCount);
  const all = holdNoAdmittedRace(t, drawn, instanceCount / 2, checkedCodes, fastOccurrenceBounds);
  for (const place of instancePlaces) {
    const from = (shape: Shape): boolean => shape.tag.startsWith(`instances ${place}: parallel`);
    assert.ok(counted(all, true, (one) => from(one.shape) && one.verdict.chosen.size > 0) >= 1, `no admitted parallel loop with a choice, ${place}`);
    assert.ok(drawn.some((shape) => from(shape) && admissionOf(programOf(shape.json)).code === "multiInstance.concurrentInstances" &&
      [RaceTier.Data, RaceTier.Journal].some((tier) => tier === checkModel(shape.json, fastOccurrenceBounds, shape.scripted).tier)), `no refused loop races, ${place}`);
  }
});

/** The draws only the hosted hunt makes (`Drawing.seldom`), a few of each generator that has them. */
test("schedule oracle: a Call as handler, a throw at one Activity, a held handler and a loop that ends early hold no admitted race", (t) => {
  const drawn = [2, 4].flatMap((seed) => [recordShapes, runShapes, chainShapes, readinessShapes].flatMap((shapesOf) => shapesOf(seed, 10, 200, true)));
  const extras = [/ in a Call$/u, /, only /u, / held for /u, /, loop /u];
  const wide = drawn.filter(({ tag }) => extras.some((extra) => extra.test(tag)));
  for (const extra of extras) assert.ok(wide.some(({ tag }) => extra.test(tag)), `no shape has ${String(extra)}`);
  holdNoAdmittedRace(t, wide, wide.length / 2, [], fastOccurrenceBounds);
  for (const { json, tag, scripted } of wide.filter(({ tag: drew }) => extras[1]!.test(drew))) {
    if (admissionOf(programOf(json)).code === null) assert.equal(undoing(json, scripted![0]!).wrong, null, tag);
  }
});

/**
 * The fast lane's shapes whose data tell the compensation order: a fixed seed, so a failure replays, which draws three models the
 * order check admitted before 2026-12-25 though handlers of theirs began too early.
 */
const chainSeed = 79;
const chainCount = 40;

test(`schedule oracle: ${String(chainCount)} shapes of seed ${String(chainSeed)} begin each admitted model's handlers in the order the data tell`, () => {
  const ran = chainShapes(chainSeed, chainCount).map(({ json, tag, scripted = [] }) =>
    ({ tag, admitted: admissionOf(programOf(json)).code === null, ...undoing(json, scripted[0] ?? []) }));
  assert.deepEqual(ran.filter(({ admitted, wrong }) => admitted && wrong !== null), []);
  // Neither side is empty: admitted models begin several handlers, and the data show a wrong order where admission refuses one.
  assert.ok(ran.filter(({ admitted, begun }) => admitted && begun > 1).length >= 5);
  assert.ok(ran.filter(({ admitted, wrong }) => !admitted && wrong !== null).length >= 2);
});

/** Of the same shapes, those in which one closure completes two subjects: admission must foresee it (`unforeseenRecords`), which it did not where an input releases a parked join (2026-12-25). */
test("schedule oracle: admission foresees every two subjects one closure completes, a parked join it releases included", () => {
  const missed: string[] = [];
  let pairs = 0;
  for (const shape of runShapes(1, runCount)) {
    for (const stimuli of shape.scripted ?? []) {
      const found = unforeseenRecords(programOf(shape.json), stimuli);
      pairs += found.pairs;
      missed.push(...found.unforeseen.map((pair) => `${shape.tag}: ${pair}`));
    }
  }
  assert.deepEqual(missed, []);
  assert.ok(pairs > 0, "no shape left two records in one closure");
});

/**
 * The fast lane's shapes with a standing job: a fixed seed, so a failure replays, and one that draws a root start standing
 * as its job over an unevaluated Conditional handler, a race admission let through until it refused the pair (3 of 12 seeds
 * draw it, 2026-12-23).
 */
const standingSeed = 2;
const standingCount = 40;

test(`schedule oracle: ${String(standingCount)} shapes of seed ${String(standingSeed)} with a standing job hold no admitted race`, (t) => {
  holdNoAdmittedRace(t, standingShapes(standingSeed, standingCount), standingCount / 2, checkedCodes, openedBounds);
});

/** The joins `J…` of the longest run of firings with no other unit between them, in the order they fired. */
function longestRound(program: Program, stimuli: readonly Stimulus[], pick: (options: number) => number): readonly string[] {
  const outcome = outcomeUnder(program, stimuli, pick);
  assert.ok(outcome.ok, JSON.stringify(outcome));
  let longest: string[] = [];
  let fired: string[] = [];
  for (const { cause, element } of outcome.value.journal) {
    fired = cause.tag === "idle" && element !== null && element.startsWith("J") ? [...fired, element] : [];
    if (fired.length > longest.length) longest = fired;
  }
  return longest;
}

const firstOption = (): number => 0;
const lastOption = (options: number): number => options - 1;
const startBare: Stimulus = { kind: "start", instanceId: "I", variables: [] };
const completed = (elementId: string): Stimulus => ({ kind: "command", occurrence: at(elementId), action: { kind: "completeUserTask", values: [] } });
const jobRan = (elementId: string): Stimulus => ({ kind: "timerFire", occurrence: { ...at(elementId), role: "job" }, logicalTimeMs: 0 });

const says = (name: string, value: string): Json => ({ simpleBoolean: { body: { stringEquals: { name, value } } } });
const whenSays = (name: string, value: string): Json => ({ condition: { payload: { condition: says(name, value), variableName: null, variableEvents: [] } } });
/** `opener` leads to the fork `F` into the choice `G`, which needs `x` to hold `w`, and `W`, which writes it: the kernel's own order takes `G` first and fails. */
const choiceBesideWriter = (opener: Json[], into: Json[], around: string | null = null): Json => {
  const [written, inner] = writer("W", "x", "w", around);
  return declared(model([start("S"), ...opener, gateway("F", "parallel", {}, around), gateway("G", { exclusive: { candidates: ["g", "h"], default: null } }, {}, around), ...written,
    end("E1", "none", around), end("E2", "none", around), end("E")],
    [...into, flow("f1", "F", "G"), flow("f2", "F", "W"), flow("g", "G", "E1", says("x", "w")), flow("h", "G", "E1", says("x", "v")), flow("w", "W", "E2"), ...inner]));
};
const behind = [flow("s", "S", "K"), flow("k", "K", "F")];

for (const [kind, json, opened] of [
  ["deliver", choiceBesideWriter([catchEvent("K", signal())], behind), []],
  ["setVariables", choiceBesideWriter([catchEvent("K", whenPresent("go"))], behind), []],
  // `R` hides the process's `go` behind one of its own, whose removal makes the condition true.
  ["removeVariables", choiceBesideWriter([scope("R", "embedded", {}, { inputs: [mapping("go", literalValue(text("no")))] }), start("Rs", null, [], "R"), catchEvent("K", whenSays("go", "yes"), [], "R")],
    [flow("s", "S", "R"), flow("r", "R", "E"), flow("rs", "Rs", "K"), flow("k", "K", "F")], "R"), [{ name: "go", value: text("yes") }]],
  // The value `U` submits leads to the fork, and is not the one `G` needs.
  ["completeUserTask", choiceBesideWriter([activity("U", userWork(), { outputs: [mapping("x", variable("x"))] }), gateway("X", { exclusive: { candidates: ["q"], default: "d" } })],
    [flow("s", "S", "U"), flow("u", "U", "X"), flow("q", "X", "F", says("x", "q")), flow("d", "X", "E")]), []],
  ["job", choiceBesideWriter([activity("K", "manual", { asyncBefore: true })], behind), []],
  ["timer", choiceBesideWriter([catchEvent("K", duration("PT1S"))], behind), []],
  ["success", choiceBesideWriter([activity("K", serviceWork("urn:p", "urn:o", null, true))], behind), []],
] as ReadonlyArray<readonly [string, Json, Json[]]>) {
  test(`schedule oracle: a command (${kind}) the kernel's own order fails and another order commits ends a sequence, and its orders differ`, () => {
    const program = programOf(json);
    assert.equal(admissionOf(program).code, "flow.concurrentWrite");
    const began: Stimulus = { ...startBare, variables: opened };
    const before = outcomeUnder(program, [began], firstOption);
    assert.ok(before.ok);
    const failing = commandsFor(program, json, vocabularyOf(json), before.value, 1).filter(([, after]) => after === null).map(([command]) => command);
    const found = failing.filter((command) => kindOf(command) === kind);
    assert.ok(found.length > 0, `no ${kind} is kept`);
    for (const command of found) assert.equal(everyOrder(program, [began, command], fixedBounds.cap).tier, RaceTier.Data);
  });
}

/**
 * The User Tasks `X1` and `X2` each lead to two of the subjects `Y`, `Z` and `W`, `Z` to both's, and a compensation throw follows all of them (K5b's B8).
 * The handlers complete where they begin, so that of `X1` or `X2` becomes ready while the throw's own batch still begins others.
 */
const overlapping = (): Json => wired({
  ...base(),
  elements: [start("S"), ...["F0", "F1", "F2", "JZ", "J"].map((id) => gateway(id, "parallel")), ...["X1", "X2", "Y", "Z", "W"].map((id) => userTask(id, `H${id}`)), end("E", compensateAll),
    ...["HX1", "HX2"].map((id) => handlerTask(id)), ...["HY", "HZ", "HW"].map((id) => activity(id, "manual", { incoming: [], outgoing: [], forCompensation: true }))],
  flows: ["S F0", "F0 X1", "F0 X2", "X1 F1", "X2 F2", "F1 Y", "F1 JZ", "F2 W", "F2 JZ", "JZ Z", "Y J", "Z J", "W J", "J E"].map((pair) => {
    const [from, to] = pair.split(" ") as [string, string];
    return flow(`${from}_${to}`, from, to);
  }),
});
const overlapped: readonly Stimulus[] = [startBare, ...["X1", "X2", "Y", "Z", "W"].map(completed)];

test("schedule oracle: the kernel's own order begins a ready handler within a draining batch, which no explored order does, and commits what each of them commits", () => {
  const program = programOf(overlapping());
  assert.equal(admissionOf(program).code, null);
  const verdict = everyOrder(program, overlapped, fixedBounds.cap);
  assert.deepEqual([verdict.tier, verdict.truncated, verdict.own, verdict.ownRun], [RaceTier.None, false, true, false]);
});

/** `overlapping` one entry short of what its own order scans, so that the kernel stops where every explored order commits: a known limit of the work bound (K5b's M7), here a difference to find. */
function shortOfOwnOrder(): Json {
  const json = overlapping();
  const { work } = atBounds(programOf(json), overlapped, fixedBounds.cap)!;
  const options = json.options as Json;
  return { ...json, options: { ...options, bounds: { ...(options.bounds as Json), closureWork: work - 1 } } };
}

test("schedule oracle: an own order that commits what no explored order does fails the gate, admitted or refused", () => {
  const short = shortOfOwnOrder();
  const verdict = checkModel(short, { depth: 0, cap: fixedBounds.cap, total: fixedBounds.total }, [overlapped]);
  assert.match(verdict.apart ?? "", /completeUserTask\(W\)$/u);
  assert.deepEqual(verdict.prefixes.map(({ own }) => own), [true, true, true, true, true, false]);
  assert.equal(classify(short, { code: null, refusals: [] }, verdict).action, Action.Fail);
  // Cut off after its first order, the search cannot say that no other order commits the same, only that these two differ.
  const cut = checkModel(short, { depth: 0, cap: 1, total: fixedBounds.total }, [overlapped]);
  assert.deepEqual([cut.truncated, cut.apart, cut.tier], [true, null, RaceTier.Data]);
  assert.equal(cut.prefixes.at(-1)!.own, null);
  assert.match(cut.racing ?? "", /completeUserTask\(W\), picks \[[\d,]*\] against own$/u);
  assert.equal(classify(short, { code: null, refusals: [] }, cut).action, Action.Fail);
  assert.equal(classify(short, admissionOf(programOf(declared(signalBeforeSplit(true)))), { ...verdict, tier: RaceTier.None }).action, Action.Fail);
});

const rounds: ReadonlyArray<readonly [string, Model, readonly Stimulus[]]> = [
  ["one leads to a write the other's condition reads", writeBesideCondition("J1", "J2"), [startBare, completed("A"), completed("U")]],
  ["one leads a job to the other", jobReachesJoin("J1", "J2"), [startBare, jobRan("J1"), completed("U")]],
  ["one leads a second arrival to the other", arrivalBesideRound("J1", "J2"), [startBare]],
];

for (const [name, shape, stimuli] of rounds) {
  test(`schedule oracle: two joins ready at one rest fire in either order and commit alike: ${name}`, () => {
    const program = programOf(declared(shape));
    assert.equal(admissionOf(program).code, null);
    const { tier, truncated } = everyOrder(program, stimuli, fixedBounds.cap);
    assert.equal(tier, RaceTier.None);
    assert.equal(truncated, false);
    assert.deepEqual(longestRound(program, stimuli, firstOption), ["J1", "J2"]);
    assert.deepEqual(longestRound(program, stimuli, lastOption), ["J2", "J1"]);
  });
}

/**
 * The fast lane's generated rounds: a fixed seed, so a failure replays, and one whose shapes race where each join drains
 * before the next fires (7 of the 24 admitted, 2026-12-17).
 */
const roundSeed = 2;
const roundCount = 40;
const roundCap = 120;

test(`schedule oracle: the rounds of ${String(roundCount)} shapes of seed ${String(roundSeed)} commit alike in every order of their firings`, (t) => {
  const stimuli = [startBare, completed("U")];
  const races: string[] = [];
  let checked = 0;
  let drawn = 0;
  for (const shape of roundShapes(roundSeed, roundCount)) {
    const program = programOf(shape.json);
    if (admissionOf(program).code !== null) continue;
    checked += 1;
    if (longestRound(program, stimuli, firstOption).length > 1) drawn += 1;
    const { tier } = everyOrder(program, stimuli, roundCap);
    if (tier === RaceTier.Data || tier === RaceTier.Journal) races.push(`${shape.tag}: ${tier} race`);
  }
  t.diagnostic(`${String(checked)} admitted shapes, ${String(drawn)} with a round of two joins or more`);
  assert.deepEqual(races, []);
  // Shapes whose joins never stand ready together would pass vacuously.
  assert.ok(drawn >= 10, `only ${String(drawn)} shapes drew a round of two joins`);
});

/**
 * The fast lane's shapes whose closures an effect's result or a Timer begins: a fixed seed, so a failure replays, which draws refused
 * models that race on a business Error, on a success and on a Timer, the controls of the three, beside admitted ones that take each.
 */
const resultSeed = 2;
const resultCount = 40;

test(`schedule oracle: ${String(resultCount)} shapes of seed ${String(resultSeed)} whose closures an effect result or a Timer begins hold no admitted race`, (t) => {
  const all = holdNoAdmittedRace(t, resultShapes(resultSeed, resultCount), resultCount / 2, checkedCodes, { depth: 0, cap: 100, total: 400 });
  for (const kind of ["businessFailure", "success", "timer"]) {
    const chooses = ({ verdict }: Judged<Shape>): boolean => (verdict.chosen.get(kind) ?? 0) > 0;
    const cancels = ({ shape }: Judged<Shape>): boolean => (shape.scripted ?? []).some((stimuli) => kindOf(stimuli.at(-1)!) === kind && cancelledHostWaits(shape.json, stimuli).length > 0);
    // An admitted model has a choice in a closure the input begins, and one in which it cancels another Timer or effect.
    assert.ok(counted(all, true, chooses) >= 2, `no choice after a ${kind}`);
    assert.ok(counted(all, true, cancels) >= 2, `no ${kind} cancels a Timer or an effect`);
    assert.ok(counted(all, false, ({ verdict }) => verdict.tier === RaceTier.Data && new RegExp(`${kind}\\([^;]*\\), picks`, "u").test(verdict.racing ?? "")) >= 1, `no refused model races on a ${kind}`);
  }
});

/**
 * The fast lane's shapes whose compensation run begins readiness work beside a draining batch (K5b's B8), each also near the bounds of
 * the closure that throws: a fixed seed, so a failure replays, which draws refused models whose orders differ, there too.
 */
const readinessSeed = 1;
const readinessCount = 24;

test(`schedule oracle: ${String(readinessCount)} shapes of seed ${String(readinessSeed)} whose handlers are ready while a batch drains commit alike, near their closure's bounds too`, (t) => {
  const all = holdNoAdmittedRace(t, readinessShapes(readinessSeed, readinessCount), readinessCount / 2, ["flow.concurrentWrite"], { depth: 0, cap: 100, total: 400 });
  // The kernel's own order takes the ready handler first, as no explored order does.
  assert.ok(counted(all, true, ({ verdict }) => verdict.unlisted > 0) >= 2, "no handler was ready while a batch drained");
  const near = all.flatMap(({ shape, code }) => {
    const verdict = atBounds(programOf(shape.json), shape.scripted![0]!, 60);
    return verdict === null ? [] : [{ code, tag: shape.tag, verdict }];
  });
  assert.deepEqual(near.filter(({ code, verdict }) => code === null && verdict.wrong !== null).map(({ tag, verdict }) => `${tag}: ${verdict.wrong ?? ""}`), []);
  assert.ok(near.some(({ code, verdict }) => code !== null && verdict.wrong !== null), "no refused model's orders differ near the bounds");
  // One entry short of what the own order scans, some orders commit; with just as many, some stop.
  assert.ok(near.filter(({ code, verdict }) => code === null && verdict.cheaper > 0).length >= 2);
  assert.ok(near.filter(({ code, verdict }) => code === null && verdict.dearer > 0).length >= 2);
});

/**
 * The fast lane's shapes in which lines of work merge within one closure (PF61): a fixed seed, so a failure replays, which draws of
 * each kind of merge admitted models that reach it with a choice of orders, and refused ones that reach it and race.
 */
const mergeSeed = 1;
const mergeCount = 50;

test(`schedule oracle: ${String(mergeCount)} shapes of seed ${String(mergeSeed)} whose lines of work merge in one closure hold no admitted race`, (t) => {
  const all = holdNoAdmittedRace(t, mergeShapes(mergeSeed, mergeCount), mergeCount / 2, checkedCodes, { depth: 0, cap: 100, total: 400 });
  for (const kind of mergeKinds) {
    const met = ({ shape }: Judged<MergeShape>): boolean => shape.kind === kind && meets(shape);
    assert.ok(counted(all, true, (one) => met(one) && one.verdict.chosen.size > 0) >= 2, `no admitted model reaches ${kind}`);
    assert.ok(counted(all, false, (one) => met(one) && (one.verdict.tier === RaceTier.Data || one.verdict.tier === RaceTier.Journal)) >= 1, `no refused model races in ${kind}`);
  }
});

const along = (...paths: readonly string[]): Json[] => paths.flatMap((path) => {
  const ids = path.split(" ");
  return ids.slice(1).map((id, index) => flow(`${ids[index]!}_${id}`, ids[index]!, id));
});

/** `X` begins two Tasks without a start Event, and the start listener of each raises. */
const raisingListeners = (): Json => {
  const audited = { listeners: [{ event: "start", implementation: { handler: { payload: { family: "delegateExpression", text: "${audit}", delegateRoot: "audit", fields: [] } } } }] };
  return declared(model([start("S"), scope("X", "embedded"), activity("A", "none", audited, "X"), activity("B", "none", audited, "X"), end("E")], along("S X E")));
};
/** `U` leads to a throw that starts the non-interrupting handler `Z` of `X` and to one that lets `X` complete. */
const handlerBesideCompletion = (): Json => declared(model([
  start("S"), gateway("G", "parallel"), activity("U", userWork()), gateway("F", "parallel"), throwing("T1", throws("A")), throwing("T2", throws("B")), end("E1"), end("E2"), end("E3"),
  scope("X", "embedded"), start("Xs", null, [], "X"), catchEvent("C", hears("B"), [], "X"), end("Xe", "none", "X"),
  scope("Z", eventSubProcess(hears("A"), false), {}, { incoming: [], outgoing: [] }, "X"), start("Zs", hears("A"), [], "Z"), activity("W", userWork(), {}, "Z"), end("Ze", "none", "Z"),
], along("S G U F T1 E1", "F T2 E2", "G X E3", "Xs C Xe", "Zs W Ze")));

test("schedule oracle: PF64's two models, whose races no pair of conflicting units shows, are refused and commit different results", () => {
  const trap = programOf(handlerBesideCompletion());
  assert.equal(admissionOf(trap).code, "flow.concurrentInterference");
  assert.equal(everyOrder(trap, [startBare, completed("U")], fixedBounds.cap).tier, RaceTier.Data);

  // No profile that leaves the order open runs a listener.
  const raising = programOf(raisingListeners());
  assert.equal(admissionOf(raising).code, "listener.execution.profile");
  const answers: Json[] = [];
  const began = (): Stimulus => ({ ...startBare, answers });
  for (const pick of [firstOption, lastOption]) {
    const outcome = outcomeUnder(raising, [began()], pick);
    if (outcome.ok || outcome.failure.tag !== HaltTag.Request) continue;
    const request = outcome.failure.request.payload as unknown as Json;
    answers.push({ kind: "listener", request, answer: { kind: "raised", code: request.holder, message: "m", operations: [] } });
  }
  assert.deepEqual(answers.map(({ request }) => (request as Json).holder).sort(), ["A", "B"]);
  assert.equal(everyOrder(raising, [began()], fixedBounds.cap).tier, RaceTier.Data);
});

/**
 * Waits for the Signal `Sig` in every kind of place one State has: the catch `P` two steps after the split; `L`'s two
 * catches in the Call `C`, under its interrupting boundary, and in each instance of the Multi-Instance Call `D`, under a
 * non-interrupting one; the Event Sub-Process `H`; and, once the User Task `U` is done, the Call `V` under its own.
 */
const manyListeners = (): Json => {
  const guarded = (id: string, interrupting: boolean, over: Json = {}): Json =>
    activity(id, callWork({ calledElement: literalText("L") }), { boundaries: [boundary(`${id}b`, hears("Sig"), { interrupting })], ...over });
  return declared((program) => ({
    ...model([
      start("S"), gateway("F", "parallel"), activity("M1", "manual"), activity("M2", "manual"), catchEvent("P", hears("Sig")), guarded("C", true),
      guarded("D", false, { multiInstance: loop({ outputDataItem: null }) }), activity("U", userWork()), guarded("V", true),
      ...["C", "D", "V"].map((id) => activity(`${id}r`, userWork())), ...["P", "C", "D", "V", "Cr", "Dr", "Vr"].map((id) => end(`${id}e`)),
      scope("H", eventSubProcess(hears("Sig"), false), {}, { incoming: [], outgoing: [] }), start("Hs", hears("Sig"), [], "H"), activity("Hu", userWork(), {}, "H"), end("He", "none", "H"),
      start("Ls"), gateway("Lf", "parallel"), catchEvent("La", hears("Sig")), catchEvent("Lb", hears("Sig")), end("Lae"), end("Lbe"),
    ], along("S F M1 M2 P Pe", "F C Ce", "F D De", "F U V Ve", "Cb Cr Cre", "Db Dr Dre", "Vb Vr Vre", "Hs Hu He", "Ls Lf La Lae", "Lf Lb Lbe"))(program),
    processes: [{ definition: definitionRef("L"), children: ["Ls", "Lf", "La", "Lb", "Lae", "Lbe"], variables: [], executable: true, declarations: [],
      priorities: { job: null, task: null }, listeners: [] }],
  }));
};

test("schedule oracle: a broadcast's receivers and the one that wins are the same under 302 schedules of the steps before it", () => {
  const json = manyListeners();
  const program = programOf(json);
  assert.equal(admissionOf(program).code, null);
  const address = { tag: SignalAddressTag.Qualified, ref: { namespace: null, localName: "Sig" } } as const;
  const named = (elementId: string): Json => ({ ...at(elementId), processInstanceId: "z" });
  const inputs: Stimulus[] = [
    { kind: "start", instanceId: "z", variables: [{ name: "items", value: { kind: "list", value: [text("i"), text("j")] } }] },
    { kind: "command", occurrence: named("U"), action: { kind: "completeUserTask", values: [] } },
  ];
  let choices = 0;
  const broadcast = (pick: (options: number) => number): Readonly<{ entries: string[]; left: string[] }> => {
    const outcome = outcomeUnder(program, inputs, (options) => { if (options > 1) choices += 1; return pick(options); });
    assert.ok(outcome.ok, JSON.stringify(outcome));
    let state: State = outcome.value;
    const entries = signalReceiversOf(program, state, address, null).map((target) => {
      const reached = reachOccurrence(hooks, program, state, address, [], null, target, 0);
      const { processInstanceId, elementId } = referenceJson(target) as { processInstanceId: string; elementId: string };
      if (reached.skipped) return `skipped ${processInstanceId} ${elementId}`;
      assert.ok(reached.outcome.ok, JSON.stringify(reached.outcome));
      state = reached.outcome.value;
      return `delivered ${processInstanceId} ${elementId}`;
    });
    return { entries, left: itemList(state.openItems).map((item) => JSON.stringify(item.id)) };
  };
  const own = broadcast(firstOption);
  // By depth, the root's waits before those of the instances its Calls entered; `V` waits only since the second input.
  assert.deepEqual(own.entries, [
    "delivered z Hs", "delivered z Cb", "delivered z Db", "delivered z P", "skipped call:1:z:1:C:1 La", "skipped call:1:z:1:C:1 Lb",
    "delivered call:1:z:1:D:1 La", "delivered call:1:z:1:D:1 Lb", "delivered call:1:z:1:D:2 La", "delivered call:1:z:1:D:2 Lb",
    "delivered z Vb", "skipped call:1:z:1:V:1 La", "skipped call:1:z:1:V:1 Lb",
  ]);
  for (const pick of [lastOption, ...Array.from({ length: 300 }, (_, seed) => seededPick(seed))]) assert.deepEqual(broadcast((options) => pick(options, 0)), own);
  assert.ok(choices > 300, `${String(choices)} choices`);
});

test("schedule oracle: a hunt reaches each family, counts every model it draws, and reports a failure and a family that covers nothing", () => {
  const bounds: Bounds = { depth: 0, cap: 100, total: 400 };
  const shapeOf = (json: Json, scripted: readonly (readonly Stimulus[])[] = []): Shape => ({ json, tag: "one", nodes: 0, scripted });
  const drawing = (name: string, ...drawn: readonly Shape[]): Family => ({ name, share: 1, perSeed: drawn.length, draw: () => drawn, bounds });
  const ran = hunt([
    drawing("apart", shapeOf(shortOfOwnOrder(), [overlapped])),
    drawing("sound", shapeOf(overlapping(), [overlapped]), shapeOf(handlerBesideCompletion(), [[startBare, completed("U")]])),
    drawing("elsewhere", shapeOf(raisingListeners())),
  ], 7, performance.now() + 1500);
  assert.ok(ran.failures.length > 0);
  // The deadline may cut the last model's search, which then names the two orders it saw differ.
  for (const failure of ran.failures) assert.match(failure, /^apart, seed \d+: one: (?:the own order commits what no other does on |data race on .* against own$)/u);
  assert.deepEqual(emptyFamilies(ran), ["apart", "elsewhere"]);
  // One result by other steps is counted apart from a result no order commits.
  assert.ok(ran.covered.get("sound")!.own.otherSteps > 0);
  assert.equal(ran.covered.get("sound")!.own.missing, 0);
  assert.ok(ran.covered.get("apart")!.own.missing > 0);
  for (const [name, covered] of ran.covered) {
    assert.ok(covered.drawn > 1, name);
    assert.equal(covered.drawn, covered.admitted + covered.refused + covered.elsewhere, name);
    assert.match(coverageOf(name, covered), new RegExp(`^${name}: ${String(covered.seeds)} seeds to ${String(6 + covered.seeds)}, `, "u"));
  }
});
