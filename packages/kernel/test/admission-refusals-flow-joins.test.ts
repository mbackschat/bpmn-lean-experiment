/**
 * Refusal tests of the work after a converging gateway under `BranchSchedule.orderInvariant` (#162, #163): a unit of work
 * runs to its next wait through every join, except that the two branches of a block, and resumptions anchored in two of
 * its regions, stop at the Parallel join that closes it (KD4's clauses: bijective exclusive feeding, single entry and
 * exit, one token per region, one activation of the origin). A join that leaves a sibling branch running, a join inside
 * a branch beside a writing sibling, a join inside a Signal throw's continuation, a join a branch never reaches or reaches
 * only through a boundary flow, a join a third branch feeds in place of a branch that left, a block whose origin is entered
 * again while it is live, and the seven models of #163's cold review all let that work interleave with a sibling's in an
 * order no input states. An Inclusive join closes no block: work after it is still held against itself, a
 * forward-compatible restriction.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import {
  activity, base, boundary, catchEvent, duration, end, escalationTrigger, eventSubProcess, flow, gateway, loop, model, refusalOf,
  refusalTests, scope, signal, signalThrow, simpleBoolean, start, terminateThrow, throwing, userWork, withOptions, writer,
} from "./admission-refusal-support.ts";
import type { Json, Row } from "./admission-refusal-support.ts";

type Part = [Json[], Json[]];

const parallel = (id: string, parent: string | null = null): Json => gateway(id, "parallel", {}, parent);
const inclusive = (id: string): Json => gateway(id, { inclusive: { candidates: [], default: null } });
const exclusive = (id: string, candidates: string[], fallback: string): Json =>
  gateway(id, { exclusive: { candidates, default: fallback } });
const task = (id: string, parent: string | null = null): Json => activity(id, "manual", {}, parent);

/** `elements` and the writers in `parts`, linked by `edges` (`[source, target]`, or with a condition), each named `source_target`. */
const shape = (elements: Json[], parts: Part[], edges: Array<[string, string] | [string, string, Json]>) =>
  model([...elements, ...parts.flatMap(([written]) => written)],
    [...edges.map(([source, target, condition]) => flow(`${source}_${target}`, source, target, condition ?? null)),
      ...parts.flatMap(([, inner]) => inner)]);

/**
 * A root fork `F` into `A`, `B` and `C`: `A` and `B` meet at the join `J`, followed by a writer of `outcome` and the User
 * Task `U`; `C` runs a writer of `name` and then `tail`.
 */
const partial = (join: Json, name: string, tail: Array<[string, string]>) =>
  shape([start("S"), parallel("F"), task("A"), task("B"), join, task("C"), activity("U", userWork()), end("E")],
    [writer("W", "outcome", "joined"), writer("CW", name, "sibling")],
    [["S", "F"], ["F", "A"], ["F", "B"], ["F", "C"], ["A", "J"], ["B", "J"], ["J", "W"], ["W", "U"], ["U", "E"], ["C", "CW"], ...tail]);

/** `partial` whose sibling branch rejoins after its writer at the final join `K` before `U`. */
const partialRejoined = (join: Json) =>
  shape([start("S"), parallel("F"), task("A"), task("B"), join, task("C"), parallel("K"), activity("U", userWork()), end("E")],
    [writer("W", "outcome", "joined"), writer("CW", "outcome", "sibling")],
    [["S", "F"], ["F", "A"], ["F", "B"], ["F", "C"], ["A", "J"], ["B", "J"], ["J", "W"], ["W", "K"], ["C", "CW"], ["CW", "K"],
      ["K", "U"], ["U", "E"]]);

/** A fork whose first branch holds a fork `G` and its join `H`, followed by a writer, beside a branch writing too. */
const nested = shape([start("S"), parallel("F"), task("A"), parallel("G"), task("C"), task("D"), parallel("H"), task("B"),
  parallel("K"), activity("U", userWork()), end("E")],
[writer("W", "outcome", "inner"), writer("BW", "outcome", "outer")],
[["S", "F"], ["F", "A"], ["F", "B"], ["A", "G"], ["G", "C"], ["G", "D"], ["C", "H"], ["D", "H"], ["H", "W"], ["W", "K"],
  ["B", "BW"], ["BW", "K"], ["K", "U"], ["U", "E"]]);

/** The non-interrupting Signal Event Sub-Process `H`, whose start runs a writer of `outcome`. */
const hearing: Part = (() => {
  const [written, inner] = writer("HW", "outcome", "heard", "H");
  return [[scope("H", eventSubProcess(signal(), false)), start("HS", signal(), [], "H"), ...written, end("HE", "none", "H")],
    [flow("h1", "HS", "HW"), flow("h2", "HW", "HE"), ...inner]];
})();

/** A Signal throw whose continuation runs a fork, its join and a writer, beside the Event Sub-Process it starts. */
const signalJoin = shape([start("S"), throwing("X", signalThrow), parallel("F"), task("P"), task("Q"), parallel("J"),
  activity("U", userWork()), end("E")],
[writer("W", "outcome", "thrower"), hearing],
[["S", "X"], ["X", "F"], ["F", "P"], ["F", "Q"], ["P", "J"], ["Q", "J"], ["J", "W"], ["W", "U"], ["U", "E"]]);

/** A Sub-Process without a start Event begins `A`, `B` and `C`; `A` and `B` meet at `J` before a writer, `C` writes too. */
const implicitJoin = shape([start("S"), scope("R", "embedded"), task("A", "R"), task("B", "R"), parallel("J", "R"),
  task("C", "R"), end("E")],
[writer("W", "outcome", "joined", "R"), writer("CW", "outcome", "sibling", "R")],
[["S", "R"], ["R", "E"], ["A", "J"], ["B", "J"], ["J", "W"], ["C", "CW"]]);

/** A Sub-Process without a start Event begins `A` and `B`, which meet at `J` before a writer: the block its entry begins. */
const enteredJoin = shape([start("S"), scope("R", "embedded"), task("A", "R"), task("B", "R"), parallel("J", "R"), end("E")],
  [writer("W", "outcome", "joined", "R")],
  [["S", "R"], ["R", "E"], ["A", "J"], ["B", "J"], ["J", "W"]]);

/**
 * A fork into `A`, the choice `X` and `H`: `X` may go to the merge `M` or leave through a writer; `H` feeds `M` too, so
 * the join `J` may fire with `H`'s token while the writer that left runs (Table 13.1 keeps an excess token waiting).
 */
const substitute = shape([start("S"), parallel("F"), task("A"), exclusive("X", ["X_M"], "X_V"), task("V"), task("H"),
  exclusive("M", [], "M_J"), parallel("J"), activity("U", userWork()), end("E"), end("VE")],
[writer("W", "outcome", "joined"), writer("VW", "outcome", "left")],
[["S", "F"], ["F", "A"], ["F", "X"], ["F", "H"], ["A", "J"], ["X", "M", simpleBoolean(false)], ["X", "V"], ["V", "VW"],
  ["VW", "VE"], ["H", "M"], ["M", "J"], ["J", "W"], ["W", "U"], ["U", "E"]]);

/** `partial` whose sibling branch never reaches the join: after its writer it waits at `CU` and returns to `C`. */
const deadLoop = shape([start("S"), parallel("F"), task("A"), task("B"), parallel("J"), task("C"), activity("CU", userWork()),
  activity("U", userWork()), end("E")],
[writer("W", "outcome", "joined"), writer("CW", "outcome", "sibling")],
[["S", "F"], ["F", "A"], ["F", "B"], ["F", "C"], ["A", "J"], ["B", "J"], ["J", "W"], ["W", "U"], ["U", "E"], ["C", "CW"],
  ["CW", "CU"], ["CU", "C"]]);

/** `deadLoop` whose sibling reaches the Inclusive join only through the Timer boundary `T` on its User Task. */
const boundaryReach = shape([start("S"), parallel("F"), task("A"), task("B"), inclusive("J"), task("C"),
  activity("CU", userWork(), { boundaries: [boundary("T", duration("PT1H"))] }), activity("U", userWork()), end("E")],
[writer("W", "outcome", "joined"), writer("CW", "outcome", "sibling")],
[["S", "F"], ["F", "A"], ["F", "B"], ["F", "C"], ["A", "J"], ["B", "J"], ["J", "W"], ["W", "U"], ["U", "E"], ["C", "CW"],
  ["CW", "CU"], ["CU", "C"], ["T", "J"]]);

/**
 * The fork `O` is entered again while its first block is live: the User Task `W` beside it leads back to `O` through
 * the merge `M0`. Its branches meet at `J` after a writer on one and a choice `G` that may wait at `GU` on the other.
 */
const reentered = shape([start("S"), parallel("F"), activity("W", userWork()), exclusive("M0", [], "M0_O"), parallel("O"),
  task("N"), exclusive("G", ["G_GU"], "G_M"), activity("GU", userWork()), exclusive("M", [], "M_J"), parallel("J"),
  activity("U", userWork()), end("E")],
[writer("NW", "outcome", "branch"), writer("JW", "outcome", "joined")],
[["S", "F"], ["F", "M0"], ["F", "W"], ["W", "M0"], ["M0", "O"], ["O", "N"], ["N", "NW"], ["NW", "J"], ["O", "G"],
  ["G", "GU", simpleBoolean()], ["G", "M"], ["GU", "M"], ["M", "J"], ["J", "JW"], ["JW", "U"], ["U", "E"]]);

/** A fork into a branch through the join `J` and a writer, beside a branch that waits at `B` before `J`. */
const singleThrough = shape([start("S"), parallel("F"), task("A"), activity("B", userWork()), parallel("J"),
  activity("U", userWork()), end("E")],
[writer("W", "outcome", "joined")],
[["S", "F"], ["F", "A"], ["F", "B"], ["A", "J"], ["B", "J"], ["J", "W"], ["W", "U"], ["U", "E"]]);

/** `singleThrough` whose running branch writes after the exclusive choice `X` and its merge `M` before the join. */
const diamond = shape([start("S"), parallel("F"), exclusive("X", ["X_P"], "X_Q"), task("P"), task("Q"),
  exclusive("M", [], "M_W"), activity("B", userWork()), parallel("J"), activity("U", userWork()), end("E")],
[writer("W", "outcome", "branch")],
[["S", "F"], ["F", "X"], ["F", "B"], ["X", "P", simpleBoolean()], ["X", "Q"], ["P", "M"], ["Q", "M"], ["M", "W"], ["W", "J"],
  ["B", "J"], ["J", "U"], ["U", "E"]]);

/** `singleThrough` whose running branch loops through a writer and the choice `X` before the join. */
const loopInBranch = shape([start("S"), parallel("F"), exclusive("M", [], "M_W"), exclusive("X", ["X_M"], "X_J"),
  activity("B", userWork()), parallel("J"), activity("U", userWork()), end("E")],
[writer("W", "outcome", "branch")],
[["S", "F"], ["F", "M"], ["F", "B"], ["M", "W"], ["W", "X"], ["X", "M", simpleBoolean()], ["X", "J"], ["B", "J"], ["J", "U"],
  ["U", "E"]]);

/** A fork whose two branches meet at the join `J` before a writer: the work after `J` is held against itself. */
const fullJoin = shape([start("S"), parallel("F"), task("A"), task("B"), parallel("J"), activity("U", userWork()), end("E")],
  [writer("W", "outcome", "joined")],
  [["S", "F"], ["F", "A"], ["F", "B"], ["A", "J"], ["B", "J"], ["J", "W"], ["W", "U"], ["U", "E"]]);

/** A fork whose first branch passes the exclusive choice `X` and its merge `M`, meeting the second at `J` before a writer. */
const choiceThenJoin = shape([start("S"), parallel("F"), exclusive("X", ["X_P"], "X_Q"), task("P"), task("Q"),
  exclusive("M", [], "M_J"), task("B"), parallel("J"), activity("U", userWork()), end("E")],
[writer("W", "outcome", "joined")],
[["S", "F"], ["F", "X"], ["F", "B"], ["X", "P", simpleBoolean()], ["X", "Q"], ["P", "M"], ["Q", "M"], ["M", "J"], ["B", "J"],
  ["J", "W"], ["W", "U"], ["U", "E"]]);

/** An Inclusive split whose conditioned and default branches meet at an Inclusive join before a writer. */
const inclusiveBlock = shape([start("S"), gateway("F", { inclusive: { candidates: ["F_A"], default: "F_B" } }), task("A"), task("B"),
  inclusive("J"), activity("U", userWork()), end("E")],
[writer("W", "outcome", "joined")],
[["S", "F"], ["F", "A", simpleBoolean()], ["F", "B"], ["A", "J"], ["B", "J"], ["J", "W"], ["W", "U"], ["U", "E"]]);

/**
 * A fork into two Signal catches meeting at `J` before a writer, beside `TU` and a throw: one broadcast resumes both
 * catches, whose continuations both pass `J`, so the writer is held against itself.
 */
const signalWakesJoin = shape([start("S"), parallel("F0"), parallel("F"), catchEvent("C1", signal()), catchEvent("C2", signal()),
  parallel("J"), activity("U", userWork()), end("E"), activity("TU", userWork()), throwing("X", signalThrow), end("XE")],
[writer("W", "outcome", "joined")],
[["S", "F0"], ["F0", "F"], ["F0", "TU"], ["F", "C1"], ["F", "C2"], ["C1", "J"], ["C2", "J"], ["J", "W"], ["W", "U"], ["U", "E"],
  ["TU", "X"], ["X", "XE"]]);

/**
 * A fork `P` whose branches `X`, an exclusive choice, and the Signal catch `K2` meet at `J` before a writer, and on `X`'s
 * other branch the merge `J1` before the fork `P1` into the catch `K1`, whose writer leads back to `J1`, and an end. `J`
 * closes `P`'s block with `K1` and `K2` in its two regions; `P1` begins none, since the end leads to no join, though `J1`
 * would close one over every element no flow from the start reaches (#163: a region holds what a token of its branch
 * reaches). `flows` join the throw `T0` to the start, and `P` with it where they say so.
 */
const behindThrow = (elements: Json[], flows: Array<[string, string]>) =>
  shape([start("S"), throwing("T0", signalThrow), end("E0"), parallel("P"), exclusive("X", ["X_J"], "X_J1"), catchEvent("K2", signal()),
    parallel("J"), end("E2"), parallel("J1"), parallel("P1"), catchEvent("K1", signal()), end("E1"), ...elements],
  [writer("W2", "outcome", "joined"), writer("W1", "outcome", "beside")],
  [...flows, ["T0", "E0"], ["P", "X"], ["P", "K2"], ["X", "J", simpleBoolean()], ["X", "J1"], ["K2", "J"], ["J", "W2"], ["W2", "E2"],
    ["J1", "P1"], ["P1", "K1"], ["P1", "E1"], ["K1", "W1"], ["W1", "J1"]]);

/**
 * Two joins ready in one closure, `J1` after `X1` and `Y1` and `J2` after `X2` and `Y2`, fed by the fork `F` or, `apart`,
 * by the forks `F1` and `F2` that `F` begins, each continued by `tails` and `parts` along `after`. Join slots are offered
 * in key order, which follows the gateways' identifiers, so these rows pin that work after two joins that the order
 * would decide is refused, not ordered: a writer after either join is already held against itself (`fullJoin`), and a
 * later widening of that restriction must keep the pair refused.
 */
const twoJoins = (apart: boolean, tails: Json[], parts: Part[], after: Array<[string, string]>) =>
  shape([start("S"), parallel("F"), ...(apart ? [parallel("F1"), parallel("F2")] : []), task("X1"), task("Y1"), parallel("J1"),
    task("X2"), task("Y2"), parallel("J2"), ...tails],
  parts,
  [["S", "F"],
    ...(apart
      ? [["F", "F1"], ["F", "F2"], ["F1", "X1"], ["F1", "Y1"], ["F2", "X2"], ["F2", "Y2"]] as Array<[string, string]>
      : [["F", "X1"], ["F", "Y1"], ["F", "X2"], ["F", "Y2"]] as Array<[string, string]>),
    ["X1", "J1"], ["Y1", "J1"], ["X2", "J2"], ["Y2", "J2"], ...after]);
/** `twoJoins` whose continuations both write `outcome`. */
const joinsWriting = (apart: boolean) => twoJoins(apart, [end("E1"), activity("U", userWork()), end("E")],
  [writer("W1", "outcome", "first"), writer("W2", "outcome", "second")],
  [["J1", "W1"], ["W1", "E1"], ["J2", "W2"], ["W2", "U"], ["U", "E"]]);
/** `twoJoins` where `J1` ends at `first`, a Terminate End or a plain one, and `J2` opens the User Task `U`. */
const joinsEnding = (apart: boolean, first: Json) => twoJoins(apart, [first, activity("U", userWork()), end("E")], [],
  [["J1", "T1"], ["J2", "U"], ["U", "E"]]);
/*
 * The seven order-dependent models of #163's cold interpretation review (2026-12-08), each meeting the earlier three
 * clauses and each kept refused by the review's clauses (KD4): a join an outer split's token reaches inside a region
 * (CE1), two tokens of one region (CE2), and the walks that keep passing a closing join, an Event Sub-Process's run against
 * itself (CE3), an Escalation catcher's path (CE4), an arming against its entry (CE5) and parallel instances (CE6), and a
 * region that returns to its origin before the join (CE7).
 */

/** CE1: `F` forks `O` and `Z`; `O`'s block `A`, `B` meets at `J`, but `Z`'s writer enters `B`'s region at the merge `M`. */
const outerShares = shape([start("S"), parallel("F"), parallel("O"), task("A"), task("B"), exclusive("M", [], "M_J"), task("Z"),
  parallel("J"), activity("U", userWork()), end("E")],
[writer("BW", "outcome", "inner"), writer("ZW", "outcome", "outer"), writer("W", "result", "joined")],
[["S", "F"], ["F", "O"], ["F", "Z"], ["O", "A"], ["O", "B"], ["A", "J"], ["B", "BW"], ["BW", "M"], ["Z", "ZW"], ["ZW", "M"], ["M", "J"],
  ["J", "W"], ["W", "U"], ["U", "E"]]);

/** CE2: `O`'s second region forks again at `G`, whose two tokens merge at `M` and both reach `O`'s join `J`. */
const twoTokens = shape([start("S"), parallel("O"), task("A"), parallel("G"), task("C"), task("D"), exclusive("M", [], "M_J"),
  parallel("J"), activity("U", userWork()), end("E")],
[writer("W", "outcome", "joined")],
[["S", "O"], ["O", "A"], ["O", "G"], ["G", "C"], ["G", "D"], ["C", "M"], ["D", "M"], ["A", "J"], ["M", "J"], ["J", "W"], ["W", "U"],
  ["U", "E"]]);

/** CE3: the non-interrupting Signal Event Sub-Process `H` of `R` runs a block and a writer, and may run twice at once. */
const itselfBlock = (() => {
  const [written, inner] = writer("HW", "outcome", "heard", "H");
  return model([start("S"), scope("R", "embedded"), start("RS", null, [], "R"), activity("RU", userWork(), {}, "R"),
    throwing("RX", signalThrow, "R"), end("RE", "none", "R"), scope("H", eventSubProcess(signal(), false), {}, {}, "R"),
    start("HS", signal(), [], "H"), parallel("O", "H"), task("A", "H"), task("B", "H"), parallel("J", "H"), ...written,
    end("HE", "none", "H"), end("E")],
  [flow("S_R", "S", "R"), flow("R_E", "R", "E"), flow("RS_RU", "RS", "RU"), flow("RU_RX", "RU", "RX"), flow("RX_RE", "RX", "RE"),
    flow("HS_O", "HS", "O"), flow("O_A", "O", "A"), flow("O_B", "O", "B"), flow("A_J", "A", "J"), flow("B_J", "B", "J"),
    flow("J_HW", "J", "HW"), flow("HW_HE", "HW", "HE"), ...inner]);
})();

/**
 * CE4: the non-interrupting Escalation boundary `N` of `R` leaves on two flows that meet at `J` before a writer of `outcome`,
 * while the thrower's continuation completes `R` and writes `outcome` after it.
 */
const escalatedBlock = (() => {
  const [after, afterInner] = writer("RW", "outcome", "thrower");
  const [caught, caughtInner] = writer("NW", "outcome", "catcher");
  return model([start("S"), scope("R", "embedded", {}, { boundaries: [boundary("N", escalationTrigger({ code: "X" }), { interrupting: false })] }),
    start("RS", null, [], "R"), throwing("X", { escalation: { payload: { code: "X" } } }, "R"), end("RE", "none", "R"), ...after,
    activity("U", userWork()), end("E"), task("P"), task("Q"), parallel("J"), ...caught, end("NE")],
  [flow("S_R", "S", "R"), flow("RS_X", "RS", "X"), flow("X_RE", "X", "RE"), flow("R_RW", "R", "RW"), flow("RW_U", "RW", "U"),
    flow("U_E", "U", "E"), flow("N_P", "N", "P"), flow("N_Q", "N", "Q"), flow("P_J", "P", "J"), flow("Q_J", "Q", "J"),
    flow("J_NW", "J", "NW"), flow("NW_NE", "NW", "NE"), ...afterInner, ...caughtInner]);
})();

/**
 * CE5: the Sub-Process `R` without a start Event begins `A` and `B`, which meet at `J` before a writer of `outcome`, and its
 * entry arms the non-interrupting Conditional Event Sub-Process `K`, whose path writes `outcome` too, or with `heard`
 * false writes nothing, which the entry's block admits.
 */
const enteredBlock = (heard: boolean) => {
  const [inside, insideInner] = writer("RW", "outcome", "inside", "R");
  const [noticed, noticedInner] = writer("KW", "outcome", "noticed", "K");
  const present = { condition: { payload: { condition: { simpleBoolean: { body: { isPresent: { name: "flag" } } } }, variableName: null,
    variableEvents: [] } } };
  return model([start("S"), scope("R", "embedded"), task("A", "R"), task("B", "R"), parallel("J", "R"), ...inside,
    scope("K", eventSubProcess(present, false), {}, {}, "R"), start("KS", present, [], "K"), ...(heard ? noticed : []),
    end("KE", "none", "K"), activity("U", userWork()), end("E")],
  [flow("S_R", "S", "R"), flow("R_U", "R", "U"), flow("U_E", "U", "E"), flow("A_J", "A", "J"), flow("B_J", "B", "J"),
    flow("J_RW", "J", "RW"), ...(heard ? [flow("KS_KW", "KS", "KW"), flow("KW_KE", "KW", "KE"), ...noticedInner] : [flow("KS_KE", "KS", "KE")]),
    ...insideInner]);
};

/** CE6: a parallel Multi-Instance Sub-Process `T` with a completion condition whose instance runs a block and a writer. */
const instanceBlock = (() => {
  const [written, inner] = writer("W", "outcome", "instance", "T");
  return model([start("S"), scope("T", "embedded", {}, { multiInstance: loop({ outputDataItem: null, completionCondition: simpleBoolean() }) }),
    start("TS", null, [], "T"), parallel("O", "T"), task("A", "T"), task("B", "T"), parallel("J", "T"), ...written,
    end("TE", "none", "T"), activity("U", userWork()), end("E")],
  [flow("S_T", "S", "T"), flow("T_U", "T", "U"), flow("U_E", "U", "E"), flow("TS_O", "TS", "O"), flow("O_A", "O", "A"),
    flow("O_B", "O", "B"), flow("A_J", "A", "J"), flow("B_J", "B", "J"), flow("J_W", "J", "W"), flow("W_TE", "W", "TE"), ...inner]);
})();

/** CE7: `O`'s second region may return through the merge `M0` to `O` before `J`, leaving `A`'s token parked at `J`. */
const returning = shape([start("S"), exclusive("M0", [], "M0_O"), parallel("O"), task("A"), task("B"), exclusive("X", ["X_J"], "X_M0"),
  parallel("J"), activity("U", userWork()), end("E")],
[writer("W", "outcome", "joined")],
[["S", "M0"], ["M0", "O"], ["O", "A"], ["O", "B"], ["A", "J"], ["B", "X"], ["X", "J", simpleBoolean()], ["X", "M0"], ["J", "W"],
  ["W", "U"], ["U", "E"]]);

const rows: Row[] = [
  { code: "flow.concurrentWrite", description: "writers of one name after two joins one fork makes ready together", mutate: joinsWriting(false) },
  { code: "flow.concurrentWrite", description: "the same with each join fed by its own fork", mutate: joinsWriting(true) },
  {
    code: "flow.concurrentInterference",
    description: "a Terminate End after one of two joins ready together, beside a User Task after the other",
    mutate: joinsEnding(false, end("T1", terminateThrow)),
    control: joinsEnding(false, end("T1")),
  },
  {
    code: "flow.concurrentInterference",
    description: "the same with each join fed by its own fork",
    mutate: joinsEnding(true, end("T1", terminateThrow)),
    control: joinsEnding(true, end("T1")),
  },
  {
    code: "flow.concurrentWrite",
    description: "a writer after a Parallel join two of three branches reach, beside the third branch writing the same name",
    mutate: partial(parallel("J"), "outcome", [["CW", "E"]]),
  },
  {
    code: "flow.concurrentWrite",
    description: "the same with an Inclusive join, the sibling rejoining after it",
    mutate: partialRejoined(inclusive("J")),
  },
  { code: "flow.concurrentWrite", description: "a writer after a join inside one branch, beside the other branch's writer", mutate: nested },
  {
    code: "flow.concurrentWrite",
    description: "a writer after a fork and its join in a Signal throw's continuation, beside the Event Sub-Process it starts",
    mutate: signalJoin,
  },
  {
    code: "flow.concurrentWrite",
    description: "a writer after a join two implicitly begun children reach, beside a third child's writer",
    mutate: implicitJoin,
    control: enteredJoin,
  },
  {
    code: "flow.concurrentWrite",
    description: "a writer after a join a third branch feeds through a merge, beside the writer of a branch that left",
    mutate: substitute,
  },
  { code: "flow.concurrentWrite", description: "a writer after a join a looping sibling branch never reaches", mutate: deadLoop },
  {
    code: "flow.concurrentWrite",
    description: "a writer after an Inclusive join a sibling reaches only through a boundary flow",
    mutate: boundaryReach,
  },
  { code: "flow.concurrentWrite", description: "a writer after a join whose fork is entered again while it is live", mutate: reentered },
  {
    code: "flow.concurrentWrite",
    description: "a writer after the Inclusive join of an Inclusive split's branches, which closes no block",
    mutate: inclusiveBlock,
  },
  { code: "flow.concurrentWrite", description: "CE1: a writer an outer split sends into a block's region", mutate: outerShares },
  { code: "flow.concurrentWrite", description: "CE2: two tokens of one region merging into the join", mutate: twoTokens },
  { code: "flow.concurrentWrite", description: "CE3: a block in an Event Sub-Process that may run twice at once", mutate: itselfBlock },
  {
    code: "flow.concurrentWrite",
    description: "CE4: a block a non-interrupting Escalation boundary begins, beside the thrower's writing continuation",
    mutate: escalatedBlock,
  },
  {
    code: "flow.concurrentWrite",
    description: "CE5: a Scope entry's block beside the writing Conditional its entry arms",
    mutate: enteredBlock(true),
    control: enteredBlock(false),
  },
  { code: "multiInstance.concurrentInstances", description: "CE6: a block in a parallel Multi-Instance body", mutate: instanceBlock },
  { code: "flow.concurrentWrite", description: "CE7: a region returning to its origin before the join", mutate: returning },
  {
    code: "flow.concurrentWrite",
    description: "writers behind two Signal catches in two regions of a block that a fork of one region loops beside",
    mutate: behindThrow([parallel("F")], [["S", "F"], ["F", "T0"], ["F", "P"]]),
    control: behindThrow([], [["S", "T0"]]),
  },
];

refusalTests("flow joins", rows);

test("flow joins: a branch through a join beside a branch that waits before it is admitted", () => {
  assert.equal(refusalOf(singleThrough(base())), null);
});

test("flow joins: an exclusive choice and its merge inside the one running branch are admitted", () => {
  assert.equal(refusalOf(diamond(base())), null);
});

test("flow joins: a loop inside the one running branch before a join is admitted", () => {
  assert.equal(refusalOf(loopInBranch(base())), null);
});

test("flow joins: a partial join whose sibling writes another name is still refused, its writer held against itself", () => {
  assert.equal(refusalOf(partial(parallel("J"), "other", [["CW", "E"]])(base())), "flow.concurrentWrite");
});

test("flow joins: a writer after the join closing its fork's block is admitted", () => {
  assert.equal(refusalOf(fullJoin(base())), null);
});

test("flow joins: a block whose branch passes an exclusive choice and its merge is admitted", () => {
  assert.equal(refusalOf(choiceThenJoin(base())), null);
});

test("flow joins: a writer after the join closing the block a Scope's entry begins is admitted", () => {
  assert.equal(refusalOf(enteredJoin(base())), null);
});

test("flow joins: a block whose two Signal catches one broadcast resumes is admitted", () => {
  assert.equal(refusalOf(signalWakesJoin(base())), null);
});

test("flow joins: CIB's declaration-order schedule admits every row (CIB-OP-0016)", () => {
  const cib = (mutate: (program: Json) => Json) => (program: Json): Json => withOptions(mutate(program), { branchSchedule: "declarationDepthFirst" });
  for (const row of rows) assert.equal(refusalOf(cib(row.mutate)(base())), null, row.description);
  for (const mutate of [fullJoin, choiceThenJoin, signalWakesJoin, enteredJoin]) assert.equal(refusalOf(cib(mutate)(base())), null);
});
