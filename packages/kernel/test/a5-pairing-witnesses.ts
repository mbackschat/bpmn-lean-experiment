/**
 * The witnesses of admission's wake pairing (`pendingApart`): the A5 review's pairs, issue #211's and audit B1's, and of a
 * Conditional subscription opened beside a write or left unevaluated behind a job, of a completion beside a removal, and of two paths a contest starts, shared by the refusal tables (`admission-refusals-flow-fan-out.test.ts`,
 * `admission-refusals-flow-conditional-races.test.ts`) and the schedule oracle
 * (`packages/differential/test/schedule-oracle.test.ts`), which runs each under every order of its closures: a control
 * admission must admit and the oracle finds no race in, and a twin admission must refuse.
 */
import {
  activity, boundary, catchEvent, end, eventSubProcess, flow, gateway, literalValue, loop, mapping, model, scope, signal, signalThrow, start, userWork, variable, withEventEnvelope, writer,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";

/** A Conditional trigger whose condition holds once `name` is present. */
export const whenPresent = (name: string): Json =>
  ({ condition: { payload: { condition: { simpleBoolean: { body: { isPresent: { name } } } }, variableName: null, variableEvents: [] } } });

/**
 * The review witnesses of A5's pairing (F1-F3): each control can never wake its two units together, each mutation can.
 * `S → P`, a fork into the parallel Multi-Instance Sub-Process `M` over `items`, held while `items` is unset, and the
 * User Task `U2`, then `G`, a writer of `name`, then `W`, a writer of `name` too. A held body's release reads only its
 * collection, so a write of another name wakes nothing of `M`'s (F1).
 */
export const bodyBesideWriters = (name: string) => {
  const [first, firstInner] = writer("G", name, "1");
  const [next, nextInner] = writer("W", name, "2");
  return model([start("S"), gateway("P", "parallel"), scope("M", "embedded", {}, { multiInstance: loop({ outputDataItem: null }) }),
    start("MS", null, [], "M"), activity("U", userWork(), {}, "M"), end("ME", "none", "M"), end("E1"),
    activity("U2", userWork()), ...first, ...next, end("E2")],
  [flow("f", "S", "P"), flow("pm", "P", "M"), flow("pu", "P", "U2"), flow("m1", "MS", "U"), flow("m2", "U", "ME"),
    flow("e1", "M", "E1"), flow("u2", "U2", "G"), flow("g", "G", "W"), flow("w", "W", "E2"), ...firstInner, ...nextInner]);
};

/**
 * The Conditional catches `C1` on `a` and `C2` on `b`, each followed by a writer of `outcome`: one after the other in
 * one solitary level when not `parallel`, whose one token waits at one of them at a time, or forked beside each other,
 * where one command writing `a` and `b` fires both (F2).
 */
export const conditionalsInLine = (parallel: boolean) => {
  const [first, firstInner] = writer("W1", "outcome", "one");
  const [second, secondInner] = writer("W2", "outcome", "two");
  const parts = [catchEvent("C1", whenPresent("a")), ...first, catchEvent("C2", whenPresent("b")), ...second];
  return parallel
    ? model([start("S"), gateway("F", "parallel"), ...parts, end("E1"), end("E2")],
      [flow("f1", "S", "F"), flow("f2", "F", "C1"), flow("f3", "F", "C2"), flow("c1", "C1", "W1"), flow("w1", "W1", "E1"),
        flow("c2", "C2", "W2"), flow("w2", "W2", "E2"), ...firstInner, ...secondInner])
    : model([start("S"), ...parts, end("E")],
      [flow("f1", "S", "C1"), flow("c1", "C1", "W1"), flow("w1", "W1", "C2"), flow("c2", "C2", "W2"), flow("w2", "W2", "E"),
        ...firstInner, ...secondInner]);
};

/**
 * The User Tasks `T1` and `T2`, each with an interrupting Conditional boundary, `B1` on `a` and `B2` on `b`, whose paths
 * write `outcome`: one after the other when not `parallel`, so only one host stands at a time, or forked (F2).
 */
export const boundariesInLine = (parallel: boolean) => {
  const [first, firstInner] = writer("W1", "outcome", "one");
  const [second, secondInner] = writer("W2", "outcome", "two");
  const parts = [activity("T1", userWork(), { boundaries: [boundary("B1", whenPresent("a"))] }), ...first, end("E1"),
    activity("T2", userWork(), { boundaries: [boundary("B2", whenPresent("b"))] }), ...second, end("E2")];
  const inner = [flow("b1", "B1", "W1"), flow("w1", "W1", "E1"), flow("b2", "B2", "W2"), flow("w2", "W2", "E2"), ...firstInner, ...secondInner];
  return parallel
    ? model([start("S"), gateway("F", "parallel"), ...parts, end("T1E"), end("E")],
      [flow("f1", "S", "F"), flow("f2", "F", "T1"), flow("f3", "F", "T2"), flow("t1", "T1", "T1E"), flow("t2", "T2", "E"), ...inner])
    : model([start("S"), ...parts, end("E")], [flow("f1", "S", "T1"), flow("t1", "T1", "T2"), flow("t2", "T2", "E"), ...inner]);
};

/**
 * The User Task `H`, whose Data Input Association reads `x`, and the Conditional catch `C` on `go`, then `W`, a writer
 * of `x`: `H` before `C` in one solitary level when not `parallel`, so `C` waits only once `H` is released, or forked,
 * where one command writing `go` and `x` releases `H` beside `C`'s path writing the `x` `H` reads (F3 (a)).
 */
export const heldBeforeConditional = (parallel: boolean) => {
  const [written, inner] = writer("W", "x", "v");
  const held = activity("H", userWork(), { inputs: [mapping("input", variable("x"), "dataAssociation")] });
  return parallel
    ? model([start("S"), gateway("F", "parallel"), held, end("HE"), catchEvent("C", whenPresent("go")), ...written, end("E")],
      [flow("f1", "S", "F"), flow("fh", "F", "H"), flow("h", "H", "HE"), flow("fc", "F", "C"), flow("c", "C", "W"),
        flow("w", "W", "E"), ...inner])
    : model([start("S"), held, catchEvent("C", whenPresent("go")), ...written, end("E")],
      [flow("f1", "S", "H"), flow("h", "H", "C"), flow("c", "C", "W"), flow("w", "W", "E"), ...inner]);
};

/**
 * The User Task `H`, whose Data Input Association reads `x`, and the non-interrupting Conditional boundary `N` on `y`,
 * whose path `W` writes `x`: on `H` itself when `own`, armed only at `H`'s release, or on the User Task `K` forked
 * beside `H`, where one command writing `x` and `y` releases `H` beside `N`'s path writing the `x` `H` reads (F3 (b)).
 */
export const boundaryOfHeld = (own: boolean) => {
  const [written, inner] = writer("W", "x", "v");
  const watched = { boundaries: [boundary("N", whenPresent("y"), { interrupting: false })] };
  const reads = { inputs: [mapping("input", variable("x"), "dataAssociation")] };
  return own
    ? model([start("S"), activity("H", userWork(), { ...reads, ...watched }), ...written, end("EW"), end("E")],
      [flow("f1", "S", "H"), flow("h", "H", "E"), flow("n", "N", "W"), flow("w", "W", "EW"), ...inner])
    : model([start("S"), gateway("F", "parallel"), activity("H", userWork(), reads), end("HE"), activity("K", userWork(), watched),
      end("E"), ...written, end("EW")],
    [flow("f1", "S", "F"), flow("fh", "F", "H"), flow("h", "H", "HE"), flow("fk", "F", "K"), flow("k", "K", "E"),
      flow("n", "N", "W"), flow("w", "W", "EW"), ...inner]);
};

/**
 * Issue #211's witness: a fork into the User Task `UA`, whose non-interrupting Conditional boundary `N` on `a` writes
 * `outcome`, and the User Task `UX` before the User Task `UB`, whose boundary `M` on `b` writes `outcome` when
 * `writes`, else waits at the User Task `MW`. `UB` opens only after `UX` completes, so no split branch walks both paths;
 * one variable command writing `a` and `b` is one write signal, which fires both though their reads do not meet. Its
 * twin's two wakes can be pending together, so `pendingApart` must never exempt them.
 */
export const disjointConditions = (writes: boolean) => {
  const [first, firstInner] = writer("NW", "outcome", "first");
  const [second, secondInner] = writes ? writer("MW", "outcome", "second") : [[activity("MW", userWork())], []];
  return model([start("S"), gateway("P", "parallel"),
    activity("UA", userWork(), { boundaries: [boundary("N", whenPresent("a"), { interrupting: false })] }), end("EA"),
    ...first, end("NE"), activity("UX", userWork()),
    activity("UB", userWork(), { boundaries: [boundary("M", whenPresent("b"), { interrupting: false })] }), end("EB"),
    ...second, end("ME")],
  [flow("f1", "S", "P"), flow("pa", "P", "UA"), flow("px", "P", "UX"), flow("ua", "UA", "EA"), flow("xb", "UX", "UB"),
    flow("ub", "UB", "EB"), flow("n", "N", "NW"), flow("nw", "NW", "NE"), flow("m", "M", "MW"), flow("mw", "MW", "ME"),
    ...firstInner, ...secondInner]);
};

/**
 * Audit B1 of the A5 correction: the sequential Multi-Instance Sub-Process `M` over `items`, each instance forking into
 * `U` then `B`, a writer of `outcome` whose Data Input Association reads the instance's `item`; `Y` then the Conditional
 * catch `C` on `go`, then `K`, whose input parameter reads `outcome`; and `X`, all joined. Under `UndeclaredWrite.refused`
 * a command may delete the instance's `item`, and when the process `declared` it too a later write lands there and
 * releases `B` beside `C`'s firing, so `K` reads `outcome` before or after `B` writes it.
 */
export const loopItemRedeclared = (declared: boolean) => (program: Json): Json => {
  const [held, inner] = writer("B", "outcome", "released", "M", { inputs: [mapping("in_b", variable("item"), "dataAssociation")] });
  const shaped = model([start("S"), scope("M", "embedded", {}, { multiInstance: loop({ outputDataItem: null, mode: "sequential" }) }), end("E"),
    start("MS", null, [], "M"), gateway("F", "parallel", {}, "M"), activity("U", userWork(), {}, "M"), ...held,
    activity("Y", userWork(), {}, "M"), catchEvent("C", whenPresent("go"), [], "M"),
    activity("K", userWork(), { inputs: [mapping("seen", variable("outcome"))] }, "M"),
    activity("X", userWork(), {}, "M"), gateway("J", "parallel", {}, "M"), end("ME", "none", "M")],
  [flow("s", "S", "M"), flow("me", "M", "E"), flow("m0", "MS", "F"), flow("fu", "F", "U"), flow("ub", "U", "B"), flow("bj", "B", "J"),
    flow("fy", "F", "Y"), flow("yc", "Y", "C"), flow("ck", "C", "K"), flow("kj", "K", "J"), flow("fx", "F", "X"), flow("xj", "X", "J"),
    flow("jm", "J", "ME"), ...inner])(program);
  return { ...shaped, variables: declared ? ["go", "item", "outcome"] : ["go", "outcome"] };
};

/**
 * A fork into a writer `W` of `name` and, `entries` times, into the Sub-Process `H`, whose User Task `U` opens a
 * non-interrupting Conditional boundary `CB` on the presence of `go`, its path leading to the User Task `V`. A write of `go`
 * fires `CB` in either order, but under the writer's unit when `CB` stands and under the opener's when it opens after. With
 * two entries the order the two `V`s are numbered in depends on those units, so `V#1` stands in either `H`.
 */
export const openedBesideWriter = (entries: 1 | 2, name: string) => {
  const [written, inner] = writer("W", name, "2");
  return model([start("S"), gateway("P", "parallel"), ...written, end("E"), scope("H", "embedded"), start("HS", null, [], "H"),
    activity("U", userWork(), { boundaries: [boundary("CB", whenPresent("go"), { interrupting: false })] }, "H"),
    activity("V", userWork(), {}, "H"), end("HE", "none", "H")],
  [flow("f", "S", "P"), flow("pw", "P", "W"), ...Array.from({ length: entries }, (_, index) => flow(`ph${String(index)}`, "P", "H")),
    flow("w", "W", "E"), flow("h", "H", "E"), flow("h1", "HS", "U"), flow("u", "U", "HE"), flow("cb", "CB", "V"), flow("v", "V", "HE"), ...inner]);
};

/**
 * `openedBesideWriter` without its Sub-Process, small enough to run in every order: the User Tasks `U1` and `U2`, each with
 * a non-interrupting boundary on the presence of `go`, whose paths both lead to the User Task `V`, beside the writer of `name`.
 */
export const hostsBesideWriter = (name: string) => {
  const [written, inner] = writer("W", name, "2");
  return model([start("S"), gateway("P", "parallel"), ...written, end("E"), ...["1", "2"].map((at) =>
    activity(`U${at}`, userWork(), { boundaries: [boundary(`B${at}`, whenPresent("go"), { interrupting: false })] })), activity("V", userWork())],
  [flow("f", "S", "P"), flow("pw", "P", "W"), flow("w", "W", "E"), flow("p1", "P", "U1"), flow("p2", "P", "U2"), flow("u1", "U1", "E"),
    flow("u2", "U2", "E"), flow("b1", "B1", "V"), flow("b2", "B2", "V"), flow("v", "V", "E"), ...inner]);
};

/**
 * The root's non-interrupting Conditional Event Sub-Process `K` on `flag` writes `outcome`; its Signal Event Sub-Process
 * `G` writes `other`, which `K` does not read, then `outcome`. While the start `S` stands as its job when `stands`, `K`
 * is open and unevaluated, so with `flag` set at the start the write of `other` fires it beside the write of `outcome`.
 */
export const unevaluatedHandler = (stands: boolean) => {
  const [watching, watchingInner] = writer("KW", "outcome", "watched", "K");
  const [other, otherInner] = writer("GO", "other", "x", "G");
  const [outcome, outcomeInner] = writer("GW", "outcome", "signalled", "G");
  return model([withEventEnvelope(start("S"), { asyncBefore: stands }), activity("U", userWork()), end("E"),
    scope("K", eventSubProcess(whenPresent("flag"), false)), start("KS", whenPresent("flag"), [], "K"), ...watching, end("KE", "none", "K"),
    scope("G", eventSubProcess(signal(), false)), start("GS", signal(), [], "G"), ...other, ...outcome, end("GE", "none", "G")],
  [flow("f1", "S", "U"), flow("u", "U", "E"), flow("ks", "KS", "KW"), flow("kw", "KW", "KE"), flow("gs", "GS", "GO"),
    flow("go", "GO", "GW"), flow("gw", "GW", "GE"), ...watchingInner, ...otherInner, ...outcomeInner]);
};

/**
 * A root fork into the Signal End `T` behind the User Task `V`, the Signal catch `C`, which leads to the End `X` throwing
 * `record`, and the Sub-Process `Q`, whose output writes `outcome` and which runs `U -> K -> KE` itself or in the
 * Sub-Process `P`, as `level` says. `T` resumes both catches, and with `P`, `Q` completes with nothing begun in it since,
 * beside what `X` removes.
 */
export const completedBesideRemoval = (record: Json | string, level: "P" | "Q" = "P") => (program: Json): Json =>
  model([start("S"), gateway("F", "parallel"), activity("V", userWork()), end("T", signalThrow), catchEvent("C", signal()), end("X", record),
    scope("Q", "embedded", {}, { outputs: [mapping("outcome", literalValue({ kind: "string", value: "v" }))] }),
    ...(level === "P" ? [scope("P", "embedded", {}, {}, "Q")] : []),
    start("US", null, [], level), activity("U", userWork(), {}, level), catchEvent("K", signal(), [], level), end("KE", "none", level)],
  [flow("s", "S", "F"), flow("fv", "F", "V"), flow("fc", "F", "C"), flow("fq", "F", "Q"), flow("v", "V", "T"), flow("c", "C", "X"),
    flow("us", "US", "U"), flow("u", "U", "K"), flow("k", "K", "KE")])(program);

/**
 * The User Task `H` with the Conditional boundaries `N` and `M` on one name, interrupting as `interrupts` says, whose paths
 * write `outcome`, `M`'s only when `writes`. Ranked first, a boundary that leaves `H` standing starts its path before the
 * other one removes `H`, and both paths go on.
 */
export const contestedPaths = (interrupts: readonly [boolean, boolean], writes = true) => (program: Json): Json => {
  const [first, firstInner] = writer("NW", "outcome", "first");
  const [second, secondInner] = writes ? writer("MW", "outcome", "second") : [[activity("MW", userWork())], []];
  return model([start("S"), activity("H", userWork(), { boundaries: [
    boundary("N", whenPresent("flag"), { interrupting: interrupts[0] }), boundary("M", whenPresent("flag"), { interrupting: interrupts[1] }),
  ] }), end("HE"), ...first, end("NE"), ...second, end("ME")],
  [flow("f1", "S", "H"), flow("h", "H", "HE"), flow("n", "N", "NW"), flow("nw", "NW", "NE"), flow("m", "M", "MW"),
    flow("mw", "MW", "ME"), ...firstInner, ...secondInner])(program);
};
