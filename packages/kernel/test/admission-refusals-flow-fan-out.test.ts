/**
 * Refusal tests of the fan-outs of one element's run under `BranchSchedule.orderInvariant` (issue #81): the units one
 * run queues together, which the closure runs in an order no input states, may not conflict (`flow.concurrentWrite`,
 * `flow.concurrentInterference`). A Signal throw's continuation and the resumptions it fires, an Escalation thrower's
 * continuation and a catcher that does not interrupt it, a write's continuation and the Conditional items it makes true,
 * and the compensation handlers one trigger begins together; a continuation that ends its Scope goes on with the
 * Scope's completion. An Error no catcher takes ends the instance, so it removes every sibling branch's and instance's
 * work, and a Call raises the codes its called process lets escape. The scenario witnesses are
 * `scenarios/open-rows/branch-fan-out-order`.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import {
  activity, append, base, boundary, callWork, catchEvent, compensationTrigger, cycle, definitionRef, duration, elementId, end,
  errorTrigger, escalationTrigger, eventSubProcess, flow, gateway, literalValue, loop, mapping, message, model, refusalOf,
  refusalTests, replace, scope, signal, signalThrow, simpleBoolean, start, terminateThrow, text, throwing, userWork,
  variable, withEventEnvelope, withOptions, writer,
} from "./admission-refusal-support.ts";
import type { Json, Row } from "./admission-refusal-support.ts";
import {
  bodyBesideWriters, boundariesInLine, boundaryOfHeld, conditionalsInLine, disjointConditions, heldBeforeConditional,
  loopItemRedeclared, whenPresent,
} from "./a5-pairing-witnesses.ts";

const raiseEscalation: Json = { escalation: { payload: { code: "X" } } };
const raiseError: Json = { error: { payload: { code: "E", message: null } } };
const compensateAll: Json = { compensation: { payload: { activity: null, waitForCompletion: true } } };

/** `S → U → X → W → E`: a User Task, the throw `record`, a writer of `outcome`, an End. */
const thrower = (record: Json | string, name = "outcome"): [Json[], Json[]] => {
  const [written, inner] = writer("W", name, "thrower");
  return [[start("S"), activity("U", userWork()), throwing("X", record), ...written, end("E")],
    [flow("f1", "S", "U"), flow("u", "U", "X"), flow("x", "X", "W"), flow("w", "W", "E"), ...inner]];
};

/** The non-interrupting Signal Event Sub-Process `id`, whose start runs a writer of `value` into `name`. */
const hearing = (id: string, name: string, value: string): [Json[], Json[]] => {
  const [written, inner] = writer(`${id}W`, name, value, id);
  return [[scope(id, eventSubProcess(signal(), false)), start(`${id}S`, signal(), [], id), ...written, end(`${id}E`, "none", id)],
    [flow(`${id}1`, `${id}S`, `${id}W`), flow(`${id}2`, `${id}W`, `${id}E`), ...inner]];
};

const joinAll = (...parts: Array<[Json[], Json[]]>): [Json[], Json[]] =>
  [parts.flatMap(([elements]) => elements), parts.flatMap(([, flows]) => flows)];

/** A thrower's continuation and one resumption, both writing `outcome` unless the resumption writes `name`. */
const throwBesideWake = (name: string) => model(...joinAll(thrower(signalThrow), hearing("H", name, "catcher")));

/** Two resumptions one throw fires, writing `outcome` and `name`, beside a continuation writing `progress`. */
const wakePair = (name: string) =>
  model(...joinAll(thrower(signalThrow, "progress"), hearing("H", "outcome", "one"), hearing("K", name, "two")));

/**
 * A root Parallel fork: one branch waits at a Signal catch `C` and then ends at `ending`; the other runs `U`, the throw
 * `X` and a writer of `outcome`. A Terminate End there removes the thrower's continuation only after `C`'s token moves,
 * while that continuation's token is queued beside it (review change 1).
 */
const resumedThenEnding = (ending: Json | string) => {
  const [written, inner] = writer("W", "outcome", "thrower");
  return model([start("S"), gateway("F", "parallel"), catchEvent("C", signal()), end("CE", ending), activity("U", userWork()),
    throwing("X", signalThrow), ...written, end("E")],
  [flow("f1", "S", "F"), flow("fc", "F", "C"), flow("c", "C", "CE"), flow("fu", "F", "U"), flow("u", "U", "X"),
    flow("x", "X", "W"), flow("w", "W", "E"), ...inner]);
};

/**
 * `S → U → R → A → E`: the Sub-Process `R` ends at `ending`, its non-interrupting boundary `N` catches by `trigger` and
 * runs a writer of `outcome`, and `A` writes `name` after `R` completes: the thrower's token ends `R`, whose completion
 * goes on beside the catcher's path (review change 4).
 */
const endingScope = (ending: Json | string, trigger: Json | string, name: string, extra: Array<[Json[], Json[]]> = []) => {
  const [after, afterInner] = writer("A", name, "region");
  const [caught, caughtInner] = writer("NW", "outcome", "catcher");
  return model(...joinAll([[start("S"), activity("U", userWork()),
    scope("R", "embedded", {}, { boundaries: [boundary("N", trigger, { interrupting: false })] }), start("RS", null, [], "R"),
    end("RE", ending, "R"), ...after, ...caught, end("E"), end("NE")],
  [flow("f1", "S", "U"), flow("u", "U", "R"), flow("rs", "RS", "RE"), flow("r", "R", "A"), flow("a", "A", "E"),
    flow("n", "N", "NW"), flow("nw", "NW", "NE"), ...afterInner, ...caughtInner]], ...extra));
};

/** `endingScope`'s Sub-Process ends at a Signal End whose catcher is a process-level Event Sub-Process instead. */
const signalEndingScope = (name: string) => {
  const [after, afterInner] = writer("A", name, "region");
  return model(...joinAll([[start("S"), activity("U", userWork()), scope("R", "embedded"), start("RS", null, [], "R"),
    end("RE", signalThrow, "R"), ...after, end("E")],
  [flow("f1", "S", "U"), flow("u", "U", "R"), flow("rs", "RS", "RE"), flow("r", "R", "A"), flow("a", "A", "E"), ...afterInner]],
  hearing("H", "outcome", "catcher")));
};

/**
 * A root Parallel fork: the User Task `H` carries the non-interrupting Conditional boundary `N` on `flag`, whose path
 * writes `outcome`; the other branch runs `U`, a writer of `flag` and then, when `continued`, a writer of `outcome`, else
 * the User Task `W` (review change 2).
 */
const writeBesideCondition = (continued: boolean) => {
  const [flagged, flagInner] = writer("G", "flag", "set");
  const [next, nextInner] = continued ? writer("W", "outcome", "writer") : [[activity("W", userWork())], []];
  const [caught, caughtInner] = writer("NW", "outcome", "catcher");
  return model([start("S"), gateway("F", "parallel"),
    activity("H", userWork(), { boundaries: [boundary("N", whenPresent("flag"), { interrupting: false })] }), end("HE"),
    ...caught, end("NE"), activity("U", userWork()), ...flagged, ...next, end("E")],
  [flow("f1", "S", "F"), flow("fh", "F", "H"), flow("h", "H", "HE"), flow("n", "N", "NW"), flow("nw", "NW", "NE"),
    flow("fu", "F", "U"), flow("u", "U", "G"), flow("g", "G", "W"), flow("w", "W", "E"),
    ...flagInner, ...nextInner, ...caughtInner]);
};

/**
 * The User Task `H` carries the non-interrupting Conditional boundaries `N` and `M` on `flag`, whose paths write
 * `outcome` and, when `writes`, `outcome` too, else wait at the User Task `MW`. One variable command writing `flag` makes
 * both true at one evaluation, in two contests, so their order is evaluation order.
 */
const conditionPair = (writes: boolean) => {
  const [first, firstInner] = writer("NW", "outcome", "first");
  const [second, secondInner] = writes ? writer("MW", "outcome", "second") : [[activity("MW", userWork())], []];
  return model([start("S"), activity("H", userWork(), { boundaries: [
    boundary("N", whenPresent("flag"), { interrupting: false }), boundary("M", whenPresent("flag"), { interrupting: false }),
  ] }), end("HE"), ...first, end("NE"), ...second, end("ME")],
  [flow("f1", "S", "H"), flow("h", "H", "HE"), flow("n", "N", "NW"), flow("nw", "NW", "NE"), flow("m", "M", "MW"),
    flow("mw", "MW", "ME"), ...firstInner, ...secondInner]);
};

/**
 * The User Task subject `id` with the compensation handler `H<id>`, a Sub-Process writing `value` into `name`, and the
 * Compensation boundary `C<id>` the reader keeps beside it, which does not interrupt and has no outgoing flow.
 */
const boundaryHandled = (id: string, name: string, value: string): [Json[], Json[]] => {
  const [undo, undoInner] = writer(`H${id}`, name, value, null, { forCompensation: true, incoming: [], outgoing: [] });
  return [[activity(id, userWork(), { compensationHandlers: [`H${id}`],
    boundaries: [boundary(`C${id}`, compensationTrigger, { interrupting: false })] }), ...undo], undoInner];
};

/**
 * Two subjects `A` and `B`, User Tasks of a root fork joined before the Compensation throw `X`, whose handler
 * Sub-Processes write `outcome` and `name`; with `sequential` `A` precedes `B` by Sequence Flow instead (review
 * change 3).
 */
const handlersTogether = (name: string, sequential = false) => {
  const routed = sequential
    ? [flow("f1", "S", "A"), flow("ab", "A", "B"), flow("bx", "B", "X")]
    : [flow("f1", "S", "F"), flow("fa", "F", "A"), flow("fb", "F", "B"), flow("aj", "A", "J"), flow("bj", "B", "J"), flow("jx", "J", "X")];
  return model(...joinAll(boundaryHandled("A", "outcome", "a"), boundaryHandled("B", name, "b"),
    [[start("S"), ...(sequential ? [] : [gateway("F", "parallel"), gateway("J", "parallel")]), throwing("X", compensateAll),
      activity("I", userWork()), end("E")], [...routed, flow("x", "X", "I"), flow("i", "I", "E")]]));
};

/**
 * The automatic Sub-Process subject `id` in `parent`, whose Compensation Event Sub-Process `id`K runs a writer of `value`
 * into `name`: its handler sits inside it, so it adds no Compensation Activity to the subject's level.
 */
const selfHandled = (id: string, name: string, value: string, parent: string | null = null): [Json[], Json[]] => {
  const [written, inner] = writer(`${id}W`, name, value, `${id}K`);
  return [[scope(id, "embedded", {}, {}, parent), start(`${id}S`, null, [], id), end(`${id}E`, "none", id),
    scope(`${id}K`, eventSubProcess(compensationTrigger, false), {}, {}, id), start(`${id}KS`, compensationTrigger, [], `${id}K`),
    ...written, end(`${id}KE`, "none", `${id}K`)],
  [flow(`${id}s`, `${id}S`, `${id}E`), flow(`${id}k`, `${id}KS`, `${id}W`), flow(`${id}w`, `${id}W`, `${id}KE`), ...inner]];
};

/** The tail `X → I → E`: the Compensation throw `X`, a User Task, an End. */
const undoAll = (): [Json[], Json[]] =>
  [[throwing("X", compensateAll), activity("I", userWork()), end("E")], [flow("x", "X", "I"), flow("i", "I", "E")]];

/**
 * The review's witness (change 1): a root fork into the subjects `A` and `B`; `A` goes on to the Exclusive Gateway `G`,
 * whose conditioned flow leads to `B` and whose default to the join `J`, which `B` reaches too, before `X`. A path leads
 * from `A` to `B`, yet `B` may complete first and `A` after it, and their handlers then begin together.
 */
const handlersAcrossChoice = (name: string) => model(...joinAll(boundaryHandled("A", "outcome", "a"), boundaryHandled("B", name, "b"),
  [[start("S"), gateway("F", "parallel"), gateway("G", { exclusive: { candidates: ["gb"], default: "gj" } }), gateway("J", "parallel")],
    [flow("f1", "S", "F"), flow("fa", "F", "A"), flow("fb", "F", "B"), flow("ag", "A", "G"), flow("gb", "G", "B", simpleBoolean()),
      flow("gj", "G", "J"), flow("bj", "B", "J"), flow("jx", "J", "X")]], undoAll()));

/**
 * `A` precedes `B` by Sequence Flow and every path to `B` passes `A`, but a root fork sends a second token to `A` through
 * the User Task `U`, which may complete `A` again after `B` completed, before `B`'s User Task `W` leads to `X`.
 */
const handlersReentered = (name: string) => model(...joinAll(boundaryHandled("A", "outcome", "a"), boundaryHandled("B", name, "b"),
  [[start("S"), gateway("F", "parallel"), activity("U", userWork()), activity("W", userWork())],
    [flow("f1", "S", "F"), flow("fa", "F", "A"), flow("fu", "F", "U"), flow("ua", "U", "A"), flow("ab", "A", "B"),
      flow("bw", "B", "W"), flow("wx", "W", "X")]], undoAll()));

/**
 * `S → A → B → C → X`, one token, where the Sub-Processes `A` and `B` carry their handlers inside: the interrupting Signal
 * boundary `CB` of the User Task `C` leads back to `A` when `returns`, else to its own End, so `A` may complete again after
 * `B` along a path no `flowReaches` follows, which leaves the pair to their completion order.
 */
const handlersReturning = (returns: boolean) => {
  const [caught, back] = returns ? [[], [flow("cb", "CB", "A")]] : [[end("CBE")], [flow("cb", "CB", "CBE")]];
  return model(...joinAll(selfHandled("A", "outcome", "a"), selfHandled("B", "outcome", "b"),
    [[start("S"), activity("C", userWork(), { boundaries: [boundary("CB", signal())] }), ...caught],
      [flow("f1", "S", "A"), flow("ab", "A", "B"), flow("bc", "B", "C"), flow("cx", "C", "X"), ...back]], undoAll()));
};

/**
 * The subjects `A → B` inside the Sub-Process `R`, which has no handler, so their records pass to its parent `P` when it
 * completes; the interrupting Signal boundary `CB` of the User Task `C` after `R` enters `R` again when `reenters`. `P`'s
 * handler is its Event Sub-Process `HP`, which sees the records `P` gathered (BPMN 2.0.2 §13.5.5) and throws compensation
 * over them once `X` compensates `P`.
 */
const handlersInReenteredScope = (reenters: boolean) => {
  const [caught, back] = reenters ? [[], [flow("cb", "CB", "R")]] : [[end("CBE", "none", "P")], [flow("cb", "CB", "CBE")]];
  return model(...joinAll(selfHandled("A", "outcome", "a", "R"), selfHandled("B", "outcome", "b", "R"),
    [[start("S"), scope("P", "embedded", {}, { compensationHandlers: ["HP"] }), start("PS", null, [], "P"), scope("R", "embedded", {}, {}, "P"),
      start("RS", null, [], "R"), end("RE", "none", "R"), activity("C", userWork(), { boundaries: [boundary("CB", signal())] }, "P"),
      ...caught, end("PE", "none", "P"), scope("HP", eventSubProcess("compensation", true), {}, { incoming: [], outgoing: [], forCompensation: true }, "P"),
      start("HPS", "compensation", [], "HP"), throwing("HX", compensateAll, "HP"), end("HPE", "none", "HP")],
    [flow("f1", "S", "P"), flow("ps", "PS", "R"), flow("rs", "RS", "A"), flow("ab", "A", "B"), flow("br", "B", "RE"),
      flow("rc", "R", "C"), flow("cp", "C", "PE"), flow("px", "P", "X"), flow("hs", "HPS", "HX"), flow("hx", "HX", "HPE"), ...back]],
    undoAll()));
};

/**
 * #155's witness as IL, since the reader refuses its BPMN source, which names one handler from two subjects, as
 * `il.reference`: a root fork into the User Tasks `A` and `B`, joined before the Compensation throw `X`, whose
 * Compensation boundaries name the handler `H`, `B`'s only when `shared`. When `writes`, `H` runs `HR`, which reads
 * `outcome` into `seen`, then `HW`, which writes `outcome`, so the two runs of `H` one throw begins, one per record
 * (BPMN 2.0.2 §13.5.5), interleave in an order no input states; else both write nothing.
 */
const sharedHandler = (shared: boolean, writes = true) => {
  const subject = (id: string, named: boolean): Json => activity(id, userWork(), named
    ? { compensationHandlers: ["H"], boundaries: [boundary(`C${id}`, compensationTrigger, { interrupting: false })] } : {});
  const [read, readInner] = writer("HR", "seen", "", "H", { outputs: writes ? [mapping("seen", variable("outcome"))] : [] });
  const [written, writtenInner] = writer("HW", "outcome", "undone", "H", writes ? {} : { outputs: [] });
  const [tail, tailFlows] = undoAll();
  return model([start("S"), gateway("F", "parallel"), subject("A", true), subject("B", shared), gateway("J", "parallel"),
    scope("H", "embedded", {}, { forCompensation: true, incoming: [], outgoing: [] }), start("HS", null, [], "H"), ...read,
    ...written, end("HE", "none", "H"), ...tail],
  [flow("f1", "S", "F"), flow("fa", "F", "A"), flow("fb", "F", "B"), flow("aj", "A", "J"), flow("bj", "B", "J"),
    flow("jx", "J", "X"), flow("hs", "HS", "HR"), flow("hr", "HR", "HW"), flow("hw", "HW", "HE"), ...readInner,
    ...writtenInner, ...tailFlows]);
};

/** A root Parallel fork into `first` and the User Task `B`, each to its own End. */
const forkBeside = (first: Json[], firstFlows: Json[], into: string) => model(
  [start("S"), gateway("F", "parallel"), ...first, activity("B", userWork()), end("BE")],
  [flow("f1", "S", "F"), flow("fa", "F", into), flow("fb", "F", "B"), flow("b", "B", "EB"), ...firstFlows]);

/**
 * The called process `Q`, `QS → QA → QE`: the Sub-Process `QA` ends at an Error End `E`, and with `caughtInside` its own
 * Error boundary catches it there.
 */
const calledRaising = (caughtInside: boolean): [Json[], Json[]] => [[
  start("QS"), scope("QA", "embedded", {}, { boundaries: caughtInside ? [boundary("QB", errorTrigger({ code: "E" }))] : [] }),
  start("QAS", null, [], "QA"), end("QAE", raiseError, "QA"), end("QE"), ...(caughtInside ? [end("QBE")] : []),
], [flow("q1", "QS", "QA"), flow("q2", "QA", "QE"), flow("qa", "QAS", "QAE"), ...(caughtInside ? [flow("qb", "QB", "QBE")] : [])]];
const carried = (program: Json): Json =>
  ({ ...program, processes: [{ definition: definitionRef("Q"), children: ["QS", "QA", "QE", "QBE"].filter((id) =>
    (program.elements as Json[]).some((element) => ((Object.values(element)[0] as Json).header as Json).id === id)), variables: [],
    executable: true, declarations: [], priorities: { job: null, task: null }, listeners: [] }] });

/** A root Parallel fork into the Call `C` of `Q` and the User Task `B` (review change 5). */
const callBeside = (caughtInside: boolean) => (program: Json): Json => {
  const [called, calledFlows] = calledRaising(caughtInside);
  return carried(forkBeside([activity("C", callWork({ calledElement: text("Q") })), end("CE"), ...called],
    [flow("c", "C", "CE"), ...calledFlows], "C")(program));
};

/**
 * `S → R → E`: the Sub-Process `R` has no start Event, so its entry begins its children, the writers `A` of `outcome` and
 * `B` of `name`, together (P1 census, G1).
 */
const implicitPair = (name: string) => {
  const [first, firstInner] = writer("A", "outcome", "a", "R");
  const [second, secondInner] = writer("B", name, "b", "R");
  return model([start("S"), scope("R", "embedded"), ...first, ...second, end("E")],
    [flow("f1", "S", "R"), flow("r", "R", "E"), ...firstInner, ...secondInner]);
};

/**
 * `S → R → E`: entering the Sub-Process `R` arms its Conditional boundary `N` on `flag`, whose path writes `outcome`,
 * while its start leads to a writer of `outcome` when `writes`, else to the User Task `RU`; with `interrupting` `N`
 * removes `R` before any token of the entry moves (P1 census, G2).
 */
const entryCondition = (writes: boolean, interrupting = false) => {
  const [inside, insideInner] = writes ? writer("W", "outcome", "inside", "R") : [[activity("W", userWork(), {}, "R")], []];
  const [caught, caughtInner] = writer("NW", "outcome", "noticed");
  return model([start("S"), scope("R", "embedded", {}, { boundaries: [boundary("N", whenPresent("flag"), { interrupting })] }),
    start("RS", null, [], "R"), ...inside, end("RE", "none", "R"), ...caught, end("NE"), end("E")],
  [flow("f1", "S", "R"), flow("rs", "RS", "W"), flow("w", "W", "RE"), flow("r", "R", "E"), flow("n", "N", "NW"),
    flow("nw", "NW", "NE"), ...insideInner, ...caughtInner]);
};

/**
 * `S → W → E`: the automatic Sub-Process `W` writes `outcome` as it completes and carries the non-interrupting
 * Conditional boundary `N` on `flag`, true as `W` is entered, whose path writes `outcome` when `writes` and waits at the
 * User Task `NU` (a boundary's firing stands beside its Activity's whole run, its completion and what follows included).
 */
const boundaryBesideRun = (writes: boolean, ending: Json | string = "none") => {
  const [run, runInner] = writer("W", "outcome", "run", null,
    { boundaries: [boundary("N", whenPresent("flag"), { interrupting: false })] });
  const [caught, caughtInner] = writes ? writer("NW", "outcome", "noticed") : [[], []];
  return model([start("S"), ...run, end("E", ending), ...caught, activity("NU", userWork()), end("NE")],
    [flow("f1", "S", "W"), flow("w", "W", "E"), ...(writes ? [flow("n", "N", "NW"), flow("nw", "NW", "NU")] : [flow("n", "N", "NU")]),
      flow("nu", "NU", "NE"), ...runInner, ...caughtInner]);
};

/**
 * `S → A → E`: the Call `A`, a sequential Multi-Instance when `loops`, writes `flag` as each instance completes,
 * which makes the interrupting Conditional boundary `N`, or the process's interrupting Event Sub-Process `K` when
 * `fromAbove`, true: a loop's next instance or its finish is a queued signal too, so the removal does not precede it.
 * `N` may leave `A` standing (`interrupting` off) and read another name (`read`).
 */
const loopBesideInterruption = (loops: boolean, fromAbove: boolean, interrupting = true, read = "flag") => {
  const call = callWork({ outputs: [mapping("flag", literalValue({ kind: "string", value: "set" }))] });
  const env: Json = { ...(loops ? { multiInstance: loop({ mode: "sequential", outputDataItem: null }) } : {}),
    ...(fromAbove ? {} : { boundaries: [boundary("N", whenPresent(read), { interrupting })] }) };
  const [above, aboveFlows]: [Json[], Json[]] = fromAbove
    ? [[scope("K", eventSubProcess(whenPresent("flag"), true)), start("KS", whenPresent("flag"), [], "K"), end("KE", "none", "K")],
      [flow("ks", "KS", "KE")]]
    : [[end("NE")], [flow("n", "N", "NE")]];
  const called = { definition: definitionRef("Called"), children: ["PS", "PE"], variables: [], executable: true, declarations: [],
    priorities: { job: null, task: null }, listeners: [] };
  return (program: Json): Json => withOptions({ ...model([start("S"), activity("A", call, env), end("E"), ...above, start("PS"), end("PE")],
    [flow("f1", "S", "A"), flow("a", "A", "E"), ...aboveFlows, flow("ps", "PS", "PE")])(program), processes: [called] },
  { branchSchedule: "orderInvariant", abnormalScopeEnd: "completesNormally", interruptedScopeEnd: "completed" });
};

/**
 * A root fork: a Conditional catch `C` on `flag`, then a writer of `outcome`; and the User Task `A`, which an Exclusive
 * Gateway sends round again when `again`, then the throw `X`. `A`'s handler writes `flag` and `outcome`, so one throw
 * runs it once per record of `A`, a write of the first waking `C`'s path beside the second run.
 */
const handlerOfLoopedSubject = (again: boolean) => {
  const outputs = [mapping("flag", literalValue({ kind: "string", value: "set" })), mapping("outcome", literalValue({ kind: "string", value: "undone" }))];
  const [written, writtenInner] = writer("P", "outcome", "woken");
  return model([start("S"), gateway("F", "parallel"), catchEvent("C", whenPresent("flag")), ...written, end("CE"),
    ...(again ? [gateway("M", { exclusive: { candidates: [], default: "m" } }), gateway("G", { exclusive: { candidates: ["g"], default: "x" } })] : []),
    activity("A", userWork(), { compensationHandlers: ["HA"], boundaries: [boundary("CA", compensationTrigger, { interrupting: false })] }),
    throwing("X", compensateAll), activity("U", userWork()), end("E"),
    scope("HA", "embedded", {}, { outputs, forCompensation: true, incoming: [], outgoing: [] }), start("HAS", null, [], "HA"),
    end("HAE", "none", "HA")],
  [flow("f1", "S", "F"), flow("fc", "F", "C"), flow("c", "C", "P"), flow("p", "P", "CE"), ...(again
    ? [flow("fm", "F", "M"), flow("m", "M", "A"), flow("a", "A", "G"), flow("g", "G", "M", simpleBoolean(false)), flow("x", "G", "X")]
    : [flow("fa", "F", "A"), flow("a", "A", "X")]), flow("xu", "X", "U"), flow("u", "U", "E"), flow("h", "HAS", "HAE"), ...writtenInner]);
};

/**
 * A5's W9: a fork into the User Task `A`, then `G`, a writer of `x`, and `W`, a writer of `outcome`, or `other` when not
 * `shared`; and the Sub-Process `B`, whose Data Input Association reads `x` and which writes `outcome`. `B` holds until
 * `G` writes `x`, and that write's release runs `B`'s path beside `G`'s continuation.
 */
const releaseBesideWriter = (shared: boolean) => {
  const [supplied, suppliedInner] = writer("G", "x", "set");
  const [next, nextInner] = writer("W", shared ? "outcome" : "other", "writer");
  const [released, releasedInner] = writer("B", "outcome", "released", null,
    { inputs: [mapping("input", variable("x"), "dataAssociation")] });
  return model([start("S"), gateway("F", "parallel"), activity("A", userWork()), ...supplied, ...next, end("E"),
    ...released, end("EB")],
  [flow("f1", "S", "F"), flow("fa", "F", "A"), flow("a", "A", "G"), flow("g", "G", "W"), flow("w", "W", "E"),
    flow("fb", "F", "B"), flow("b", "B", "EB"), ...suppliedInner, ...nextInner, ...releasedInner]);
};

/**
 * The Sub-Process `H1`, whose Data Input Association reads `y` and which writes `x`, and `H2`, whose Data Input
 * Association reads `x`: one after the other in one solitary level when not `parallel`, where the level's one token
 * held at either leaves the other unheld, or forked beside each other.
 */
const heldTogether = (parallel: boolean) => {
  const [first, firstInner] = writer("H1", "x", "set", null, { inputs: [mapping("input", variable("y"), "dataAssociation")] });
  const [second, secondInner] = writer("H2", "outcome", "released", null,
    { inputs: [mapping("input", variable("x"), "dataAssociation")] });
  return parallel
    ? model([start("S"), gateway("F", "parallel"), ...first, end("E1"), ...second, end("E2")],
      [flow("f1", "S", "F"), flow("f2", "F", "H1"), flow("h1", "H1", "E1"), flow("f3", "F", "H2"), flow("h2", "H2", "E2"),
        ...firstInner, ...secondInner])
    : model([start("S"), ...first, ...second, end("E")],
      [flow("f1", "S", "H1"), flow("h1", "H1", "H2"), flow("h2", "H2", "E"), ...firstInner, ...secondInner]);
};

/**
 * A fork into the User Task `A`, then `G`, a writer of `items`, then `W`, a writer of `outcome` when `writes`, else the
 * End; and the parallel Multi-Instance Sub-Process `B` over `items`, which holds while `items` is unset
 * (`MultiInstanceInputFailure.hold`) and goes on to `BW`, a writer of `outcome`. `G`'s write of the collection may
 * release `B`, whose release continues past its body's completion (A5 decision 12).
 */
const releasedBody = (writes: boolean) => {
  const [supplied, suppliedInner] = writer("G", "items", "set");
  const [next, nextInner] = writes ? writer("W", "outcome", "writer") : [[], []];
  const [after, afterInner] = writer("BW", "outcome", "released");
  return model([start("S"), gateway("F", "parallel"), activity("A", userWork()), ...supplied, ...next, end("E"),
    scope("B", "embedded", {}, { multiInstance: loop({ outputDataItem: null }) }), start("BS", null, [], "B"),
    end("BE", "none", "B"), ...after, end("EB")],
  [flow("f1", "S", "F"), flow("fa", "F", "A"), flow("a", "A", "G"), ...(writes ? [flow("g", "G", "W"), flow("w", "W", "E")]
    : [flow("g", "G", "E")]), flow("fb", "F", "B"), flow("bs", "BS", "BE"), flow("b", "B", "BW"), flow("bw", "BW", "EB"),
  ...suppliedInner, ...nextInner, ...afterInner]);
};

/**
 * A fork into the User Task `A`, then `G`, a writer of `x`; and the parallel Multi-Instance Sub-Process `M`, whose
 * instances each wait at the User Task `U` and then hold the Sub-Process `B`, whose Data Input Association reads `x` and
 * which writes `outcome` when `writes`. One write of `x` releases `B` in every instance (A5 decision 14), and no write
 * names the loop's collection, so none releases `M` itself.
 */
const releasedTwice = (writes: boolean) => (program: Json): Json => {
  const [supplied, suppliedInner] = writer("G", "x", "set");
  const inputs = { inputs: [mapping("input", variable("x"), "dataAssociation")] };
  const held: [Json[], Json[]] = writes ? writer("B", "outcome", "released", "M", inputs)
    : [[scope("B", "embedded", {}, inputs, "M"), start("BS", null, [], "B"), end("BE", "none", "B")], [flow("Bs", "BS", "BE")]];
  return model([start("S"), gateway("F", "parallel"), activity("A", userWork()), ...supplied, end("E"),
    scope("M", "embedded", {}, { multiInstance: loop({ outputDataItem: null }) }), start("MS", null, [], "M"),
    activity("U", userWork(), {}, "M"), ...held[0], end("ME", "none", "M"), end("EM")],
  [flow("f1", "S", "F"), flow("fa", "F", "A"), flow("a", "A", "G"), flow("g", "G", "E"), flow("fm", "F", "M"),
    flow("ms", "MS", "U"), flow("u", "U", "B"), flow("b", "B", "ME"), flow("m", "M", "EM"), ...suppliedInner, ...held[1]])(program);
};

/**
 * A fork into the User Task `A`, then `G`, a writer of `x`, then `W`, a writer of `outcome`, or `other` when not
 * `shared`; and the User Task subject `C`, whose handler `HC`, a Sub-Process with a Data Input Association reading `x`,
 * holds when the Compensation throw `X` begins it, and `XW`, a writer of `outcome` once `X` resumes. `G`'s write
 * releases `HC`, whose completion resumes `X` (A5 decision 12).
 */
const releasedHandler = (shared: boolean) => {
  const [supplied, suppliedInner] = writer("G", "x", "set");
  const [next, nextInner] = writer("W", shared ? "outcome" : "other", "writer");
  const [undo, undoInner] = writer("HC", "undone", "yes", null,
    { forCompensation: true, incoming: [], outgoing: [], inputs: [mapping("input", variable("x"), "dataAssociation")] });
  const [resumed, resumedInner] = writer("XW", "outcome", "resumed");
  return model([start("S"), gateway("F", "parallel"), activity("A", userWork()), ...supplied, ...next, end("E"),
    activity("C", userWork(), { compensationHandlers: ["HC"],
      boundaries: [boundary("CC", compensationTrigger, { interrupting: false })] }), ...undo,
    throwing("X", compensateAll), ...resumed, end("EC")],
  [flow("f1", "S", "F"), flow("fa", "F", "A"), flow("a", "A", "G"), flow("g", "G", "W"), flow("w", "W", "E"),
    flow("fc", "F", "C"), flow("c", "C", "X"), flow("x", "X", "XW"), flow("xw", "XW", "EC"),
    ...suppliedInner, ...nextInner, ...undoInner, ...resumedInner]);
};

/**
 * A fork into the Conditional catch `C` on `x`, then `path`, and the User Task subject `A`, whose handler `HA` writes `x`
 * once the Compensation throw `X` begins it, then `next`. The write wakes `C` in the closure that resumes `X`: a handler
 * has no flow of its own, so what follows it is what its completion resumes.
 */
const wakingHandler = (path: [Json[], Json[], string], next: [Json[], Json[], string]) => {
  const [undo, undoInner] = writer("HA", "x", "undone", null, { forCompensation: true, incoming: [], outgoing: [] });
  return model([start("S"), gateway("F", "parallel"), catchEvent("C", whenPresent("x")), ...path[0],
    activity("A", userWork(), { compensationHandlers: ["HA"],
      boundaries: [boundary("CA", compensationTrigger, { interrupting: false })] }), ...undo,
    throwing("X", compensateAll), ...next[0]],
  [flow("f1", "S", "F"), flow("fc", "F", "C"), flow("c", "C", path[2]), flow("fa", "F", "A"), flow("a", "A", "X"),
    flow("x", "X", next[2]), ...path[1], ...next[1], ...undoInner]);
};
/** The End `id` carrying `record`. */
const ending = (id: string, record: Json | string = "none"): [Json[], Json[], string] => [[end(id, record)], [], id];
/** The writer `id` of `name`, then its End. */
const writing = (id: string, name: string): [Json[], Json[], string] => {
  const [written, inner] = writer(id, name, id);
  return [[...written, end(`${id}X`)], [flow(`${id}x`, id, `${id}X`), ...inner], id];
};

/**
 * The User Task `H` carries the non-interrupting Conditional boundaries `N` on `a` and `M` on `b`, which one arming may
 * find true together though no single write makes both true; `N`'s path writes `outcome`, `M`'s too when `writes`, else
 * waits at the User Task `MW` (P1 census, G2).
 */
const armingPair = (writes: boolean) => {
  const [first, firstInner] = writer("NW", "outcome", "first");
  const [second, secondInner] = writes ? writer("MW", "outcome", "second") : [[activity("MW", userWork())], []];
  return model([start("S"), activity("H", userWork(), { boundaries: [
    boundary("N", whenPresent("a"), { interrupting: false }), boundary("M", whenPresent("b"), { interrupting: false }),
  ] }), end("HE"), ...first, end("NE"), ...second, end("ME")],
  [flow("f1", "S", "H"), flow("h", "H", "HE"), flow("n", "N", "NW"), flow("nw", "NW", "NE"), flow("m", "M", "MW"),
    flow("mw", "MW", "ME"), ...firstInner, ...secondInner]);
};

/**
 * The root's non-interrupting Conditional Event Sub-Process `K` on `flag` writes `outcome`; its Signal Event Sub-Process
 * `G` writes `other`, which `K` does not read, then `outcome`. While the start `S` stands as its job when `stands`, `K`
 * is open and unevaluated, so with `flag` set at the start the write of `other` fires it beside the write of `outcome`.
 */
const unevaluatedHandler = (stands: boolean) => {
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
 * The root's non-interrupting Conditional Event Sub-Process `K` on `a`, armed as the instance starts, runs a writer of
 * `outcome` beside the start's path, which writes `outcome` when `writes`, else waits at the User Task `W` (P1 census,
 * G2).
 */
const rootArming = (writes: boolean) => {
  const [main, mainInner] = writes ? writer("W", "outcome", "main") : [[activity("W", userWork())], []];
  const [noticed, noticedInner] = writer("KW", "outcome", "noticed", "K");
  return model([start("S"), ...main, end("E"), scope("K", eventSubProcess(whenPresent("a"), false)),
    start("KS", whenPresent("a"), [], "K"), ...noticed, end("KE", "none", "K")],
  [flow("f1", "S", "W"), flow("w", "W", "E"), flow("k1", "KS", "KW"), flow("k2", "KW", "KE"), ...mainInner, ...noticedInner]);
};

/**
 * A root Parallel fork into the Inclusive joins `J1` and `J2` and the User Task `U`, whose Exclusive Gateway `G` may send
 * a token to either join; once `G` sends it elsewhere both joins are ready at one quiescent closure, which fires them
 * in one round (`Step.readyJoins`). `J1` leads to a writer of `outcome`, `J2` to one of `name` (P1 census, G4).
 */
const rejoined = (name: string) => {
  const [first, firstInner] = writer("W1", "outcome", "one");
  const [second, secondInner] = writer("W2", name, "two");
  const join = (id: string): Json => gateway(id, { inclusive: { candidates: [], default: null } });
  return model([start("S"), gateway("F", "parallel"), join("J1"), join("J2"), activity("U", userWork()),
    gateway("G", { exclusive: { candidates: ["g1", "g2"], default: "ga" } }), ...first, ...second, end("E1"), end("E2"), end("A")],
  [flow("f1", "S", "F"), flow("f2", "F", "J1"), flow("f3", "F", "J2"), flow("f4", "F", "U"), flow("u", "U", "G"),
    flow("g1", "G", "J1", simpleBoolean()), flow("g2", "G", "J2", simpleBoolean()), flow("ga", "G", "A"),
    flow("j1", "J1", "W1"), flow("w1", "W1", "E1"), flow("j2", "J2", "W2"), flow("w2", "W2", "E2"), ...firstInner, ...secondInner]);
};

/**
 * A root Parallel fork into the User Tasks `U1`, `U2` and `U3`: `U1` parks at the Inclusive join `J1`, `U2` at the
 * Parallel join `J2`, and `U3`'s Exclusive Gateway `G` sends its token to either. Once it sends it to `J2`, `U3`'s closure
 * fills `J2` and leaves `J1` ready with no arrival of its own, so the quiescent closure offers both. Each fork branch stops
 * at its User Task, so no split holds the joins' continuations apart: `J1` leads to a writer of `outcome`, `J2` to one
 * of `name`.
 */
const rejoinedBeside = (name: string) => {
  const [first, firstInner] = writer("W1", "outcome", "one");
  const [second, secondInner] = writer("W2", name, "two");
  return model([start("S"), gateway("F", "parallel"), activity("U1", userWork()), activity("U2", userWork()),
    activity("U3", userWork()), gateway("G", { exclusive: { candidates: ["g1", "g2"], default: null } }),
    gateway("J1", { inclusive: { candidates: [], default: null } }), gateway("J2", "parallel"), ...first, ...second,
    end("E1"), end("E2")],
  [flow("f1", "S", "F"), flow("f2", "F", "U1"), flow("f3", "F", "U2"), flow("f4", "F", "U3"), flow("u1", "U1", "J1"),
    flow("u2", "U2", "J2"), flow("u3", "U3", "G"), flow("g1", "G", "J1", simpleBoolean()),
    flow("g2", "G", "J2", simpleBoolean()), flow("j1", "J1", "W1"), flow("w1", "W1", "E1"), flow("j2", "J2", "W2"),
    flow("w2", "W2", "E2"), ...firstInner, ...secondInner]);
};

const rows: Row[] = [
  {
    code: "flow.concurrentWrite",
    description: "a Signal throw's continuation beside a resumption writing the same name",
    mutate: throwBesideWake("outcome"),
    control: throwBesideWake("heard"),
  },
  {
    code: "flow.concurrentWrite",
    description: "two resumptions of one Signal throw writing the same name",
    mutate: wakePair("outcome"),
    control: wakePair("other"),
  },
  {
    code: "flow.concurrentInterference",
    description: "a resumption whose path reaches a Terminate End beside the thrower's continuation",
    mutate: resumedThenEnding(terminateThrow),
    control: resumedThenEnding("none"),
  },
  {
    code: "flow.concurrentWrite",
    description: "an intermediate Escalation's continuation beside a non-interrupting catcher writing the same name",
    mutate: (program) => {
      const [written, inner] = writer("W", "outcome", "thrower", "R");
      const [caught, caughtInner] = writer("NW", "outcome", "catcher");
      return model([start("S"), scope("R", "embedded", {}, { boundaries: [boundary("N", escalationTrigger({ code: "X" }), { interrupting: false })] }),
        start("RS", null, [], "R"), throwing("X", raiseEscalation, "R"), ...written, end("RE", "none", "R"), ...caught, end("E"), end("NE")],
      [flow("f1", "S", "R"), flow("rs", "RS", "X"), flow("x", "X", "W"), flow("w", "W", "RE"), flow("r", "R", "E"),
        flow("n", "N", "NW"), flow("nw", "NW", "NE"), ...inner, ...caughtInner])(program);
    },
  },
  {
    code: "flow.concurrentWrite",
    description: "an Escalation End whose Scope's completion writes beside a non-interrupting catcher",
    mutate: endingScope(raiseEscalation, escalationTrigger({ code: "X" }), "outcome"),
    control: endingScope(raiseEscalation, escalationTrigger({ code: "X" }), "region"),
  },
  {
    code: "flow.concurrentWrite",
    description: "a Signal End whose Scope's completion writes beside a resumption outside the Scope",
    mutate: signalEndingScope("outcome"),
    control: signalEndingScope("region"),
  },
  {
    code: "flow.concurrentWrite",
    description: "a write's continuation beside the Conditional boundary path the write makes true",
    mutate: writeBesideCondition(true),
    control: writeBesideCondition(false),
  },
  {
    code: "flow.concurrentWrite",
    description: "two non-interrupting Conditional boundaries one write makes true, writing the same name",
    mutate: conditionPair(true),
    control: conditionPair(false),
  },
  {
    code: "flow.concurrentWrite",
    description: "two compensation handlers one throw begins together, writing the same name",
    mutate: handlersTogether("outcome"),
    control: handlersTogether("other"),
  },
  {
    code: "flow.concurrentWrite",
    description: "handlers whose subjects a conditioned path joins while a fork may complete them in either order",
    mutate: handlersAcrossChoice("outcome"),
    control: handlersAcrossChoice("other"),
  },
  {
    code: "flow.concurrentWrite",
    description: "handlers whose first subject a second token may complete again after the other",
    mutate: handlersReentered("outcome"),
    control: handlersReentered("other"),
  },
  {
    code: "flow.concurrentWrite",
    description: "handlers whose first subject a boundary path through an Activity reaches again after the other",
    mutate: handlersReturning(true),
    control: handlersReturning(false),
  },
  {
    code: "flow.concurrentWrite",
    description: "handlers whose subjects lie in a Scope entered again, whose records its parent gathers",
    mutate: handlersInReenteredScope(true),
    control: handlersInReenteredScope(false),
  },
  {
    code: "flow.concurrentWrite",
    description: "one handler's two runs, one per subject naming it, writing what the other reads",
    mutate: sharedHandler(true),
    control: sharedHandler(false),
  },
  {
    code: "flow.concurrentInterference",
    description: "an Error End no catcher takes beside a sibling branch",
    mutate: forkBeside([end("A", raiseError)], [], "A"),
    control: forkBeside([end("A", "none")], [], "A"),
  },
  {
    code: "flow.concurrentInterference",
    description: "a Call whose called process lets an Error escape beside a sibling branch",
    mutate: callBeside(false),
    control: callBeside(true),
  },
  {
    code: "flow.concurrentWrite",
    description: "two children a Scope without a start Event begins together, writing the same name",
    mutate: implicitPair("outcome"),
    control: implicitPair("other"),
  },
  {
    code: "flow.concurrentWrite",
    description: "two Conditional boundaries on disjoint names one variable command fires together, writing the same name (#211)",
    mutate: disjointConditions(true),
    control: disjointConditions(false),
  },
  {
    code: "flow.concurrentWrite",
    description: "a write's continuation beside the path of a held Sub-Process the write releases, writing the same name (W9)",
    mutate: releaseBesideWriter(true),
    control: releaseBesideWriter(false),
  },
  {
    code: "flow.concurrentWrite",
    description: "a write's continuation beside a parallel Multi-Instance body its write of the collection may release (F1)",
    mutate: bodyBesideWriters("items"),
    control: bodyBesideWriters("other"),
  },
  {
    code: "flow.concurrentWrite",
    description: "two Conditional catches forked beside each other writing the same name, which one level runs in sequence apart (F2)",
    mutate: conditionalsInLine(true),
    control: conditionalsInLine(false),
  },
  {
    code: "flow.concurrentWrite",
    description: "the interrupting Conditional boundaries of two forked User Tasks writing the same name, which sequential hosts keep apart (F2)",
    mutate: boundariesInLine(true),
    control: boundariesInLine(false),
  },
  {
    code: "flow.concurrentWrite",
    description: "a held task's release beside a forked Conditional path writing its source, which a sequence keeps apart (F3)",
    mutate: heldBeforeConditional(true),
    control: heldBeforeConditional(false),
  },
  {
    code: "flow.concurrentWrite",
    description: "a held task's release beside a sibling's Conditional boundary writing its source, which its own boundary never is (F3)",
    mutate: boundaryOfHeld(false),
    control: boundaryOfHeld(true),
  },
  {
    code: "flow.concurrentWrite",
    description: "a write's continuation beside a released Multi-Instance body's continuation, writing the same name",
    mutate: releasedBody(true),
    control: releasedBody(false),
  },
  {
    code: "flow.concurrentWrite",
    description: "two held occurrences forked beside each other, one releasing the other, which one level runs in sequence apart",
    mutate: heldTogether(true),
    control: heldTogether(false),
  },
  {
    code: "flow.concurrentWrite",
    description: "a write's continuation beside a released compensation handler's thrower resuming, writing the same name",
    mutate: releasedHandler(true),
    control: releasedHandler(false),
  },
  {
    code: "flow.concurrentWrite",
    description: "a path a compensation handler's write wakes beside the resumed thrower's, writing the same name",
    mutate: wakingHandler(writing("P", "outcome"), writing("N", "outcome")),
    control: wakingHandler(writing("P", "outcome"), ending("E")),
  },
  {
    code: "flow.concurrentInterference",
    description: "a path a compensation handler's write wakes beside the resumed thrower's Terminate End",
    mutate: wakingHandler(ending("CE"), ending("E", terminateThrow)),
    control: wakingHandler(ending("CE"), ending("E")),
  },
  {
    code: "flow.concurrentWrite",
    description: "a held Sub-Process one write releases in two parallel Multi-Instance instances, writing the same name",
    mutate: releasedTwice(true),
    control: releasedTwice(false),
  },
  {
    code: "flow.concurrentWrite",
    description: "a Conditional boundary an entry's arming finds true beside the entry's begun work writing the same name",
    mutate: entryCondition(true),
    control: entryCondition(false),
  },
  {
    code: "flow.concurrentWrite",
    description: "two Conditional boundaries one arming finds true in distinct contests, writing the same name",
    mutate: armingPair(true),
    control: armingPair(false),
  },
  {
    code: "flow.concurrentInterference",
    description: "a root start standing as its asyncBefore job, which leaves the root's Conditional handler open and unevaluated, so any write fires it",
    mutate: unevaluatedHandler(true),
    control: unevaluatedHandler(false),
  },
  {
    code: "flow.concurrentWrite",
    description: "a root Conditional Event Sub-Process armed at the start beside the start's path writing the same name",
    mutate: rootArming(true),
    control: rootArming(false),
  },
  {
    code: "flow.concurrentWrite",
    description: "two Inclusive joins one quiescent closure offers again, whose continuations write the same name",
    mutate: rejoined("outcome"),
    control: rejoined("other"),
  },
  {
    code: "flow.concurrentWrite",
    description: "an Inclusive join and a Parallel join one quiescent closure offers together, whose continuations write the same name",
    mutate: rejoinedBeside("outcome"),
    control: rejoinedBeside("other"),
  },
  {
    code: "flow.concurrentWrite",
    description: "a Conditional boundary true on entry beside its automatic Activity's own completion writing the same name",
    mutate: boundaryBesideRun(true),
    control: boundaryBesideRun(false),
  },
  {
    code: "flow.concurrentInterference",
    description: "a Conditional boundary true on entry beside the Terminate End its automatic Activity's completion reaches",
    mutate: boundaryBesideRun(false, terminateThrow),
    control: boundaryBesideRun(false),
  },
  {
    code: "flow.concurrentWrite",
    description: "a looping writer's next instance beside the interrupting boundary its write makes true",
    mutate: loopBesideInterruption(true, false),
    control: loopBesideInterruption(false, false),
  },
  {
    code: "flow.concurrentWrite",
    description: "a looping writer's next instance beside the interrupting Event Sub-Process its write makes true",
    mutate: loopBesideInterruption(true, true),
    control: loopBesideInterruption(false, true),
  },
  {
    code: "flow.concurrentInterference",
    description: "a looping writer's finish, which disarms the non-interrupting boundary its last instance's write fires",
    mutate: loopBesideInterruption(true, false, false),
    control: loopBesideInterruption(false, false, false),
  },
  {
    code: "flow.concurrentWrite",
    description: "a compensation handler's run for a second record of a looped subject beside the path its first write wakes",
    mutate: handlerOfLoopedSubject(true),
    control: handlerOfLoopedSubject(false),
  },
];

refusalTests("flow fan-out", rows);

test("flow fan-out: a loop's own boundary its completion writes do not fire is not held against its finish", () => {
  assert.equal(refusalOf(loopBesideInterruption(true, false, false, "other")(base())), null);
  // A writer inside the instance: its firing is a queued signal, which runs before the token that ends the instance.
  const [written, inner] = writer("W", "flag", "set", "A");
  assert.equal(refusalOf(model([start("S"), scope("A", "embedded", {}, { multiInstance: loop({ mode: "sequential", outputDataItem: null }),
    boundaries: [boundary("N", whenPresent("flag"), { interrupting: false })] }), start("AS", null, [], "A"), ...written, end("AE", "none", "A"),
  end("E"), end("NE")], [flow("f1", "S", "A"), flow("as", "AS", "W"), flow("w", "W", "AE"), flow("a", "A", "E"), flow("n", "N", "NE"), ...inner])(base())), null);
});

test("flow fan-out: a resumption that removes the thrower first is not held against its continuation", () => {
  // The interrupting boundary's firing is a queued signal, which removes the thrower before its completion emits a token.
  const shape = (interrupting: boolean) => (program: Json): Json => {
    const [written, inner] = writer("W", "outcome", "thrower", "R");
    const [caught, caughtInner] = writer("NW", "outcome", "catcher");
    return model([start("S"), scope("R", "embedded", {}, { boundaries: [boundary("N", signal(), { interrupting })] }),
      start("RS", null, [], "R"), activity("U", userWork(), {}, "R"), throwing("X", signalThrow, "R"), ...written,
      end("RE", "none", "R"), ...caught, end("E"), end("NE")],
    [flow("f1", "S", "R"), flow("rs", "RS", "U"), flow("u", "U", "X"), flow("x", "X", "W"), flow("w", "W", "RE"),
      flow("r", "R", "E"), flow("n", "N", "NW"), flow("nw", "NW", "NE"), ...inner, ...caughtInner])(program);
  };
  assert.equal(refusalOf(shape(true)(base())), null);
  assert.equal(refusalOf(shape(false)(base())), "flow.concurrentWrite");
});

test("flow fan-out: a write a Conditional boundary's interruption removes first is not held against its continuation", () => {
  const shape = (interrupting: boolean) => (program: Json): Json => {
    const [flagged, flagInner] = writer("G", "flag", "set", "R");
    const [continued, continuedInner] = writer("W", "outcome", "writer", "R");
    const [caught, caughtInner] = writer("NW", "outcome", "catcher");
    return model([start("S"),
      scope("R", "embedded", {}, { boundaries: [boundary("N", whenPresent("flag"), { interrupting })] }), start("RS", null, [], "R"),
      activity("U", userWork(), {}, "R"), ...flagged, ...continued, end("RE", "none", "R"), ...caught, end("E"), end("NE")],
    [flow("f1", "S", "R"), flow("rs", "RS", "U"), flow("u", "U", "G"), flow("g", "G", "W"), flow("w", "W", "RE"),
      flow("r", "R", "E"), flow("n", "N", "NW"), flow("nw", "NW", "NE"), ...flagInner, ...continuedInner, ...caughtInner])(program);
  };
  assert.equal(refusalOf(shape(true)(base())), null);
  assert.equal(refusalOf(shape(false)(base())), "flow.concurrentWrite");
});

test("flow fan-out: a write whose wake interrupts the process is held against a compensation handler's trigger, not against a token", () => {
  // `S → A → X → E`: `HA`, `A`'s handler, writes `x` when `X` begins it; else `X` writes it itself. `K` waits for `x`.
  const shape = (compensates: boolean, interrupting: boolean): Json => {
    const [undo, undoInner] = compensates ? writer("HA", "x", "undone", null, { forCompensation: true, incoming: [], outgoing: [] })
      : writer("X", "x", "done");
    return withOptions(model([start("S"),
      activity("A", userWork(), compensates ? { compensationHandlers: ["HA"], boundaries: [boundary("CA", compensationTrigger, { interrupting: false })] } : {}),
      ...(compensates ? [throwing("X", compensateAll)] : []), ...undo, end("E"),
      scope("K", eventSubProcess(whenPresent("x"), interrupting)), start("KS", whenPresent("x"), [], "K"), end("KE", "none", "K")],
    [flow("f1", "S", "A"), flow("a", "A", "X"), flow("x", "X", "E"), flow("k", "KS", "KE"), ...undoInner])(base()),
    { branchSchedule: "orderInvariant", abnormalScopeEnd: "completesNormally", interruptedScopeEnd: "completed" });
  };
  assert.equal(refusalOf(shape(true, true)), "flow.concurrentInterference");
  assert.equal(refusalOf(shape(true, false)), null);
  assert.equal(refusalOf(shape(false, true)), null);
});

test("flow fan-out: two interrupting Conditional boundaries of one host are one contest the input's ranking orders", () => {
  const [first, firstInner] = writer("NW", "outcome", "first");
  const [second, secondInner] = writer("MW", "outcome", "second");
  const contest = model([start("S"), activity("H", userWork(), { boundaries: [
    boundary("N", whenPresent("flag")), boundary("M", whenPresent("flag")),
  ] }), end("HE"), ...first, end("NE"), ...second, end("ME")],
  [flow("f1", "S", "H"), flow("h", "H", "HE"), flow("n", "N", "NW"), flow("nw", "NW", "NE"), flow("m", "M", "MW"),
    flow("mw", "MW", "ME"), ...firstInner, ...secondInner]);
  assert.equal(refusalOf(contest(base())), null);
});

test("flow fan-out: compensation handlers whose subjects a Sequence Flow orders do not begin together", () => {
  assert.equal(refusalOf(handlersTogether("outcome", true)(base())), null);
  // Paths join the subjects both ways, so `precedes` orders every pair of their records by completion, beside a fork too.
  const looping = model(...joinAll(boundaryHandled("A", "outcome", "a"), boundaryHandled("B", "outcome", "b"),
    [[start("S"), gateway("F", "parallel"), activity("U", userWork()), end("UE"),
      gateway("G", { exclusive: { candidates: ["ga"], default: "gx" } })],
    [flow("f1", "S", "F"), flow("fa", "F", "A"), flow("fu", "F", "U"), flow("u", "U", "UE"), flow("ab", "A", "B"),
      flow("bg", "B", "G"), flow("ga", "G", "A", simpleBoolean()), flow("gx", "G", "X")]], undoAll()));
  assert.equal(refusalOf(looping(base())), null);
});

test("flow fan-out: a handler serving two subjects whose runs write nothing is not held against itself", () => {
  assert.equal(refusalOf(sharedHandler(true, false)(base())), null);
});

test("flow fan-out: an Event Sub-Process handler whose one subject subjectsOf lists twice is not held against itself", () => {
  // As the reader emits it, the Sub-Process `A` names its Compensation Event Sub-Process `AK` as a handler, so `AK`'s
  // subject `A` is both its namer and its parent; `AK`'s run writes `outcome`, which a self-pair would refuse.
  const [handled, inner] = selfHandled("A", "outcome", "a");
  const named = handled.map((element) => (elementId(element) === "A"
    ? scope("A", "embedded", {}, { compensationHandlers: ["AK"] }) : element));
  const [tail, tailFlows] = undoAll();
  const shape = model([start("S"), ...named, ...tail], [flow("f1", "S", "A"), flow("ax", "A", "X"), ...inner, ...tailFlows]);
  assert.equal(refusalOf(shape(base())), null);
});

test("flow fan-out: a parallel Multi-Instance Call whose called process lets an Error escape is refused", () => {
  const looping = (caughtInside: boolean) => (program: Json): Json => {
    const [called, calledFlows] = calledRaising(caughtInside);
    return carried(append(replace({ ...program, flows: [...(program.flows as Json[]), ...calledFlows] }, "T",
      activity("T", callWork({ calledElement: text("Q") }), { multiInstance: loop({ outputDataItem: null }) })), ...called));
  };
  assert.equal(refusalOf(looping(false)(base())), "multiInstance.concurrentInstances");
  assert.equal(refusalOf(looping(true)(base())), null);
});

test("flow fan-out: CIB's declaration-order schedule admits every fan-out (CIB-OP-0016)", () => {
  const cib = (shape: (program: Json) => Json) => (program: Json): Json => withOptions(shape(program), { branchSchedule: "declarationDepthFirst" });
  for (const row of rows) assert.equal(refusalOf(cib(row.mutate)(base())), null, row.description);
});

// DC28: an uncaught Error that ends only its path reads whether its scope is idle, which the other branches decide, so
// the profile refuses it under the order-invariant schedule before any fan-out is checked, and CIB's schedule admits it.
test("flow fan-out: an uncaught Error that ends only its path is refused by the profile, never held against a sibling", () => {
  const ends = (schedule: string, shape: (program: Json) => Json) => (program: Json): Json =>
    withOptions(shape(program), { unhandledError: "endsThrowingPath", branchSchedule: schedule });
  for (const shape of [forkBeside([end("A", raiseError)], [], "A"), callBeside(false)]) {
    assert.equal(refusalOf(ends("orderInvariant", shape)(base())), "profile.unhandledError.endsThrowingPath.orderInvariant");
    assert.equal(refusalOf(ends("declarationDepthFirst", shape)(base())), null);
  }
});

test("flow fan-out: an arming's interrupting firing that removes the entry's begun work first is not held against it", () => {
  // The firing is a queued signal, which removes the Sub-Process before any token its start emits moves.
  assert.equal(refusalOf(entryCondition(true, true)(base())), null);
});

test("flow fan-out: an Inclusive join a level entered twice at once parks twice is held against itself", () => {
  // A root fork enters `R` twice; inside, a fork parks at `J` beside `U`, whose `G` may still reach it, and both
  // occurrences of `J` may be offered again in one closure.
  const shape = (twice: boolean) => (program: Json): Json => {
    const [written, inner] = writer("W", "outcome", "joined", "R");
    return model([start("S"), ...(twice ? [gateway("F", "parallel"), gateway("FJ", "parallel")] : []), scope("R", "embedded"),
      start("RS", null, [], "R"), gateway("RF", "parallel", {}, "R"), gateway("J", { inclusive: { candidates: [], default: null } }, {}, "R"),
      activity("U", userWork(), {}, "R"), gateway("G", { exclusive: { candidates: ["gj"], default: "ga" } }, {}, "R"), ...written,
      end("RE", "none", "R"), end("A", "none", "R"), end("E")],
    [...(twice ? [flow("f1", "S", "F"), flow("fa", "F", "R"), flow("fb", "F", "R"), flow("r", "R", "FJ"), flow("fj", "FJ", "E")]
      : [flow("f1", "S", "R"), flow("r", "R", "E")]),
    flow("rs", "RS", "RF"), flow("rj", "RF", "J"), flow("ru", "RF", "U"), flow("u", "U", "G"), flow("gj", "G", "J", simpleBoolean()),
    flow("ga", "G", "A"), flow("j", "J", "W"), flow("w", "W", "RE"), ...inner])(program);
  };
  assert.equal(refusalOf(shape(false)(base())), null);
  assert.equal(refusalOf(shape(true)(base())), "flow.concurrentWrite");
});

// Audit B1 of the A5 correction, widened by B5 of the third K5b review: a command may delete a loop instance's item, so
// a Data Input Association reading it may hold, and a write may supply it again, declared or not (`held-loop-item.test.ts`),
// so its reader's release races `C`'s firing either way.
test("flow fan-out: a loop item may be deleted and written again, declared or not, so its reader's release races", () => {
  assert.equal(refusalOf(loopItemRedeclared(false)(base())), "flow.concurrentWrite");
  assert.equal(refusalOf(loopItemRedeclared(true)(base())), "flow.concurrentWrite");
});

// A held occurrence is no subscription: a level opens a start once, but one that does not interrupt may be held for each
// time it fired, and one write releases them all. What one release writes the other may overwrite, and an interruption its
// writes cause may meet the other half begun, so one order committed and another failed `interrupted-before-wait`.
test("flow fan-out: a handler that may be held twice at once is held against its own second release", () => {
  const broadcast = message({ messageRef: "M", name: text("M") });
  const held = (interrupting: boolean, writes: boolean, parent: string | null = null, trigger = broadcast) => (program: Json): Json => {
    const [written, inner] = writer("KW", "y", "v", "K");
    const nested = parent === null ? [] : [scope("P", "embedded"), start("PS", null, [], "P"), end("PE", "none", "P")];
    const placed = (id: string, next: string): Json => parent === null ? flow("s", "S", "W") : flow(id, next, "W");
    return {
      ...model([start("S"), ...nested, activity("W", userWork(), {}, parent), end("E"),
        scope("K", eventSubProcess(trigger, interrupting), {}, { inputs: [mapping("in", variable("missing"), "dataAssociation")] }, parent),
        start("KS", trigger, [], "K"), ...(writes ? written : []), end("KE", "none", "K")],
      [...(parent === null ? [placed("s", "S"), flow("w", "W", "E")] : [flow("s", "S", "P"), placed("ps", "PS"), flow("w", "W", "PE"), flow("p", "P", "E")]),
        ...(writes ? [flow("k", "KS", "KW"), flow("kw", "KW", "KE"), ...inner] : [flow("k", "KS", "KE")])])(program),
      variables: ["missing", "y"],
    };
  };
  assert.equal(refusalOf(held(false, true)(base())), "flow.concurrentWrite", "at the root's level");
  assert.equal(refusalOf(held(false, true, "P")(base())), "flow.concurrentWrite", "in one occurrence of a Sub-Process");
  assert.equal(refusalOf(withOptions(held(true, true)(base()), { interruptedScopeEnd: "completed" })), null, "an interrupting one stands once");
  assert.equal(refusalOf(held(false, false)(base())), null, "two releases that write nothing");
  assert.equal(refusalOf(held(false, true, null, cycle("R3/PT5S"))(base())), "flow.concurrentWrite", "a Timer that fires again");
  assert.equal(refusalOf(held(false, true, null, duration("PT5S"))(base())), "flow.concurrentWrite",
    "a Timer that fires once cannot be held twice: a conservative restriction, no race");
});

// A held start keeps its values and writes them at its release, a signal other releases may stand beside. None may be kept
// here, whether the start interrupts or not, so no release fires a Condition; the standards profile admits no interrupting one.
test("flow fan-out: a handler that may be held keeps no start values", () => {
  const trigger = message({ messageRef: "M", name: text("M") });
  const outputs = [mapping("y", variable("sent"), "dataAssociation")];
  const handler = (holds: boolean, keeps: boolean, schedule = "orderInvariant") => (program: Json): Json => {
    const kind = eventSubProcess(trigger, true) as { eventSubProcess: { start: Json } };
    if (keeps) kind.eventSubProcess.start.outputs = outputs;
    return withOptions({
      ...model([start("S"), activity("W", userWork()), end("E"),
        scope("K", kind, {}, { inputs: holds ? [mapping("in", variable("missing"), "dataAssociation")] : [] }),
        start("KS", trigger, keeps ? outputs : [], "K"), end("KE", "none", "K")],
      [flow("s", "S", "W"), flow("w", "W", "E"), flow("k", "KS", "KE")])(program),
      variables: ["missing", "y"],
    }, { interruptedScopeEnd: "completed", overtakenFiring: "dropped", branchSchedule: schedule });
  };
  assert.equal(refusalOf(handler(true, true)(base())), "flow.concurrentWrite");
  assert.equal(refusalOf(handler(true, false)(base())), null, "a start that writes nothing keeps nothing");
  assert.equal(refusalOf(handler(false, true)(base())), null, "one that cannot hold writes in the firing's own unit");
  assert.equal(refusalOf(handler(true, true, "declarationDepthFirst")(base())), null);
});
