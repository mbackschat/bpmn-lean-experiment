/**
 * Models in which a compensation handler `V` runs beside work of the Sub-Process `P` that declares it: the throw that
 * begins `V` stands outside `P`, and `P` has completed, so neither what ends, holds or joins `P` nor what `P` waits for
 * says anything of `V`. A check that takes "declared in `P`" for "runs in `P`" admits each with two results. Of the controls
 * the first has the throw inside the Scope that holds the rest, which then does wait for the handler.
 * `admission-sure-catchers.test.ts` holds the refusals, and
 * `packages/differential/test/schedule-oracle-catchers.test.ts` that each refused model races.
 */
import {
  activity, base, boundary, catchEvent, compensationTrigger, end, eventSubProcess, flow, gateway, hears, mapping, scope, start, throwing, throws, userWork, variable,
  wired, writer,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";
import { along, begun, done, present, user, type OccurrenceWitness } from "./occurrence-race-witnesses.ts";

const interference = "flow.concurrentInterference";
const race = "flow.concurrentWrite";
const compensateAll: Json = { compensation: { payload: { activity: null, waitForCompletion: true } } };
const compensable: Json = { compensationHandlers: ["V"] };
const awaitsD: Json = { inputs: [mapping("in", variable("d"), "dataAssociation")] };
const isPresent = (name: string): Json => ({ simpleBoolean: { body: { isPresent: { name } } } });

/** `P`'s work `inner` between its start and its end, and its handler `V`, which waits at `VU` first. */
const declaring = (env: Json, inner: Json[], handler: Json[]): Json[] => [
  scope("P", "embedded", {}, { ...compensable, ...env }), start("Ps", null, [], "P"), ...inner, end("Pe", "none", "P"),
  scope("V", eventSubProcess(compensationTrigger, true), {}, {}, "P"), start("Vs", compensationTrigger, [], "V"), user("VU", "V"), ...handler,
];
/** The way that undoes `P` from outside it. */
const undoing: Json[] = [user("U2"), throwing("Q", compensateAll), end("Qe")];

/** Under the options `bpmn-2.0.2` ships; each entry of `written` is a writer with its flows. */
const modelled = (elements: Json[], pairs: string, written: [Json[], Json[]][], conditional: Json[] = []): Json => wired({
  ...base(), elements: [start("S"), gateway("F", "parallel"), ...elements, ...undoing, ...written.flatMap(([steps]) => steps)],
  flows: [...along(`S>F F>U2 U2>Q Q>Qe Vs>VU ${pairs}`), ...conditional, ...written.flatMap(([, flows]) => flows)], variables: ["d", "stop", "x", "y"],
});

/** `P` in a loop, which goes round while `stop` is absent. */
const looping: Json[] = [gateway("M", { exclusive: { candidates: [], default: "M_P" } }), gateway("D", { exclusive: { candidates: ["D_Z"], default: "D_M" } }), end("Z")];
const round = "F>M M>P D>M";
const leaves: Json[] = [flow("D_Z", "D", "Z", isPresent("stop"))];

/** `V` asks for `x` and waits at `X1` or `X0`. */
const asking: Json[] = [gateway("Gx", { exclusive: { candidates: ["Gx_X1"], default: "Gx_X0" } }, {}, "V"), user("X1", "V"), user("X0", "V"), end("Xa", "none", "V"), end("Xb", "none", "V")];
const asks = "Gx>X0 X1>Xa X0>Xb";
const asksX: Json[] = [flow("Gx_X1", "Gx", "X1", isPresent("x"))];

const w = (): [Json[], Json[]] => writer("W", "x", "W");
const inV = (): [Json[], Json[]] => writer("VW", "x", "V", "V");
/** The way beside on which `U3` throws `Go`. */
const calling: Json[] = [user("U3"), throwing("T3", throws("Go")), end("Ue")];
const calls = "F>U3 U3>T3 T3>Ue";

const interrupted: OccurrenceWitness = {
  name: "a handler beside a boundary that interrupts a later round of its Sub-Process",
  program: modelled([...looping, ...declaring({ boundaries: [boundary("Bs", hears("Go"))] }, [user("A", "P")], [throwing("T", throws("Go"), "V"), end("Ve", "none", "V")]), end("We")],
    `${round} P>D Ps>A A>Pe VU>T T>VW VW>Ve Bs>W W>We`, [w(), inV()], leaves),
  stimuli: [begun, done("A"), done("U2"), done("VU")], refused: race,
};

const completing: OccurrenceWitness = {
  name: "a handler beside the completion of a later round of its Sub-Process",
  program: modelled([...looping, ...declaring({}, [user("A", "P"), catchEvent("K2", hears("Go"), [], "P")], [throwing("T", throws("Go"), "V"), end("Ve", "none", "V")]), ...calling],
    `${round} P>W W>D Ps>A A>K2 K2>Pe VU>T T>VW VW>Ve ${calls}`, [w(), inV()], leaves),
  stimuli: [begun, done("A"), done("U3"), done("A", 2), done("U2"), done("VU")], refused: race,
};

const contesting: OccurrenceWitness = {
  name: "a Conditional in a handler beside a boundary of its Sub-Process on the same name",
  program: modelled([...looping, ...declaring({ boundaries: [boundary("Bs", present("y"))] }, [user("A", "P")], [catchEvent("C", present("y"), [], "V"), ...asking]), end("We"), user("U3"), end("Ye")],
    `${round} P>D Ps>A A>Pe VU>C C>Gx ${asks} Bs>W W>We F>U3 U3>Y Y>Ye`, [w(), writer("Y", "y", "Y")], [...leaves, ...asksX]),
  stimuli: [begun, done("A"), done("U2"), done("VU"), done("U3")], refused: race,
};

const releasing: OccurrenceWitness = {
  name: "a split in a handler beside an Activity held behind its Sub-Process",
  program: modelled([...declaring({}, [user("A", "P")], [gateway("G", "parallel", {}, "V"), end("Va", "none", "V"), end("Vb", "none", "V")]), end("Xe")],
    "F>P P>X X>Xe Ps>A A>Pe VU>G G>VD G>VW VD>Va VW>Vb", [writer("VD", "d", "d", "V"), inV(), writer("X", "x", "X", null, awaitsD)]),
  stimuli: [begun, done("A"), done("U2"), done("VU")], refused: race,
};

const releasingInside: OccurrenceWitness = {
  name: "a split behind a Sub-Process beside an Activity held in its handler",
  program: modelled([...declaring({}, [user("A", "P")], [scope("H", "embedded", {}, awaitsD, "V"), start("Hs", null, [], "H"), end("He", "none", "H"), throwing("T", throws("Go"), "V"), user("VX", "V"), end("Ve", "none", "V")]),
    user("XU"), gateway("G", "parallel"), end("De"), user("K", null, { boundaries: [boundary("Kb", hears("Go"), { interrupting: false })] }), end("Ke"), user("KU"), end("Kz")],
  "F>P P>XU XU>G G>D D>De G>K K>Ke Kb>KU KU>Kz Ps>A A>Pe VU>H Hs>He H>T T>VX VX>Ve", [writer("D", "d", "d")]),
  stimuli: [begun, done("A"), done("U2"), done("VU"), done("XU")], refused: interference,
};

const joining: OccurrenceWitness = {
  name: "a join in a handler beside a join behind its Sub-Process",
  program: modelled([gateway("G", "parallel"), ...declaring({}, [user("A", "P")],
    [gateway("G2", "parallel", {}, "V"), catchEvent("K1", hears("Go"), [], "V"), user("VB", "V"), gateway("J2", "parallel", {}, "V"), ...asking]),
  catchEvent("K2", hears("Go")), gateway("J", "parallel"), end("We"), ...calling],
  `F>G G>P G>K2 P>J K2>J J>W W>We Ps>A A>Pe VU>G2 G2>K1 G2>VB K1>J2 VB>J2 J2>Gx ${asks} ${calls}`, [w()], asksX),
  stimuli: [begun, done("A"), done("U2"), done("VU"), done("VB"), done("U3")], refused: race,
};

const dropsBoth: Json = { ...done("A"), action: { kind: "removeVariables", names: ["d", "x"] } };
const holding: OccurrenceWitness = {
  name: "a Conditional in a handler beside a later round of its Sub-Process, held for the same name",
  program: modelled([...looping, ...declaring(awaitsD, [user("A", "P")], [catchEvent("K1", present("d"), [], "V"), ...asking]), user("U3"), end("Ye")],
    `${round} P>D Ps>I I>A A>Pe VU>K1 K1>Gx ${asks} F>U3 U3>Y Y>Ye`, [writer("I", "x", "I", "P"), writer("Y", "d", "d")], [...leaves, ...asksX]),
  stimuli: [{ ...begun, variables: [{ name: "d", value: { kind: "string", value: "d" } }] }, dropsBoth, done("A"), done("U2"), done("VU"), done("U3")], refused: race,
};

/** `O` holds the throw, so the handler too, and completes after both the handler and the catch it wakes. */
const throwInside: OccurrenceWitness = {
  name: "a handler that wakes a catch of the Scope its throw stands in, before what follows that Scope",
  program: wired({
    ...base(), variables: ["x", "y"],
    elements: [start("S"), scope("O", "embedded"), start("Os", null, [], "O"), gateway("F", "parallel", {}, "O"), user("A", "O", { compensationHandlers: ["H"] }), throwing("Q", compensateAll, "O"), end("Oe", "none", "O"),
      scope("H", "embedded", {}, { incoming: [], outgoing: [], forCompensation: true }, "O"), start("Hs", null, [], "H"), activity("VU", userWork(), {}, "H"), ...writer("Y", "y", "Y", "H")[0], end("He", "none", "H"),
      catchEvent("K", present("y"), [], "O"), end("Ke", "none", "O"), ...w()[0], end("We")],
    flows: [...along("S>O O>W W>We Os>F F>A A>Q Q>Oe Hs>VU VU>Y Y>He F>K K>Ke"), ...writer("Y", "y", "Y", "H")[1], ...w()[1]],
  }),
  stimuli: [begun, done("A"), done("VU")], refused: null,
};

/**
 * The boundary of `P` hears a Signal `V` throws and never stands beside `V`. `closing` is the way behind the writer of `V`:
 * where it completes `V`, the path goes on at the throw, whose use of `P`'s record a removal of `P` still meets.
 */
const nothingWoken = (closing: string, more: Json[]): Json =>
  modelled([...declaring({ boundaries: [boundary("Bs", hears("Go"))] }, [user("A", "P")], [throwing("T", throws("Go"), "V"), end("Ve", "none", "V"), ...more]), user("B"), end("Be"), user("N"), end("Ne")],
    `F>P P>B B>Be Bs>N N>Ne Ps>A A>Pe VU>T T>VW ${closing}`, [inV()]);
const heardByNobody: OccurrenceWitness = {
  name: "a handler whose Signal a boundary of its Sub-Process hears, without a second round",
  program: nothingWoken("VW>VX VX>Ve", [user("VX", "V")]),
  stimuli: [begun, done("A"), done("U2"), done("VU"), done("VX")], refused: null,
};
/** Refused though it has one result. */
const heardByNobodyAndDone: OccurrenceWitness = {
  name: "a handler that completes behind such a Signal",
  program: nothingWoken("VW>Ve", []),
  stimuli: [begun, done("A"), done("U2"), done("VU")], refused: interference, races: false,
};

/**
 * `Go` completes both occurrences of `P`, and each path throws behind `P`, where the records of both lie: one throw finds
 * both, or each its own. `compensation.implicit` refuses the model before the order check is asked, which refuses it as well
 * (`meetsSibling`) and must, once a Sub-Process without a handler may hand its records on: `Account.twin` is the law that holds it to that.
 */
const behindHolder: OccurrenceWitness = {
  name: "a throw behind a Sub-Process that two tokens enter, which finds the records of both",
  program: wired({
    ...base(), variables: [],
    elements: [start("S"), gateway("F", "parallel"), user("U1"), user("U2"), user("U3"), throwing("T", throws("Go")), end("Te"),
      scope("P", "embedded"), start("Ps", null, [], "P"), user("A", "P", { compensationHandlers: ["V"] }), catchEvent("K", hears("Go"), [], "P"), end("Pe", "none", "P"),
      activity("V", userWork(), { incoming: [], outgoing: [], forCompensation: true }, "P"), throwing("Q", compensateAll), end("Qe")],
    flows: along("S>F F>U1 F>U2 F>U3 U1>P U2>P U3>T T>Te Ps>A A>K K>Pe P>Q Q>Qe"),
  }),
  stimuli: [begun, done("U1"), done("U2"), done("A"), done("A", 2), done("U3")], refused: "compensation.implicit",
};

export const handlerPlaceWitnesses: readonly OccurrenceWitness[] =
  [interrupted, completing, contesting, releasing, releasingInside, joining, holding, behindHolder, throwInside, heardByNobody, heardByNobodyAndDone];
