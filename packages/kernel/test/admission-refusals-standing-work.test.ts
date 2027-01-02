/**
 * Refusal tests of `flow.concurrentInterference` for work that stood before the closure: under
 * `BranchSchedule.orderInvariant` two units of one closure conflict over an open subscription or a compensation record
 * when one ends it and the other opens, uses or ends it, or one opens it and the other uses it (`contends` in
 * `admission/flow/concurrency.ts`). The first of the two units finds it and the second does not, and BPMN orders neither
 * (§13.3.1, §13.5.5). Two uses that leave it standing are no conflict, as each control shows.
 */
import {
  activity, boundary, catchEvent, compensationTrigger, end, eventBased, eventSubProcess, flow, gateway, loop, model, qName, refusalTests, scope,
  signal, signalThrow, start, throwing, userWork, writer,
} from "./admission-refusal-support.ts";
import { whenPresent } from "./a5-pairing-witnesses.ts";
import type { Json, Row } from "./admission-refusal-support.ts";

const compensateAll: Json = { compensation: { payload: { activity: null, waitForCompletion: true } } };
const compensable = (id: string): Json => ({ compensationHandlers: [`${id}H`], boundaries: [boundary(`${id}B`, compensationTrigger, { interrupting: false })] });
/** The Signal trigger or throw `value` naming the Signal `name` instead of `Sig`. */
const to = (name: string, value: Json): Json => {
  const { payload } = value.signal as { payload: Json };
  return { signal: { payload: { ...payload, signalRef: qName(name) } } };
};
const hears = (name: string): Json => to(name, signal());
const throws = (name: string): Json => to(name, signalThrow);

const user = (id: string, parent: string | null = null, env: Json = {}): Json => activity(id, userWork(), env, parent);
const ends = (parent: string | null, ...ids: string[]): Json[] => ids.map((id) => end(id, "none", parent));

const isPresent = (name: string): Json => ({ simpleBoolean: { body: { isPresent: { name } } } });

/** `"A>B"` pairs as Sequence Flows, a third part naming the variable whose presence the flow asks for. */
const along = (pairs: string): Json[] => pairs.split(" ").map((pair) => {
  const [source, target, present] = pair.split(">") as [string, string, string?];
  return flow(`${source}_${target}`, source, target, present === undefined ? null : isPresent(present));
});

/**
 * `S` forks into `U`, which forks again into the throws `T1` of `first` and `T2` of `second`, each before a User Task,
 * and into `beside`, the branch `K` begins, whose work stands while `U` waits.
 */
const throwsBeside = (first: Json, second: Json, beside: Json[], flows: string, ...inner: Json[][]) => model(
  [start("S"), gateway("F", "parallel"), user("U"), gateway("G", "parallel"), throwing("T1", first), throwing("T2", second), user("V1"), user("V2"),
    ...ends(null, "E1", "E2"), ...beside],
  [...along(`S>F F>U F>K U>G G>T1 G>T2 T1>V1 T2>V2 V1>E1 V2>E2 ${flows}`), ...inner.flat()]);

/** `S → A → U`, then the Compensation throw `T1` and, beside it, `T2` throwing `second`, over the one record `A` left. */
const oneRecord = (second: Json | string) => model(
  [start("S"), user("A", null, compensable("A")), activity("AH", userWork(), { forCompensation: true }), user("U"), gateway("G", "parallel"),
    throwing("T1", compensateAll), throwing("T2", second), user("V1"), user("V2"), ...ends(null, "E1", "E2")],
  along("S>A A>U U>G G>T1 G>T2 T1>V1 T2>V2 V1>E1 V2>E2"));

/** The Event-Based Gateway `K` waiting for two Signals, or, unless `gated`, a fork into two separate catches. */
const twoCatches = (gated: boolean) => throwsBeside(throws("One"), throws("Two"),
  [gateway("K", gated ? eventBased() : "parallel"), catchEvent("C1", hears("One")), catchEvent("C2", hears("Two")), user("W1"), user("W2"), ...ends(null, "E3", "E4")],
  "K>C1 K>C2 C1>W1 C2>W2 W1>E3 W2>E4");

/** The User Task `K` carrying a boundary on each thrown Signal, each interrupting or not. */
const twoBoundaries = (first: boolean, second: boolean) => throwsBeside(throws("One"), throws("Two"),
  [user("K", null, { boundaries: [boundary("B1", hears("One"), { interrupting: first }), boundary("B2", hears("Two"), { interrupting: second })] }),
    user("W1"), user("W2"), ...ends(null, "E3", "E4", "E5")],
  "K>E3 B1>W1 B2>W2 W1>E4 W2>E5");

/** Both throws name one Signal, which the catch `K` or the non-interrupting boundary of the User Task `K` hears. */
const oneSignalTwice = (caught: boolean) => throwsBeside(throws("One"), throws("One"),
  [caught ? catchEvent("K", hears("One")) : user("K", null, { boundaries: [boundary("B1", hears("One"), { interrupting: false })] }), user("W1"), ...ends(null, "E3", "E4")],
  "K>E3 B1>W1 W1>E4");

/**
 * The Sub-Process `K` waiting for the Signal `awaited` alone, with a non-interrupting boundary on `Two`, so that the
 * throw of `One` ends it through its own completion where it waits for that.
 */
const boundaryOfEnding = (awaited: string) => throwsBeside(throws("One"), throws("Two"),
  [scope("K", "embedded", {}, { boundaries: [boundary("B2", hears("Two"), { interrupting: false })] }), start("KS", null, [], "K"),
    catchEvent("KC", hears(awaited), [], "K"), end("KE", "none", "K"), user("W2"), ...ends(null, "E3", "E4")],
  "KS>KC KC>KE K>E3 B2>W2 W2>E4");

/**
 * The parallel loop `M`, whose instance with a `late` value runs `K → V` and any other `U → T → ME1`, `T` throwing the
 * Signal `K` hears: completing `U` wakes the sibling and, where `T`'s instance satisfies the completion condition, ends it.
 */
const earlyLoop = (over: Json, env: Json = {}) => model(
  [start("S"), scope("M", "embedded", {}, { multiInstance: loop({ outputDataItem: null, completionCondition: isPresent("done"), ...over }), ...env }),
    start("MS", null, [], "M"), gateway("X", { exclusive: { candidates: ["X_K"], default: "X_U" } }, {}, "M"), user("U", "M"), throwing("T", signalThrow, "M"),
    catchEvent("K", signal(), [], "M"), user("V", "M"), ...ends("M", "ME1", "ME2"), user("W"), end("E")],
  along("S>M MS>X X>U X>K>late U>T T>ME1 K>V V>ME2 M>W W>E"));

/**
 * One throw `T` ends the standing Sub-Process `K`, whose continuation writes `outcome`, beside a branch `R` that writes
 * `name`: the resumption completes a Sub-Process that neither unit began.
 */
const endingBeside = (name: string) => {
  const [after, afterFlows] = writer("W", "outcome", "ended");
  const [beside, besideFlows] = writer("R", name, "branch");
  return model([start("S"), gateway("F", "parallel"), user("U"), gateway("G", "parallel"), throwing("T", signalThrow), ...beside,
    scope("K", "embedded"), start("KS", null, [], "K"), catchEvent("KC", signal(), [], "K"), end("KE", "none", "K"), ...after, ...ends(null, "E1", "E2", "E3")],
  [...along("S>F F>U F>K U>G G>T G>R T>E1 R>E2 KS>KC KC>KE K>W W>E3"), ...afterFlows, ...besideFlows]);
};

/** A throw beside a write of `flag`, over an Event-Based Gateway waiting for the Signal or the Condition, or two catches. */
const signalOrCondition = (gated: boolean) => {
  const [written, writtenFlows] = writer("W", "flag", "set");
  return model([start("S"), gateway("F", "parallel"), user("U"), gateway("G", "parallel"), throwing("T", signalThrow), ...written,
    gateway("K", gated ? eventBased() : "parallel"), catchEvent("C1", signal()), catchEvent("C2", whenPresent("flag")), user("W1"), user("W2"),
    ...ends(null, "E1", "E2", "E3", "E4")],
  [...along("S>F F>U F>K U>G G>T G>W T>E1 W>E2 K>C1 K>C2 C1>W1 C2>W2 W1>E3 W2>E4"), ...writtenFlows]);
};

/**
 * A Compensation throw beside a Signal throw that ends the standing Sub-Process `K`, whose completion then leaves its own
 * record when `K` is compensable (BPMN 2.0.2 §13.5.5).
 */
const recordLeft = (kept: boolean) => throwsBeside(compensateAll, signalThrow,
  [scope("K", "embedded", {}, kept ? compensable("K") : {}), start("KS", null, [], "K"), catchEvent("KC", signal(), [], "K"), end("KE", "none", "K"),
    ...(kept ? [activity("KH", userWork(), { forCompensation: true })] : []), end("E3")],
  "KS>KC KC>KE K>E3");

/**
 * In the Sub-Process `K` stands `R`, which holds the record of `A` and hands it up to `K` once the Signal `One` ends it;
 * `Two` starts `K`'s Event Sub-Process `H`, which compensates the records of `K` when `compensates` (BPMN 2.0.2 §13.5.5).
 */
const recordHandedUp = (compensates: boolean) => throwsBeside(throws("One"), throws("Two"),
  [scope("K", "embedded"), start("KS", null, [], "K"), scope("R", "embedded", {}, {}, "K"), start("RS", null, [], "R"), user("A", "R", compensable("A")),
    activity("AH", userWork(), { forCompensation: true }, "R"), catchEvent("RC", hears("One"), [], "R"), end("RE", "none", "R"), user("Z", "K"), end("KE", "none", "K"),
    scope("H", eventSubProcess(hears("Two"), false), {}, {}, "K"), start("HS", hears("Two"), [], "H"), throwing("HT", compensates ? compensateAll : "none", "H"),
    end("HE", "none", "H"), end("E3")],
  "KS>R RS>A A>RC RC>RE R>Z Z>KE HS>HT HT>HE K>E3");

/** Two tokens wait at the one catch `K`; each then chooses its way by `flag` and, when `writes`, writes it on one. */
const openTwice = (writes: boolean) => {
  const [written, writtenFlows] = writes ? writer("W", "flag", "set") : [[user("W")], []];
  return model([start("S"), gateway("F", "parallel"), user("U"), throwing("T", signalThrow), user("A1"), user("A2"),
    gateway("J", { exclusive: { candidates: [], default: "J_K" } }), catchEvent("K", signal()), gateway("X", { exclusive: { candidates: ["X_V"], default: "X_W" } }),
    user("V"), ...written, ...ends(null, "E1", "E2", "E3")],
  [...along("S>F F>U F>A1 F>A2 U>T T>E1 A1>J A2>J J>K K>X X>V>flag X>W V>E2 W>E3"), ...writtenFlows]);
};

/**
 * The Sub-Process `P` keeps the record of `A` for its Event Sub-Process handler `H`, which forks into the Compensation
 * throw `T1` and `T2` throwing `second`; `X` compensates `P` (BPMN 2.0.2 §13.5.5).
 */
const keptRecord = (second: Json | string) => model(
  [start("S"), scope("P", "embedded", {}, { compensationHandlers: ["H"] }), start("PS", null, [], "P"), user("A", "P", compensable("A")),
    activity("AH", userWork(), { forCompensation: true }, "P"), end("PE", "none", "P"),
    scope("H", eventSubProcess(compensationTrigger, true), {}, { forCompensation: true }, "P"), start("HS", compensationTrigger, [], "H"), gateway("G", "parallel", {}, "H"),
    throwing("T1", compensateAll, "H"), throwing("T2", second, "H"), user("V1", "H"), user("V2", "H"), ...ends("H", "HE1", "HE2"),
    user("U"), throwing("X", compensateAll), end("E")],
  along("S>P PS>A A>PE P>U U>X X>E HS>G G>T1 G>T2 T1>V1 T2>V2 V1>HE1 V2>HE2"));

/**
 * The instances of the parallel loop `M` each wait at two catches: `C1` of `One`, whose path throws `thrown`, and `C2` of
 * `Two`, which the broadcast of `One` leaves standing, so that the throws of two instances meet there.
 */
const twoBatches = (thrown: string) => model(
  [start("S"), scope("M", "embedded", {}, { multiInstance: loop({ outputDataItem: null }) }), start("MS", null, [], "M"), gateway("G", "parallel", {}, "M"),
    catchEvent("C1", hears("One"), [], "M"), throwing("T", throws(thrown), "M"), catchEvent("C2", hears("Two"), [], "M"), ...ends("M", "ME1", "ME2"), end("E")],
  along("S>M MS>G G>C1 G>C2 C1>T T>ME1 C2>ME2 M>E"));

/**
 * `S` forks into `A` and `B`, each catching `Sig` at `CA` and `CB` and then throwing it at `TA` and `TB`, beside a third
 * catch `CT` of it. Before: `CT` stands behind the join of two more branches, so the broadcast that resumes `CA` and `CB`
 * takes it too and neither throw finds it. After: `CT` follows a third resumed catch `CC`, so it opens beside the throws,
 * and whether one finds it depends on the order. `dead` adds a loop no token reaches, whose flow into `A` spoils the search
 * for the block the two branches form.
 */
const thirdCatch = (opens: "before" | "after", dead = false) => model(
  [start("S"), throwing("A", "none"), throwing("B", "none"), catchEvent("CA", signal()), catchEvent("CB", signal()), throwing("TA", signalThrow), throwing("TB", signalThrow),
    end("E"), catchEvent("CT", signal()), ...(opens === "before" ? [gateway("J", "parallel")] : [catchEvent("CC", signal())]),
    ...(dead ? [gateway("D", { exclusive: { candidates: ["D_D"], default: "D_A" } })] : [])],
  along(`S>A S>B A>CA B>CB CA>TA CB>TB TA>E TB>E ${opens === "before" ? "A>J B>J J>CT" : "S>CC CC>CT"} CT>E${dead ? " D>D>flag D>A" : ""}`));

const interference = "flow.concurrentInterference";
const rows: readonly Row[] = [
  { code: interference, description: "two Compensation throws over one standing record", mutate: oneRecord(compensateAll), control: oneRecord("none") },
  { code: interference, description: "two Compensation throws over the record a handler's subject kept", mutate: keptRecord(compensateAll), control: keptRecord("none") },
  { code: interference, description: "two Signal throws at the arms of one waiting Event-Based Gateway", mutate: twoCatches(true), control: twoCatches(false) },
  { code: interference, description: "two Signal throws at two interrupting boundaries of one Activity", mutate: twoBoundaries(true, true), control: twoBoundaries(false, false) },
  { code: interference, description: "two Signal throws at an interrupting and a non-interrupting boundary of one Activity", mutate: twoBoundaries(true, false) },
  { code: interference, description: "two throws of one Signal at one waiting catch", mutate: oneSignalTwice(true), control: oneSignalTwice(false) },
  { code: interference, description: "a Signal that ends a Sub-Process beside one its boundary hears", mutate: boundaryOfEnding("One"), control: boundaryOfEnding("Three") },
  { code: interference, description: "a throw that wakes a sibling of the loop instance it lets complete early", mutate: earlyLoop({}), control: earlyLoop({ completionCondition: null }) },
  { code: interference, description: "the same where the loop's Activity, not its instances, is marked asyncAfter", mutate: earlyLoop({}, { asyncAfter: true }), control: earlyLoop({ asyncAfter: true }) },
  { code: "flow.concurrentWrite", description: "a Signal ends a standing Sub-Process whose continuation writes what a branch writes", mutate: endingBeside("outcome"), control: endingBeside("other") },
  { code: interference, description: "a Signal throw and a write at the arms of one waiting Event-Based Gateway", mutate: signalOrCondition(true), control: signalOrCondition(false) },
  { code: interference, description: "a Compensation throw beside the end of a standing compensable Sub-Process", mutate: recordLeft(true), control: recordLeft(false) },
  { code: interference, description: "a Compensation throw beside the end of a standing Sub-Process that hands a record up", mutate: recordHandedUp(true), control: recordHandedUp(false) },
  { code: "flow.concurrentWrite", description: "two tokens at one catch, one reading what the other writes", mutate: openTwice(true), control: openTwice(false) },
  { code: interference, description: "two throws of the Signal that woke them beside a catch of it opened since", mutate: thirdCatch("after"), control: thirdCatch("before") },
  { code: interference, description: "the same with a loop no token reaches", mutate: thirdCatch("after", true), control: thirdCatch("before", true) },
  { code: "multiInstance.concurrentInstances", description: "one Signal's batch of loop instances throwing the Signal of another", mutate: twoBatches("Two"), control: twoBatches("Three") },
];
refusalTests("standing work", rows);
