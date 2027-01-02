/**
 * Models in which an Error is raised below a catcher the run does not offer it: outside the compensation handler it is
 * raised in, whose context no raise leaves, or in the Scope whose interrupting Event Sub-Process it is raised in. The
 * instance then fails, and a path the same input woke beside the raise ran or did not. Each control has a catcher the run
 * offers, so that the raise ends its Scope alone. `admission-sure-catchers.test.ts` holds the refusals, and
 * `packages/differential/test/schedule-oracle-catchers.test.ts` that each refused model races.
 */
import {
  activity, base, boundary, cancelTrigger, catchEvent, compensationTrigger, end, errorTrigger, eventSubProcess, gateway, hears,
  scope, serviceWork, start, throwing, throws, wired, writer,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";
import { along, begun, callOf, done, modelOf, processOf, user, type OccurrenceWitness } from "./occurrence-race-witnesses.ts";

const interference = "flow.concurrentInterference";
const errorE: Json = { error: { payload: { code: "E", message: null } } };
const compensateAll: Json = { compensation: { payload: { activity: null, waitForCompletion: true } } };
const forCompensation: Json = { incoming: [], outgoing: [], forCompensation: true };
const takesE = (code: string | null = "E"): Json => ({ boundaries: [boundary("Eb", errorTrigger({ code }))] });
const compensated = (handler: string): Json => ({ compensationHandlers: [handler], boundaries: [boundary("Ab", compensationTrigger, { interrupting: false })] });

const [written, writerFlows] = writer("W", "x", "W");
/** The path beside, which `Go` wakes and which writes `x`. */
const beside: Json[] = [catchEvent("K", hears("Go")), ...written, end("We")];

type Options = Readonly<{ shipped?: boolean; processes?: Json[] }>;
/** `S` forks into what `pairs` says and the path beside, under the options `bpmn-2.0.2` ships or those that end Scopes the BPMN way. */
const forked = (elements: Json[], pairs: string, { shipped = false, processes = [] }: Options = {}): Json => {
  const all = [start("S"), gateway("F", "parallel"), ...elements, ...beside];
  const flows = [...along(`S>F F>K K>W W>We ${pairs}`), ...writerFlows];
  return shipped ? wired({ ...base(), elements: all, flows, variables: ["x"], processes }) : modelOf(all, flows, ["x"], processes);
};

/** `HU` stands first, so that its completion throws `Go` and raises the Error in one input. */
const raisingAt = (id: string, parent: string | null): Json[] => [user(`${id}U`, parent), throwing(`${id}T`, throws("Go"), parent), end(`${id}X`, errorE, parent)];
const raising = (id: string): Json[] => raisingAt(id, id);
const raisingFlows = (id: string): string => `${id}S>${id}U ${id}U>${id}T ${id}T>${id}X`;

const onE = errorTrigger({ code: "E" });
/** The Event Sub-Process of `parent` that takes the Error. */
const taking = (parent: string): Json[] => [scope("X", eventSubProcess(onE, true), {}, {}, parent), start("XS", onE, [], "X"), end("XE", "none", "X")];

/** `P` holds `A` with its handler `H`, which a throw in `P` compensates; `handler` is `H` with what it holds. */
const undone = (env: Json, handler: Json[]): Json[] => [
  scope("P", "embedded", {}, env), end("Pz"), end("Ez"), start("Ps", null, [], "P"), user("A", "P", compensated("H")), throwing("Q", compensateAll, "P"), end("Pe", "none", "P"),
  ...handler,
];
const undoneFlows = "F>P P>Pz Eb>Ez Ps>A A>Q Q>Pe";
const handlerScope: Json[] = [scope("H", "embedded", {}, forCompensation, "P"), start("HS", null, [], "H")];

const inHandler: OccurrenceWitness = {
  name: "an Error in a handler Sub-Process, below the boundary of the Scope that declares it",
  program: forked(undone(takesE(), [...handlerScope, ...raising("H")]), `${undoneFlows} ${raisingFlows("H")}`, { shipped: true }),
  stimuli: [begun, done("A"), done("HU")], refused: interference,
};

const caughtByHandler: OccurrenceWitness = {
  name: "an Error in a handler Sub-Process with an Error Event Sub-Process of its own",
  program: forked(undone(takesE(), [...handlerScope, ...raising("H"), ...taking("H")]), `${undoneFlows} ${raisingFlows("H")} XS>XE`),
  stimuli: [begun, done("A"), done("HU")], refused: null,
};

const called = processOf("D", [start("DS"), ...raisingAt("D", null)], raisingFlows("D"));
const inCallHandler: OccurrenceWitness = {
  name: "an Error a Call Activity lets out as a handler, below the boundary of the Scope that declares it",
  program: forked([...undone(takesE(), [callOf("H", "D", forCompensation, "P")]), ...called.elements], `${undoneFlows} ${called.flows}`, { processes: [called.process] }),
  stimuli: [begun, done("A"), { ...done("DU"), occurrence: { processInstanceId: "call:1:I:1:H:1", elementId: "DU", activation: 1 } }], refused: interference,
};

const undoingScope: OccurrenceWitness = {
  name: "an Error in a Compensation Event Sub-Process, below the boundary of its own Sub-Process, which has completed",
  program: forked([
    scope("P", "embedded", {}, { compensationHandlers: ["V"], ...takesE() }), end("Ez"), start("Ps", null, [], "P"), user("A", "P"), end("Pe", "none", "P"),
    scope("V", eventSubProcess(compensationTrigger, true), {}, {}, "P"), start("VS", compensationTrigger, [], "V"), ...raising("V"), throwing("Q", compensateAll), end("Z"),
  ], `F>P Ps>A A>Pe P>Q Q>Z Eb>Ez ${raisingFlows("V")}`, { shipped: true }),
  stimuli: [begun, done("A"), done("VU")], refused: interference,
};

const inCancel: OccurrenceWitness = {
  name: "an Error in a handler a Cancel runs, below the boundary of the Transaction",
  program: forked([
    scope("P", { transaction: { payload: { method: "compensate" } } }, {}, { boundaries: [boundary("Cb", cancelTrigger), boundary("Eb", errorTrigger({ code: "E" }))] }),
    end("Pz"), end("Cz"), end("Ez"), start("Ps", null, [], "P"), user("A", "P", compensated("H")), end("Q", "cancel", "P"), ...handlerScope, ...raising("H"),
  ], `F>P P>Pz Cb>Cz Eb>Ez Ps>A A>Q ${raisingFlows("H")}`),
  stimuli: [begun, done("A"), done("HU")], refused: interference,
};

/** `P` with the Event Sub-Processes `handlers`; its own path is `A`, then the End `last`. */
const guarded = (handlers: Json[], last: Json | string = "none"): Json[] => [
  scope("P", "embedded"), end("Pz"), start("Ps", null, [], "P"), user("A", "P"), end("Pe", last, "P"), ...handlers,
];
const inEvent = (trigger: Json, interrupting: boolean): Json[] =>
  [scope("V", eventSubProcess(trigger, interrupting), {}, {}, "P"), start("VS", trigger, [], "V"), ...raising("V")];

const again: OccurrenceWitness = {
  name: "an Error raised again in the Error Event Sub-Process that caught it",
  program: forked(guarded(inEvent(onE, true), errorE), `F>P P>Pz Ps>A A>Pe ${raisingFlows("V")}`),
  stimuli: [begun, done("A"), done("VU")], refused: interference,
};

/** The Error Event Sub-Process `X` stands beside the one on a Signal, `V`, in which the Error is raised. */
const beneathSibling = (interrupting: boolean): OccurrenceWitness => ({
  name: `an Error in an Event Sub-Process that ${interrupting ? "interrupts" : "does not interrupt"} its Scope, beside one that catches the Error`,
  program: forked([...guarded([...inEvent(hears("Now"), interrupting), ...taking("P")]), user("U"), throwing("N", throws("Now")), end("Ne")],
    `F>P P>Pz Ps>A A>Pe XS>XE F>U U>N N>Ne ${raisingFlows("V")}`),
  stimuli: [begun, done("U"), done("VU")], refused: interrupting ? interference : null,
});

/** The handler `H` holds the Service Task `HA`, whose result may be an Error. */
const byResult: OccurrenceWitness = {
  name: "the Error of a Service Task's result in a handler, below a boundary that takes any",
  program: forked(undone(takesE(null), [...handlerScope, activity("HA", serviceWork("urn:p", "urn:o", null, true), {}, "H"), throwing("HT", throws("Go"), "H"), end("HX", "none", "H")]),
    `${undoneFlows} HS>HA HA>HT HT>HX`),
  stimuli: [begun, done("A"), { kind: "effectResult", commandId: "r", occurrence: { processInstanceId: "I", elementId: "HA", activation: 1 }, outcome: { kind: "businessFailure", code: "E", outputs: [] } }],
  refused: null,
};

const plainly = (name: string, code: string | null, refused: string | null): OccurrenceWitness => ({
  name,
  program: forked([scope("P", "embedded", {}, takesE(code)), end("Pz"), end("Ez"), start("PS", null, [], "P"), ...raising("P")], `F>P P>Pz Eb>Ez ${raisingFlows("P")}`, { shipped: true }),
  stimuli: [begun, done("PU")], refused,
});

export const sureCatcherWitnesses: readonly OccurrenceWitness[] = [
  inHandler, caughtByHandler, inCallHandler, undoingScope, inCancel, again, beneathSibling(true), beneathSibling(false), byResult,
  plainly("an Error below a boundary that takes every one", null, null), plainly("an Error below a boundary of another code", "F", interference),
];
