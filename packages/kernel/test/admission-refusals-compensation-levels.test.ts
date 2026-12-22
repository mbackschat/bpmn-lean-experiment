/**
 * Refusal tests of `flow.concurrentWrite` where a Compensation throw begins a handler whose subject's record stands in an
 * Event Sub-Process between the throw and the first ordinary Scope around it. The run takes the records of every level
 * it passes (`feature/compensation.ts` `visibleScopes`), also of an Event Sub-Process that would keep them for its own
 * Compensation Event Sub-Process once it completed (BPMN 2.0.2 §13.5.5): while the throw runs, it has not completed.
 */
import {
  compensationTrigger, end, escalationTrigger, eventSubProcess, flow, gateway, refusalTests, scope, start, throwing, writer,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";
import { chain, compensateAll, parts, userTask } from "./compensation-support.ts";
import type { Part } from "./compensation-support.ts";

const raised = (code: string): Json => ({ escalation: { payload: { code } } });
const caught = (code: string): Json => escalationTrigger({ code });

/** The Event Sub-Process `id` in `parent`, started by the Escalation `code` without interrupting, holding `inside`. */
const started = (id: string, code: string, parent: string | null, envelope: Json, inside: Part): Part => parts({
  elements: [scope(id, eventSubProcess(caught(code), false), {}, { incoming: [], outgoing: [], ...envelope }, parent), start(`${id}S`, caught(code), [], id)], flows: [],
}, inside);

/** The Compensation Event Sub-Process `C` of `parent`, which does nothing. */
const ownHandler = (parent: string): Part => ({
  elements: [scope("C", eventSubProcess(compensationTrigger, true), {}, { forCompensation: true, incoming: [], outgoing: [] }, parent),
    start("CS", compensationTrigger, [], "C"), end("CE", "none", "C")],
  flows: [flow("c0", "CS", "CE")],
});

/** In `parent`, `from` leads to a fork: one branch compensates at `CT`, the other writes `x`. */
const racing = (parent: string, from: string): Part => {
  const [elements, flows] = writer("W", "x", "late", parent);
  return {
    elements: [gateway("G", "parallel", {}, parent), throwing("CT", compensateAll, parent), end("E1", "none", parent), ...elements, end("E2", "none", parent)],
    flows: [flow("r0", from, "G"), flow("r1", "G", "CT"), flow("r2", "CT", "E1"), flow("r3", "G", "W"), flow("r4", "W", "E2"), ...flows],
  };
};

/** `A` in `ES` with its handler `HA`, which writes `name`. */
const subject = (name: string): Part => {
  const [elements, flows] = writer("HA", name, "undone", "ES", { incoming: [], outgoing: [], forCompensation: true });
  return { elements: [userTask("A", "HA", "ES"), ...elements], flows: [flow("a0", "ESS", "A"), ...flows] };
};

const program = (inside: Part, envelope: Json): Json => ({
  ...chain([throwing("X", raised("UNDO")), userTask("Z")], "none", started("ES", "UNDO", null, envelope, inside)) as { [key: string]: Json }, variables: ["x", "y"],
});
const kept: Json = { compensationHandlers: ["C"] };

/** The throw beside its subject, in the Event Sub-Process both lie in. */
const beside = (name: string, envelope: Json, own: Part) => (): Json => program(parts(subject(name), racing("ES", "A"), own), envelope);
/** The throw one Event Sub-Process further in than its subject. */
const further = (name: string) => (): Json => program(parts(subject(name), {
  elements: [throwing("XA", raised("AGAIN"), "ES"), userTask("K", null, "ES"), end("ESE", "none", "ES")],
  flows: [flow("a1", "A", "XA"), flow("a2", "XA", "K"), flow("a3", "K", "ESE")],
}, started("ES2", "AGAIN", "ES", {}, racing("ES2", "ES2S")), ownHandler("ES")), kept);

const race = "flow.concurrentWrite";
refusalTests("compensation levels", [
  { code: race, description: "a handler racing a writer in an Event Sub-Process without a handler of its own",
    mutate: beside("x", {}, parts()) },
  { code: race, description: "the same where the Event Sub-Process has a Compensation Event Sub-Process",
    mutate: beside("x", kept, ownHandler("ES")), control: beside("y", kept, ownHandler("ES")) },
  { code: race, description: "the same where the throw lies in an Event Sub-Process nested in it",
    mutate: further("x"), control: further("y") },
]);
