/**
 * Two Processes of one population whose instances a Message and the Signal it causes reach: `receiver` waits for the
 * Message `N` at `First`, throws the Signal `S` and waits for the Message `Q` at `Second`; `listener` waits for `S` at
 * `Heard`, then for the Message `Z` at `Last`. The Message `N` starts an instance of `started`, which goes on as `receiver`
 * does past `First`.
 */
import { wireProgram } from "./boundary-sequence.ts";

const flows = (...nodes: readonly string[]): string => nodes.slice(1).map((target, index) =>
  `<bpmn:sequenceFlow id="F${String(index)}" sourceRef="${nodes[index]!}" targetRef="${target}"/>`).join("");
const event = (element: "intermediateCatchEvent" | "intermediateThrowEvent", id: string, kind: "message" | "signal", name: string): string =>
  `<bpmn:${element} id="${id}"><bpmn:${kind}EventDefinition id="${id}D" ${kind}Ref="${name}"/></bpmn:${element}>`;

export const receiver = await wireProgram("message", ["N", "Q"], [event("intermediateCatchEvent", "First", "message", "N"),
  event("intermediateThrowEvent", "Throw", "signal", "S"), event("intermediateCatchEvent", "Second", "message", "Q"),
  flows("Start", "First", "Throw", "Second", "End")].join(""), "S", { key: "Receiver" });
export const listener = await wireProgram("message", ["Z"], [event("intermediateCatchEvent", "Heard", "signal", "S"),
  event("intermediateCatchEvent", "Last", "message", "Z"), flows("Start", "Heard", "Last", "End")].join(""), "S", { key: "Listener" });
export const started = await wireProgram("message", ["N", "Q"], [event("intermediateThrowEvent", "Throw", "signal", "S"),
  event("intermediateCatchEvent", "Second", "message", "Q"), flows("Start", "Throw", "Second", "End")].join(""), "S",
{ key: "Started", starting: `<bpmn:messageEventDefinition id="StartD" messageRef="N"/>` });

/** Waits for the Messages `N` at `First` and `Q` at `Second` side by side, then for one more behind each. */
export const forked = await wireProgram("message", ["N", "Q", "N2", "Q2"], [`<bpmn:parallelGateway id="Fork"/><bpmn:endEvent id="End2"/>`,
  event("intermediateCatchEvent", "First", "message", "N"), event("intermediateCatchEvent", "Second", "message", "Q"),
  event("intermediateCatchEvent", "AfterFirst", "message", "N2"), event("intermediateCatchEvent", "AfterSecond", "message", "Q2"),
  flows("Start", "Fork", "First", "AfterFirst", "End"),
  ...[["Fork", "Second"], ["Second", "AfterSecond"], ["AfterSecond", "End2"]].map(([source, target], index) =>
    `<bpmn:sequenceFlow id="G${String(index)}" sourceRef="${source}" targetRef="${target}"/>`)].join(""), null, { key: "Forked" });

/** A Process that the Message `N` or a Timer starts, that throws `S` and then stands at a User Task, so that no address is due. */
export const quiet = (by: "message" | "timer") => wireProgram("message", ["N"],
  [event("intermediateThrowEvent", "Throw", "signal", "S"), `<bpmn:userTask id="U"/>`, flows("Start", "Throw", "U", "End")].join(""), "S",
  { key: "Quiet", starting: by === "message" ? `<bpmn:messageEventDefinition id="StartD" messageRef="N"/>`
    : `<bpmn:timerEventDefinition id="StartD"><bpmn:timeDuration>PT1S</bpmn:timeDuration></bpmn:timerEventDefinition>` });
