/** Process models with Service Tasks whose effects a test's handler answers. */
import type { JsonValue } from "../../src/port.ts";
import { wireProgram } from "./boundary-sequence.ts";

export const user = (id: string): string => `<bpmn:userTask id="${id}"/>`;
export const service = (id: string): string =>
  `<bpmn:serviceTask id="${id}" implementation="urn:bpmn-lean:effect:probe-v1" camunda:delegateExpression="\${bpmnLeanEffectHandler}"/>`;
/** A Service Task with three runs at most, each due `period` after the one before it failed. */
export const retried = (id: string, period: string): string => service(id).replace("/>", ` camunda:asyncBefore="true"><bpmn:extensionElements>
  <camunda:failedJobRetryTimeCycle>R3/${period}</camunda:failedJobRetryTimeCycle></bpmn:extensionElements></bpmn:serviceTask>`);
const marked = (element: string, mark: "asyncBefore" | "asyncAfter"): string => element.replace(/^<bpmn:\w+/u, (tag) => `${tag} camunda:${mark}="true"`);
/** `element`, which begins in a job. */
export const asyncBefore = (element: string): string => marked(element, "asyncBefore");
/** `element`, which leaves by a job. */
export const asyncAfter = (element: string): string => marked(element, "asyncAfter");
/** The User Task `id` in `count` parallel instances, each of which begins (`asyncBefore`) or is counted (`asyncAfter`) in a job of its own. */
export const instances = (id: string, count: number, mark: "asyncBefore" | "asyncAfter"): string =>
  `<bpmn:userTask id="${id}"><bpmn:multiInstanceLoopCharacteristics camunda:${mark}="true"><bpmn:loopCardinality>${String(count)}</bpmn:loopCardinality></bpmn:multiInstanceLoopCharacteristics></bpmn:userTask>`;
/**
 * The Exclusive Gateway `Check` in a job whose run fails until the variable `ready` is true, since no flow's condition holds,
 * each next run due as `cycle` states, or at once without one. `condition` states the same in a language its profile reads.
 */
export const failingJob = (cycle: string | null, condition = "<bpmn:conditionExpression>${ready}</bpmn:conditionExpression>"): string => {
  const extension = cycle === null ? "" : `<bpmn:extensionElements><camunda:failedJobRetryTimeCycle>${cycle}</camunda:failedJobRetryTimeCycle></bpmn:extensionElements>`;
  const flow = (id: string, target: string): string => `<bpmn:sequenceFlow id="${id}" sourceRef="Check" targetRef="${target}">${condition}</bpmn:sequenceFlow>`;
  return `${asyncBefore(`<bpmn:exclusiveGateway id="Check">${extension}</bpmn:exclusiveGateway>`)}<bpmn:endEvent id="Other"/>${flow("N1", "End")}${flow("N2", "Other")}`;
};
/** `failingJob`'s condition in the project's own language, which the standards profile reads. */
export const readyPresent = `<bpmn:conditionExpression xmlns:xsi="http://www.w3.org/2001/XMLSchema-instance" xsi:type="bpmn:tFormalExpression"
  language="urn:bpmn-lean:expression:simple-boolean:v1">isPresent(ready)</bpmn:conditionExpression>`;
export const timer = (duration: string): string =>
  `<bpmn:timerEventDefinition><bpmn:timeDuration>${duration}</bpmn:timeDuration></bpmn:timerEventDefinition>`;
export const flows = (...pairs: readonly (readonly [string, string])[]): string =>
  pairs.map(([from, to], index) => `<bpmn:sequenceFlow id="F${String(index)}" sourceRef="${from}" targetRef="${to}"/>`).join("");
export const model = (...parts: readonly string[]): Promise<JsonValue> => wireProgram("message", [], parts.join(""));

/**
 * The Service Task `Slow`, whose failed run is due again after `period`, beside the User Tasks `U` and `V` with the
 * Service Task `Quick` between them; `deadline` bounds `Slow` with an interrupting Timer.
 */
export function retryBeside(period: string, deadline: string | null = null): Promise<JsonValue> {
  const late: readonly (readonly [string, string])[] = deadline === null ? [] : [["Late", "Given"]];
  return model(`<bpmn:parallelGateway id="Split"/><bpmn:parallelGateway id="Join"/>`, user("U"), user("V"), service("Quick"), retried("Slow", period),
    deadline === null ? "" : `<bpmn:boundaryEvent id="Late" attachedToRef="Slow">${timer(deadline)}</bpmn:boundaryEvent><bpmn:endEvent id="Given"/>`,
    flows(["Start", "Split"], ["Split", "Slow"], ["Split", "U"], ["U", "Quick"], ["Quick", "V"], ["V", "Join"], ["Slow", "Join"], ["Join", "End"], ...late));
}
