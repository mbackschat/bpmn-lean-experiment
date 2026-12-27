/** Process models with Service Tasks whose effects a test's handler answers. */
import type { JsonValue } from "../../src/port.ts";
import { wireProgram } from "./boundary-sequence.ts";

export const user = (id: string): string => `<bpmn:userTask id="${id}"/>`;
export const service = (id: string): string =>
  `<bpmn:serviceTask id="${id}" implementation="urn:bpmn-lean:effect:probe-v1" camunda:delegateExpression="\${bpmnLeanEffectHandler}"/>`;
/** A Service Task with three runs at most, each due `period` after the one before it failed. */
const retried = (id: string, period: string): string => service(id).replace("/>", ` camunda:asyncBefore="true"><bpmn:extensionElements>
  <camunda:failedJobRetryTimeCycle>R3/${period}</camunda:failedJobRetryTimeCycle></bpmn:extensionElements></bpmn:serviceTask>`);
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
