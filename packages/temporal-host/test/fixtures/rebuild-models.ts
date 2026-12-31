/**
 * The instances of the measurement of many rebuilds at once. `loops` Timers that do nothing else fill a Run with small steps, as
 * in the measurement of a full Run (31 December 2026), until the User Task `Stop` is completed with `quiet`: then each loop ends
 * at the User Task `Rest`, so that a rebuilt instance does nothing by itself and leaves the Worker to the others. The Service
 * Task `Hold`, whose handler does not answer, keeps the instance in its Run.
 */
import type { JsonValue } from "../../src/port.ts";
import { completeTask } from "./capacity-journey.ts";
import { flows, model, service, timer, user } from "./service-tasks.ts";

const loops = 40;
const interval = "PT0.01S";
const boolean = (value: boolean): JsonValue => ({ kind: "boolean", value });
const wait = (id: string): string => `<bpmn:intermediateCatchEvent id="${id}">${timer(interval)}</bpmn:intermediateCatchEvent>`;

export const quietVariables: readonly JsonValue[] = [{ name: "quiet", value: boolean(false) }];
export const quiet = completeTask("quiet", "Stop", 1, [{ name: "quiet", value: boolean(true) }]);

/** Small steps beside `groups` times `perGroup` open User Tasks, which make the state larger and no step. */
export function smallStepsBeside(groups: number, perGroup: number): Promise<JsonValue> {
  const all = Array.from({ length: loops }, (_, index) => String(index));
  const approvals = Array.from({ length: groups }, (_, index) => String(index));
  return model(`<bpmn:parallelGateway id="Split"/>`, service("Hold"), user("Stop"), user("Rest"), `<bpmn:endEvent id="Stopped"/><bpmn:endEvent id="Rested"/>`,
    ...all.map((n) => `<bpmn:exclusiveGateway id="Again${n}" default="On${n}"/>${wait(`Wait${n}`)}
      <bpmn:sequenceFlow id="On${n}" sourceRef="Again${n}" targetRef="Wait${n}"/>
      <bpmn:sequenceFlow id="Off${n}" sourceRef="Again${n}" targetRef="Rest"><bpmn:conditionExpression>\${quiet}</bpmn:conditionExpression></bpmn:sequenceFlow>`),
    // Each group begins with a Timer of its own, since one step may publish no more than some 80 tasks.
    ...approvals.map((n) => `${wait(`Later${n}`)}<bpmn:userTask id="Approve${n}"><bpmn:multiInstanceLoopCharacteristics><bpmn:loopCardinality>${String(perGroup)}</bpmn:loopCardinality></bpmn:multiInstanceLoopCharacteristics></bpmn:userTask><bpmn:endEvent id="Approved${n}"/>`),
    flows(["Start", "Split"], ["Split", "Hold"], ["Hold", "End"], ["Split", "Stop"], ["Stop", "Stopped"], ["Rest", "Rested"],
      ...all.flatMap((n) => [["Split", `Again${n}`], [`Wait${n}`, `Again${n}`]] as const),
      ...approvals.flatMap((n) => [["Split", `Later${n}`], [`Later${n}`, `Approve${n}`], [`Approve${n}`, `Approved${n}`]] as const)));
}

/** An instance as short as a start can make it; `U` takes the one command that a warm instance gets. */
export const shortInstance = (): Promise<JsonValue> => model(user("U"), flows(["Start", "U"], ["U", "End"]));
export const shortCommand = completeTask("done", "U", 1);
