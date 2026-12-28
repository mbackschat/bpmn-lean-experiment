/** Processes that a Timer starts `count` times, `everyMs` apart from their deployment on, each instance waiting at a User Task. */
import type { JsonValue } from "../../src/port.ts";
import { wireProgram } from "./boundary-sequence.ts";

export const everyMs = 100;

export const nightly = (index: number, count: number): Promise<JsonValue> => wireProgram("message", [], [`<bpmn:userTask id="Work"/>`,
  `<bpmn:sequenceFlow id="In" sourceRef="Start" targetRef="Work"/>`, `<bpmn:sequenceFlow id="Out" sourceRef="Work" targetRef="End"/>`].join(""), null, {
  key: `Nightly${String(index)}`,
  starting: `<bpmn:timerEventDefinition id="StartD"><bpmn:timeCycle>R${String(count)}/PT${String(everyMs / 1_000)}S</bpmn:timeCycle></bpmn:timerEventDefinition>`,
});
