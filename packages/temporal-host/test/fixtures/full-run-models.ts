/**
 * Three instances that fill one Run of theirs by themselves, for the measurement of a full Run's replay. The Service Task
 * `Hold`, whose handler does not answer, keeps each in its Run; a Timer that is set again each time it fires fills it.
 */
import type { JsonValue } from "../../src/port.ts";
import { wireProgram } from "./boundary-sequence.ts";
import { str } from "./capacity-journey.ts";
import { flows, service, timer } from "./service-tasks.ts";

export interface Filling {
  readonly program: JsonValue;
  readonly variables: readonly JsonValue[];
  /** Whether the instance throws Signals, for which it needs a population. */
  readonly throws: boolean;
}

/** As short as a loop can be: the Events of a firing are those of any other Timer. */
const interval = "PT0.01S";
const loops = 40;
/** Open tasks, each group begun by a Timer of its own, since one step may publish no more than some 80 of them. */
const [groups, perGroup] = [4, 60];
/** Rounds of three automatic steps, just under what one step may publish however many digits its numbers have by then. */
const rounds = 18;
/** The variables of one Signal, seven texts that differ, since the state holds equal ones once: about the largest that a step may throw. */
const textBytes = 8_192;

const wait = (id: string): string => `<bpmn:intermediateCatchEvent id="${id}">${timer(interval)}</bpmn:intermediateCatchEvent>`;
const gateways = (...again: readonly string[]): string =>
  `<bpmn:parallelGateway id="Split"/>${again.map((id) => `<bpmn:exclusiveGateway id="${id}"/>`).join("")}${service("Hold")}`;
const held = [["Start", "Split"], ["Split", "Hold"], ["Hold", "End"]] as const;

/** Many small steps: 40 Timers that do nothing else. */
export async function smallSteps(): Promise<Filling> {
  const all = Array.from({ length: loops }, (_, index) => String(index));
  return { variables: [], throws: false, program: await wireProgram("message", [], [gateways(...all.map((n) => `Again${n}`)),
    ...all.map((n) => wait(`Wait${n}`)),
    flows(...held, ...all.flatMap((n) => [["Split", `Again${n}`], [`Again${n}`, `Wait${n}`], [`Wait${n}`, `Again${n}`]] as const))].join("")) };
}

/** Few large steps: each firing publishes as much as one may, beside a state of 240 open tasks. */
export async function largeSteps(): Promise<Filling> {
  const inner = [["Event_Begin", "Activity_Check"], ["Activity_Check", "Activity_Price"], ["Activity_Price", "Activity_Book"], ["Activity_Book", "Event_Done"]]
    .map(([from, to], index) => `<bpmn:sequenceFlow id="Flow_i${String(index)}" sourceRef="${from!}" targetRef="${to!}"/>`).join("");
  const positions = `<bpmn:subProcess id="Activity_Position"><bpmn:multiInstanceLoopCharacteristics isSequential="true"><bpmn:loopCardinality>${String(rounds)}</bpmn:loopCardinality></bpmn:multiInstanceLoopCharacteristics>
    <bpmn:startEvent id="Event_Begin"/><bpmn:manualTask id="Activity_Check"/><bpmn:manualTask id="Activity_Price"/><bpmn:manualTask id="Activity_Book"/><bpmn:endEvent id="Event_Done"/>${inner}</bpmn:subProcess>`;
  const all = Array.from({ length: groups }, (_, index) => String(index));
  const approvals = all.map((n) => `${wait(`Later${n}`)}<bpmn:userTask id="Activity_Approve${n}"><bpmn:multiInstanceLoopCharacteristics><bpmn:loopCardinality>${String(perGroup)}</bpmn:loopCardinality></bpmn:multiInstanceLoopCharacteristics></bpmn:userTask><bpmn:endEvent id="Approved${n}"/>`).join("");
  return { variables: [], throws: false, program: await wireProgram("message", [], [gateways("Again"), wait("Wait"), positions, approvals,
    flows(...held, ...all.flatMap((n) => [["Split", `Later${n}`], [`Later${n}`, `Activity_Approve${n}`], [`Activity_Approve${n}`, `Approved${n}`]] as const),
      ["Split", "Again"], ["Again", "Wait"], ["Wait", "Activity_Position"], ["Activity_Position", "Again"])].join("")) };
}

/** Each firing throws a Signal with all variables, as large as one may be. */
export async function largeSignals(): Promise<Filling> {
  const thrown = `<bpmn:intermediateThrowEvent id="Throw"><bpmn:signalEventDefinition id="ThrowD" signalRef="Z"><bpmn:extensionElements>
    <camunda:in variables="all"/></bpmn:extensionElements></bpmn:signalEventDefinition></bpmn:intermediateThrowEvent>`;
  return { throws: true, variables: Array.from({ length: 7 }, (_, index) => ({ name: `text${String(index)}`, value: str(String(index).padEnd(textBytes, "x")) })),
    program: await wireProgram("message", [], [gateways("Again"), wait("Wait"), thrown,
      flows(...held, ["Split", "Again"], ["Again", "Wait"], ["Wait", "Throw"], ["Throw", "Again"])].join(""), "Z") };
}
