/** Instances for a Worker that starts late: long ones, ones whose Timers have many dates to make up for, and ones whose deadline comes after reminders. */
import assert from "node:assert/strict";

import { admittingPort } from "@bpmn-lean/temporal-host/memory-host";

import type { JsonValue } from "../../src/port.ts";
import { wireProgram } from "./boundary-sequence.ts";
import { flows, timer, user } from "./service-tasks.ts";

/** `wireProgram` reads a model that the engine refuses too; an instance of one never begins, and whoever waits for it waits in vain. */
async function admitted(...model: Parameters<typeof wireProgram>): Promise<JsonValue> {
  const program = await wireProgram(...model);
  assert.equal(admittingPort.admit(admittingPort.decodeProgram(program)), null);
  return program;
}

const end = (id: string): string => `<bpmn:endEvent id="${id}"/>`;
const boundary = (id: string, interrupts: boolean, event: string): string =>
  `<bpmn:boundaryEvent id="${id}" attachedToRef="U" cancelActivity="${String(interrupts)}">${event}</bpmn:boundaryEvent>`;
const each = (cycle: string): string => `<bpmn:timerEventDefinition><bpmn:timeCycle>${cycle}</bpmn:timeCycle></bpmn:timerEventDefinition>`;
const signal = `<bpmn:signalEventDefinition signalRef="S"/>`;
/** The User Task `U`, beside which each Signal `S` opens another activation of the User Task `Heard`. */
const hearing = `${user("U")}${boundary("Hears", false, signal)}${user("Heard")}${end("HeardEnd")}`;
const heard = [["Hears", "Heard"], ["Heard", "HeardEnd"]] as const;

/**
 * 40 loops, each of nothing but a Timer of 10 ms, until the User Task `Stop` is completed with `quiet`: then all of them end at the
 * User Task `Rest`, and one of its activations that is completed leads to a Timer of ten seconds, `Pause`. With `listens`, `hearing` stands beside them.
 */
export function looping(listens = false): Promise<JsonValue> {
  const loops = Array.from({ length: 40 }, (_, index) => String(index));
  return admitted("message", [], [`<bpmn:parallelGateway id="Split"/>`, end("Rested"), user("Stop"), user("Rest"),
    `<bpmn:intermediateCatchEvent id="Pause">${timer("PT10S")}</bpmn:intermediateCatchEvent>`,
    ...loops.map((n) => `<bpmn:exclusiveGateway id="Again${n}" default="On${n}"/><bpmn:intermediateCatchEvent id="Wait${n}">${timer("PT0.01S")}</bpmn:intermediateCatchEvent>
      <bpmn:sequenceFlow id="On${n}" sourceRef="Again${n}" targetRef="Wait${n}"/>
      <bpmn:sequenceFlow id="Off${n}" sourceRef="Again${n}" targetRef="Rest"><bpmn:conditionExpression>\${quiet}</bpmn:conditionExpression></bpmn:sequenceFlow>`),
    listens ? hearing : "",
    flows(["Start", "Split"], ["Split", "Stop"], ["Stop", "End"], ["Rest", "Pause"], ["Pause", "Rested"], ...loops.flatMap((n) => [["Split", `Again${n}`], [`Wait${n}`, `Again${n}`]] as const),
      ...listens ? [["Split", "U"], ["U", "End"], ...heard] as const : []),
  ].join(""), listens ? "S" : null, { key: "Looping" });
}

/** `hearing`, beside which each of 40 Timers, `Often0` to `Often39`, has `dates` dates, 10 ms from each other, that throw nothing. */
export const manyDates = (dates: number): Promise<JsonValue> => {
  const often = Array.from({ length: 40 }, (_, index) => `Often${String(index)}`);
  return admitted("message", [], [hearing, ...often.map((id) => boundary(id, false, each(`R${String(dates)}/PT0.01S`))), end("Passed"),
    flows(["Start", "U"], ["U", "End"], ...often.map((id) => [id, "Passed"] as const), ...heard)].join(""), "S", { key: "ManyDates" });
};

/**
 * The User Task `U`, of which a Timer reminds `reminders` times, two seconds from each other. Each time throws `S` and opens another
 * activation of the User Task `Reminded`. A second after the last, `Deadline` ends `U` and the reminders with it, and leads to the User Task `Late`.
 */
export const deadlined = (reminders: number): Promise<JsonValue> => admitted("message", [], [user("U"), user("Reminded"), user("Late"), end("RemindedEnd"), end("LateEnd"),
  boundary("Reminds", false, each(`R${String(reminders + 1)}/PT2S`)), boundary("Deadline", true, timer(`PT${String(2 * reminders + 1)}S`)),
  `<bpmn:intermediateThrowEvent id="Throw">${signal}</bpmn:intermediateThrowEvent>`,
  flows(["Start", "U"], ["U", "End"], ["Reminds", "Throw"], ["Throw", "Reminded"], ["Reminded", "RemindedEnd"], ["Deadline", "Late"], ["Late", "LateEnd"])].join(""), "S", { key: "Deadlined" });
