/**
 * A Process of User Tasks one after another, whose waits a test moves by completing them: each task `[id, names]` has a
 * boundary per name, `<id><name>`, that catches the Message or Signal of that name and leads to a User Task of its own,
 * `On<id><name>`.
 */
import { readFile } from "node:fs/promises";

import { kernelProfileOptions, readKernelProgram } from "@bpmn-lean/bpmn-source";

import type { JsonValue } from "../../src/port.ts";

/** The CIB profile, under which a Message without a correlation key reaches the waits its criteria accept. */
const cibProfile = "cibseven-2.2.0";
const profileOptions = async (profile: string) => kernelProfileOptions((JSON.parse(await readFile(
  new URL(`../../../../profiles/${profile}/profile.json`, import.meta.url), "utf8")) as
  { readonly bpmn: { readonly relationships: Parameters<typeof kernelProfileOptions>[0] } }).bpmn.relationships);

export type Tasks = readonly (readonly [id: string, names: readonly string[]])[];
const flow = (id: string, source: string, target: string): string => `<bpmn:sequenceFlow id="${id}" sourceRef="${source}" targetRef="${target}"/>`;
const definition = (event: "message" | "signal", id: string, name: string): string =>
  `<bpmn:${event}EventDefinition id="${id}" ${event}Ref="${name}"/>`;

/**
 * The wire program of `body`, which references every event of `names`, and the Signal `thrown`, by its identifier: a
 * Process of the identifier `key`, whose start Event `Start` has the event definition `starting`, under `profile`, in a
 * document that holds the Processes `beside` too.
 */
export async function wireProgram(event: "message" | "signal", names: Iterable<string>, body: string, thrown: string | null = null,
  { key = "P", starting = "", profile = cibProfile, beside = "" }: { readonly key?: string; readonly starting?: string; readonly profile?: string; readonly beside?: string } = {}): Promise<JsonValue> {
  const xml = `<?xml version="1.0" encoding="UTF-8"?><bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL"
    xmlns:camunda="http://camunda.org/schema/1.0/bpmn" id="D" targetNamespace="urn:t">
    ${[...names].map((name) => `<bpmn:${event} id="${name}" name="${name}"/>`).join("")}${thrown === null ? "" : `<bpmn:signal id="${thrown}" name="${thrown}"/>`}
    <bpmn:process id="${key}" isExecutable="true" camunda:historyTimeToLive="P1D"><bpmn:startEvent id="Start">${starting}</bpmn:startEvent>${body}<bpmn:endEvent id="End"/></bpmn:process>${beside}</bpmn:definitions>`;
  const read = await readKernelProgram({ bytes: new TextEncoder().encode(xml), overlay: null, profile,
    limits: { maxBytes: 1_048_576, parserDeadlineMs: 1_000 } }, await profileOptions(profile));
  if (read.kind !== "read") throw new Error(`reader refused ${read.code}`);
  return JSON.parse(JSON.stringify(read.program)) as JsonValue;
}

export function boundarySequence(event: "message" | "signal", interrupting: boolean, ...tasks: Tasks): Promise<JsonValue> {
  return sequence(event, interrupting, null, tasks);
}

/** A Process whose first task leads to a throw of the Signal `thrown`, with interrupting Message boundaries. */
export function boundarySequenceThrowing(thrown: string, ...tasks: Tasks): Promise<JsonValue> {
  return sequence("message", true, thrown, tasks);
}

function sequence(event: "message" | "signal", interrupting: boolean, thrown: string | null, tasks: Tasks): Promise<JsonValue> {
  const nodes = ["Start", ...tasks.map(([id]) => id), "End"];
  if (thrown !== null) nodes.splice(2, 0, "Throw");
  const flows = nodes.slice(1).map((target, index) => flow(`F${String(index)}`, nodes[index]!, target));
  const boundaries = tasks.flatMap(([id, names]) => names.map((name) => `<bpmn:boundaryEvent id="${id}${name}" attachedToRef="${id}"
    cancelActivity="${String(interrupting)}">${definition(event, `${id}${name}D`, name)}</bpmn:boundaryEvent><bpmn:userTask id="On${id}${name}"/>
    <bpmn:endEvent id="${id}${name}E"/>${flow(`${id}${name}F`, `${id}${name}`, `On${id}${name}`)}${flow(`${id}${name}G`, `On${id}${name}`, `${id}${name}E`)}`));
  return wireProgram(event, new Set(tasks.flatMap(([, names]) => names)),
    [...tasks.map(([id]) => `<bpmn:userTask id="${id}"/>`), ...boundaries, ...flows, ...(thrown === null ? [] : [throwEvent(thrown)])].join(""), thrown);
}

const throwEvent = (name: string): string =>
  `<bpmn:intermediateThrowEvent id="Throw">${definition("signal", "ThrowD", name)}</bpmn:intermediateThrowEvent>`;

/**
 * A Process whose User Task `Before` leads to a throw of the Signal `S` and on to `U`, whose interrupting boundary catches
 * the Message `M` and leads to `V`, and `V` back to `U`: its waits come to stand again as they stood.
 */
export function returning(): Promise<JsonValue> {
  return wireProgram("message", ["M"], [`<bpmn:userTask id="Before"/>`, throwEvent("S"), `<bpmn:exclusiveGateway id="Again"/>`,
    `<bpmn:userTask id="U"/><bpmn:boundaryEvent id="UM" attachedToRef="U">${definition("message", "UMD", "M")}</bpmn:boundaryEvent>`,
    `<bpmn:userTask id="V"/>`, flow("F0", "Start", "Before"), flow("F1", "Before", "Throw"), flow("F2", "Throw", "Again"),
    flow("F3", "Again", "U"), flow("F4", "UM", "V"), flow("F5", "V", "Again"), flow("F6", "U", "End")].join(""), "S");
}

/**
 * A Process of its own key that the Message `name` starts, or a Timer one second after its deployment, and that waits at the
 * User Task `Started`, there for the Message `then` too.
 */
export function startedBy(event: "message" | "timer", name: string, then: string | null = null): Promise<JsonValue> {
  const starting = event === "message" ? definition("message", "StartD", name)
    : `<bpmn:timerEventDefinition id="StartD"><bpmn:timeDuration>PT1S</bpmn:timeDuration></bpmn:timerEventDefinition>`;
  const listens = then === null ? "" : `<bpmn:boundaryEvent id="Then" attachedToRef="Started">${definition("message", "ThenD", then)}</bpmn:boundaryEvent>${flow("F2", "Then", "End")}`;
  return wireProgram("message", [...event === "message" ? [name] : [], ...then === null ? [] : [then]],
    `<bpmn:userTask id="Started"/>${listens}${flow("F0", "Start", "Started")}${flow("F1", "Started", "End")}`,
    null, { key: `StartedBy${name}`, starting });
}

/** A Process that waits at the User Task `Before` and then throws the Signal `name`. */
export function signalThrower(name: string): Promise<JsonValue> {
  return wireProgram("signal", [name], `<bpmn:userTask id="Before"/>${throwEvent(name)}${flow("F0", "Start", "Before")}${flow("F1", "Before", "Throw")}${flow("F2", "Throw", "End")}`);
}

/** A Process that throws the Signal `name` after each of its User Tasks `T1` and `T2`. */
export function signalThrowerTwice(name: string): Promise<JsonValue> {
  const nodes = ["Start", "T1", "Z1", "T2", "Z2", "End"];
  const throws = (id: string): string => `<bpmn:intermediateThrowEvent id="${id}">${definition("signal", `${id}D`, name)}</bpmn:intermediateThrowEvent>`;
  return wireProgram("signal", [name], `<bpmn:userTask id="T1"/><bpmn:userTask id="T2"/>${throws("Z1")}${throws("Z2")}${
    nodes.slice(1).map((target, index) => flow(`F${String(index)}`, nodes[index]!, target)).join("")}`);
}
