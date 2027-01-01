/** Programs that tests read from BPMN text. */
import { kernelProfileOptions, readKernelProgram } from "@bpmn-lean/bpmn-source";

import type { JsonValue } from "../../src/port.ts";

/** The program of a document under the standards profile, or one of `relations`, as it is sent to a host. */
export async function programOf(bytes: Uint8Array, relations: readonly string[] = []): Promise<JsonValue> {
  const read = await readKernelProgram({ bytes, overlay: null, profile: "test-standard", limits: { maxBytes: 1_048_576 } },
    kernelProfileOptions(relations));
  if (read.kind === "refused") throw new Error(`${read.code}: ${read.evidence}`);
  return JSON.parse(JSON.stringify(read.program)) as JsonValue;
}

/** The program of `meshedDocument`. */
export function meshed(count: number, id: string, before: readonly string[] = []): Promise<JsonValue> {
  return programOf(meshedDocument(count, id, before));
}

/** `count` parallel User Tasks before one Inclusive Gateway. Admission keeps every pair of places that two tokens may take, so its memory grows with the square of `count`. */
export function joined(count: number): Promise<JsonValue> {
  const flow = (from: string, to: string): string => `<sequenceFlow id="${from}_${to}" sourceRef="${from}" targetRef="${to}"/>`;
  return programOf(new TextEncoder().encode('<?xml version="1.0" encoding="UTF-8"?>' +
    '<definitions xmlns="http://www.omg.org/spec/BPMN/20100524/MODEL" id="D" targetNamespace="urn:test"><process id="Joined" isExecutable="true">' +
    `<startEvent id="Start"/><parallelGateway id="Split"/><inclusiveGateway id="Join"/><endEvent id="End"/>${flow("Start", "Split")}${flow("Join", "End")}` +
    Array.from({ length: count }, (_entry, index) => `<userTask id="T${String(index)}"/>${flow("Split", `T${String(index)}`)}${flow(`T${String(index)}`, "Join")}`).join("") +
    "</process></definitions>"));
}

/**
 * A Process `id` of `count` Parallel Gateways, each with a Sequence Flow to every later one; `id` keeps two of them different
 * programs. The input that runs into 24 or more publishes more than a host takes of one (`inputPublicationBytes`), so an
 * instance on a host waits at the User Tasks `before` them.
 */
export function meshedDocument(count: number, id: string, before: readonly string[] = []): Uint8Array {
  const path = ["Start", ...before, "G1"];
  const gateways = Array.from({ length: count }, (_entry, index) => index + 1);
  const flow = (from: string, to: string): string => `<sequenceFlow id="${from}_${to}" sourceRef="${from}" targetRef="${to}"/>`;
  return new TextEncoder().encode('<?xml version="1.0" encoding="UTF-8"?>' +
    `<definitions xmlns="http://www.omg.org/spec/BPMN/20100524/MODEL" id="D" targetNamespace="urn:test"><process id="${id}" isExecutable="true">` +
    `<startEvent id="Start"/><userTask id="Task"/><endEvent id="End"/>` +
    before.map((task) => `<userTask id="${task}"/>`).join("") + path.slice(1).map((to, index) => flow(path[index]!, to)).join("") +
    `${flow(`G${String(count)}`, "Task")}${flow("Task", "End")}` +
    gateways.map((gateway) => `<parallelGateway id="G${String(gateway)}"/>`).join("") +
    gateways.flatMap((from) => gateways.filter((to) => to > from).map((to) => flow(`G${String(from)}`, `G${String(to)}`))).join("") +
    "</process></definitions>");
}
