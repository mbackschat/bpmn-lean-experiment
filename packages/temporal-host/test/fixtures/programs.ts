/** Programs that tests read from BPMN text. */
import { kernelProfileOptions, readKernelProgram } from "@bpmn-lean/bpmn-source";

import type { JsonValue } from "../../src/port.ts";

/** The program of a document under the standards profile, or one of `relations`, as it is sent to a host. */
export async function programOf(bytes: Uint8Array, relations: readonly string[] = []): Promise<JsonValue> {
  const read = await readKernelProgram({ bytes, overlay: null, profile: "test-standard", limits: { maxBytes: 1_048_576, parserDeadlineMs: 5_000 } },
    kernelProfileOptions(relations));
  if (read.kind === "refused") throw new Error(`${read.code}: ${read.evidence}`);
  return JSON.parse(JSON.stringify(read.program)) as JsonValue;
}

/** `count` Parallel Gateways, each with a Sequence Flow to every later one; `id` keeps two of them different programs. */
export function meshed(count: number, id: string): Promise<JsonValue> {
  const gateways = Array.from({ length: count }, (_entry, index) => index + 1);
  const flow = (from: string, to: string): string => `<sequenceFlow id="${from}_${to}" sourceRef="${from}" targetRef="${to}"/>`;
  return programOf(new TextEncoder().encode('<?xml version="1.0" encoding="UTF-8"?>' +
    `<definitions xmlns="http://www.omg.org/spec/BPMN/20100524/MODEL" id="D" targetNamespace="urn:test"><process id="${id}" isExecutable="true">` +
    `<startEvent id="Start"/><userTask id="Task"/><endEvent id="End"/>${flow("Start", "G1")}${flow(`G${String(count)}`, "Task")}${flow("Task", "End")}` +
    gateways.map((gateway) => `<parallelGateway id="G${String(gateway)}"/>`).join("") +
    gateways.flatMap((from) => gateways.filter((to) => to > from).map((to) => flow(`G${String(from)}`, `G${String(to)}`))).join("") +
    "</process></definitions>"));
}
