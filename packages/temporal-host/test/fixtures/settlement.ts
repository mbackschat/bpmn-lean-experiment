/** An instance that waits for a Message with a correlation key and takes inputs on another channel meanwhile (`settlement-loop.bpmn`). */
import { readFile } from "node:fs/promises";

import { kernelProfileOptions, readKernelProgram } from "@bpmn-lean/bpmn-source";

import type { JsonValue } from "../../src/port.ts";

const profile = "bpmn-2.0.2";
const channel = (operation: string, message: string) =>
  ({ kind: "operationMessage", interfaceId: "Interface_ClearingHouse", interfaceOperationId: operation, messageId: message });
const changing = channel("Operation_ChangeReference", "Message_ReferenceChanged");
export const text = (value: string) => ({ kind: "string", value });

export interface Settlement {
  readonly program: JsonValue;
  readonly variables: (key: string) => JsonValue;
  /** Writes the key anew on the other channel; `times` counts from 1. */
  readonly input: (instanceId: string, times: number, key: string) => JsonValue;
  readonly publication: (commandId: string, deploymentId: number, key: string) => { readonly commandId: string; readonly [member: string]: JsonValue };
}

/** The model, its awaited Message, Process and key renamed by `suffix`, so that two of them wait for different Messages. */
export async function settlement(suffix: string): Promise<Settlement> {
  const source = (await readFile(new URL("settlement-loop.bpmn", import.meta.url), "utf8"))
    .replaceAll("Message_SettlementConfirmed", `Message_SettlementConfirmed${suffix}`).replaceAll("Process_SettlementLoop", `Process_SettlementLoop${suffix}`);
  const { bpmn } = JSON.parse(await readFile(new URL(`../../../../profiles/${profile}/profile.json`, import.meta.url), "utf8")) as
    { readonly bpmn: { readonly relationships: Parameters<typeof kernelProfileOptions>[0] } };
  const read = await readKernelProgram({ bytes: new TextEncoder().encode(source), overlay: null, profile, limits: { maxBytes: 1_048_576 } }, kernelProfileOptions(bpmn.relationships));
  if (read.kind !== "read") throw new Error(`reader refused ${read.code}`);
  const awaited = channel("Operation_ConfirmSettlement", `Message_SettlementConfirmed${suffix}`);
  return {
    program: JSON.parse(JSON.stringify(read.program)) as JsonValue,
    variables: (key) => [{ name: "Property_SettlementReference", value: text(key) }],
    input: (instanceId, times, key) => ({ kind: "deliver", commandId: `input-${instanceId}-${String(times)}`,
      occurrence: { processInstanceId: instanceId, elementId: "MessageCatch_ReferenceChanged", activation: times },
      trigger: { kind: "message", channel: changing }, correlation: [], payload: text(key) }),
    publication: (commandId, deploymentId, key) => ({ commandId, address: { channel: awaited, definition: { deploymentId } },
      criteria: [{ target: { kind: "processVariable", name: "CorrelationKey_SettlementReference" }, expected: text(key) }], variables: [], mode: "executionsOnly" }),
  };
}
