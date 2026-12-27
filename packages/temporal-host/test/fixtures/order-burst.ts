/**
 * A burst of population commands, each reaching instances whose waits it changes: every other order goes on to a User
 * Task once the Message of its own order arrives, the ones between end with it, and one Signal ends every order watched
 * for a recall. Shared by the hosted witness of the server's limit on unfinished Updates (`host-capacity.temporal-test.ts`)
 * and its in-process guard (`ingress-places.test.ts`).
 */
import { readFile } from "node:fs/promises";

import { kernelProfileOptions, readKernelProgram } from "@bpmn-lean/bpmn-source";

import type { JsonValue } from "../../src/port.ts";

const root = new URL("../../../../", import.meta.url);
const profile = "cibseven-2.2.0";

/** The User Task an order that goes on waits at once its Message arrived. */
export const reachedTask = "FulfilOrder";

/** What becomes of an instance once its Message or Signal arrived. */
export const Order = { GoesOn: "goesOn", Ends: "ends", Recalled: "recalled" } as const;
export type Order = typeof Order[keyof typeof Order];

const ending = (event: "message" | "signal", name: string): string => `<?xml version="1.0" encoding="UTF-8"?>
<definitions xmlns="http://www.omg.org/spec/BPMN/20100524/MODEL" id="Definitions_${event}" targetNamespace="urn:bpmn-lean:order-burst">
  <${event} id="Announced" name="${name}" />
  <process id="Process_${event}" isExecutable="true">
    <startEvent id="Start" />
    <intermediateCatchEvent id="Await"><${event}EventDefinition id="Await_Definition" ${event}Ref="Announced" /></intermediateCatchEvent>
    <endEvent id="End" />
    <sequenceFlow id="Flow_Start" sourceRef="Start" targetRef="Await" />
    <sequenceFlow id="Flow_End" sourceRef="Await" targetRef="End" />
  </process>
</definitions>`;

const sources: Readonly<Record<Order, () => Promise<Uint8Array>>> = {
  [Order.GoesOn]: () => readFile(new URL("scenarios/open-rows/message-correlation-criteria/order-confirmation.bpmn", root)),
  [Order.Ends]: async () => new TextEncoder().encode(ending("message", "order-confirmed")),
  [Order.Recalled]: async () => new TextEncoder().encode(ending("signal", "orders-recalled")),
};

export async function orderProgram(order: Order): Promise<JsonValue> {
  const { bpmn } = JSON.parse(await readFile(new URL(`profiles/${profile}/profile.json`, root), "utf8")) as
    Readonly<{ bpmn?: Readonly<{ relationships?: readonly string[] }> }>;
  const read = await readKernelProgram({ bytes: await sources[order](), overlay: null, profile,
    limits: { maxBytes: 1_048_576, parserDeadlineMs: 1_000 } }, kernelProfileOptions(bpmn?.relationships ?? []));
  if (read.kind !== "read") throw new Error(`reader refused ${read.code}`);
  return JSON.parse(JSON.stringify(read.program)) as JsonValue;
}

export interface OrderInstance {
  readonly order: Order;
  readonly instanceId: string;
  readonly start: JsonValue;
}

const orderId = (index: number) => ({ kind: "string", value: `A-${String(index)}` });

function instance(order: Order, index: number): OrderInstance {
  const instanceId = `${order}_${String(index)}`;
  return { order, instanceId, start: { kind: "start", commandId: `start-${instanceId}`, instanceId,
    variables: [{ name: "orderId", value: orderId(index) }] } };
}

/** `published` orders waiting each for its own Message, the even ones going on and the odd ones ending, and `recalled` for the Signal. */
export const orderInstances = (published: number, recalled: number): readonly OrderInstance[] => [
  ...Array.from({ length: published }, (_, index) => instance(index % 2 === 0 ? Order.GoesOn : Order.Ends, index)),
  ...Array.from({ length: recalled }, (_, index) => instance(Order.Recalled, index)),
];

/** The publication, by Message name, that only the published order `index` waits for. */
export const orderPublication = (index: number, commandId = `confirm-${String(index)}`) => ({
  commandId, address: { name: "order-confirmed" }, variables: [], mode: "executionsOnly",
  criteria: [{ target: { kind: "processVariable", name: "orderId" }, expected: orderId(index) }],
});

/** The Signal that ends every recalled order. */
export const recall = { commandId: "recall", address: { name: "orders-recalled" }, variables: [] };

/** A command's answer in a word: its resolution's kind, or the code it was refused with. */
export const inAWord = (answer: { readonly refused: string } | { readonly resolution: JsonValue }): string =>
  "refused" in answer ? answer.refused : (answer.resolution as { readonly kind: string }).kind;

/** What became of each receiver of a fan-out, in the order reached. */
export const reachedBy = (answer: { readonly refused: string } | { readonly resolution: JsonValue }): readonly string[] =>
  "refused" in answer ? [] : (answer.resolution as unknown as { readonly entries: readonly { readonly kind: string }[] }).entries.map((entry) => entry.kind);
