/** The Processes of the throughput measurement and the inputs that its people and senders send. */
import type { JsonValue } from "../../src/port.ts";
import { wireProgram } from "../fixtures/boundary-sequence.ts";
import { flows, service, timer, user } from "../fixtures/service-tasks.ts";

/** The name for which every ordinary instance waits first; its Message names the instance's business key. */
export const paid = "order-paid";
/** The name for which every ordinary instance waits then, each with its own order number. */
export const confirmed = "order-confirmed";
/** The name for which the crowd waits, and nobody else. */
export const called = "crowd-called";

/** The ends of so many pairs of Message names that no two names share a part; with the numbers 1 to 64 the 128 names have only 119 parts. */
export function suffixesOf(count: number, partOf: (name: string) => number): readonly string[] {
  const taken = new Set<number>();
  const found: string[] = [];
  for (let at = 1; found.length < count; at += 1) {
    const own = [paid, confirmed].map((name) => partOf(`${name}-${String(at)}`));
    if (new Set(own).size < own.length || own.some((part) => taken.has(part))) continue;
    for (const part of own) taken.add(part);
    found.push(`-${String(at)}`);
  }
  return found;
}

const catching = (id: string, name: string): string =>
  `<bpmn:intermediateCatchEvent id="${id}"><bpmn:messageEventDefinition id="${id}D" messageRef="${name}"/></bpmn:intermediateCatchEvent>`;

/** How many of the two Messages a Process awaits: both, the first alone, the second alone or none. */
export type Kind = "message" | "key" | "variable" | "plain";

/**
 * Eleven steps: Start, a Service Task, a User Task, a split into the two awaited Messages, one after the other, and a Service Task with a
 * Timer of two seconds behind it, the join, a User Task and the end. An Event that waits for nothing stands in the place of each Message left out.
 * `suffix` gives the model Message names of its own.
 */
export const ordinary = (kind: Kind, suffix = ""): Promise<JsonValue> => {
  const [byKey, byVariable] = [kind === "message" || kind === "key", kind === "message" || kind === "variable"];
  return wireProgram("message", [...byKey ? [paid + suffix] : [], ...byVariable ? [confirmed + suffix] : []], [
    service("Check"), user("Approve"), `<bpmn:parallelGateway id="Split"/>`,
    byKey ? catching("Paid", paid + suffix) : `<bpmn:intermediateThrowEvent id="Paid"/>`, byVariable ? catching("Confirmed", confirmed + suffix) : `<bpmn:intermediateThrowEvent id="Confirmed"/>`,
    service("Reserve"), `<bpmn:intermediateCatchEvent id="Pause">${timer("PT2S")}</bpmn:intermediateCatchEvent>`,
    `<bpmn:parallelGateway id="Join"/>`, user("Ship"),
    flows(["Start", "Check"], ["Check", "Approve"], ["Approve", "Split"], ["Split", "Paid"], ["Paid", "Confirmed"], ["Split", "Reserve"], ["Reserve", "Pause"],
      ["Confirmed", "Join"], ["Pause", "Join"], ["Join", "Ship"], ["Ship", "End"]),
  ].join(""), null, { key: `Order_${kind}${suffix.replaceAll("-", "_")}` });
};

/** Waits for the Message `name` alone. The reader refuses a model whose Process and Event bear one identifier, so the Process never bears `of` itself. */
export const waiter = (name: string, of: string): Promise<JsonValue> =>
  wireProgram("message", [name], [catching("Waits", name), flows(["Start", "Waits"], ["Waits", "End"])].join(""), null, { key: `${of}_Process` });

/** What fills today's ingress: waits for the Message `paid`. */
export const standing = (): Promise<JsonValue> => waiter(paid, "Standing");

/** Every model that the programs of the trials intake-first-1 and intake-full-1 deploy; a test without a server compiles them all, and that the programs deploy no other. */
export const modelsOfIntake = {
  ordinaryWithKey: () => ordinary("key"),
  ordinaryPlain: () => ordinary("plain"),
  waits: () => waiter(paid, "Waits"),
} as const;

/** Waits for one person alone. */
export const person = (): Promise<JsonValue> => wireProgram("message", [], [user("Waits"), flows(["Start", "Waits"], ["Waits", "End"])].join(""), null, { key: "Person" });

/** Waits for the Message of the ordinary instances and, beside it, at the User Task `Fill`, which comes again after each completion. */
export const growing = (): Promise<JsonValue> => wireProgram("message", [confirmed], [
  `<bpmn:parallelGateway id="Split"/><bpmn:exclusiveGateway id="Again"/>`, catching("Waits", confirmed), user("Fill"),
  flows(["Start", "Split"], ["Split", "Waits"], ["Waits", "End"], ["Split", "Again"], ["Again", "Fill"], ["Fill", "Again"]),
].join(""), null, { key: "Growing" });

const text = (value: string): JsonValue => ({ kind: "string", value });

/** What an order brings along: its number, by which its Message finds it, and some ordinary data. */
export const orderOf = (id: string): JsonValue[] => [
  { name: "customer", value: text(`Customer ${id.slice(-3)} GmbH, Main Street 1, 10115 Berlin`) },
  { name: "orderId", value: text(id) },
  { name: "positions", value: { kind: "list", value: Array.from({ length: 5 }, (_, at) => text(`Article ${String(at + 1)}, 3 pieces, delivery next week`)) } },
];

export const keyOf = (instanceId: string): string => `key-${instanceId}`;

export const startOf = (instanceId: string): JsonValue => ({ kind: "start", commandId: `start-${instanceId}`, instanceId, businessKey: keyOf(instanceId), variables: orderOf(instanceId) });

export const completionOf = (processInstanceId: string, elementId: string, activation: number, values: readonly JsonValue[]): JsonValue =>
  ({ kind: "command", commandId: `${elementId}-${String(activation)}-${processInstanceId}`, occurrence: { processInstanceId, elementId, activation }, action: { kind: "completeUserTask", values } });

/** The Message that finds its instance by the business key. */
export const keyedPublicationOf = (commandId: string, name: string, key: string): { readonly commandId: string; readonly [member: string]: JsonValue } => ({
  commandId, address: { name }, criteria: [{ target: { kind: "businessKey" }, expected: text(key) }], variables: [], mode: "executionsOnly" });

export const publicationOf = (commandId: string, name: string, orderId: string): { readonly commandId: string; readonly [member: string]: JsonValue } => ({
  commandId, address: { name }, criteria: [{ target: { kind: "processVariable", name: "orderId" }, expected: text(orderId) }], variables: [], mode: "executionsOnly" });
