/** The Processes of the throughput measurement and the inputs that its people and senders send. */
import type { JsonValue } from "../../src/port.ts";
import { wireProgram } from "../fixtures/boundary-sequence.ts";
import { flows, service, timer, user } from "../fixtures/service-tasks.ts";

/** The ordinary Process with its Message, and the same Process without it, which registers nothing with the population's ingress. */
export type Kind = "message" | "plain";

/** The name for which every ordinary instance waits, each with its own order number. */
export const confirmed = "order-confirmed";
/** The name for which the crowd waits, and nobody else. */
export const called = "crowd-called";

const catching = (id: string, name: string): string =>
  `<bpmn:intermediateCatchEvent id="${id}"><bpmn:messageEventDefinition id="${id}D" messageRef="${name}"/></bpmn:intermediateCatchEvent>`;

/**
 * Ten steps: Start, a Service Task, a User Task, a split into the awaited Message and a Service Task with a Timer of two
 * seconds behind it, the join, a User Task and the end. Without the Message an Event that waits for nothing stands in its place.
 */
export const ordinary = (kind: Kind): Promise<JsonValue> => wireProgram("message", kind === "message" ? [confirmed] : [], [
  service("Check"), user("Approve"), `<bpmn:parallelGateway id="Split"/>`,
  kind === "message" ? catching("Confirmed", confirmed) : `<bpmn:intermediateThrowEvent id="Confirmed"/>`,
  service("Reserve"), `<bpmn:intermediateCatchEvent id="Pause">${timer("PT2S")}</bpmn:intermediateCatchEvent>`,
  `<bpmn:parallelGateway id="Join"/>`, user("Ship"),
  flows(["Start", "Check"], ["Check", "Approve"], ["Approve", "Split"], ["Split", "Confirmed"], ["Split", "Reserve"], ["Reserve", "Pause"],
    ["Confirmed", "Join"], ["Pause", "Join"], ["Join", "Ship"], ["Ship", "End"]),
].join(""), null, { key: `Order_${kind}` });

/** Waits for the Message `name` alone. */
export const waiter = (name: string, key: string): Promise<JsonValue> =>
  wireProgram("message", [name], [catching("Waits", name), flows(["Start", "Waits"], ["Waits", "End"])].join(""), null, { key });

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

export const startOf = (instanceId: string): JsonValue => ({ kind: "start", commandId: `start-${instanceId}`, instanceId, variables: orderOf(instanceId) });

export const completionOf = (processInstanceId: string, elementId: string, activation: number, values: readonly JsonValue[]): JsonValue =>
  ({ kind: "command", commandId: `${elementId}-${String(activation)}-${processInstanceId}`, occurrence: { processInstanceId, elementId, activation }, action: { kind: "completeUserTask", values } });

export const publicationOf = (commandId: string, name: string, orderId: string): { readonly commandId: string; readonly [member: string]: JsonValue } => ({
  commandId, address: { name }, criteria: [{ target: { kind: "processVariable", name: "orderId" }, expected: text(orderId) }], variables: [], mode: "executionsOnly" });
