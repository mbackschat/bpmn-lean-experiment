/** The model whose external tasks the example Worker serves (`examples/effect-worker`), as an outsider would write it. */
import type { JsonValue } from "../../src/port.ts";
import { flows, model, user } from "./service-tasks.ts";

const external = (id: string, topic: string, inputs = ""): string =>
  `<bpmn:serviceTask id="${id}" camunda:type="external" camunda:topic="${topic}">${inputs === "" ? "" : `<bpmn:extensionElements><camunda:inputOutput>${inputs}</camunda:inputOutput></bpmn:extensionElements>`}</bpmn:serviceTask>`;

/** Prints a report, charges the card for the order and, should the bank decline it, waits in `Ask` for another one; `Done` comes after a charge. */
export const exampleModel = (): Promise<JsonValue> => model(
  external("Report", "print-report"),
  external("Charge", "charge-card", ["order", "card"].map((name) => `<camunda:inputParameter name="${name}">\${${name}}</camunda:inputParameter>`).join("")),
  `<bpmn:boundaryEvent id="Declined" attachedToRef="Charge"><bpmn:errorEventDefinition/></bpmn:boundaryEvent>`, user("Ask"), user("Done"), `<bpmn:endEvent id="E2"/>`,
  flows(["Start", "Report"], ["Report", "Charge"], ["Charge", "Done"], ["Done", "End"], ["Declined", "Ask"], ["Ask", "E2"]));

/** The variables such an instance starts with. */
export const orderOf = (order: string, card: string): JsonValue[] =>
  [["card", card], ["order", order]].map(([name, value]) => ({ name: name!, value: { kind: "string", value: value! } }));
