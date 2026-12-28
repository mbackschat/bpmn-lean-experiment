/** The model whose external tasks the example Worker serves (`examples/effect-worker`), as an outsider would write it. */
import type { JsonValue } from "../../src/port.ts";
import { flows, model, user } from "./service-tasks.ts";

const external = (id: string, topic: string, inputs = ""): string =>
  `<bpmn:serviceTask id="${id}" camunda:type="external" camunda:topic="${topic}">${inputs === "" ? "" : `<bpmn:extensionElements><camunda:inputOutput>${inputs}</camunda:inputOutput></bpmn:extensionElements>`}</bpmn:serviceTask>`;

/** Prints a report, charges a card and, should the bank decline it, waits in `Ask` for another one; `Done` comes after a charge. */
export const exampleModel = (card: string): Promise<JsonValue> => model(
  external("Report", "print-report"), external("Charge", "charge-card", `<camunda:inputParameter name="card">${card}</camunda:inputParameter>`),
  `<bpmn:boundaryEvent id="Declined" attachedToRef="Charge"><bpmn:errorEventDefinition/></bpmn:boundaryEvent>`, user("Ask"), user("Done"), `<bpmn:endEvent id="E2"/>`,
  flows(["Start", "Report"], ["Report", "Charge"], ["Charge", "Done"], ["Done", "End"], ["Declined", "Ask"], ["Ask", "E2"]));
