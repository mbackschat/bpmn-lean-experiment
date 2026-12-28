/**
 * Two handlers for the external tasks of a model, by the names of their topics. They import nothing but the contract, so a test can
 * call them without Temporal.
 */
import { EffectResultKind, type Binding, type EffectHandler, type EffectRegistration } from "@bpmn-lean/effect-handlers";

/** What every `camunda:type="external"` task asks by; its operation is the task's topic. */
const externalTask = "urn:bpmn-lean:effect-protocol:camunda-external-task-v1";
const pages = 4;

/** How far the attempt before this one came. A heartbeat's details are whatever an earlier release left, so they are checked. */
function pagesPrinted(details: unknown): number {
  const page = typeof details === "object" && details !== null && "page" in details ? details.page : 0;
  return Number.isSafeInteger(page) ? page as number : 0;
}

/**
 * Prints a report page by page and says after each how far it is, so an attempt that follows an error or a lost Worker goes on
 * there. The printer fails once on purpose: an error thrown here is no failure of the process yet, the handler is called again.
 */
const printReport: EffectHandler = async ({ occurrence }, { cancellationSignal, heartbeat, heartbeatDetails }) => {
  const before = pagesPrinted(heartbeatDetails);
  for (let page = before + 1; page <= pages; page += 1) {
    cancellationSignal.throwIfAborted();
    console.log(`${occurrence.elementId}: page ${String(page)} of ${String(pages)}`);
    heartbeat({ page });
    if (before === 0 && page === 2) throw new Error("the printer is out of paper");
  }
  return { kind: EffectResultKind.Success, outputs: [] };
};

const textOf = (values: readonly Binding[], name: string): string | null => {
  const value = values.find((binding) => binding.name === name)?.value;
  return typeof value === "object" && value !== null && "value" in value && typeof value.value === "string" ? value.value : null;
};

/**
 * Charges a card. A card that the bank declines is an answer and no error: the process goes on where its model catches the code.
 * A real one hands the idempotency key to the bank, since it may be called again after the bank has charged the card.
 */
const chargeCard: EffectHandler = async (request, { idempotencyKey }) => {
  if (textOf(request.arguments, "card") === "expired") {
    return { kind: EffectResultKind.BusinessFailure, code: "card-declined", message: "the card has expired", outputs: [] };
  }
  console.log(`${request.occurrence.elementId}: charged under ${idempotencyKey}`);
  return { kind: EffectResultKind.Success, outputs: [] };
};

export const handlers: readonly EffectRegistration[] = [
  { protocol: externalTask, operation: "print-report", handler: printReport },
  { protocol: externalTask, operation: "charge-card", handler: chargeCard },
];
