/**
 * Two handlers for the external tasks of a model, by the names of their topics. They import nothing but the contract, so a test can
 * call them without Temporal.
 */
import { EffectResultKind, type Binding, type EffectHandler, type EffectRegistration } from "@bpmn-lean/effect-handlers";

/** What every `camunda:type="external"` task asks by; its operation is the task's topic. */
const externalTask = "urn:bpmn-lean:effect-protocol:camunda-external-task-v1";
const pages = 4;

/** How far an earlier attempt came. A heartbeat's details are whatever an earlier release left, so they are checked. */
function pagesPrinted(details: unknown): number {
  const page = typeof details === "object" && details !== null && "page" in details ? details.page : 0;
  return Number.isSafeInteger(page) ? page as number : 0;
}

/**
 * Prints a report page by page and says after each how far it is. The printer fails once on purpose: an error thrown here is no
 * failure of the process yet, the handler is called again and goes on with the next page. After a lost Worker it may print pages
 * again, since a heartbeat reaches the server only about every 50 seconds.
 */
const printReport: EffectHandler = async ({ occurrence }, { cancellationSignal, heartbeat, heartbeatDetails }) => {
  const before = pagesPrinted(heartbeatDetails);
  for (let page = before + 1; page <= pages; page += 1) {
    // Between two pages it can stop: when its Worker is told to, the next one goes on here.
    cancellationSignal.throwIfAborted();
    console.log(`${occurrence.elementId}: page ${String(page)} of ${String(pages)}`);
    heartbeat({ page });
    if (before === 0 && page === 2) throw new Error("the printer is out of paper");
  }
  return { kind: EffectResultKind.Success, outputs: [] };
};

/** The text of the variable `name`, which arrives in the form that an output has below. */
const textOf = (values: readonly Binding[], name: string): string | null => {
  const value = values.find((binding) => binding.name === name)?.value;
  return typeof value === "object" && value !== null && "value" in value && typeof value.value === "string" ? value.value : null;
};

/** Stands for a bank that charges each payment reference once, and answers a repeated one with the receipt it gave before. */
const receipts = new Map<string, string>();
async function charge(reference: string): Promise<string> {
  const known = receipts.get(reference);
  if (known !== undefined) return known;
  const receipt = `receipt-${reference}`;
  receipts.set(reference, receipt);
  console.log(`charged ${reference}`);
  return receipt;
}

/**
 * Charges an order, which is paid once. The bank gets the order's number to know a repetition by, however late it comes, never the `idempotencyKey`: that is another one in
 * the next run of the step, after five errors or a repaired incident, and the bank would charge the order twice. Nor does it get
 * the `cancellationSignal`, which would break the request off at every deployment and leave open whether the bank had charged.
 */
const chargeCard: EffectHandler = async ({ arguments: given }) => {
  const order = textOf(given, "order");
  // Without an order no further call can do better, so this run ends at once.
  if (order === null) return { kind: EffectResultKind.TechnicalFailure };
  // A declined card is an answer and no error: the process goes on where its model catches the code.
  if (textOf(given, "card") === "expired") {
    return { kind: EffectResultKind.BusinessFailure, code: "card-declined", message: "the card has expired", outputs: [] };
  }
  return { kind: EffectResultKind.Success, outputs: [{ name: "receipt", value: { kind: "string", value: await charge(order) } }] };
};

export const handlers: readonly EffectRegistration[] = [
  { protocol: externalTask, operation: "print-report", handler: printReport },
  { protocol: externalTask, operation: "charge-card", handler: chargeCard },
];
