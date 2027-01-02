/** Told an error that its catcher answers with a value, so that nobody else hears of it. */
export type FailureReport = (error: unknown) => void;

/** `report`, except that a report that fails changes nothing for the caller. */
export function guardedFailureReport(report: FailureReport): FailureReport {
  return (error) => {
    try {
      report(error);
    } catch {
      // What the caller answers must not depend on whether its log can be written.
    }
  };
}

/** Delivers the events of `outbox` beside an action. A delivery that fails is told and keeps no action: what it did not deliver stays in the outbox, and only a look at the history needs it. */
export async function deliverBesideAction(outbox: Readonly<{ reconcileAll(): Promise<void> }>, report: FailureReport): Promise<void> {
  try {
    await outbox.reconcileAll();
  } catch (error: unknown) {
    guardedFailureReport(report)(error);
  }
}
