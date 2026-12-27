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
