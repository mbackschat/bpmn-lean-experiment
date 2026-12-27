/**
 * How many rows a history of recorded actions shows. A row is an audit event: one action leaves an event when it is
 * reserved and one for each outcome it reaches, so the rows are never counted as actions.
 */
export function recordedEventCountText(count: number): string {
  return `${count} recorded ${count === 1 ? "event" : "events"} shown.`;
}
