/** A time with its zone, since an operator compares it with the logs of servers. */
export function momentText(at: Date): string {
  return at.toLocaleString(undefined, { day: "numeric", month: "long", year: "numeric", hour: "2-digit", minute: "2-digit", timeZoneName: "short" });
}
