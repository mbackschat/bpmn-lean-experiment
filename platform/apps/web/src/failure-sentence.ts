/** What a failed request is told as, ended so that another sentence can follow: a browser's own words have no full stop. */
export function failureSentence(cause: unknown): string {
  const message = cause instanceof Error ? cause.message : "Unknown platform failure";
  return /[.!?]$/u.test(message) ? message : `${message}.`;
}
