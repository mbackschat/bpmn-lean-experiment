/** What the questions of `intake-hangs.ts` say by the limits of `INTAKE-6-FIRST.md`. Never merged. */
export interface Hung { readonly ms: number; readonly word: string; readonly deadlineMs: number }

/** Of those that were not answered, how many held a place for nearly all of their time. */
export function hangWord(questions: readonly Hung[], least = 50): string {
  const without = questions.filter(({ word }) => word !== "answer");
  if (without.length < least) return `SAYS NOTHING: ${String(without.length)} questions without an answer, of ${String(questions.length)}`;
  const share = Math.round(without.filter(({ ms, deadlineMs }) => ms >= 0.9 * deadlineMs).length / without.length * 100);
  const word = share >= 80 ? "HANGS ALL ITS TIME" : share <= 20 ? "IS REFUSED AT ONCE" : "HANGS IN PART";
  return `${word}: ${String(share)} % of ${String(without.length)} without an answer took at least nine tenths of the time they had`;
}
