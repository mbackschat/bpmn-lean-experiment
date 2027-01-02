/**
 * Does `work` and answers it, or answers `late` once the person whose request asked for it must be told something. `work` goes on then, so
 * whoever gives it must need nobody for its end. Where no person waits, or none any more, `work` has all the time it takes. It is told the
 * moment (`Date.now()`) from which on `late` is the answer, `Infinity` where there is none.
 */
export type InPersonsTime = <Answer>(work: (untilEpochMs: number) => Promise<Answer>, late: () => Answer) => Promise<Answer>;

/** For work that no person waits for, as that of a recovery Worker, which has limits of its own. */
export const withoutPerson: InPersonsTime = async (work) => await work(Infinity);
