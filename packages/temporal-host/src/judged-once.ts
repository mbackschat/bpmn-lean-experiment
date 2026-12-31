/**
 * Hands what an Update's validator judged to its handler, so that the kernel takes each input once.
 *
 * The SDK runs an Update's validator and its handler up to the handler's first `await` in one job (1.27.0, `internals.ts`,
 * `doUpdate`), so the handler that follows a validator which let its Update through finds everything as the validator left it.
 * That is checked all the same and not relied on: a judgement counts only for the Update, the instant and the state it was made
 * for. A replay runs no validator, so there the handler judges by itself. It comes to the same, since the judgement depends on
 * nothing else, and the history shows no difference. Whoever counts what a Run judged must not count a validator's judgement:
 * a replay would count less.
 */
export interface JudgedOnce<T> {
  /** For the validator, as the last thing it does: what it refuses has no handler. */
  readonly keep: (judged: T) => void;
  /** For the handler: what the validator of the same Update judged of the present state, `null` for none. It is given once. */
  readonly take: () => T | null;
}

/** `standsOn` lists the Update under way and all that a judgement depends on, each replaced and never changed in place. */
export function judgedOnce<T>(standsOn: () => readonly unknown[]): JudgedOnce<T> {
  let kept: { readonly judged: T; readonly on: readonly unknown[] } | null = null;
  return {
    keep: (judged) => { kept = { judged, on: standsOn() }; },
    take: () => {
      const last = kept;
      kept = null;
      const now = standsOn();
      return last !== null && last.on.every((part, index) => Object.is(part, now[index])) ? last.judged : null;
    },
  };
}
