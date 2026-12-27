import { renderFailure, writeRenderedFailure, writeToStderr } from "./failure-line.js";

/** How long a failure stays untold after its line, so that an engine that is down for hours does not fill the log. */
const quietMs = 5 * 60_000;

/** How many different failures of one family are told apart at a time; any further ones share one line. */
const failuresPerFamily = 16;

type Told = { atMs: number; untold: number };

type FamilyFailures = Readonly<{ known: Map<string, Told>; others: Told }>;

export type FailureReporterOptions = Readonly<{
  writeLine?: (line: string) => void;
  /** Milliseconds of a clock that never goes back. */
  now?: () => number;
}>;

/** Never throws, so that a failing report cannot change the outcome it reports on. */
export type FailureReporter<Family extends string = string> = (family: Family, error: unknown) => void;

/**
 * Tells failures that somebody answered with a value and will meet again. The same failure of a family, by class, listed
 * code and first location, has one line in five minutes, and its next line says how many were not told since.
 *
 * What is remembered is bounded: when a family has more different failures than it tells apart, those whose five minutes
 * are over make room, and the rest share one line in five minutes, with the number of others that were not told.
 */
export function createFailureReporter<Family extends string = string>(
  event: string,
  { writeLine = writeToStderr, now = () => performance.now() }: FailureReporterOptions = {},
): FailureReporter<Family> {
  const families = new Map<Family, FamilyFailures>();
  return (family, error) => {
    try {
      const rendered = renderFailure(error);
      const nowMs = now();
      const { known, others } = failuresOf(families, family);
      const failure = JSON.stringify([rendered.name, rendered.code, rendered.errcode, rendered.stack?.[0]]);
      if (!known.has(failure) && known.size >= failuresPerFamily) makeRoom(known, others, nowMs);
      const own = known.get(failure) ?? (known.size < failuresPerFamily ? neverTold() : null);
      if (own !== null) known.set(failure, own);
      const told = own ?? others;
      if (nowMs - told.atMs < quietMs) {
        told.untold += 1;
        return;
      }
      const count = own === null ? { others: told.untold } : told.untold === 0 ? {} : { repeated: told.untold };
      told.atMs = nowMs;
      told.untold = 0;
      writeRenderedFailure({ event, family, ...count }, rendered, writeLine);
    } catch {
      // A failure that cannot be told must not become one of the work it was met in.
    }
  };
}

function neverTold(): Told {
  return { atMs: Number.NEGATIVE_INFINITY, untold: 0 };
}

function failuresOf<Family extends string>(families: Map<Family, FamilyFailures>, family: Family): FamilyFailures {
  const failures = families.get(family) ?? { known: new Map<string, Told>(), others: neverTold() };
  families.set(family, failures);
  return failures;
}

function makeRoom(known: Map<string, Told>, others: Told, nowMs: number): void {
  for (const [failure, { atMs, untold }] of known) {
    if (nowMs - atMs < quietMs) continue;
    others.untold += untold;
    known.delete(failure);
  }
}
