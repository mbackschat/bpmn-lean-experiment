import { FailureDiagnosis } from "@bpmn-lean/platform-contracts";

import { renderFailure, writeRenderedFailure, writeToStderr } from "./failure-line.js";
import type { RenderedFailure } from "./failure-line.js";

/** How long a failure stays untold after its line, so that an engine that is down for hours does not fill the log. */
const quietMs = 5 * 60_000;

/** How many different failures of one family are told apart at a time; any further ones share one line. */
const failuresPerFamily = 16;

/** How many stored entries that cannot be read are told of one by one; what is told of any further one is limited as every other failure is. */
const entriesToldApart = 1_000;

/** What says of one stored entry that it cannot be read. Every reading of its list meets it again, and it stays so until somebody acts. */
const damagedEntries: ReadonlySet<unknown> = new Set([
  FailureDiagnosis.AuditEventDamaged, FailureDiagnosis.DefinitionEntryDamaged, FailureDiagnosis.DefinitionFileDamaged, FailureDiagnosis.InstanceRecordDamaged, FailureDiagnosis.InstanceReleaseDamaged, FailureDiagnosis.InstanceSearchDamaged,
  FailureDiagnosis.RecordNotUnderstood, FailureDiagnosis.WaitingVersionNameless,
]);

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
 * Tells failures that somebody answered with a value and will meet again. The same failure of a family, by class, diagnosis, listed
 * code and first location, has one line in five minutes, and its next line says how many were not told since.
 *
 * What is remembered is bounded: when a family has more different failures than it tells apart, those whose five minutes
 * are over make room, and the rest share one line in five minutes, with the number of others that were not told.
 *
 * That a stored entry cannot be read has one line of its own for each entry and none after it, whatever family meets it, so that no
 * entry hides another and each is named. So whoever reads a list tells of its damaged entries every time.
 */
export function createFailureReporter<Family extends string = string>(
  event: string,
  { writeLine = writeToStderr, now = () => performance.now() }: FailureReporterOptions = {},
): FailureReporter<Family> {
  const families = new Map<Family, FamilyFailures>();
  const toldEntries = new Set<string>();
  return (family, error) => {
    try {
      const rendered = renderFailure(error);
      const entry = damagedEntryOf(rendered);
      if (entry !== null && toldEntries.has(entry)) return;
      if (entry !== null && toldEntries.size < entriesToldApart) {
        toldEntries.add(entry);
        writeRenderedFailure({ event, family }, rendered, writeLine);
        return;
      }
      const nowMs = now();
      const { known, others } = failuresOf(families, family);
      const failure = JSON.stringify([rendered.name, rendered.message, rendered.code, rendered.errcode, rendered.stack?.[0]]);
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

/** The stored entry that a failure says cannot be read, itself or as its cause; `null` for any other failure. */
function damagedEntryOf(failure: RenderedFailure): string | null {
  for (let one: RenderedFailure | undefined = failure; one !== undefined; one = one.cause) {
    if (damagedEntries.has(one.message)) return JSON.stringify([one.message, one.processInstanceId, one.entry]);
  }
  return null;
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
