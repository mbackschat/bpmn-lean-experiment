/**
 * Publication derived from the kernel journal, the state relation the host preserves
 * ([architecture](../../../docs/kernel/ARCHITECTURE-SPEC.md#temporal-hosting-and-refinement-preflight)).
 *
 * Every micro-step of a committed input is one revision, numbered across the whole Workflow chain. Each input yields one
 * pair of batches or several (`pairsOf`): an execution batch, one transition per micro-step with its cause as role, and a
 * flow-node-occurrence batch over the same revisions holding the micro-steps that started, ended, held (Ready) or activated
 * occurrences or began process instances, empty when none did, so both publications page in step. A page may end between two
 * pairs of one input. The input begins at the micro-step whose role is `input`; it is complete where the next one begins or
 * the head is reached. Occurrences keep the kernel's `OccurrenceKey` as their identity; revisions only position them. A Run
 * retains the batches it published; the cursor alone crosses Continue-As-New, so a reader asking for a revision before
 * the Run's first is told it is a gap.
 */
import { canonicalBytes, chainCapacity, publishesTooMuch } from "./capacity.js";
import type { CauseView, DroppedView, EndedView, InstanceView, OccurrenceKey, StartedView, TransitionView } from "./port.js";

/**
 * Where numbering stands, and the source type each published element began with: a micro-step can act on an element
 * that began in an earlier input (a join's later arrival, an idle Scope's completion).
 */
export interface PublicationCursor {
  readonly revision: number;
  readonly sourceTypes: readonly (readonly [string, string])[];
}

export const initialCursor: PublicationCursor = { revision: 0, sourceTypes: [] };

export interface ExecutionTransition {
  readonly revision: number;
  readonly role: CauseView;
  readonly element: string | null;
  readonly sourceType: string | null;
}

/** `ready`, `activated`, `instances` and `dropped` are absent when the micro-step has none, as the kernel's journal omits them. */
export interface OccurrenceTransition {
  readonly revision: number;
  readonly started: readonly StartedView[];
  readonly ended: readonly EndedView[];
  readonly ready?: readonly OccurrenceKey[];
  readonly activated?: readonly OccurrenceKey[];
  readonly instances?: readonly InstanceView[];
  readonly dropped?: readonly DroppedView[];
}

export interface Batch<T> {
  readonly commandId: string;
  readonly fromRevision: number;
  readonly throughRevision: number;
  readonly transitions: readonly T[];
}

export interface PublicationLog {
  /** The revision the Run began after; earlier revisions belong to previous Runs. */
  readonly base: number;
  readonly cursor: PublicationCursor;
  readonly execution: readonly Batch<ExecutionTransition>[];
  readonly occurrences: readonly Batch<OccurrenceTransition>[];
  /**
   * The canonical bytes of each pair, in step with `execution`. Of an input that is refused only the first pairs are there,
   * enough to show it (`publishesTooMuch`).
   */
  readonly batchBytes: readonly number[];
  /** Their sum: what the Run retains, which its rollover trigger bounds. */
  readonly retainedBytes: number;
}

export function openLog(cursor: PublicationCursor): PublicationLog {
  return { base: cursor.revision, cursor, execution: [], occurrences: [], batchBytes: [], retainedBytes: 0 };
}

/** What the last input's batches measure: all of them, and the largest pair. Both are 0 when its journal was empty and it appended none. */
export function lastInputBytes(before: PublicationLog, after: PublicationLog): { readonly all: number; readonly largestPair: number } {
  const pairs = after.batchBytes.slice(before.batchBytes.length);
  return { all: pairs.reduce((sum, bytes) => sum + bytes, 0), largestPair: pairs.reduce((most, bytes) => Math.max(most, bytes), 0) };
}

/** An execution batch, the occurrence batch over the same revisions and the canonical bytes of both. */
interface Pair {
  readonly execution: Batch<ExecutionTransition>;
  readonly occurrences: Batch<OccurrenceTransition>;
  readonly bytes: number;
}

/**
 * The pairs of batches of one input, which cover its revisions without a gap. A pair ends before the micro-step that would take
 * it past the batch bound, so a micro-step stays whole, also one that is over the bound by itself. The cut depends on the
 * input alone, so a replay and each reader meet the same pairs.
 *
 * The bytes are counted transition by transition, and no pair follows one that shows that the input is refused: serializing all
 * of an input far past its bound only to compare it was most of the host's time on such a one
 * (`automatic-loop-tail-at-closure-bound`, 2.6 MB, 2026-11-24).
 */
function pairsOf(commandId: string, afterRevision: number, execution: readonly ExecutionTransition[], occurrences: readonly OccurrenceTransition[], cancels: boolean): readonly Pair[] {
  const pairs: Pair[] = [];
  let [all, factsRead] = [0, 0];
  let [from, steps, facts, content] = [afterRevision, [] as ExecutionTransition[], [] as OccurrenceTransition[], 0];
  const batch = <T>(throughRevision: number, transitions: readonly T[]): Batch<T> => ({ commandId, fromRevision: from, throughRevision, transitions });
  const framed = (): number => 2 * (canonicalBytes(batch(0, [])) - 1);
  let frame = framed();
  const measured = (throughRevision: number): number => frame + 2 * String(throughRevision).length + content;
  const close = (throughRevision: number): void => {
    const pair = { execution: batch(throughRevision, steps), occurrences: batch(throughRevision, facts), bytes: measured(throughRevision) };
    pairs.push(pair);
    all += pair.bytes;
    [from, steps, facts, content] = [throughRevision, [], [], 0];
    frame = framed();
  };
  for (const step of execution) {
    const { revision } = step;
    const fact = occurrences[factsRead]?.revision === revision ? occurrences[factsRead] : undefined;
    const alone = canonicalBytes(step) + (fact === undefined ? 0 : canonicalBytes(fact));
    // The commas that part it from what the pair holds already.
    const added = alone + (steps.length > 0 ? 1 : 0) + (fact !== undefined && facts.length > 0 ? 1 : 0);
    if (steps.length > 0 && measured(revision) + added > chainCapacity.publicationBatchBytes) {
      close(revision - 1);
      if (publishesTooMuch({ batchBytes: all, largestPairBytes: pairs.at(-1)!.bytes, cancels })) return pairs;
      content = alone;
    } else content += added;
    steps.push(step);
    if (fact !== undefined) {
      facts.push(fact);
      factsRead += 1;
    }
  }
  close(afterRevision + execution.length);
  return pairs;
}

/** The log with the pairs of batches appended of the input `commandId`, which `cancels` its instance or not. */
export function appendJournal(log: PublicationLog, commandId: string, journal: readonly TransitionView[], cancels = false): PublicationLog {
  if (journal.length === 0) return log;
  const sourceTypes = new Map(log.cursor.sourceTypes);
  const fromRevision = log.cursor.revision;
  const execution: ExecutionTransition[] = [];
  const occurrences: OccurrenceTransition[] = [];
  journal.forEach((transition, index) => {
    const revision = fromRevision + index + 1;
    for (const fact of transition.started) sourceTypes.set(fact.occurrence.elementId, fact.sourceType);
    execution.push({
      revision,
      role: transition.cause,
      element: transition.element,
      sourceType: transition.element === null ? null : sourceTypes.get(transition.element) ?? null,
    });
    const ready = transition.ready ?? [];
    const activated = transition.activated ?? [];
    const instances = transition.instances ?? [];
    const dropped = transition.dropped ?? [];
    if (transition.started.length > 0 || transition.ended.length > 0 || ready.length > 0 || activated.length > 0 ||
        instances.length > 0 || dropped.length > 0) {
      occurrences.push({
        revision, started: transition.started, ended: transition.ended,
        ...(ready.length === 0 ? {} : { ready }), ...(activated.length === 0 ? {} : { activated }),
        ...(instances.length === 0 ? {} : { instances }), ...(dropped.length === 0 ? {} : { dropped }),
      });
    }
  });
  const pairs = pairsOf(commandId, fromRevision, execution, occurrences, cancels);
  return {
    base: log.base,
    cursor: { revision: fromRevision + journal.length, sourceTypes: [...sourceTypes] },
    execution: [...log.execution, ...pairs.map((pair) => pair.execution)],
    occurrences: [...log.occurrences, ...pairs.map((pair) => pair.occurrences)],
    batchBytes: [...log.batchBytes, ...pairs.map(({ bytes }) => bytes)],
    retainedBytes: pairs.reduce((sum, { bytes }) => sum + bytes, log.retainedBytes),
  };
}

export enum PageKind {
  Available = "available",
  Gap = "gap",
}

export type PublicationPage =
  | {
      readonly kind: PageKind.Available;
      readonly headRevision: number;
      readonly execution: readonly Batch<ExecutionTransition>[];
      readonly occurrences: readonly Batch<OccurrenceTransition>[];
    }
  | { readonly kind: PageKind.Gap; readonly retainedAfterRevision: number };

/**
 * The first `limit` pairs of batches with revisions after `afterRevision`, cut to the largest complete prefix whose page
 * stays within the Query bound; a batch is never split. The batch bound keeps a pair far below the Query bound; one of a
 * cancellation may be over it and then goes alone. So a page always holds at least one.
 */
export function readPage(log: PublicationLog, afterRevision: number, limit: number): PublicationPage {
  if (afterRevision < log.base) return { kind: PageKind.Gap, retainedAfterRevision: log.base };
  const first = log.execution.findIndex((batch) => batch.throughRevision > afterRevision);
  const empty = { kind: PageKind.Available, headRevision: log.cursor.revision, execution: [], occurrences: [] } as const;
  if (first < 0) return empty;
  let bytes = canonicalBytes(empty);
  let end = first;
  while (end < log.execution.length && end - first < limit) {
    // Each further pair adds its two batches and, past the first, a comma in each list.
    const added = (log.batchBytes[end] ?? 0) + (end > first ? 2 : 0);
    if (end > first && bytes + added > chainCapacity.queryBytes) break;
    bytes += added;
    end += 1;
  }
  return { ...empty, execution: log.execution.slice(first, end), occurrences: log.occurrences.slice(first, end) };
}
