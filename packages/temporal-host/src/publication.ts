/**
 * Publication derived from the kernel journal, the state relation the host preserves
 * ([architecture](../../../docs/kernel/ARCHITECTURE-SPEC.md#temporal-hosting-and-refinement-preflight)).
 *
 * Every micro-step of a committed input is one revision, numbered across the whole Workflow chain. Each input yields
 * an execution batch, one transition per micro-step with its cause as role, and a flow-node-occurrence batch over the
 * same revisions holding the micro-steps that started, ended, held (Ready) or activated occurrences or began process
 * instances, empty when none did, so both
 * publications page in step. Occurrences keep the kernel's `OccurrenceKey` as their identity; revisions only position them. A Run
 * retains the batches it published; the cursor alone crosses Continue-As-New, so a reader asking for a revision before
 * the Run's first is told it is a gap.
 */
import { canonicalBytes, chainCapacity } from "./capacity.js";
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
   * The canonical bytes of each input's two batches together, in step with `execution`: exact up to the batch bound,
   * past it only some figure above the bound (`appendJournal`), which no committed input has.
   */
  readonly batchBytes: readonly number[];
  /** Their sum: what the Run retains, which its rollover trigger bounds. */
  readonly retainedBytes: number;
}

export function openLog(cursor: PublicationCursor): PublicationLog {
  return { base: cursor.revision, cursor, execution: [], occurrences: [], batchBytes: [], retainedBytes: 0 };
}

/** The bytes the last input's batches took together, 0 when its journal was empty and it appended none. */
export function lastBatchBytes(before: PublicationLog, after: PublicationLog): number {
  return after.batchBytes.slice(before.batchBytes.length).reduce((sum, bytes) => sum + bytes, 0);
}

type Part = readonly [Batch<ExecutionTransition>, Batch<OccurrenceTransition>, bytes: number];

/**
 * The input `commandId`'s pairs of batches: each ends between two micro-steps and holds as many as fit into the batch bound,
 * at least one. Once they pass the bound of a whole input the rest is left out, since such an input is refused.
 */
function parts(commandId: string, fromRevision: number, execution: readonly ExecutionTransition[], occurrences: readonly OccurrenceTransition[]): readonly Part[] {
  const found: Part[] = [];
  let [from, next, sum] = [fromRevision, 0, 0];
  let [steps, facts, members]: [ExecutionTransition[], OccurrenceTransition[], number] = [[], [], 0];
  const range = (through: number) => ({ commandId, fromRevision: from, throughRevision: through });
  const frame = (through: number): number => 2 * canonicalBytes({ ...range(through), transitions: [] });
  // The widest a part's frame can be, once for all steps.
  const widest = frame(fromRevision + execution.length) + 2 * String(fromRevision + execution.length).length;
  const commas = (stepCount: number, factCount: number): number => Math.max(0, stepCount - 1) + Math.max(0, factCount - 1);
  const close = (through: number): void => {
    const bytes = frame(through) + members + commas(steps.length, facts.length);
    found.push([{ ...range(through), transitions: steps }, { ...range(through), transitions: facts }, bytes]);
    sum += bytes;
    [from, steps, facts, members] = [through, [], [], 0];
  };
  for (const step of execution) {
    const fact = occurrences[next]?.revision === step.revision ? occurrences[next++] : undefined;
    const bytes = canonicalBytes(step) + (fact === undefined ? 0 : canonicalBytes(fact));
    const grown = widest + members + bytes + commas(steps.length + 1, facts.length + (fact === undefined ? 0 : 1));
    if (steps.length > 0 && grown > chainCapacity.publicationBatchBytes) {
      close(step.revision - 1);
      if (sum > chainCapacity.inputPublicationBytes) return found;
    }
    steps.push(step);
    if (fact !== undefined) facts.push(fact);
    members += bytes;
  }
  close(fromRevision + execution.length);
  return found;
}

/** The log with the input `commandId`'s batches appended, in parts; an input past its bound is measured only past it. */
export function appendJournal(log: PublicationLog, commandId: string, journal: readonly TransitionView[]): PublicationLog {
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
  const throughRevision = fromRevision + journal.length;
  const added = parts(commandId, fromRevision, execution, occurrences);
  return {
    base: log.base,
    cursor: { revision: throughRevision, sourceTypes: [...sourceTypes] },
    execution: [...log.execution, ...added.map(([steps]) => steps)],
    occurrences: [...log.occurrences, ...added.map(([, facts]) => facts)],
    batchBytes: [...log.batchBytes, ...added.map(([, , bytes]) => bytes)],
    retainedBytes: added.reduce((sum, [, , bytes]) => sum + bytes, log.retainedBytes),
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
 * The first `limit` inputs' batches with revisions after `afterRevision`, cut to the largest complete prefix whose page
 * stays within the Query bound; a batch is never split. The batch bound keeps one input's batches far below the Query
 * bound, so a page always holds at least one.
 */
export function readPage(log: PublicationLog, afterRevision: number, limit: number): PublicationPage {
  if (afterRevision < log.base) return { kind: PageKind.Gap, retainedAfterRevision: log.base };
  const first = log.execution.findIndex((batch) => batch.throughRevision > afterRevision);
  const empty = { kind: PageKind.Available, headRevision: log.cursor.revision, execution: [], occurrences: [] } as const;
  if (first < 0) return empty;
  let bytes = canonicalBytes(empty);
  let end = first;
  while (end < log.execution.length && end - first < limit) {
    // Each further input adds its two batches and, past the first, a comma in each list.
    const added = (log.batchBytes[end] ?? 0) + (end > first ? 2 : 0);
    if (end > first && bytes + added > chainCapacity.queryBytes) break;
    bytes += added;
    end += 1;
  }
  return { ...empty, execution: log.execution.slice(first, end), occurrences: log.occurrences.slice(first, end) };
}
