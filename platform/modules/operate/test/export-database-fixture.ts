/** A stand-in database that answers the statements of an export from a history in memory, as PostgreSQL would. */
import type { CommittedTransitionBatch, ExecutionHistoryGap } from "@bpmn-lean/platform-contracts";

import { asAnswered, exportColumns, headAt, rowsOf } from "./projection-rows-fixture.ts";
import type { Row } from "./projection-rows-fixture.ts";

export type StoredHistory = Readonly<{
  batches: readonly CommittedTransitionBatch[];
  headRevision: number;
  gaps?: readonly ExecutionHistoryGap[];
  /** Columns of the instance that differ from a healthy one's. */
  instance?: Row;
}>;

export function exportDatabase({ batches, headRevision, gaps = [], instance = {} }: StoredHistory) {
  /** What the tables hold, which a test changes while a download is under way. */
  const stored = [...batches];
  /** Changes of the columns of the batch that starts at a revision. */
  const damage = new Map<number, Row>();
  /** The revision from which each portion was asked. */
  const portions: number[] = [];
  const execution_gaps = gaps.map((gap) => ({
    after_revision: String(gap.afterRevision), through_revision: String(gap.throughRevision),
    noticed_at_epoch_ms: String(gap.noticedAtEpochMs), early: gap.early === true,
  }));
  const rows = (selected: readonly CommittedTransitionBatch[], changed: Row) => asAnswered(rowsOf(selected, { ...headAt(headRevision), execution_gaps, ...changed }))
    .map((row) => ({ ...row, ...damage.get(Number(row.from_revision ?? -1)) }));
  const query = async ({ text, values = [] }: Readonly<{ text: string; values?: readonly unknown[] }>) => {
    if (text.includes("AS export_size")) {
      return { rows: rows([], { ...exportColumns(stored.filter(({ fromRevision }) => fromRevision < headRevision)), ...instance }) };
    }
    if (text.includes("from_revision < $3")) {
      const [, from, below, limit] = values as readonly [unknown, number, number, number];
      portions.push(from);
      const selected = stored.filter(({ fromRevision }) => fromRevision >= from && fromRevision < below).slice(0, limit);
      return { rows: selected.length === 0 ? [] : rows(selected, instance) };
    }
    return { rows: rows(stored, instance) };
  };
  return { runtime: { query } as never, stored, damage, portions };
}
