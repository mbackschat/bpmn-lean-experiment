/** How the data of deleted instances is cleared, in all modules and both action histories, a bounded part in each transaction. */
import { DeletionObstacle } from "@bpmn-lean/platform-contracts";
import { historyRows } from "@bpmn-lean/platform-audit";
import { definitionsRows, emptyNotes, withdrawNotes } from "@bpmn-lean/platform-definitions";
import {
  bringOperateBack, holdBack, instancesWithMessages, noteClearingBegan, operateRegistrationTables, operateRows, OperatePostgresqlRecoveryFamily,
  pickInstancesToClear, readDeletionInForce, removeOperateRegistrations, sentMessageRows, settleOperateRecords,
} from "@bpmn-lean/platform-operate";
import type { InstanceToClear } from "@bpmn-lean/platform-operate";
import type { PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";
import { dropLeases, readingRows } from "@bpmn-lean/platform-recovery-runtime";
import type { InstanceRows } from "@bpmn-lean/platform-recovery-runtime";
import { bringWorkBack, removeWorkRegistrations, settleWorkRecords, workRegistrationTables, workRows } from "@bpmn-lean/platform-work";

import { holdBackFor, obstaclesOf } from "./deletion-decision.js";
import type { PickOfInstances } from "./deletion-decision.js";
import { RecoveryWorkerFamily } from "./family-loops.js";

type Session = Pick<PostgresqlSession, "query">;

/** The most that one transaction removes. An ordinary instance has some eighty rows. */
const clearedAtOnce = { instances: 50, rows: 5_000, bytes: 16_777_216 } as const;
/**
 * The part of it for the begun instance that was decided on first, which one with very many rows is sooner or later, and the same for the others while fewer than
 * `begunAtMost` are begun. Those with very many rows so hold up no others. And up to fifty ordinary ones that just did not fit into the last transaction take
 * nothing from the first: with one share for all, 300,000 rows would take up to 3,118 transactions and not 301, depending on the size of the others (calculated, 2027-01-02).
 */
const shareOfBegun = 1 / 5;
/** From so many begun instances on they alone are cleared, so that their number does not grow. */
const begunAtMost = 10;
/** With fewer rows left than this, no further instances are begun. */
const leastForOthers = 1_000;
/** As long as the clearing is so far behind, nothing more is decided: whoever turns the deletion off gets back what was not begun. */
const behindAtMostMs = 600_000;

/** What is removed of an instance but its registrations, in the order in which the foreign keys let it go. */
const rowsInOrder = (retentionMs: number | null): readonly InstanceRows[] => [readingRows, ...historyRows, ...operateRows, ...workRows, ...definitionsRows, sentMessageRows(retentionMs)];

/**
 * Every table whose rows are removed with their instance. The registrations of both lists go last, as they say that the instance was deleted; of the
 * row of its start the note stays until `removeOldNotes`. A table that is missing here keeps what it has of an instance for good.
 */
export const clearedTables: readonly string[] = [...rowsInOrder(null).flatMap(({ tables }) => tables), "recovery_leases", "action_history_damage", ...workRegistrationTables, ...operateRegistrationTables];

export type Cleared = Readonly<{
  /** How many instances are gone whole, came back, and were held back. */
  cleared: number; cameBack: number; heldBack: number;
  /** Those of which the log is to say that their entries disagree. */
  disagreeing: readonly string[];
  rows: number;
  /** Whether more may be found at once. */
  hasMore: boolean;
  /** Whether the clearing keeps up, so that more may be decided on. */
  keepsUp: boolean;
}>;

class Budget {
  #rows: number;
  #bytes: number;

  constructor(part = 1) {
    this.#rows = clearedAtOnce.rows * part;
    this.#bytes = clearedAtOnce.bytes * part;
  }

  get rows(): number {
    return this.#rows;
  }

  get bytes(): number {
    return this.#bytes;
  }

  get isSpent(): boolean {
    return this.#rows < 1 || this.#bytes < 1;
  }

  share(instances: number): Readonly<{ rows: number; bytes: number }> {
    return { rows: Math.max(1, Math.floor(this.#rows / instances)), bytes: Math.max(1, Math.floor(this.#bytes / instances)) };
  }

  take({ rows, bytes }: Readonly<{ rows: number; bytes: number }>): void {
    this.#rows -= rows;
    this.#bytes -= bytes;
  }
}

/**
 * Clears deleted instances in the transaction of `session`: those whose hour is over, and further those that were begun. An instance that has more rows
 * than its share is left begun and goes on the next time, while the others beside it go whole. Where the deletion is off, or the version of an instance keeps
 * it longer by now, one that was not begun comes back as it was. `retentionMs` is for how long Temporal keeps an ended Run, `null` where nobody knows.
 */
export async function clearDeletions(session: Session, { only, except, onPicked, retentionMs }: PickOfInstances & Readonly<{ retentionMs: number | null }>): Promise<Cleared> {
  const inForce = await readDeletionInForce(session);
  const { begun, whole, behindMs } = await pickInstancesToClear(session, { inForce, limit: clearedAtOnce.instances, only, except });
  onPicked([...begun, ...whole].map(({ key }) => key));
  const budget = new Budget();
  let [cleared, heldBack] = [0, 0];
  const finish = async (keys: readonly string[]) => {
    const done = await finishInstances(session, keys, retentionMs);
    cleared += done.cleared;
    heldBack += done.heldBack;
  };
  let left = 0;
  if (begun.length > 0) {
    const clearPart = async (keys: readonly string[], part: Budget) => {
      const before = { rows: part.rows, bytes: part.bytes };
      const done = keys.length === 0 ? [] : await clearRows(session, keys, part, retentionMs);
      if (part !== budget) budget.take({ rows: before.rows - part.rows, bytes: before.bytes - part.bytes });
      return done;
    };
    const keys = begun.map(({ key }) => key);
    const first = await clearPart(keys.slice(0, 1), new Budget(shareOfBegun));
    const finished = [...first, ...await clearPart(keys.slice(1), begun.length < begunAtMost ? new Budget(shareOfBegun) : budget)];
    left = begun.length - finished.length;
    await finish(finished);
  }
  const back = whole.filter(({ isDue }) => inForce === null || !isDue);
  if (back.length > 0) await bringBack(session, back);
  const due = whole.filter((instance) => !back.includes(instance));
  let disagreeing: readonly string[] = [];
  const isForOthers = begun.length < begunAtMost || budget.rows >= leastForOthers;
  if (due.length > 0 && isForOthers) {
    const held = await obstaclesOf(session, due.map(({ key }) => key), true);
    // On these somebody acted while it was decided on them. They stay deleted for everybody.
    disagreeing = await holdBackFor(session, held);
    const ready = due.flatMap(({ key }) => held.has(key) ? [] : [key]);
    heldBack += held.size;
    if (ready.length > 0) {
      await emptyNotes(session, ready);
      const finished = await clearRows(session, ready, budget, retentionMs);
      const gone = new Set(finished);
      const begins = ready.filter((key) => !gone.has(key));
      if (begins.length > 0) await noteClearingBegan(session, begins);
      left += begins.length;
      await finish(finished);
    }
  }
  // Every start waits for these two rows, which it takes in this order too, so nothing follows them.
  if (back.length > 0) {
    await settleOperateRecords(session, -back.length);
    await settleWorkRecords(session, -back.length);
  }
  return {
    cleared, cameBack: back.length, heldBack, disagreeing, rows: clearedAtOnce.rows - budget.rows,
    hasMore: left > 0 || whole.length === clearedAtOnce.instances || begun.length === clearedAtOnce.instances || (due.length > 0 && !isForOthers),
    keepsUp: behindMs <= behindAtMostMs && left < begunAtMost,
  };
}

/** Removes up to what `budget` has, each instance its share in every table, and answers those of which nothing is left. */
async function clearRows(session: Session, keys: readonly string[], budget: Budget, retentionMs: number | null): Promise<readonly string[]> {
  let going = keys;
  for (const part of rowsInOrder(retentionMs)) {
    if (going.length === 0 || budget.isSpent) return [];
    const { rows, bytes, unfinished } = await part.clear(session, going, budget.share(going.length));
    budget.take({ rows, bytes });
    if (unfinished.size > 0) going = going.filter((key) => !unfinished.has(key));
  }
  return going;
}

/** Removes the registrations of instances of which nothing else is left, but of those that the answer to a Message names which has to stay. */
async function finishInstances(session: Session, keys: readonly string[], retentionMs: number | null): Promise<Readonly<{ cleared: number; heldBack: number }>> {
  if (keys.length === 0) return { cleared: 0, heldBack: 0 };
  const named = await instancesWithMessages(session, keys, retentionMs);
  if (named.size > 0) {
    await noteClearingBegan(session, [...named.keys()]);
    await holdBack(session, [...named].map(([key, asksAtEpochMs]) => ({ key, obstacle: DeletionObstacle.MessageKept, asksAtEpochMs })));
  }
  const gone = keys.filter((key) => !named.has(key));
  if (gone.length > 0) {
    await dropLeases(session, gone.flatMap((key) => [RecoveryWorkerFamily.InstancesReading, OperatePostgresqlRecoveryFamily.StepStatistics].map((family) => ({ family, itemKey: Buffer.from(key, "hex") }))));
    await removeWorkRegistrations(session, gone);
    await removeOperateRegistrations(session, gone);
  }
  return { cleared: gone.length, heldBack: named.size };
}

async function bringBack(session: Session, instances: readonly InstanceToClear[]): Promise<void> {
  const keys = instances.map(({ key }) => key);
  await withdrawNotes(session, keys);
  await bringOperateBack(session, keys);
  await bringWorkBack(session, keys);
}
