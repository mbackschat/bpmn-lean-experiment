import { maximumNamedDeletionChanges } from "@bpmn-lean/platform-contracts";
import type { HistoryDeletionWish } from "@bpmn-lean/platform-contracts";

/** How long a change that lets more be deleted waits, so that a typing error can be undone before anything is lost (owner, 2027-01-01). */
export const deletionWaitsMs = 86_400_000;

/** One change of the setting, in the time of the database. The last one is the setting; without any the deletion is off and has no default. */
export type HistoryDeletionChange = HistoryDeletionWish & Readonly<{
  revision: number;
  actorId: string;
  changedAtEpochMs: number;
  /** From when on ended instances may be deleted, `null` while the deletion is off. */
  deletesFromEpochMs: number | null;
}>;

/** What a recovery Worker counted, each number up to `maximumCountedHistories`. */
export type HistoryDeletionCount = Readonly<{
  countedAtEpochMs: number;
  /** The change of the setting that it was made for, 0 for none. */
  revision: number;
  due: number;
  dueSoon: number;
  notUnderstood: Readonly<{ instances: number; versions: readonly Readonly<{ processId: string; version: number }>[] }>;
  notRead: number;
  notWhole: number;
}>;

export interface HistoryDeletionRepository {
  /** The last changes, the newest first, and the time of the store. */
  changes(limit: number): Promise<Readonly<{ changes: readonly HistoryDeletionChange[]; nowEpochMs: number }>>;
  /** Stores a change unless another one has its number already, and tells whether it did. */
  add(change: HistoryDeletionChange): Promise<boolean>;
  counted(): Promise<HistoryDeletionCount | null>;
}

/**
 * From when on may be deleted after `wish` follows `last`. Whatever lets more go than before waits anew, and nothing at all is deleted until
 * then; whatever lets less go, or nothing, holds at once.
 */
export function deletesFrom(last: HistoryDeletionChange | null, wish: HistoryDeletionWish, nowEpochMs: number): number | null {
  if (!wish.isOn) return null;
  const before = last?.deletesFromEpochMs ?? null;
  return before === null || letsMoreGo(last?.defaultDays ?? null, wish.defaultDays) ? nowEpochMs + deletionWaitsMs : before;
}

function letsMoreGo(before: number | null, after: number | null): boolean {
  return after !== null && (before === null || after < before);
}

export type HistoryDeletionChangeAnswer =
  | Readonly<{ kind: "changed"; change: HistoryDeletionChange }>
  | Readonly<{ kind: "conflict" }>
  | Readonly<{ kind: "notAvailable" }>;

/** The switch for the deletion of ended instances and what it would do. Who may use it is the caller's to decide. */
export class HistoryDeletionService {
  constructor(private readonly options: Readonly<{ repository: HistoryDeletionRepository; canBeTurnedOn: boolean }>) {}

  async read(): Promise<Readonly<{ canBeTurnedOn: boolean; changes: readonly HistoryDeletionChange[]; counted: HistoryDeletionCount | null }>> {
    const { repository, canBeTurnedOn } = this.options;
    const [{ changes }, counted] = await Promise.all([repository.changes(maximumNamedDeletionChanges), repository.counted()]);
    return { canBeTurnedOn, changes, counted };
  }

  /**
   * Makes the change `revision`, which follows the last one that the person saw. Of two people who saw the same one the second gets
   * `conflict`, on whichever server. The same change sent again, as after an answer that was lost, is answered as the first time.
   */
  async change(actorId: string, revision: number, { isOn, defaultDays }: HistoryDeletionWish): Promise<HistoryDeletionChangeAnswer> {
    const { repository, canBeTurnedOn } = this.options;
    if (isOn && !canBeTurnedOn) return { kind: "notAvailable" };
    for (let attempt = 0; attempt < 2; attempt += 1) {
      const { changes: [last = null], nowEpochMs } = await repository.changes(1);
      if (last?.revision === revision) {
        return last.actorId === actorId && last.isOn === isOn && last.defaultDays === defaultDays ? { kind: "changed", change: last } : { kind: "conflict" };
      }
      if ((last?.revision ?? 0) + 1 !== revision) return { kind: "conflict" };
      const change = { revision, actorId, isOn, defaultDays, changedAtEpochMs: nowEpochMs, deletesFromEpochMs: deletesFrom(last, { isOn, defaultDays }, nowEpochMs) };
      if (await repository.add(change)) return { kind: "changed", change };
    }
    return { kind: "conflict" };
  }
}
