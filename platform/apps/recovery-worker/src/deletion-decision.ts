/** Which ended instances are deleted. The decision marks them in the records of all three modules at once; their data is cleared later. */
import { instancesWithForeignEntries, isUnnamedEntryWaiting } from "@bpmn-lean/platform-audit";
import { DeletionObstacle } from "@bpmn-lean/platform-contracts";
import { noteDeletions } from "@bpmn-lean/platform-definitions";
import {
  holdBack, markOperateDeleted, operateObstacles, pickDueInstances, readDeletionInForce, settleOperateRecords,
} from "@bpmn-lean/platform-operate";
import type { PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";
import { markWorkDeleted, settleWorkRecords, workObstacles } from "@bpmn-lean/platform-work";

/** How many instances one transaction takes, which holds their rows until it ends. */
export const decidedAtOnce = 50;
/** From the so manieth time on that an instance is held back a whole day lies between two (`holdBack`). */
const dailyFromTries = 9;

export type PickOfInstances = Readonly<{
  /** The one instance to look at, `null` for all. */
  only: string | null;
  /** Those to pass over. */
  except?: readonly string[];
  /** Told the instances before anything of them is written, so that it is known of which a transaction was taken back. */
  onPicked: (keys: readonly string[]) => void;
}>;

/**
 * Decides on up to 50 instances whose days are over, in the transaction of `session`: nothing of them is deleted, or all three records say so. One
 * that cannot go is held back with the reason and looked at again later. Both numbers are 0 while the deletion is off, and while an entry of the action
 * history waits that does not name its instance: it may be about any of them, and the notice of entries that are not copied tells of it. Of those held back, the log
 * is to name the `disagreeing` ones.
 */
export async function decideDeletions(
  session: Pick<PostgresqlSession, "query">, { only, except, onPicked }: PickOfInstances = { only: null, onPicked: () => undefined },
): Promise<Readonly<{ deleted: number; heldBack: number; disagreeing: readonly string[] }>> {
  const inForce = await readDeletionInForce(session);
  if (inForce === null || await isUnnamedEntryWaiting(session)) return { deleted: 0, heldBack: 0, disagreeing: [] };
  const due = await pickDueInstances(session, inForce.defaultDays, decidedAtOnce, { only, except });
  onPicked(due.map(({ key }) => key));
  if (due.length === 0) return { deleted: 0, heldBack: 0, disagreeing: [] };
  const obstacles = await obstaclesOf(session, due.map(({ key }) => key));
  const ready = due.filter(({ key }) => !obstacles.has(key));
  const noted = ready.length === 0 ? new Set<string>() : await noteDeletions(session, ready);
  for (const { key } of ready) if (!noted.has(key)) obstacles.set(key, DeletionObstacle.StateUncertain);
  const disagreeing = await holdBackFor(session, obstacles);
  if (noted.size > 0) {
    await markOperateDeleted(session, [...noted]);
    await markWorkDeleted(session, [...noted]);
    // Every start waits for these two rows, which it takes in this order too, so nothing follows them.
    await settleOperateRecords(session, noted.size);
    await settleWorkRecords(session, noted.size);
  }
  return { deleted: noted.size, heldBack: obstacles.size, disagreeing };
}

/** Holds instances back for what was found, and answers of which the log is to say that their entries disagree: when that is found first, and then once a day at most. */
export async function holdBackFor(session: Pick<PostgresqlSession, "query">, obstacles: ReadonlyMap<string, DeletionObstacle>): Promise<readonly string[]> {
  if (obstacles.size === 0) return [];
  const held = await holdBack(session, [...obstacles].map(([key, obstacle]) => ({ key, obstacle })));
  return [...held].flatMap(([key, { tries, isNewObstacle }]) => obstacles.get(key) === DeletionObstacle.EntriesDisagree && (isNewObstacle || tries >= dailyFromTries) ? [key] : []);
}

/** What keeps each of `keys` from going, for those that something keeps. Of those `decided` on, only what may have come meanwhile is asked for. */
export async function obstaclesOf(session: Pick<PostgresqlSession, "query">, keys: readonly string[], decided = false): Promise<Map<string, DeletionObstacle>> {
  const obstacles = new Map<string, DeletionObstacle>();
  const inOperate = await operateObstacles(session, keys, decided);
  for (const key of keys) {
    const { obstacle } = inOperate.get(key) ?? { obstacle: DeletionObstacle.StateUncertain };
    if (obstacle !== null) obstacles.set(key, obstacle);
  }
  const others = () => keys.filter((key) => !obstacles.has(key));
  const inWork = await workObstacles(session, others().map((key) => ({ key, isReleased: inOperate.get(key)?.isReleased === true })), decided);
  for (const [key, obstacle] of inWork) if (obstacle !== null) obstacles.set(key, obstacle);
  for (const key of await instancesWithForeignEntries(session, others())) obstacles.set(key, DeletionObstacle.EntriesDisagree);
  return obstacles;
}
