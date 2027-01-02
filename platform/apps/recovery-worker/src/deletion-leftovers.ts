/** What is left of deleted instances and goes by its own age: the notes of their starts, the Messages that reached nobody and so go with no instance, and the Signals, which go to many. */
import { pickOldNotes, removeNotes } from "@bpmn-lean/platform-definitions";
import { inOrderOfIndex, instancesWithMessages, isRegisteredSql, pickOldCommands, readDeletionInForce, removeCommands, sentMessageRows } from "@bpmn-lean/platform-operate";
import type { PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";

type Session = Pick<PostgresqlSession, "query">;

/** How many rows of one kind one transaction removes. */
const removedAtOnce = 1_000;
/** How much of what is stored outside their rows goes with them, as much as one transaction clears. A Signal can name so many that it has 384 KiB. */
const bytesAtOnce = 16_777_216;
/** How many Messages of an instance go with its note. Mostly there is none, and a note that has more goes the next time. */
const messagesOfOne = { rows: 5, bytes: 1_048_576 } as const;

export type PickOfLeftovers = Readonly<{
  /** Those to look at, `null` for all. */
  only: readonly string[] | null;
  /** Those to pass over. */
  except: readonly string[];
  /** Told the keys before anything is removed, so that it is known of which a transaction was taken back. */
  onPicked: (keys: readonly string[]) => void;
  /** For how long Temporal keeps an ended Run, `null` where nobody knows. Then nothing goes. */
  retentionMs: number | null;
}>;

/** Whether as many were found as one transaction takes, so that more may be there. */
export type LeftoversRemoved = Readonly<{ isFull: boolean }>;

/** Removes the notes of instances that were deleted long ago and of which nothing else is left, while the deletion is in force. From then on such an instance was never there. */
export async function removeOldNotes(session: Session, { only, except, onPicked, retentionMs }: PickOfLeftovers): Promise<LeftoversRemoved> {
  if (retentionMs === null || await readDeletionInForce(session) === null) return { isFull: false };
  const keys = await inOrderOfIndex(session, async () => await pickOldNotes(session, { retentionMs, isKeptSql: isRegisteredSql, limit: removedAtOnce, only, except }));
  onPicked(keys);
  if (keys.length === 0) return { isFull: false };
  // An answer that was stored only after its instance was cleared. Nothing else leads to it once the note is gone.
  await sentMessageRows(retentionMs).clear(session, keys, messagesOfOne);
  const named = await instancesWithMessages(session, keys, retentionMs);
  await removeNotes(session, keys.filter((key) => !named.has(key)));
  return { isFull: keys.length === removedAtOnce };
}

/** Removes Messages whose answers name no instance, once the operator's default days are over. Without a default they stay. */
export const removeMessagesToNobody = async (session: Session, pick: PickOfLeftovers): Promise<LeftoversRemoved> => await removeOldCommands(session, "message", pick);

/** Removes Signals by the same days, each with the names of those who did not take it. */
export const removeOldSignals = async (session: Session, pick: PickOfLeftovers): Promise<LeftoversRemoved> => await removeOldCommands(session, "signal", pick);

async function removeOldCommands(session: Session, kind: "message" | "signal", { only, except, onPicked, retentionMs }: PickOfLeftovers): Promise<LeftoversRemoved> {
  const inForce = retentionMs === null ? null : await readDeletionInForce(session);
  if (retentionMs === null || inForce === null || inForce.defaultDays === null) return { isFull: false };
  const { defaultDays: days } = inForce;
  const { keys, isFull } = await inOrderOfIndex(session, async () => await pickOldCommands(session, { kind, days, retentionMs, limit: removedAtOnce, bytes: bytesAtOnce, only, except }));
  onPicked(keys);
  if (keys.length > 0) await removeCommands(session, kind, keys);
  return { isFull };
}
