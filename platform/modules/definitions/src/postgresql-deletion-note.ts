import type { PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";
import { decodeExactText } from "@bpmn-lean/platform-postgresql-runtime/exact-text";
import { dropLeases, rowsOfInstances } from "@bpmn-lean/platform-recovery-runtime";
import type { InstanceRows } from "@bpmn-lean/platform-recovery-runtime";

import { DefinitionsRecoveryFamily, encodeDefinitionsRecoveryCandidateKey } from "./postgresql-definitions-recovery-candidate-source.js";
import type { DefinitionsRecoveryCandidate } from "./postgresql-definitions-recovery-candidate-source.js";

type Session = Pick<PostgresqlSession, "query">;

const starts = "bpmn_platform.confirmed_process_instances";

/**
 * Leaves the note of each instance in the row of its start, with how many days its version keeps an ended one, and answers the keys of those that
 * have it now. `key` has the bytes of an identity in hexadecimal. A start that is not confirmed and told to both lists, or that another
 * transaction holds, gets none, and its instance must not be deleted: a repeat of that start would begin a second one.
 */
export async function noteDeletions(session: Session, instances: readonly Readonly<{ key: string; days: number }>[]): Promise<ReadonlySet<string>> {
  const { rows } = await session.query({
    text: `
      WITH given AS MATERIALIZED (
        SELECT * FROM unnest($1::bytea[], $2::integer[]) AS listed (process_instance_id, days)
      ), ready AS MATERIALIZED (
        SELECT process_instance_id FROM ${starts}
        WHERE process_instance_id = ANY($1::bytea[]) AND state = 'confirmed' AND NOT operate_pending AND NOT work_pending
        FOR UPDATE SKIP LOCKED
      )
      UPDATE ${starts} AS start
      SET state = 'deleted', deleted_at_epoch_ms = floor(extract(epoch FROM statement_timestamp()) * 1000)::bigint, deleted_after_days = given.days
      FROM given JOIN ready USING (process_instance_id)
      WHERE start.process_instance_id = given.process_instance_id
      RETURNING encode(start.process_instance_id, 'hex') AS key
    `,
    values: [instances.map(({ key }) => Buffer.from(key, "hex")), instances.map(({ days }) => days)],
  });
  return new Set(rows.map(({ key }) => key as string));
}

/** For how long the note of a deleted instance stays at least. Until then a start that is repeated under its identity is refused. */
const noteKeptForMs = 400 * 86_400_000;
/** How much longer than Temporal keeps an ended Run, or the search for instances without a record would find it and take it up again. */
const notedBeyondRetentionMs = 30 * 86_400_000;

/**
 * Picks and locks the notes that are old enough to go, the oldest first. One that a planned start names stays with that for good: the recovery takes a planned start
 * whose instance has no row here for one that is still to be confirmed. `isKeptSql` answers what else keeps the note of an instance, which its expression names. `only`
 * are those to look at, where there are any, and `except` those to pass over.
 */
export async function pickOldNotes(
  session: Session, { retentionMs, isKeptSql, limit, only, except }: Readonly<{ retentionMs: number; isKeptSql: (instance: string) => string; limit: number; only: readonly string[] | null; except: readonly string[] }>,
): Promise<readonly string[]> {
  const { rows } = await session.query({
    text: `
      SELECT encode(start.process_instance_id, 'hex') AS key FROM ${starts} AS start
      WHERE start.state = 'deleted' AND start.deleted_at_epoch_ms <= floor(extract(epoch FROM statement_timestamp()) * 1000)::bigint - $1::bigint
        AND start.process_instance_id <> ALL($3::bytea[]) ${only === null ? "" : "AND start.process_instance_id = ANY($4::bytea[])"}
        AND (SELECT true FROM bpmn_platform.definition_schedules AS planned WHERE planned.process_instance_id = start.process_instance_id AND planned.state <> 'cancelled' LIMIT 1) IS NULL
        AND NOT ${isKeptSql("start.process_instance_id")}
      ORDER BY start.deleted_at_epoch_ms LIMIT $2 FOR UPDATE OF start SKIP LOCKED
    `,
    values: [Math.max(noteKeptForMs, retentionMs + notedBeyondRetentionMs), limit, bytes(except), ...only === null ? [] : [bytes(only)]],
  });
  return rows.map(({ key }) => key as string);
}

/** Removes the notes. From then on nobody knows that the instances were there, and a start under the identity of one begins a new instance. */
export async function removeNotes(session: Session, keys: readonly string[]): Promise<void> {
  if (keys.length > 0) await session.query({ text: `DELETE FROM ${starts} WHERE ctid = ANY(${placesOfNotes})`, values: [bytes(keys)] });
}

const bytes = (keys: readonly string[]): readonly Buffer[] => keys.map((key) => Buffer.from(key, "hex"));

/**
 * Where the notes of `$1` stand. Every instance that there ever was has a row in this table. With the limit each note is looked up by its key, while
 * PostgreSQL goes through the whole table for a list of keys as long as it takes it for small. Nobody else changes the row of a deleted instance, so it stays in its place.
 */
const placesOfNotes = `ARRAY(
  SELECT note.place FROM unnest($1::bytea[]) AS given (process_instance_id) CROSS JOIN LATERAL (
    SELECT start.ctid AS place FROM ${starts} AS start WHERE start.process_instance_id = given.process_instance_id AND start.state = 'deleted' LIMIT 1
  ) AS note
)`;

/** Takes the notes back of instances that were decided on and of which nothing went. */
export async function withdrawNotes(session: Session, keys: readonly string[]): Promise<void> {
  await session.query({
    text: `UPDATE ${starts} SET state = 'confirmed', deleted_at_epoch_ms = NULL, deleted_after_days = NULL WHERE ctid = ANY(${placesOfNotes})`,
    values: [bytes(keys)],
  });
}

/** Leaves in the notes that the instances existed, when they were deleted and after how many days, and takes out with what and by whom they were started. */
export async function emptyNotes(session: Session, keys: readonly string[]): Promise<void> {
  await session.query({
    text: `
      UPDATE ${starts} SET direct_intent_json = NULL, direct_start_command = NULL, starter_kind = NULL, started_by = NULL
      WHERE ctid = ANY(${placesOfNotes})
    `,
    values: [bytes(keys)],
  });
  await dropLeases(session, keys.flatMap((key) => {
    const processInstanceId = textOf(Buffer.from(key, "hex"));
    return processInstanceId === null ? [] : [
      ...leaseOf({ family: DefinitionsRecoveryFamily.ConfirmedRegistration, processInstanceId }), ...leaseOf({ family: DefinitionsRecoveryFamily.DirectStart, processInstanceId }),
    ];
  }));
}

/** What this module stores of an instance beside its note. A start by a Message has an identifier of its own, by which a lease may name it. */
export const definitionsRows: readonly InstanceRows[] = [
  rowsOfInstances({ name: "definition_starts_by_hand", instance: "process_instance_id" }),
  {
    tables: ["message_start_publications"],
    // An instance has one at most.
    clear: async (session, keys) => {
      const { rows } = await session.query({
        text: "DELETE FROM bpmn_platform.message_start_publications WHERE process_instance_id = ANY($1::bytea[]) RETURNING publication_id", values: [bytes(keys)],
      });
      await dropLeases(session, rows.flatMap(({ publication_id: identifier }) => {
        const publicationId = textOf(identifier);
        return publicationId === null ? [] : leaseOf({ family: DefinitionsRecoveryFamily.MessageStart, publicationId });
      }));
      return { rows: rows.length, bytes: 0, unfinished: new Set<string>() };
    },
  },
];

/** `null` for bytes that are no text, which no lease names either. */
function textOf(value: unknown): string | null {
  try {
    return value instanceof Uint8Array ? decodeExactText(value) : null;
  } catch {
    return null;
  }
}

function leaseOf(candidate: DefinitionsRecoveryCandidate): readonly Readonly<{ family: string; itemKey: Uint8Array }>[] {
  try {
    return [{ family: candidate.family, itemKey: encodeDefinitionsRecoveryCandidateKey(candidate) }];
  } catch {
    // Longer than a lease key may be.
    return [];
  }
}
