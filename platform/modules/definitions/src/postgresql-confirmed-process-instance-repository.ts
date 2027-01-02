import type { InstanceDeletion } from "@bpmn-lean/platform-contracts";
import type { PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import type { PostgresqlRow, PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";
import { readableItems } from "@bpmn-lean/platform-recovery-runtime";

import {
  ConfirmedProcessInstanceIntegrityError,
  ConfirmedProcessInstanceState,
  ConfirmedProcessInstanceStoredValueError,
} from "./confirmed-process-instance-contracts.js";
import type {
  ConfirmedProcessInstancePublication,
  ConfirmedProcessInstanceRecord,
  ConfirmedProcessInstanceRepository,
  ConfirmedProcessInstanceReservationResult,
  ConfirmedProcessInstanceSubscriber,
  ConfirmedProcessInstanceStart,
  DirectProcessInstanceIntent,
  DirectProcessInstanceReservation,
  InstanceStarter,
} from "./confirmed-process-instance-contracts.js";
import {
  decodeDirectIntent,
  decodeStartCommandBytes,
  decodeStarter,
  decodePublicInstance,
  deletionMember,
  encodeDirectIntent,
  encodePublicInstance,
  holdsStart,
  requireAllowedTransition,
  requireDirectEvidence,
  requireOwnInstance,
  requireState,
  sameConfirmedRecord,
  sameStart,
  snapshotConfirmedPublication,
  snapshotDirectIntent,
  snapshotStartCommandBytes,
  starterMember,
  storedStarter,
  takenOver,
} from "./confirmed-process-instance-values.js";
import {
  encodePostgresqlText,
  requireBoolean,
  requireNonemptyByteText,
  requireNonemptyString,
  requireNonnegativeSafeInteger,
  requireNullableString,
} from "./postgresql-definition-values.js";

/** Shared durable confirmation, direct-start recovery, and subscriber markers. */
export class PostgresqlConfirmedProcessInstanceRepository
  implements ConfirmedProcessInstanceRepository {
  readonly #runtime: PostgresqlRuntime;

  constructor(runtime: PostgresqlRuntime) {
    this.#runtime = runtime;
  }

  /**
   * Which of `processInstanceIds` the platform has a record of: a confirmed start, also of an instance that is deleted by now, or an accepted Message start. A start whose end is
   * `open` is none yet, since the instance at its address may be that of another start, and a failed one is none at all. A planned
   * start is none in any state: its identity belongs to the date, whose instance the process's own timer or another planned start may
   * have begun. One that did begin it confirms it as every start does.
   */
  async recordedInstances(processInstanceIds: readonly string[]): Promise<Readonly<{ recorded: ReadonlySet<string>; open: ReadonlySet<string> }>> {
    if (processInstanceIds.length === 0) return { recorded: new Set(), open: new Set() };
    const { rows } = await this.#runtime.query({
      text: `
        SELECT asked.process_instance_id, bool_or(one.decided) AS decided
        FROM unnest($1::bytea[]) AS asked (process_instance_id)
        CROSS JOIN LATERAL (
          SELECT state IN ('confirmed', 'deleted') AS decided FROM bpmn_platform.confirmed_process_instances
          WHERE process_instance_id = asked.process_instance_id AND state NOT IN ('integrityFailure', 'addressTaken')
          UNION ALL SELECT state = 'accepted' FROM bpmn_platform.message_start_publications
          WHERE process_instance_id = asked.process_instance_id AND state NOT IN ('integrityFailure', 'addressTaken')
        ) AS one
        GROUP BY asked.process_instance_id
      `,
      values: [processInstanceIds.map(encodePostgresqlText)],
    });
    const those = (decided: boolean) => new Set(rows.filter((row) => row.decided === decided).map((row) => requireNonemptyByteText(row, "process_instance_id")));
    return { recorded: those(true), open: those(false) };
  }

  /**
   * Who started each of `processInstanceIds`, by its ID; one that is not in the answer has no starter that is known. One whose
   * starter cannot be read is none either, and goes to `reportUnreadable`.
   */
  async startersOf(processInstanceIds: readonly string[], reportUnreadable: (error: unknown) => void): Promise<ReadonlyMap<string, string | null>> {
    if (processInstanceIds.length === 0) return new Map();
    const { rows } = await this.#runtime.query({
      text: `
        SELECT process_instance_id, starter_kind, started_by FROM bpmn_platform.confirmed_process_instances
        WHERE process_instance_id = ANY ($1::bytea[]) AND state = 'confirmed' AND starter_kind IS NOT NULL
      `,
      values: [processInstanceIds.map(encodePostgresqlText)],
    });
    return new Map(readableItems(rows, (row) => [requireNonemptyByteText(row, "process_instance_id"), decodePostgresqlStarter(row)?.person ?? null] as const, reportUnreadable));
  }

  async confirm(
    publication: ConfirmedProcessInstancePublication,
    intent: DirectProcessInstanceIntent | null = null,
    starter?: InstanceStarter,
  ): Promise<ConfirmedProcessInstanceReservationResult> {
    return await this.#insert(
      publication,
      encodeDirectIntent(intent),
      null,
      ConfirmedProcessInstanceState.Confirmed,
      starter,
    );
  }

  async reserveDirect(
    reservation: DirectProcessInstanceReservation,
  ): Promise<ConfirmedProcessInstanceReservationResult> {
    return await this.#insert(
      reservation,
      encodeDirectIntent(snapshotDirectIntent(reservation.intent)),
      snapshotStartCommandBytes(reservation.startCommandBytes),
      ConfirmedProcessInstanceState.Reserved,
      reservation.starter,
    );
  }

  async get(
    processInstanceId: string,
  ): Promise<ConfirmedProcessInstanceRecord | null> {
    return await getRecord(this.#runtime, processInstanceId);
  }

  async listForReconciliation(reportUnreadable: (error: unknown) => void): Promise<ReadonlyArray<string>> {
    const result = await this.#runtime.query({
      text: `
        SELECT process_instance_id FROM bpmn_platform.confirmed_process_instances
        WHERE state IN ('reserved', 'starting', 'indeterminate')
          OR (state = 'confirmed' AND (operate_pending OR work_pending))
        ORDER BY process_instance_id ASC
      `,
    });
    return readableItems(result.rows, (row) => requireNonemptyByteText(row, "process_instance_id"), reportUnreadable);
  }

  async listConfirmed(reportUnreadable: (error: unknown) => void): Promise<ReadonlyArray<string>> {
    const result = await this.#runtime.query({
      text: `
        SELECT process_instance_id FROM bpmn_platform.confirmed_process_instances
        WHERE state = 'confirmed'
        ORDER BY process_instance_id ASC
      `,
    });
    return readableItems(result.rows, (row) => requireNonemptyByteText(row, "process_instance_id"), reportUnreadable);
  }

  async compareAndSetState(
    judged: ConfirmedProcessInstanceRecord,
    next: ConfirmedProcessInstanceState,
  ): Promise<ConfirmedProcessInstanceRecord | null> {
    requireAllowedTransition(judged.state, next);
    const { processInstanceId } = judged.instance;
    return await this.#runtime.transaction(async (session) => {
      const current = await getRecord(session, processInstanceId, true);
      if (current === null || !sameConfirmedRecord(current, judged)) return null;
      const result = await session.query({
        text: `
          UPDATE bpmn_platform.confirmed_process_instances
          SET state = $1,
            operate_pending = ($1 = 'confirmed'),
            work_pending = ($1 = 'confirmed')
          WHERE process_instance_id = $2
          RETURNING *
        `,
        values: [next, encodePostgresqlText(processInstanceId)],
      });
      return decodeOptionalRow(processInstanceId, result.rows[0]);
    });
  }

  async takeOver(
    judged: ConfirmedProcessInstanceRecord,
    held: ConfirmedProcessInstanceStart,
  ): Promise<ConfirmedProcessInstanceRecord | null> {
    const taking = takenOver(judged, held);
    const { processInstanceId } = judged.instance;
    return await this.#runtime.transaction(async (session) => {
      const current = await getRecord(session, processInstanceId, true);
      if (current === null || !sameConfirmedRecord(current, judged)) return null;
      const result = await session.query({
        text: `
          UPDATE bpmn_platform.confirmed_process_instances
          SET public_instance_json = $1, work_locator = $2, direct_intent_json = $3, direct_start_command = $4,
            state = 'confirmed', operate_pending = true, work_pending = true, starter_kind = $6, started_by = $7
          WHERE process_instance_id = $5
          RETURNING *
        `,
        values: [
          encodePublicInstance(taking.instance),
          encodePostgresqlText(taking.locator),
          encodeDirectIntent(taking.intent),
          taking.startCommandBytes === null ? null : Buffer.from(taking.startCommandBytes),
          encodePostgresqlText(processInstanceId),
          ...postgresqlStarter(taking.starter),
        ],
      });
      return decodeOptionalRow(processInstanceId, result.rows[0]);
    });
  }

  async acknowledge(
    delivered: ConfirmedProcessInstanceRecord,
    subscriber: ConfirmedProcessInstanceSubscriber,
  ): Promise<ConfirmedProcessInstanceRecord | null> {
    const column = subscriber === "operate" ? "operate_pending" : "work_pending";
    const { processInstanceId } = delivered.instance;
    return await this.#runtime.transaction(async (session) => {
      const current = await getRecord(session, processInstanceId, true);
      if (current?.state !== ConfirmedProcessInstanceState.Confirmed || !sameStart(current, delivered)) return null;
      const result = await session.query({
        text: `
          UPDATE bpmn_platform.confirmed_process_instances
          SET ${column} = $1
          WHERE process_instance_id = $2
          RETURNING *
        `,
        values: [false, encodePostgresqlText(processInstanceId)],
      });
      return decodeOptionalRow(processInstanceId, result.rows[0]);
    });
  }

  async #insert(
    publication: ConfirmedProcessInstancePublication,
    intentJson: string | null,
    startCommandBytes: Uint8Array | null,
    state: ConfirmedProcessInstanceState,
    starter: InstanceStarter | undefined,
  ): Promise<ConfirmedProcessInstanceReservationResult> {
    const exact = snapshotConfirmedPublication(publication);
    requireDirectEvidence(decodeDirectIntent(intentJson), startCommandBytes, state);
    return await this.#runtime.transaction(async (session) => {
      const inserted = await session.query({
        text: `
          INSERT INTO bpmn_platform.confirmed_process_instances (
            process_instance_id, public_instance_json, work_locator,
            direct_intent_json, direct_start_command,
            state, operate_pending, work_pending, starter_kind, started_by
          ) VALUES ($1, $2, $3, $4, $5, $6, $7, $7, $8, $9)
          ON CONFLICT (process_instance_id) DO NOTHING
          RETURNING *
        `,
        values: [
          encodePostgresqlText(exact.instance.processInstanceId),
          encodePublicInstance(exact.instance),
          encodePostgresqlText(exact.locator),
          intentJson,
          startCommandBytes === null ? null : Buffer.from(startCommandBytes),
          state,
          state === ConfirmedProcessInstanceState.Confirmed,
          ...postgresqlStarter(starter),
        ],
      });
      const insertedRow = inserted.rows[0];
      if (insertedRow !== undefined) {
        return { inserted: true, record: requireOwnInstance(exact.instance.processInstanceId, decodeRow(insertedRow)) };
      }
      const existingResult = await session.query({
        text: `
          SELECT * FROM bpmn_platform.confirmed_process_instances
          WHERE process_instance_id = $1
        `,
        values: [encodePostgresqlText(exact.instance.processInstanceId)],
      });
      const existingRow = existingResult.rows[0];
      if (existingRow === undefined) {
        throw new ConfirmedProcessInstanceIntegrityError(
          exact.instance.processInstanceId,
        );
      }
      const existing = decodeRow(existingRow);
      if (!holdsStart(existing, { ...exact, intent: decodeDirectIntent(intentJson), startCommandBytes })) {
        throw new ConfirmedProcessInstanceIntegrityError(
          exact.instance.processInstanceId,
        );
      }
      return { inserted: false, record: existing };
    });
  }
}

async function getRecord(
  session: Pick<PostgresqlSession, "query">,
  processInstanceId: string,
  lock: boolean = false,
): Promise<ConfirmedProcessInstanceRecord | null> {
  const result = await session.query({
    text: `
      SELECT * FROM bpmn_platform.confirmed_process_instances
      WHERE process_instance_id = $1${lock ? " FOR UPDATE" : ""}
    `,
    values: [encodePostgresqlText(processInstanceId)],
  });
  return decodeOptionalRow(processInstanceId, result.rows[0]);
}

function decodeOptionalRow(
  processInstanceId: string,
  row: PostgresqlRow | undefined,
): ConfirmedProcessInstanceRecord | null {
  return row === undefined ? null : requireOwnInstance(processInstanceId, decodeRow(row));
}

export function decodePostgresqlConfirmedProcessInstanceRecord(
  row: PostgresqlRow,
): ConfirmedProcessInstanceRecord {
  try {
    const processInstanceId = requireNonemptyByteText(row, "process_instance_id");
    const instance = decodePublicInstance(requireNonemptyString(row, "public_instance_json"));
    if (instance.processInstanceId !== processInstanceId) {
      throw new TypeError("stored public identity disagrees with its primary key");
    }
    const intent = decodeDirectIntent(requireNullableString(row, "direct_intent_json"));
    const startCommandBytes = decodeStartCommandBytes(
      requireNullablePostgresqlBytes(row, "direct_start_command"),
    );
    const state = requireState(requireNonemptyString(row, "state"));
    requireDirectEvidence(intent, startCommandBytes, state);
    return {
      instance,
      locator: requireNonemptyByteText(row, "work_locator"),
      intent,
      startCommandBytes,
      state,
      operatePending: requireBoolean(row, "operate_pending"),
      workPending: requireBoolean(row, "work_pending"),
      ...starterMember(decodePostgresqlStarter(row)),
      ...deletionMember(state, decodeDeletion(row)),
    };
  } catch (error: unknown) {
    throw new ConfirmedProcessInstanceStoredValueError(error);
  }
}

/** A starter's two columns, `starter_kind` and `started_by`. */
export function postgresqlStarter(starter: InstanceStarter | undefined): readonly [kind: string | null, name: Uint8Array | null] {
  const [kind, name] = storedStarter(starter);
  return [kind, name === null ? null : encodePostgresqlText(name)];
}

function decodePostgresqlStarter(row: PostgresqlRow): InstanceStarter | undefined {
  return decodeStarter(row.starter_kind, row.started_by === null ? null : requireNonemptyByteText(row, "started_by"));
}

function decodeDeletion(row: PostgresqlRow): InstanceDeletion | undefined {
  if ((row.deleted_at_epoch_ms ?? null) === null && (row.deleted_after_days ?? null) === null) return undefined;
  return { deletedAtEpochMs: requireNonnegativeSafeInteger(row, "deleted_at_epoch_ms"), days: requireNonnegativeSafeInteger(row, "deleted_after_days") };
}

function requireNullablePostgresqlBytes(
  row: PostgresqlRow,
  field: string,
): Uint8Array | null {
  const value = row[field];
  if (value === null) return null;
  if (value instanceof Uint8Array) return Uint8Array.from(value);
  throw new TypeError(`PostgreSQL stored value has invalid ${field}`);
}

const decodeRow = decodePostgresqlConfirmedProcessInstanceRecord;
