import type { PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";

import {
  ConfirmedProcessInstanceState,
} from "./confirmed-process-instance-contracts.js";
import type {
  ConfirmedProcessInstancePublication,
  ConfirmedProcessInstanceRecord,
  InstanceStarter,
} from "./confirmed-process-instance-contracts.js";
import {
  encodeDirectIntent,
  encodePublicInstance,
  requireOwnInstance,
  sameConfirmedRecord,
  samePublication,
  snapshotConfirmedPublication,
  starterMember,
} from "./confirmed-process-instance-values.js";
import {
  decodePostgresqlConfirmedProcessInstanceRecord,
  postgresqlStarter,
} from "./postgresql-confirmed-process-instance-repository.js";
import { encodePostgresqlText } from "./postgresql-definition-values.js";
import {
  PostgresqlDefinitionsRecoveryStoredValueError,
} from "./postgresql-definitions-recovery-step.js";

export async function readConfirmedRecoveryRecord(
  session: PostgresqlSession,
  processInstanceId: string,
  lock: boolean,
): Promise<ConfirmedProcessInstanceRecord | null> {
  const result = await session.query({
    text: `
      SELECT * FROM bpmn_platform.confirmed_process_instances
      WHERE process_instance_id = $1${lock ? " FOR UPDATE" : ""}
    `,
    values: [encodePostgresqlText(processInstanceId)],
  });
  const row = result.rows[0];
  if (row === undefined) return null;
  try {
    return requireOwnInstance(processInstanceId, decodePostgresqlConfirmedProcessInstanceRecord(row));
  } catch (error: unknown) {
    throw new PostgresqlDefinitionsRecoveryStoredValueError(error);
  }
}

/** Applies a transition only while the exact prepared row remains current. `losesStarter` says that nobody can tell who began the start (`isStarterLost`). */
export async function applyConfirmedRecoveryState(
  session: PostgresqlSession,
  expected: ConfirmedProcessInstanceRecord,
  next: ConfirmedProcessInstanceRecord["state"],
  losesStarter = false,
): Promise<boolean> {
  const current = await readConfirmedRecoveryRecord(
    session,
    expected.instance.processInstanceId,
    true,
  );
  if (current === null || !sameConfirmedRecord(current, expected)) return false;
  const result = await session.query({
    text: `
      UPDATE bpmn_platform.confirmed_process_instances
      SET state = $1,
        operate_pending = ($1 = 'confirmed'),
        work_pending = ($1 = 'confirmed'),
        starter_kind = CASE WHEN $4 THEN NULL ELSE starter_kind END,
        started_by = CASE WHEN $4 THEN NULL ELSE started_by END
      WHERE process_instance_id = $2 AND state = $3
    `,
    values: [
      next,
      encodePostgresqlText(expected.instance.processInstanceId),
      expected.state,
      losesStarter,
    ],
  });
  return result.rowCount === 1;
}

/** Inserts or compares one exact confirmation without resetting delivery markers; `starter` is `undefined` where it is not known, and one that is stored stays. */
export async function confirmProcessInstanceForRecovery(
  session: PostgresqlSession,
  publicationValue: ConfirmedProcessInstancePublication,
  starter: InstanceStarter | undefined,
): Promise<void> {
  const publication = snapshotConfirmedPublication(publicationValue);
  await session.query({
    text: `
      INSERT INTO bpmn_platform.confirmed_process_instances (
        process_instance_id, public_instance_json, work_locator,
        direct_intent_json, direct_start_command,
        state, operate_pending, work_pending, starter_kind, started_by
      ) VALUES ($1, $2, $3, NULL, NULL, 'confirmed', true, true, $4, $5)
      ON CONFLICT (process_instance_id) DO NOTHING
    `,
    values: [
      encodePostgresqlText(publication.instance.processInstanceId),
      encodePublicInstance(publication.instance),
      encodePostgresqlText(publication.locator),
      ...postgresqlStarter(starter),
    ],
  });
  const retained = await readConfirmedRecoveryRecord(
    session,
    publication.instance.processInstanceId,
    true,
  );
  if (
    retained === null ||
    retained.state !== ConfirmedProcessInstanceState.Confirmed ||
    retained.intent !== null ||
    retained.startCommandBytes !== null ||
    !samePublication(retained, publication)
  ) {
    throw new TypeError("recovery confirmation conflicts with retained identity");
  }
}

export function directReservation(
  record: ConfirmedProcessInstanceRecord,
) {
  if (record.intent === null || record.startCommandBytes === null) {
    throw new TypeError("direct recovery row has incomplete retained command evidence");
  }
  return {
    instance: structuredClone(record.instance),
    locator: record.locator,
    intent: JSON.parse(encodeDirectIntent(record.intent)!) as {
      protocol: string;
      intentSha256: string;
    },
    startCommandBytes: Uint8Array.from(record.startCommandBytes),
    ...starterMember(record.starter),
  };
}
