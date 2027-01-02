import { decodePublicIncident, DiagnosedFailure, FailureDiagnosis, UnreadCause } from "@bpmn-lean/platform-contracts";
import type { HeldStep, InstanceWaitingSteps, PublicIncident, UnsupportedIncident, UntakenStepsReading } from "@bpmn-lean/platform-contracts";
import type { PostgresqlRow, PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";
import type { InstancePart, RecoveryCause } from "@bpmn-lean/platform-recovery-runtime";

import { ProcessInstanceStoredValueError } from "./contracts.js";
import { OperateIncidentIntegrityError } from "./incident-contracts.js";
import type { IncidentObservationResult, OperateProcessRegistration } from "./incident-contracts.js";
import { sameJson, snapshotObservationResult } from "./incident-values.js";
import { wasIncidentFinishedSince } from "./postgresql-finished-incidents.js";
import { decodePostgresqlOperateRegistration } from "./postgresql-process-instance-repository.js";
import { encodePostgresqlByteText } from "./process-instance-values.js";

type PreparedIncidents =
  | Readonly<{
      kind: "observed";
      incidents: readonly PublicIncident[];
      unsupportedIncidents: readonly UnsupportedIncident[];
      heldSteps: readonly HeldStep[];
      untakenSteps: UntakenStepsReading;
      waitingSteps: InstanceWaitingSteps | null;
    }>
  | Readonly<{ kind: "closed" }>
  | Readonly<{ kind: "unread"; cause: typeof UnreadCause.Unknown | typeof UnreadCause.Unreadable }>;

/** What wants attention in an instance as one part of its reading, as `PostgresqlOpenTasks` of the Work module is for its tasks. */
export class PostgresqlOpenIncidents {
  readonly #maxIncidentsPerProcess: number;

  constructor({ maxIncidentsPerProcess }: Readonly<{ maxIncidentsPerProcess: number }>) {
    if (!Number.isSafeInteger(maxIncidentsPerProcess) || maxIncidentsPerProcess < 1) throw new TypeError("the ceiling of incidents must be a positive safe integer");
    this.#maxIncidentsPerProcess = maxIncidentsPerProcess;
  }

  /** The stored registration of the instance, `null` where there is none, or what is wrong with it. A database that fails throws. */
  async registered(session: Pick<PostgresqlSession, "query">, processInstanceId: string): Promise<OperateProcessRegistration | Readonly<{ damage: unknown }> | null> {
    const { rows: [row] } = await session.query({
      text: "SELECT * FROM bpmn_platform.operate_process_instances WHERE process_instance_id = $1 AND observation <> 'deleted'", values: [encodePostgresqlByteText(processInstanceId)],
    });
    if (row === undefined) return null;
    try {
      return decodePostgresqlOperateRegistration(row);
    } catch (damage: unknown) {
      if (!(damage instanceof ProcessInstanceStoredValueError)) throw damage;
      return { damage };
    }
  }

  /** The part of an instance that this module has no registration of. What an earlier reading stored of it goes, or it would pass for new once the registration is there. */
  unregistered(processInstanceId: string): InstancePart {
    return {
      cause: null, isWhole: true, lock: async () => true,
      store: async (session) => {
        await session.query({ text: "DELETE FROM bpmn_platform.operate_instance_readings WHERE process_instance_id = $1", values: [encodePostgresqlByteText(processInstanceId)] });
      },
    };
  }

  /** `answer` is what the engine tells of the incidents of the instance (`ProcessReading.incidents` of the engine gateway). */
  prepare(registration: OperateProcessRegistration, answer: unknown): InstancePart {
    const { prepared, cause } = this.#prepared(registration, answer);
    let hadPart = false;
    return {
      cause, isWhole: prepared.kind !== "unread",
      lock: async (session, actionHeads) => {
        const locked = await lockForReading(session, registration, prepared, actionHeads.operate);
        hadPart = locked?.has_part === true;
        return locked !== null;
      },
      store: async (session, readAtEpochMs) => { await storeIncidents(session, registration, hadPart, prepared, readAtEpochMs); },
    };
  }

  #prepared({ instance }: OperateProcessRegistration, answer: unknown): Readonly<{ prepared: PreparedIncidents; cause: RecoveryCause }> {
    const unreadable = (error: unknown) => ({ prepared: { kind: "unread", cause: UnreadCause.Unreadable }, cause: { error } }) as const;
    let observation: IncidentObservationResult;
    try {
      observation = snapshotObservationResult(answer, instance.processInstanceId);
    } catch (error: unknown) {
      return unreadable(error);
    }
    switch (observation.status) {
      case "closed":
        return { prepared: { kind: "closed" }, cause: null };
      case "unknown":
        return { prepared: { kind: "unread", cause: UnreadCause.Unknown }, cause: null };
      case "unreadable":
        return unreadable(observation.cause);
      case "unavailable":
        throw new TypeError("a reading without an answer has no incidents");
      case "observed":
        try {
          const { unsupportedIncidents, heldSteps, untakenSteps, waitingSteps = null, stepsFailure } = observation;
          if (observation.incidents.length + unsupportedIncidents.length + heldSteps.length > this.#maxIncidentsPerProcess) {
            throw new RangeError("the instance has more incidents and held steps than its ceiling allows");
          }
          const incidents = observation.incidents.map(({ incident, interactions }) =>
            decodePublicIncident(structuredClone({ hostingInstance: instance, incident, availableInteractions: interactions })));
          // The answer is used all the same: only what it tells of waiting steps is stored as not known, and that is reported.
          const cause = stepsFailure === undefined ? null : {
            error: new DiagnosedFailure(FailureDiagnosis.StepNoticesUnreadable, { processInstanceId: instance.processInstanceId, cause: stepsFailure.cause }),
          };
          return { prepared: { kind: "observed", incidents, unsupportedIncidents, heldSteps, untakenSteps, waitingSteps }, cause };
        } catch (error: unknown) {
          return unreadable(error);
        }
    }
  }
}

/** The registration's row, or `null` where the answer may no longer be stored: one from before a commit that ended one of its incidents may not, so the instance is read again. */
async function lockForReading(session: PostgresqlSession, registration: OperateProcessRegistration, prepared: PreparedIncidents, actionHead: number): Promise<PostgresqlRow | null> {
  const { processInstanceId } = registration.instance;
  const { rows: [row] } = await session.query({
    text: "SELECT * FROM bpmn_platform.operate_process_instances WHERE process_instance_id = $1 AND observation <> 'deleted' FOR UPDATE",
    values: [encodePostgresqlByteText(processInstanceId)],
  });
  // It was deleted since, or its record is lost. The next attempt finds it without one.
  if (row === undefined) return null;
  if (!sameJson(decodePostgresqlOperateRegistration(row), registration)) return null;
  return prepared.kind === "observed" &&
    await wasIncidentFinishedSince(session, actionHead, prepared.incidents.map(({ incident: { id } }) => ({ hostingProcessInstanceId: processInstanceId, incidentId: id }))) ? null : row;
}

/** Replaces what was stored of the instance. Closed is final, and a part that could not be used leaves the registration as it was, but for the note that it has a part. */
async function storeIncidents(
  session: PostgresqlSession, { instance, observation }: OperateProcessRegistration, hadPart: boolean, prepared: PreparedIncidents, readAtEpochMs: number,
): Promise<void> {
  const processInstanceId = encodePostgresqlByteText(instance.processInstanceId);
  const next = prepared.kind === "unread" ? observation : prepared.kind === "closed" ? "closed" : "active";
  if (next !== observation || (next !== "closed" && !hadPart)) {
    await session.query({ text: "UPDATE bpmn_platform.operate_process_instances SET observation = $2, has_part = true WHERE process_instance_id = $1", values: [processInstanceId, next] });
  }
  if (prepared.kind === "closed") return;
  const told = prepared.kind === "observed" ? prepared : { incidents: [], unsupportedIncidents: [], heldSteps: [], untakenSteps: null, waitingSteps: null };
  await session.query({
    text: `
      INSERT INTO bpmn_platform.operate_instance_readings AS stored (
        process_instance_id, unsupported_incidents_json, held_steps_json, untaken_steps_json, unread_cause, unread_since_epoch_ms, waiting_steps_json
      ) VALUES ($1, $2, $3, $4, $5::text, CASE WHEN $5::text IS NOT NULL THEN $6::bigint END, $7)
      ON CONFLICT (process_instance_id) DO UPDATE
      SET unsupported_incidents_json = excluded.unsupported_incidents_json, held_steps_json = excluded.held_steps_json,
        untaken_steps_json = excluded.untaken_steps_json, waiting_steps_json = excluded.waiting_steps_json, unread_cause = excluded.unread_cause,
        unread_since_epoch_ms = CASE WHEN excluded.unread_cause IS NOT NULL THEN COALESCE(stored.unread_since_epoch_ms, excluded.unread_since_epoch_ms) END
    `,
    values: [
      processInstanceId, JSON.stringify(told.unsupportedIncidents), JSON.stringify(told.heldSteps),
      told.untakenSteps === null ? null : JSON.stringify(told.untakenSteps), prepared.kind === "unread" ? prepared.cause : null, readAtEpochMs,
      told.waitingSteps === null ? null : JSON.stringify(told.waitingSteps),
    ],
  });
  await session.query({ text: "DELETE FROM bpmn_platform.operate_open_incidents WHERE process_instance_id = $1", values: [processInstanceId] });
  const ids = told.incidents.map(({ incident: { id } }) => id);
  if (ids.length === 0) return;
  await session.query({
    text: `
      INSERT INTO bpmn_platform.operate_open_incidents (
        process_instance_id, incident_process_instance_id, incident_element_id, incident_activation, incident_generation, incident_json
      ) SELECT $1, incident.* FROM unnest($2::bytea[], $3::bytea[], $4::bigint[], $5::bigint[], $6::text[]) AS incident
    `,
    values: [
      processInstanceId, ids.map(({ effectId }) => encodePostgresqlByteText(effectId.processInstanceId)), ids.map(({ effectId }) => encodePostgresqlByteText(effectId.elementId)),
      ids.map(({ effectId }) => effectId.activation), ids.map(({ generation }) => generation), told.incidents.map((incident) => JSON.stringify(incident)),
    ],
  });
}
