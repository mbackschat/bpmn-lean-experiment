import { DamagedEntryKind, publicationDefinition } from "@bpmn-lean/platform-contracts";
import type { HumanTaskCatalogV1, PublicationDefinitionIdentity, StatedHistoryDays, VersionHistoryDays } from "@bpmn-lean/platform-contracts";
import type { RegisteredDefinition } from "@bpmn-lean/platform-engine-gateway";
import type {
  PostgresqlRow,
  PostgresqlRuntime,
  PostgresqlSession,
} from "@bpmn-lean/platform-postgresql-runtime";

import type { NumberedProcess } from "./called-ways.js";
import { versionKey } from "./contracts.js";
import { failTheList, readableEntries, waitingEntries, type PassOver } from "./damaged-entries.js";
import type {
  CallRefusal,
  CallerInForce,
  CallerPlace,
  DecisionElsewhere,
  DefinitionCallRepository,
  DefinitionHistoryDaysRepository,
  DefinitionDeploymentNumberRepository,
  DefinitionEngineRegistration,
  DefinitionEngineRegistrationRepository,
  DefinitionMetadata,
  DefinitionNumberRepository,
  DefinitionReference,
  DefinitionRepository,
  HumanTaskCatalogRepository,
  NewDefinitionMetadata,
  NewestProcess,
  PendingDefinitionReference,
  PendingProcesses,
  RegisteredProcesses,
  StoredCaller,
  StoredDecisionFile,
  StoredFileProcess,
  StoredNumbers,
  StoredProcesses,
  UnregisteredVersion,
} from "./contracts.js";
import { byDecisionThenProcess, decisionFileSqlColumns, decisionFileSqlValues, decodeDecisionFiles } from "./definition-decision-files.js";
import { afterCaller, callersInForceSql, isNewer, newestProcessesSql, olderCallersSql, postgresqlCalls, reachedByNewestSql, registeredProcessesSql, replacingFileSql, savedOrderSql } from "./definition-calls-sql.js";
import {
  decodeCaller, decodeCallerInForce, decodeFileProcess, decodeNewest, decodePending, decodeReached, decodeRegistered, noCallsSqlValue, processesOf, processesSqlValues, refusalSqlValue, registeredSqlValues, storedName,
} from "./definition-processes.js";
import type { NewTimerStart } from "./definition-timer-start-contracts.js";
import { decodeEngineRegistration, storedNumbersOf, storedVersionNumber, unplacedFirst } from "./definition-values.js";
import { insertPostgresqlHistoryDays, readPostgresqlHistoryDays } from "./postgresql-history-days.js";
import { insertPostgresqlTimerStart } from "./postgresql-definition-timer-start-repository.js";
import {
  decodeBoundHumanTaskCatalog,
  decodeDefinitionMetadata,
  decodeEngineName,
  encodePostgresqlText,
  encodeBoundHumanTaskCatalog,
  metadataSqlValues,
  requireNonemptyByteText,
  requirePositiveSafeInteger,
  snapshotNewDefinitionMetadata,
} from "./postgresql-definition-values.js";

/** The definitions a listing offers: every stored version but those the engine refused. */
const listedDefinitionsSql = `
  SELECT listed.* FROM bpmn_platform.definition_versions AS listed
  WHERE NOT EXISTS (
    SELECT 1 FROM bpmn_platform.definition_engine_registrations AS registration
    WHERE registration.process_id = listed.process_id
      AND registration.version = listed.version
      AND registration.state = 'refused'
  )
`;

/** Definition versions in shared PostgreSQL; the numbers of a process rise one by one, except over those that only the engine still has. */
export class PostgresqlDefinitionRepository implements
  DefinitionRepository,
  DefinitionNumberRepository,
  DefinitionEngineRegistrationRepository,
  DefinitionDeploymentNumberRepository,
  DefinitionCallRepository,
  DefinitionHistoryDaysRepository,
  HumanTaskCatalogRepository
{
  readonly #runtime: PostgresqlRuntime;

  constructor(runtime: PostgresqlRuntime) {
    this.#runtime = runtime;
  }

  async allocateNext(
    metadata: NewDefinitionMetadata,
    humanTaskCatalog: HumanTaskCatalogV1 | null = null,
    decisionFiles: ReadonlyArray<StoredDecisionFile>,
    above = 0,
    timerStart?: NewTimerStart,
    processes?: StoredProcesses,
    historyDays?: StatedHistoryDays,
  ): Promise<DefinitionMetadata> {
    return (await this.#insert(metadata, humanTaskCatalog, decisionFiles, timerStart, processes, historyDays, (session, processId) => allocateVersion(session, processId, above)))!;
  }

  async allocateAt(
    metadata: NewDefinitionMetadata,
    humanTaskCatalog: HumanTaskCatalogV1 | null,
    decisionFiles: ReadonlyArray<StoredDecisionFile>,
    version: number,
    timerStart?: NewTimerStart,
    processes?: StoredProcesses,
    historyDays?: StatedHistoryDays,
  ): Promise<DefinitionMetadata | null> {
    return await this.#insert(metadata, humanTaskCatalog, decisionFiles, timerStart, processes, historyDays, (session, processId) => freeVersion(session, processId, version));
  }

  async storedNumbers(processId: string): Promise<StoredNumbers> {
    const { rows } = await this.#runtime.query({
      text: `
        SELECT definition.version, registration.state FROM bpmn_platform.definition_versions AS definition
        LEFT JOIN bpmn_platform.definition_engine_registrations AS registration ON registration.process_id = definition.process_id AND registration.version = definition.version
        WHERE definition.process_id = $1
      `,
      values: [encodePostgresqlText(processId)],
    });
    return storedNumbersOf(rows);
  }

  /** Inserts a version under the number that `place` finds in the same transaction, or nothing where it finds none. */
  async #insert(
    metadata: NewDefinitionMetadata,
    humanTaskCatalog: HumanTaskCatalogV1 | null,
    decisionFiles: ReadonlyArray<StoredDecisionFile>,
    timerStart: NewTimerStart | undefined,
    processes: StoredProcesses | undefined,
    historyDays: StatedHistoryDays | undefined,
    place: (session: PostgresqlSession, processId: string) => Promise<number | null>,
  ): Promise<DefinitionMetadata | null> {
    const files = decisionFiles.map(decisionFileSqlValues);
    const names = processesSqlValues(processesOf(metadata.processId, processes));
    const exact = snapshotNewDefinitionMetadata(metadata);
    const catalogJson = encodeBoundHumanTaskCatalog(exact, humanTaskCatalog);
    return await this.#runtime.transaction(async (session) => {
      const version = await place(session, exact.processId);
      if (version === null) return null;
      const inserted = await session.query({
        text: `
          INSERT INTO bpmn_platform.definition_versions (
            process_id, version, source_kind, source_id, source_sha256,
            source_byte_length, source_declared_encoding, source_decoded_as,
            source_overlay_id, source_overlay_sha256, semantic_profile, start_capabilities_json, human_task_catalog_json
          ) VALUES ($1, $2, $3, $4, $5, $6, $7, $8, $9, $10, $11, $12, $13)
          RETURNING *
        `,
        values: [
          encodePostgresqlText(exact.processId),
          version,
          ...metadataSqlValues(exact),
          catalogJson,
        ],
      });
      const row = inserted.rows[0];
      if (row === undefined) {
        throw new TypeError("PostgreSQL definition insert returned no row");
      }
      for (const file of files) {
        await session.query({
          text: `INSERT INTO bpmn_platform.definition_decision_files (process_id, version, ${decisionFileSqlColumns}) VALUES ($1, $2, $3, $4, $5, $6)`,
          values: [encodePostgresqlText(exact.processId), version, ...file],
        });
      }
      await session.query({
        text: `
          INSERT INTO bpmn_platform.definition_processes (process_id, version, declared_json, called_json, saved_order)
          VALUES ($1::bytea, $2::bigint, $3, $4, (${savedOrderSql(postgresqlCalls, { next: "nextval('bpmn_platform.definition_saved_order')", processId: "$1::bytea", version: "$2::bigint" })}))
        `,
        values: [encodePostgresqlText(exact.processId), version, ...names],
      });
      await insertPostgresqlHistoryDays(session, { processId: exact.processId, version }, historyDays);
      await insertPostgresqlTimerStart(session, exact, version, timerStart);
      return decodeDefinitionMetadata(row);
    });
  }

  async historyDays(reference: DefinitionReference): Promise<VersionHistoryDays | null> {
    return await readPostgresqlHistoryDays(this.#runtime, reference);
  }

  async decisionFiles(reference: DefinitionReference): Promise<ReadonlyArray<StoredDecisionFile>> {
    const { rows } = await this.#runtime.query({
      text: `SELECT ${decisionFileSqlColumns} FROM bpmn_platform.definition_decision_files WHERE process_id = $1 AND version = $2`,
      values: [encodePostgresqlText(reference.processId), reference.version],
    });
    return decodeDecisionFiles(rows);
  }

  async decisionsElsewhere({ processId, version }: DefinitionReference): Promise<ReadonlyArray<DecisionElsewhere>> {
    const { rows } = await this.#runtime.query({
      text: `
      WITH own AS (
        SELECT key.value AS decision, file.sha256 FROM bpmn_platform.definition_decision_files AS file, jsonb_array_elements_text(file.decisions_json::jsonb) AS key(value)
        WHERE file.process_id = $1 AND file.version = $2
      ), newest AS (
        SELECT process_id, MAX(version) AS version FROM (${listedDefinitionsSql}) AS listed_version GROUP BY process_id
      )
      SELECT DISTINCT own.decision, file.process_id, file.version
      FROM newest INNER JOIN bpmn_platform.definition_decision_files AS file ON file.process_id = newest.process_id AND file.version = newest.version, jsonb_array_elements_text(file.decisions_json::jsonb) AS key(value), own
      WHERE own.decision = key.value AND own.sha256 <> file.sha256 AND file.process_id <> $1
      `,
      values: [encodePostgresqlText(processId), version],
    });
    return rows.map((row) => ({
      decision: String(row.decision), processId: requireNonemptyByteText(row, "process_id"), version: requirePositiveSafeInteger(row, "version"),
    })).sort(byDecisionThenProcess);
  }

  async listLatest(passOver: PassOver = failTheList): Promise<ReadonlyArray<DefinitionMetadata>> {
    const result = await this.#runtime.query({
      text: `
        SELECT * FROM (
          SELECT definition.*, row_number() OVER (
            PARTITION BY process_id ORDER BY version DESC
          ) AS process_version_rank
          FROM (${listedDefinitionsSql}) AS definition
        ) AS ranked
        WHERE process_version_rank = 1
        ORDER BY process_id ASC
      `,
    });
    return readableEntries(DamagedEntryKind.DefinitionVersion, result.rows, decodeDefinitionMetadata, passOver);
  }

  async listVersions(
    processId: string,
    passOver: PassOver = failTheList,
  ): Promise<ReadonlyArray<DefinitionMetadata>> {
    const result = await this.#runtime.query({
      text: `
        SELECT * FROM (${listedDefinitionsSql}) AS definition
        WHERE process_id = $1
        ORDER BY version ASC
      `,
      values: [encodePostgresqlText(processId)],
    });
    return readableEntries(DamagedEntryKind.DefinitionVersion, result.rows, decodeDefinitionMetadata, passOver);
  }

  async listPendingEngineRegistrations(
    processId?: string,
  ): Promise<ReadonlyArray<PendingDefinitionReference>> {
    const result = await this.#runtime.query({
      text: `
        SELECT definition.process_id, definition.version FROM bpmn_platform.definition_versions AS definition
        WHERE ($1::bytea IS NULL OR definition.process_id = $1)
          AND NOT EXISTS (
            SELECT 1 FROM bpmn_platform.definition_engine_registrations AS registration
            WHERE registration.process_id = definition.process_id
              AND registration.version = definition.version
          )
        ORDER BY definition.process_id ASC, definition.version ASC
      `,
      values: [processId === undefined ? null : encodePostgresqlText(processId)],
    });
    return unplacedFirst(waitingEntries(result.rows, decodePendingReference, failTheList));
  }

  async pendingProcesses(passOver: PassOver = failTheList): Promise<ReadonlyArray<PendingProcesses>> {
    const { rows } = await this.#runtime.query({
      text: `
        SELECT definition.process_id, definition.version, processes.declared_json, processes.called_json, processes.refusal_json
        FROM bpmn_platform.definition_versions AS definition LEFT JOIN bpmn_platform.definition_processes AS processes USING (process_id, version)
        WHERE NOT EXISTS (
          SELECT 1 FROM bpmn_platform.definition_engine_registrations AS registration
          WHERE registration.process_id = definition.process_id AND registration.version = definition.version
        )
        ORDER BY definition.process_id ASC, definition.version ASC
      `,
    });
    return waitingEntries(rows, (row) => decodePending(decodePendingReference(row), row), passOver);
  }

  async replacingFile({ processId, version }: DefinitionReference, declared: readonly string[]): Promise<StoredFileProcess | null> {
    const { rows: [row] } = await this.#runtime.query({
      text: replacingFileSql(postgresqlCalls, { declared: "$1", processId: "$2::bytea", version: "$3::bigint" }),
      values: [declared.map(storedName), encodePostgresqlText(processId), version],
    });
    return row === undefined ? null : decodeFileProcess(row, requireNonemptyByteText(row, "process_id"));
  }

  async recordCallRefusal(reference: DefinitionReference, refusal: CallRefusal | null): Promise<void> {
    await recordPostgresqlCallRefusal(this.#runtime, reference, refusal);
  }

  async engineRegistration({ processId, version }: DefinitionReference): Promise<DefinitionEngineRegistration | null> {
    const { rows } = await this.#runtime.query({
      text: `
        SELECT state, refusal_code, refusal_json FROM bpmn_platform.definition_engine_registrations
        LEFT JOIN bpmn_platform.definition_processes USING (process_id, version) WHERE process_id = $1 AND version = $2
      `,
      values: [encodePostgresqlText(processId), version],
    });
    return decodeEngineRegistration(rows[0]);
  }

  async hasRegisteredVersion(): Promise<boolean> {
    const { rows } = await this.#runtime.query({ text: "SELECT 1 FROM bpmn_platform.definition_engine_registrations WHERE state = 'registered' LIMIT 1" });
    return rows.length > 0;
  }

  async recordEngineRegistration(
    reference: DefinitionReference,
    registration: DefinitionEngineRegistration,
    registered: RegisteredDefinition | null = null,
  ): Promise<void> {
    await recordPostgresqlEngineRegistration(this.#runtime, reference, registration, registered);
  }

  async registeredProcesses({ processId, version }: DefinitionReference): Promise<RegisteredProcesses | null> {
    const { rows: [row] } = await this.#runtime.query({
      text: registeredProcessesSql(postgresqlCalls, "processes.process_id = $1 AND processes.version = $2"), values: [encodePostgresqlText(processId), version],
    });
    return row === undefined ? null : decodeRegistered(row, processId);
  }

  async registeredProcessesOf(references: readonly DefinitionReference[], passOver: PassOver = failTheList): Promise<ReadonlyArray<RegisteredProcesses>> {
    if (references.length === 0) return [];
    const { rows } = await this.#runtime.query({
      text: registeredProcessesSql(postgresqlCalls, "(processes.process_id, processes.version) IN (SELECT * FROM unnest($1::bytea[], $2::bigint[]))"),
      values: [references.map(({ processId }) => encodePostgresqlText(processId)), references.map(({ version }) => version)],
    });
    return readableEntries(DamagedEntryKind.CallsOfVersion, rows, (row) => decodeRegistered(row, requireNonemptyByteText(row, "process_id")), passOver);
  }

  async newestProcesses(processIds: readonly string[], passOver: PassOver = failTheList): Promise<ReadonlyArray<NewestProcess>> {
    const { rows } = await this.#runtime.query({ text: newestProcessesSql(postgresqlCalls, "$1"), values: [processIds.map(storedName)] });
    return rows.map((row) => decodeNewest(row, requireNonemptyByteText(row, "process_id"), passOver));
  }

  async reachedByNewest(processIds: readonly string[]): Promise<ReadonlyArray<Readonly<{ by: string; reached: NumberedProcess }>>> {
    return (await this.#runtime.query({ text: reachedByNewestSql(postgresqlCalls, "$1"), values: [processIds.map(storedName)] })).rows.map(decodeReached);
  }

  async callersInForce(called: readonly string[], after: CallerPlace | null, limit: number): Promise<Readonly<{ callers: ReadonlyArray<CallerInForce>; total: number; behind: number }>> {
    const { rows } = await this.#runtime.query({
      text: callersInForceSql(postgresqlCalls, { called: "$1", isAfter: afterCaller("$2::integer", "$3::text"), limit: "$4" }),
      values: [called.map(storedName), after === null ? null : Number(after.isBehind), after === null ? null : storedName(after.processId), limit],
    });
    return {
      callers: rows.filter(({ caller }) => caller !== null).map((row) => decodeCallerInForce(row, requireNonemptyByteText(row, "process_id"))),
      total: Number(rows[0]!.total), behind: Number(rows[0]!.total_behind),
    };
  }

  async olderCallers(called: readonly string[], limit: number, passOver: PassOver = failTheList): Promise<Readonly<{ callers: ReadonlyArray<StoredCaller>; total: number }>> {
    const { rows } = await this.#runtime.query({ text: olderCallersSql(postgresqlCalls, { called: "$1", limit: "$2" }), values: [called.map(storedName), limit] });
    return { callers: readableEntries(DamagedEntryKind.CallsOfVersion, rows, (row) => decodeCaller(row, requireNonemptyByteText(row, "process_id")), passOver), total: Number(rows[0]?.total ?? 0) };
  }

  async storedSources(references: readonly DefinitionReference[]): Promise<ReadonlyMap<string, string>> {
    if (references.length === 0) return new Map();
    const { rows } = await this.#runtime.query({
      text: `
        SELECT definition.process_id, definition.version, definition.source_sha256 FROM bpmn_platform.definition_versions AS definition
        INNER JOIN unnest($1::bytea[], $2::bigint[]) AS asked (process_id, version)
          ON asked.process_id = definition.process_id AND asked.version = definition.version
      `,
      values: [references.map(({ processId }) => encodePostgresqlText(processId)), references.map(({ version }) => version)],
    });
    return new Map(rows.map((row) => [
      versionKey({ processId: requireNonemptyByteText(row, "process_id"), version: requirePositiveSafeInteger(row, "version") }), String(row.source_sha256),
    ]));
  }

  async versionOfSource(processId: string, sourceSha256: string): Promise<DefinitionReference | null> {
    const { rows: [row] } = await this.#runtime.query({
      text: `
        SELECT version FROM bpmn_platform.definition_versions WHERE process_id = $1 AND source_sha256 = $2
        ORDER BY human_task_catalog_json IS NULL, version DESC LIMIT 1
      `,
      values: [encodePostgresqlText(processId), sourceSha256],
    });
    return row === undefined ? null : { processId, version: requirePositiveSafeInteger(row, "version") };
  }

  async versionOfDeployment(engineRunId: string, deploymentId: number): Promise<DefinitionMetadata | null> {
    const { rows: [row] } = await this.#runtime.query({
      text: `
        SELECT definition.* FROM bpmn_platform.definition_versions AS definition
        JOIN bpmn_platform.definition_engine_deployments AS deployment USING (process_id, version)
        WHERE deployment.first_run_id = $1 AND deployment.deployment_id = $2
      `,
      values: [engineRunId, deploymentId],
    });
    return row === undefined ? null : decodeDefinitionMetadata(row);
  }

  async recordDeployment(engineRunId: string, { processId, version }: DefinitionReference, deploymentId: number): Promise<void> {
    const values = [engineRunId, encodePostgresqlText(processId), version, deploymentId];
    await this.#runtime.transaction(async (session) => {
      await session.query({
        text: "DELETE FROM bpmn_platform.definition_engine_deployments WHERE first_run_id = $1 AND ((process_id = $2 AND version = $3) OR deployment_id = $4)",
        values,
      });
      await session.query({
        text: "INSERT INTO bpmn_platform.definition_engine_deployments (first_run_id, process_id, version, deployment_id) VALUES ($1, $2, $3, $4)",
        values,
      });
    });
  }

  async forgetDeployment(engineRunId: string, { processId, version }: DefinitionReference): Promise<void> {
    await this.#runtime.query({
      text: "DELETE FROM bpmn_platform.definition_engine_deployments WHERE first_run_id = $1 AND process_id = $2 AND version = $3",
      values: [engineRunId, encodePostgresqlText(processId), version],
    });
  }

  async unregisteredVersion(processId: string, sourceSha256: string): Promise<UnregisteredVersion | null> {
    const { rows: [row] } = await this.#runtime.query({
      text: `
        SELECT definition.version, registration.state FROM bpmn_platform.definition_versions AS definition
        LEFT JOIN bpmn_platform.definition_engine_registrations AS registration USING (process_id, version)
        WHERE process_id = $1 AND definition.source_sha256 = $2 AND (registration.state IS NULL OR registration.state = 'refused')
        ORDER BY registration.state IS NOT NULL, definition.version DESC LIMIT 1
      `,
      values: [encodePostgresqlText(processId), sourceSha256],
    });
    return row === undefined ? null : { processId, version: requirePositiveSafeInteger(row, "version"), registration: row.state === null ? "pending" : "refused" };
  }

  async get(reference: DefinitionReference): Promise<DefinitionMetadata | null> {
    const result = await this.#runtime.query({
      text: `
        SELECT * FROM bpmn_platform.definition_versions
        WHERE process_id = $1 AND version = $2
      `,
      values: [encodePostgresqlText(reference.processId), reference.version],
    });
    const row = result.rows[0];
    return row === undefined ? null : decodeDefinitionMetadata(row);
  }

  async engineName(reference: DefinitionReference): Promise<PublicationDefinitionIdentity | null> {
    const { rows: [row] } = await this.#runtime.query({
      text: `
        SELECT source_sha256, semantic_profile, source_overlay_id, source_overlay_sha256 FROM bpmn_platform.definition_versions
        WHERE process_id = $1 AND version = $2
      `,
      values: [encodePostgresqlText(reference.processId), reference.version],
    });
    return row === undefined ? null : publicationDefinition({ ...reference, ...decodeEngineName(row) });
  }

  async getHumanTaskCatalog(
    reference: DefinitionReference,
  ): Promise<HumanTaskCatalogV1 | null> {
    const result = await this.#runtime.query({
      text: `
        SELECT human_task_catalog_json, semantic_profile, source_sha256
        FROM bpmn_platform.definition_versions
        WHERE process_id = $1 AND version = $2
      `,
      values: [encodePostgresqlText(reference.processId), reference.version],
    });
    const row = result.rows[0];
    return row === undefined
      ? null
      : decodeBoundHumanTaskCatalog(row, reference);
  }
}

/** The number after the highest one given and after `above`; the head stays locked until the version is stored. */
async function allocateVersion(
  session: PostgresqlSession,
  processId: string,
  above: number,
): Promise<number> {
  const result = await session.query({
    text: `
      INSERT INTO bpmn_platform.definition_version_heads AS head (process_id, next_version)
      VALUES ($1, $2::bigint + 2)
      ON CONFLICT (process_id) DO UPDATE
      SET next_version = GREATEST(head.next_version, $2::bigint + 1) + 1
      RETURNING next_version - 1 AS version
    `,
    values: [encodePostgresqlText(processId), above],
  });
  const row = result.rows[0];
  if (row === undefined) {
    throw new TypeError("PostgreSQL definition allocation returned no version");
  }
  return requirePositiveSafeInteger(row, "version");
}

/** `version` where none is stored under it, else `null`. The head is locked first, as `allocateVersion` locks it, and stays above it. */
async function freeVersion(session: PostgresqlSession, processId: string, version: number): Promise<number | null> {
  const values = [encodePostgresqlText(processId), version];
  await session.query({
    text: `
      INSERT INTO bpmn_platform.definition_version_heads AS head (process_id, next_version)
      VALUES ($1, $2::bigint + 1)
      ON CONFLICT (process_id) DO UPDATE
      SET next_version = GREATEST(head.next_version, EXCLUDED.next_version)
    `,
    values,
  });
  const { rows } = await session.query({ text: "SELECT 1 FROM bpmn_platform.definition_versions WHERE process_id = $1 AND version = $2", values });
  return rows.length === 0 ? version : null;
}

/** Keeps why the engine did not take a pending version for its calls, or that there is no such reason any more, as one statement. */
export async function recordPostgresqlCallRefusal(session: PostgresqlSession, { processId, version }: DefinitionReference, refusal: CallRefusal | null): Promise<void> {
  await session.query({
    text: "UPDATE bpmn_platform.definition_processes SET refusal_json = $3 WHERE process_id = $1 AND version = $2",
    values: [encodePostgresqlText(processId), version, refusalSqlValue(refusal)],
  });
}

/**
 * Records a version's engine registration answer in `session`, with what it told, as one statement; an answer once recorded is kept. The
 * platform's words for a refusal of its own go before it in one of their own: without the answer the version is still pending.
 */
export async function recordPostgresqlEngineRegistration(
  session: PostgresqlSession,
  reference: DefinitionReference,
  registration: DefinitionEngineRegistration,
  registered: RegisteredDefinition | null,
): Promise<void> {
  const record = `
    INSERT INTO bpmn_platform.definition_engine_registrations (process_id, version, state, refusal_code)
    VALUES ($1, $2, $3, $4)
    ON CONFLICT (process_id, version) DO NOTHING
  `;
  const values = [encodePostgresqlText(reference.processId), reference.version, registration.state, registration.state === "refused" ? registration.code : null];
  if (registration.state === "refused" && registration.evidence !== undefined) {
    await recordPostgresqlCallRefusal(session, reference, { code: registration.code, evidence: registration.evidence });
  }
  if (registered === null) {
    await session.query({ text: record, values });
    return;
  }
  const { numbers, calls, direct, newest, reached, otherFiles } = registeredSqlValues(reference, registered);
  const ofOtherFiles = otherFiles.flatMap(({ file, newest: processes }) => processes.map(([name, number]) => ({ name, number, file })));
  // A version stored before the table was has no row in it yet. The names go in one order, so that two registrations wait and never lock each other.
  await session.query({
    text: `
      WITH recorded AS (${record}), kept AS (
        SELECT 1 WHERE NOT EXISTS (
          SELECT 1 FROM bpmn_platform.definition_engine_registrations WHERE process_id = $1 AND version = $2 AND state = 'refused'
        )
      ), processes AS (
        INSERT INTO bpmn_platform.definition_processes (process_id, version, declared_json, called_json, engine_versions_json, calls_json, direct_json)
        SELECT $1, $2, $5::text, $6::text, $7::text, $8::text, $9::text FROM kept
        ON CONFLICT (process_id, version) DO UPDATE
        SET declared_json = COALESCE(definition_processes.declared_json, excluded.declared_json), engine_versions_json = excluded.engine_versions_json,
          calls_json = excluded.calls_json, direct_json = excluded.direct_json, refusal_json = NULL
      ), earlier AS (
        SELECT named.process_id, named.version, named.numbers FROM kept, unnest($16::bytea[], $17::bigint[], $18::text[], $19::text[]) AS named (process_id, version, sha256, numbers)
        INNER JOIN bpmn_platform.definition_versions AS stored ON stored.process_id = named.process_id AND stored.version = named.version AND stored.source_sha256 = named.sha256
        INNER JOIN bpmn_platform.definition_engine_registrations AS registration
          ON registration.process_id = named.process_id AND registration.version = named.version AND registration.state = 'registered'
        LEFT JOIN bpmn_platform.definition_processes AS processes ON processes.process_id = named.process_id AND processes.version = named.version
        WHERE processes.declared_json IS NULL
      ), known AS (
        INSERT INTO bpmn_platform.definition_processes AS held (process_id, version, called_json, engine_versions_json, calls_json, direct_json)
        SELECT process_id, version, '[]', numbers, $20::text, '[]' FROM earlier ORDER BY process_id, version
        ON CONFLICT (process_id, version) DO UPDATE SET engine_versions_json = (
          SELECT jsonb_agg(DISTINCT number)::text FROM jsonb_array_elements(held.engine_versions_json::jsonb || excluded.engine_versions_json::jsonb) AS number
        ) WHERE held.declared_json IS NULL
      ), newest AS (
        INSERT INTO bpmn_platform.definition_newest_processes AS held (name, number, process_id, version)
        SELECT DISTINCT ON (told.name) told.name, told.number, told.process_id, told.version FROM (
          SELECT own.name COLLATE "C" AS name, own.number, $1::bytea AS process_id, $2::bigint AS version FROM kept, unnest($10::text[], $11::bigint[]) AS own (name, number)
          UNION ALL
          SELECT other.name, other.number, earlier.process_id, earlier.version
          FROM earlier INNER JOIN unnest($21::text[], $22::bigint[], $23::bytea[], $24::bigint[]) AS other (name, number, process_id, version) USING (process_id, version)
        ) AS told ORDER BY told.name, told.number DESC, told.version DESC
        ON CONFLICT (name) DO UPDATE SET number = excluded.number, process_id = excluded.process_id, version = excluded.version WHERE ${isNewer}
      )
      INSERT INTO bpmn_platform.definition_reached_processes (process_id, version, caller, caller_number, called, called_number)
      SELECT $1, $2, way.caller, way.caller_number, way.called, way.called_number
      FROM kept, unnest($12::text[], $13::bigint[], $14::text[], $15::bigint[]) AS way (caller, caller_number, called, called_number)
      ON CONFLICT DO NOTHING
    `,
    values: [
      ...values, ...processesSqlValues({ declared: registered.numbers.map(({ processId }) => processId), called: [] }), numbers, calls, direct,
      newest.map(([name]) => name), newest.map(([, number]) => number),
      reached.map(([caller]) => caller), reached.map(([, number]) => number), reached.map(([, , called]) => called), reached.map(([, , , number]) => number),
      otherFiles.map(({ file }) => encodePostgresqlText(file.processId)), otherFiles.map(({ file }) => file.version), otherFiles.map(({ file }) => file.sourceSha256),
      otherFiles.map((one) => one.numbers), noCallsSqlValue,
      ofOtherFiles.map(({ name }) => name), ofOtherFiles.map(({ number }) => number),
      ofOtherFiles.map(({ file }) => encodePostgresqlText(file.processId)), ofOtherFiles.map(({ file }) => file.version),
    ],
  });
}

const decodePendingReference = (row: PostgresqlRow): PendingDefinitionReference => ({ processId: requireNonemptyByteText(row, "process_id"), version: storedVersionNumber(row.version) });
