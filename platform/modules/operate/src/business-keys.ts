import type { DatabaseSync } from "node:sqlite";

import type { FlowNodeOccurrenceBatch, PublicationIdentity } from "@bpmn-lean/platform-contracts";
import type { PostgresqlRow, PostgresqlRuntime, PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";

import { encodePostgresqlByteText, requirePostgresqlByteText } from "./process-instance-values.js";

const exactText = new TextDecoder("utf-8", { fatal: true, ignoreBOM: true });

/** One of the instances that a started one hosts: itself, or one that a Call Activity in it began at any depth. */
export type HostedInstance = Readonly<{ hostingProcessInstanceId: string; processInstanceId: string }>;

/** The business key of one instance, and the process it runs. Several instances may have the same key. */
export type StoredBusinessKey = HostedInstance & Readonly<{ processId: string; businessKey: string }>;

/** `damaged` counts the rows that could not be read. They keep nobody from the other keys. */
export type BusinessKeyReading = Readonly<{ keys: readonly StoredBusinessKey[]; damaged: number }>;

/**
 * The keys of the instances that began in `batches`. A called instance has the key its Call Activity gave it, or none, and never
 * inherits one. The engine admits an empty key, which names nothing.
 */
export function businessKeysOf({ processInstanceId, definition }: PublicationIdentity, batches: readonly FlowNodeOccurrenceBatch[]): readonly StoredBusinessKey[] {
  return batches.flatMap(({ transitions }) => transitions).flatMap(({ instances }) => instances ?? []).flatMap((record) =>
    record.businessKey === null || record.businessKey === "" || !record.businessKey.isWellFormed() ? [] : [{
      hostingProcessInstanceId: processInstanceId,
      processInstanceId: record.processInstanceId,
      processId: record.definition?.key ?? definition.ref.definitionKey,
      businessKey: record.businessKey,
    }]);
}

const table = "bpmn_platform.operate_business_keys";

/** Keeps `keys` in one statement, and none where there are none. The caller holds the registration of their hosting instance. */
export async function storePostgresqlBusinessKeys(session: PostgresqlSession, keys: readonly StoredBusinessKey[]): Promise<void> {
  if (keys.length === 0) return;
  await session.query({
    text: `
      INSERT INTO ${table} (hosting_process_instance_id, process_instance_id, process_id, business_key)
      SELECT * FROM unnest($1::bytea[], $2::bytea[], $3::bytea[], $4::bytea[])
      ON CONFLICT DO NOTHING
    `,
    values: [
      keys.map((key) => encodePostgresqlByteText(key.hostingProcessInstanceId)),
      keys.map((key) => encodePostgresqlByteText(key.processInstanceId)),
      keys.map((key) => encodePostgresqlByteText(key.processId)),
      keys.map((key) => encodePostgresqlByteText(key.businessKey)),
    ],
  });
}

/**
 * The keys of `instances`, each of which is named once. A search in the list of tasks asks for thousands. With `IN` the server chooses
 * between the primary key and the whole table by its estimates, and the table also holds the keys of every instance that has ended.
 * The limit keeps the inner query apart, so that each instance is looked up by itself, however large the table is.
 */
export async function readPostgresqlBusinessKeys(runtime: Pick<PostgresqlRuntime, "query">, instances: readonly HostedInstance[]): Promise<BusinessKeyReading> {
  const { rows } = await runtime.query({
    text: `
      SELECT kept.* FROM unnest($1::bytea[], $2::bytea[]) AS asked (hosting, own)
      CROSS JOIN LATERAL (
        SELECT hosting_process_instance_id, process_instance_id, process_id, business_key FROM ${table}
        WHERE hosting_process_instance_id = asked.hosting AND process_instance_id = asked.own LIMIT 1
      ) AS kept
    `,
    values: [
      instances.map((instance) => encodePostgresqlByteText(instance.hostingProcessInstanceId)),
      instances.map((instance) => encodePostgresqlByteText(instance.processInstanceId)),
    ],
  });
  const keys = readableKeys(rows);
  return { keys, damaged: rows.length - keys.length };
}

function readableKeys(rows: readonly PostgresqlRow[]): readonly StoredBusinessKey[] {
  return rows.flatMap((row) => {
    try {
      return [{
        hostingProcessInstanceId: requirePostgresqlByteText(row, "hosting_process_instance_id"),
        processInstanceId: requirePostgresqlByteText(row, "process_instance_id"),
        processId: requirePostgresqlByteText(row, "process_id"),
        businessKey: requirePostgresqlByteText(row, "business_key"),
      }];
    } catch {
      return [];
    }
  });
}

/** The hosting instances of one exact key, which `parameter` names. The digest finds them in the index, and the key itself decides. */
export function postgresqlHostsOfBusinessKey(parameter: string): string {
  return `SELECT hosting_process_instance_id FROM ${table} WHERE sha256(business_key) = sha256(${parameter}::bytea) AND business_key = ${parameter}::bytea`;
}

export async function findCalledWithPostgresqlBusinessKey(runtime: PostgresqlRuntime, hosts: readonly string[], businessKey: string): Promise<readonly StoredBusinessKey[]> {
  const { rows } = await runtime.query({
    text: `
      SELECT DISTINCT ON (hosting_process_instance_id) hosting_process_instance_id, process_instance_id, process_id, business_key FROM ${table}
      WHERE sha256(business_key) = sha256($2::bytea) AND business_key = $2::bytea
        AND hosting_process_instance_id = ANY($1::bytea[]) AND process_instance_id <> hosting_process_instance_id
      ORDER BY hosting_process_instance_id, process_instance_id
    `,
    values: [hosts.map(encodePostgresqlByteText), encodePostgresqlByteText(businessKey)],
  });
  return readableKeys(rows);
}

export const businessKeysTableSql = `
  CREATE TABLE business_keys (
    hosting_process_instance_id TEXT NOT NULL,
    process_instance_id TEXT NOT NULL,
    process_id TEXT NOT NULL CHECK (length(process_id) > 0),
    business_key TEXT NOT NULL CHECK (length(CAST(business_key AS BLOB)) > 0),
    PRIMARY KEY (hosting_process_instance_id, process_instance_id)
  ) STRICT
`;

export function storeSqliteBusinessKeys(database: DatabaseSync, keys: readonly StoredBusinessKey[]): void {
  if (keys.length === 0) return;
  const insert = database.prepare("INSERT INTO business_keys VALUES (?, ?, ?, ?) ON CONFLICT DO NOTHING");
  for (const key of keys) insert.run(key.hostingProcessInstanceId, key.processInstanceId, key.processId, key.businessKey);
}

export function readSqliteBusinessKeys(database: DatabaseSync, instances: readonly HostedInstance[]): BusinessKeyReading {
  const select = database.prepare(`
    SELECT CAST(process_id AS BLOB) AS process_id, CAST(business_key AS BLOB) AS business_key
    FROM business_keys WHERE hosting_process_instance_id = ? AND process_instance_id = ?
  `);
  // SQLite keeps bytes that are no text in a text column, and reading them as text would show another key.
  let damaged = 0;
  const keys = instances.flatMap(({ hostingProcessInstanceId, processInstanceId }) => {
    const row = select.get(hostingProcessInstanceId, processInstanceId);
    if (row === undefined) return [];
    try {
      return [{
        hostingProcessInstanceId, processInstanceId,
        processId: exactText.decode(row.process_id as Uint8Array), businessKey: exactText.decode(row.business_key as Uint8Array),
      }];
    } catch {
      damaged += 1;
      return [];
    }
  });
  return { keys, damaged };
}

export function findCalledWithSqliteBusinessKey(database: DatabaseSync, hosts: readonly string[], businessKey: string): readonly StoredBusinessKey[] {
  const select = database.prepare(`
    SELECT process_instance_id, process_id FROM business_keys
    WHERE hosting_process_instance_id = ? AND process_instance_id <> hosting_process_instance_id AND business_key = ?
    ORDER BY process_instance_id LIMIT 1
  `);
  return hosts.flatMap((hostingProcessInstanceId) => {
    const row = select.get(hostingProcessInstanceId, businessKey);
    return row === undefined ? [] : [{
      hostingProcessInstanceId, processInstanceId: String(row.process_instance_id), processId: String(row.process_id), businessKey,
    }];
  });
}
