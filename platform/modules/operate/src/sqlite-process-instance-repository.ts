import { DatabaseSync } from "node:sqlite";
import type { SQLInputValue, SQLOutputValue } from "node:sqlite";
import { UndecodableValueError, decodeDeployedDefinitionVersion } from "@bpmn-lean/platform-contracts";
import type { DeployedDefinitionVersion, PublicProcessInstanceIdentity } from "@bpmn-lean/platform-contracts";
import { exactRows, iterateExactRows } from "@bpmn-lean/platform-recovery-runtime";

import { findCalledWithSqliteBusinessKey, readSqliteBusinessKeys, storeSqliteBusinessKeys } from "./business-keys.js";
import type { BusinessKeyReading, HostedInstance, StoredBusinessKey } from "./business-keys.js";
import {
  ProcessInstanceIdentityIntegrityError,
  ProcessInstanceStoredValueError,
} from "./contracts.js";
import type {
  LocalProcessInstanceRepository,
  ProcessInstanceRepositoryQuery,
  FoundProcessInstance,
  StoredProcessInstance,
  UnreadableProcessInstance,
  UnreadableRegistration,
} from "./contracts.js";
import type {
  ConfirmedProcessOperationsPublication,
  ConfirmedProcessStart,
  OperateProcessObservation,
  OperateProcessRegistration,
} from "./incident-contracts.js";
import {
  requireNonemptyString,
  requireObservation,
  requirePositiveSafeInteger,
  sameJson,
  snapshotConfirmedPublication,
  startedBusinessKey,
} from "./incident-values.js";
import { readReleasedAt } from "./instance-release-storage.js";
import {
  decodeStoredProcessInstanceIdentity,
  encodeProcessInstanceIdentity,
  isStoredInstanceDamage,
  requireNotHeldBack,
  storedValue,
} from "./process-instance-values.js";
import type { InstancesHeldBack } from "./process-instance-values.js";
import { initializeOperateSchema } from "./sqlite-operate-schema.js";

const defaultBusyTimeoutMs = 5_000;

type ExactStart = ConfirmedProcessOperationsPublication & Readonly<{ encoded: string; keys: readonly StoredBusinessKey[] }>;

/**
 * Why the record of an instance is not known to be the one of its confirmed start: it says something else, which is `held`, or could not be
 * read. `mayBeSound` tells a mistake in the program from damage.
 */
export type ConfirmedStartFinding = Readonly<{ damage: unknown; held?: ConfirmedProcessOperationsPublication; mayBeSound?: boolean }>;

/** Durable exact confirmed-Process registry and private observation classification. */
export class SqliteProcessInstanceRepository implements LocalProcessInstanceRepository, InstancesHeldBack {
  readonly #database: DatabaseSync;
  /** Why the record of an instance is not the one of its confirmed start or was not compared with it, by the ID, as the start of this process found it. */
  readonly #refused = new Map<string, Readonly<{ cause: unknown; versions: readonly DeployedDefinitionVersion[] }>>();

  constructor(databaseFile: string, busyTimeoutMs: number = defaultBusyTimeoutMs) {
    requirePositiveSafeInteger(busyTimeoutMs, "busyTimeoutMs");
    this.#database = new DatabaseSync(databaseFile);
    this.#database.exec(`PRAGMA busy_timeout = ${busyTimeoutMs}`);
    try {
      initializeOperateSchema(this.#database);
    } catch (error: unknown) {
      this.#database.close();
      throw error;
    }
  }

  get isOpen(): boolean {
    return this.#database.isOpen;
  }

  /** Serializes same-ID writers so exact publication bytes converge and drift fails. */
  async recordConfirmed(start: ConfirmedProcessStart): Promise<number> {
    const recorded = this.#record(exactStart(start));
    if (typeof recorded === "number") return recorded;
    throw recorded.damage;
  }

  /** The place of the instance, or why its record is not the one of `start`; then nothing is written. Only a failure of the database throws. */
  #record({ instance, locator, encoded, keys }: ExactStart): number | ConfirmedStartFinding {
    return this.#transaction(() => {
      const existing = this.#registrationRow(instance.processInstanceId);
      const compared = existing === undefined ? null : comparedWithStart(existing, instance, locator);
      if (compared !== null && typeof compared !== "number") return compared;
      storeSqliteBusinessKeys(this.#database, keys);
      if (compared !== null) return compared;
      const result = this.#database.prepare(`
        INSERT INTO process_instances (
          process_instance_id,
          process_id,
          definition_version,
          source_sha256,
          public_identity_json,
          process_locator,
          observation
        ) VALUES (?, ?, ?, ?, ?, ?, 'active')
      `).run(
        instance.processInstanceId,
        instance.definition.processId,
        instance.definition.version,
        instance.definition.source.sha256,
        encoded,
        locator,
      );
      return requirePositiveSafeInteger(
        result.lastInsertRowid,
        "inserted Process-instance ordinal",
      );
    });
  }

  /**
   * Records an instance like `recordConfirmed` and tells what is wrong where its record says something else, with what it says, or could not
   * be compared. A failure of the database rejects.
   */
  async replayConfirmed(start: ConfirmedProcessStart): Promise<ConfirmedStartFinding | null> {
    let exact: ExactStart;
    try {
      exact = exactStart(start);
    } catch (damage: unknown) {
      return { damage, mayBeSound: true };
    }
    const recorded = this.#record(exact);
    return typeof recorded === "number" ? null : recorded;
  }

  async recorded(processInstanceId: string): Promise<ConfirmedProcessOperationsPublication | null> {
    const row = this.#registrationRow(processInstanceId);
    const read = row === undefined ? undefined : this.#readRegistrationRow(row);
    return read === undefined || isUnreadable(read) ? null : { instance: read.instance, locator: read.locator };
  }

  /**
   * A record that contradicts its start, or that nobody could compare with it, could be read as right, so this object refuses it from now
   * on like one that cannot be read, for the reason `damage`. `versions` are those it may belong to, as the start and the records name them.
   */
  refuse(processInstanceId: string, damage: unknown, versions: readonly DeployedDefinitionVersion[] = []): void {
    this.#refused.set(processInstanceId, { cause: damage instanceof ProcessInstanceIdentityIntegrityError ? new ProcessInstanceStoredValueError(damage) : damage, versions });
  }

  refusal(processInstanceId: string): Readonly<{ cause: unknown }> | undefined {
    return this.#refused.get(processInstanceId);
  }

  all(): ReturnType<InstancesHeldBack["all"]> {
    return Array.from(this.#refused, ([processInstanceId, refusal]) => ({ processInstanceId, ...refusal }));
  }

  async takeUp(publication: ConfirmedProcessOperationsPublication, ended: boolean, lost: boolean): Promise<void> {
    const { processInstanceId } = snapshotConfirmedPublication(publication).instance;
    await this.recordConfirmed(publication);
    this.#transaction(() => {
      if (lost) this.#database.prepare("INSERT INTO taken_up_instances (process_instance_id) VALUES (?) ON CONFLICT DO NOTHING").run(processInstanceId);
      if (ended) this.#database.prepare("UPDATE process_instances SET observation = 'closed' WHERE process_instance_id = ?").run(processInstanceId);
    });
  }

  async readBusinessKeys(instances: readonly HostedInstance[]): Promise<BusinessKeyReading> {
    return readSqliteBusinessKeys(this.#database, instances);
  }

  async findCalledWithBusinessKey(hosts: readonly string[], businessKey: string): Promise<readonly StoredBusinessKey[]> {
    return findCalledWithSqliteBusinessKey(this.#database, hosts, businessKey);
  }

  async getRegistration(
    processInstanceId: string,
  ): Promise<OperateProcessRegistration | null> {
    const row = this.#registrationRow(
      requireNonemptyString(processInstanceId, "processInstanceId"),
    );
    return row === undefined ? null : decodeRegistrationRow(this.#unrefused(row));
  }

  async listNonclosed(
    limit: number,
    after?: OperateProcessRegistration,
  ): Promise<ReadonlyArray<OperateProcessRegistration>> {
    requirePositiveSafeInteger(limit, "limit");
    const readable: OperateProcessRegistration[] = [];
    // The limit counts what can be read, since a page that is not full is taken for the last one.
    for (const row of this.#nonclosedRows(after?.ordinal)) {
      const read = this.#readRegistrationRow(row);
      if (isUnreadable(read)) continue;
      readable.push(read);
      if (readable.length === limit) break;
    }
    return readable;
  }

  async listUnreadable(): Promise<ReadonlyArray<UnreadableRegistration>> {
    return [...this.#nonclosedRows()].map((row) => this.#readRegistrationRow(row)).filter(isUnreadable);
  }

  #nonclosedRows(afterOrdinal?: number): Iterable<Record<string, SQLOutputValue>> {
    return iterateExactRows(this.#database.prepare(`
      SELECT ordinal, process_instance_id, process_id, definition_version, source_sha256, public_identity_json, process_locator, observation
      FROM process_instances
      WHERE observation != 'closed' ${afterOrdinal === undefined ? "" : "AND ordinal > ?"}
      ORDER BY ordinal
    `), ...(afterOrdinal === undefined ? [] : [afterOrdinal]));
  }

  /** The place of the registration made last, 0 before the first. */
  newestOrdinal(): number {
    return Number(this.#database.prepare("SELECT coalesce(max(ordinal), 0) AS newest FROM process_instances").get()?.newest);
  }

  /** The registrations that are not closed, and the closed ones behind `ordinal`, without those that cannot be read. */
  listOpenOrBegunAfter(ordinal: number): readonly OperateProcessRegistration[] {
    return exactRows(this.#database.prepare(`
      SELECT ordinal, process_instance_id, process_id, definition_version, source_sha256, public_identity_json, process_locator, observation
      FROM process_instances
      WHERE observation != 'closed' OR ordinal > ?
      ORDER BY ordinal
    `), ordinal).flatMap((row) => {
      const read = this.#readRegistrationRow(row);
      return isUnreadable(read) ? [] : [read];
    });
  }

  /** Keeps keys that the steps of an instance told; one that is kept already stays. */
  keepBusinessKeys(keys: readonly StoredBusinessKey[]): void {
    if (keys.length > 0) this.#transaction(() => { storeSqliteBusinessKeys(this.#database, keys); });
  }

  async recordObservation(
    processInstanceId: string,
    observation: OperateProcessObservation,
  ): Promise<void> {
    const exactId = requireNonemptyString(processInstanceId, "processInstanceId");
    const exactObservation = requireObservation(observation);
    const changes = this.#database.prepare(`
      UPDATE process_instances
      SET observation = CASE
        WHEN observation = 'closed' THEN observation
        ELSE ?
      END
      WHERE process_instance_id = ?
    `).run(exactObservation, exactId).changes;
    if (changes !== 1) {
      throw new ProcessInstanceIdentityIntegrityError(exactId);
    }
  }

  /** Cross-checks every selected public snapshot with the columns beside it before returning it. */
  async search(
    query: ProcessInstanceRepositoryQuery,
    passOver?: (row: UnreadableProcessInstance) => void,
  ): Promise<ReadonlyArray<FoundProcessInstance>> {
    requireRepositoryQuery(query);
    const parameters: SQLInputValue[] = [];
    let where = addFilter("", parameters, "process_instance_id", query.processInstanceId);
    for (const [column, path, value] of [
      ["process_id", "$.definition.processId", query.processId],
      ["definition_version", "$.definition.version", query.version],
      ["source_sha256", "$.definition.source.sha256", query.sourceSha256],
    ] as const) {
      where = passOver === undefined ? addFilter(where, parameters, column, value) : this.#addFilterWithDamaged(where, parameters, column, path, value);
    }
    if (query.businessKey !== undefined) {
      where = appendSqlPredicate(where, "process_instance_id IN (SELECT hosting_process_instance_id FROM business_keys WHERE business_key = ?)");
      parameters.push(query.businessKey);
    }
    if (query.beforeOrdinal !== undefined) {
      where = appendSqlPredicate(where, "ordinal < ?");
      parameters.push(query.beforeOrdinal);
    }
    parameters.push(query.limit);
    return exactRows(this.#database.prepare(`
      SELECT
        ordinal,
        process_instance_id,
        process_id,
        definition_version,
        source_sha256,
        public_identity_json,
        EXISTS (SELECT 1 FROM taken_up_instances AS taken WHERE taken.process_instance_id = process_instances.process_instance_id) AS taken_up,
        (
          SELECT json_array(release.recorded_at_epoch_ms, released.last_read_at_epoch_ms)
          FROM released_instances AS released JOIN instance_releases AS release USING (release_id)
          WHERE released.process_instance_id = process_instances.process_instance_id
        ) AS released_at
      FROM process_instances
      ${where}
      ORDER BY ordinal DESC
      LIMIT ?
    `), ...parameters).flatMap((row) => {
      try {
        return [{ ...decodeIdentityRow(this.#unrefused(row)), takenUp: row.taken_up === 1, released: storedValue(() => readReleasedAt(row.released_at)) }];
      } catch (cause: unknown) {
        if (passOver === undefined) throw cause;
        passOver({ ordinal: requirePositiveSafeInteger(row.ordinal, "ordinal"), processInstanceId: storedKey(row), cause });
        return [];
      }
    });
  }

  close(): void {
    if (this.#database.isOpen) this.#database.close();
  }

  /**
   * Filters like `addFilter`, and finds damaged rows with the others: a row also matches by its identity, by one that cannot be read,
   * and where it is refused, since nobody can say then that it does not belong to the filter.
   */
  #addFilterWithDamaged(where: string, parameters: SQLInputValue[], column: string, path: string, value: string | number | undefined): string {
    if (value === undefined) return where;
    parameters.push(value, path, value, JSON.stringify([...this.#refused.keys()]));
    return appendSqlPredicate(where, `(${column} = ?
      OR CASE WHEN json_valid(public_identity_json) THEN json_extract(public_identity_json, ?) = ? ELSE 1 END
      OR process_instance_id IN (SELECT value FROM json_each(?)))`);
  }

  #unrefused(row: Record<string, SQLOutputValue>): Record<string, SQLOutputValue> {
    requireNotHeldBack(this, storedKey(row));
    return row;
  }

  #readRegistrationRow(row: Record<string, SQLOutputValue>): OperateProcessRegistration | UnreadableRegistration {
    try {
      return decodeRegistrationRow(this.#unrefused(row));
    } catch (cause: unknown) {
      return { processInstanceId: storedKey(row), cause };
    }
  }

  #registrationRow(processInstanceId: string): Record<string, SQLOutputValue> | undefined {
    return exactRows(this.#database.prepare(`
      SELECT
        ordinal,
        process_instance_id,
        process_id,
        definition_version,
        source_sha256,
        public_identity_json,
        process_locator,
        observation
      FROM process_instances
      WHERE process_instance_id = ?
    `), processInstanceId)[0];
  }

  #transaction<T>(run: () => T): T {
    this.#database.exec("BEGIN IMMEDIATE");
    try {
      const result = run();
      this.#database.exec("COMMIT");
      return result;
    } catch (error: unknown) {
      if (this.#database.isTransaction) this.#database.exec("ROLLBACK");
      throw error;
    }
  }
}

function exactStart({ businessKey, ...publication }: ConfirmedProcessStart): ExactStart {
  const { instance, locator } = snapshotConfirmedPublication(publication);
  return { instance, locator, encoded: encodeProcessInstanceIdentity(instance), keys: startedBusinessKey(instance, businessKey) };
}

/** Called in the transaction that writes, so that no change comes between the reading and what follows from it. */
function comparedWithStart(row: Record<string, SQLOutputValue>, instance: PublicProcessInstanceIdentity, locator: string): number | ConfirmedStartFinding {
  try {
    const stored = decodeRegistrationRow(row);
    if (sameJson(stored.instance, instance) && stored.locator === locator) return stored.ordinal;
    return { damage: new ProcessInstanceIdentityIntegrityError(instance.processInstanceId), held: { instance: stored.instance, locator: stored.locator } };
  } catch (damage: unknown) {
    return isStoredInstanceDamage(damage) ? { damage } : { damage, mayBeSound: true };
  }
}

function snapshotDefinition(
  definition: DeployedDefinitionVersion,
): DeployedDefinitionVersion {
  return decodeDeployedDefinitionVersion(definition, "population definition");
}

/** The key a row is stored under, for the log only: it can be what is damaged. */
function storedKey(row: Record<string, SQLOutputValue>): string {
  return typeof row.process_instance_id === "string" ? row.process_instance_id : "";
}

function isUnreadable(read: OperateProcessRegistration | UnreadableRegistration): read is UnreadableRegistration {
  return "cause" in read;
}

export function decodeRegistrationRow(
  row: Record<string, SQLOutputValue>,
): OperateProcessRegistration {
  const { ordinal, instance } = decodeIdentityRow(row);
  return storedValue(() => ({
    ordinal, instance, locator: requireNonemptyString(row.process_locator, "process_locator"), observation: requireObservation(row.observation),
  }));
}

function decodeIdentityRow(row: Record<string, SQLOutputValue>): StoredProcessInstance {
  return storedValue(() => {
    const ordinal = requirePositiveSafeInteger(row.ordinal, "ordinal");
    const processInstanceId = requireNonemptyString(row.process_instance_id, "process_instance_id");
    const processId = requireNonemptyString(row.process_id, "process_id");
    const definitionVersion = requirePositiveSafeInteger(row.definition_version, "definition_version");
    const sourceSha256 = requireNonemptyString(row.source_sha256, "source_sha256");
    const encoded = requireNonemptyString(row.public_identity_json, "public_identity_json");
    const instance = decodeStoredProcessInstanceIdentity(encoded);
    if (
      instance.processInstanceId !== processInstanceId ||
      instance.definition.processId !== processId ||
      instance.definition.version !== definitionVersion ||
      instance.definition.source.sha256 !== sourceSha256
    ) {
      throw new UndecodableValueError("stored Process-instance filter columns disagree");
    }
    return { ordinal, instance };
  });
}

function addFilter(
  where: string,
  parameters: SQLInputValue[],
  column: string,
  value: string | number | undefined,
): string {
  if (value === undefined) return where;
  parameters.push(value);
  return appendSqlPredicate(where, `${column} = ?`);
}

function appendSqlPredicate(where: string, predicate: string): string {
  return where.length === 0 ? `WHERE ${predicate}` : `${where} AND ${predicate}`;
}

function requireRepositoryQuery(query: ProcessInstanceRepositoryQuery): void {
  requirePositiveSafeInteger(query.limit, "query.limit");
  if (query.beforeOrdinal !== undefined) {
    requirePositiveSafeInteger(query.beforeOrdinal, "query.beforeOrdinal");
  }
}
