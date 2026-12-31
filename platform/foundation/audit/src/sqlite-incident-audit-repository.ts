import { DatabaseSync } from "node:sqlite";
import type { SQLInputValue, SQLOutputValue } from "node:sqlite";

import {
  decodeIncidentAuditEvent,
  decodePublicEffectIncidentId,
  incidentAuditSubjectColumns,
} from "@bpmn-lean/platform-contracts";
import type { IncidentAuditEvent } from "@bpmn-lean/platform-contracts";

import {
  IncidentAuditEventIntegrityError,
  IncidentAuditSchemaResetRequiredError,
  IncidentAuditStoredValueError,
} from "./incident-audit-contracts.js";
import {
  auditPageSql,
  contradictsFiltersSql,
  hostingProcessInstanceFilter,
  incidentAuditFilters,
  selectsByFiltersSql,
} from "./audit-filter.js";
import type { AuditFilter } from "./audit-filter.js";
import {
  readBoundedAuditSnapshot,
} from "./bounded-audit-snapshot.js";
import type {
  IncidentAuditRepository,
  IncidentAuditRepositoryQuery,
  StoredIncidentAuditEvent,
} from "./incident-audit-contracts.js";
import type {
  AuditSnapshotLimits,
  AuditStreamSnapshot,
} from "./bounded-audit-snapshot.js";

const schemaEpoch = 6;
/** The epochs whose events all name an incident, and an incident or a held step: each is opened by widening its table, which keeps every event. */
const incidentOnlySchemaEpoch = 4;
const stepOnlySchemaEpoch = 5;

/** What this release can open of an earlier incident audit store, and how it refuses another. */
export const incidentAuditSqliteStore = Object.freeze({
  readableEpochs: Object.freeze([incidentOnlySchemaEpoch, stepOnlySchemaEpoch, schemaEpoch]),
  filledWhenMade: Object.freeze(["incident_audit_sink_head"]),
  resetRequired: () => new IncidentAuditSchemaResetRequiredError(),
});
const defaultBusyTimeoutMs = 5_000;
const expectedSchemaObjects = [
  ["index", "incident_audit_host_ordinal", "incident_audit_events"],
  ["index", "sqlite_autoindex_incident_audit_events_1", "incident_audit_events"],
  ["index", "sqlite_autoindex_incident_audit_events_2", "incident_audit_events"],
  ["table", "incident_audit_events", "incident_audit_events"],
  ["table", "incident_audit_sink_head", "incident_audit_sink_head"],
] as const;
const eventTableSql = `
  CREATE TABLE incident_audit_events (
    ordinal INTEGER PRIMARY KEY CHECK (
      ordinal > 0 AND ordinal <= 9007199254740991
    ),
    event_id TEXT NOT NULL UNIQUE,
    actor_id TEXT NOT NULL,
    hosting_process_instance_id TEXT NOT NULL,
    incident_process_instance_id TEXT,
    incident_element_id TEXT,
    incident_activation INTEGER CHECK (
      incident_activation > 0 AND incident_activation <= 9007199254740991
    ),
    incident_generation INTEGER CHECK (
      incident_generation > 0 AND incident_generation <= 9007199254740991
    ),
    action_kind TEXT NOT NULL CHECK (
      action_kind IN ('retryIncident', 'cancelIncidentProcess', 'cancelInstance', 'releaseHeldStep')
    ),
    held_step_life TEXT,
    held_step_number INTEGER CHECK (
      held_step_number > 0 AND held_step_number <= 9007199254740991
    ),
    action_id TEXT NOT NULL,
    outcome TEXT NOT NULL CHECK (
      outcome IN ('reserved', 'committed', 'rejected', 'indeterminate', 'outcomeUnknown')
    ),
    event_json TEXT NOT NULL CHECK (length(event_json) > 0),
    UNIQUE (action_id, outcome),
    CHECK (
      (incident_process_instance_id IS NULL) = (action_kind = 'cancelInstance')
      AND (incident_element_id IS NULL) = (action_kind = 'cancelInstance')
      AND (incident_activation IS NULL) = (action_kind = 'cancelInstance')
      AND (incident_generation IS NULL) = (action_kind IN ('cancelInstance', 'releaseHeldStep'))
      AND (held_step_life IS NULL) = (action_kind <> 'releaseHeldStep')
      AND (held_step_number IS NULL) = (action_kind <> 'releaseHeldStep')
    )
  ) STRICT
`;
const hostIndexSql = "CREATE INDEX incident_audit_host_ordinal ON incident_audit_events (hosting_process_instance_id, ordinal)";
const sinkHeadSql = `
  CREATE TABLE incident_audit_sink_head (
    singleton INTEGER PRIMARY KEY CHECK (singleton = 1),
    head INTEGER NOT NULL CHECK (head >= 0 AND head <= 9007199254740991)
  ) STRICT;
  INSERT INTO incident_audit_sink_head (singleton, head) VALUES (1, 0)
`;

/** Append-only incident-action audit storage with its own exact schema epoch. */
export class SqliteIncidentAuditRepository implements IncidentAuditRepository {
  readonly #database: DatabaseSync;

  constructor(databaseFile: string, busyTimeoutMs = defaultBusyTimeoutMs) {
    requirePositiveSafeInteger(busyTimeoutMs, "busyTimeoutMs");
    this.#database = new DatabaseSync(databaseFile);
    this.#database.exec(`PRAGMA busy_timeout = ${busyTimeoutMs}`);
    try {
      initializeSchema(this.#database);
    } catch (error: unknown) {
      this.#database.close();
      throw error;
    }
  }

  get isOpen(): boolean {
    return this.#database.isOpen;
  }

  async record(item: StoredIncidentAuditEvent): Promise<number> {
    const ordinal = requirePositiveSafeInteger(item.ordinal, "incident audit source ordinal");
    const exact = decodeIncidentAuditEvent(structuredClone(item.event));
    const encoded = JSON.stringify(exact);
    this.#database.exec("BEGIN IMMEDIATE");
    try {
      const head = requireDatabaseInteger(this.#database.prepare(`
        SELECT head FROM incident_audit_sink_head WHERE singleton = 1
      `).get()?.head, "incident audit sink head");
      if (ordinal <= head) {
        const retained = this.#database.prepare(`
        SELECT ordinal, event_id, actor_id, hosting_process_instance_id,
          incident_process_instance_id, incident_element_id,
          incident_activation, incident_generation, held_step_life, held_step_number, action_kind,
          action_id, outcome, event_json
        FROM incident_audit_events WHERE ordinal = ?
        `).get(ordinal);
        if (retained === undefined || JSON.stringify(decodeRow(retained).event) !== encoded) {
          throw new IncidentAuditEventIntegrityError(exact.eventId);
        }
        this.#database.exec("COMMIT");
        return ordinal;
      }
      if (ordinal !== head + 1) {
        throw new IncidentAuditEventIntegrityError(exact.eventId);
      }
      const occupied = this.#database.prepare(`
        SELECT ordinal FROM incident_audit_events
        WHERE event_id = ? OR (action_id = ? AND outcome = ?)
      `).get(exact.eventId, exact.actionId, exact.outcome);
      if (occupied !== undefined) {
        throw new IncidentAuditEventIntegrityError(exact.eventId);
      }
      const subject = incidentAuditSubjectColumns(exact);
      const result = this.#database.prepare(`
        INSERT INTO incident_audit_events (
          ordinal,
          event_id, actor_id, hosting_process_instance_id,
          incident_process_instance_id, incident_element_id,
          incident_activation, incident_generation, held_step_life, held_step_number, action_kind,
          action_id, outcome, event_json
        ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
      `).run(
        ordinal,
        exact.eventId,
        exact.actorId,
        exact.hostingProcessInstanceId,
        subject.incident_process_instance_id,
        subject.incident_element_id,
        subject.incident_activation,
        subject.incident_generation,
        subject.held_step_life,
        subject.held_step_number,
        exact.actionKind,
        exact.actionId,
        exact.outcome,
        encoded,
      );
      if (result.changes !== 1) throw new IncidentAuditEventIntegrityError(exact.eventId);
      const advanced = this.#database.prepare(`
        UPDATE incident_audit_sink_head SET head = ?
        WHERE singleton = 1 AND head = ?
      `).run(ordinal, head);
      if (advanced.changes !== 1) throw new IncidentAuditEventIntegrityError(exact.eventId);
      this.#database.exec("COMMIT");
      return ordinal;
    } catch (error: unknown) {
      if (this.#database.isTransaction) this.#database.exec("ROLLBACK");
      throw error;
    }
  }

  async search(
    query: IncidentAuditRepositoryQuery,
  ): Promise<ReadonlyArray<StoredIncidentAuditEvent>> {
    requireQuery(query);
    this.#database.exec("BEGIN DEFERRED");
    try {
      requireCompleteStream(this.#database);
      const incidentId = query.incidentId === undefined ? undefined : decodePublicEffectIncidentId(
        query.incidentId,
        "incident audit repository query.incidentId",
      );
      const filters = incidentAuditFilters({ ...query, ...(incidentId === undefined ? {} : { incidentId }) });
      requireFilterAgreement(this.#database, filters);
      const parameters: SQLInputValue[] = [];
      const selects = selectsByFiltersSql(filters, positional(parameters));
      const page = auditPageSql(query, positional(parameters));
      parameters.push(query.limit);
      const rows = this.#database.prepare(`
      SELECT ordinal, event_id, actor_id, hosting_process_instance_id,
        incident_process_instance_id, incident_element_id,
        incident_activation, incident_generation, held_step_life, held_step_number, action_kind,
        action_id, outcome, event_json
      FROM incident_audit_events
      WHERE ${selects} AND ${page.begins}
      ORDER BY ordinal ${page.direction}
      LIMIT ?
      `).all(...parameters).map(decodeRow);
      this.#database.exec("COMMIT");
      return rows;
    } catch (error: unknown) {
      if (this.#database.isTransaction) this.#database.exec("ROLLBACK");
      throw error;
    }
  }

  async snapshotHostingProcessInstance(
    hostingProcessInstanceId: string,
    limits: AuditSnapshotLimits,
  ): Promise<AuditStreamSnapshot<IncidentAuditEvent>> {
    return readBoundedAuditSnapshot(
      this.#database,
      hostingProcessInstanceId,
      limits,
      {
        requireFilterAgreement: () => requireFilterAgreement(this.#database, [hostingProcessInstanceFilter(hostingProcessInstanceId)]),
        headSql: `
          SELECT COUNT(*) AS event_count,
            COALESCE(SUM(length(CAST(event_json AS BLOB))), 0) AS stored_bytes,
            MAX(ordinal) AS head_ordinal,
            (SELECT head FROM incident_audit_sink_head WHERE singleton = 1) AS stream_head,
            (SELECT COUNT(*) FROM incident_audit_events) AS stream_count,
            (SELECT MIN(ordinal) FROM incident_audit_events) AS stream_first,
            (SELECT MAX(ordinal) FROM incident_audit_events) AS stream_last
          FROM incident_audit_events
          WHERE hosting_process_instance_id = ?
        `,
        rowsSql: `
          SELECT ordinal, event_id, actor_id, hosting_process_instance_id,
            incident_process_instance_id, incident_element_id,
            incident_activation, incident_generation, held_step_life, held_step_number, action_kind,
            action_id, outcome, event_json
          FROM incident_audit_events
          WHERE hosting_process_instance_id = ? AND ordinal <= ?
          ORDER BY ordinal ASC
        `,
        decodeRow,
      },
    );
  }

  close(): void {
    if (this.#database.isOpen) this.#database.close();
  }
}

function initializeSchema(database: DatabaseSync): void {
  database.exec("BEGIN IMMEDIATE");
  try {
    const version = requireDatabaseInteger(
      database.prepare("PRAGMA user_version").get()?.user_version,
      "user_version",
    );
    const tables = database.prepare(`
      SELECT name FROM sqlite_schema
      WHERE type = 'table' AND name NOT LIKE 'sqlite_%'
      ORDER BY name
    `).all().map((row) => row.name);
    if (tables.length === 0 && version === 0) {
      database.exec(eventTableSql);
      database.exec(sinkHeadSql);
      database.exec(hostIndexSql);
      database.exec(`PRAGMA user_version = ${schemaEpoch}`);
      database.exec("COMMIT");
      return;
    }
    const columns = eventColumns.get(version);
    if (
      columns === undefined ||
      JSON.stringify(tables) !== JSON.stringify([
        "incident_audit_events",
        "incident_audit_sink_head",
      ])
    ) {
      throw new IncidentAuditSchemaResetRequiredError();
    }
    requireSchema(database, columns);
    if (version !== schemaEpoch) widenEvents(database, columns);
    database.exec("COMMIT");
  } catch (error: unknown) {
    if (database.isTransaction) database.exec("ROLLBACK");
    throw error;
  }
}

/** Takes every event of an earlier epoch over as it is, into the table whose events may also name a held step or no step. */
function widenEvents(database: DatabaseSync, columns: readonly EventColumn[]): void {
  const taken = columns.map(([name]) => name).reduce((list, name) => `${list}, ${name}`);
  database.exec("ALTER TABLE incident_audit_events RENAME TO earlier_incident_audit_events");
  database.exec(eventTableSql);
  database.exec(`INSERT INTO incident_audit_events (${taken}) SELECT ${taken} FROM earlier_incident_audit_events ORDER BY ordinal`);
  database.exec("DROP TABLE earlier_incident_audit_events");
  database.exec(hostIndexSql);
  requireSchema(database, currentEventColumns);
  database.exec(`PRAGMA user_version = ${schemaEpoch}`);
}

type EventColumn = readonly [name: string, type: string, notNull: 0 | 1, primaryKey: 0 | 1];

const identityColumns: readonly EventColumn[] = [
  ["ordinal", "INTEGER", 0, 1],
  ["event_id", "TEXT", 1, 0],
  ["actor_id", "TEXT", 1, 0],
  ["hosting_process_instance_id", "TEXT", 1, 0],
];
const occurrenceColumns = (notNull: 0 | 1): readonly EventColumn[] => [
  ["incident_process_instance_id", "TEXT", notNull, 0],
  ["incident_element_id", "TEXT", notNull, 0],
  ["incident_activation", "INTEGER", notNull, 0],
];
const outcomeColumns: readonly EventColumn[] = [
  ["action_id", "TEXT", 1, 0],
  ["outcome", "TEXT", 1, 0],
  ["event_json", "TEXT", 1, 0],
];
const heldStepColumns: readonly EventColumn[] = [
  ["incident_generation", "INTEGER", 0, 0], ["action_kind", "TEXT", 1, 0],
  ["held_step_life", "TEXT", 0, 0], ["held_step_number", "INTEGER", 0, 0],
];
const currentEventColumns: readonly EventColumn[] = [...identityColumns, ...occurrenceColumns(0), ...heldStepColumns, ...outcomeColumns];
/** The columns of the event table in every epoch this release opens. */
const eventColumns: ReadonlyMap<number, readonly EventColumn[]> = new Map([
  [incidentOnlySchemaEpoch, [
    ...identityColumns, ...occurrenceColumns(1), ["incident_generation", "INTEGER", 1, 0], ["action_kind", "TEXT", 1, 0], ...outcomeColumns,
  ]],
  [stepOnlySchemaEpoch, [...identityColumns, ...occurrenceColumns(1), ...heldStepColumns, ...outcomeColumns]],
  [schemaEpoch, currentEventColumns],
]);

function requireCompleteStream(database: DatabaseSync): void {
  const row = database.prepare(`
    SELECT h.head, COUNT(e.ordinal) AS event_count,
      MIN(e.ordinal) AS first_ordinal, MAX(e.ordinal) AS last_ordinal
    FROM incident_audit_sink_head h
    LEFT JOIN incident_audit_events e ON true
    WHERE h.singleton = 1
    GROUP BY h.head
  `).get();
  if (row === undefined) {
    throw new IncidentAuditStoredValueError(new TypeError("incident audit sink head is absent"));
  }
  const head = requireDatabaseInteger(row.head, "incident audit sink head");
  const count = requireDatabaseInteger(row.event_count, "incident audit event count");
  if (
    count !== head ||
    (head === 0 ? row.first_ordinal !== null || row.last_ordinal !== null :
      requirePositiveSafeInteger(row.first_ordinal, "first incident audit ordinal") !== 1 ||
      requirePositiveSafeInteger(row.last_ordinal, "last incident audit ordinal") !== head)
  ) {
    throw new IncidentAuditStoredValueError(
      new TypeError("incident audit sink is not a complete prefix"),
    );
  }
}

function requireSchema(database: DatabaseSync, expected: readonly EventColumn[]): void {
  const actual = database.prepare(`
    SELECT name, type, "notnull", pk
    FROM pragma_table_info('incident_audit_events') ORDER BY cid
  `).all().map((row) => [row.name, row.type, row.notnull, row.pk]);
  const headActual = database.prepare(`
    SELECT name, type, "notnull", pk
    FROM pragma_table_info('incident_audit_sink_head') ORDER BY cid
  `).all().map((row) => [row.name, row.type, row.notnull, row.pk]);
  const strict = database.prepare(`
    SELECT strict FROM pragma_table_list
    WHERE schema = 'main' AND name = 'incident_audit_events'
  `).get()?.strict;
  const headStrict = database.prepare(`
    SELECT strict FROM pragma_table_list
    WHERE schema = 'main' AND name = 'incident_audit_sink_head'
  `).get()?.strict;
  const objects = database.prepare(`
    SELECT type, name, tbl_name FROM sqlite_schema
    WHERE name NOT LIKE 'sqlite_%'
      OR name IN (
        'sqlite_autoindex_incident_audit_events_1',
        'sqlite_autoindex_incident_audit_events_2'
      )
    ORDER BY type, name
  `).all().map((row) => [row.type, row.name, row.tbl_name]);
  if (
    JSON.stringify(actual) !== JSON.stringify(expected) ||
    JSON.stringify(headActual) !== JSON.stringify([
      ["singleton", "INTEGER", 0, 1],
      ["head", "INTEGER", 1, 0],
    ]) ||
    strict !== 1 ||
    headStrict !== 1 ||
    JSON.stringify(objects) !== JSON.stringify(expectedSchemaObjects)
  ) {
    throw new IncidentAuditSchemaResetRequiredError();
  }
}

function decodeRow(row: Record<string, SQLOutputValue>): StoredIncidentAuditEvent {
  try {
    const ordinal = requirePositiveSafeInteger(
      row.ordinal,
      "stored incident audit ordinal",
    );
    const encoded = requireString(row.event_json, "event_json");
    const event = decodeIncidentAuditEvent(JSON.parse(encoded));
    const subject = incidentAuditSubjectColumns(event);
    if (
      JSON.stringify(event) !== encoded ||
      event.eventId !== requireString(row.event_id, "event_id") ||
      event.actorId !== requireString(row.actor_id, "actor_id") ||
      event.hostingProcessInstanceId !== requireString(
        row.hosting_process_instance_id,
        "hosting_process_instance_id",
      ) ||
      subject.incident_process_instance_id !== row.incident_process_instance_id ||
      subject.incident_element_id !== row.incident_element_id ||
      subject.incident_activation !== nullableNumber(row.incident_activation, "incident_activation") ||
      subject.incident_generation !== nullableNumber(row.incident_generation, "incident_generation") ||
      subject.held_step_life !== row.held_step_life ||
      subject.held_step_number !== nullableNumber(row.held_step_number, "held_step_number") ||
      event.actionKind !== requireString(row.action_kind, "action_kind") ||
      event.actionId !== requireString(row.action_id, "action_id") ||
      event.outcome !== requireString(row.outcome, "outcome")
    ) {
      throw new TypeError("stored incident audit filters disagree with event JSON");
    }
    return { ordinal, event };
  } catch (error: unknown) {
    throw new IncidentAuditStoredValueError(error);
  }
}

function requireFilterAgreement(database: DatabaseSync, filters: readonly AuditFilter[]): void {
  const parameters: SQLInputValue[] = [];
  const contradicts = contradictsFiltersSql(filters, positional(parameters), "instr");
  if (database.prepare(`SELECT 1 FROM incident_audit_events WHERE ${contradicts} LIMIT 1`).get(...parameters) !== undefined) {
    throw new IncidentAuditStoredValueError(new TypeError("stored incident audit filters disagree with event JSON"));
  }
}

function positional(parameters: SQLInputValue[]): (value: string | number) => string {
  return (value) => {
    parameters.push(value);
    return "?";
  };
}

function requireQuery(query: IncidentAuditRepositoryQuery): void {
  if (query.actorId !== undefined) requireNonemptyString(query.actorId, "actorId");
  if (query.hostingProcessInstanceId !== undefined) {
    requireNonemptyString(
      query.hostingProcessInstanceId,
      "hostingProcessInstanceId",
    );
  }
  if (query.incidentId !== undefined) {
    decodePublicEffectIncidentId(
      query.incidentId,
      "incident audit repository query.incidentId",
    );
  }
  switch (query.actionKind) {
    case undefined:
    case "retryIncident":
    case "cancelIncidentProcess":
    case "cancelInstance":
    case "releaseHeldStep":
      break;
    default:
      throw new TypeError("incident audit actionKind is not public");
  }
  requirePositiveSafeInteger(query.limit, "incident audit limit");
  if (query.afterOrdinal !== undefined) {
    requirePositiveSafeInteger(query.afterOrdinal, "afterOrdinal");
  }
}

function requireNonemptyString(value: unknown, label: string): string {
  if (typeof value !== "string" || value.length === 0 || !value.isWellFormed()) {
    throw new TypeError(`${label} must be nonempty well-formed Unicode`);
  }
  return value;
}

function requireString(
  value: SQLOutputValue | undefined,
  label: string,
): string {
  if (typeof value !== "string" || value.length === 0) {
    throw new TypeError(`${label} must be nonempty text`);
  }
  return value;
}

function requireDatabaseInteger(
  value: SQLOutputValue | undefined,
  label: string,
): number {
  if (typeof value !== "number" || !Number.isSafeInteger(value) || value < 0) {
    throw new IncidentAuditStoredValueError(new TypeError(`${label} must be a nonnegative safe integer`));
  }
  return value;
}

function nullableNumber(value: unknown, label: string): number | null {
  return value === null ? null : requirePositiveSafeInteger(value, label);
}

function requirePositiveSafeInteger(value: unknown, label: string): number {
  if (typeof value !== "number" && typeof value !== "bigint") {
    throw new TypeError(`${label} must be a positive safe integer`);
  }
  const number = Number(value);
  if (!Number.isSafeInteger(number) || number <= 0) {
    throw new TypeError(`${label} must be a positive safe integer`);
  }
  return number;
}
