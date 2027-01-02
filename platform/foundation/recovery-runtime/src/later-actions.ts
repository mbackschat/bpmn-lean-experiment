import type { PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";

/** What was done with an instance after a list had begun to read it. `event` is the stored audit event of the release of a held step, else `null`. */
export type LaterAction = Readonly<{ kind: string; event: string | null }>;

/** The numbers of the newest audit events of both modules, which say what a reading that begins now can know of. */
export type ActionHeads = Readonly<{ work: number; operate: number }>;

/** Both numbers as one statement sees them, under the names of the columns of `instance_readings`. */
export const actionHeadsSql = `
  (SELECT work_action_head FROM bpmn_platform.instance_action_heads) AS work_action_head,
  (SELECT operate_action_head FROM bpmn_platform.instance_action_heads) AS operate_action_head
`;

const action = `later.action_kind, CASE WHEN later.action_kind = 'releaseHeldStep' THEN later.event_json END AS action_event_json`;

/**
 * A SELECT of the actions that the engine committed for one instance after its reading began; `reading` names its row of
 * `instance_readings`. Such a reading is out of date, whichever action it was. Nobody marks it: the view `committed_instance_actions` has
 * every action that is recorded in `work_completions` or `operate_incident_actions`, one of a new kind too, and none that is recorded
 * elsewhere. No clocks are compared, for the reason that `postgresql-finished-tasks.ts` of the Work module gives.
 *
 * It asks for this instance alone, over an index, so neither the past nor the actions of others cost anything, however old the reading is.
 */
function laterActionsSql(reading: string): string {
  const since = (source: string, head: string) => `
    SELECT ${action} FROM bpmn_platform.committed_instance_actions AS later
    WHERE later.source = '${source}' AND later.hosting_process_instance_id = ${reading}.process_instance_id AND later.ordinal > ${reading}.${head}
  `;
  return `${since("work", "work_action_head")} UNION ALL ${since("operate", "operate_action_head")}`;
}

/** The same actions as one JSON value, `null` where there is none, as an expression of a statement that has the row of `reading`. */
export function laterActionsValueSql(reading: string): string {
  return `(
    SELECT jsonb_agg(jsonb_build_object('kind', acted.action_kind, 'event', acted.action_event_json)) FROM (${laterActionsSql(reading)}) AS acted
  )`;
}

/** Whether there is any of these actions, as a condition. */
export function isActedOnSinceSql(reading: string): string {
  return `EXISTS (${laterActionsSql(reading)})`;
}

/**
 * The events after which an instance has still to be read, by module: an action that the engine committed, or one of which nobody knows whether
 * it did. The lists tell nothing of the second, as it may never have reached the engine, but a person waits for just that. They are
 * the conditions of two indexes of the ordinal-0056 migration, which hold these events alone.
 */
const owedEvents = [
  { table: "bpmn_platform.work_audit_outbox", are: "reading_owed AND action_outcome IN ('committed', 'indeterminate')" },
  { table: "bpmn_platform.operate_incident_action_audit_outbox", are: "reading_owed AND action_outcome IN ('committed', 'indeterminate', 'outcomeUnknown')" },
] as const;

/**
 * True of every key of an instance in `column`. It leads PostgreSQL to the index over just the rows that are looked for, whatever it knows of
 * the table. Analyzed while every instance was due, as after an update, it would read whole tables for nothing until it is analyzed again. Of a
 * range whose ends it learns only while it runs it expects one row in 200.
 */
export const anyKeySql = (column: string): string => `${column} BETWEEN (SELECT ''::bytea) AND (SELECT decode(repeat('ff', 3000), 'hex'))`;

/** One SELECT for each module of the instances with such an event, as `candidate_key`, however long ago it was. */
export const owedReadingsSql: readonly string[] = owedEvents.map(({ table, are }) =>
  `SELECT hosting_process_instance_id AS candidate_key FROM ${table} WHERE ${are} AND ${anyKeySql("hosting_process_instance_id")}`);

/**
 * `laterActionsValueSql` for a statement that brings a whole page. Hardly any instance had something done with it since its reading, and one that had
 * owes a reading, which two small indexes tell. Only then the value is made.
 */
export const owedActionsValueSql = (reading: string): string => `CASE WHEN ${owedEvents.map(({ table, are }) =>
  `EXISTS (SELECT 1 FROM ${table} AS owed WHERE owed.hosting_process_instance_id = ${reading}.process_instance_id AND ${are})`).reduce((all, one) => `${all} OR ${one}`)} THEN ${laterActionsValueSql(reading)} END`;

/**
 * A SELECT, as `candidate_key`, of the instances with which the engine committed something since their reading, `atMost` of them. After an outage a
 * hundred thousand can be owed a reading. Each of the two indexes gives its instances in their order, so that no more of them are read.
 */
export const committedSinceReadSql = (atMost: number): string => `
  SELECT owed.candidate_key FROM (
    ${owedEvents.map(({ table, are }) => 
      `SELECT * FROM (
        SELECT DISTINCT hosting_process_instance_id AS candidate_key FROM ${table} WHERE ${are} AND action_outcome = 'committed' AND ${anyKeySql("hosting_process_instance_id")}
        ORDER BY hosting_process_instance_id LIMIT ${String(atMost)}
      ) AS acted_on`).reduce((all, one) => `${all} UNION ALL ${one}`)}
  ) AS owed GROUP BY owed.candidate_key LIMIT ${String(atMost)}
`;

/** Every transaction locks the events of a module in this order, and those of Work first, so that no two wait for each other for ever. */
const inOneOrder = (table: string, which: string): string => `ordinal = ANY (ARRAY(SELECT ordinal FROM ${table} WHERE ${which} ORDER BY ordinal FOR UPDATE))`;

/** Notes, in the transaction that stores a reading, that it knew the events of its instance up to `heads`. Later ones have it read again. */
export async function settleOwedReading(session: Pick<PostgresqlSession, "query">, processInstanceId: Uint8Array, heads: ActionHeads): Promise<void> {
  for (const [{ table, are }, head] of [[owedEvents[0], heads.work], [owedEvents[1], heads.operate]] as const) {
    await session.query({
      text: `UPDATE ${table} SET reading_owed = false WHERE ${inOneOrder(table, `hosting_process_instance_id = $1 AND ordinal <= CAST($2 AS bigint) AND ${are}`)}`,
      values: [processInstanceId, head],
    });
  }
}

/**
 * Ends what is owed for instances that are open no more, as no reading will, for `atMost` events of each module. `isOpen` is the condition
 * that the instance of that column is open.
 */
export async function dropOwedReadingsOfEnded(session: Pick<PostgresqlSession, "query">, isOpen: (column: string) => string, atMost: number): Promise<void> {
  for (const { table, are } of owedEvents) {
    const { rows } = await session.query({
      text: `SELECT event.ordinal FROM ${table} AS event WHERE ${are} AND ${anyKeySql("event.hosting_process_instance_id")} AND NOT ${isOpen("event.hosting_process_instance_id")} LIMIT $1`,
      values: [atMost],
    });
    if (rows.length === 0) continue;
    await session.query({ text: `UPDATE ${table} SET reading_owed = false WHERE ${inOneOrder(table, "ordinal = ANY ($1::bigint[])")}`, values: [rows.map(({ ordinal }) => ordinal)] });
  }
}

/** An action is several events, so these are the last hundred actions of a module or more. Whatever is older waits its turn among all that is due. */
const latestEvents = 500;

/**
 * A SELECT of the instances for which one of the latest actions may have been committed since they were read, with `behind`, how many events of
 * its module there were since. It reads these events alone, however long the history is and however many instances are open.
 */
export const latelyActedOnSql = (() => {
  const of = (source: string, head: string) => `
    SELECT latest.process_instance_id, (SELECT ${head} FROM bpmn_platform.instance_action_heads) - latest.ordinal AS behind
    FROM (
      SELECT later.hosting_process_instance_id AS process_instance_id, later.ordinal FROM bpmn_platform.possible_instance_changes AS later
      WHERE later.source = '${source}' AND later.ordinal > (SELECT ${head} FROM bpmn_platform.instance_action_heads) - ${String(latestEvents)}
      ORDER BY later.ordinal DESC LIMIT ${String(latestEvents)}
    ) AS latest
    JOIN bpmn_platform.instance_readings AS reading ON reading.process_instance_id = latest.process_instance_id AND latest.ordinal > reading.${head}
  `;
  return `SELECT acted.process_instance_id, min(acted.behind) AS behind FROM (
    ${of("work", "work_action_head")} UNION ALL ${of("operate", "operate_action_head")}
  ) AS acted GROUP BY acted.process_instance_id`;
})();

/**
 * A SELECT of the actions committed for any instance after the numbers `heads`, parameters or values in SQL. It is for whoever holds a copy
 * of the readings for a few seconds, with the numbers that its statement saw: the stored numbers may be those of newer readings by now.
 *
 * None is missed that became visible later with a lower number: whoever takes a number locks the one row it comes from until the commit, so the
 * numbers become visible in their order. They are a range whose ends PostgreSQL learns only while it runs, for the reason of `anyKeySql`.
 */
export function actionsSinceSql(heads: Readonly<{ work: string; operate: string }>): string {
  const since = (source: string, head: string) => `
    SELECT later.hosting_process_instance_id AS process_instance_id, ${action} FROM bpmn_platform.committed_instance_actions AS later
    WHERE later.source = '${source}' AND later.ordinal BETWEEN (SELECT ${head}::bigint + 1) AND (SELECT ${String(Number.MAX_SAFE_INTEGER)}::bigint)
  `;
  return `${since("work", heads.work)} UNION ALL ${since("operate", heads.operate)}`;
}

/** Whether nothing that the reading found of the instance is open any more. Both Cancels end the hosting instance as a whole. */
export function endsInstance(actions: readonly LaterAction[]): boolean {
  return actions.some(({ kind }) => kind === "cancelInstance" || kind === "cancelIncidentProcess");
}

/** Whether nobody did more with the instance than complete tasks, which happens all the time. */
export function onlyCompletesTasks(actions: readonly LaterAction[]): boolean {
  return actions.every(({ kind }) => kind === "completeTask");
}

/** The value of `laterActionsValueSql` for one instance, `null` where nothing was done with it. */
export function decodeLaterActions(value: unknown): readonly LaterAction[] {
  if (value === null || value === undefined) return [];
  if (!Array.isArray(value)) throw new TypeError("later actions are no list");
  return value.map(({ kind, event }: Readonly<{ kind: unknown; event: unknown }>) => {
    if (typeof kind !== "string" || (event !== null && typeof event !== "string")) throw new TypeError("a later action is damaged");
    return { kind, event };
  });
}
