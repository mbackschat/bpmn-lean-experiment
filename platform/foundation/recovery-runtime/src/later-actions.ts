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
 * Whether the instance may have changed by an action since: one of these, or one of which nobody knows whether the engine committed it. The
 * lists tell nothing of that one, as it may never have reached the engine, but its instance is read, since a person waits for just that.
 */
export function mayHaveBeenChangedSinceSql(reading: string): string {
  const since = (source: string, head: string) => `
    SELECT 1 FROM bpmn_platform.possible_instance_changes AS later
    WHERE later.source = '${source}' AND later.hosting_process_instance_id = ${reading}.process_instance_id AND later.ordinal > ${reading}.${head}
  `;
  return `EXISTS (${since("work", "work_action_head")} UNION ALL ${since("operate", "operate_action_head")})`;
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
 */
export function actionsSinceSql(heads: Readonly<{ work: string; operate: string }>): string {
  const since = (source: string, head: string) => `
    SELECT later.hosting_process_instance_id AS process_instance_id, ${action} FROM bpmn_platform.committed_instance_actions AS later
    WHERE later.source = '${source}' AND later.ordinal > ${head}::bigint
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
