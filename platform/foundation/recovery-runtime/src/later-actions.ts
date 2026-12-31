/** What was done with an instance after a list had begun to read it. `event` is the stored audit event of the release of a held step, else `null`. */
export type LaterAction = Readonly<{ kind: string; event: string | null }>;

/** The columns that hold, for each item of a list, the newest audit event of each source from before the engine was asked. */
type HeadColumn = "work_action_head" | "operate_action_head";

/** Both numbers as one statement sees them, under the names of the item's columns. */
export const actionHeadsSql = `
  (SELECT work_action_head FROM bpmn_platform.instance_action_heads) AS work_action_head,
  (SELECT operate_action_head FROM bpmn_platform.instance_action_heads) AS operate_action_head
`;

/**
 * A SELECT of the actions that the engine committed for the instances of one generation after their reading began. Such a reading
 * is out of date, whichever action it was. Nobody marks it: the view `committed_instance_actions` has every action that is recorded in
 * `work_completions` or `operate_incident_actions`, one of a new kind too, and none that is recorded elsewhere. No clocks are compared,
 * for the reason that `postgresql-finished-tasks.ts` of the Work module gives. `items` is the table of the list's items and `generation` the SQL of its number.
 */
export function laterActionsSql(items: string, generation: string): string {
  return `${laterSql("work", "work_action_head", items, generation)} UNION ALL ${laterSql("operate", "operate_action_head", items, generation)}`;
}

/** The oldest number bounds what is read of the events, so that the past costs nothing. */
function laterSql(source: string, head: HeadColumn, items: string, generation: string): string {
  return `
    SELECT item.process_instance_id, later.action_kind,
      CASE WHEN later.action_kind = 'releaseHeldStep' THEN later.event_json END AS action_event_json
    FROM bpmn_platform.committed_instance_actions AS later
    JOIN ${items} AS item
      ON item.generation = ${generation} AND item.process_instance_id = later.hosting_process_instance_id AND item.${head} < later.ordinal
    WHERE later.source = '${source}'
      AND later.ordinal > (SELECT min(oldest.${head}) FROM ${items} AS oldest WHERE oldest.generation = ${generation})
  `;
}

/** The same actions as one JSON value for each instance, for a statement that reads the items anyway. */
export function laterActionsByInstanceSql(items: string, generation: string): string {
  return `
    SELECT action.process_instance_id,
      jsonb_agg(jsonb_build_object('kind', action.action_kind, 'event', action.action_event_json)) AS later_actions
    FROM (${laterActionsSql(items, generation)}) AS action
    GROUP BY action.process_instance_id
  `;
}

/** Whether nothing that the reading found of the instance is open any more. Both Cancels end the hosting instance as a whole. */
export function endsInstance(actions: readonly LaterAction[]): boolean {
  return actions.some(({ kind }) => kind === "cancelInstance" || kind === "cancelIncidentProcess");
}

/** Whether nobody did more with the instance than complete tasks, which happens all the time. */
export function onlyCompletesTasks(actions: readonly LaterAction[]): boolean {
  return actions.every(({ kind }) => kind === "completeTask");
}

/** The value of `laterActionsByInstanceSql` for one instance, `null` where nothing was done with it. */
export function decodeLaterActions(value: unknown): readonly LaterAction[] {
  if (value === null || value === undefined) return [];
  if (!Array.isArray(value)) throw new TypeError("later actions are no list");
  return value.map(({ kind, event }: Readonly<{ kind: unknown; event: unknown }>) => {
    if (typeof kind !== "string" || (event !== null && typeof event !== "string")) throw new TypeError("a later action is damaged");
    return { kind, event };
  });
}
