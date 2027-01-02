/**
 * The lists of open tasks, read page by page from an index, so that a look costs as much as the page and not as much as is open. The database
 * picks the rows by the columns that `stored-open-task.ts` writes beside each task, and the server decides once more for each row who may see it.
 *
 * A page is short where some of its rows are of an instance that is over, and the next one begins after the last row that was read, not after the
 * last one that is shown. So a short page, and even an empty one, is not the last one: only `next` says that.
 */
import { candidateGroupOf, UndecodableValueError, UnreadCause } from "@bpmn-lean/platform-contracts";
import type { DiagnosedFailure, PublicUnreadInstance, WorkTaskSnapshot } from "@bpmn-lean/platform-contracts";
import type { ActorContext, TaskAuthorizationPolicy, TaskScopes } from "@bpmn-lean/platform-identity-policy";
import { isTaskVisible } from "@bpmn-lean/platform-identity-policy";
import type { PostgresqlQuery, PostgresqlRow, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { decodeLaterActions, endsInstance, isReadSql, joinByKeySql, owedActionsValueSql } from "@bpmn-lean/platform-recovery-runtime";

import type { InstanceBusinessKeys } from "./instance-business-keys.js";
import { decodeSnapshotTask, storedKey } from "./postgresql-work-snapshot-reader.js";
import type { SnapshotTaskRow } from "./postgresql-work-snapshot-reader.js";
import { decodePostgresqlClaim, decodePostgresqlRegistration } from "./postgresql-work-values.js";
import { boundedKey, readShownTask, UnusableText } from "./stored-open-task.js";
import type { ShownTask } from "./stored-open-task.js";
import { leftOutTasks } from "./work-repository-values.js";
import type { SystemWorkTask } from "./work-service.js";
import { claimShownTo, shownWorkTask, WorkTaskList } from "./work-task-projection.js";

/** The place of a task among all of its priority. */
type TaskOrder = Readonly<{ rank: number; standsBack: boolean; place: number; processInstanceId: string; elementId: string; activation: number }>;

/** The parts of the lists, each of which has an order of its own. The actor's own tasks come before the free ones. */
export const TaskPart = { Own: "own", Free: "free", Claimed: "claimed" } as const;

/** After which task the next page begins, whether that is still there or not. */
export type TaskPlace =
  | Readonly<{ part: typeof TaskPart.Own | typeof TaskPart.Free; order: TaskOrder }>
  | Readonly<{ part: typeof TaskPart.Claimed; holder: string; order: TaskOrder }>;

export type OpenTaskPage = Readonly<{
  tasks: WorkTaskSnapshot["tasks"];
  /** `null` where no task follows. */
  next: TaskPlace | null;
  /** How many tasks the whole list has, `countedTasks + 1` standing for all that is more. */
  tasksOfList: number;
  /** The instances of this page of which a task cannot be read, and since when those cannot that nobody can name, both by their stored keys. */
  unread: ReadonlyMap<string, PublicUnreadInstance>;
  unnamedSinceEpochMs: ReadonlyMap<string, number>;
}>;

export type PostgresqlOpenTaskPagesOptions = Readonly<{
  runtime: Pick<PostgresqlRuntime, "query">;
  authorization: TaskAuthorizationPolicy;
  /** For a task whose stored text cannot be used. */
  businessKeys: Pick<InstanceBusinessKeys, "ownAndOriginal">;
  shownTasks: number;
  /** Up to how many tasks a list is counted. */
  countedTasks: number;
  /** Told of each look that finds a stored task damaged. */
  report(key: string, failure: DiagnosedFailure): void;
}>;

/** So many pages in a row are read for one look where nothing of them can be shown, as after very many instances were cancelled at once. */
const pagesOfOneLook = 5;

export class PostgresqlOpenTaskPages {
  constructor(private readonly options: PostgresqlOpenTaskPagesOptions) {
    for (const count of [options.shownTasks, options.countedTasks]) if (!Number.isSafeInteger(count) || count < 1) throw new TypeError("a page must have a positive number of tasks");
  }

  /** The page of `list` after `after`, the first one without it. Whoever asks has decided before that the actor may have the list at all. */
  async read(actor: ActorContext, list: WorkTaskList, after: TaskPlace | null): Promise<OpenTaskPage> {
    if (after !== null && (after.part === TaskPart.Claimed) !== (list === WorkTaskList.Claimed)) throw new TypeError("the place is one of another list");
    const { shownTasks, countedTasks, authorization, runtime } = this.options;
    const scopes = authorization.scopesOf(actor);
    const read: PageSoFar = { tasks: [], unread: new Map(), unnamedSinceEpochMs: new Map() };
    let place = after;
    for (let pages = 1; ; pages += 1) {
      const { rows: [first, ...others] } = await runtime.query<PageRow>(
        list === WorkTaskList.Claimed ? claimedQuery(place, shownTasks + 1, countedTasks + 1) : inboxQuery(scopes, place, shownTasks + 1, countedTasks + 1),
      );
      // The count comes also where there is no task.
      const rows = first === undefined || first.section === null ? [] : [first, ...others];
      await this.#addTasks(read, actor, list, rows.slice(0, shownTasks));
      place = rows.length > shownTasks ? placeOf(rows[shownTasks - 1]!) : null;
      if (read.tasks.length > 0 || place === null || pages === pagesOfOneLook) {
        // The count also has tasks of instances that are over, so it only stands where the page is not all there is.
        const tasksOfList = after === null && place === null ? read.tasks.length : Math.max(read.tasks.length, Number(first?.tasks_of_list ?? 0));
        return { tasks: read.tasks, next: place, tasksOfList, unread: read.unread, unnamedSinceEpochMs: read.unnamedSinceEpochMs };
      }
    }
  }

  async #addTasks(read: PageSoFar, actor: ActorContext, list: WorkTaskList, rows: readonly PageRow[]): Promise<void> {
    const open = rows.flatMap((row) => {
      if (row.observation !== "active" && row.observation !== "indeterminate" || row.is_read !== true) return [];
      const later = decodeLaterActions(row.later_actions);
      return endsInstance(later) ? [] : [{ row, mayBeOver: later.length > 0, stored: readShownTask(row) }];
    });
    const decoded = await this.#decoded(open.flatMap(({ row, stored }) => typeof stored === "string" ? [row] : []));
    for (const { row, mayBeOver, stored } of open) {
      const key = storedKey(row.process_instance_id);
      if (stored === UnusableText.Damaged) this.options.report(key, leftOutTasks(key, new UndecodableValueError("the stored text of a task is not the one that its reading wrote")));
      try {
        const task = typeof stored === "string" ? decoded.get(row) : stored;
        // A reading took it out between the two statements.
        if (task === undefined) continue;
        if ("cause" in task) throw task.cause;
        const shown = claimShownTo(actor, this.options.authorization, task, row.claim_generation === null ? { claimGeneration: 0, claim: null } : decodePostgresqlClaim(row));
        const claimActorId = shown.claim?.actorId ?? null;
        // The statement asks for the same. Were it to be wrong, a task would be missing, and none would be shown to somebody who may not see it.
        if (list === WorkTaskList.Claimed ? claimActorId === null : !isTaskVisible(this.options.authorization.decideTask(actor, { ...task, claimActorId }))) {
          throw new Error("the statement of a list brought a task that does not belong to it");
        }
        read.tasks.push({ ...task.shown, ...shown, ...(mayBeOver ? { mayBeOver } : {}) });
      } catch (cause: unknown) {
        this.options.report(key, leftOutTasks(key, cause));
        const sinceEpochMs = Number(row.read_at_epoch_ms);
        const hostingInstance = await this.#registered(row);
        if (hostingInstance === null) read.unnamedSinceEpochMs.set(key, sinceEpochMs);
        else read.unread.set(key, { hostingInstance, cause: UnreadCause.Unreadable, sinceEpochMs });
      }
    }
  }

  /** The tasks of `rows` from what was stored of them as the engine told it, `{ cause }` of one where that is damaged as well. */
  async #decoded(rows: readonly PageRow[]): Promise<ReadonlyMap<PageRow, ShownTask | Readonly<{ cause: unknown }>>> {
    if (rows.length === 0) return new Map();
    const { rows: stored } = await this.options.runtime.query<SnapshotTaskRow>(storedTasksQuery(rows));
    const ofKey = new Map(stored.map((row) => [taskKeyOf(row), row]));
    const decoded = new Map<PageRow, SystemWorkTask | Readonly<{ cause: unknown }>>();
    for (const row of rows) {
      const found = ofKey.get(taskKeyOf(row));
      if (found === undefined) continue;
      try {
        decoded.set(row, decodeSnapshotTask(found, decodePostgresqlRegistration(found)));
      } catch (cause: unknown) {
        decoded.set(row, { cause });
      }
    }
    const tasks = [...decoded].flatMap(([row, item]) => "cause" in item ? [] : [{ row, item }]);
    const keys = await this.options.businessKeys.ownAndOriginal(
      tasks.map(({ item: { registration, task } }) => ({ hostingProcessInstanceId: registration.instance.processInstanceId, processInstanceId: task.id.processInstanceId })),
    );
    return new Map([...decoded].map(([row, item]): readonly [PageRow, ShownTask | Readonly<{ cause: unknown }>] => {
      if ("cause" in item) return [row, item];
      const businessKeys = keys[tasks.findIndex((other) => other.row === row)];
      return [row, {
        shown: { ...shownWorkTask(item), ...(businessKeys === undefined ? {} : { businessKeys }) }, candidateGroupId: candidateGroupOf(item.task), namedPersonId: item.task.namedPerson,
      }];
    }));
  }

  /** Which instance a damaged row is of, `null` where its registration is damaged as well. */
  async #registered(row: PageRow): Promise<PublicUnreadInstance["hostingInstance"] | null> {
    const { rows: [registration] } = await this.options.runtime.query({
      text: "SELECT process_instance_id, public_instance_json, work_locator, observation FROM bpmn_platform.work_processes WHERE process_instance_id = $1", values: [row.process_instance_id],
    });
    try {
      return registration === undefined ? null : decodePostgresqlRegistration(registration).instance;
    } catch {
      return null;
    }
  }
}

type PageSoFar = Readonly<{ tasks: WorkTaskSnapshot["tasks"][number][]; unread: Map<string, PublicUnreadInstance>; unnamedSinceEpochMs: Map<string, number> }>;

type PageRow = PostgresqlRow & Readonly<{
  tasks_of_list: unknown;
  /** 0 for the actor's own tasks, 1 for free ones and 2 in the list of claimed ones, and with all that follows `null` where the page has no task. */
  section: unknown;
  holder: unknown;
  rank: unknown;
  stands_back: unknown;
  place: unknown;
  process_instance_id: unknown;
  task_process_instance_id: unknown;
  element_id: unknown;
  activation: unknown;
  observation: unknown;
  read_at_epoch_ms: unknown;
  is_read: unknown;
  later_actions: unknown;
  claim_generation: unknown;
}>;

const openTasks = "bpmn_platform.work_open_tasks";
const order = ["rank", "stands_back", "place", "task_process_instance_id", "element_id", "activation"] as const;
const orderTypes = ["smallint", "boolean", "bigint", "bytea", "bytea", "bigint"] as const;
const inOrder = order.toString();
const pageKeys = `holder_key, ${inOrder}`;

const lastBytes = "decode(repeat('ff', 3000), 'hex')";

/**
 * True of every row, by the conditions of the table. Where PostgreSQL has analyzed the table it knows that they leave nothing out. Where it has
 * not, as after a restore, it takes a range for one row in 200. Without them it expected so many rows that it collected all tasks of a group, or of
 * all people, before it counted the first thousand (runs 53267841188 and 53270802670). They only help on columns by which the index is searched: an
 * included one leaves the number of rows to fetch as large as before. Behind a place they have no lower end, since a scan begins at the
 * first one that it is given, and that would be the beginning of the group in place of the place.
 */
const anyRankSql = (after: TaskPlace | null): string => after === null ? "rank BETWEEN 0 AND 100" : "rank <= 100";

/** That a row comes after the place whose values are the parameters from the number `first` on. Both indexes have the columns in this order. */
const afterSql = (first: number): string => `AND (${inOrder}) > (${orderTypes.map((type, index) => `$${String(first + index)}::${type}`).toString()})`;

const orderValues = ({ rank, standsBack, place, processInstanceId, elementId, activation }: TaskOrder): readonly unknown[] =>
  [rank, standsBack, place, Buffer.from(processInstanceId), Buffer.from(elementId), activation];

/** What somebody holds. Whom the model names needs no group for it (`TaskAuthorizationPolicy`). */
const ownSql = "holder_key = $3 AND (group_key = ANY ($4::bytea[]) OR is_named)";

/**
 * The page with what a server needs to show it. Everything beside the page is looked up by its key, and `counted` is there also where the page has
 * no task. `$1` is how many rows are read and `$2` how far the list is counted.
 */
const withPage = (parts: string): string => `
  WITH ${parts}
  SELECT counted.tasks_of_list, page.*, process.process_instance_id, process.observation, reading.read_at_epoch_ms, ${isReadSql("reading")} AS is_read, ${owedActionsValueSql("reading")} AS later_actions,
    task.holder, task.group_id, task.named_person, task.shown_json, task.shown_form, task.shown_hash, claim.claim_generation, claim.actor_id
  FROM counted
  LEFT JOIN page ON true
  ${joinByKeySql("bpmn_platform.work_processes", "process", "process.population_ordinal = page.place")}
  ${joinByKeySql("bpmn_platform.instance_readings", "reading", "reading.process_instance_id = process.process_instance_id")}
  ${joinByKeySql(openTasks, "task", ofTask("task.process_instance_id", "task"))}
  ${joinByKeySql("bpmn_platform.work_claims", "claim", ofTask("claim.hosting_process_instance_id", "claim"))}
  ORDER BY page.section, page.holder_key, ${order.map((column) => `page.${column}`).toString()}
`;

/** That a row of `table` is of the task of a row of the page, whose instance is the one at its place. */
function ofTask(hosting: string, table: string): string {
  return ["task_process_instance_id", "element_id", "activation"].reduce((all, column) => `${all} AND ${table}.${column} = page.${column}`, `${hosting} = process.process_instance_id`);
}

/**
 * First what the actor holds and then the free tasks of their groups. Of each group at most one page is read, in the order of the index, and these
 * are sorted together. The count goes through them in the same way and stops once it has enough. The groups are one
 * value, so the statement is the same for somebody in none and for somebody in very many.
 */
function inboxQuery({ holder, groups }: TaskScopes, after: TaskPlace | null, rows: number, countTo: number): PostgresqlQuery {
  const afterPlace = after === null ? "" : afterSql(5);
  const ofGroups = (columns: string, limit: string, from: TaskPlace | null) => `SELECT of_group.* FROM unnest($4::bytea[]) AS mine (id)
      CROSS JOIN LATERAL (SELECT ${columns} FROM ${openTasks} WHERE holder_key IS NULL AND group_key = mine.id AND ${anyRankSql(from)} ${from === null ? "" : afterPlace} ORDER BY ${inOrder} LIMIT ${limit}) AS of_group`;
  const free = (from: TaskPlace | null) => `free AS MATERIALIZED (${ofGroups(pageKeys, "$1", from)} ORDER BY ${inOrder} LIMIT $1)`;
  const own = `own AS MATERIALIZED (SELECT ${pageKeys} FROM ${openTasks} WHERE ${ownSql} AND ${anyRankSql(after)} ${afterPlace} ORDER BY ${inOrder} LIMIT $1)`;
  return {
    text: withPage(`
      counted AS MATERIALIZED (
        SELECT LEAST($2::bigint, (SELECT count(*) FROM (${ofGroups("rank", "$2", null)} LIMIT $2) AS free_ones)
          + (SELECT count(*) FROM (SELECT rank FROM ${openTasks} WHERE ${ownSql} AND ${anyRankSql(null)} ORDER BY ${inOrder} LIMIT $2) AS own_ones)) AS tasks_of_list
      ),
      ${after?.part === TaskPart.Free ? `${free(after)}, page AS MATERIALIZED (SELECT 1 AS section, free.* FROM free)` : `${own}, ${free(null)},
      page AS MATERIALIZED (SELECT 0 AS section, own.* FROM own UNION ALL SELECT 1 AS section, free.* FROM free ORDER BY section, ${inOrder} LIMIT $1)`}
    `),
    // The tasks that name no group are stored with an empty one.
    values: [rows, countTo, boundedKey(holder), groups.map((group) => boundedKey(group ?? "")), ...(after === null ? [] : orderValues(after.order))],
  };
}

/**
 * Every task that somebody holds, by who holds it. The bytes of names in UTF-8 are in the order of their characters, of which the first 200 count.
 * Behind a place come the further tasks of the same holder and then those of the later ones, at most one page of each, sorted together.
 */
function claimedQuery(after: TaskPlace | null, rows: number, countTo: number): PostgresqlQuery {
  const claimed = (columns: string, from: string, limit: string) => `SELECT ${columns} FROM ${openTasks} WHERE holder_key IS NOT NULL AND holder_key ${from} ORDER BY holder_key, ${inOrder} LIMIT ${limit}`;
  const ofAll = (lowest: string) => `${lowest} AND holder_key <= ${lastBytes} AND ${anyRankSql(null)}`;
  return {
    text: withPage(`
      counted AS MATERIALIZED (SELECT count(*) AS tasks_of_list FROM (${claimed("rank", ofAll(">= ''::bytea"), "$2")}) AS claimed_ones),
      ${after === null ? "" : `of_same AS MATERIALIZED (${claimed(pageKeys, `= $3::bytea AND ${anyRankSql(after)} ${afterSql(4)}`, "$1")}),`}
      of_others AS MATERIALIZED (${claimed(pageKeys, ofAll(after === null ? ">= ''::bytea" : "> $3::bytea"), "$1")}),
      page AS MATERIALIZED (${after === null ? "" : "SELECT 2 AS section, of_same.* FROM of_same UNION ALL "}SELECT 2 AS section, of_others.* FROM of_others ORDER BY holder_key, ${inOrder} LIMIT $1)
    `),
    values: [rows, countTo, ...(after?.part === TaskPart.Claimed ? [boundedKey(after.holder), ...orderValues(after.order)] : [])],
  };
}

/** What the engine told of the tasks of `rows`, for those whose text cannot be used. */
function storedTasksQuery(rows: readonly PageRow[]): PostgresqlQuery {
  return {
    text: `
      SELECT process.process_instance_id, process.public_instance_json, process.work_locator, process.observation, task.task_process_instance_id, task.element_id, task.activation,
        task.task_json, task.structured_task_json, task.worklist_priority, NULL AS claim_generation, NULL AS actor_id
      FROM ${openTasks} AS task
      JOIN bpmn_platform.work_processes AS process ON process.process_instance_id = task.process_instance_id
      WHERE (task.process_instance_id, task.task_process_instance_id, task.element_id, task.activation) IN (SELECT asked.* FROM unnest($1::bytea[], $2::bytea[], $3::bytea[], $4::bigint[]) AS asked)
    `,
    values: [rows.map((row) => row.process_instance_id), rows.map((row) => row.task_process_instance_id), rows.map((row) => row.element_id), rows.map((row) => row.activation)],
  };
}

const textOf = (bytes: unknown): string => Buffer.from(bytes as Uint8Array).toString();

const taskKeyOf = (row: PostgresqlRow): string =>
  JSON.stringify([...[row.process_instance_id, row.task_process_instance_id, row.element_id].map((bytes) => Buffer.from(bytes as Uint8Array).toString("hex")), String(row.activation)]);

/** The place of the last row of a page. */
function placeOf(row: PageRow): TaskPlace {
  const order = {
    rank: Number(row.rank), standsBack: row.stands_back === true, place: Number(row.place), processInstanceId: textOf(row.task_process_instance_id), elementId: textOf(row.element_id),
    activation: Number(row.activation),
  };
  return Number(row.section) === 2 ? { part: TaskPart.Claimed, holder: textOf(row.holder), order } : { part: Number(row.section) === 1 ? TaskPart.Free : TaskPart.Own, order };
}
