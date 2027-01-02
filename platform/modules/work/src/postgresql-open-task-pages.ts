/**
 * The lists of open tasks, read page by page from an index, so that a look costs as much as the page and not as much as is open. The database
 * picks the rows by the columns that `stored-open-task.ts` writes beside each task, and the server decides once more for each row who may see it.
 *
 * A page is short where some of its rows are of an instance that is over, and the next one begins after the last row that was read, not after the
 * last one that is shown. So a short page, and even an empty one, is not the last one: only `next` says that.
 */
import { candidateGroupOf, UndecodableValueError, UnreadCause } from "@bpmn-lean/platform-contracts";
import type { DiagnosedFailure, PublicUnreadInstance, WorkTaskSnapshot } from "@bpmn-lean/platform-contracts";
import type { ActorContext, TaskAuthorizationPolicy } from "@bpmn-lean/platform-identity-policy";
import { isTaskVisible } from "@bpmn-lean/platform-identity-policy";
import type { PostgresqlRow, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { decodeLaterActions, endsInstance } from "@bpmn-lean/platform-recovery-runtime";

import type { InstanceBusinessKeys } from "./instance-business-keys.js";
import { claimedSearchQuery, holdersByWord, inboxSearchQuery } from "./postgresql-open-task-search.js";
import { againQuery, claimedQuery, inboxQuery, rememberedTask, storedTasksQuery } from "./postgresql-open-task-statements.js";
import type { PageRow, RememberedTask } from "./postgresql-open-task-statements.js";
import { decodeSnapshotTask, storedKey } from "./postgresql-work-snapshot-reader.js";
import type { SnapshotTaskRow } from "./postgresql-work-snapshot-reader.js";
import { decodePostgresqlClaim, decodePostgresqlRegistration } from "./postgresql-work-values.js";
import { readShownTask, UnusableText } from "./stored-open-task.js";
import type { ShownTask } from "./stored-open-task.js";
import { boundedKey, TaskPart, WorkTaskList } from "./task-order.js";
import type { TaskPlace } from "./task-order.js";
import { leftOutTasks } from "./work-repository-values.js";
import type { SystemWorkTask } from "./work-service.js";
import { claimShownTo, shownWorkTask } from "./work-task-projection.js";

export type OpenTaskPage = Readonly<{
  tasks: WorkTaskSnapshot["tasks"];
  /** `null` where no task follows. */
  next: TaskPlace | null;
  /** How many tasks the whole list has, `countedTasks + 1` standing for all that is more. */
  tasksOfList: number;
  /** The instances of this page of which a task cannot be read, and since when those cannot that nobody can name, both by their stored keys. */
  unread: ReadonlyMap<string, PublicUnreadInstance>;
  unnamedSinceEpochMs: ReadonlyMap<string, number>;
  /** Of a search: a business key could not be read of a task that it did not find. */
  lacksKeys: boolean;
  /** By what the tasks of this page are found again. */
  rows: readonly RememberedTask[];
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

  /**
   * The page of `list` after `after`, the first one without it, and with `words` of its tasks that have all of these. Whoever asks has decided before
   * that the actor may have the list at all.
   */
  async read(actor: ActorContext, list: WorkTaskList, after: TaskPlace | null, words: readonly string[] = []): Promise<OpenTaskPage> {
    if (after !== null && (after.part === TaskPart.Claimed) !== (list === WorkTaskList.Claimed)) throw new TypeError("the place is one of another list");
    const { shownTasks, countedTasks, authorization, runtime } = this.options;
    const scopes = authorization.scopesOf(actor);
    const read = emptyPage();
    const holders = words.length === 0 || list === WorkTaskList.Inbox ? [] : await holdersByWord(runtime, words);
    const [rowsOfPage, countTo] = [shownTasks + 1, countedTasks + 1];
    const queryOf = (from: TaskPlace | null) => {
      if (words.length === 0) return list === WorkTaskList.Claimed ? claimedQuery(from, rowsOfPage, countTo) : inboxQuery(scopes, from, rowsOfPage, countTo);
      // A search takes its first page from the matches that it counts, so these have to be enough for it.
      const matches = Math.max(rowsOfPage, countTo);
      return list === WorkTaskList.Claimed ? claimedSearchQuery(words, holders, from, rowsOfPage, matches) : inboxSearchQuery(scopes, words, from, rowsOfPage, matches);
    };
    let place = after;
    for (let pages = 1; ; pages += 1) {
      const { rows: [first, ...others] } = await runtime.query<PageRow>(queryOf(place));
      // The count comes also where there is no task.
      const rows = first === undefined || first.section === null ? [] : [first, ...others];
      await this.#addTasks(read, actor, list, rows.slice(0, shownTasks));
      place = rows.length > shownTasks ? placeOf(rows[shownTasks - 1]!) : null;
      if (read.tasks.length > 0 || place === null || pages === pagesOfOneLook) {
        // The count also has tasks of instances that are over, so it only stands where the page is not all there is.
        const tasksOfList = after === null && place === null ? read.tasks.length : Math.max(read.tasks.length, Math.min(countTo, Number(first?.tasks_of_list ?? 0)));
        return { ...read, next: place, tasksOfList, lacksKeys: first?.lacks_keys === true };
      }
    }
  }

  /**
   * The tasks of `page`, which was read behind `after`, as they are now, found by their keys, without those that are gone or that the actor may not see any more.
   * What else the page tells is from when it was read.
   */
  async readAgain(actor: ActorContext, list: WorkTaskList, after: TaskPlace | null, page: Pick<OpenTaskPage, "lacksKeys" | "next" | "rows" | "tasksOfList">): Promise<OpenTaskPage> {
    const read = emptyPage();
    if (page.rows.length > 0) {
      const { rows } = await this.options.runtime.query<PageRow>(againQuery(page.rows));
      await this.#addTasks(read, actor, list, rows.filter(({ shown_json: stored }) => stored !== null), true);
    }
    // What is gone of the whole list is not among its tasks any more.
    return { ...read, next: page.next, tasksOfList: after === null && page.next === null ? read.tasks.length : page.tasksOfList, lacksKeys: page.lacksKeys };
  }

  /** `isAgain`: the rows were picked before, so that a task can belong to somebody else by now. */
  async #addTasks(read: PageSoFar, actor: ActorContext, list: WorkTaskList, rows: readonly PageRow[], isAgain = false): Promise<void> {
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
          if (isAgain) continue;
          throw new Error("the statement of a list brought a task that does not belong to it");
        }
        read.rows.push(rememberedTask(row));
        read.tasks.push({ ...task.shown, ...shown, ...(mayBeOver ? { mayBeOver } : {}) });
      } catch (cause: unknown) {
        read.rows.push(rememberedTask(row));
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

type PageSoFar = Readonly<{ tasks: WorkTaskSnapshot["tasks"][number][]; rows: RememberedTask[]; unread: Map<string, PublicUnreadInstance>; unnamedSinceEpochMs: Map<string, number> }>;

const emptyPage = (): PageSoFar => ({ tasks: [], rows: [], unread: new Map(), unnamedSinceEpochMs: new Map() });

const textOf = (bytes: unknown): string => Buffer.from(bytes as Uint8Array).toString();

const taskKeyOf = (row: PostgresqlRow): string =>
  JSON.stringify([...[row.process_instance_id, row.task_process_instance_id, row.element_id].map((bytes) => Buffer.from(bytes as Uint8Array).toString("hex")), String(row.activation)]);

/** The place of the last row of a page. */
function placeOf(row: PageRow): TaskPlace {
  const order = {
    rank: Number(row.rank), standsBack: row.stands_back === true, place: Number(row.place), processInstanceId: textOf(row.task_process_instance_id), elementId: textOf(row.element_id),
    activation: Number(row.activation),
  };
  return Number(row.section) === 2 ? { part: TaskPart.Claimed, holderKey: boundedKey(textOf(row.holder)), order } : { part: Number(row.section) === 1 ? TaskPart.Free : TaskPart.Own, order };
}
