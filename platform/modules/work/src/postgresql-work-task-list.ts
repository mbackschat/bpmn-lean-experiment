import { setTimeout as pause } from "node:timers/promises";

import { DiagnosedFailure, FailureDiagnosis, findTextWords, missingWords, nowOfReadings, publicUnreadInstances, publicUnsupportedEntries, storedFindWords, UnreadCause } from "@bpmn-lean/platform-contracts";
import type { ProjectionRead, PublicUnreadInstance, PublicUnsupportedTask, WorkTaskSnapshot } from "@bpmn-lean/platform-contracts";
import type { ActorContext } from "@bpmn-lean/platform-identity-policy";
import { OperationsAuthorizationDecision, OperationsAuthorizationSurface } from "@bpmn-lean/platform-identity-policy";
import { platformSchemaEpoch } from "@bpmn-lean/platform-postgresql-runtime";
import type { PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { SharedReading } from "@bpmn-lean/platform-postgresql-runtime/shared-reading";
import type { SharedFor } from "@bpmn-lean/platform-postgresql-runtime/shared-reading";
import { anyKeySql, countedInstances, isReadSql, joinByKeySql, LostRecords, PostgresqlListFacts } from "@bpmn-lean/platform-recovery-runtime";
import type { ListFacts } from "@bpmn-lean/platform-recovery-runtime";

import type { InstanceBusinessKeys } from "./instance-business-keys.js";
import { PostgresqlOpenTaskPages } from "./postgresql-open-task-pages.js";
import type { OpenTaskPage, PostgresqlOpenTaskPagesOptions } from "./postgresql-open-task-pages.js";
import { storedKey } from "./postgresql-work-snapshot-reader.js";
import { decodePostgresqlRegistration } from "./postgresql-work-values.js";
import { searchedTask } from "./task-business-keys.js";
import { encodeTaskPlace, TaskPart, WorkTaskList } from "./task-order.js";
import type { TaskPlace } from "./task-order.js";
import { leftOutTasks } from "./work-repository-values.js";
import { WorkSnapshotUnavailableError } from "./work-service.js";
import { decodeStoredUnsupportedTasks, partOfList, requireClaimOverseer, searchedNotice } from "./work-task-projection.js";
import type { WorkTaskPolicies } from "./work-task-projection.js";

export type PostgresqlWorkTaskListOptions = WorkTaskPolicies & Pick<PostgresqlOpenTaskPagesOptions, "countedTasks" | "shownTasks"> & Readonly<{
  businessKeys: Pick<InstanceBusinessKeys, "ownAndOriginal" | "reasonsFor" | "searchFor">;
  runtime: Pick<PostgresqlRuntime, "query" | "transaction">;
  /** So many instances are counted of one cause, as many as in every list (`countedInstances`) without this. */
  countedInstances?: number;
  /** The age from which on the list says how old it is. No age takes it away. */
  maxAgeMs: number;
  /** Told once when something stored begins to be unreadable or lost, because the list itself goes on, and once while nothing was ever read. */
  reportUnread(failure: DiagnosedFailure): void;
  /** For how long after it ended one reading of what holds for the whole list serves everybody, before a look has it read anew. Without it each look reads it. */
  sharedForMs?: SharedFor;
  /** For how long one reading of what was done since the readings serves everybody who shares the rest, `doneSharedForMs` without this. */
  doneSharedForMs?: number;
  /** For so long a repeated look at a search takes the tasks that it found, `searchedForMs` without this. */
  searchedForMs?: number;
}>;

/**
 * An open page asks for itself every few seconds. Of a search it then gets the tasks that it shows as they are, and only after so long the search goes
 * through the whole list again, which costs many times as much as a page. So a new match may stand there so much later, and nothing else.
 */
const searchedForMs = 30_000;

/**
 * For so long after that nobody waits for the next reading, and gets the last one. Every open page asks more often, so only who looks after a pause
 * waits, and nobody is told how the instances stood long ago.
 */
const servedMeanwhileForMs = 10_000;

/** An instance that was read in this time still counts as one that was not, and nothing else waits for it: each look adds what was done since. */
const doneSharedForMs = 1_000;

/** So many searches are remembered, each for one person and one page. Whoever's search is forgotten gets a new one. */
const rememberedSearches = 1_000;

/** A search among the tasks of a list. `isRepeated`: a page that is open asks for itself, and nobody typed, turned the page or loaded it anew. */
export type WorkTaskSearch = Readonly<{ find: string; isRepeated?: boolean }>;

/** One page of a list, and where the next one begins. */
export type WorkTaskPage = ProjectionRead<WorkTaskSnapshot> & Pick<OpenTaskPage, "next" | "tasksOfList"> & Readonly<{
  /** More instances have notices of tasks that cannot be shown than the list names. */
  hasMoreNotices: boolean;
}>;

/** No recovery Worker has read anything yet, which is told to whoever operates the server once somebody looks. */
class NothingReadYetError extends WorkSnapshotUnavailableError {}

type WholeList = Readonly<{
  facts: ListFacts;
  /** `null` until they are counted. */
  lostRecords: number | null;
  notices: readonly PublicUnsupportedTask[];
  hasMoreNotices: boolean;
  unread: ReadonlyMap<string, PublicUnreadInstance>;
  unnamedSinceEpochMs: ReadonlyMap<string, number>;
}>;

const tables = { registrations: "bpmn_platform.work_processes", part: "bpmn_platform.work_instance_readings" } as const;

/**
 * A page of the open tasks with all that the list tells beside them. The tasks are of this very moment, and nothing is missing of what was done
 * with instances since they were read. What else holds for the whole list is the same for everybody, changes slowly and is shared for some seconds.
 *
 * The page is read before what was done since: a task that somebody completes between the two is then told as missing although it is shown,
 * and never missing without a word.
 */
export class PostgresqlWorkTaskList {
  readonly #options: PostgresqlWorkTaskListOptions;
  readonly #pages: PostgresqlOpenTaskPages;
  readonly #facts: PostgresqlListFacts;
  readonly #lost: LostRecords;
  readonly #shared: SharedReading<WholeList> | null;
  /** What was found damaged or lost when the whole list was read last, and what pages found since the server began. */
  #reported: ReadonlySet<string> = new Set();
  readonly #reportedOfPages = new Set<string>();
  #hasToldNothingRead = false;
  /** The pages of searches by who asked what, the one that was searched longest ago first. */
  readonly #found = new Map<string, Readonly<{ atMs: number; page: Pick<OpenTaskPage, "lacksKeys" | "next" | "rows" | "tasksOfList"> }>>();

  constructor(options: PostgresqlWorkTaskListOptions) {
    const { runtime, maxAgeMs, sharedForMs } = options;
    const actedOnSharing = sharedForMs === undefined ? undefined : { sharedForMs: options.doneSharedForMs ?? doneSharedForMs, meanwhileForMs: servedMeanwhileForMs };
    this.#options = options;
    this.#pages = new PostgresqlOpenTaskPages({ ...options, report: (key, failure) => { this.#reportOfPage(key, failure); } });
    const reportFailure = (cause: unknown) => { options.reportUnread(new DiagnosedFailure(FailureDiagnosis.ListNumberUncounted, { cause })); };
    this.#facts = new PostgresqlListFacts({ ...tables, countedInstances: options.countedInstances ?? countedInstances, runtime, maxAgeMs, actedOnSharing, reportFailure });
    this.#lost = new LostRecords({ runtime, reportFailure, registrations: tables.registrations, control: "bpmn_platform.work_snapshot_control" });
    this.#shared = sharedForMs === undefined ? null : new SharedReading(async () => await this.#readWhole(), sharedForMs, undefined, servedMeanwhileForMs);
  }

  /** Reads what everybody shares before anybody looks, as nobody else would wait for it, but for `longestMs` at most. What fails is told to the first look. */
  async prepare(longestMs: number): Promise<void> {
    if (this.#shared === null) return;
    const waiting = new AbortController();
    await Promise.race([Promise.all([this.#shared.look().catch(() => undefined), this.#facts.prepare()]), pause(longestMs, undefined, { signal: waiting.signal }).catch(() => undefined)]);
    waiting.abort();
  }

  /** The page of `list` that begins after `after`, the first one without it, and of a search among the tasks that it finds. */
  async read(list: WorkTaskList, after: TaskPlace | null = null, search?: WorkTaskSearch): Promise<WorkTaskPage> {
    // Before anything is read for somebody who may not have it.
    if (list === WorkTaskList.Claimed) requireClaimOverseer(this.#options);
    if (after !== null && (after.part === TaskPart.Claimed) !== (list === WorkTaskList.Claimed)) throw new TypeError("the place is one of another list");
    const whole = await this.#whole();
    const actor = this.#options.actors.resolveActor();
    const page = await orUnavailable(async () => search === undefined ? await this.#pages.read(actor, list, after) : await this.#search(actor, list, after, search));
    const acted = await orUnavailable(async () => await this.#facts.actedOn());
    const { facts, lostRecords } = whole;
    const causes = [
      ...(facts.notReadYet === 0 ? [] : [{ cause: UnreadCause.NotReadYet, processInstances: facts.notReadYet, sinceEpochMs: facts.observedAfterEpochMs }]), ...acted.causes,
    ];
    const unread = publicUnreadInstances(
      [...new Map([...whole.unread, ...page.unread]).values()], [...new Map([...whole.unnamedSinceEpochMs, ...page.unnamedSinceEpochMs]).values()], causes,
    );
    const isOperator = this.#options.operationsAuthorization.decide(actor, OperationsAuthorizationSurface.UnsupportedTasks) === OperationsAuthorizationDecision.Permitted;
    const ownNotices = isOperator && list === WorkTaskList.Inbox ? whole.notices.filter(({ hostingInstance }) => !acted.ended.has(hostingInstance.processInstanceId)) : [];
    const found = search === undefined || ownNotices.length === 0 ? null : await this.#options.businessKeys.searchFor(search.find)(ownNotices.map(searchedNotice));
    const notices = publicUnsupportedEntries(found === null ? ownNotices : ownNotices.filter((_, index) => found.matches[index]));
    return {
      value: {
        tasks: search === undefined ? page.tasks : await this.#withReasons(page.tasks, search.find, list),
        ...partOfList(page.tasksOfList, this.#options, after, page.next),
        ...(lostRecords === null ? { lostRecordsNotCounted: true } : lostRecords === 0 ? {} : { lostRecords }),
        ...(facts.aged === null ? {} : { aged: facts.aged }),
        ...(facts.everyInstanceAskedSinceEpochMs === null ? {} : { everyInstanceAskedSinceEpochMs: facts.everyInstanceAskedSinceEpochMs }),
        ...(notices === null ? {} : { unsupportedTasks: notices }),
        ...(page.lacksKeys || found?.hasAllKeys === false ? { unsearchedBusinessKeys: true } : {}),
        ...(unread === null ? {} : { unread: isOperator ? unread : { causes: unread.causes } }),
      },
      freshness: { observedAfterEpochMs: facts.observedAfterEpochMs, nowEpochMs: nowOfReadings(facts), maxAgeMs: this.#options.maxAgeMs },
      next: page.next, tasksOfList: page.tasksOfList, hasMoreNotices: ownNotices.length > 0 && whole.hasMoreNotices,
    };
  }

  async #search(actor: ActorContext, list: WorkTaskList, after: TaskPlace | null, { find, isRepeated = false }: WorkTaskSearch): Promise<OpenTaskPage> {
    const words = storedFindWords(find);
    const key = JSON.stringify([actor.id, actor.groups, list, after === null ? null : encodeTaskPlace(after), words]);
    const now = performance.now();
    for (const [other, { atMs }] of this.#found) {
      if (now - atMs < (this.#options.searchedForMs ?? searchedForMs) && this.#found.size <= rememberedSearches) break;
      this.#found.delete(other);
    }
    const before = this.#found.get(key);
    if (isRepeated && before !== undefined) return await this.#pages.readAgain(actor, list, after, before.page);
    const page = await this.#pages.read(actor, list, after, words);
    this.#found.delete(key);
    const { lacksKeys, next, rows, tasksOfList } = page;
    this.#found.set(key, { atMs: now, page: { lacksKeys, next, rows, tasksOfList } });
    return page;
  }

  /** The found `tasks`, each of which also tells the key between its own and the original one that is why it was found. */
  async #withReasons(tasks: OpenTaskPage["tasks"], find: string, list: WorkTaskList): Promise<OpenTaskPage["tasks"]> {
    const words = findTextWords(find);
    const searched = tasks.map((task) => searchedTask(task.task, task.hostingInstance, list === WorkTaskList.Claimed ? task.claim?.actorId : undefined));
    const unexplained = tasks.flatMap(({ businessKeys }, index) => {
      const shown = [businessKeys?.thisProcess, businessKeys?.originalProcess].flatMap((key) => key === undefined ? [] : [key.processId, key.businessKey]);
      return missingWords(words, [...searched[index]!.texts, ...shown]).length === 0 ? [] : [index];
    });
    if (unexplained.length === 0) return tasks;
    const reasons = await this.#options.businessKeys.reasonsFor(find, unexplained.map((index) => searched[index]!), true);
    const reasonOf = new Map(unexplained.map((index, place) => [index, reasons[place]]));
    return tasks.map((task, index) => {
      const businessKeys = reasonOf.get(index);
      return businessKeys === undefined ? task : { ...task, businessKeys };
    });
  }

  /** Waits for what is being counted beside the looks. */
  async settled(): Promise<void> {
    await Promise.all([this.#facts.settled(), this.#lost.settled()]);
  }

  async #whole(): Promise<WholeList> {
    try {
      return this.#shared === null ? await this.#readWhole() : (await this.#shared.look()).value;
    } catch (error: unknown) {
      if (error instanceof NothingReadYetError && !this.#hasToldNothingRead) {
        this.#hasToldNothingRead = true;
        this.#options.reportUnread(new DiagnosedFailure(FailureDiagnosis.NothingReadYet));
      }
      throw error;
    }
  }

  async #readWhole(): Promise<WholeList> {
    return await orUnavailable(async () => {
      const facts = await this.#facts.read();
      if (facts === null) throw new NothingReadYetError();
      const [lostRecords, { rows }] = [this.#lost.look(), await this.#options.runtime.query({ text: noticesSql })];
      const damaged = new Map<string, DiagnosedFailure>();
      // Reported again when more are lost.
      if (lostRecords !== null && lostRecords > 0) damaged.set(`lost ${String(lostRecords)}`, new DiagnosedFailure(FailureDiagnosis.RecordsLost));
      const unread = new Map<string, PublicUnreadInstance>();
      const unnamedSinceEpochMs = new Map<string, number>();
      for (const { cause, sinceEpochMs, registration } of facts.failed) {
        const key = storedKey(registration.process_instance_id);
        try {
          unread.set(key, { hostingInstance: decodePostgresqlRegistration(registration).instance, cause, sinceEpochMs });
        } catch (error: unknown) {
          unnamedSinceEpochMs.set(key, sinceEpochMs);
          damaged.set(`instance ${key}`, leftOutTasks(key, error));
        }
      }
      const notices: PublicUnsupportedTask[] = [];
      for (const row of rows.slice(0, countedInstances)) {
        const key = storedKey(row.process_instance_id);
        try {
          const hostingInstance = decodePostgresqlRegistration(row).instance;
          // What an earlier release could not show this one may, once it has read the instance.
          const beforeUpdate = row.schema_epoch === platformSchemaEpoch ? {} : { beforeUpdate: true } as const;
          try {
            notices.push(...decodeStoredUnsupportedTasks(row.unsupported_tasks_json).map((entry) => ({ hostingInstance, entry, ...beforeUpdate })));
          } catch (error: unknown) {
            unread.set(key, { hostingInstance, cause: UnreadCause.Unreadable, sinceEpochMs: Math.min(facts.nowEpochMs, Number(row.read_at_epoch_ms)) });
            damaged.set(`instance ${key}`, leftOutTasks(key, error));
          }
        } catch (error: unknown) {
          unnamedSinceEpochMs.set(key, Math.min(facts.nowEpochMs, Number(row.read_at_epoch_ms)));
          damaged.set(`instance ${key}`, leftOutTasks(key, error));
        }
      }
      for (const [key, failure] of damaged) if (!this.#reported.has(key)) this.#options.reportUnread(failure);
      this.#reported = new Set(damaged.keys());
      return { facts, lostRecords, notices, hasMoreNotices: rows.length > countedInstances, unread, unnamedSinceEpochMs };
    });
  }

  /** Once for each instance, since everybody who looks at the page finds it again. */
  #reportOfPage(key: string, failure: DiagnosedFailure): void {
    if (this.#reportedOfPages.has(key) || this.#reported.has(`instance ${key}`)) return;
    this.#reportedOfPages.add(key);
    this.#options.reportUnread(failure);
  }
}

/** What `read` gives. What fails in it is told as a list that cannot be read now, and not as an error of the server. */
async function orUnavailable<Value>(read: () => Promise<Value>): Promise<Value> {
  try {
    return await read();
  } catch (error: unknown) {
    throw error instanceof WorkSnapshotUnavailableError ? error : new WorkSnapshotUnavailableError(error);
  }
}

/** The instances with tasks that cannot be shown, which hardly any has, over an index of these alone. */
const noticesSql = `
  SELECT process.process_instance_id, process.public_instance_json, process.work_locator, process.observation, part.unsupported_tasks_json, reading.schema_epoch, reading.read_at_epoch_ms
  FROM ${tables.part} AS part
  ${joinByKeySql(tables.registrations, "process", "process.process_instance_id = part.process_instance_id")}
  ${joinByKeySql("bpmn_platform.instance_readings", "reading", "reading.process_instance_id = part.process_instance_id")}
  WHERE part.unsupported_tasks_json <> '[]' AND ${anyKeySql("part.process_instance_id")} AND process.observation IN ('active', 'indeterminate') AND ${isReadSql("reading")}
  ORDER BY part.process_instance_id LIMIT ${String(countedInstances + 1)}
`;
