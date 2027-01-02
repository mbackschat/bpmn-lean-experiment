import { DiagnosedFailure, FailureDiagnosis, nowOfReadings, publicUnreadInstances, publicUnsupportedEntries, UnreadCause } from "@bpmn-lean/platform-contracts";
import type { ProjectionRead, PublicUnreadInstance, PublicUnsupportedTask, WorkTaskSnapshot } from "@bpmn-lean/platform-contracts";
import { OperationsAuthorizationDecision, OperationsAuthorizationSurface } from "@bpmn-lean/platform-identity-policy";
import { platformSchemaEpoch } from "@bpmn-lean/platform-postgresql-runtime";
import type { PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { SharedReading } from "@bpmn-lean/platform-postgresql-runtime/shared-reading";
import type { SharedFor } from "@bpmn-lean/platform-postgresql-runtime/shared-reading";
import { anyKeySql, countedInstances, isReadSql, joinByKeySql, LostRecords, PostgresqlListFacts } from "@bpmn-lean/platform-recovery-runtime";
import type { ListFacts } from "@bpmn-lean/platform-recovery-runtime";

import { PostgresqlOpenTaskPages } from "./postgresql-open-task-pages.js";
import type { OpenTaskPage, PostgresqlOpenTaskPagesOptions } from "./postgresql-open-task-pages.js";
import { storedKey } from "./postgresql-work-snapshot-reader.js";
import { decodePostgresqlRegistration } from "./postgresql-work-values.js";
import { WorkTaskList } from "./task-order.js";
import type { TaskPlace } from "./task-order.js";
import { leftOutTasks } from "./work-repository-values.js";
import { WorkSnapshotUnavailableError } from "./work-service.js";
import { decodeStoredUnsupportedTasks, requireClaimOverseer } from "./work-task-projection.js";
import type { WorkTaskPolicies } from "./work-task-projection.js";

export type PostgresqlWorkTaskListOptions = WorkTaskPolicies & Pick<PostgresqlOpenTaskPagesOptions, "businessKeys" | "countedTasks" | "shownTasks"> & Readonly<{
  runtime: Pick<PostgresqlRuntime, "query">;
  /** The age from which on the list says how old it is. No age takes it away. */
  maxAgeMs: number;
  /** Told once when something stored begins to be unreadable or lost, because the list itself goes on, and once while nothing was ever read. */
  reportUnread(failure: DiagnosedFailure): void;
  /** For how long after it ended one reading of what holds for the whole list serves everybody. Without it each look reads it anew. */
  sharedForMs?: SharedFor;
}>;

/** One page of a list, and where the next one begins. */
export type WorkTaskPage = ProjectionRead<WorkTaskSnapshot> & Pick<OpenTaskPage, "next" | "tasksOfList"> & Readonly<{
  /** More instances have notices of tasks that cannot be shown than the list names. */
  hasMoreNotices: boolean;
}>;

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
 * A page of the open tasks with all that the list tells beside them. The tasks are of this very moment, and so is what was done with instances
 * since they were read. What else holds for the whole list is the same for everybody, changes slowly and is shared for some seconds.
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

  constructor(options: PostgresqlWorkTaskListOptions) {
    const { runtime, maxAgeMs, sharedForMs } = options;
    this.#options = options;
    this.#pages = new PostgresqlOpenTaskPages({ ...options, report: (key, failure) => { this.#reportOfPage(key, failure); } });
    const reportFailure = (cause: unknown) => { options.reportUnread(new DiagnosedFailure(FailureDiagnosis.ListNumberUncounted, { cause })); };
    this.#facts = new PostgresqlListFacts({ ...tables, runtime, maxAgeMs, reportFailure });
    this.#lost = new LostRecords({ runtime, reportFailure, registrations: tables.registrations, control: "bpmn_platform.work_snapshot_control" });
    this.#shared = sharedForMs === undefined ? null : new SharedReading(async () => await this.#readWhole(), sharedForMs);
  }

  /** The page of `list` that begins after `after`, the first one without it. */
  async read(list: WorkTaskList, after: TaskPlace | null = null): Promise<WorkTaskPage> {
    // Before anything is read for somebody who may not have it.
    if (list === WorkTaskList.Claimed) requireClaimOverseer(this.#options);
    const whole = this.#shared === null ? await this.#readWhole() : (await this.#shared.look()).value;
    const actor = this.#options.actors.resolveActor();
    const page = await this.#pages.read(actor, list, after);
    const acted = await this.#facts.actedOn();
    const { facts, lostRecords } = whole;
    const causes = [
      ...(facts.notReadYet === 0 ? [] : [{ cause: UnreadCause.NotReadYet, processInstances: facts.notReadYet, sinceEpochMs: facts.observedAfterEpochMs }]), ...acted.causes,
    ];
    const unread = publicUnreadInstances(
      [...new Map([...whole.unread, ...page.unread]).values()], [...new Map([...whole.unnamedSinceEpochMs, ...page.unnamedSinceEpochMs]).values()], causes,
    );
    const isOperator = this.#options.operationsAuthorization.decide(actor, OperationsAuthorizationSurface.UnsupportedTasks) === OperationsAuthorizationDecision.Permitted;
    const notices = isOperator && list === WorkTaskList.Inbox ? publicUnsupportedEntries(whole.notices.filter(({ hostingInstance }) => !acted.ended.has(hostingInstance.processInstanceId))) : null;
    return {
      value: {
        tasks: page.tasks,
        ...(lostRecords === null ? { lostRecordsNotCounted: true } : lostRecords === 0 ? {} : { lostRecords }),
        ...(facts.aged === null ? {} : { aged: facts.aged }),
        ...(facts.everyInstanceAskedSinceEpochMs === null ? {} : { everyInstanceAskedSinceEpochMs: facts.everyInstanceAskedSinceEpochMs }),
        ...(notices === null ? {} : { unsupportedTasks: notices }),
        ...(unread === null ? {} : { unread: isOperator ? unread : { causes: unread.causes } }),
      },
      freshness: { observedAfterEpochMs: facts.observedAfterEpochMs, nowEpochMs: nowOfReadings(facts), maxAgeMs: this.#options.maxAgeMs },
      next: page.next, tasksOfList: page.tasksOfList, hasMoreNotices: notices !== null && whole.hasMoreNotices,
    };
  }

  /** Waits for what is being counted beside the looks. */
  async settled(): Promise<void> {
    await Promise.all([this.#facts.settled(), this.#lost.settled()]);
  }

  async #readWhole(): Promise<WholeList> {
    try {
      const facts = await this.#facts.read();
      if (facts === null) {
        if (!this.#hasToldNothingRead) this.#options.reportUnread(new DiagnosedFailure(FailureDiagnosis.NothingReadYet));
        this.#hasToldNothingRead = true;
        throw new WorkSnapshotUnavailableError();
      }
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
    } catch (error: unknown) {
      throw error instanceof WorkSnapshotUnavailableError ? error : new WorkSnapshotUnavailableError(error);
    }
  }

  /** Once for each instance, since everybody who looks at the page finds it again. */
  #reportOfPage(key: string, failure: DiagnosedFailure): void {
    if (this.#reportedOfPages.has(key) || this.#reported.has(`instance ${key}`)) return;
    this.#reportedOfPages.add(key);
    this.#options.reportUnread(failure);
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
