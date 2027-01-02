/** One server of the trial as a process of its own: it gives its people pages of the product's list, or looks by itself ten times a second to tell how long each statement takes. */
import { AsyncLocalStorage } from "node:async_hooks";
import { setTimeout as pause } from "node:timers/promises";

import { instanceCallersWithin } from "@bpmn-lean/platform-engine-gateway";
import { FakeActorResolver, OperationsAuthorizationPolicy, TaskAuthorizationPolicy } from "@bpmn-lean/platform-identity-policy";
import { readPostgresqlBusinessKeys } from "@bpmn-lean/platform-operate";
import { createPostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import type { PostgresqlQuery, PostgresqlRow, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { InstanceBusinessKeys, PostgresqlWorkSnapshotReader, PostgresqlWorkSnapshotService, PostgresqlWorkTaskList, TaskBusinessKeys, WorkTaskList } from "@bpmn-lean/platform-work";
import type { TaskPlace } from "@bpmn-lean/platform-work";

import { explainGenerally } from "../support/general-plan.ts";
import { explain } from "../support/statement-plans.ts";
import type { Explained } from "../support/statement-plans.ts";
import { askForms, formNames, formsOf, planText, statementNames } from "./list-pages.forms.ts";
import type { Asked } from "./list-pages.forms.ts";
import { inContainers, waitedOf } from "./list-pages.processors.ts";

export const operations = "operators";
export type Person = Readonly<{ id: string; groups: readonly string[] }>;
export type ServerTask = Readonly<{
  connectionString: string; people: readonly Person[]; seconds: number; maxAgeMs: number;
  /**
   * `people`: each looks every 5 seconds at one server that shares what it reads beside the pages for as long. `clock`: one look after the other at a server that
   * shares in the same way, at a first page, at the page after the last one of the same person and now and then at the claimed tasks; every 5 seconds it also asks the
   * statements beside the pages in both forms, and every `plansEveryMs` it has each statement explained. `starts`: so many servers one after the other, each from its
   * start until all is counted. `today`: the list as every server has it until the pages are there, which reads all open instances for each look.
   */
  how: "people" | "clock" | "starts" | "today"; starts?: number; plansEveryMs?: number;
  /** As the option of the same name of the product's connections. */
  keepsPlans?: boolean;
  /** For so long the clock rests between two rounds. */
  restMs?: number;
  /** A look may fail, which is then what the part is about and no fault of the trial. */
  mayFail?: boolean;
}>;
/** The statements of a look by what they are for: the page, what was done since (`beside`), what the others share (`shared`), and what nobody waits for. */
export type Purpose = "page" | "beside" | "shared" | "ages" | "lost";
/** What a statement had and waited for: how long PostgreSQL's process used a processor, and how long it and this program stood ready for one and got none. */
export type Share = Readonly<{ ranMs: number; waitedMs: number }>;
export type Look = Readonly<{ at: number; ms: number; kind: "first" | "next" | "claimed"; tasks: number; of: Readonly<Record<Purpose, number>>; shares: Readonly<Record<Purpose, Share>> }>;
/** One statement of a look as it was asked once, by its name. */
export type Taken = Readonly<{ at: number; name: string; ms: number; ranMs: number }>;
export type Start = Readonly<{
  firstLookMs: number; pageMs: number; ownMs: number; saysNotCounted: boolean; agesMs: number; lostMs: number; aged: number; lost: number;
  /** The statements of the first look, those nobody waits for left out, and then how long the first look of another list takes over connections that are there by then, with its statements. */
  statements: readonly Taken[]; againMs: number; statementsAgain: readonly Taken[];
}>;
/** One look at today's list, which reads everything. `failure` is why it gave nothing. */
export type Whole = Readonly<{ limitMs: number; ms: number; statements: readonly Taken[]; tasks: number | null; memoryMb: number; failure?: string }>;
export type ServerReport = Readonly<{
  looks: readonly Look[]; starts: readonly Start[]; nothing: readonly number[]; reported: readonly string[]; failures: readonly string[]; failed: number; isWaitKnown: boolean; cpuMs: number; tookMs: number; bytes: number;
  statements: readonly Taken[]; forms: readonly Asked[]; plans: readonly Readonly<{ at: number; name: string; text: string }>[]; today: readonly Whole[];
}>;

/** What a statement of the list is for and its name, by a part of its text that no other has. A statement that is not known is an error of the trial. */
const purposes: readonly (readonly [string, Purpose, string])[] = [
  ["AS tasks_of_list", "page", "the page"], ["AS owed", "beside", "done since"], ["AS has_begun", "shared", "the state of the looks"], ["AS lacked", "shared", "what the list lacks"],
  ["part.unsupported_tasks_json <> '[]'", "shared", "the notices"], ["min(reading.behind_since_epoch_ms)", "shared", "behind"],
  ["AS open_instances", "shared", "the count of the open ones"], ["AS last_listed_at_epoch_ms", "ages", "the ages"], ["settled_losses", "lost", "the losses"], ["AS registered", "lost", "the registrations"],
];
const isWaitedFor = (purpose: Purpose): boolean => purpose !== "ages" && purpose !== "lost";

const noTime = (): Record<Purpose, number> => ({ page: 0, beside: 0, shared: 0, ages: 0, lost: 0 });
const noShare = (): Record<Purpose, Share> => { const none = { ranMs: 0, waitedMs: 0 }; return { page: none, beside: none, shared: none, ages: none, lost: none }; };
const failureOf = (error: unknown): string => `${String(error)}${error instanceof Error && error.cause !== undefined ? ` (${String(error.cause)})` : ""}`.slice(0, 300);
if (process.send !== undefined) await serve(JSON.parse(process.argv[2]!) as ServerTask);

async function serve(task: ServerTask): Promise<void> {
  // As the product's server has it, unless a statement may take longer here.
  const connect = (name = `pages-${task.how}`, longestMs = 5_000): PostgresqlRuntime => createPostgresqlRuntime({
    connectionString: task.connectionString, applicationName: name, maxConnections: 16, connectionTimeoutMs: 5_000, idleTimeoutMs: 30_000, queryTimeoutMs: longestMs,
    statementTimeoutMs: longestMs, lockTimeoutMs: 2_000, idleInTransactionSessionTimeoutMs: Math.max(5_000, longestMs), keepsPlans: task.keepsPlans === true && name !== "pages-plans",
  });
  let runtime = connect();
  const asking = new AsyncLocalStorage<Person>();
  const [looks, starts, nothing, reported, failures]: [Look[], Start[], number[], string[], string[]] = [[], [], [], [], []];
  const [forms, plans, today]: [Asked[], { at: number; name: string; text: string }[], Whole[]] = [[], [], []];
  const allStatements: Taken[] = [];
  let statements: Taken[] = [];
  /** The last statement of each name, as it is explained. */
  const last = new Map<string, PostgresqlQuery>();
  let bytes = 0;
  /** What each purpose took, of a list that only one look at a time reads. */
  let [taken, shares] = [noTime(), noShare()];
  /** PostgreSQL's processes for this server, by their numbers on this computer. The clock asks one statement after the other, so what they all had is of the one that runs. */
  let backends: readonly number[] = [];
  let isWaitKnown = task.how !== "people";
  async function findBackends(): Promise<void> {
    const { rows } = await runtime.query({ text: "SELECT pid FROM pg_stat_activity WHERE application_name = $1", values: [`pages-${task.how}`] });
    const here = inContainers("postgres");
    backends = rows.flatMap(({ pid }) => here.get(Number(pid)) ?? []);
    if (backends.length === 0 || waitedOf("self") === null) isWaitKnown = false;
  }
  function sofar(): Readonly<{ ranMs: number; waitedMs: number }> {
    const all = backends.map((pid) => waitedOf(pid) ?? { ranMs: 0, waitedMs: 0 });
    return { ranMs: all.reduce((sum, { ranMs }) => sum + ranMs, 0), waitedMs: all.reduce((sum, { waitedMs }) => sum + waitedMs, waitedOf("self")?.waitedMs ?? 0) };
  }

  const listOf = (sharedForMs?: number): PostgresqlWorkTaskList => {
    const timing = {
      query: async <Row extends PostgresqlRow>(query: PostgresqlQuery) => {
        const [, purpose, name] = purposes.find(([text]) => query.text.includes(text)) ?? [];
        if (purpose === undefined || name === undefined) failures.push(`the trial does not know this statement: ${query.text.trim().slice(0, 200)}`);
        else last.set(name, query);
        const before = sofar();
        const began = performance.now();
        try {
          return await runtime.query<Row>(query);
        } finally {
          const ms = performance.now() - began;
          const after = sofar();
          if (purpose !== undefined) {
            const { ranMs, waitedMs } = shares[purpose];
            // A process that has ended since has nothing any more.
            const ran = Math.max(0, after.ranMs - before.ranMs);
            taken[purpose] += ms;
            shares[purpose] = { ranMs: ranMs + ran, waitedMs: waitedMs + Math.max(0, after.waitedMs - before.waitedMs) };
            statements.push({ at: Date.now(), name: name!, ms, ranMs: ran });
          }
        }
      },
    } as unknown as PostgresqlRuntime;
    return new PostgresqlWorkTaskList({
      actors: { resolveActor: () => { const { id, groups } = asking.getStore()!; return new FakeActorResolver({ id, groups: [...groups] }).resolveActor(); } },
      authorization: new TaskAuthorizationPolicy(operations), operationsAuthorization: new OperationsAuthorizationPolicy(operations),
      runtime: task.how === "people" ? runtime : timing, maxAgeMs: task.maxAgeMs, shownTasks: 100, countedTasks: 1_000, ...(sharedForMs === undefined ? {} : { sharedForMs }),
      businessKeys: new InstanceBusinessKeys({
        reader: { readBusinessKeys: async (instances) => await readPostgresqlBusinessKeys(runtime, instances) }, callersWithin: instanceCallersWithin,
        reportFailure: (error) => { failures.push(String(error).slice(0, 300)); },
      }),
      reportUnread: (failure) => { reported.push(failureOf(failure)); },
    });
  };
  async function look(list: PostgresqlWorkTaskList, person: Person, kind: Look["kind"], after: TaskPlace | null = null): Promise<TaskPlace | null> {
    [taken, shares, statements] = [noTime(), noShare(), []];
    const began = performance.now();
    try {
      const page = await asking.run(person, async () => await list.read(kind === "claimed" ? WorkTaskList.Claimed : WorkTaskList.Inbox, after));
      bytes += JSON.stringify(page.value).length;
      looks.push({ at: Date.now(), ms: performance.now() - began, kind, tasks: page.value.tasks.length, of: taken, shares });
      allStatements.push(...statements);
      return page.next;
    } catch (error: unknown) {
      failures.push(failureOf(error));
      allStatements.push(...statements);
      return null;
    }
  }

  await runtime.query({ text: "SELECT 1" });
  const [beganAt, cpuBefore] = [performance.now(), process.cpuUsage()];
  const endsAt = Date.now() + task.seconds * 1_000;
  // A statement that always fails would otherwise fill the log of the run.
  const isOver = (): boolean => Date.now() >= endsAt || (failures.length >= 50 && task.mayFail !== true);
  if (task.how === "people") {
    const list = listOf(5_000);
    await Promise.all(task.people.map(async (person, index) => {
      await pause(5_000 * index / task.people.length);
      while (!isOver()) {
        await look(list, person, "first");
        await pause(5_000);
      }
    }));
    await list.settled();
  } else if (task.how === "clock") {
    const list = listOf(5_000);
    const both = await formsOf(task.maxAgeMs);
    // Connections of their own, so that none of it counts as part of a look.
    const [asker, explainer] = [connect("pages-forms"), connect("pages-plans", 60_000)];
    const operator = task.people.find(({ groups }) => groups.includes(operations))!;
    const places = new Map<string, TaskPlace | null>();
    const explainAll = async (): Promise<void> => {
      const at = Date.now();
      const queries: readonly (readonly [string, PostgresqlQuery])[] = [
        ...[...last].filter(([name]) => name !== "behind" && name !== "done since" && name !== "the ages"), ...statementNames.flatMap((name) => formNames.map((form) => [`${name}, ${form}`, both[name][form]] as const)),
      ];
      for (const [name, query] of queries) {
        try {
          // The product runs without JIT, and a dedicated connection is no other.
          plans.push({ at, name, text: planText(await explain(explainer, "ANALYZE, BUFFERS", query, "SET LOCAL jit = off")) });
        } catch (error: unknown) {
          plans.push({ at, name, text: `NO PLAN: ${failureOf(error)}` });
        }
        try {
          const general = await explainer.transaction(async (session) => {
            await session.query({ text: "SET LOCAL jit = off" });
            return await explainGenerally(session, "ANALYZE, BUFFERS", query);
          });
          plans.push({ at, name: `${name}, with the one plan for all values`, text: planText(general as Explained) });
        } catch (error: unknown) {
          plans.push({ at, name: `${name}, with the one plan for all values`, text: `NOT EXPLAINED: ${failureOf(error)}` });
        }
      }
    };
    let [formsAt, plansAt, round] = [Date.now(), -Infinity, 0];
    for (let index = 0; !isOver(); index += 1) {
      // The pool closes a connection that rests and opens another.
      if (index % 20 === 0) await findBackends();
      const person = task.people[index % task.people.length]!;
      const next = await look(list, person, "first");
      // Each person goes on from page to page until the end of the list, and then from its beginning again.
      const place = places.get(person.id) ?? next;
      if (place !== null) places.set(person.id, await look(list, person, "next", place));
      if (index % 10 === 0) await look(list, operator, "claimed");
      const before = performance.now();
      await runtime.query({ text: "SELECT 1" });
      nothing.push(performance.now() - before);
      if (Date.now() - formsAt >= 5_000) {
        formsAt = Date.now();
        forms.push(...await askForms(asker, both, round += 1));
      }
      if (Date.now() - plansAt >= (task.plansEveryMs ?? Infinity)) {
        plansAt = Date.now();
        await explainAll();
      }
      await pause(task.restMs ?? 50);
    }
    if (task.plansEveryMs !== undefined) await explainAll();
    await list.settled();
    await asker.close();
    await explainer.close();
  } else if (task.how === "starts") {
    for (let index = 0; index < task.starts! && !isOver(); index += 1) {
      // A server that starts has no connection that somebody used before.
      await runtime.close();
      runtime = connect();
      const list = listOf();
      const person = task.people[index % task.people.length]!;
      const firstTaken = taken = noTime();
      const firstStatements: Taken[] = statements = [];
      const first = await asking.run(person, async () => {
        const began = performance.now();
        const { value } = await list.read(WorkTaskList.Inbox);
        const lookStatements = [...firstStatements];
        return { ms: performance.now() - began, value, lookStatements, ownMs: Object.entries(firstTaken).reduce((sum, [purpose, ms]) => isWaitedFor(purpose as Purpose) ? sum + ms : sum, 0) };
      });
      const firstPageMs = firstTaken.page;
      await list.settled();
      const { value } = await asking.run(person, async () => await list.read(WorkTaskList.Inbox));
      const other = listOf();
      const secondStatements: Taken[] = statements = [];
      const beganAgain = performance.now();
      await asking.run(person, async () => await other.read(WorkTaskList.Inbox));
      const againMs = performance.now() - beganAgain;
      const statementsAgain = [...secondStatements];
      starts.push({
        firstLookMs: first.ms, pageMs: firstPageMs, ownMs: first.ownMs, saysNotCounted: first.value.lostRecordsNotCounted === true, agesMs: firstTaken.ages, lostMs: firstTaken.lost, aged: value.aged?.processInstances ?? 0, lost: value.lostRecords ?? 0,
        statements: first.lookStatements, againMs, statementsAgain,
      });
      await list.settled();
      await other.settled();
    }
  } else {
    // Three looks as the product has them, which ends a statement after 5 seconds, and then three that may take as long as they need.
    for (const limitMs of [5_000, 5_000, 5_000, 300_000, 300_000, 300_000]) {
      if (isOver()) break;
      const connection = connect("pages-today", limitMs);
      const own: Taken[] = [];
      const timing = {
        ...connection,
        query: async <Row extends PostgresqlRow>(query: PostgresqlQuery) => {
          const began = performance.now();
          try {
            return await connection.query<Row>(query);
          } finally {
            own.push({ at: Date.now(), name: query.text.replaceAll(/\s+/gu, " ").trim().slice(0, 60), ms: performance.now() - began, ranMs: 0 });
          }
        },
      } as unknown as PostgresqlRuntime;
      const person = task.people[today.length]!;
      const service = new PostgresqlWorkSnapshotService({
        actors: new FakeActorResolver({ id: person.id, groups: [...person.groups] }), authorization: new TaskAuthorizationPolicy(operations), operationsAuthorization: new OperationsAuthorizationPolicy(operations),
        reader: new PostgresqlWorkSnapshotReader({ runtime: timing, maxAgeMs: task.maxAgeMs, reportUnread: (failure) => { reported.push(failureOf(failure)); } }), shownTasks: 500, countedTasks: Number.MAX_SAFE_INTEGER,
        lookup: { find: async () => null }, registrations: { getProcessRegistration: async () => null, getClaim: async () => { throw new Error("no claim is asked for"); } }, callersOf: () => [], withoutRecord: async () => "none",
      });
      const keys = new TaskBusinessKeys({
        reader: { readBusinessKeys: async (instances) => await readPostgresqlBusinessKeys(connection, instances) }, callersWithin: instanceCallersWithin, reportFailure: (error) => { failures.push(failureOf(error)); },
      });
      const began = performance.now();
      const memoryMb = () => process.memoryUsage().rss / 1_048_576;
      try {
        const { tasks } = await keys.addTo((await service.listTasks()).value);
        today.push({ limitMs, ms: performance.now() - began, statements: own, tasks: tasks.length, memoryMb: memoryMb() });
      } catch (error: unknown) {
        today.push({ limitMs, ms: performance.now() - began, statements: own, tasks: null, memoryMb: memoryMb(), failure: failureOf(error) });
      }
      await connection.close();
      // What is told before a look that needs too much memory is known all the same.
      process.send!({ today: [today.at(-1)!] } as unknown as ServerReport);
    }
  }
  const cpu = process.cpuUsage(cpuBefore);
  const tookMs = performance.now() - beganAt;
  await runtime.close();
  await new Promise<void>((resolve) => {
    process.send!({
      looks, starts, nothing, reported: [...new Set(reported)].slice(0, 20), failures: [...new Set(failures)].slice(0, 5), failed: failures.length, isWaitKnown, bytes, cpuMs: (cpu.user + cpu.system) / 1_000, tookMs,
      statements: allStatements, forms, plans, today,
    } satisfies ServerReport, undefined, undefined, () => { resolve(); });
  });
  process.exit(0);
}
