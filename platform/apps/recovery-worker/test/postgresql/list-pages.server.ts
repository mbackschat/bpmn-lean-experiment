/** One server of the trial as a process of its own: it gives its people pages of the product's list, or looks by itself ten times a second to tell how long each statement takes. */
import { AsyncLocalStorage } from "node:async_hooks";
import { setTimeout as pause } from "node:timers/promises";

import { instanceCallersWithin } from "@bpmn-lean/platform-engine-gateway";
import { FakeActorResolver, OperationsAuthorizationPolicy, TaskAuthorizationPolicy } from "@bpmn-lean/platform-identity-policy";
import { readPostgresqlBusinessKeys } from "@bpmn-lean/platform-operate";
import { createPostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import type { PostgresqlQuery, PostgresqlRow, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { InstanceBusinessKeys, PostgresqlWorkTaskList, WorkTaskList } from "@bpmn-lean/platform-work";
import type { TaskPlace } from "@bpmn-lean/platform-work";

import { inContainers, waitedOf } from "./list-pages.processors.ts";

export const operations = "operators";
export type Person = Readonly<{ id: string; groups: readonly string[] }>;
export type ServerTask = Readonly<{
  connectionString: string; people: readonly Person[]; seconds: number; maxAgeMs: number;
  /**
   * `people`: each looks every 5 seconds at one server that shares what it reads beside the pages for as long. `clock`: one look after the other, each of which
   * reads everything itself, at a first page, at the page after the last one of the same person and now and then at the claimed tasks. `starts`: so many servers one
   * after the other, each from its start until all is counted.
   */
  how: "people" | "clock" | "starts"; starts?: number;
}>;
/** The statements of a look by what they are for: the page, what was done since (`beside`), what the others share (`shared`), and what nobody waits for. */
export type Purpose = "page" | "beside" | "shared" | "ages" | "lost";
/** What a statement had and waited for: how long PostgreSQL's process used a processor, and how long it and this program stood ready for one and got none. */
export type Share = Readonly<{ ranMs: number; waitedMs: number }>;
export type Look = Readonly<{ at: number; ms: number; kind: "first" | "next" | "claimed"; tasks: number; of: Readonly<Record<Purpose, number>>; shares: Readonly<Record<Purpose, Share>> }>;
export type Start = Readonly<{ firstLookMs: number; pageMs: number; ownMs: number; saysNotCounted: boolean; agesMs: number; lostMs: number; aged: number; lost: number }>;
export type ServerReport = Readonly<{ looks: readonly Look[]; starts: readonly Start[]; nothing: readonly number[]; reported: readonly string[]; failures: readonly string[]; isWaitKnown: boolean; cpuMs: number; tookMs: number; bytes: number }>;

/** What a statement of the list is for, by a part of its text that no other has. A statement that is not known is an error of the trial. */
const purposes: readonly (readonly [string, Purpose])[] = [
  ["AS tasks_of_list", "page"], ["AS owed", "beside"], ["AS has_begun", "shared"], ["AS lacked", "shared"], ["part.unsupported_tasks_json <> '[]'", "shared"], ["min(reading.behind_since_epoch_ms)", "shared"],
  ["AS open_instances", "shared"], ["AS last_listed_at_epoch_ms", "ages"], ["settled_losses", "lost"], ["AS registered", "lost"],
];
const isWaitedFor = (purpose: Purpose): boolean => purpose !== "ages" && purpose !== "lost";

const noTime = (): Record<Purpose, number> => ({ page: 0, beside: 0, shared: 0, ages: 0, lost: 0 });
const noShare = (): Record<Purpose, Share> => { const none = { ranMs: 0, waitedMs: 0 }; return { page: none, beside: none, shared: none, ages: none, lost: none }; };
if (process.send !== undefined) await serve(JSON.parse(process.argv[2]!) as ServerTask);

async function serve(task: ServerTask): Promise<void> {
  // As the product's server has it.
  const runtime = createPostgresqlRuntime({
    connectionString: task.connectionString, applicationName: `pages-${task.how}`, maxConnections: 16, connectionTimeoutMs: 5_000, idleTimeoutMs: 30_000, queryTimeoutMs: 5_000,
    statementTimeoutMs: 5_000, lockTimeoutMs: 2_000, idleInTransactionSessionTimeoutMs: 5_000,
  });
  const asking = new AsyncLocalStorage<Person>();
  const [looks, starts, nothing, reported, failures]: [Look[], Start[], number[], string[], string[]] = [[], [], [], [], []];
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
        const purpose = purposes.find(([text]) => query.text.includes(text))?.[1];
        if (purpose === undefined) failures.push(`the trial does not know this statement: ${query.text.trim().slice(0, 200)}`);
        const before = sofar();
        const began = performance.now();
        try {
          return await runtime.query<Row>(query);
        } finally {
          const ms = performance.now() - began;
          const after = sofar();
          if (purpose !== undefined) {
            taken[purpose] += ms;
            const { ranMs, waitedMs } = shares[purpose];
            // A process that has ended since has nothing any more.
            shares[purpose] = { ranMs: ranMs + Math.max(0, after.ranMs - before.ranMs), waitedMs: waitedMs + Math.max(0, after.waitedMs - before.waitedMs) };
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
      reportUnread: (failure) => { reported.push(`${String(failure)}${failure instanceof Error && failure.cause !== undefined ? ` (${String(failure.cause)})` : ""}`.slice(0, 300)); },
    });
  };
  async function look(list: PostgresqlWorkTaskList, person: Person, kind: Look["kind"], after: TaskPlace | null = null): Promise<TaskPlace | null> {
    [taken, shares] = [noTime(), noShare()];
    const began = performance.now();
    try {
      const page = await asking.run(person, async () => await list.read(kind === "claimed" ? WorkTaskList.Claimed : WorkTaskList.Inbox, after));
      bytes += JSON.stringify(page.value).length;
      looks.push({ at: Date.now(), ms: performance.now() - began, kind, tasks: page.value.tasks.length, of: taken, shares });
      return page.next;
    } catch (error: unknown) {
      failures.push(`${String(error)}${error instanceof Error && error.cause !== undefined ? ` (${String(error.cause)})` : ""}`.slice(0, 300));
      return null;
    }
  }

  await runtime.query({ text: "SELECT 1" });
  const [beganAt, cpuBefore] = [performance.now(), process.cpuUsage()];
  const endsAt = Date.now() + task.seconds * 1_000;
  // A statement that always fails would otherwise fill the log of the run.
  const isOver = (): boolean => Date.now() >= endsAt || failures.length >= 50;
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
    const list = listOf();
    const operator = task.people.find(({ groups }) => groups.includes(operations))!;
    const places = new Map<string, TaskPlace | null>();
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
      await pause(50);
    }
    await list.settled();
  } else {
    for (let index = 0; index < task.starts! && !isOver(); index += 1) {
      const list = listOf();
      const person = task.people[index % task.people.length]!;
      const firstTaken = taken = noTime();
      const first = await asking.run(person, async () => {
        const began = performance.now();
        const { value } = await list.read(WorkTaskList.Inbox);
        return { ms: performance.now() - began, value, ownMs: Object.entries(firstTaken).reduce((sum, [purpose, ms]) => isWaitedFor(purpose as Purpose) ? sum + ms : sum, 0) };
      });
      const firstPageMs = firstTaken.page;
      await list.settled();
      const { value } = await asking.run(person, async () => await list.read(WorkTaskList.Inbox));
      starts.push({
        firstLookMs: first.ms, pageMs: firstPageMs, ownMs: first.ownMs, saysNotCounted: first.value.lostRecordsNotCounted === true, agesMs: firstTaken.ages, lostMs: firstTaken.lost, aged: value.aged?.processInstances ?? 0, lost: value.lostRecords ?? 0,
      });
      await list.settled();
    }
  }
  const cpu = process.cpuUsage(cpuBefore);
  const tookMs = performance.now() - beganAt;
  await runtime.close();
  await new Promise<void>((resolve) => {
    process.send!({
      looks, starts, nothing, reported: [...new Set(reported)].slice(0, 20), failures: failures.slice(0, 5), isWaitKnown, bytes, cpuMs: (cpu.user + cpu.system) / 1_000, tookMs,
    } satisfies ServerReport, undefined, undefined, () => { resolve(); });
  });
  process.exit(0);
}
