/**
 * The one server of the trial as a process of its own: 200 people look at the product's list, and five tasks a second are claimed through the same 16 connections, as in the product. Which
 * list they look at is what the parts differ in. It tells how long each statement took from the question to the last row, with the waiting for a connection, and how many of the places were taken.
 */
import { AsyncLocalStorage } from "node:async_hooks";
import { setTimeout as pause } from "node:timers/promises";

import { instanceCallersWithin } from "@bpmn-lean/platform-engine-gateway";
import { FakeActorResolver, OperationsAuthorizationPolicy, TaskAuthorizationPolicy } from "@bpmn-lean/platform-identity-policy";
import { readPostgresqlBusinessKeys } from "@bpmn-lean/platform-operate";
import { createPostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import type { PostgresqlQuery, PostgresqlQueryResult, PostgresqlRow, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { EarlierWorkTaskList, InstanceBusinessKeys, PostgresqlWorkTaskList, WorkTaskList } from "@bpmn-lean/platform-work";
import type { PostgresqlWorkTaskListOptions, TaskPlace } from "@bpmn-lean/platform-work";

import { openLists } from "../support/open-lists.ts";
import { failureOf, timedClaim } from "./list-pages.claims.ts";
import type { Claim, Claimed } from "./list-pages.claims.ts";

export const operations = "operators";
/** As the product's server has it (`shared-composition.ts`). */
export const places = 16;
export type Person = Readonly<{ id: string; groups: readonly string[] }>;
/**
 * `nothing`: nobody looks, and only the claims go through the server. `page`: each look asks for its page, and everything beside it gets the answer that the first look had. `new`: the list as this
 * branch has it. `earlier`: the list as it was before the cure (`fe587f10e3`).
 */
export type ListForm = "nothing" | "page" | "new" | "earlier";
export type ServerTask = Readonly<{ connectionString: string; people: readonly Person[]; seconds: number; maxAgeMs: number; form: ListForm; claims: readonly Claim[]; claimsASecond: number }>;
/** `each`: what each look waits for, its page apart. `shared`: what one look in five seconds reads for everybody. `done`: what was done since the readings, once a second for everybody. */
export type Purpose = "page" | "each" | "shared" | "done" | "nobody waits";
export type Look = Readonly<{ at: number; ms: number; kind: "first" | "next" | "claimed"; tasks: number }>;
export type Taken = Readonly<{ at: number; name: string; purpose: Purpose; ms: number; failed: boolean }>;
/** Who takes the connections: what looks wait for, what they share, and the claims. */
export const users = ["looks", "what looks share", "claims"] as const;
export type User = typeof users[number];
/** `mean` over the whole time and the `most` at the same moment, with those that waited for a connection. `atLeast`: for which part of the time so many or more asked at once, all users together. */
export type PlacesTaken = Readonly<{ of: Readonly<Record<User, Readonly<{ mean: number; most: number }>>>; atLeast: readonly (readonly [places: number, share: number])[] }>;
export type ServerReport = Readonly<{
  looks: readonly Look[]; taken: readonly Taken[]; claimed: readonly Claimed[]; ranOut: boolean; places: PlacesTaken; reported: readonly string[];
  /** Why looks failed, each with how often. */ failures: readonly (readonly [string, number])[]; cpuMs: number; tookMs: number; bytes: number;
}>;

/** What a statement of either list is for and its name, by a part of its text. The first one that fits counts. */
const statements: readonly (readonly [part: string, purpose: Purpose, name: string])[] = [
  ["AS tasks_of_list", "page", "the page"],
  ["bpmn_platform.instance_action_heads AS heads LEFT JOIN", "done", "done since, for all"], ["AS later LIMIT", "each", "done since, what came after"], ["AS owed", "each", "done since, as it was"],
  ["AS has_begun", "shared", "the state of the looks"], ["AS lacked", "shared", "what the list lacks"], ["part.unsupported_tasks_json <> '[]'", "shared", "the notices"],
  ["AS behind) AS aged", "shared", "behind"], ["min(reading.behind_since_epoch_ms)", "shared", "behind, as it was"],
  ["AS open_instances", "nobody waits", "the count of the open ones"], ["AS oldest_found_epoch_ms", "nobody waits", "the ages"], ["AS last_listed_at_epoch_ms", "nobody waits", "the ages, as it was"],
  ["settled_losses", "nobody waits", "the losses"], ["AS registered", "nobody waits", "the registrations"],
];

export const purposeOf = (text: string): Readonly<{ purpose: Purpose; name: string }> | null => {
  const found = statements.find(([part]) => text.includes(part));
  return found === undefined ? null : { purpose: found[1], name: found[2] };
};

/** Who asks for a connection, from the question until it is given back. Each change closes the time in which so many asked. */
class Places {
  readonly #now: Record<User, number> = { looks: 0, "what looks share": 0, claims: 0 };
  readonly #most: Record<User, number> = { ...this.#now };
  readonly #sum: Record<User, number> = { ...this.#now };
  readonly #timeWith = new Map<number, number>();
  readonly #beganAt = performance.now();
  #changedAt = this.#beganAt;

  #close(): void {
    const now = performance.now();
    const all = users.reduce((sum, user) => sum + this.#now[user], 0);
    for (const user of users) this.#sum[user] += this.#now[user] * (now - this.#changedAt);
    this.#timeWith.set(all, (this.#timeWith.get(all) ?? 0) + now - this.#changedAt);
    this.#changedAt = now;
  }

  async taken<Result>(user: User, run: () => Promise<Result>): Promise<Result> {
    this.#close();
    this.#now[user] += 1;
    this.#most[user] = Math.max(this.#most[user], this.#now[user]);
    try {
      return await run();
    } finally {
      this.#close();
      this.#now[user] -= 1;
    }
  }

  told(): PlacesTaken {
    this.#close();
    const ms = this.#changedAt - this.#beganAt;
    const of = (user: User) => ({ mean: this.#sum[user] / ms, most: this.#most[user] });
    const atLeast = [4, 6, 8, 12, places, places + 1, 2 * places].map((many) => [many, [...this.#timeWith].reduce((sum, [all, time]) => all >= many ? sum + time : sum, 0) / ms] as const);
    return { of: { looks: of("looks"), "what looks share": of("what looks share"), claims: of("claims") }, atLeast };
  }
}

if (process.send !== undefined) await serve(JSON.parse(await new Promise<string>((resolve) => { process.once("message", (text) => { resolve(String(text)); }); })) as ServerTask);

async function serve(task: ServerTask): Promise<void> {
  // As the product's server has it, which plans its statements anew each time.
  const runtime = createPostgresqlRuntime({
    connectionString: task.connectionString, applicationName: "pages-people", maxConnections: places, connectionTimeoutMs: 5_000, idleTimeoutMs: 30_000, queryTimeoutMs: 5_000,
    statementTimeoutMs: 5_000, lockTimeoutMs: 2_000, idleInTransactionSessionTimeoutMs: 5_000,
  });
  const asking = new AsyncLocalStorage<Person>();
  const [looks, taken, claimed, reported]: [Look[], Taken[], Claimed[], Set<string>] = [[], [], [], new Set()];
  const failures = new Map<string, number>();
  const failed = (error: unknown): void => { const what = failureOf(error); failures.set(what, (failures.get(what) ?? 0) + 1); };
  const ofPlaces = new Places();
  let bytes = 0;
  /** The first answer to each statement beside the page, which everybody gets again where only the page is measured. */
  const firstAnswers = new Map<string, Promise<PostgresqlQueryResult<PostgresqlRow>>>();

  const ask = async <Row extends PostgresqlRow>(query: PostgresqlQuery): Promise<PostgresqlQueryResult<Row>> => {
    const known = purposeOf(query.text);
    if (known === null) {
      failed(new Error(`the trial does not know this statement: ${query.text.trim().slice(0, 200)}`));
      return await runtime.query<Row>(query);
    }
    const { purpose, name } = known;
    const [at, began] = [Date.now(), performance.now()];
    let hasFailed = true;
    try {
      const result = await ofPlaces.taken(purpose === "page" || purpose === "each" ? "looks" : "what looks share", async () => await runtime.query<Row>(query));
      hasFailed = false;
      return result;
    } finally {
      taken.push({ at, name, purpose, ms: performance.now() - began, failed: hasFailed });
    }
  };
  const query = async <Row extends PostgresqlRow>(asked: PostgresqlQuery): Promise<PostgresqlQueryResult<Row>> => {
    // How old the list is has to go on, or after a minute everything would be too old.
    if (task.form !== "page" || asked.text.includes("AS tasks_of_list") || asked.text.includes("AS has_begun")) return await ask<Row>(asked);
    const answer = firstAnswers.get(asked.text) ?? ask(asked);
    firstAnswers.set(asked.text, answer);
    answer.catch(() => { firstAnswers.delete(asked.text); });
    return await answer as PostgresqlQueryResult<Row>;
  };
  const options: PostgresqlWorkTaskListOptions = {
    actors: { resolveActor: () => { const { id, groups } = asking.getStore()!; return new FakeActorResolver({ id, groups: [...groups] }).resolveActor(); } },
    authorization: new TaskAuthorizationPolicy(operations), operationsAuthorization: new OperationsAuthorizationPolicy(operations),
    runtime: { query } as Pick<PostgresqlRuntime, "query">, maxAgeMs: task.maxAgeMs, shownTasks: 100, countedTasks: 1_000, sharedForMs: 5_000,
    businessKeys: new InstanceBusinessKeys({
      reader: { readBusinessKeys: async (instances) => await ofPlaces.taken("looks", async () => await readPostgresqlBusinessKeys(runtime, instances)) }, callersWithin: instanceCallersWithin, reportFailure: failed,
    }),
    reportUnread: (failure) => { reported.add(failureOf(failure)); },
  };
  const list = task.form === "earlier" ? new EarlierWorkTaskList(options) : new PostgresqlWorkTaskList(options);

  async function look(person: Person, kind: Look["kind"], after: TaskPlace | null = null): Promise<TaskPlace | null> {
    const [at, began] = [Date.now(), performance.now()];
    try {
      const page = await asking.run(person, async () => await list.read(kind === "claimed" ? WorkTaskList.Claimed : WorkTaskList.Inbox, after));
      bytes += JSON.stringify(page.value).length;
      looks.push({ at, ms: performance.now() - began, kind, tasks: page.value.tasks.length });
      return page.next;
    } catch (error: unknown) {
      failed(error);
      return null;
    }
  }

  await runtime.query({ text: "SELECT 1" });
  const [beganAt, cpuBefore] = [performance.now(), process.cpuUsage()];
  const endsAt = Date.now() + task.seconds * 1_000;
  const people = task.form === "nothing" ? [] : task.people.map(async (person, index) => {
    await pause(5_000 * index / task.people.length);
    let next: TaskPlace | null = null;
    for (let number = index; Date.now() < endsAt; number += 1) {
      // Each tenth look turns the page, and whoever operates the server also looks at what somebody has.
      if (person.groups.includes(operations) && number % 2 === 1) await look(person, "claimed");
      else if (number % 10 === 9 && next !== null) await look(person, "next", next);
      else next = await look(person, "first");
      await pause(5_000);
    }
  });
  const { work } = openLists({
    query: async <Row extends PostgresqlRow>(asked: PostgresqlQuery) => await ofPlaces.taken("claims", async () => await runtime.query<Row>(asked)),
    transaction: async <Result>(run: Parameters<PostgresqlRuntime["transaction"]>[0]) => await ofPlaces.taken("claims", async () => await runtime.transaction(run)) as Result,
  } as unknown as PostgresqlRuntime, () => performance.now());
  const claiming: Promise<unknown>[] = [];
  let sent = 0;
  while (Date.now() < endsAt) {
    const due = Math.floor((performance.now() - beganAt) / 1_000 * task.claimsASecond);
    for (; sent < Math.min(due, task.claims.length); sent += 1) claiming.push(timedClaim(work, task.claims[sent]!).then((one) => { claimed.push(one); }));
    await pause(50);
  }
  await Promise.all(people);
  await Promise.all(claiming);
  await list.settled();
  const [cpu, tookMs, taking] = [process.cpuUsage(cpuBefore), performance.now() - beganAt, ofPlaces.told()];
  await runtime.close();
  await new Promise<void>((resolve) => {
    process.send!({
      looks, taken, claimed, ranOut: sent === task.claims.length, places: taking, reported: [...reported].slice(0, 20), failures: [...failures].toSorted(([, one], [, other]) => other - one).slice(0, 8),
      cpuMs: (cpu.user + cpu.system) / 1_000, tookMs, bytes,
    } satisfies ServerReport, undefined, undefined, () => { resolve(); });
  });
  process.exit(0);
}
