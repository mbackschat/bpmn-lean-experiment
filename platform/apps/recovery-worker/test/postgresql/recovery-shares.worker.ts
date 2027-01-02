/**
 * One recovery Worker of the trial as a process of its own: the loop, the leases and the reading of the product over an engine stand-in that answers after
 * 60 ms or as its parent says, or never for the instances that its parent names. It tells each reading that is stored and how long its lists took.
 */
import { randomUUID } from "node:crypto";

import { createPostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import type { PostgresqlQuery, PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";
import { LeaseMutationResult, PostgresqlRecoveryLeaseStore, RecoveryHandlerOutcomeKind, RecoveryLoop } from "@bpmn-lean/platform-recovery-runtime";
import type { RecoveryHandlerContext, RecoveryHandlerOutcome, RecoveryLease } from "@bpmn-lean/platform-recovery-runtime";

import { openLists, readingFamily } from "../support/open-lists.ts";
import { asBefore, listsOf } from "./recovery-shares.forms.ts";
import type { Form, Timed, WayToAsk } from "./recovery-shares.forms.ts";

export type WorkerTask = Readonly<{ connectionString: string; form: Form; ask: WayToAsk; places: number; allPlaces: number; number: number }>;
/** A reading that is stored: `toldAt` is when the page was asked for that told of it, `null` where no step had been told. */
export type Stored = Readonly<{ at: number; toldAt: number | null; isAgain: boolean }>;
export type Listed = Readonly<{ at: number; what: string; ms: number; found: number }>;
export type WorkerReport = Readonly<{
  /** Of `unanswered`, those whose instance would have answered. `mostAsked` is since the last report. */
  endedForNothing: number;
  isReady?: true; stored: readonly Stored[]; listed: readonly Listed[]; unanswered: number; failures: readonly string[]; asked: number; mostAsked: number;
  last?: Readonly<{ cpuMs: number; memoryMb: number }>;
}>;

const task = JSON.parse(process.argv[2]!) as WorkerTask;
let answerMs = 60;
const readings = "bpmn_platform.instance_readings";
const nowSql = "floor(extract(epoch FROM clock_timestamp()) * 1000)::bigint";

let [stored, listed, failures]: [Stored[], Listed[], string[]] = [[], [], []];
let [unanswered, endedForNothing, asked, underWay, mostAsked] = [0, 0, 0, 0, 0];
const silent = new Set<string>();

// As the product's recovery Worker has it (`config.ts`).
const database = createPostgresqlRuntime({
  connectionString: task.connectionString, applicationName: `shares-worker-${String(task.number)}`, maxConnections: 16, connectionTimeoutMs: 5_000, idleTimeoutMs: 30_000, queryTimeoutMs: 5_000,
  statementTimeoutMs: 5_000, lockTimeoutMs: 2_000, idleInTransactionSessionTimeoutMs: 5_000,
});
if (task.ask === "asBefore") {
  const query = database.query.bind(database);
  Object.assign(database, { query: async (asked: PostgresqlQuery) => await query({ ...asked, text: asBefore(asked.text) }) });
}
const lists = openLists(database, () => performance.now());
lists.engine.answersIn = async (id) => {
  asked += 1;
  underWay += 1;
  mostAsked = Math.max(mostAsked, underWay);
  // One that never answers is given up by its asker after a while, so it counts as under way for so long.
  await new Promise<void>((resolve) => { setTimeout(resolve, silent.has(id) ? 7_500 : answerMs); });
  underWay -= 1;
  if (silent.has(id)) await new Promise<never>(() => undefined);
};

/** What is known of an attempt before its question, by its lease. */
const known = new Map<string, Omit<Stored, "at">>();
class TellingStore extends PostgresqlRecoveryLeaseStore {
  override async complete(...[lease, apply]: Parameters<PostgresqlRecoveryLeaseStore["complete"]>) {
    const result = await super.complete(lease, apply);
    const before = known.get(lease.leaseToken);
    known.delete(lease.leaseToken);
    if (result === LeaseMutationResult.Applied && before !== undefined) stored.push({ ...before, at: Date.now() });
    return result;
  }

  override async retry(...[lease, input]: Parameters<PostgresqlRecoveryLeaseStore["retry"]>) {
    known.delete(lease.leaseToken);
    unanswered += 1;
    if (!silent.has(Buffer.from(lease.itemKey).toString())) endedForNothing += 1;
    return await super.retry(lease, input);
  }
}

const inRow = task.form === "row" || task.form === "shares";

async function handle(lease: RecoveryLease, context: RecoveryHandlerContext): Promise<RecoveryHandlerOutcome> {
  const id = Buffer.from(lease.itemKey).toString();
  const { rows: [row] } = await database.query({
    text: `SELECT listed_mark, listed_at_epoch_ms, due_at_epoch_ms IS NOT NULL AS is_due, paused_until_epoch_ms IS NOT NULL AS pauses, schema_epoch < (SELECT epoch FROM bpmn_platform_meta.schema_epoch) AS is_again FROM ${readings} WHERE process_instance_id = $1`,
    values: [Buffer.from(lease.itemKey)],
  });
  const steps = Number(String(row?.listed_mark).replace(/^run:/u, ""));
  if (!Number.isSafeInteger(steps)) throw new Error(`${id} has no mark that the trial made: ${String(row?.listed_mark)}`);
  // So the engine has just the step that its list showed.
  lists.engine.stepsMade(id, steps);
  known.set(lease.leaseToken, { toldAt: row?.is_due === true ? Number(row.listed_at_epoch_ms) : null, isAgain: row?.is_again === true });
  const outcome = await lists.reading.handle(lease, context);
  if (!inRow || outcome.kind === RecoveryHandlerOutcomeKind.Fail) return outcome;
  const { apply } = outcome;
  const withRow = async (session: PostgresqlSession, pausedUntil: string) => {
    const written = await apply?.(session);
    await session.query({ text: `UPDATE ${readings} SET paused_until_epoch_ms = ${pausedUntil} WHERE process_instance_id = $1`, values: [Buffer.from(lease.itemKey)] });
    return written;
  };
  // The pause of the lease, which the product keeps as well.
  const pauseMs = Math.min(300_000, 1_000 * 2 ** Math.min(lease.attempt - 1, 30));
  if (outcome.kind === RecoveryHandlerOutcomeKind.Undecided) return { ...outcome, apply: async (session) => { await withRow(session, `${nowSql} + ${String(pauseMs)}`); } };
  return row?.pauses === true ? { ...outcome, apply: async (session) => await withRow(session, "NULL") } : outcome;
}

const timed: Timed = (what, list) => async () => {
  const began = performance.now();
  const page = await list();
  listed.push({ at: Date.now(), what, ms: performance.now() - began, found: Array.isArray(page) ? page.length : 0 });
  return page;
};

const send = (more: Partial<WorkerReport> = {}, sent: () => void = () => undefined) => {
  process.send!({ stored, listed, unanswered, endedForNothing, failures, asked, mostAsked, ...more } satisfies WorkerReport, undefined, undefined, sent);
  [stored, listed, failures, unanswered, endedForNothing, asked, mostAsked] = [[], [], [], 0, 0, 0, underWay];
};
const stop = new AbortController();
process.on("message", (message: Readonly<{ silent?: readonly string[]; answerMs?: number; stop?: true }>) => {
  for (const id of message.silent ?? []) silent.add(id);
  answerMs = message.answerMs ?? answerMs;
  if (message.stop === true) stop.abort();
});

const loop = new RecoveryLoop(new TellingStore(database), {
  family: readingFamily, workerId: new TextEncoder().encode(`shares-worker-${String(task.number)}`), batchSize: 1_000, concurrency: task.places,
  leaseDurationMs: 30_000, itemDeadlineMs: 10_000, retryDelayMs: 1_000, pollingDelayMs: 250, createLeaseToken: randomUUID, handlesLeftBehind: true,
  ...listsOf(task.form, lists, database, timed, task.places, task.allPlaces),
  handle,
  reportFailure: (error) => {
    const text = error instanceof Error ? `${error.name}: ${error.message}${error.cause instanceof Error ? ` (${error.cause.message})` : ""}` : String(error);
    if (!text.includes("the engine did not answer in time")) failures.push(text.slice(0, 300));
  },
});
await database.query({ text: "SELECT 1" });
send({ isReady: true });
const telling = setInterval(() => { send(); }, 1_000);
const cpuBefore = process.cpuUsage();
await loop.runUntilAborted(stop.signal, () => undefined);
clearInterval(telling);
const cpu = process.cpuUsage(cpuBefore);
await database.close();
await new Promise<void>((resolve) => { send({ last: { cpuMs: (cpu.user + cpu.system) / 1_000, memoryMb: process.memoryUsage().rss / 1_048_576 } }, resolve); });
// The questions that were given up may still have a timer.
process.exit(0);
