/**
 * One recovery Worker of the trial as a process of its own: the loop, the shares, the leases and the readings of the product over an engine stand-in that
 * answers after 60 ms or as its parent says, or never for the instances that its parent names. It tells each reading that is stored and how long its lists took.
 */
import { randomUUID } from "node:crypto";

import { createPostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { LeaseMutationResult, PostgresqlRecoveryLeaseStore, RecoveryLoop } from "@bpmn-lean/platform-recovery-runtime";
import type { RecoveryCandidatePage, RecoveryHandlerContext, RecoveryHandlerOutcome, RecoveryLease, RecoveryShares } from "@bpmn-lean/platform-recovery-runtime";

import { openLists, readingFamily } from "../support/open-lists.ts";

export type WorkerTask = Readonly<{ connectionString: string; places: number; questionsAtMost: number; number: number }>;
/** A reading that is stored: `toldAt` is when the page was asked for that told of it, `null` where no step had been told. */
export type Stored = Readonly<{ at: number; toldAt: number | null }>;
export type Listed = Readonly<{ at: number; what: string; ms: number; found: number }>;
export type WorkerReport = Readonly<{
  /** Of `unanswered`, those about instances that answer. The two highest numbers are since the last report, the one without the instances that never answer. */
  endedForNothing: number;
  isReady?: true; stored: readonly Stored[]; listed: readonly Listed[]; unanswered: number; failures: readonly string[]; mostAsked: number; mostAskedOfOthers: number;
  last?: Readonly<{ cpuMs: number; memoryMb: number }>;
}>;

const task = JSON.parse(process.argv[2]!) as WorkerTask;
let [answerMs, isMute] = [60, false];
const readings = "bpmn_platform.instance_readings";

let [stored, listed, failures]: [Stored[], Listed[], string[]] = [[], [], []];
let [unanswered, endedForNothing, underWay, mostAsked, othersUnderWay, mostAskedOfOthers] = [0, 0, 0, 0, 0, 0];
const silent = new Set<string>();

// As the product's recovery Worker has it (`config.ts`).
const database = createPostgresqlRuntime({
  connectionString: task.connectionString, applicationName: `silent-worker-${String(task.number)}`, maxConnections: 16, connectionTimeoutMs: 5_000, idleTimeoutMs: 30_000, queryTimeoutMs: 5_000,
  statementTimeoutMs: 5_000, lockTimeoutMs: 2_000, idleInTransactionSessionTimeoutMs: 5_000,
});
const lists = openLists(database, () => performance.now());
lists.engine.answersIn = async (id) => {
  const isSilent = silent.has(id);
  const isUnanswered = isSilent || isMute;
  mostAsked = Math.max(mostAsked, underWay += 1);
  if (!isSilent) mostAskedOfOthers = Math.max(mostAskedOfOthers, othersUnderWay += 1);
  // One that never answers is given up by its asker after a while, so it counts as under way for so long.
  await new Promise<void>((resolve) => { setTimeout(resolve, isUnanswered ? 7_500 : answerMs); });
  underWay -= 1;
  if (!isSilent) othersUnderWay -= 1;
  if (isUnanswered) await new Promise<never>(() => undefined);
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

async function handle(lease: RecoveryLease, context: RecoveryHandlerContext): Promise<RecoveryHandlerOutcome> {
  const id = Buffer.from(lease.itemKey).toString();
  const { rows: [row] } = await database.query({
    text: `SELECT listed_mark, listed_at_epoch_ms, due_at_epoch_ms IS NOT NULL AS is_due FROM ${readings} WHERE process_instance_id = $1`,
    values: [Buffer.from(lease.itemKey)],
  });
  const steps = Number(String(row?.listed_mark).replace(/^run:/u, ""));
  if (!Number.isSafeInteger(steps)) throw new Error(`${id} has no mark that the trial made: ${String(row?.listed_mark)}`);
  // So the engine has just the step that its list showed.
  lists.engine.stepsMade(id, steps);
  known.set(lease.leaseToken, { toldAt: row?.is_due === true ? Number(row.listed_at_epoch_ms) : null });
  return await lists.reading.handle(lease, context);
}

const timed = (what: string, list: () => Promise<RecoveryCandidatePage>) => async (): Promise<RecoveryCandidatePage> => {
  const began = performance.now();
  const page = await list();
  listed.push({ at: Date.now(), what, ms: performance.now() - began, found: page.length });
  return page;
};
const product = lists.reading.shares({ places: task.places, questionsAtMost: task.questionsAtMost });
const shares: RecoveryShares = {
  ...product,
  listNews: timed("the news", product.listNews), listUnsettled: timed("what had no answer", product.listUnsettled),
  listOthers: product.listOthers.map(({ list, places }, index) => ({ places, list: timed(["what is to be read again", "the histories"][index]!, list) })),
  listWished: timed("what somebody waits for or the overdue turn", product.listWished), listAtRest: timed("the turn at rest", product.listAtRest),
};

const send = (more: Partial<WorkerReport> = {}, sent: () => void = () => undefined) => {
  process.send!({ stored, listed, unanswered, endedForNothing, failures, mostAsked, mostAskedOfOthers, ...more } satisfies WorkerReport, undefined, undefined, sent);
  [stored, listed, failures, unanswered, endedForNothing, mostAsked, mostAskedOfOthers] = [[], [], [], 0, 0, underWay, othersUnderWay];
};
const stop = new AbortController();
process.on("message", (message: Readonly<{ silent?: readonly string[]; answerMs?: number; isMute?: boolean; stop?: true }>) => {
  for (const id of message.silent ?? []) silent.add(id);
  answerMs = message.answerMs ?? answerMs;
  isMute = message.isMute ?? isMute;
  if (message.stop === true) stop.abort();
});

const loop = new RecoveryLoop(new TellingStore(database), {
  family: readingFamily, workerId: new TextEncoder().encode(`silent-worker-${String(task.number)}`), batchSize: 100, concurrency: task.places,
  leaseDurationMs: 30_000, itemDeadlineMs: 10_000, retryDelayMs: 1_000, pollingDelayMs: 250, createLeaseToken: randomUUID, handlesLeftBehind: true,
  shares,
  handle,
  reportFailure: (error) => {
    const text = error instanceof Error ? `${error.name}: ${error.message}${error.cause instanceof Error ? ` (${error.cause.message})` : ""}` : String(error);
    if (!text.includes("the engine did not answer in time")) failures.push(text.slice(0, 300));
  },
});
await database.query({ text: "SELECT 1" });
send({ isReady: true });
const telling = setInterval(() => { send(); }, 1_000);
// What the computer alone adds to the time of a list.
const comparing = setInterval(() => {
  const began = performance.now();
  database.query({ text: "SELECT 1" }).then(() => { listed.push({ at: Date.now(), what: "nothing (SELECT 1)", ms: performance.now() - began, found: 0 }); }, () => undefined);
}, 250);
const cpuBefore = process.cpuUsage();
await loop.runUntilAborted(stop.signal, () => undefined);
clearInterval(telling);
clearInterval(comparing);
const cpu = process.cpuUsage(cpuBefore);
await database.close();
await new Promise<void>((resolve) => { send({ last: { cpuMs: (cpu.user + cpu.system) / 1_000, memoryMb: process.memoryUsage().rss / 1_048_576 } }, resolve); });
// The questions that were given up may still have a timer.
process.exit(0);
