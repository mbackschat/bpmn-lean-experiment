/**
 * The recovery Worker of the trial as a process of its own: the loop, the shares, the leases and the readings of the product over an engine stand-in that
 * answers after 60 ms. At every step of an instance its task is done and the next one comes. The engine has a step as soon as its completion is
 * recorded, and its list shows it later. Its connections keep the plans of their statements, as those of the product's recovery Worker do.
 *
 * Without `flushes` two of its commits do not wait until the disk has the log: that of a lease and that of a stored reading. The setting is taken inside
 * the first statement of the transaction and ends with it. Nothing of this is in the product.
 */
import { randomUUID } from "node:crypto";

import { createPostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import type { PostgresqlQuery, PostgresqlRow, PostgresqlRuntime, PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";
import { LeaseMutationResult, PostgresqlRecoveryLeaseStore, RecoveryLoop } from "@bpmn-lean/platform-recovery-runtime";
import type { RecoveryHandlerContext, RecoveryHandlerOutcome, RecoveryLease } from "@bpmn-lean/platform-recovery-runtime";

import { readingFamily } from "../support/open-lists.ts";
import { groupOf, readingOver } from "./list-pages.engine.ts";

export type WorkerTask = Readonly<{ connectionString: string; number: number; places: number; flushes: boolean }>;
/** One reading that was stored, by the clock of the computer. */
export type Stored = Readonly<{ id: string; beganAt: number; storedAt: number }>;
/** Why an instance was read: the list showed a step, it had just started, somebody completed a task of it, its step was read and the list did not show it yet, or its turn had come. */
export type Reason = "told" | "new" | "done" | "again" | "turn";
export type WorkerReport = Readonly<{ isReady?: true; reasons: Readonly<Partial<Record<Reason, number>>>; stored: readonly Stored[]; notStored: number; failures: readonly string[] }>;
/** Instances that end: those of `endsWhenDone` once their task is done, and those of `ends` at once. Then the end of it all. */
export type WorkerMessage = Readonly<{ ends?: readonly string[]; endsWhenDone?: readonly string[]; stop?: true }>;

const task = JSON.parse(process.argv[2]!) as WorkerTask;
// As the product's recovery Worker has it (`config.ts`).
const database: PostgresqlRuntime = createPostgresqlRuntime({
  connectionString: task.connectionString, applicationName: `pages-worker-${String(task.number)}`, maxConnections: 16, connectionTimeoutMs: 5_000, idleTimeoutMs: 30_000, queryTimeoutMs: 5_000,
  statementTimeoutMs: 5_000, lockTimeoutMs: 2_000, idleInTransactionSessionTimeoutMs: 5_000, keepsPlans: true,
});
const steps = new Map<string, number>();
const { lists, reading } = readingOver(database, (id) => [{ activation: steps.get(id) ?? 1, group: groupOf(id) }], () => 60);
let [stored, notStored, failures]: [Stored[], number, string[]] = [[], 0, []];
const beganAt = new Map<string, number>();
const endsWhenDone = new Set<string>();
let reasons: Partial<Record<Reason, number>> = {};
const reasonOf = new Map<string, Reason>();

const withoutFlush = "set_config('synchronous_commit', 'off', true)";
/** `text` with the setting in the list of what it gives back, behind `last`. A statement that took no row sets nothing and has nothing to commit. */
function settingIn(query: PostgresqlQuery, last: string): PostgresqlQuery {
  if (query.text.split(last).length !== 2) throw new Error(`the trial does not know this statement any more: ${query.text.slice(0, 200)}`);
  return { ...query, text: query.text.replace(last, `${last}, ${withoutFlush} AS without_flush`) };
}
/** Where a lease is taken by one statement, and where a reading is stored in one transaction that begins with the question whose the lease is. */
const rest = {
  withDedicatedSession: database.withDedicatedSession.bind(database), databaseClockEpochMs: database.databaseClockEpochMs.bind(database), close: database.close.bind(database),
};
const leasing: PostgresqlRuntime = {
  ...rest, transaction: database.transaction.bind(database),
  query: async <Row extends PostgresqlRow>(query: PostgresqlQuery) => await database.query<Row>(query.text.includes("recovery:claim-first") ? settingIn(query, "first.left_behind") : query),
};
const storing: PostgresqlRuntime = {
  ...rest, query: database.query.bind(database),
  transaction: async (run) => await database.transaction(async (session) => {
    let isFirst = true;
    const asked: PostgresqlSession = {
      query: async <Row extends PostgresqlRow>(query: PostgresqlQuery) => {
        const own = isFirst ? settingIn(query, "state, lease_token") : query;
        isFirst = false;
        return await session.query<Row>(own);
      },
    };
    return await run(asked);
  }),
};
/** The setting holds for the one transaction and for no connection after it, or nothing is measured. */
async function proveTheSetting(): Promise<void> {
  const shown = async (session: PostgresqlSession): Promise<string> => String((await session.query({ text: "SHOW synchronous_commit" })).rows[0]?.synchronous_commit);
  const inside = await database.transaction(async (session) => {
    await session.query({ text: `SELECT ${withoutFlush}` });
    return await shown(session);
  });
  const afterwards = await Promise.all(Array.from({ length: 16 }, async () => await database.transaction(async (session) => await shown(session))));
  if (inside !== "off" || afterwards.some((value) => value !== "on")) throw new Error(`the setting of one transaction is ${inside} in it and ${afterwards.toString()} after it`);
}

class CountingStore extends PostgresqlRecoveryLeaseStore {
  readonly #storing = new PostgresqlRecoveryLeaseStore(task.flushes ? database : storing);

  override async complete(...[lease, apply]: Parameters<PostgresqlRecoveryLeaseStore["complete"]>) {
    const result = await this.#storing.complete(lease, apply);
    const began = beganAt.get(lease.leaseToken);
    beganAt.delete(lease.leaseToken);
    const reason = reasonOf.get(lease.leaseToken);
    reasonOf.delete(lease.leaseToken);
    if (result === LeaseMutationResult.Applied && reason !== undefined && began !== undefined) {
      stored.push({ id: Buffer.from(lease.itemKey).toString(), beganAt: began, storedAt: Date.now() });
      reasons = { ...reasons, [reason]: (reasons[reason] ?? 0) + 1 };
    }
    return result;
  }

  override async retry(...[lease, input]: Parameters<PostgresqlRecoveryLeaseStore["retry"]>) {
    beganAt.delete(lease.leaseToken);
    reasonOf.delete(lease.leaseToken);
    notStored += 1;
    return await super.retry(lease, input);
  }
}

async function handle(lease: RecoveryLease, context: RecoveryHandlerContext): Promise<RecoveryHandlerOutcome> {
  const id = Buffer.from(lease.itemKey).toString();
  beganAt.set(lease.leaseToken, Date.now());
  const { rows: [row] } = await database.query({
    text: `SELECT listed_mark, due_at_epoch_ms IS NOT NULL AS is_due, listed_mark IS NOT DISTINCT FROM answered_mark AS is_again, read_mark IS NULL AS is_new, event.done, event.owed,
        (SELECT head_revision FROM bpmn_platform.operate_execution_publications WHERE process_instance_id = $1) AS head
      FROM (SELECT count(*) AS done, count(*) FILTER (WHERE reading_owed) AS owed FROM bpmn_platform.work_audit_outbox WHERE hosting_process_instance_id = $1 AND action_outcome = 'committed') AS event
      LEFT JOIN bpmn_platform.instance_readings ON process_instance_id = $1`,
    values: [Buffer.from(lease.itemKey)],
  });
  const mark = typeof row?.listed_mark === "string" ? row.listed_mark : null;
  if (mark === "missing" || (endsWhenDone.has(id) && Number(row?.done) > 0)) lists.engine.states.set(id, "closed");
  // The engine has the step that its list showed, and the one after a completion before that. But it never has fewer steps than somebody read before, also in an
  // earlier part of the trial by a Worker that has ended, or the reading contradicts what is stored and is given up for good (run 53268533858).
  const known = Math.max(1, Number(row?.head ?? 1));
  const made = Math.max(known, 1 + Number(row?.done), mark === null || mark === "missing" ? 1 : Number(mark.slice("run:".length)));
  if (!Number.isSafeInteger(made)) throw new Error(`${id} has no mark that the trial made: ${String(mark)}`);
  steps.set(id, made);
  lists.engine.stepsMade(id, made);
  reasonOf.set(lease.leaseToken, row?.is_new === true ? "new" : Number(row?.owed) > 0 ? "done" : row?.is_due !== true ? "turn" : row.is_again === true ? "again" : "told");
  return await reading.handle(lease, context);
}

const shares = reading.shares({ places: task.places, questionsAtMost: 20 * task.places });

const send = (more: Partial<WorkerReport> = {}, sent: () => void = () => undefined) => {
  process.send!({ reasons, stored, notStored, failures, ...more } satisfies WorkerReport, undefined, undefined, sent);
  [reasons, stored, notStored, failures] = [{}, [], 0, []];
};
const stop = new AbortController();
process.on("message", ({ ends = [], endsWhenDone: later = [], stop: isOver }: WorkerMessage) => {
  for (const id of ends) lists.engine.states.set(id, "closed");
  for (const id of later) endsWhenDone.add(id);
  if (isOver === true) stop.abort();
});

const loop = new RecoveryLoop(new CountingStore(task.flushes ? database : leasing), {
  family: readingFamily, workerId: new TextEncoder().encode(`pages-worker-${String(task.number)}`), batchSize: 100, concurrency: task.places, leaseDurationMs: 30_000, itemDeadlineMs: 10_000, retryDelayMs: 1_000,
  pollingDelayMs: 250, createLeaseToken: randomUUID, handlesLeftBehind: true, shares, handle,
  reportFailure: (error) => { failures.push((error instanceof Error ? `${error.name}: ${error.message}${error.cause instanceof Error ? ` (${error.cause.message})` : ""}` : String(error)).slice(0, 300)); },
});
if (!task.flushes) await proveTheSetting();
await database.query({ text: "SELECT 1" });
send({ isReady: true });
const telling = setInterval(() => { send(); }, 1_000);
await loop.runUntilAborted(stop.signal, () => undefined);
clearInterval(telling);
await database.close();
await new Promise<void>((resolve) => { send({}, resolve); });
process.exit(0);
