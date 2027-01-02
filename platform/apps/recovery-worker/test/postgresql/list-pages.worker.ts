/**
 * The recovery Worker of the trial as a process of its own: the loop, the shares, the leases and the readings of the product over an engine stand-in that
 * answers after 60 ms. At every step of an instance its task is done and the next one comes. The engine has a step as soon as its completion is
 * recorded, and its list shows it later. The Worker reads what the product's lists say, or only what its parent names, where so much is due that the
 * Worker would otherwise do nothing else. Of those the list shows each step before it is read.
 */
import { randomUUID } from "node:crypto";

import { createPostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { LeaseMutationResult, PostgresqlInstanceLookRepository, PostgresqlRecoveryLeaseStore, RecoveryLoop } from "@bpmn-lean/platform-recovery-runtime";
import type { RecoveryCandidatePage, RecoveryHandlerContext, RecoveryHandlerOutcome, RecoveryLease, RecoveryShares } from "@bpmn-lean/platform-recovery-runtime";

import { readingFamily } from "../support/open-lists.ts";
import { groupOf, readingOver } from "./list-pages.engine.ts";

export type WorkerTask = Readonly<{ connectionString: string; readsOnlyNamed: boolean; keepsPlans: boolean; number: number }>;
/** Why an instance was read: the list showed a step, it had just started, somebody completed a task of it, its step was read and the list did not show it yet, or its turn had come. */
export type Reason = "told" | "new" | "done" | "again" | "turn";
export type WorkerReport = Readonly<{ isReady?: true; reasons: Readonly<Partial<Record<Reason, number>>>; stored: number; notStored: number; waits: readonly number[]; failures: readonly string[] }>;
/** Instances that end: those of `endsWhenDone` once their task is done, and those of `ends` at once. Then instances to be read, and the end of it all. */
export type WorkerMessage = Readonly<{ ends?: readonly string[]; endsWhenDone?: readonly string[]; named?: readonly string[]; stop?: true }>;

const task = JSON.parse(process.argv[2]!) as WorkerTask;
// As the product's recovery Worker has it (`config.ts`).
const database = createPostgresqlRuntime({
  connectionString: task.connectionString, applicationName: `pages-worker-${String(task.number)}`, maxConnections: 16, connectionTimeoutMs: 5_000, idleTimeoutMs: 30_000, queryTimeoutMs: 5_000,
  statementTimeoutMs: 5_000, lockTimeoutMs: 2_000, idleInTransactionSessionTimeoutMs: 5_000, keepsPlans: task.keepsPlans,
});
const steps = new Map<string, number>();
const { lists, reading } = readingOver(database, (id) => [{ activation: steps.get(id) ?? 1, group: groupOf(id) }], () => 60);
let [stored, notStored, waits, failures]: [number, number, number[], string[]] = [0, 0, [], []];
const toldAt = new Map<string, number>();
const named = new Set<string>();
const endsWhenDone = new Set<string>();
let reasons: Partial<Record<Reason, number>> = {};
const reasonOf = new Map<string, Reason>();
const look = new PostgresqlInstanceLookRepository(database);

class CountingStore extends PostgresqlRecoveryLeaseStore {
  override async complete(...[lease, apply]: Parameters<PostgresqlRecoveryLeaseStore["complete"]>) {
    const result = await super.complete(lease, apply);
    const told = toldAt.get(lease.leaseToken);
    toldAt.delete(lease.leaseToken);
    const reason = reasonOf.get(lease.leaseToken);
    reasonOf.delete(lease.leaseToken);
    if (result === LeaseMutationResult.Applied && reason !== undefined) [stored, reasons] = [stored + 1, { ...reasons, [reason]: (reasons[reason] ?? 0) + 1 }];
    if (result === LeaseMutationResult.Applied && told !== undefined) waits.push(Date.now() - told);
    return result;
  }

  override async retry(...[lease, input]: Parameters<PostgresqlRecoveryLeaseStore["retry"]>) {
    toldAt.delete(lease.leaseToken);
    reasonOf.delete(lease.leaseToken);
    notStored += 1;
    return await super.retry(lease, input);
  }
}

async function handle(lease: RecoveryLease, context: RecoveryHandlerContext): Promise<RecoveryHandlerOutcome> {
  const id = Buffer.from(lease.itemKey).toString();
  const { rows: [row] } = await database.query({
    text: `SELECT listed_mark, listed_at_epoch_ms, due_at_epoch_ms IS NOT NULL AS is_due, listed_mark IS NOT DISTINCT FROM answered_mark AS is_again, read_mark IS NULL AS is_new, event.done, event.owed,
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
  const made = task.readsOnlyNamed ? known + 1 : Math.max(known, 1 + Number(row?.done), mark === null || mark === "missing" ? 1 : Number(mark.slice("run:".length)));
  if (!Number.isSafeInteger(made)) throw new Error(`${id} has no mark that the trial made: ${String(mark)}`);
  steps.set(id, made);
  named.delete(id);
  lists.engine.stepsMade(id, made);
  if (task.readsOnlyNamed) {
    const now = Date.now();
    await look.writePage(null, { beganAtEpochMs: now, endedAtEpochMs: now + 1, listed: [{ processInstanceId: id, mark: `run:${String(made)}`, listedAtEpochMs: now }] });
  }
  reasonOf.set(lease.leaseToken, row?.is_new === true ? "new" : Number(row?.owed) > 0 ? "done" : row?.is_due !== true ? "turn" : row.is_again === true ? "again" : "told");
  if (row?.is_due === true && row.listed_at_epoch_ms !== null) toldAt.set(lease.leaseToken, Number(row.listed_at_epoch_ms));
  return await reading.handle(lease, context);
}

const nothing = async (): Promise<RecoveryCandidatePage> => [] as unknown as RecoveryCandidatePage;
const product = reading.shares({ places: 4, questionsAtMost: 80 });
const shares: RecoveryShares = !task.readsOnlyNamed ? product : {
  ...product, listUnsettled: nothing, listOthers: [], listWished: nothing, listAtRest: nothing,
  listNews: async () => [...named].slice(0, product.pageSize).map((id) => Buffer.from(id)).toSorted((left, right) => Buffer.compare(left, right)) as unknown as RecoveryCandidatePage,
};

const send = (more: Partial<WorkerReport> = {}, sent: () => void = () => undefined) => {
  process.send!({ reasons, stored, notStored, waits, failures, ...more } satisfies WorkerReport, undefined, undefined, sent);
  [reasons, stored, notStored, waits, failures] = [{}, 0, 0, [], []];
};
const stop = new AbortController();
process.on("message", ({ ends = [], endsWhenDone: later = [], named: more = [], stop: isOver }: WorkerMessage) => {
  for (const id of ends) lists.engine.states.set(id, "closed");
  for (const id of later) endsWhenDone.add(id);
  for (const id of more) named.add(id);
  if (isOver === true) stop.abort();
});

const loop = new RecoveryLoop(new CountingStore(database), {
  family: readingFamily, workerId: new TextEncoder().encode(`pages-worker-${String(task.number)}`), batchSize: 100, concurrency: 4, leaseDurationMs: 30_000, itemDeadlineMs: 10_000, retryDelayMs: 1_000,
  pollingDelayMs: 250, createLeaseToken: randomUUID, handlesLeftBehind: true, shares, handle,
  reportFailure: (error) => { failures.push((error instanceof Error ? `${error.name}: ${error.message}${error.cause instanceof Error ? ` (${error.cause.message})` : ""}` : String(error)).slice(0, 300)); },
});
await database.query({ text: "SELECT 1" });
send({ isReady: true });
const telling = setInterval(() => { send(); }, 1_000);
await loop.runUntilAborted(stop.signal, () => undefined);
clearInterval(telling);
await database.close();
await new Promise<void>((resolve) => { send({}, resolve); });
process.exit(0);
