/**
 * The recovery Worker of the trial as a process of its own: the loop, the shares, the leases and the readings of the product over an engine stand-in that
 * answers after 60 ms. At every step of an instance its task is done and the next one comes. It reads what the product's lists say, or only what
 * its parent names, where so much is due that the Worker would otherwise do nothing else.
 */
import { randomUUID } from "node:crypto";

import { createPostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { LeaseMutationResult, PostgresqlRecoveryLeaseStore, RecoveryLoop } from "@bpmn-lean/platform-recovery-runtime";
import type { RecoveryCandidatePage, RecoveryHandlerContext, RecoveryHandlerOutcome, RecoveryLease, RecoveryShares } from "@bpmn-lean/platform-recovery-runtime";

import { readingFamily } from "../support/open-lists.ts";
import { groupOf, readingOver } from "./list-pages.engine.ts";

export type WorkerTask = Readonly<{ connectionString: string; readsOnlyNamed: boolean; number: number }>;
export type WorkerReport = Readonly<{ isReady?: true; stored: number; notStored: number; waits: readonly number[]; failures: readonly string[] }>;
/** Instances that end at their next reading, instances to be read, and the end of it all. */
export type WorkerMessage = Readonly<{ ends?: readonly string[]; named?: readonly string[]; stop?: true }>;

const task = JSON.parse(process.argv[2]!) as WorkerTask;
// As the product's recovery Worker has it (`config.ts`).
const database = createPostgresqlRuntime({
  connectionString: task.connectionString, applicationName: `pages-worker-${String(task.number)}`, maxConnections: 16, connectionTimeoutMs: 5_000, idleTimeoutMs: 30_000, queryTimeoutMs: 5_000,
  statementTimeoutMs: 5_000, lockTimeoutMs: 2_000, idleInTransactionSessionTimeoutMs: 5_000,
});
const steps = new Map<string, number>();
const { lists, reading } = readingOver(database, (id) => [{ activation: steps.get(id) ?? 1, group: groupOf(id) }], () => 60);
let [stored, notStored, waits, failures]: [number, number, number[], string[]] = [0, 0, [], []];
const toldAt = new Map<string, number>();
const named = new Set<string>();

class CountingStore extends PostgresqlRecoveryLeaseStore {
  override async complete(...[lease, apply]: Parameters<PostgresqlRecoveryLeaseStore["complete"]>) {
    const result = await super.complete(lease, apply);
    const told = toldAt.get(lease.leaseToken);
    toldAt.delete(lease.leaseToken);
    if (result === LeaseMutationResult.Applied) stored += 1;
    if (result === LeaseMutationResult.Applied && told !== undefined) waits.push(Date.now() - told);
    return result;
  }

  override async retry(...[lease, input]: Parameters<PostgresqlRecoveryLeaseStore["retry"]>) {
    toldAt.delete(lease.leaseToken);
    notStored += 1;
    return await super.retry(lease, input);
  }
}

async function handle(lease: RecoveryLease, context: RecoveryHandlerContext): Promise<RecoveryHandlerOutcome> {
  const id = Buffer.from(lease.itemKey).toString();
  const { rows: [row] } = await database.query({
    text: `SELECT listed_mark, listed_at_epoch_ms, due_at_epoch_ms IS NOT NULL AS is_due,
        (SELECT head_revision FROM bpmn_platform.operate_execution_publications WHERE process_instance_id = $1) AS head
      FROM bpmn_platform.instance_readings WHERE process_instance_id = $1`,
    values: [Buffer.from(lease.itemKey)],
  });
  // The engine has just the step that its list showed. Of a new instance the list has shown nothing yet. But it never has fewer steps than somebody read before, also
  // in an earlier part of the trial by a Worker that has ended, or the reading contradicts what is stored and is given up for good (run 53268533858).
  const known = Math.max(1, Number(row?.head ?? 1));
  const made = task.readsOnlyNamed ? known + 1 : Math.max(known, row?.listed_mark === null || row === undefined ? 1 : Number(String(row.listed_mark).slice("run:".length)));
  if (!Number.isSafeInteger(made)) throw new Error(`${id} has no mark that the trial made: ${String(row?.listed_mark)}`);
  steps.set(id, made);
  named.delete(id);
  lists.engine.stepsMade(id, made);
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
  process.send!({ stored, notStored, waits, failures, ...more } satisfies WorkerReport, undefined, undefined, sent);
  [stored, notStored, waits, failures] = [0, 0, [], []];
};
const stop = new AbortController();
process.on("message", ({ ends = [], named: more = [], stop: isOver }: WorkerMessage) => {
  for (const id of ends) lists.engine.states.set(id, "closed");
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
