/**
 * The programs of the trial that read, each a process of its own: a recovery Worker with the loop, the shares, the leases and the readings of the product over an engine
 * stand-in that answers after 60 ms, and a server that reads both lists. Of each step the Worker tells how long it waited in the queue, how long it took from then on
 * until it was stored, and how much of that was waiting for a processor.
 */
import { AsyncLocalStorage } from "node:async_hooks";
import { randomUUID } from "node:crypto";
import { setTimeout as pause } from "node:timers/promises";

import { OperatePostgresqlRecoveryFamily } from "@bpmn-lean/platform-operate";
import { createPostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import type { PostgresqlQuery, PostgresqlRow, PostgresqlRuntime, PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";
import { LeaseMutationResult, PostgresqlRecoveryLeaseStore, RecoveryLoop } from "@bpmn-lean/platform-recovery-runtime";
import type { RecoveryHandlerContext, RecoveryHandlerOutcome, RecoveryLease } from "@bpmn-lean/platform-recovery-runtime";

import { openLists, readingFamily } from "../../support/open-lists.ts";
import type { Report, StoredStep } from "./delete-ended.role.ts";
import { inContainers, waitedOf } from "./processors.ts";

/** `since`: a step that was told earlier belongs to the part before, and only the turn is counted with it. */
export type ReadingRole = Readonly<{ connectionString: string; name: string }> & (Readonly<{ kind: "read"; since: number }> | Readonly<{ kind: "lists" }>);

const role = JSON.parse(process.argv[2]!) as ReadingRole;
const engineAnswersAfterMs = 60;
// The limits of the product's recovery Worker (`config.ts`). One Worker has as many connections as there, but shared out, so that each reading has its own.
const connect = (applicationName: string, maxConnections: number): PostgresqlRuntime => createPostgresqlRuntime({
  connectionString: role.connectionString, applicationName, maxConnections, connectionTimeoutMs: 5_000, idleTimeoutMs: 600_000,
  queryTimeoutMs: 5_000, statementTimeoutMs: 5_000, lockTimeoutMs: 2_000, idleInTransactionSessionTimeoutMs: 5_000,
});

const fresh = () => ({ failures: [] as string[], steps: [] as StoredStep[], others: 0, givenBack: 0, reads: { incidents: [] as number[], work: [] as number[], deletion: [] as number[] } });
let seen = fresh();
const send = (more: Partial<Report> = {}, sent: () => void = () => undefined) => {
  process.send!({ beats: [], written: 0, startMs: [], lateMs: [], askedMs: [], ...seen, ...more } satisfies Report, undefined, undefined, sent);
  seen = fresh();
};
const stop = new AbortController();
process.on("message", (message) => { if (message === "stop") stop.abort(); });
const noted = (error: unknown) => { seen.failures.push(`${String(error instanceof Error ? error.message : error)}${error instanceof Error && error.cause instanceof Error ? `: ${error.cause.message}` : ""}`.slice(0, 300)); };

// ---- How long a reading waited for a processor

/** A connection of its own for one reading at a time, so that what PostgreSQL's process for it had and waited for is of this reading alone. */
type Place = { readonly name: string; readonly runtime: PostgresqlRuntime; backends: readonly number[]; left: number };
type Attempt = {
  readonly place: Place; readonly toldAt: number | null; readonly queuedMs: number; readonly beganAt: number;
  /** What PostgreSQL's process waited, and this program between two statements of the reading: all of it was time of the reading. */
  waitedMs: number;
  /** What this program waited while a statement or the engine was under way: at most so much of it was time of the reading. */
  besideMs: number;
  ownAt: number;
};
const inAttempt = new AsyncLocalStorage<Attempt>();
/** What this program's first thread stood ready for a processor and got none, in which everything of it runs. */
const ownWait = (): number => waitedOf("self")?.waitedMs ?? 0;
const hadAndWaited = (pids: readonly number[]) => pids.reduce((all, pid) => {
  const { ranMs, waitedMs } = waitedOf(pid) ?? { ranMs: 0, waitedMs: 0 };
  return { ranMs: all.ranMs + ranMs, waitedMs: all.waitedMs + waitedMs };
}, { ranMs: 0, waitedMs: 0 });

/** Begins a time in which the reading waits for somebody else, `plannedMs` of it on purpose, and returns what ends it. */
function beginWaiting(plannedMs = 0): () => void {
  const attempt = inAttempt.getStore();
  if (attempt === undefined) return () => undefined;
  const { backends } = attempt.place;
  const [from, own, before] = [performance.now(), ownWait(), hadAndWaited(backends)];
  attempt.waitedMs += Math.max(0, own - attempt.ownAt);
  return () => {
    const [ms, after] = [performance.now() - from, hadAndWaited(backends)];
    attempt.ownAt = ownWait();
    // A process that has ended since has nothing any more.
    const [ran, waited] = [Math.max(0, after.ranMs - before.ranMs), Math.max(0, after.waitedMs - before.waitedMs)];
    attempt.waitedMs += waited;
    attempt.besideMs += Math.min(Math.max(0, attempt.ownAt - own), Math.max(0, ms - plannedMs - ran - waited));
  };
}
const measured = (session: PostgresqlSession): PostgresqlSession => ({
  query: async <Row extends PostgresqlRow = PostgresqlRow>(query: PostgresqlQuery) => {
    const end = beginWaiting();
    try { return await session.query<Row>(query); } finally { end(); }
  },
});
/** Measures the statements of `run` and what stands before the first and after the last one, which are `BEGIN` and `COMMIT`. */
async function around<Result>(open: (run: (session: PostgresqlSession) => Promise<Result>) => Promise<Result>, run: (session: PostgresqlSession) => Promise<Result>): Promise<Result> {
  let end = beginWaiting();
  try {
    return await open(async (session) => {
      end();
      try { return await run(measured(session)); } finally { end = beginWaiting(); }
    });
  } finally { end(); }
}

/** For claims and lists, and for a reading the connection of its place. */
const common = connect(role.name, 4);
const own = (): PostgresqlRuntime => inAttempt.getStore()?.place.runtime ?? common;
const database: PostgresqlRuntime = {
  query: async (query) => await measured(own()).query(query),
  transaction: async (run) => await around(async (each) => await own().transaction(each), run),
  withDedicatedSession: async (run) => await around(async (each) => await own().withDedicatedSession(each), run),
  databaseClockEpochMs: async () => await own().databaseClockEpochMs(),
  close: async () => { await common.close(); },
};
const p = openLists(database, () => performance.now());

// ---- The recovery Worker

const places: Place[] = [];
const free: Place[] = [];
const attempts = new Map<string, Attempt>();

async function takePlace(): Promise<Place> {
  let place = free.pop();
  if (place === undefined) {
    const name = `${role.name}-p${String(places.length + 1)}`;
    place = { name, runtime: connect(name, 2), backends: [], left: 0 };
    places.push(place);
  }
  if (place.left <= 0) {
    const { rows } = await place.runtime.query({ text: "SELECT pid FROM pg_stat_activity WHERE application_name = $1", values: [place.name] });
    const here = inContainers("postgres");
    place.backends = rows.flatMap(({ pid }) => here.get(Number(pid)) ?? []);
    place.left = 200;
  }
  place.left -= 1;
  return place;
}

class MeasuringStore extends PostgresqlRecoveryLeaseStore {
  override async complete(...[lease, apply]: Parameters<PostgresqlRecoveryLeaseStore["complete"]>) {
    return await this.#inPlace(lease.leaseToken, async () => await super.complete(lease, apply), (attempt, result) => {
      if (result !== LeaseMutationResult.Applied) return;
      const { toldAt, queuedMs, beganAt, waitedMs, besideMs, ownAt, place } = attempt;
      if (toldAt === null || role.kind !== "read" || toldAt < role.since) { seen.others += 1; return; }
      const isWaitKnown = place.backends.length > 0 && waitedOf("self") !== null;
      seen.steps.push({ toldAt, storedAt: Date.now(), queuedMs, tookMs: performance.now() - beganAt, waitedMs: waitedMs + Math.max(0, ownWait() - ownAt), besideMs, isWaitKnown });
    });
  }

  override async retry(...[lease, input]: Parameters<PostgresqlRecoveryLeaseStore["retry"]>) {
    seen.givenBack += 1;
    return await this.#inPlace(lease.leaseToken, async () => await super.retry(lease, input), () => undefined);
  }

  async #inPlace<Result>(leaseToken: string, run: () => Promise<Result>, done: (attempt: Attempt, result: Result) => void): Promise<Result> {
    const attempt = attempts.get(leaseToken);
    if (attempt === undefined) return await run();
    attempts.delete(leaseToken);
    try {
      const result = await inAttempt.run(attempt, run);
      done(attempt, result);
      return result;
    } finally { free.push(attempt.place); }
  }
}

async function handle(lease: RecoveryLease, context: RecoveryHandlerContext): Promise<RecoveryHandlerOutcome> {
  const takenAt = Date.now();
  const id = Buffer.from(lease.itemKey).toString();
  const { rows: [row] } = await common.query({
    text: `SELECT listed_mark, listed_at_epoch_ms, due_at_epoch_ms IS NOT NULL AS is_due,
        (SELECT head_revision FROM bpmn_platform.operate_execution_publications WHERE process_instance_id = $1) AS head
      FROM bpmn_platform.instance_readings WHERE process_instance_id = $1`,
    values: [Buffer.from(lease.itemKey)],
  });
  // The engine has just the step that its list showed, and never fewer than somebody read before, or the reading would contradict what is stored.
  const known = Math.max(1, Number(row?.head ?? 1));
  const made = row === undefined || row.listed_mark === null ? known : Math.max(known, Number(String(row.listed_mark).slice("run:".length)));
  if (!Number.isSafeInteger(made)) throw new Error(`${id} has no mark that the trial made: ${String(row?.listed_mark)}`);
  p.engine.stepsMade(id, made);
  const toldAt = row?.is_due === true && row.listed_at_epoch_ms !== null ? Number(row.listed_at_epoch_ms) : null;
  const place = await takePlace();
  // What the trial itself asked until here is neither waiting nor working.
  const attempt: Attempt = { place, toldAt, queuedMs: toldAt === null ? 0 : takenAt - toldAt, beganAt: performance.now(), waitedMs: 0, besideMs: 0, ownAt: ownWait() };
  attempts.set(lease.leaseToken, attempt);
  return await inAttempt.run(attempt, async () => await p.reading.handle(lease, context));
}

async function readOn(): Promise<void> {
  p.engine.answersIn = async () => {
    const end = beginWaiting(engineAnswersAfterMs);
    await pause(engineAnswersAfterMs);
    end();
  };
  const loop = new RecoveryLoop(new MeasuringStore(database), {
    family: readingFamily, workerId: Buffer.from(role.name), batchSize: 100, concurrency: 4, leaseDurationMs: 30_000, itemDeadlineMs: 10_000, retryDelayMs: 1_000, pollingDelayMs: 250,
    createLeaseToken: randomUUID, handlesLeftBehind: true, shares: p.reading.shares({ places: 4, questionsAtMost: 80 }), handle, reportFailure: noted,
  });
  await loop.runUntilAborted(stop.signal, async () => undefined);
  for (const failure of p.reported) noted(failure);
  for (const { runtime } of places) await runtime.close();
}

// ---- The server of the lists

async function serveLists(): Promise<void> {
  const asking = async (questions: Readonly<Partial<Record<keyof typeof seen.reads, () => Promise<unknown>>>>, everyMs: number) => {
    while (!stop.signal.aborted) {
      for (const [name, ask] of Object.entries(questions)) {
        const from = performance.now();
        try {
          await ask();
          seen.reads[name as keyof typeof seen.reads].push(performance.now() - from);
        } catch (error: unknown) { noted(error); }
      }
      await pause(everyMs, undefined, { signal: stop.signal }).catch(() => undefined);
    }
  };
  await Promise.all([
    asking(Object.fromEntries(p.lists({ sharedForMs: 1 }).map((list) => [list.name, async () => {
      const { lost } = await list.read();
      if (lost !== 0) throw new Error(`the list ${list.name} says that ${String(lost)} records are lost`);
    }])), 2_000),
    asking({ deletion: async () => await p.candidates.listCandidateKeys(OperatePostgresqlRecoveryFamily.InstanceDeletion, 100) }, 1_000),
  ]);
}

await common.query({ text: "SELECT 1" });
send({ isReady: true });
const telling = setInterval(() => { send(); }, 1_000);
await (role.kind === "read" ? readOn() : serveLists());
clearInterval(telling);
await common.close();
await new Promise<void>((resolve) => { send({ isOver: true }, resolve); });
process.exit(0);
