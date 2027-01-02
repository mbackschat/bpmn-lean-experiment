/** One process beside the others of the trial: either the product's own loop that deletes ended instances, or the product's own writes for 300 instances a minute. */
import { randomUUID } from "node:crypto";
import { setTimeout as pause } from "node:timers/promises";

import { OperatePostgresqlRecoveryFamily, PostgresqlOperateRecoveryCandidateSource } from "@bpmn-lean/platform-operate";
import { createPostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import type { PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

import { isInstanceDeleted, PostgresqlRecoveryLeaseStore, RecoveryLoop } from "@bpmn-lean/platform-recovery-runtime";

import { copySql, nameSql, nowSql } from "./rows.ts";
import type { Template } from "./rows.ts";

const dist = async (name: string) => await import(new URL(`../../../dist/${name}.js`, import.meta.url).href) as unknown;
const { clearDeletions } = await dist("deletion-clearing") as typeof import("../../../src/deletion-clearing.ts");
const { decideDeletions } = await dist("deletion-decision") as typeof import("../../../src/deletion-decision.ts");
const { InstanceDeletion } = await dist("deletion-turn") as typeof import("../../../src/deletion-turn.ts");

export type Role = Readonly<{ connectionString: string; name: string }> & (
  | Readonly<{ kind: "clear" }>
  | Readonly<{ kind: "write"; template: Template; /** The instance that the template was taken from. */ id: string; first: number; perSecond: number }>
);
/** One clearing or deciding in its transaction, after the lease was proved: when it began and ended by the clock of this computer, and in which turn of its Worker. */
export type Beat = Readonly<{ worker: string; step: "clear" | "decide"; beganAt: number; endedAt: number; turn: number; instances: number; rows: number }>;
/**
 * A step that a recovery Worker stored: when the engine's list told it, how long it waited until the Worker took it, and how long it took from then on. `waitedMs` of
 * that was waiting for a processor for sure, and `besideMs` more at most, in which this program stood ready while a statement was under way.
 */
export type StoredStep = Readonly<{ toldAt: number; storedAt: number; queuedMs: number; tookMs: number; waitedMs: number; besideMs: number; isWaitKnown: boolean }>;
export type Report = Readonly<{
  isReady?: true; isOver?: true;
  /** A Worker that ends itself in the middle of a transaction, or stops between two. */
  isInside?: number; isHalted?: Readonly<{ turn: number; at: number }>;
  beats: readonly Beat[];
  /** The written instances, how long each of both lists took to record a start, and how late a start was recorded after its moment. */
  written: number; startMs: readonly number[]; lateMs: readonly number[];
  /** How long the question took whether the instance was deleted, which each registration asks first. */
  askedMs: readonly number[];
  failures: readonly string[];
  steps: readonly StoredStep[];
  /** Readings of instances of which nothing was told in this part, and readings that were given back. */
  others: number; givenBack: number;
  /** How long each reading of a list took, and the question whether there is something to delete. */
  reads: Readonly<Record<"incidents" | "work" | "deletion", readonly number[]>>;
}>;

const role = JSON.parse(process.argv[2]!) as Role;
// The limits of the product's recovery Worker (`config.ts`).
const database = createPostgresqlRuntime({
  connectionString: role.connectionString, applicationName: role.name, maxConnections: role.kind === "clear" ? 4 : 16, connectionTimeoutMs: 5_000, idleTimeoutMs: 600_000,
  queryTimeoutMs: 5_000, statementTimeoutMs: 5_000, lockTimeoutMs: 2_000, idleInTransactionSessionTimeoutMs: 5_000,
});
const fresh = () => ({ beats: [] as Beat[], written: 0, startMs: [] as number[], lateMs: [] as number[], askedMs: [] as number[], failures: [] as string[] });
let seen = fresh();
const send = (more: Partial<Report> = {}, sent: () => void = () => undefined) => {
  process.send!({ steps: [], others: 0, givenBack: 0, reads: { incidents: [], work: [], deletion: [] }, ...seen, ...more } satisfies Report, undefined, undefined, sent);
  seen = fresh();
};
const stop = new AbortController();
let wish: unknown = null;
process.on("message", (message) => { if (message === "stop") stop.abort(); else wish = message; });
const noted = (error: unknown) => { seen.failures.push(`${String(error instanceof Error ? error.message : error)}${error instanceof Error && error.cause instanceof Error ? `: ${error.cause.message}` : ""}`.slice(0, 300)); };
async function timed<Result>(into: number[], run: () => Promise<Result>): Promise<Result> {
  const began = performance.now();
  const result = await run();
  into.push(performance.now() - began);
  return result;
}

async function clearOn(): Promise<void> {
  let turn = 0;
  const noteBeat = (step: Beat["step"], beganAt: number, instances: number, rows: number) => { seen.beats.push({ worker: role.name, step, beganAt, endedAt: Date.now(), turn, instances, rows }); };
  const deletion = new InstanceDeletion({
    retention: { read: async () => ({ retentionMs: 86_400_000, failure: null }) },
    reportFailure: noted,
    steps: {
      clear: async (session, options) => {
        const beganAt = Date.now();
        const cleared = await clearDeletions(session, options);
        if (wish === "end yourself") {
          send({ isInside: Date.now() }, () => { process.kill(process.pid, "SIGKILL"); });
          await pause(60_000);
        }
        noteBeat("clear", beganAt, cleared.cleared, cleared.rows);
        return cleared;
      },
      decide: async (session, options) => {
        const beganAt = Date.now();
        const decided = await decideDeletions(session, options);
        noteBeat("decide", beganAt, decided.deleted, 0);
        return decided;
      },
    },
    pause: async (ms, signal) => {
      if (wish === "halt") {
        wish = null;
        await new Promise<void>((resolve) => { send({ isHalted: { turn, at: Date.now() } }, resolve); });
        process.kill(process.pid, "SIGSTOP");
      }
      await pause(ms, undefined, { signal });
    },
  });
  const candidates = new PostgresqlOperateRecoveryCandidateSource(database);
  const loop = new RecoveryLoop(new PostgresqlRecoveryLeaseStore(database), {
    family: OperatePostgresqlRecoveryFamily.InstanceDeletion, workerId: Buffer.from(role.name), batchSize: 100, leaseDurationMs: 30_000, itemDeadlineMs: 10_000, retryDelayMs: 1_000,
    concurrency: 1, pollingDelayMs: 250, createLeaseToken: randomUUID,
    listCandidateKeys: async () => await candidates.listCandidateKeys(OperatePostgresqlRecoveryFamily.InstanceDeletion, 100),
    handle: async (_lease, context) => { turn += 1; return await deletion.turn(context); }, reportFailure: noted,
  });
  await loop.runUntilAborted(stop.signal, async () => undefined);
}

/** The tables that get rows with each step, in the order of their foreign keys. */
const byRevision = ["operate_execution_publication_batches", "operate_execution_publication_records", "operate_flow_node_occurrence_batches", "operate_flow_node_occurrences"];

/** What every instance is written from. `name` is the statement for its own name. */
type Plan = Readonly<{ name: string; has: (name: string) => boolean; sql: (name: string, own?: Readonly<Record<string, string>>, isOnePhase?: boolean) => string; revisions: readonly number[]; entries: Readonly<Record<string, readonly number[]>> }>;

async function planOf(template: Template, id: string): Promise<Plan> {
  const phases = async (name: string) => (await database.query({ text: `SELECT DISTINCT trial_phase::int AS phase FROM bpmn_trial.${name} ORDER BY phase` })).rows.map(({ phase }) => Number(phase));
  const made = new Map<string, string>();
  return {
    name: nameSql(template, id),
    has: (name) => template.tables.some((each) => each.name === name),
    sql: (name, own = {}, isOnePhase = false) => {
      const text = made.get(name) ?? copySql(template, name, own, isOnePhase);
      made.set(name, text);
      return text;
    },
    revisions: [...new Set((await Promise.all(byRevision.map(phases))).flat())].toSorted((a, b) => a - b),
    entries: { work_audit_outbox: await phases("work_audit_outbox"), operate_incident_action_audit_outbox: await phases("operate_incident_action_audit_outbox") },
  };
}

/** Writes the instance `number` in the transactions in which the product writes one. */
async function writeOne(runtime: PostgresqlRuntime, { has, sql, name, revisions, entries }: Plan, number: number, wantedAt: number): Promise<void> {
  const own = [number, number];
  const { rows: [named] } = await runtime.query({ text: name, values: [number] });
  const id = Buffer.from(String(named!.id));
  const insert = async (names: readonly string[]) => await runtime.transaction(async (session) => {
    for (const table of names) if (has(table)) await session.query({ text: sql(table), values: own });
  });
  await insert(["confirmed_process_instances", "definition_starts_by_hand", "message_start_publications"]);
  for (const [list, control] of [["operate_process_instances", "operate_incident_snapshot_control"], ["work_processes", "work_snapshot_control"]] as const) {
    await timed(seen.startMs, async () => await runtime.transaction(async (session) => {
      if (await timed(seen.askedMs, async () => await isInstanceDeleted(session, id.toString()))) throw new Error("a new instance counts as deleted");
      const { rows: [row] } = await session.query({ text: `SELECT population_head FROM bpmn_platform.${control} WHERE singleton = true FOR UPDATE` });
      const ordinal = Number(row!.population_head) + 1;
      await session.query({
        text: sql(list, { population_ordinal: "$3::bigint", ...(list === "work_processes" ? {} : { ordinal: "nextval(pg_get_serial_sequence('bpmn_platform.operate_process_instances', 'ordinal'))" }) }), values: [...own, ordinal],
      });
      await session.query({ text: `UPDATE bpmn_platform.${control} SET population_head = $1 WHERE singleton = true AND population_head = $2`, values: [ordinal, ordinal - 1] });
    }));
  }
  seen.lateMs.push(Date.now() - wantedAt);
  await insert(["operate_execution_publications", "operate_flow_node_occurrence_publications", "operate_business_keys"]);
  for (const revision of revisions) {
    await runtime.transaction(async (session) => {
      for (const table of byRevision) if (has(table)) await session.query({ text: sql(table, {}, true), values: [...own, revision] });
      for (const table of ["operate_execution_publications", "operate_flow_node_occurrence_publications"]) {
        await session.query({ text: `UPDATE bpmn_platform.${table} SET head_revision = head_revision WHERE process_instance_id = $1`, values: [id] });
      }
    });
  }
  await insert(["work_claims", "work_actions", "work_completions", "operate_incident_actions", "operate_step_contributions"]);
  for (const [outbox, head, sink, sinkHead] of [
    ["work_audit_outbox", "work_audit_source_head", "audit_work_events", "audit_work_sink_head"],
    ["operate_incident_action_audit_outbox", "operate_incident_action_audit_source_head", "audit_incident_events", "audit_incident_sink_head"],
  ] as const) {
    for (const phase of entries[outbox]!) {
      const ordinal = await runtime.transaction(async (session) => {
        const { rows: [row] } = await session.query({ text: `UPDATE bpmn_platform.${head} SET head = head + 1 RETURNING head` });
        await session.query({ text: sql(outbox, { ordinal: "$4::bigint", delivered: "false" }, true), values: [...own, phase, Number(row!.head)] });
        return Number(row!.head);
      });
      await runtime.transaction(async (session) => {
        await session.query({ text: `UPDATE bpmn_platform.${sinkHead} SET head = GREATEST(head, $1::bigint)`, values: [ordinal] });
        await session.query({ text: sql(sink, { ordinal: "$4::bigint" }, true), values: [...own, phase, ordinal] });
        await session.query({ text: `UPDATE bpmn_platform.${outbox} SET delivered = true WHERE ordinal = $1`, values: [ordinal] });
      });
    }
  }
  await runtime.transaction(async (session) => {
    await session.query({ text: `UPDATE bpmn_platform.operate_process_instances SET counted = true, ended_at_epoch_ms = ${nowSql} WHERE process_instance_id = $1`, values: [id] });
    await session.query({ text: "UPDATE bpmn_platform.work_processes SET observation = 'closed' WHERE process_instance_id = $1", values: [id] });
  });
  seen.written += 1;
}

/** Begins an instance at its moment, however long those before it still take, as people and programs do. */
async function writeOn({ first, perSecond }: Extract<Role, { kind: "write" }>, plan: Plan): Promise<void> {
  const began = Date.now();
  const underWay = new Set<Promise<void>>();
  for (let index = 0; !stop.signal.aborted; index += 1) {
    const wantedAt = began + index * 1_000 / perSecond;
    await pause(Math.max(0, wantedAt - Date.now()));
    const one: Promise<void> = writeOne(database, plan, first + index, wantedAt).catch(noted).finally(() => { underWay.delete(one); });
    underWay.add(one);
  }
  await Promise.all(underWay);
}

const plan = role.kind === "write" ? await planOf(role.template, role.id) : null;
await database.query({ text: "SELECT 1" });
send({ isReady: true });
const telling = setInterval(() => { send(); }, 1_000);
await (role.kind === "clear" ? clearOn() : writeOn(role, plan!));
clearInterval(telling);
await database.close();
await new Promise<void>((resolve) => { send({ isOver: true }, resolve); });
process.exit(0);
