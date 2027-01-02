/** One process beside the others of the trial: the product's own loop that deletes ended instances, or the product's own writes for new ones. */
import { randomUUID } from "node:crypto";
import { setTimeout as pause } from "node:timers/promises";

import { OperatePostgresqlRecoveryFamily, PostgresqlOperateRecoveryCandidateSource } from "@bpmn-lean/platform-operate";
import { createPostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import type { PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { isInstanceDeleted, PostgresqlRecoveryLeaseStore, RecoveryLoop } from "@bpmn-lean/platform-recovery-runtime";

import { copySql, nameSql, nowSql } from "./rows.ts";
import type { Template } from "./rows.ts";

const dist = async (name: string) => await import(new URL(`../../../dist/${name}.js`, import.meta.url).href) as unknown;
const { InstanceDeletion } = await dist("deletion-turn") as typeof import("../../../src/deletion-turn.ts");
const { clearDeletions } = await dist("deletion-clearing") as typeof import("../../../src/deletion-clearing.ts");
const { decideDeletions } = await dist("deletion-decision") as typeof import("../../../src/deletion-decision.ts");
const { removeMessagesToNobody, removeOldNotes, removeOldSignals } = await dist("deletion-leftovers") as typeof import("../../../src/deletion-leftovers.ts");

export type Role = Readonly<{ connectionString: string; name: string; /** After how long a statement is ended, and a wait for a lock. */ limitMs: number; lockMs: number }> & (
  | Readonly<{ kind: "clear" }>
  | Readonly<{ kind: "write"; template: Template; /** The instance that the template was taken from. */ id: string; first: number; perSecond: number; /** Whether nothing of an instance is written but its start and its place in both lists. */ onlyStarts: boolean }>
);
/** A start: when it was wanted, how long after that its start was stored, which is what a person waits for, and how long each of both lists then took. */
export type Started = Readonly<{ wantedAt: number; storedMs: number; listedMs: readonly number[] }>;
/** A transaction that removed notes, from before its first statement to after its commit. */
export type Removal = Readonly<{ at: number; tookMs: number; notes: number }>;
export type Report = Readonly<{ isReady?: true; isOver?: true; wanted: number; starts: readonly Started[]; written: number; removals: readonly Removal[]; failures: readonly string[] }>;

const role = JSON.parse(process.argv[2]!) as Role;
const database = createPostgresqlRuntime({
  connectionString: role.connectionString, applicationName: role.name, maxConnections: role.kind === "clear" ? 4 : role.onlyStarts ? 80 : 16, connectionTimeoutMs: role.limitMs, idleTimeoutMs: 600_000,
  queryTimeoutMs: role.limitMs, statementTimeoutMs: role.limitMs, lockTimeoutMs: role.lockMs, idleInTransactionSessionTimeoutMs: role.limitMs,
});
const fresh = () => ({ wanted: 0, starts: [] as Started[], written: 0, removals: [] as Removal[], failures: [] as string[] });
let seen = fresh();
const send = (more: Partial<Report> = {}, sent: () => void = () => undefined) => {
  process.send!({ ...seen, ...more } satisfies Report, undefined, undefined, sent);
  seen = fresh();
};
const stop = new AbortController();
process.on("message", (message) => { if (message === "stop") stop.abort(); });
const noted = (error: unknown) => { seen.failures.push(`${String(error instanceof Error ? error.message : error)}${error instanceof Error && error.cause instanceof Error ? `: ${error.cause.message}` : ""}`.slice(0, 300)); };

async function clearOn(): Promise<void> {
  let notes: number | null = null;
  const deletion = new InstanceDeletion({
    retention: { read: async () => ({ retentionMs: 86_400_000, failure: null }) }, reportFailure: noted,
    steps: {
      clear: clearDeletions, decide: decideDeletions, removeMessages: removeMessagesToNobody, removeSignals: removeOldSignals,
      removeNotes: async (session, options) => await removeOldNotes(session, { ...options, onPicked: (keys) => { notes = keys.length; options.onPicked(keys); } }),
    },
  });
  const candidates = new PostgresqlOperateRecoveryCandidateSource(database);
  const loop = new RecoveryLoop(new PostgresqlRecoveryLeaseStore(database), {
    family: OperatePostgresqlRecoveryFamily.InstanceDeletion, workerId: Buffer.from(role.name), batchSize: 100, leaseDurationMs: 30_000, itemDeadlineMs: 10_000, retryDelayMs: 1_000,
    concurrency: 1, pollingDelayMs: 250, createLeaseToken: randomUUID,
    listCandidateKeys: async () => await candidates.listCandidateKeys(OperatePostgresqlRecoveryFamily.InstanceDeletion, 100),
    handle: async (_lease, context) => await deletion.turn({
      deadlineEpochMs: context.deadlineEpochMs, signal: context.signal,
      applyWhileOwned: async (apply) => {
        notes = null;
        const [at, from] = [Date.now(), performance.now()];
        const result = await context.applyWhileOwned(apply);
        // The callback sets it, which TypeScript does not see.
        const removed = notes as number | null;
        if (removed !== null && removed > 0) seen.removals.push({ at, tookMs: performance.now() - from, notes: removed });
        return result;
      },
    }),
    reportFailure: noted,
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
async function writeOne(runtime: PostgresqlRuntime, { has, sql, name, revisions, entries }: Plan, number: number, wantedAt: number, onlyStarts: boolean): Promise<void> {
  const own = [number, number];
  const { rows: [named] } = await runtime.query({ text: name, values: [number] });
  const id = Buffer.from(String(named!.id));
  const insert = async (names: readonly string[]) => await runtime.transaction(async (session) => {
    for (const table of names) if (has(table)) await session.query({ text: sql(table), values: own });
  });
  await insert(["confirmed_process_instances", "definition_starts_by_hand", "message_start_publications"]);
  const storedMs = Date.now() - wantedAt;
  const listedMs: number[] = [];
  for (const [list, control] of [["operate_process_instances", "operate_incident_snapshot_control"], ["work_processes", "work_snapshot_control"]] as const) {
    const from = performance.now();
    await runtime.transaction(async (session) => {
      if (await isInstanceDeleted(session, id.toString())) throw new Error("a new instance counts as deleted");
      const { rows: [row] } = await session.query({ text: `SELECT population_head FROM bpmn_platform.${control} WHERE singleton = true FOR UPDATE` });
      const ordinal = Number(row!.population_head) + 1;
      await session.query({
        text: sql(list, { population_ordinal: "$3::bigint", ...(list === "work_processes" ? {} : { ordinal: "nextval(pg_get_serial_sequence('bpmn_platform.operate_process_instances', 'ordinal'))" }) }), values: [...own, ordinal],
      });
      await session.query({ text: `UPDATE bpmn_platform.${control} SET population_head = $1 WHERE singleton = true AND population_head = $2`, values: [ordinal, ordinal - 1] });
    });
    listedMs.push(performance.now() - from);
  }
  seen.starts.push({ wantedAt, storedMs, listedMs });
  if (onlyStarts) {
    seen.written += 1;
    return;
  }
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
async function writeOn({ first, perSecond, onlyStarts }: Extract<Role, { kind: "write" }>, plan: Plan): Promise<void> {
  const began = Date.now();
  const underWay = new Set<Promise<void>>();
  for (let index = 0; !stop.signal.aborted; index += 1) {
    const wantedAt = began + index * 1_000 / perSecond;
    await pause(Math.max(0, wantedAt - Date.now()));
    seen.wanted += 1;
    const one: Promise<void> = writeOne(database, plan, first + index, wantedAt, onlyStarts).catch(noted).finally(() => { underWay.delete(one); });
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
