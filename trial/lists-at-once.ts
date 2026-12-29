/**
 * Trial, never to land. The shipped evaluation distribution (engine Worker, server, recovery Worker, PostgreSQL, Temporal on one machine)
 * holds 500 and then 980 open instances, 20 of them with about 1,000 Events; each has one task that a person can take. The ceiling of
 * the lists is 1,000 here, so the few instances that have just ended and are not yet read as ended fit beside the 980. Beside the
 * families that read the histories, a person's requests go on all the time: both lists, the page of an instance at random, a claim with its
 * completion, and a start. In the middle the engine's Worker is restarted.
 *
 * Expected, written before the run (29 December 2026; derived from the two trials of the engine alone and the platform's cost of the day
 * before; the histories' families were never measured beside the lists):
 * - `four`, 500 quiet: a round of each list 5 to 8 s, the oldest line at most 11 to 16 s, both lists always there.
 * - `four`, 980 quiet: a round 11 to 14 s, the oldest line at most 22 to 28 s, both lists always there, but with little to spare.
 * - `four`, after the restart: at 500 the oldest line stays under 30 s; at 980 it reaches 30 to 40 s, so the lists are missing for up to
 *   10 s. If they are never missing at 980, the derived share of the histories' families was too high.
 * - `before`: at 500 a round 12 to 17 s and the lists missing now and then; at 980 a round 25 to 35 s and the lists missing half of the time or more.
 * - The page of an instance: at 500 always there, at most 10 to 20 s old. At 980 a round of the histories' families takes 20 to 40 s, so
 *   10 to 40 of 100 requests find no page. `four` makes this worse than `before`, since the lists then take more of the engine's one thread.
 * - A start: median 30 to 80 ms with the rounds, 10 to 25 ms less without the recovery Worker. A claim with its completion: 100 to 400 ms.
 * - The list of tasks at 980: about 690 KB, answered in 0.1 to 0.2 s.
 * - Memory: the engine Worker 1.2 to 1.6 GB at 980, each of the others below 400 MB. No more than 12 of the recovery Worker's 16
 *   connections busy at once.
 * - The recovery Worker stops within 10 s although a round is under way.
 */
import { execFile } from "node:child_process";
import { createHash, randomUUID } from "node:crypto";
import { readFile } from "node:fs/promises";
import { availableParallelism, totalmem } from "node:os";
import { setTimeout as pause } from "node:timers/promises";
import { promisify } from "node:util";

const pace = process.argv[2] ?? "four";
const origin = "http://127.0.0.1:3000";
const sizes = [500, 980];
const longOnes = 20;
const quietMs = 150_000;
const restartedMs = 150_000;
const requestLimitMs = 30_000;
const beganMs = performance.now();
/** After this no phase begins, so that the tables are printed before the job is cut off. */
const lastPhaseMs = 30 * 60_000;

const execute = promisify(execFile);
const docker = async (...args: string[]) => (await execute("docker", args, { maxBuffer: 64 * 1_024 * 1_024, timeout: 180_000 })).stdout;
const told = (label: string, value: unknown = "") => { console.log(`${((performance.now() - beganMs) / 1_000).toFixed(1)} s ${label} ${typeof value === "string" ? value : JSON.stringify(value)}`); };
const at = (values: readonly number[], share: number): number => {
  const sorted = values.toSorted((left, right) => left - right);
  return sorted[Math.min(sorted.length - 1, Math.floor(sorted.length * share))] ?? Number.NaN;
};
const seconds = (ms: number) => Number.isFinite(ms) ? (ms / 1_000).toFixed(1) : "-";
const whole = (value: number) => Number.isFinite(value) ? String(Math.round(value)) : "-";

// ---- requests

type Answer = Readonly<{ status: number; ms: number; bytes: number; ageMs: number | null; body: any }>;
async function request(method: string, path: string, body?: Uint8Array | object, type = "application/json"): Promise<Answer> {
  const from = performance.now();
  const response = await fetch(new URL(path, origin), {
    method, signal: AbortSignal.timeout(requestLimitMs),
    headers: { accept: "application/json", ...(body === undefined ? {} : { "content-type": type }) },
    ...(body === undefined ? {} : { body: body instanceof Uint8Array ? body as never : JSON.stringify(body) }),
  });
  const text = await response.text();
  const observedAfter = response.headers.get("Bpmn-Projection-Observed-After-Epoch-Ms");
  let parsed: unknown = null;
  try { parsed = JSON.parse(text); } catch { /* an answer without JSON has its status */ }
  return { status: response.status, ms: performance.now() - from, bytes: Buffer.byteLength(text), ageMs: observedAfter === null ? null : Date.now() - Number(observedAfter), body: parsed };
}

async function deploy(file: string): Promise<Readonly<{ processId: string; version: number }>> {
  const answer = await request("POST", `/api/v1/definitions?sourceId=${file}.bpmn&semanticProfile=cibseven-2.2.0`,
    new Uint8Array(await readFile(new URL(`./${file}.bpmn`, import.meta.url))), "application/bpmn+xml");
  if (answer.status !== 201 || answer.body?.status !== "deployed") throw new Error(`${file} not deployed: ${String(answer.status)} ${JSON.stringify(answer.body).slice(0, 500)}`);
  return answer.body.definition;
}

type Model = Awaited<ReturnType<typeof deploy>>;
async function start({ processId, version }: Model, initialVariables: readonly object[]): Promise<Readonly<{ id: string; ms: number }>> {
  const answer = await request("PUT", `/api/v1/definitions/${processId}/versions/${String(version)}/starts/${randomUUID()}`, { initialVariables });
  const id = answer.body?.instance?.processInstanceId;
  if (answer.status !== 201 || typeof id !== "string") throw new Error(`${processId} not started: ${String(answer.status)} ${JSON.stringify(answer.body).slice(0, 300)}`);
  return { id, ms: answer.ms };
}

// ---- one phase and what it saw

interface Seen {
  answered: number; refused: number; readonly codes: Record<string, number>; readonly ages: number[]; readonly times: number[]; bytes: number; entries: number;
  /** How many answers said that some instance could not be read. */
  withUnread: number;
}
const seen = (): Seen => ({ answered: 0, refused: 0, codes: {}, ages: [], times: [], bytes: 0, entries: 0, withUnread: 0 });
function note(into: Seen, answer: Answer | null): void {
  if (answer?.status !== 200) {
    into.refused += 1;
    const code = answer === null ? "no answer" : `${String(answer.status)} ${JSON.stringify(answer.body).slice(0, 80)}`;
    into.codes[code] = (into.codes[code] ?? 0) + 1;
    return;
  }
  into.answered += 1;
  into.times.push(answer.ms);
  if (answer.ageMs !== null) into.ages.push(answer.ageMs);
  into.bytes = Math.max(into.bytes, answer.bytes);
  into.entries = Math.max(into.entries, (answer.body.tasks ?? answer.body.incidents ?? []).length);
  if (answer.body.unread !== undefined) into.withUnread += 1;
}
interface Phase {
  readonly name: string; readonly tasks: Seen; readonly incidents: Seen; readonly page: Seen; readonly longPage: Seen;
  readonly starts: number[]; readonly claims: number[]; readonly completions: number[]; readonly failed: Record<string, number>;
  /** Rounds that ended in the phase, by list: how long from the first reading to the last. */
  readonly rounds: { readonly tasks: Map<string, number>; readonly incidents: Map<string, number> };
  /** By sample: open instances whose page is older than 30 s or was never read, and the oldest one. */
  readonly tooOld: number[]; readonly oldestPage: number[];
  readonly memory: Map<string, number[]>; readonly processor: Map<string, number[]>; readonly busy: Map<string, number[]>;
}
const phases: Phase[] = [];
const leftOut: string[] = [];

const waiting: string[] = [];
const long: string[] = [];
const pick = <T>(items: readonly T[]): T | undefined => items[Math.floor(Math.random() * items.length)];
let taskList: any[] = [];
/** Tasks a person has already taken, which the list may still show. */
const taken = new Set<string>();

const psql = async (sql: string) => (await docker("compose", "exec", "-T", "postgresql", "psql", "-U", "bpmn_admin", "-d", "bpmn_platform", "-AtF", "\t", "-c", sql)).trimEnd().split("\n").filter((line) => line !== "").map((line) => line.split("\t"));
const roundsSql = ["work", "operate_incident"].map((list) => `SELECT '${list}', generation, round(extract(epoch FROM completed_at - observed_after_at) * 1000),
  round(extract(epoch FROM completed_at) * 1000) FROM bpmn_platform.${list}_snapshot_generations WHERE state = 'completed' AND observed_after_at IS NOT NULL`).join(" UNION ALL ");
const pagesSql = `SELECT count(*), count(*) FILTER (WHERE age IS NULL OR age > 30000), round(max(age)) FROM (
  SELECT extract(epoch FROM clock_timestamp()) * 1000
    - CASE WHEN e.last_complete_observed_at_epoch_ms IS NOT NULL AND o.last_complete_observed_at_epoch_ms IS NOT NULL
      THEN least(e.last_complete_observed_at_epoch_ms, o.last_complete_observed_at_epoch_ms) END AS age
  FROM bpmn_platform.operate_process_instances AS p
  LEFT JOIN bpmn_platform.operate_execution_publications AS e ON e.process_instance_id = p.process_instance_id
  LEFT JOIN bpmn_platform.operate_flow_node_occurrence_publications AS o ON o.process_instance_id = p.process_instance_id
  WHERE p.observation <> 'closed') AS pages`;
const connectionsSql = "SELECT split_part(application_name, ':', 1), count(*) FILTER (WHERE state <> 'idle') FROM pg_stat_activity WHERE application_name LIKE 'bpmn-platform%' GROUP BY 1";

const push = (map: Map<string, number[]>, key: string, value: number) => { map.set(key, [...map.get(key) ?? [], value]); };
const megabytes = (text: string) => { const [, value, unit] = /^([\d.]+)([KMG]?)i?B$/u.exec(text) ?? []; return Number(value) * ({ K: 1 / 1_024, M: 1, G: 1_024 }[unit ?? ""] ?? 0); };

async function phase(name: string, ms: number, during?: () => Promise<void>): Promise<void> {
  if (performance.now() - beganMs > lastPhaseMs) { leftOut.push(`${name}: no time left`); return; }
  told("phase", name);
  const now: Phase = { name, tasks: seen(), incidents: seen(), page: seen(), longPage: seen(), starts: [], claims: [], completions: [], failed: {},
    rounds: { tasks: new Map(), incidents: new Map() }, tooOld: [], oldestPage: [], memory: new Map(), processor: new Map(), busy: new Map() };
  phases.push(now);
  const fromEpochMs = Date.now();
  const until = performance.now() + ms;
  const count = (what: string) => { now.failed[what] = (now.failed[what] ?? 0) + 1; };
  const failed = (what: string, { status, body }: Answer) => { count(`${what} ${String(status)} ${JSON.stringify(body).slice(0, 120)}`); };
  const every = async (delayMs: number, work: () => Promise<void>) => {
    while (performance.now() < until) {
      const next = performance.now() + delayMs;
      await work().catch((error: unknown) => { count(`a sampler: ${String(error).slice(0, 160)}`); });
      await pause(Math.max(0, next - performance.now()));
    }
  };
  const get = async (path: string) => await request("GET", path).catch(() => null);
  const pageOf = async (id: string) => await get(`/api/v1/process-instances/${encodeURIComponent(id)}/execution?afterRevision=0`);
  await Promise.all([
    during?.().catch((error: unknown) => { leftOut.push(`${name}: ${String(error)}`); }),
    every(2_000, async () => {
      const [tasks, incidents] = await Promise.all([get("/api/v1/work-tasks"), get("/api/v1/incidents")]);
      note(now.tasks, tasks);
      note(now.incidents, incidents);
      if (tasks?.status === 200) taskList = tasks.body.tasks;
    }),
    every(400, async () => { note(now.page, await pageOf(pick(waiting)!)); }),
    every(3_000, async () => { note(now.longPage, await pageOf(pick(long)!)); }),
    every(2_500, async () => { now.starts.push((await start(models.short, [])).ms); }),
    every(1_500, async () => {
      const entry = pick(taskList.filter(({ claim, task: { id } }) => claim === null && !taken.has(JSON.stringify(id)) && !long.includes(id.processInstanceId)));
      if (entry === undefined) { count("no free task in the last list"); return; }
      const { id } = entry.task;
      taken.add(JSON.stringify(id));
      const claimed = await request("PUT", `/api/v1/work-tasks/${encodeURIComponent(id.processInstanceId)}/${encodeURIComponent(id.elementId)}/${String(id.activation)}/claim`, { actionId: randomUUID(), expectedGeneration: entry.claimGeneration });
      if (claimed.status !== 200 && claimed.status !== 201) { failed("claim", claimed); return; }
      now.claims.push(claimed.ms);
      const from = performance.now();
      const path = `/api/v1/work-task-completions/${randomUUID()}`;
      for (;;) {
        const done = await request("PUT", path, { taskId: id, expectedClaimGeneration: claimed.body.claim.generation, submittedValues: [] });
        if (done.body?.state === "committed") { now.completions.push(performance.now() - from); return; }
        if ((done.status !== 200 && done.status !== 202) || done.body?.state === "rejected" || performance.now() - from > 20_000) { failed("completion", done); return; }
        await pause(50);
      }
    }),
    every(3_000, async () => {
      for (const [list, generation, tookMs, completedMs] of await psql(roundsSql)) {
        if (Number(completedMs) >= fromEpochMs) now.rounds[list === "work" ? "tasks" : "incidents"].set(generation!, Number(tookMs));
      }
      const [[, late, oldest] = []] = await psql(pagesSql);
      now.tooOld.push(Number(late));
      now.oldestPage.push(Number(oldest));
    }),
    every(700, async () => { for (const [application, busy] of await psql(connectionsSql)) push(now.busy, application!, Number(busy)); }),
    every(8_000, async () => {
      for (const line of (await docker("stats", "--no-stream", "--format", "{{.Name}}\t{{.MemUsage}}\t{{.CPUPerc}}")).trimEnd().split("\n")) {
        const [container, usage, processor] = line.split("\t");
        const service = container!.replace(/^bpmn-lean-evaluation-/u, "").replace(/-1$/u, "");
        push(now.memory, service, megabytes(usage!.split(" / ")[0]!));
        push(now.processor, service, Number(processor!.replace("%", "")));
      }
    }),
  ]);
  told("codes", { tasks: now.tasks.codes, incidents: now.incidents.codes, page: now.page.codes, longPage: now.longPage.codes, failed: now.failed });
  told("rounds in ms", { tasks: [...now.rounds.tasks.values()], incidents: [...now.rounds.incidents.values()], pagesTooOld: now.tooOld });
}

// ---- the run

told("machine", { pace, cores: availableParallelism(), memoryGb: Math.round(totalmem() / 2 ** 30) });
const models = { waiting: await deploy("waiting"), long: await deploy("long"), short: await deploy("short") };

async function startMany(count: number, model: Model, variables: readonly object[], into: string[]): Promise<void> {
  const from = performance.now();
  let left = count;
  await Promise.all(Array.from({ length: 8 }, async () => {
    while (left > 0) {
      left -= 1;
      into.push((await start(model, variables)).id);
    }
  }));
  told(`${String(count)} instances of ${model.processId} started in s`, seconds(performance.now() - from));
}
async function until(label: string, limitMs: number, holds: () => Promise<boolean>): Promise<void> {
  const from = performance.now();
  while (!await holds().catch(() => false)) {
    if (performance.now() - from > limitMs) { leftOut.push(`${label}: not within ${seconds(limitMs)} s`); return; }
    await pause(1_000);
  }
  told(`${label} after s`, seconds(performance.now() - from));
}
/** The number of Events in the history of an instance's Workflow. */
async function eventsOf(id: string): Promise<number> {
  const workflow = `bpmn-process-sha256:${createHash("sha256").update(JSON.stringify(["semanticProcessInstance", "bpmn-semantic", id])).digest("hex")}`;
  const described = JSON.parse(await docker("compose", "exec", "-T", "temporal", "temporal", "workflow", "describe", "--address", "127.0.0.1:7233", "--namespace", "bpmn-evaluation", "--workflow-id", workflow, "-o", "json"));
  return Number(described.workflowExecutionInfo?.historyLength);
}

await startMany(longOnes, models.long, [{ name: "n", value: { kind: "integer", value: 0 } }], long);
for (const size of sizes) {
  await startMany(size - longOnes - waiting.length, models.waiting, [{ name: "again", value: { kind: "boolean", value: true } }], waiting);
  await until(`the list of tasks holds all ${String(size)}`, 180_000, async () => {
    const { status, body } = await request("GET", "/api/v1/work-tasks");
    return status === 200 && body.tasks.length >= size && body.unread === undefined;
  });
  if (size === sizes[0]) told("Events of three long histories", await Promise.all(long.slice(0, 3).map(eventsOf)).catch(String));
  // The round this list came from began while instances were still being started.
  await pause(20_000);
  await phase(`${String(size)} quiet`, quietMs);
  await phase(`${String(size)} after a restart`, restartedMs, async () => {
    const from = performance.now();
    await docker("compose", "restart", "bpmn-worker");
    while ((await docker("compose", "ps", "--format", "{{.Health}}", "bpmn-worker")).trim() !== "healthy") await pause(500);
    told("the engine's Worker was back after s", seconds(performance.now() - from));
  });
}

// How long the recovery Worker takes to stop in the middle of a round, and a start without any round.
const stopping = performance.now();
await docker("compose", "stop", "--timeout", "60", "platform-recovery-worker").catch((error: unknown) => { leftOut.push(`stop: ${String(error)}`); });
const stoppedAfter = seconds(performance.now() - stopping);
const alone: number[] = [];
for (let count = 0; count < 40; count += 1) {
  alone.push((await start(models.short, [])).ms);
  await pause(250);
}

// ---- the tables

const pair = (values: readonly number[], share: number) => `${whole(at(values, 0.5))}, ${whole(at(values, share))}`;
console.log(`\n## ${pace}: is it there, and how old\n`);
console.log("| Phase | What | Answered | Oldest line, median s | most s | Answer ms, median, p95 | KB | Lines | Answers with unread instances |\n|---|---|---|---|---|---|---|---|---|");
for (const each of phases) for (const [what, of] of [["tasks", each.tasks], ["incidents", each.incidents], ["page", each.page], ["page, long", each.longPage]] as const) {
  console.log(`| ${each.name} | ${what} | ${String(of.answered)} of ${String(of.answered + of.refused)} | ${seconds(at(of.ages, 0.5))} | ${seconds(at(of.ages, 1))} | ${pair(of.times, 0.95)} | ${whole(of.bytes / 1_024)} | ${String(of.entries)} | ${String(of.withUnread)} |`);
}
console.log(`\n## ${pace}: rounds and commands\n`);
console.log("| Phase | Task rounds: number, median s, longest s | Incident rounds | Pages over 30 s, median, most | Oldest page, s | Start ms, median, p95 | Claim ms | Completion ms |\n|---|---|---|---|---|---|---|---|");
for (const each of phases) {
  const round = (from: Map<string, number>) => `${String(from.size)}, ${seconds(at([...from.values()], 0.5))}, ${seconds(at([...from.values()], 1))}`;
  console.log(`| ${each.name} | ${round(each.rounds.tasks)} | ${round(each.rounds.incidents)} | ${pair(each.tooOld, 1)} | ${seconds(at(each.oldestPage, 1))} | ${pair(each.starts, 0.95)} | ${pair(each.claims, 0.95)} | ${pair(each.completions, 0.95)} |`);
}
console.log(`| without the recovery Worker | - | - | - | - | ${pair(alone, 0.95)} | - | - |`);
console.log(`\nThe recovery Worker stopped in ${stoppedAfter} s.`);
console.log(`\n## ${pace}: processes\n`);
console.log("| Phase | Process | Memory MB, median, most | Processor %, median, most | Busy connections, median, most |\n|---|---|---|---|---|");
for (const each of phases) for (const [service, memory] of each.memory) {
  const busy = each.busy.get({ "platform-api": "bpmn-platform-api", "platform-recovery-worker": "bpmn-platform-recovery-worker" }[service] ?? "");
  console.log(`| ${each.name} | ${service} | ${pair(memory, 1)} | ${pair(each.processor.get(service) ?? [], 1)} | ${busy === undefined ? "-" : pair(busy, 1)} |`);
}
console.log("\nLeft out or failed:");
for (const line of leftOut) console.log(`- ${line}`);
for (const each of phases) for (const [what, count] of Object.entries(each.failed)) console.log(`- ${each.name}: ${String(count)} x ${what}`);
told("end");
process.exit(phases.length === 2 * sizes.length ? 0 : 1);
