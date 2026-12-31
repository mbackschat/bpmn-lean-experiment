/**
 * Trial, never to land. The shipped evaluation distribution on one machine with 500 and then 5,000 open instances, each with one task. The job
 * `changed` runs this branch, whose recovery Worker reads an instance once Temporal's list shows a step of it and takes a turn through all;
 * `today` runs the release of 31 December 2026, which reads all of them again and again. Each part prints its numbers as soon as it has them.
 *
 * At rest nobody takes a step. Then `changed` alone takes 20, 50 and 100 steps a second at the engine itself, so that only Temporal's list tells
 * the platform of them. When a step or a new instance is shown is read from the platform's tables once a second, since a list shows 500 tasks.
 *
 * Expected, written before the run. "Derived" follows from the code or an earlier run, "guess" does not.
 *
 * | What | changed | today |
 * |---|---|---|
 * | Questions a second at rest, 500 | 4 (derived: the turn takes 4 for the installation) | 30 to 60 (derived from trial 3: 8 to 12 for each of 4 families) |
 * | Questions a second at rest, 5,000 | 4 (derived) | 30 to 60, as much as four at once bring (derived) |
 * | Cores of engine Worker, Temporal, PostgreSQL, recovery Worker together at rest, 500 | 0.2 to 0.5 (guess) | 1.5 to 3 (guess) |
 * | The same, 5,000 | 0.4 to 0.9, the look at the whole list every 5 s being the more (guess) | 2 to 3.5 (guess) |
 * | Oldest line of a list at rest, 500 and 5,000 | under 12 s and under 15 s (derived: a look every 5 s, 2.4 s long) | 10 to 20 s and minutes |
 * | First filling: 495 started in 30 to 45 s, all shown after | 60 s at most (guess) | 60 to 90 s (guess) |
 * | A new instance among 5,000 is shown after | 1 to 4 s in the median (derived: a start is known to the platform) | - |
 * | The due statement at 5,000 | 15 to 40 ms (guess) | - |
 * | 20 steps a second: shown after, median and 95 % | 5 and 10 s (derived) | - |
 * | 50 steps a second | 6 to 12 s and 10 to 25 s, no age over 30 s (guess) | - |
 * | 100 steps a second | the machine takes 50 to 80 of them; the readings fall behind, ages grow past 30 s and the lists say so (guess) | - |
 *
 * What would show that the design does not hold, any one of these:
 * - At rest `changed` costs more than a third of `today`, in cores or in questions, at 500 or at 5,000.
 * - At rest at 5,000 a list says that some of it is too old.
 * - At 20 steps a second at 5,000 an age passes 30 s.
 * - A list says nothing while a line of it is older than 30 s.
 * - After the steps end, the ages are not under 30 s again within two minutes.
 *
 * The driver, its calls of `psql` and Docker run on the same cores. The times of statements are elapsed times inside PostgreSQL.
 */
import { execFile } from "node:child_process";
import { randomUUID } from "node:crypto";
import { readFile } from "node:fs/promises";
import { availableParallelism, cpus, totalmem } from "node:os";
import { setTimeout as pause } from "node:timers/promises";
import { promisify } from "node:util";

const isChanged = process.argv[2] === "changed";
const origin = "http://127.0.0.1:3000";
const beganMs = performance.now();
/** After this no part begins, so that the last ones are printed before the job is cut off after 75 minutes. */
const lastPartMs = 52 * 60_000;
const permittedAgeMs = 30_000;

const execute = promisify(execFile);
const docker = async (...args: string[]) => (await execute("docker", args, { maxBuffer: 64 * 1_024 * 1_024, timeout: 120_000 })).stdout;
const told = (label: string, value: unknown = "") => { console.log(`${((performance.now() - beganMs) / 1_000).toFixed(1)} s ${label} ${typeof value === "string" ? value : JSON.stringify(value)}`); };
const at = (values: readonly number[], share: number): number => {
  const sorted = values.toSorted((left, right) => left - right);
  return sorted[Math.min(sorted.length - 1, Math.max(0, Math.ceil(sorted.length * share) - 1))] ?? Number.NaN;
};
const seconds = (ms: number) => Number.isFinite(ms) ? Number((ms / 1_000).toFixed(1)) : null;
const spread = (values: readonly number[]) => ({ count: values.length, medianS: seconds(at(values, 0.5)), p95S: seconds(at(values, 0.95)), longestS: seconds(at(values, 1)) });
const psql = async (sql: string) => (await docker("compose", "exec", "-T", "postgresql", "psql", "-U", "bpmn_admin", "-d", "bpmn_platform", "-AtF", "\t", "-c", sql)).trimEnd().split("\n").filter((line) => line !== "").map((line) => line.split("\t"));
const failures = new Map<string, number>();
const fail = (what: string) => { failures.set(what, (failures.get(what) ?? 0) + 1); };

type Answer = Readonly<{ status: number; ageMs: number | null; body: any }>;
async function request(method: string, path: string, body?: Uint8Array | object, type = "application/json"): Promise<Answer> {
  const response = await fetch(new URL(path, origin), {
    method, signal: AbortSignal.timeout(30_000), headers: { accept: "application/json", ...(body === undefined ? {} : { "content-type": type }) },
    ...(body === undefined ? {} : { body: body instanceof Uint8Array ? body as never : JSON.stringify(body) }),
  });
  const observedAfter = response.headers.get("Bpmn-Projection-Observed-After-Epoch-Ms");
  const text = await response.text();
  let parsed: unknown = null;
  try { parsed = JSON.parse(text); } catch { /* an answer without JSON has its status */ }
  return { status: response.status, ageMs: observedAfter === null ? null : Date.now() - Number(observedAfter), body: parsed };
}

// ---- what each container and each kind of request took

async function counters(id: string): Promise<number | null> {
  for (const folder of [`/sys/fs/cgroup/system.slice/docker-${id}.scope`, `/sys/fs/cgroup/docker/${id}`]) {
    try { return Number(/^usage_usec (\d+)$/mu.exec(await readFile(`${folder}/cpu.stat`, "utf8"))?.[1]); } catch { /* the other place */ }
  }
  return null;
}
async function processors(): Promise<Map<string, number>> {
  const used = new Map<string, number>();
  for (const line of (await docker("ps", "--no-trunc", "--format", "{{.ID}}\t{{.Names}}")).trimEnd().split("\n")) {
    const [id, name] = line.split("\t") as [string, string];
    const usec = await counters(id);
    if (usec !== null) used.set(name.replace(/^bpmn-lean-evaluation-/u, "").replace(/-1$/u, ""), usec / 1_000);
  }
  return used;
}
const machineBusyMs = () => cpus().reduce((sum, { times }) => sum + times.user + times.nice + times.sys + times.irq, 0);
/** How often each kind of request came to Temporal's frontend. */
async function requests(): Promise<Map<string, number>> {
  const all = new Map<string, number>();
  try {
    const text = await (await fetch("http://127.0.0.1:9000/metrics", { signal: AbortSignal.timeout(10_000) })).text();
    for (const line of text.split("\n")) {
      const [, labels, value] = /^service_requests(?:_total)?\{(.*)\} ([\d.e+]+)$/u.exec(line) ?? [];
      if (labels === undefined || !labels.includes('service_name="frontend"')) continue;
      const operation = /(?:^|,)operation="([^"]*)"/u.exec(labels)?.[1] ?? "?";
      all.set(operation, (all.get(operation) ?? 0) + Number(value));
    }
  } catch (error: unknown) { fail(`requests of Temporal not read: ${String(error).slice(0, 120)}`); }
  return all;
}
const difference = (before: Map<string, number>, after: Map<string, number>) => [...after].map(([key, value]) => [key, value - (before.get(key) ?? 0)] as const).filter(([, value]) => value > 0).toSorted(([, left], [, right]) => right - left);
const statementsSql = `SELECT s.calls, round((s.total_exec_time + s.total_plan_time)::numeric, 1), round(((s.total_exec_time + s.total_plan_time) / s.calls)::numeric, 2), round(s.max_exec_time::numeric, 1),
  round(s.rows::numeric / s.calls, 1), left(regexp_replace(s.query, '\\s+', ' ', 'g'), 260)
  FROM pg_stat_statements AS s JOIN pg_roles AS r ON r.oid = s.userid WHERE r.rolname <> 'bpmn_admin'`;

const agesSql = `SELECT count(*), count(*) FILTER (WHERE fresh.fresh_at_epoch_ms IS NULL), count(*) FILTER (WHERE now.ms - fresh.fresh_at_epoch_ms > ${String(permittedAgeMs)}), round(max(now.ms - fresh.fresh_at_epoch_ms)),
  count(*) FILTER (WHERE reading.behind_since_epoch_ms IS NOT NULL) FROM bpmn_platform.open_instances AS open CROSS JOIN (SELECT extract(epoch FROM clock_timestamp()) * 1000 AS ms) AS now
  LEFT JOIN bpmn_platform.fresh_readings AS fresh ON fresh.process_instance_id = open.process_instance_id LEFT JOIN bpmn_platform.instance_readings AS reading ON reading.process_instance_id = open.process_instance_id`;

/** Runs `during` for `ms` at least and prints what the parts of the installation took meanwhile, how old the readings were and what the lists said. */
async function part(name: string, ms: number, during: () => Promise<object | void> = async () => {}): Promise<void> {
  if (performance.now() - beganMs > lastPartMs) { told("LEFT OUT, no time left", name); return; }
  told("part begins", name);
  await psql("SELECT pg_stat_statements_reset()").catch((error: unknown) => { fail(`statements: ${String(error).slice(0, 120)}`); });
  const [usedBefore, requestsBefore, busyBefore, fromMs] = [await processors(), await requests(), machineBusyMs(), performance.now()];
  let isOver = false;
  const lists = { tasks: { asked: 0, refused: 0, aged: 0, silentAboutAge: 0, ages: [] as number[], last: null as unknown }, incidents: { asked: 0, refused: 0, aged: 0, silentAboutAge: 0, ages: [] as number[], last: null as unknown } };
  const [unread, late, oldest, behind] = [[] as number[], [] as number[], [] as number[], [] as number[]];
  const every = async (delayMs: number, work: () => Promise<void>) => {
    while (!isOver) {
      const next = performance.now() + delayMs;
      await work().catch((error: unknown) => { fail(`a sampler: ${String(error).slice(0, 140)}`); });
      while (!isOver && performance.now() < next) await pause(Math.min(200, Math.max(1, next - performance.now())));
    }
  };
  const samplers = [
    every(3_000, async () => {
      for (const [list, path] of [["tasks", "/api/v1/work-tasks"], ["incidents", "/api/v1/incidents"]] as const) {
        const [into, { status, ageMs, body }] = [lists[list], await request("GET", path)];
        into.asked += 1;
        if (status !== 200) { into.refused += 1; into.last = { status, body }; continue; }
        if (ageMs !== null) into.ages.push(ageMs);
        if (body.aged !== undefined) { into.aged += 1; into.last = body.aged; }
        else if (ageMs !== null && ageMs > permittedAgeMs + 2_000) into.silentAboutAge += 1;
      }
    }),
    ...(isChanged ? [every(5_000, async () => {
      const [[, none, over, most, changed] = []] = await psql(agesSql);
      unread.push(Number(none)); late.push(Number(over)); oldest.push(Number(most)); behind.push(Number(changed));
    })] : []),
  ];
  const found = await Promise.all([during(), pause(ms)]).then(([value]) => value, (error: unknown) => { fail(`${name}: ${String(error).slice(0, 300)}`); return undefined; });
  isOver = true;
  await Promise.all(samplers);
  const tookMs = performance.now() - fromMs;
  const cores = difference(usedBefore, await processors()).map(([service, usedMs]) => [service, Number((usedMs / tookMs).toFixed(3))]);
  told(`${name}: cores used`, { ...Object.fromEntries(cores), "whole machine": Number(((machineBusyMs() - busyBefore) / tookMs).toFixed(2)), ofCores: availableParallelism(), overS: seconds(tookMs) });
  told(`${name}: requests to Temporal a second`, Object.fromEntries(difference(requestsBefore, await requests()).map(([kind, count]) => [kind, Number((count * 1_000 / tookMs).toFixed(2))]).filter(([, rate]) => Number(rate) >= 0.05)));
  for (const [list, { ages, ...said }] of Object.entries(lists)) told(`${name}: the list of ${list}`, { ...said, oldestLine: spread(ages) });
  if (isChanged) told(`${name}: readings, median and most`, { open: "all open instances", neverRead: [at(unread, 0.5), at(unread, 1)], olderThan30S: [at(late, 0.5), at(late, 1)], behind: [at(behind, 0.5), at(behind, 1)], oldestS: spread(oldest) });
  if (found !== undefined) told(`${name}: found`, found);
  for (const [order, limit] of [["ORDER BY 2 DESC", 8], ...(isChanged ? [["AND s.query LIKE '%candidate_key%' ORDER BY 3 DESC", 4] as const] : [])] as const) {
    for (const [calls, totalMs, eachMs, longestMs, rows, text] of await psql(`${statementsSql} ${order} LIMIT ${String(limit)}`).catch(() => [])) told(`${name}: statement`, { calls, totalMs, eachMs, longestMs, rows, text });
  }
  if (failures.size > 0) told("FAILED so far", Object.fromEntries(failures));
}

// ---- instances, and when the platform shows them

/** How often the task of each instance has come. */
const activations = new Map<string, number>();
const variables = { initialVariables: [{ name: "again", value: { kind: "boolean", value: true } }] };
async function start(): Promise<string | null> {
  const path = `/api/v1/definitions/${definition.processId}/versions/${String(definition.version)}/starts/${randomUUID()}`;
  for (let asked = 0; asked < 10; asked += 1) {
    const { status, body } = await request("PUT", path, variables).catch((error: unknown) => ({ status: 0, body: String(error) }));
    const id = (body as any)?.instance?.processInstanceId;
    if (status >= 200 && status < 300 && typeof id === "string") { activations.set(id, 1); return id; }
    fail(`start ${String(status)} ${JSON.stringify(body).slice(0, 100)}`);
    await pause(1_000);
  }
  return null;
}

/** What is still to be shown: the activation by instance, and since when. */
const waiting = new Map<string, Readonly<{ activation: number; sinceMs: number }>>();
let shownAfter: number[] = [];
const shownSql = "SELECT convert_from(process_instance_id, 'UTF8'), max(activation) FROM bpmn_platform.work_open_tasks GROUP BY 1";
async function look(): Promise<void> {
  const rows = isChanged ? await psql(shownSql)
    : ((await request("GET", "/api/v1/work-tasks")).body?.tasks ?? []).map(({ task: { id } }: any) => [id.processInstanceId, String(id.activation)]);
  const nowMs = performance.now();
  for (const [id, activation] of rows) {
    const step = waiting.get(id!);
    if (step === undefined || Number(activation) < step.activation) continue;
    waiting.delete(id!);
    shownAfter.push(nowMs - step.sinceMs);
  }
}
/** Looks once a second until `work` is done and everything is shown, or `waitMs` after the end of `work`. */
async function shown(work: Promise<unknown>, waitMs: number): Promise<object> {
  shownAfter = [];
  let doneMs: number | null = null;
  void work.finally(() => { doneMs = performance.now(); }).catch(() => {});
  while (doneMs === null || (waiting.size > 0 && performance.now() - doneMs < waitMs)) {
    const next = performance.now() + 1_000;
    await look().catch((error: unknown) => { fail(`a look: ${String(error).slice(0, 140)}`); });
    await pause(Math.max(0, next - performance.now()));
  }
  await work;
  const never = waiting.size;
  waiting.clear();
  return { shownAfter: spread(shownAfter), notShownWithinS: { count: never, waitedS: waitMs / 1_000 }, lastShownS: seconds(performance.now() - doneMs) };
}
async function fill(size: number, limitMs: number): Promise<object> {
  const fromMs = performance.now();
  let left = size - activations.size;
  const wanted = left;
  await Promise.all(Array.from({ length: 16 }, async () => {
    while (left > 0 && performance.now() - fromMs < limitMs) {
      left -= 1;
      const id = await start();
      if (id !== null) waiting.set(id, { activation: 1, sinceMs: performance.now() });
    }
  }));
  told(`instances: ${String(wanted)} wanted, now ${String(activations.size)} open, started in s`, seconds(performance.now() - fromMs)!.toString());
  return {};
}

let engine: any = null;
let completeAt: ((id: string) => Promise<void>) | null = null;
if (isChanged) {
  engine = await import(new URL("../packages/engine-api/dist/index.js", import.meta.url).href);
}
const runtime = engine?.createEngineHostRuntime({
  address: "127.0.0.1:7233", tls: null, namespace: "bpmn-evaluation", taskQueue: "bpmn-semantic", connectTimeoutMs: 5_000,
  reportFailure: (error: unknown) => { fail(`engine host: ${String(error).slice(0, 120)}`); }, served: { timers: true, messages: true, effects: true, userTasks: true, calls: true },
});
if (engine !== null) {
  completeAt = async (id) => {
    const activation = activations.get(id)!;
    const result = await engine.completeWork({
      host: runtime.host, locator: engine.engineProcessLocatorForCanonicalProcess("bpmn-semantic", id), hostingProcessInstanceId: id,
      completion: { commandId: `trial-${String(activation)}`, taskId: { processInstanceId: id, elementId: "T", activation }, values: [{ name: "again", value: { kind: "boolean", value: true } }] },
    }, Date.now() + 30_000);
    if (result.kind !== "semantic" || result.outcome !== "committed") throw new Error(JSON.stringify(result).slice(0, 160));
    activations.set(id, activation + 1);
    waiting.set(id, { activation: activation + 1, sinceMs: performance.now() });
  };
}
/** Wants `rate` steps a second for `ms`, each at an instance whose last one is shown, and never more than 200 under way. */
async function takeSteps(rate: number, ms: number): Promise<object> {
  const ids = [...activations.keys()];
  const underWay = new Map<string, Promise<void>>();
  const answered: number[] = [];
  let [next, taken, noRoom] = [0, 0, 0];
  const fromMs = performance.now();
  const work = (async () => {
    for (let step = 0; step * 1_000 / rate < ms; step += 1) {
      await pause(Math.max(0, fromMs + step * 1_000 / rate - performance.now()));
      if (performance.now() - fromMs > ms) break;
      let id: string | undefined;
      for (let tries = 0; tries < ids.length && id === undefined; tries += 1) {
        const each = ids[next++ % ids.length]!;
        if (!waiting.has(each) && !underWay.has(each)) id = each;
      }
      if (id === undefined || underWay.size >= 200) { noRoom += 1; continue; }
      const askedMs = performance.now();
      const chosen = id;
      underWay.set(chosen, completeAt!(chosen).then(() => { taken += 1; answered.push(performance.now() - askedMs); }, (error: unknown) => { fail(`step: ${String(error).slice(0, 140)}`); activations.delete(chosen); }).finally(() => { underWay.delete(chosen); }));
    }
    await Promise.all(underWay.values());
    return performance.now() - fromMs;
  })();
  const steps = await shown(work, 120_000);
  return { wantedAS: rate, takenAS: Number((taken * 1_000 / await work).toFixed(1)), taken, noRoom, engineAnsweredAfter: spread(answered), ...steps };
}

// ---- the run

function fixedWorkMs(): number {
  const from = performance.now();
  let value = 1;
  for (let round = 0; round < 300_000_000; round += 1) value = (Math.imul(value, 1_103_515_245) + 12_345) | 0;
  return value === 0 ? Number.NaN : performance.now() - from;
}
told("machine", { side: process.argv[2], cores: availableParallelism(), memoryGb: Math.round(totalmem() / 2 ** 30), processor: cpus()[0]?.model, fixedWorkMs: Math.round(fixedWorkMs()) });
await psql("CREATE EXTENSION IF NOT EXISTS pg_stat_statements").catch((error: unknown) => { fail(`statements: ${String(error).slice(0, 120)}`); });
const deployed = await request("POST", "/api/v1/definitions?sourceId=waiting.bpmn&semanticProfile=cibseven-2.2.0", new Uint8Array(await readFile(new URL("./waiting.bpmn", import.meta.url))), "application/bpmn+xml");
if (deployed.status !== 201 || deployed.body?.status !== "deployed") throw new Error(`not deployed: ${String(deployed.status)} ${JSON.stringify(deployed.body).slice(0, 500)}`);
const definition: Readonly<{ processId: string; version: number }> = deployed.body.definition;

await part("first filling to 495", 0, async () => await shown(fill(495, 180_000), 120_000));
await pause(60_000);
await part("at rest, 495", 180_000);
// Nothing outside the tables shows an instance beyond the 500 that a list shows, so `today` only starts them.
await part("filling to 5,000", 0, async () => isChanged ? await shown(fill(5_000, 15 * 60_000), 180_000) : await fill(5_000, 15 * 60_000).then((value) => { waiting.clear(); return value; }));
await pause(isChanged ? 60_000 : 120_000);
await part("at rest, 5,000", 300_000);
if (isChanged) {
  await part("ten new instances among 5,000", 40_000, async () => await shown((async () => {
    for (let count = 0; count < 10; count += 1) {
      const id = await start();
      if (id !== null) waiting.set(id, { activation: 1, sinceMs: performance.now() });
      await pause(3_000);
    }
  })(), 60_000));
  for (const rate of [20, 50, 100]) {
    await part(`${String(rate)} steps a second among 5,000`, 0, async () => await takeSteps(rate, 180_000));
    await part(`after ${String(rate)} steps a second`, 60_000);
  }
  await runtime.close();
}
told("FAILED in all", Object.fromEntries(failures));
told("end");
process.exit(0);
