/**
 * Trial, never to land. Why Temporal's list of running instances comes so late beside many steps, on the shipped evaluation distribution on one
 * machine. Sides: `changed` is this branch, whose recovery Worker reads an instance once the list shows a step of it; `today` is the release of
 * 31 December 2026, which reads all of them again and again. Stores of Temporal: `sqlite` is its development server as shipped, one file, one
 * connection for everything (`SetMaxOpenConns(1)`), a journal beside the file and every commit forced to the disk; `wal` is the same with a
 * write-ahead log forced less often; `postgresql` is the same server version with a PostgreSQL of its own and the same single shard.
 *
 * The first trial of the day (run 52937589410, `changed` on `sqlite`): 20 steps a second among 5,000 were shown after 57 s in the median, the
 * oldest line was 79 s old, and at 495 at rest 209 instances were behind for some seconds, 72 s after the filling had ended.
 *
 * Expected, written before the run. "Derived" follows from the code or that run, "guess" does not.
 *
 * | What | sqlite | wal | postgresql |
 * |---|---|---|---|
 * | A page of 500 at rest, 5,000 | 0.2 to 0.3 s (derived) | the same (derived: it is reading) | 0.05 to 0.15 s (guess) |
 * | A page of 500 beside 20 steps a second, median and 95 % | 1 and 5 s (derived: 90 pages in 224 s with a pause of four times as long) | 0.4 and 1 s (guess) | under 0.2 and 0.5 s (guess) |
 * | Oldest line beside 20 steps a second, median | 60 to 100 s (derived) | 15 to 30 s (guess) | under 15 s (guess) |
 * | Pages that fail | some (derived) | none (guess) | none (guess) |
 * | Temporal's own tasks for the list that needed a second attempt | many in the filling, as each has 3 s and waits for the one connection (derived) | few (guess) | none (guess) |
 *
 * What each outcome means:
 * - `postgresql` keeps every line under 30 s beside 20 steps and `sqlite` does not: the store is the cause. If `wal` does too, the forced writes are, and the evaluation distribution can be cured by two options of its command.
 * - `postgresql` is as late as `sqlite`: the cause is ours, the whole look or its pause, or the machine.
 * - Instances are behind while Temporal's list has their step: the platform's look is late. While the list lacks it: Temporal is.
 * - The part of a reading's time that the engine takes tells whether the engine or the platform limits the readings.
 *
 * The driver, its calls of `psql` and Docker run on the same cores. The driver asks Temporal's list for single instances and, in one part alone,
 * for pages of its own. The times of statements are elapsed times inside PostgreSQL.
 */
import { execFile } from "node:child_process";
import { randomUUID } from "node:crypto";
import { readFile } from "node:fs/promises";
import { availableParallelism, cpus, totalmem } from "node:os";
import { setTimeout as pause } from "node:timers/promises";
import { promisify } from "node:util";

const isChanged = process.argv[2] === "changed";
const store = process.argv[3]!;
/** The packages of the release that is measured, since a step has to be taken as its own engine Worker knows it. */
const release = new URL(isChanged ? "../" : "../today/", import.meta.url);
const origin = "http://127.0.0.1:3000";
const beganMs = performance.now();
/** After this no part begins, so that the last ones are printed before the job is cut off after 75 minutes. */
const lastPartMs = 55 * 60_000;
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
type Timer = { count: number; sum: number; buckets: Map<number, number> };
type Metrics = Readonly<{ requests: Map<string, number>; timers: Map<string, Timer>; errors: Map<string, number> }>;
const timerNames = /^(service_latency|visibility_persistence_latency|persistence_latency|task_latency_queue|task_latency|task_attempt)_(sum|count|bucket)\{(.*)\} ([\d.e+-]+)$/u;
const errorNames = /^(visibility_persistence_errors|visibility_persistence_error_with_type|persistence_errors|persistence_error_with_type|task_errors[a-z_]*|service_errors_resource_exhausted|service_error_with_type)(?:_total)?\{(.*)\} ([\d.e+]+)$/u;
const label = (labels: string, name: string) => new RegExp(`(?:^|,)${name}="([^"]*)"`, "u").exec(labels)?.[1] ?? "?";
let hasShownNames = false;
/** What Temporal counted since its start: requests, times and errors. */
async function metrics(): Promise<Metrics> {
  const all: Metrics = { requests: new Map(), timers: new Map(), errors: new Map() };
  try {
    const text = await (await fetch("http://127.0.0.1:9000/metrics", { signal: AbortSignal.timeout(20_000) })).text();
    for (const line of text.split("\n")) {
      const [, labels, value] = /^service_requests(?:_total)?\{(.*)\} ([\d.e+]+)$/u.exec(line) ?? [];
      if (labels !== undefined && labels.includes('service_name="frontend"')) {
        const operation = label(labels, "operation");
        all.requests.set(operation, (all.requests.get(operation) ?? 0) + Number(value));
      }
      const [, name, kind, timed, amount] = timerNames.exec(line) ?? [];
      if (name !== undefined) {
        const operation = label(timed!, "operation");
        if (name === "service_latency" && label(timed!, "service_name") !== "frontend") continue;
        if (name.startsWith("task_") && !/isibility/u.test(timed!)) continue;
        for (const key of [`${name} ${operation}`, ...(name === "persistence_latency" ? [`${name} of all`] : [])]) {
          const timer = all.timers.get(key) ?? { count: 0, sum: 0, buckets: new Map() };
          all.timers.set(key, timer);
          if (kind === "sum") timer.sum += Number(amount);
          else if (kind === "count") timer.count += Number(amount);
          else { const upTo = label(timed!, "le") === "+Inf" ? Infinity : Number(label(timed!, "le")); timer.buckets.set(upTo, (timer.buckets.get(upTo) ?? 0) + Number(amount)); }
        }
      }
      const [, failure, of, count] = errorNames.exec(line) ?? [];
      if (failure !== undefined && (!failure.startsWith("task_") || /isibility/u.test(of!))) {
        const key = `${failure} ${label(of!, "operation")} ${label(of!, "error_type")}`;
        all.errors.set(key, (all.errors.get(key) ?? 0) + Number(count));
      }
    }
    if (!hasShownNames) { hasShownNames = true; told("names of Temporal's times", [...all.timers.keys()].filter((key) => /List|isibility|of all/u.test(key)).slice(0, 30)); }
  } catch (error: unknown) { fail(`metrics of Temporal not read: ${String(error).slice(0, 120)}`); }
  return all;
}
/** The times of everything of which something happened in between, in milliseconds, the ones that took most in all first. */
function timesBetween(before: Metrics, after: Metrics): readonly Readonly<{ key: string }>[] {
  return [...after.timers].map(([key, timer]) => {
    const earlier = before.timers.get(key);
    const [count, sum] = [timer.count - (earlier?.count ?? 0), timer.sum - (earlier?.sum ?? 0)];
    const upTo = (share: number) => [...timer.buckets].toSorted(([left], [right]) => left - right).find(([limit, up]) => up - (earlier?.buckets.get(limit) ?? 0) >= count * share)?.[0] ?? null;
    const factor = key.startsWith("task_attempt") ? 1 : 1_000;
    const shown = (value: number | null) => value === null ? null : value === Infinity ? "more" : Number((value * factor).toFixed(1));
    return { key, count, mean: shown(sum / count), p50UpTo: shown(upTo(0.5)), p95UpTo: shown(upTo(0.95)), all: sum };
  }).filter(({ count }) => count > 0).toSorted((left, right) => right.all - left.all).map(({ all: _all, ...told }) => told);
}
/** What the disk with the most writes did: writes, how long it was busy, and how often it was told to force them out. */
async function disk(): Promise<Map<string, readonly number[]>> {
  return new Map((await readFile("/proc/diskstats", "utf8")).trimEnd().split("\n").map((line) => line.trim().split(/\s+/u)).map((fields) => [fields[2]!, [7, 9, 12, 18, 19].map((index) => Number(fields[index] ?? 0))] as const));
}
function diskBetween(before: Map<string, readonly number[]>, after: Map<string, readonly number[]>, tookMs: number): object {
  const [name, values] = [...after].map(([disk, now]) => [disk, now.map((value, index) => value - (before.get(disk)?.[index] ?? 0))] as const).filter(([disk]) => !/^(loop|dm|ram)/u.test(disk)).toSorted(([, left], [, right]) => right[0]! - left[0]!)[0] ?? ["none", []];
  const [writes = 0, sectors = 0, busyMs = 0, flushes = 0, flushingMs = 0] = values;
  return { name, writesASecond: Math.round(writes * 1_000 / tookMs), mbASecond: Number((sectors * 512 / 1_000 / tookMs).toFixed(1)), busyShare: Number((busyMs / tookMs).toFixed(2)), flushesASecond: Math.round(flushes * 1_000 / tookMs), flushMs: flushes === 0 ? null : Number((flushingMs / flushes).toFixed(2)) };
}
type Line = Readonly<{ event?: string; atEpochMs?: number; running?: boolean; first?: boolean; pageSize?: number; got?: number | null; tookMs?: number; failed?: string | null; beforeMs?: number; engineMs?: number; untilStoreMs?: number }>;
/** What the recovery Worker wrote of its pages of the list and of its readings since `fromEpochMs`. */
async function ofRecoveryWorker(name: string, fromEpochMs: number, tookMs: number): Promise<void> {
  const text = await docker("compose", "logs", "--no-color", "--no-log-prefix", "--since", new Date(fromEpochMs).toISOString(), "platform-recovery-worker");
  const lines = text.split("\n").filter((line) => line.includes('"event":"trial')).flatMap((line): Line[] => { try { return [JSON.parse(line.slice(line.indexOf("{")))]; } catch { return []; } });
  const pages = lines.filter(({ event, running }) => event === "trialPage" && running === true);
  const good = pages.filter(({ failed }) => failed === null);
  const why = new Map<string, number>();
  for (const { failed } of pages) if (failed != null) why.set(failed, (why.get(failed) ?? 0) + 1);
  told(`${name}: pages of the look`, { pages: pages.length, looksBegun: pages.filter(({ first }) => first).length, pageSize: pages[0]?.pageSize, tookMs: { median: at(good.map((page) => page.tookMs!), 0.5), p95: at(good.map((page) => page.tookMs!), 0.95), longest: at(good.map((page) => page.tookMs!), 1) }, failed: Object.fromEntries(why), failedAfterMs: at(pages.filter(({ failed }) => failed != null).map((page) => page.tookMs!), 0.5) });
  told(`${name}: every page of the look, asked at s, took ms, instances or the failure`, JSON.stringify(pages.map((page) => [Number(((page.atEpochMs! - page.tookMs! - fromEpochMs) / 1_000).toFixed(1)), page.tookMs, page.failed === null ? page.got : "x"])).replaceAll('"', ""));
  const readings = lines.filter(({ event }) => event === "trialReading");
  const ms = (field: "beforeMs" | "engineMs" | "untilStoreMs") => ({ median: at(readings.map((each) => each[field]!), 0.5), p95: at(readings.map((each) => each[field]!), 0.95), mean: Math.round(readings.reduce((sum, each) => sum + each[field]!, 0) / Math.max(1, readings.length)) });
  told(`${name}: readings`, { count: readings.length, aSecond: Number((readings.length * 1_000 / tookMs).toFixed(1)), beforeTheQuestionMs: ms("beforeMs"), theEngineMs: ms("engineMs"), untilStoredMs: ms("untilStoreMs"), aLaneHadForEachMs: Math.round(4 * tookMs / Math.max(1, readings.length)) });
}
const difference = (before: Map<string, number>, after: Map<string, number>) => [...after].map(([key, value]) => [key, value - (before.get(key) ?? 0)] as const).filter(([, value]) => value > 0).toSorted(([, left], [, right]) => right - left);
const statementsSql = `SELECT s.calls, round((s.total_exec_time + s.total_plan_time)::numeric, 1), round(((s.total_exec_time + s.total_plan_time) / s.calls)::numeric, 2), round(s.max_exec_time::numeric, 1),
  round(s.rows::numeric / s.calls, 1), left(regexp_replace(s.query, '\\s+', ' ', 'g'), 260)
  FROM pg_stat_statements AS s JOIN pg_roles AS r ON r.oid = s.userid WHERE r.rolname <> 'bpmn_admin'`;

const agesSql = `SELECT count(*), count(*) FILTER (WHERE fresh.fresh_at_epoch_ms IS NULL), count(*) FILTER (WHERE now.ms - fresh.fresh_at_epoch_ms > ${String(permittedAgeMs)}), round(max(now.ms - fresh.fresh_at_epoch_ms)),
  count(*) FILTER (WHERE reading.behind_since_epoch_ms IS NOT NULL) FROM bpmn_platform.open_instances AS open CROSS JOIN (SELECT extract(epoch FROM clock_timestamp()) * 1000 AS ms) AS now
  LEFT JOIN bpmn_platform.fresh_readings AS fresh ON fresh.process_instance_id = open.process_instance_id LEFT JOIN bpmn_platform.instance_readings AS reading ON reading.process_instance_id = open.process_instance_id`;

const lookSql = `SELECT now.ms - look.began_at_epoch_ms, greatest(look.rests_until_epoch_ms - now.ms, 0), now.ms - look.unshown_since_epoch_ms,
  (SELECT count(*) FROM bpmn_platform.instance_readings WHERE behind_since_epoch_ms IS NOT NULL) FROM bpmn_platform.instance_look AS look CROSS JOIN (SELECT extract(epoch FROM clock_timestamp()) * 1000 AS ms) AS now`;
const behindSql = `SELECT convert_from(process_instance_id, 'UTF8'), read_mark, round(now.ms - told_since_epoch_ms) FROM bpmn_platform.instance_readings CROSS JOIN (SELECT extract(epoch FROM clock_timestamp()) * 1000 AS ms) AS now
  WHERE behind_since_epoch_ms < now.ms - 10000 AND strpos(read_mark, ':') > 0 ORDER BY behind_since_epoch_ms LIMIT 3`;
/** Asks Temporal's list for single instances whose last step the platform read, but which its last look did not show: does the list have it by now? */
async function whoIsLate(into: { asked: number; theListHadIt: number; theListLackedIt: number; longestLackedS: number }): Promise<void> {
  for (const [id, mark, sinceMs] of await psql(behindSql)) {
    const workflowId = locators.engineProcessLocatorWorkflowId(engine.engineProcessLocatorForCanonicalProcess("bpmn-semantic", id));
    for await (const run of runtime.host.processes.client.workflow.list({ query: `WorkflowId = "${workflowId}" AND ExecutionStatus = "Running"`, pageSize: 1 })) {
      into.asked += 1;
      if (`${run.runId}:${String(run.memo?.changeMark ?? 0)}` === mark) into.theListHadIt += 1;
      else { into.theListLackedIt += 1; into.longestLackedS = Math.max(into.longestLackedS, Math.round(Number(sinceMs) / 1_000)); }
      break;
    }
  }
}

/** Runs `during` for `ms` at least and prints what the parts of the installation took meanwhile, how old the readings were and what the lists said. */
async function part(name: string, ms: number, during: () => Promise<object | void> = async () => {}): Promise<void> {
  if (performance.now() - beganMs > lastPartMs) { told("LEFT OUT, no time left", name); return; }
  told("part begins", name);
  await psql("SELECT pg_stat_statements_reset()").catch((error: unknown) => { fail(`statements: ${String(error).slice(0, 120)}`); });
  const [usedBefore, metricsBefore, diskBefore, busyBefore, fromMs, fromEpochMs] = [await processors(), await metrics(), await disk(), machineBusyMs(), performance.now(), Date.now()];
  let isOver = false;
  const lists = { tasks: { asked: 0, refused: 0, aged: 0, silentAboutAge: 0, ages: [] as number[], last: null as unknown }, incidents: { asked: 0, refused: 0, aged: 0, silentAboutAge: 0, ages: [] as number[], last: null as unknown } };
  const [unread, late, oldest, behind] = [[] as number[], [] as number[], [] as number[], [] as number[]];
  const looks: number[][] = [];
  const lateness = { asked: 0, theListHadIt: 0, theListLackedIt: 0, longestLackedS: 0 };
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
    ...(isChanged ? [every(3_000, async () => {
      const [row] = await psql(lookSql);
      looks.push([Math.round((performance.now() - fromMs) / 1_000), ...(row ?? []).map((value) => value === "" ? -1 : Math.round(Number(value) / 1_000)), Number(row?.[3] ?? -1)].filter((_, index) => index !== 4));
    }), every(10_000, async () => { await whoIsLate(lateness); })] : []),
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
  const metricsAfter = await metrics();
  told(`${name}: the disk`, diskBetween(diskBefore, await disk(), tookMs));
  told(`${name}: requests to Temporal a second`, Object.fromEntries(difference(metricsBefore.requests, metricsAfter.requests).map(([kind, count]) => [kind, Number((count * 1_000 / tookMs).toFixed(2))]).filter(([, rate]) => Number(rate) >= 0.05)));
  const times = timesBetween(metricsBefore, metricsAfter).filter(({ key }) => !key.includes("Poll"));
  const ofTheList = ({ key }: Readonly<{ key: string }>) => /List|isibility|of all/u.test(key);
  for (const time of [...times.filter(ofTheList), ...times.filter((each) => !ofTheList(each)).slice(0, 14)]) told(`${name}: time of Temporal in ms`, time);
  told(`${name}: errors of Temporal`, Object.fromEntries(difference(metricsBefore.errors, metricsAfter.errors).slice(0, 20)));
  if (isChanged) {
    told(`${name}: every 3 s: at s, the last look began s ago, rests for s, the list lacks a step since s, instances behind`, JSON.stringify(looks));
    told(`${name}: instances behind for 10 s, asked of Temporal's list one by one`, lateness);
    await ofRecoveryWorker(name, fromEpochMs, tookMs).catch((error: unknown) => { fail(`log of the recovery Worker: ${String(error).slice(0, 200)}`); });
  }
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
const shownSql = isChanged ? "SELECT convert_from(process_instance_id, 'UTF8'), max(activation) FROM bpmn_platform.work_open_tasks GROUP BY 1"
  : "SELECT convert_from(task.process_instance_id, 'UTF8'), max(task.activation) FROM bpmn_platform.work_snapshot_tasks AS task JOIN bpmn_platform.work_snapshot_control AS control ON task.generation = COALESCE(control.completed_generation, control.building_generation) GROUP BY 1";
async function look(): Promise<void> {
  const rows = await psql(shownSql);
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

const engine: any = await import(new URL("packages/engine-api/dist/index.js", release).href);
const locators: any = await import(new URL("packages/engine-api/dist/process-locator.js", release).href);
let completeAt: ((id: string) => Promise<void>) | null = null;
const runtime = engine.createEngineHostRuntime({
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
told("machine", { side: process.argv[2], store, cores: availableParallelism(), memoryGb: Math.round(totalmem() / 2 ** 30), processor: cpus()[0]?.model, fixedWorkMs: Math.round(fixedWorkMs()) });
await psql("CREATE EXTENSION IF NOT EXISTS pg_stat_statements").catch((error: unknown) => { fail(`statements: ${String(error).slice(0, 120)}`); });
const deployed = await request("POST", "/api/v1/definitions?sourceId=waiting.bpmn&semanticProfile=cibseven-2.2.0", new Uint8Array(await readFile(new URL("./waiting.bpmn", import.meta.url))), "application/bpmn+xml");
if (deployed.status !== 201 || deployed.body?.status !== "deployed") throw new Error(`not deployed: ${String(deployed.status)} ${JSON.stringify(deployed.body).slice(0, 500)}`);
const definition: Readonly<{ processId: string; version: number }> = deployed.body.definition;

/** Pages of the driver's own, one every two seconds, sizes and questions in turn, all of the whole list's first page. */
async function pagesOfItsOwn(ms: number): Promise<object> {
  const client = runtime.host.processes.client;
  const [ofType, namespace] = ['TaskQueue = "bpmn-semantic" AND WorkflowType = "runProcess" AND ExecutionStatus = "Running"', "bpmn-evaluation"];
  const most = [...activations].toSorted(([, left], [, right]) => right - left)[0]![0];
  const longest = (await client.workflow.getHandle(locators.engineProcessLocatorWorkflowId(engine.engineProcessLocatorForCanonicalProcess("bpmn-semantic", most))).describe()).historyLength;
  const questions = { "500": [500, ofType], "100": [100, ofType], "20": [20, ofType], "500 of those with the longest histories, by an index": [500, `${ofType} AND HistoryLength >= ${String(longest)}`] } as const;
  const took = Object.fromEntries(Object.keys(questions).map((key) => [key, [] as number[]]));
  const got: Record<string, number> = {};
  const fromMs = performance.now();
  while (performance.now() - fromMs < ms) {
    for (const [key, [pageSize, query]] of Object.entries(questions)) {
      const askedMs = performance.now();
      try { got[key] = (await client.workflowService.listWorkflowExecutions({ namespace, query, pageSize })).executions?.length ?? 0; took[key]!.push(performance.now() - askedMs); }
      catch (error: unknown) { fail(`page of its own, ${key}: ${String(error).slice(0, 100)}`); }
      await pause(2_000);
    }
  }
  return Object.fromEntries(Object.entries(took).map(([key, values]) => [key, { count: values.length, got: got[key], medianMs: Math.round(at(values, 0.5)), p95Ms: Math.round(at(values, 0.95)), longestMs: Math.round(at(values, 1)) }]));
}

await part("first filling to 495", 0, async () => await shown(fill(495, 180_000), 120_000));
// Without a pause: in the first trial 209 instances were behind in this time.
await part("at rest after the filling, 495", 120_000);
await part("at rest, 495", 60_000);
await part("20 steps a second among 495", 0, async () => await takeSteps(20, 90_000));
await part("filling to 5,000", 0, async () => await shown(fill(5_000, 12 * 60_000), 180_000));
await part("at rest after the filling, 5,000", 120_000);
await part("at rest, 5,000", 120_000);
await part("pages of the driver's own at rest, 5,000", 0, async () => await pagesOfItsOwn(60_000));
await part("10 steps a second among 5,000", 0, async () => await takeSteps(10, 120_000));
await part("20 steps a second among 5,000", 0, async () => await takeSteps(20, 180_000));
await part("after 20 steps a second", 60_000);
await part("20 steps a second among 5,000, with pages of the driver's own", 0, async () => {
  const [steps, pages] = await Promise.all([takeSteps(20, 120_000), pagesOfItsOwn(110_000)]);
  return { steps, pages };
});
await part("50 steps a second among 5,000", 0, async () => await takeSteps(50, 120_000));
await part("after 50 steps a second", 60_000);
await runtime.close();
told("FAILED in all", Object.fromEntries(failures));
told("end");
process.exit(0);
