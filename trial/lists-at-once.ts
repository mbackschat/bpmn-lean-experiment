/**
 * Trial, never to land. The shipped evaluation distribution (engine Worker, server, recovery Worker, PostgreSQL, Temporal on one machine)
 * holds up to 500, 700 and then 980 open instances, 20 of them with about 1,000 Events; each has one task that a person can take. The
 * ceiling of the lists is 1,000 here. Each list asks about four instances at once. The jobs differ only in the wishes: in `wishes` the read
 * of an opened page asks the recovery Workers for its instance, in `without` nobody does.
 *
 * Five and then twenty people have the page of an instance open. Each opens one that nobody opened before and stays for a minute. While the
 * page is not there it asks again after 2, 4 and then every 8 seconds, as the shipped page does. Once it is there it is read every 5 seconds.
 * The shipped page does so by itself, twice a second, only for a multi-instance or a guided showcase; any other stays as it was read until
 * somebody loads it again. So the following looks say what a reload meets. Beside them go on: both lists, a claim with its completion, the
 * start of an instance that ends at once, and every 20 seconds the start of one that stays, which is then looked for in the list.
 *
 * What the second run showed for four at once (29 December 2026): a list's round took 8.6 s at 500 and 19.2 s at 980; the lists were there
 * 100 % and 59 %. A page picked at random was there 74 % at 500, 49 % after a restart and 25 % at 980. So a round of the two families
 * behind the pages took about 40 s at 500 and 120 s at 980, which is 12 and 8 readings a second for each (derived). That job ran on a faster
 * machine than the others: it started 480 instances in 30 s and not in 40 to 45. This run therefore prints what a fixed piece of work takes.
 *
 * Expected, written before the run (derived from this, 700 in between). A wish needs one reading by each family, and one in four claims is
 * for it, which gives 3 readings a second at 500 and 2 at 980. An open page needs one every 15 to 17 s, and twenty need 1.3, so at 980
 * with twenty the wishes use four fifths of their share.
 *
 * | Phase | there at the first look, both jobs | missing ones there after, `without` | `wishes` | time not shown, `without` | `wishes` |
 * |---|---|---|---|---|---|
 * | 500 quiet | 65 to 80 % | 6 to 14 s | 2 to 6 s | 20 to 30 % | 1 to 3 % |
 * | 500 after a restart | 40 to 60 % | 14 to 30 s | 2 to 14 s | 40 to 55 % | 3 to 10 % |
 * | 700 quiet | 35 to 50 % | 14 to 40 s | 2 to 6 s | 50 to 60 % | 2 to 5 % |
 * | 980 quiet | 20 to 30 % | half not within the minute | 2 to 6 s, with twenty 2 to 14 s | 70 to 80 % | 4 to 12 % |
 *
 * - The first look is no better with wishes, since nobody has asked before it.
 * - The lists: 100 % at 500 and at 700 (a round of 12 to 14 s), 95 % after a restart, 50 to 65 % at 980, in both jobs alike.
 * - An instance just started is in the list after 1 to 2 rounds: 8 to 18 s at 500, 13 to 28 s at 700, 20 to 60 s at 980.
 * - The pages that nobody opened grow older with wishes: a tenth at 500 and a fifth at 980 with twenty people.
 * - The wishes cost PostgreSQL less than a twentieth of the platform's time.
 *
 * What would show that the wishes are not worth their table, any one of these:
 * - Without them the pages at 700 are not shown for less than 10 % of the time.
 * - With them the time not shown at 700 falls by less than half.
 * - With them the lists lose more than 5 points at 500 or 700, or the median of a start grows by more than a fifth.
 *
 * Where lists and opened pages hold: 95 % of the answers of both lists, and opened pages shown for 95 % of the time. Expected at 500 and at
 * 700 quiet, and at 980 not because of the lists, whose round must stay under 15 s; that is reached at about 790 (derived).
 *
 * The times of the statements are elapsed times inside PostgreSQL, so they hold the waiting for a core, a lock and the disk. The driver, its
 * calls of `psql` and Docker run on the same four cores.
 */
import { execFile } from "node:child_process";
import { createHash, randomUUID } from "node:crypto";
import { readFile } from "node:fs/promises";
import { availableParallelism, cpus, totalmem } from "node:os";
import { setTimeout as pause } from "node:timers/promises";
import { promisify } from "node:util";

const pace = process.argv[2] ?? "wishes";
const origin = "http://127.0.0.1:3000";
const steps = [{ size: 500, restart: false }, { size: 500, restart: true }, { size: 700, restart: false }, { size: 980, restart: false }] as const;
const people = [5, 20] as const;
const longOnes = 20;
const phaseMs = 180_000;
/** How long a person stays at a page, and when a page that is there is read again. */
const stayMs = 60_000;
const followMs = 5_000;
const freshEveryMs = 20_000;
const requestLimitMs = 30_000;
const beganMs = performance.now();
/** After this no phase begins, so that the tables are printed before the job is cut off. */
const lastPhaseMs = 60 * 60_000;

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
/** An answer without an instance is asked for again under the same start ID, as a client does. */
async function start({ processId, version }: Model, initialVariables: readonly object[], refused: (told: string) => void = (told_) => { leftOut.push(told_); }): Promise<Readonly<{ id: string; ms: number }>> {
  const path = `/api/v1/definitions/${processId}/versions/${String(version)}/starts/${randomUUID()}`;
  const from = performance.now();
  for (let asked = 1; ; asked += 1) {
    const answer = await request("PUT", path, { initialVariables }).catch((error: unknown) => ({ status: 0, body: String(error) }) as Pick<Answer, "status" | "body">);
    const id = answer.body?.instance?.processInstanceId;
    if (answer.status >= 200 && answer.status < 300 && typeof id === "string") return { id, ms: performance.now() - from };
    const what = `start of ${processId} answered ${String(answer.status)} ${JSON.stringify(answer.body).slice(0, 200)}`;
    if (asked === 10) throw new Error(`${what} ten times`);
    refused(`${what}, asked again`);
    await pause(1_000);
  }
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
  readonly name: string; readonly tasks: Seen; readonly incidents: Seen;
  /** The first look of each person at an instance nobody opened before, and every look after the page was there for the first time. */
  readonly firstLook: Seen; readonly following: Seen;
  /** For the pages that were not there at the first look: after how many seconds of their own asking they were, and how many never. */
  readonly cameAfter: number[]; never: number;
  /** How long people stayed at a page, how long of it the page was not shown, and how much of that after it was there for the first time. */
  stayedMs: number; missingMs: number; missingAgainMs: number;
  /** In how many seconds an instance started in this phase was in the list of tasks. */
  readonly listedAfter: number[];
  readonly starts: number[]; readonly claims: number[]; readonly completions: number[]; readonly failed: Record<string, number>;
  /** How often a person wanted to take a task, and how often the list was there, without which no task can be taken. */
  turns: number; possible: number;
  statements: readonly Statement[]; readonly statementTotals: Map<string, readonly [calls: number, ms: number]>;
  /** By container, in microseconds, and the length of the time they were counted in. */
  readonly used: Map<string, number>; readonly waitedForCore: Map<string, number>; countedMs: number; machineBusyMs: number;
  /** Rounds that ended in the phase, by list: how long from the first reading to the last. */
  readonly rounds: { readonly tasks: Map<string, number>; readonly incidents: Map<string, number> };
  /** By sample: open instances whose page is older than 30 s or was never read, and the oldest one. */
  readonly tooOld: number[]; readonly oldestPage: number[];
  readonly memory: Map<string, number[]>; readonly processor: Map<string, number[]>; readonly busy: Map<string, number[]>;
}
type Statement = Readonly<{ calls: number; ms: number; planMs: number; rows: number; share: number; text: string }>;
const phases: Phase[] = [];
const leftOut: string[] = [];

const waiting: string[] = [];
const long: string[] = [];
/** The instances that somebody has opened, and the ones just started that no list has shown yet. */
const opened = new Set<string>();
const unlisted = new Map<string, Readonly<{ phase: Phase; startedMs: number }>>();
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

// Only the platform keeps its data here; Temporal has a database of its own. `bpmn_admin` is this driver.
const statementsFrom = `FROM pg_stat_statements AS s JOIN pg_roles AS r ON r.oid = s.userid`;
const topSql = `SELECT s.calls, s.total_exec_time + s.total_plan_time, s.total_plan_time, s.rows,
  100 * (s.total_exec_time + s.total_plan_time) / sum(s.total_exec_time + s.total_plan_time) OVER (), left(regexp_replace(s.query, '\\s+', ' ', 'g'), 6000)
  ${statementsFrom} WHERE r.rolname <> 'bpmn_admin' ORDER BY 2 DESC LIMIT 5`;
// The read of a page looks for its wish as well and is not counted among the wishes' own statements.
const statementTotalsSql = `SELECT r.rolname, sum(s.calls), sum(s.total_exec_time + s.total_plan_time) ${statementsFrom} GROUP BY 1
  UNION ALL SELECT 'writes and looks for wishes', coalesce(sum(s.calls), 0), coalesce(sum(s.total_exec_time + s.total_plan_time), 0) ${statementsFrom}
  WHERE r.rolname <> 'bpmn_admin' AND s.query LIKE '%operate_reading_wishes%' AND s.query NOT LIKE '%wished_at_epoch_ms%'`;

/** The counters of a container's control group, read on the host so that the reading costs the container nothing. */
async function counters(id: string): Promise<Readonly<{ used: number; waited: number }> | null> {
  for (const folder of [`/sys/fs/cgroup/system.slice/docker-${id}.scope`, `/sys/fs/cgroup/docker/${id}`]) {
    try {
      const used = Number(/^usage_usec (\d+)$/mu.exec(await readFile(`${folder}/cpu.stat`, "utf8"))?.[1]);
      const pressure = await readFile(`${folder}/cpu.pressure`, "utf8").catch(() => "");
      return { used, waited: Number(/^some .*total=(\d+)$/mu.exec(pressure)?.[1] ?? Number.NaN) };
    } catch { /* the other place, or a container that is just restarting */ }
  }
  return null;
}
const machineBusyMs = () => cpus().reduce((sum, { times }) => sum + times.user + times.nice + times.sys + times.irq, 0);
const serviceOf = (container: string) => container.replace(/^bpmn-lean-evaluation-/u, "").replace(/-1$/u, "");

const push = (map: Map<string, number[]>, key: string, value: number) => { map.set(key, [...map.get(key) ?? [], value]); };
const megabytes = (text: string) => { const [, value, unit] = /^([\d.]+)([KMG]?)i?B$/u.exec(text) ?? []; return Number(value) * ({ K: 1 / 1_024, M: 1, G: 1_024 }[unit ?? ""] ?? 0); };

async function phase(name: string, persons: number, ms: number, during?: () => Promise<void>): Promise<void> {
  if (performance.now() - beganMs > lastPhaseMs) { leftOut.push(`${name}: no time left`); return; }
  told("phase", name);
  const now: Phase = { name, tasks: seen(), incidents: seen(), firstLook: seen(), following: seen(), cameAfter: [], never: 0,
    stayedMs: 0, missingMs: 0, missingAgainMs: 0, listedAfter: [], starts: [], claims: [], completions: [], failed: {},
    rounds: { tasks: new Map(), incidents: new Map() }, tooOld: [], oldestPage: [], memory: new Map(), processor: new Map(), busy: new Map(),
    turns: 0, possible: 0, statements: [], statementTotals: new Map(), used: new Map(), waitedForCore: new Map(), countedMs: 0, machineBusyMs: 0 };
  phases.push(now);
  const containers = (await docker("ps", "--no-trunc", "--format", "{{.ID}}\t{{.Names}}")).trimEnd().split("\n").map((line) => line.split("\t") as [string, string]);
  const last = new Map<string, Awaited<ReturnType<typeof counters>>>();
  const countProcessors = async () => {
    for (const [id, container] of containers) {
      const read = await counters(id);
      if (read === null) continue;
      const before = last.get(id);
      last.set(id, read);
      if (before == null) continue;
      // A restarted container counts from zero again.
      const since = (value: number, earlier: number) => value >= earlier ? value - earlier : value;
      const service = serviceOf(container);
      now.used.set(service, (now.used.get(service) ?? 0) + since(read.used, before.used));
      now.waitedForCore.set(service, (now.waitedForCore.get(service) ?? 0) + since(read.waited, before.waited));
    }
  };
  await psql("SELECT pg_stat_statements_reset()").catch((error: unknown) => { leftOut.push(`${name}, statements: ${String(error).slice(0, 200)}`); });
  await countProcessors();
  const [countedFrom, busyFrom] = [performance.now(), machineBusyMs()];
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
  /** One person: opens an instance nobody opened before, stays, and goes on to the next one. */
  const person = async (place: number) => {
    await pause(stayMs * place / persons);
    while (until - performance.now() > stayMs / 4) {
      const id = pick([...waiting, ...long].filter((each) => !opened.has(each) && !unlisted.has(each)));
      if (id === undefined) { count("no instance left that nobody opened"); return; }
      opened.add(id);
      const openedMs = performance.now();
      const leavesMs = Math.min(openedMs + stayMs, until);
      let [failures, wasThere, isFirst] = [0, false, true];
      let missingSinceMs: number | null = openedMs;
      const settle = (untilMs: number) => {
        if (missingSinceMs === null) return;
        now.missingMs += untilMs - missingSinceMs;
        if (wasThere) now.missingAgainMs += untilMs - missingSinceMs;
        missingSinceMs = null;
      };
      while (performance.now() < leavesMs) {
        const answer = await pageOf(id);
        const answeredMs = Math.min(performance.now(), leavesMs);
        const isThere = answer?.status === 200;
        if (isFirst) note(now.firstLook, answer);
        else if (wasThere) note(now.following, answer);
        if (isThere) {
          settle(answeredMs);
          if (!wasThere && !isFirst) now.cameAfter.push(answeredMs - openedMs);
          wasThere = true;
        } else missingSinceMs ??= answeredMs;
        isFirst = false;
        failures = isThere ? 0 : failures + 1;
        await pause(Math.max(0, Math.min(isThere ? followMs : Math.min(1_000 * 2 ** failures, 8_000), leavesMs - performance.now())));
      }
      settle(leavesMs);
      now.stayedMs += leavesMs - openedMs;
      if (!wasThere) now.never += 1;
    }
  };
  await Promise.all([
    ...Array.from({ length: persons }, async (_, place) => { await person(place).catch((error: unknown) => { count(`a person: ${String(error).slice(0, 160)}`); }); }),
    during?.().catch((error: unknown) => { leftOut.push(`${name}: ${String(error)}`); }),
    every(2_000, async () => {
      const [tasks, incidents] = await Promise.all([get("/api/v1/work-tasks"), get("/api/v1/incidents")]);
      note(now.tasks, tasks);
      note(now.incidents, incidents);
      if (tasks?.status !== 200) return;
      taskList = tasks.body.tasks;
      for (const { task } of taskList) {
        const started = unlisted.get(task.id.processInstanceId);
        if (started === undefined) continue;
        unlisted.delete(task.id.processInstanceId);
        started.phase.listedAfter.push(performance.now() - started.startedMs);
      }
    }),
    every(freshEveryMs, async () => {
      const { id } = await start(models.waiting, again, count);
      unlisted.set(id, { phase: now, startedMs: performance.now() });
      waiting.push(id);
    }),
    every(2_500, async () => { now.starts.push((await start(models.short, [], count)).ms); }),
    every(2_000, countProcessors),
    every(1_500, async () => {
      now.turns += 1;
      const entry = pick(taskList.filter(({ claim, task: { id } }) => claim === null && !taken.has(JSON.stringify(id)) && !long.includes(id.processInstanceId)));
      if (entry === undefined) { count("no free task in the last list"); return; }
      const { id } = entry.task;
      taken.add(JSON.stringify(id));
      const claimed = await request("PUT", `/api/v1/work-tasks/${encodeURIComponent(id.processInstanceId)}/${encodeURIComponent(id.elementId)}/${String(id.activation)}/claim`, { actionId: randomUUID(), expectedGeneration: entry.claimGeneration });
      const listMissing = claimed.status === 503 && ["workSnapshotUnavailable", "listCeilingExceeded"].includes(claimed.body?.error?.code);
      if (!listMissing) now.possible += 1;
      if (claimed.status !== 200 && claimed.status !== 201) { failed("claim", claimed); return; }
      now.claims.push(claimed.ms);
      const from = performance.now();
      const path = `/api/v1/work-task-completions/${randomUUID()}`;
      for (;;) {
        const done = await request("PUT", path, { taskId: id, expectedClaimGeneration: claimed.body.claim.generation, submittedValues: [{ key: "again", value: { kind: "boolean", value: true } }] });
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
        const service = serviceOf(container!);
        push(now.memory, service, megabytes(usage!.split(" / ")[0]!));
        push(now.processor, service, Number(processor!.replace("%", "")));
      }
    }),
  ]);
  await countProcessors();
  [now.countedMs, now.machineBusyMs] = [performance.now() - countedFrom, machineBusyMs() - busyFrom];
  try {
    now.statements = (await psql(topSql)).map(([calls, ms_, planMs, rows, share, text]) => ({ calls: Number(calls), ms: Number(ms_), planMs: Number(planMs), rows: Number(rows), share: Number(share), text: text! }));
    for (const [role, calls, ms_] of await psql(statementTotalsSql)) now.statementTotals.set(role!, [Number(calls), Number(ms_)]);
    for (const { text } of now.statements) told("statement", text);
  } catch (error: unknown) { leftOut.push(`${name}, statements: ${String(error).slice(0, 200)}`); }
  told("codes", { tasks: now.tasks.codes, incidents: now.incidents.codes, firstLook: now.firstLook.codes, following: now.following.codes, failed: now.failed });
  told("rounds in ms", { tasks: [...now.rounds.tasks.values()], incidents: [...now.rounds.incidents.values()], pagesTooOld: now.tooOld });
}

// ---- the run

const cores = availableParallelism();
/** The jobs may run on machines of different speed, so a fixed piece of work is timed before anything else begins to ask for the cores. */
function fixedWorkMs(): number {
  const from = performance.now();
  let value = 1;
  for (let round = 0; round < 300_000_000; round += 1) value = (Math.imul(value, 1_103_515_245) + 12_345) | 0;
  return value === 0 ? Number.NaN : performance.now() - from;
}
told("machine", { pace, cores, memoryGb: Math.round(totalmem() / 2 ** 30), processor: cpus()[0]?.model, fixedWorkMs: Math.round(fixedWorkMs()) });
await psql("CREATE EXTENSION IF NOT EXISTS pg_stat_statements").catch((error: unknown) => { leftOut.push(`statements: ${String(error).slice(0, 200)}`); });
const models = { waiting: await deploy("waiting"), long: await deploy("long"), short: await deploy("short") };

const again = [{ name: "again", value: { kind: "boolean", value: true } }];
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
const open = () => waiting.length + long.length;
for (const [index, { size, restart }] of steps.entries()) {
  // The instances started during the phases count toward the size.
  const phasesAtSize = people.length * steps.slice(index).filter((step) => step.size === size).length;
  const missing = size - open() - phasesAtSize * Math.ceil(phaseMs / freshEveryMs);
  if (missing > 0) await startMany(missing, models.waiting, again, waiting);
  await until(`the list of tasks holds all ${String(open())}`, 180_000, async () => {
    const { status, body } = await request("GET", "/api/v1/work-tasks");
    return status === 200 && body.tasks.length >= open() && body.unread === undefined;
  });
  if (index === 0) told("Events of three long histories", await Promise.all(long.slice(0, 3).map(eventsOf)).catch(String));
  // The round this list came from began while instances were still being started.
  await pause(20_000);
  for (const persons of people) {
    await phase(`${String(size)} ${restart ? "after a restart" : "quiet"}, ${String(persons)} people`, persons, phaseMs, !restart ? undefined : async () => {
      const from = performance.now();
      await docker("compose", "restart", "bpmn-worker");
      while ((await docker("compose", "ps", "--format", "{{.Health}}", "bpmn-worker")).trim() !== "healthy") await pause(500);
      told("the engine's Worker was back after s", seconds(performance.now() - from));
    });
  }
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
for (const each of phases) for (const [what, of] of [["tasks", each.tasks], ["incidents", each.incidents], ["page, first look", each.firstLook], ["page, following looks", each.following]] as const) {
  console.log(`| ${each.name} | ${what} | ${String(of.answered)} of ${String(of.answered + of.refused)} | ${seconds(at(of.ages, 0.5))} | ${seconds(at(of.ages, 1))} | ${pair(of.times, 0.95)} | ${whole(of.bytes / 1_024)} | ${String(of.entries)} | ${String(of.withUnread)} |`);
}
const share = (part: number, all: number) => all === 0 ? "-" : (100 * part / all).toFixed(1);
const holds = (part: number, all: number) => all > 0 && part / all >= 0.95;
console.log(`\n## ${pace}: the page of an instance that somebody opens\n`);
console.log("| Phase | Opened | There at once % | Else there after s, median, p95, most | Never in its minute | Time not shown % | of it after it was there % | Following looks without a page |\n|---|---|---|---|---|---|---|---|");
for (const { name, firstLook, following, cameAfter, never, stayedMs, missingMs, missingAgainMs } of phases) {
  const all = firstLook.answered + firstLook.refused;
  console.log(`| ${name} | ${String(all)} | ${share(firstLook.answered, all)} | ${[0.5, 0.95, 1].map((part) => seconds(at(cameAfter, part))).join(", ")} | ${String(never)} | ${share(missingMs, stayedMs)} | ${share(missingAgainMs, stayedMs)} | ${String(following.refused)} of ${String(following.answered + following.refused)} |`);
}
console.log(`\n## ${pace}: does it hold 95 %, and how soon a new instance is in the list\n`);
console.log("| Phase | List of tasks | List of incidents | Opened pages | New instances listed | after s, median, most |\n|---|---|---|---|---|---|");
for (const each of phases) {
  const list = ({ answered, refused }: Seen) => `${share(answered, answered + refused)} % ${holds(answered, answered + refused) ? "yes" : "no"}`;
  const started = each.listedAfter.length + [...unlisted.values()].filter(({ phase: of }) => of === each).length;
  console.log(`| ${each.name} | ${list(each.tasks)} | ${list(each.incidents)} | ${share(each.stayedMs - each.missingMs, each.stayedMs)} % ${holds(each.stayedMs - each.missingMs, each.stayedMs) ? "yes" : "no"} | ${String(each.listedAfter.length)} of ${String(started)} | ${[0.5, 1].map((part) => seconds(at(each.listedAfter, part))).join(", ")} |`);
}
console.log(`\n## ${pace}: rounds and commands\n`);
console.log("| Phase | Task rounds: number, median s, longest s | Incident rounds | Pages over 30 s, median, most | Oldest page, s | Start ms, median, p95 | Claims: wanted, possible, done | Claim ms | Completions | Completion ms |\n|---|---|---|---|---|---|---|---|---|---|");
for (const each of phases) {
  const round = (from: Map<string, number>) => `${String(from.size)}, ${seconds(at([...from.values()], 0.5))}, ${seconds(at([...from.values()], 1))}`;
  console.log(`| ${each.name} | ${round(each.rounds.tasks)} | ${round(each.rounds.incidents)} | ${pair(each.tooOld, 1)} | ${seconds(at(each.oldestPage, 1))} | ${pair(each.starts, 0.95)} | ${String(each.turns)}, ${String(each.possible)}, ${String(each.claims.length)} | ${pair(each.claims, 0.95)} | ${String(each.completions.length)} | ${pair(each.completions, 0.95)} |`);
}
console.log(`| without the recovery Worker | - | - | - | - | ${pair(alone, 0.95)} | - | - | - | - |`);
console.log(`\nThe recovery Worker stopped in ${stoppedAfter} s.`);
console.log(`\n## ${pace}: processes\n`);
console.log("| Phase | Process | Memory MB, median, most | Processor %, median, most | Busy connections, median, most |\n|---|---|---|---|---|");
for (const each of phases) for (const [service, memory] of each.memory) {
  const busy = each.busy.get({ "platform-api": "bpmn-platform-api", "platform-recovery-worker": "bpmn-platform-recovery-worker" }[service] ?? "");
  console.log(`| ${each.name} | ${service} | ${pair(memory, 1)} | ${pair(each.processor.get(service) ?? [], 1)} | ${busy === undefined ? "-" : pair(busy, 1)} |`);
}
console.log(`\n## ${pace}: who had the ${String(cores)} cores\n`);
console.log("| Phase | Process | Cores used, mean | Share of the machine % | Wanted a core and had none, % of the time |\n|---|---|---|---|---|");
for (const each of phases) {
  const line = (process_: string, usedCores: number, waited: number) => { console.log(`| ${each.name} | ${process_} | ${usedCores.toFixed(2)} | ${whole(100 * usedCores / cores)} | ${whole(waited)} |`); };
  const sum = [...each.used.values()].reduce((all, one) => all + one, 0) / 1_000 / each.countedMs;
  const busy = each.machineBusyMs / each.countedMs;
  for (const [service, usec] of [...each.used].toSorted(([, left], [, right]) => right - left)) line(service, usec / 1_000 / each.countedMs, 100 * (each.waitedForCore.get(service) ?? Number.NaN) / 1_000 / each.countedMs);
  line("this driver, psql's start and Docker", busy - sum, Number.NaN);
  line("nobody", cores - busy, Number.NaN);
}
console.log(`\n## ${pace}: the five most expensive statements of the platform\n`);
console.log("| Phase | Statement | Tables | Calls | Time, s | of it planning, s | Share % | ms each | Rows each |\n|---|---|---|---|---|---|---|---|---|");
for (const each of phases) {
  for (const { text, calls, ms, planMs, rows, share } of each.statements) {
    const tables = [...new Set([...text.matchAll(/bpmn_platform(?:_meta)?\.(\w+)/gu)].map(([, table]) => table))].slice(0, 5).join(", ");
    console.log(`| ${each.name} | ${text.slice(0, 110).replaceAll("|", "/")} | ${tables} | ${String(calls)} | ${seconds(ms)} | ${seconds(planMs)} | ${whole(share)} | ${(ms / calls).toFixed(2)} | ${(rows / calls).toFixed(1)} |`);
  }
  for (const [role, [calls, ms]] of each.statementTotals) console.log(`| ${each.name} | all of ${role === "bpmn_admin" ? "this driver" : role} | - | ${String(calls)} | ${seconds(ms)} | - | - | ${(ms / calls).toFixed(2)} | - |`);
}
console.log("\nLeft out or failed:");
for (const line of leftOut) console.log(`- ${line}`);
for (const each of phases) for (const [what, count] of Object.entries(each.failed)) console.log(`- ${each.name}: ${String(count)} x ${what}`);
told("end");
process.exit(phases.length === people.length * steps.length ? 0 : 1);
