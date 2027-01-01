// The near look of the design: real Workflows step 35 times a second and write the time of each step into a search attribute, and every 5 seconds
// Temporal's list is asked for what stepped and what ended in the last 35, beside <open> waiting Workflows and up to <closed> ended ones.
// Those are copies, filled in by SQL, of one row that the server wrote itself: its list reads nothing else.
// A step counts as listed at the commit of its row in PostgreSQL, which the list is read from. usage: near-look.mjs <open> <closed at most> <seconds>
import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { createRequire } from "node:module";
import { fileURLToPath } from "node:url";

const host = createRequire(new URL("../packages/temporal-host/package.json", import.meta.url));
const { Client, Connection } = host("@temporalio/client");
const { NativeConnection, Worker } = host("@temporalio/worker");
const { temporal } = createRequire(host.resolve("@temporalio/client"))("@temporalio/proto");
const pg = createRequire(new URL("../platform/foundation/postgresql-runtime/package.json", import.meta.url))("pg");

const [open, closedAtMost, seconds] = process.argv.slice(2).map(Number);
const endsAt = Date.now() + seconds * 1_000;
const quick = open < 100_000;
/** Only where the closed ones do not need the room: every index the server has, each form of the attribute, and the price of a step. */
const whole = closedAtMost === 0;
const plan = quick
  ? { fillMs: 30_000, pool: 300, blocks: "TWWT", blockMs: 8_000, settleMs: 3_000, gapMs: 9_000, loadMs: 60_000, farMs: 20_000 }
  : { fillMs: 7 * 60_000, pool: 2_000, blocks: "TWWTWTTW", blockMs: 25_000, settleMs: 11_000, gapMs: 45_000, loadMs: whole ? 8 * 60_000 : 6 * 60_000, farMs: 60_000 };
const startsPerSecond = 5;
/** When an instance steps after its start, the last time to end: with the start seven steps, the fourth within the 5 seconds in which no new time is written. */
const course = [1, 2, 2 + 3_000 / plan.gapMs, 3, 4, 5].map((gaps) => Math.round(gaps * plan.gapMs));
const nearWindowMs = 35_000;
const farWindowMs = 300_000;
const table = "executions_visibility";

let label = `${open} open, at most ${closedAtMost} closed`;
const tell = (text) => { console.log(`READING ${label}: ${text}`); };
const bar = (name, holds, figures) => { console.log(`BAR ${label}${quick ? " (too small to decide, shows that the trial works)" : ""}: ${name}: ${holds ? "HOLDS" : "FALLS"}: ${figures}`); };
const pause = (ms) => new Promise((resolve) => { setTimeout(resolve, Math.max(0, ms)); });
const until = async (time) => { await pause(time - Date.now()); };
const named = (text) => `bpmn-process-sha256:${createHash("sha256").update(text).digest("hex")}`;
const iso = (ms) => new Date(ms).toISOString();
const at = (sorted, share) => sorted[Math.min(sorted.length - 1, Math.floor(sorted.length * share))];
const ascending = (times) => times.toSorted((a, b) => a - b);
const shown = (times) => {
  if (times.length === 0) return "none";
  const sorted = ascending(times);
  return `half under ${at(sorted, 0.5).toFixed(1)} ms, 95 % under ${at(sorted, 0.95).toFixed(1)} ms, longest ${at(sorted, 1).toFixed(1)} ms`;
};
const percent = (share) => `${(100 * share).toFixed(2)} %`;

const database = { connectionString: "postgresql://postgres:postgres@127.0.0.1:5432/temporal_visibility" };
const db = new pg.Client(database);
await db.connect();
const rows = async (text, values = []) => (await db.query(text, values)).rows;
const connection = await Connection.connect({ address: "127.0.0.1:7233" });
const client = new Client({ connection, namespace: "default" });

/** Repeats what the server refuses until it is ready. */
async function untilReady(what, run) {
  for (let attempt = 1; ; attempt += 1) {
    try {
      const result = await run();
      if (result !== undefined) return result;
      if (attempt >= 90) throw new Error("no answer after 90 attempts");
    } catch (error) {
      if (attempt >= 90) throw new Error(`${what}: ${String(error.details ?? error)}`, { cause: error });
    }
    await pause(1_000);
  }
}

const cutOff = [];
/** One part under its own limit of time. What it has told stands, and the next one goes on. */
async function part(name, limitMs, run) {
  const limit = Math.min(limitMs, endsAt - Date.now() - 10_000);
  const began = Date.now();
  let timer;
  try {
    return await Promise.race([run(), new Promise((_, reject) => { timer = setTimeout(() => { reject(new Error(`cut off after ${(limit / 1_000).toFixed(0)} s`)); }, Math.max(0, limit)); })]);
  } catch (error) {
    cutOff.push(name);
    tell(`PART NOT MEASURED, ${name}: ${String(error.stack ?? error).slice(0, 600)}`);
    return undefined;
  } finally {
    clearTimeout(timer);
    tell(`${name} took ${((Date.now() - began) / 1_000).toFixed(0)} s`);
  }
}

// ---- The list, asked as the product asks it

const ours = `TaskQueue = "bpmn" AND WorkflowType = "runProcess"`;
const running = `${ours} AND ExecutionStatus = "Running"`;
const never = "9000-01-01T00:00:00Z";
/** Each form of the question for the steps of running instances, with a text by which its statement is found in PostgreSQL's log. */
const stepForms = {
  time: (from, to) => ({ query: `${running} AND StepTime ${to === undefined ? `>= "${iso(from)}"` : `BETWEEN "${iso(from)}" AND "${iso(to)}"`}`, sign: iso(from).slice(0, 19).replace("T", " ") }),
  ms: (from, to) => ({ query: `${running} AND StepMs ${to === undefined ? `>= ${from}` : `BETWEEN ${from} AND ${to}`}`, sign: String(from) }),
  text: (from, to) => ({ query: `${running} AND StepText ${to === undefined ? `>= "${iso(from)}"` : `BETWEEN "${iso(from)}" AND "${iso(to)}"`}`, sign: iso(from) }),
  slot: (from, to = Date.now()) => {
    const first = Math.floor(from / 5_000);
    const slots = Array.from({ length: Math.floor(to / 5_000) - first + 1 }, (_, index) => first + index);
    return { query: `${running} AND StepSlot IN (${slots.join(", ")})`, sign: String(first) };
  },
};
/**
 * Forms of the question for ends. The server reads a missing CloseTime as the end of the year 9999 (`getCoalesceCloseTimeExpr`, 1.31.2), so "from a
 * time on" alone includes all that run, and an upper edge leaves them out. That one is the form of the near look below, chosen before any was timed.
 */
const endForms = {
  "closed between that time and the year 9000": (from) => `${ours} AND CloseTime BETWEEN "${iso(from)}" AND "${never}"`,
  "closed from that time on and not running": (from) => `${ours} AND ExecutionStatus != "Running" AND CloseTime >= "${iso(from)}"`,
  "completed, closed from that time on": (from) => `${ours} AND ExecutionStatus = "Completed" AND CloseTime >= "${iso(from)}"`,
};
const [endForm] = Object.keys(endForms);
const signOfEnd = (from) => iso(from).slice(0, 19).replace("T", " ");

/** All pages of 500 of one question. */
async function ask(query) {
  const entries = [];
  const pages = [];
  let token = null;
  do {
    const began = performance.now();
    const answer = await connection.withDeadline(Date.now() + 60_000, async () => await connection.workflowService.listWorkflowExecutions({ namespace: "default", query, pageSize: 500, nextPageToken: token }));
    pages.push(performance.now() - began);
    for (const { execution, memo } of answer.executions ?? []) entries.push({ id: execution.workflowId, mark: Number(Buffer.from(memo?.fields?.changeMark?.data ?? "0").toString("utf8")) });
    token = answer.nextPageToken?.length > 0 ? answer.nextPageToken : null;
  } while (token !== null);
  return { ms: pages.reduce((sum, ms) => sum + ms, 0), pages: pages.length, entries };
}
const counted = async (query) => Number((await connection.withDeadline(Date.now() + 120_000, async () => await connection.workflowService.countWorkflowExecutions({ namespace: "default", query }))).count);

/** The same question twenty times, or for half a minute. */
async function timed(what, question) {
  const times = [];
  const began = Date.now();
  let last = { entries: [], pages: 0 };
  try {
    while (times.length < 20 && Date.now() - began < 30_000) {
      last = await ask(question());
      times.push(last.ms);
    }
  } catch (error) { tell(`${what}: NO ANSWER: ${String(error.details ?? error)}`); }
  tell(`${what}: ${last.entries.length} entries on ${last.pages} pages, asked ${times.length} times: ${shown(times)}`);
  return last;
}

/** How PostgreSQL carries out the first page of the question, as the server asks it, and how many rows it visits for it. */
async function planOf(what, query, sign) {
  for (const [name, value] of [["log_analyze", "on"], ["log_buffers", "on"], ["log_min_duration", "0"]]) await db.query(`ALTER SYSTEM SET auto_explain.${name} = '${value}'`);
  await db.query("SELECT pg_reload_conf()");
  await pause(1_500);
  const since = new Date().toISOString();
  try {
    await connection.withDeadline(Date.now() + 60_000, async () => await connection.workflowService.listWorkflowExecutions({ namespace: "default", query, pageSize: 500 }));
  } finally {
    await db.query("ALTER SYSTEM SET auto_explain.log_min_duration = '-1'");
    await db.query("SELECT pg_reload_conf()");
  }
  await pause(1_500);
  const log = execFileSync("sh", ["-c", `docker logs --since ${since} postgresql 2>&1`], { encoding: "utf8", maxBuffer: 512 * 1_024 * 1_024 });
  const entry = log.split(/(?=^.*duration: [0-9.]+ ms +plan:)/mu).filter((text) => text.includes("plan:") && text.includes(table) && text.includes("LIMIT") && text.includes(sign)).at(-1);
  if (entry === undefined) throw new Error(`no plan in the log for ${what}`);
  let visited = 0;
  let scans = false;
  for (const line of entry.split("\n")) {
    const scan = /(?:Seq|Index|Index Only|Bitmap Heap) Scan .*actual .*rows=([0-9.]+) loops=([0-9]+)/u.exec(line);
    scans = scan !== null || (scans && !/actual /u.test(line));
    if (scan !== null && !line.includes("Bitmap Index Scan")) visited += Number(scan[1]) * Number(scan[2]);
    const removed = /Rows Removed by (?:Filter|Index Recheck): ([0-9]+)/u.exec(line);
    if (scans && removed !== null) visited += Number(removed[1]);
  }
  tell(`plan of ${what}, ${visited} rows visited:`);
  for (const line of entry.split("\n").filter((text) => /duration:|cost=|Cond:|Filter:|Removed|Buffers:|Sort (?:Key|Method)|Index Searches/u.test(text))) tell(`    ${line.trim().slice(0, 400)}`);
  return visited;
}

// ---- The Worker, and one row that the server wrote

const nativeConnection = await NativeConnection.connect({ address: "127.0.0.1:7233" });
const worker = await Worker.create({
  connection: nativeConnection, namespace: "default", taskQueue: "bpmn", workflowsPath: fileURLToPath(new URL("../packages/temporal-host/near-look/workflow.mjs", import.meta.url)),
  // As the product's Worker asks (`packages/temporal-host/src/worker.ts`), and with room for every instance that steps.
  maxConcurrentWorkflowTaskPolls: 16, nonStickyToStickyPollRatio: 0.5, maxConcurrentWorkflowTaskExecutions: 100, maxCachedWorkflows: 5_000,
});
worker.run().catch((error) => { console.log(`READING ${label}: THE WORKER ENDED: ${String(error)}`); process.exit(1); });

/** What the steps of the load write: the form of the design, until the forms are compared. */
let kinds = ["time"];
const allKinds = Object.keys(stepForms);
const start = async (workflowId, written) => await client.workflow.start("runProcess", {
  taskQueue: "bpmn", workflowId, workflowIdConflictPolicy: "USE_EXISTING", args: [{ kinds: written }],
  memo: {
    intent: { protocol: "bpmn-definition-start", intentSha256: "0".repeat(64) },
    definition: { ref: { resourceName: "invoice.bpmn", sourceSha256: "0".repeat(64), processId: "invoice" }, version: 3 },
    processInstanceId: "00000000-0000-8000-8000-000000000000", changeMark: 0,
  },
});
const step = async (workflowId, asked) => await client.workflow.getHandle(workflowId).executeUpdate("step", { args: [asked] });

const template = named("template");
// The server knows a new attribute only after a while, and until then a Workflow that writes it fails again and again.
await untilReady("the attributes", async () => { for (const form of Object.values(stepForms)) await ask(form(Date.now()).query); return true; });
await untilReady("start", async () => await start(template, whole ? allKinds : ["time"]));
const written = await untilReady("the first row", async () => {
  const [row] = await rows(`SELECT search_attributes AS attributes FROM ${table} WHERE workflow_id = $1 AND status = 1`, [template]);
  return Object.keys(row?.attributes ?? {}).some((name) => name.startsWith("Datetime")) ? row.attributes : undefined;
});
tell(`the server writes the attributes as ${JSON.stringify(written)}`);

// ---- The copies

const fieldOf = (prefix, fits = () => true) => Object.entries(written).find(([name, value]) => name.startsWith(prefix) && !name.startsWith("KeywordList") && fits(value))?.[0];
const fields = { time: fieldOf("Datetime"), ...whole ? { ms: fieldOf("Int", (value) => value > 1e12), text: fieldOf("Keyword"), slot: fieldOf("Int", (value) => value < 1e12) } : {} };
if (Object.values(fields).some((name) => name === undefined)) throw new Error(`an attribute is missing: ${JSON.stringify(fields)}`);
const timeColumn = fields.time.toLowerCase();
const isoOfStep = `to_char(made.step, 'YYYY-MM-DD"T"HH24:MI:SS.MS"Z"')`;
const msOfStep = "floor(extract(epoch FROM made.step) * 1000)::bigint";
const valueOf = { time: isoOfStep, ms: msOfStep, text: isoOfStep, slot: `${msOfStep} / 5000` };
const digest = (text) => `'bpmn-process-sha256:' || encode(sha256(convert_to(${text}, 'UTF8')), 'hex')`;
/** All copies lie this far back, so that no near or far look of the trial finds one. */
const ageS = 1_200;
const ago = (text) => `timestamp '${iso(filledAt).slice(0, 23).replace("T", " ")}' - (${ageS} + ${text}) * interval '1 second'`;
const filledAt = Date.now();

async function fill() {
  await db.query(`ALTER TABLE ${table} SET (autovacuum_enabled = false)`);
  await db.query("ALTER SYSTEM SET max_wal_size = '4GB'");
  await db.query("SELECT pg_reload_conf()");
  const columns = (await rows("SELECT column_name FROM information_schema.columns WHERE table_name = $1 AND is_generated = 'NEVER' ORDER BY ordinal_position", [table])).map(({ column_name: name }) => name);
  await db.query(`CREATE UNLOGGED TABLE near_look_template AS SELECT ${columns.join(", ")} FROM ${table} WHERE workflow_id = '${template}'`);
  // The server's own Workflows stand in the same table, and the first row is one of them: 450,000 copies of it were filled in once (1 January 2027).
  const [chosen] = await rows("SELECT count(*)::int AS count, min(task_queue) AS queue, min(workflow_type_name) AS type FROM near_look_template");
  if (chosen.count !== 1 || chosen.queue !== "bpmn" || chosen.type !== "runProcess") throw new Error(`the template is not the product's: ${JSON.stringify(chosen)}`);

  const indexes = await rows("SELECT indexname, indexdef FROM pg_indexes WHERE tablename = $1", [table]);
  const usable = ["default_idx", "by_workflow_type", "by_status", "by_task_queue", "by_temporal_namespace_division"];
  // The questions can use only these; the others belong to what they do not name, and would take the room of the closed ones.
  const kept = whole ? indexes : indexes.filter(({ indexname, indexdef }) => usable.includes(indexname) || indexname.endsWith("pkey") || indexdef.includes(`(namespace_id, ${timeColumn},`));
  if (kept.length < usable.length + 2) throw new Error(`an index is missing: ${kept.map(({ indexname }) => indexname).join(",")}`);
  await db.query(`ALTER TABLE ${table} DROP CONSTRAINT ${table}_pkey`);
  for (const { indexname } of indexes) await db.query(`DROP INDEX IF EXISTS ${indexname}`);

  const hands = await Promise.all(Array.from({ length: 4 }, async () => { const hand = new pg.Client(database); await hand.connect(); return hand; }));
  const attributes = `template.search_attributes || jsonb_build_object(${Object.entries(fields).map(([kind, name]) => `'${name}', ${valueOf[kind]}`).join(", ")})`;
  const values = { workflow_id: "made.id", root_workflow_id: "made.id", run_id: "made.run", root_run_id: "made.run", status: "made.status", start_time: "made.start", execution_time: "made.start", close_time: "made.close", search_attributes: attributes };
  const copy = async (hand, from, to, { id, status, started, stepped, closed: ended }) => await hand.query(`INSERT INTO ${table} (${columns.join(", ")}) SELECT ${columns.map((name) => values[name] ?? `template.${name}`).join(", ")}
    FROM near_look_template AS template CROSS JOIN (SELECT ${id} AS id, gen_random_uuid()::text AS run, ${status} AS status, ${started} AS start, ${stepped} AS step, ${ended} AS close FROM generate_series(${from}, ${to}) AS n) AS made`);
  async function inParts(count, size, kind, more = () => true) {
    let next = 1;
    await Promise.all(hands.map(async (hand) => {
      while (next <= count && more(next - 1)) {
        const from = next;
        next = Math.min(count, from + size - 1) + 1;
        await copy(hand, from, next - 1, kind);
      }
    }));
    return next - 1;
  }
  const began = Date.now();
  // Five a second started, which is 300 a minute, and stepped last half a minute later.
  await inParts(open, 50_000, { id: digest("'open ' || n"), status: "1", started: ago("30 + n * 0.2"), stepped: ago("n * 0.2"), closed: "NULL::timestamp" });
  const free = () => Number(execFileSync("df", ["--output=avail", "-B1", "/"], { encoding: "utf8" }).trim().split("\n").at(-1));
  let why = "all that were asked for";
  // An entry of an index takes about 230 bytes, since each holds two columns of 64. Three are sorted at a time, and the log takes up to 4 GB.
  const room = (made) => {
    const perRow = 230 * (kept.length + 3);
    if (Date.now() - began > plan.fillMs) why = "the time for the fill was over";
    else if (free() - (made + open) * perRow < 9e9) why = `the disk is full, ${(free() / 1e9).toFixed(0)} GB free before the indexes`;
    else return true;
    return false;
  };
  // Each ran for an hour and wrote its time at its end. One in twenty is an earlier Run of a chain that is open.
  const closed = closedAtMost === 0 ? 0 : await inParts(closedAtMost, quick ? 10_000 : 200_000, {
    id: `CASE WHEN n % 20 = 0 THEN ${digest(`'open ' || (n / 20 % ${open} + 1)`)} ELSE ${digest("'closed ' || n")} END`, status: "CASE WHEN n % 20 = 0 THEN 6 ELSE 2 END",
    started: ago("3600 + n * 0.2"), stepped: ago("n * 0.2"), closed: ago("n * 0.2"),
  }, room);
  label = `${open} open, ${closed} closed`;
  tell(`rows filled in after ${((Date.now() - began) / 1_000).toFixed(0)} s: ${closed} closed of ${closedAtMost} asked for: ${why}`);
  const definitions = kept.map(({ indexdef }) => indexdef);
  await Promise.all(hands.slice(0, 3).map(async (hand) => {
    await hand.query("SET maintenance_work_mem = '1GB'");
    await hand.query("SET max_parallel_maintenance_workers = 0");
    while (definitions.length > 0) await hand.query(definitions.shift());
  }));
  await Promise.all(hands.map(async (hand) => { await hand.end(); }));
  await db.query(`ALTER TABLE ${table} ADD PRIMARY KEY USING INDEX ${table}_pkey`);
  tell(`${kept.length} of ${indexes.length} indexes stand after ${((Date.now() - began) / 1_000).toFixed(0)} s`);
  await db.query(`VACUUM (ANALYZE, PARALLEL 0) ${table}`);
  await db.query(`ALTER TABLE ${table} RESET (autovacuum_enabled)`);
  await db.query("ALTER SYSTEM RESET max_wal_size");
  await db.query("SELECT pg_reload_conf()");
  await db.query("CHECKPOINT");
  const [facts] = await rows(`SELECT pg_size_pretty(pg_table_size('${table}')) AS rows, pg_size_pretty(pg_indexes_size('${table}')) AS indexes, version() AS version`);
  tell(`filled in after ${((Date.now() - began) / 1_000).toFixed(0)} s: ${JSON.stringify(facts)}`);

  // What the server itself counts must be what was filled in, or the times below are those of an almost empty list.
  const byServer = { running: await counted(running) };
  for (const kind of Object.keys(fields)) if (kind !== "slot") byServer[`running with ${kind}`] = await counted(`${stepForms[kind](86_400_000).query}`);
  const [hour] = await rows(`SELECT count(*)::int AS count FROM ${table} WHERE namespace_id = (SELECT namespace_id FROM near_look_template) AND status = 2
    AND COALESCE(close_time, '9999-12-31 23:59:59') BETWEEN ${ago("3600")} AND ${ago("0")}`);
  const closedInHour = await counted(`${ours} AND ExecutionStatus = "Completed" AND CloseTime BETWEEN "${iso(filledAt - (ageS + 3_600) * 1_000)}" AND "${iso(filledAt - ageS * 1_000)}"`);
  tell(`the server counts ${JSON.stringify(byServer)}, filled in and the template: ${open + 1}; completed in the newest hour of the closed: ${closedInHour}, in the table ${hour.count}`);
  if (Object.values(byServer).some((count) => count !== open + 1) || closedInHour !== hour.count || (closed > 0) !== (hour.count > 0)) throw new Error("THE FILL IS WRONG, nothing was measured");
  return { closed };
}
const filled = await part("the fill", plan.fillMs + 14 * 60_000, fill);
if (filled === undefined) process.exit(1);
const { closed } = filled;

// ---- At rest

const sizes = async () => (await rows(`SELECT pg_relation_size(indexrelid)::float8 AS bytes, indexdef LIKE '%(namespace_id, ${timeColumn},%' AS ours, indexname AS name
  FROM pg_stat_user_indexes JOIN pg_indexes ON indexname = indexrelname WHERE relname = '${table}'`));
const mb = (bytes) => `${(bytes / 1e6).toFixed(1)} MB`;
const sizeOfAttribute = (all) => mb(all.find((index) => index.ours).bytes);
const sizesAtRest = await sizes();
tell(`the index of the attribute takes ${sizeOfAttribute(sizesAtRest)}, all ${sizesAtRest.length} together ${mb(sizesAtRest.reduce((sum, { bytes }) => sum + bytes, 0))}`);

const endsVisited = [];
await part("the questions at rest", 6 * 60_000, async () => {
  await timed("at rest, statistics fresh, steps of the last 35 s", () => stepForms.time(Date.now() - nearWindowMs).query);
  const from = Date.now() - nearWindowMs;
  await planOf("the steps at rest, statistics fresh", stepForms.time(from).query, stepForms.time(from).sign);
  for (const [name, form] of Object.entries(endForms)) {
    await timed(`at rest, ends, "${name}"`, () => form(Date.now() - nearWindowMs));
    const since = Date.now() - nearWindowMs;
    const visited = await planOf(`the ends at rest, "${name}"`, form(since), signOfEnd(since));
    if (name === endForm) endsVisited.push({ when: "at rest", visited, expected: 0 });
  }
  // Ends in the midst of the closed copies: here the window holds some, and every older one lies behind it.
  if (closed > 0) {
    const since = filledAt - (ageS + 60) * 1_000;
    const query = endForms[endForm](since);
    const { entries } = await timed("at rest, ends of the newest minute of the closed copies", () => query);
    endsVisited.push({ when: "the newest minute of the copies", visited: await planOf("these ends", query, signOfEnd(since)), expected: entries.length });
  }
});

/** A window that holds about as many as the far look at 33 steps a second where every step is another instance's. */
const many = { to: filledAt - (ageS + Math.floor(open * 0.01)) * 1_000 };
many.from = many.to - Math.min(2_000, Math.floor(open * 0.02)) * 1_000;
await part("ten thousand steps in one window", 4 * 60_000, async () => {
  for (const kind of Object.keys(fields)) {
    const { query, sign } = stepForms[kind](many.from, many.to);
    await timed(`${(many.to - many.from) / 1_000 * 5} steps in one window, asked by "${kind}"`, () => query);
    await planOf(`its first page, by "${kind}"`, query, sign);
  }
});

const pool = Array.from({ length: whole ? plan.pool : 0 }, (_, index) => named(`pool ${index}`));
await part("one step at rest", 4 * 60_000, async () => {
  for (const id of pool) await start(id, ["time"]);
  // Until every start has left the window, that of the template as well.
  await pause(nearWindowMs + 10_000);
  const [one] = pool.length === 0 ? [template] : pool;
  const before = await ask(stepForms.time(Date.now() - nearWindowMs).query);
  await step(one, { kinds: ["time"] });
  await pause(5_000);
  const from = Date.now() - nearWindowMs;
  const after = await ask(stepForms.time(from).query);
  const visited = await planOf("the steps where one of all stepped", stepForms.time(from).query, stepForms.time(from).sign);
  bar(`one step among ${pool.length} real and ${open} copied instances at rest costs one entry`, before.entries.length === 0 && after.entries.length === 1 && after.entries[0].id === one,
    `${before.entries.length} entries before, ${after.entries.length} after it, ${visited} rows visited, ${after.ms.toFixed(1)} ms`);
});

// ---- The price of a step: blocks with the attribute (W) and with the mark of today alone (T)

const cpuMs = () => Number(/usage_usec (\d+)/u.exec(execFileSync("docker", ["exec", "postgresql", "cat", "/sys/fs/cgroup/cpu.stat"], { encoding: "utf8" }))[1]) / 1_000;
async function costs() {
  const [upserts] = await rows(`SELECT coalesce(sum(calls), 0)::float8 AS calls, coalesce(sum(total_exec_time), 0)::float8 AS ms, coalesce(sum(wal_bytes), 0)::float8 AS wal, coalesce(sum(shared_blks_dirtied), 0)::float8 AS dirtied
    FROM pg_stat_statements WHERE query LIKE 'INSERT INTO ${table} (%ON CONFLICT (namespace_id, run_id) DO UPDATE%'`);
  const [changes] = await rows(`SELECT n_tup_upd::float8 AS updates, n_tup_hot_upd::float8 AS hot FROM pg_stat_user_tables WHERE relname = '${table}'`);
  return { ...upserts, ...changes, cpu: cpuMs() };
}
if (whole) await part("the price of a step", plan.blocks.length * (plan.blockMs + plan.settleMs) + 90_000, async () => {
  await db.query("CREATE EXTENSION IF NOT EXISTS pg_stat_statements");
  const arms = { T: { name: "as today, the mark alone", times: [], cost: {} }, W: { name: "with the attribute", times: [], cost: {} } };
  let [turn, failed] = [0, 0];
  for (const letter of plan.blocks) {
    const arm = arms[letter];
    const before = await costs();
    const times = [];
    const began = Date.now();
    const asked = Array.from({ length: Math.floor(plan.blockMs * 33 / 1_000) }, async (_, index) => {
      const id = pool[turn++ % pool.length];
      await until(began + index * 1_000 / 33);
      const sent = performance.now();
      try {
        await step(id, { kinds: letter === "W" ? ["time"] : [] });
        times.push(performance.now() - sent);
      } catch { failed += 1; }
    });
    await Promise.all(asked);
    await pause(plan.settleMs);
    const after = await costs();
    for (const [name, value] of Object.entries(after)) arm.cost[name] = (arm.cost[name] ?? 0) + value - before[name];
    arm.times.push(...times);
    tell(`  block ${arm.name}: ${times.length} steps, ${shown(times)}`);
  }
  const mean = (times) => times.reduce((sum, ms) => sum + ms, 0) / times.length;
  const error = (times) => { const middle = mean(times); return times.reduce((sum, ms) => sum + (ms - middle) ** 2, 0) / times.length / times.length; };
  for (const { name, times, cost } of Object.values(arms)) {
    const each = (value, digits = 2) => (value / times.length).toFixed(digits);
    tell(`${name}: ${times.length} steps, mean ${mean(times).toFixed(2)} ms, ${shown(times)}`);
    tell(`  PostgreSQL for each step: ${each(cost.cpu)} ms of processor for all it does; for the row of the list ${each(cost.calls)} writes, ${each(cost.ms)} ms, ${each(cost.wal, 0)} bytes of log, ${each(cost.dirtied)} pages made dirty; ${cost.updates} rows changed, ${cost.hot} of them without touching an index`);
  }
  const [today, wanted] = [arms.T.times, arms.W.times];
  const byMean = mean(wanted) - mean(today);
  const byMedian = at(ascending(wanted), 0.5) - at(ascending(today), 0.5);
  const spread = 1.96 * Math.sqrt(error(today) + error(wanted));
  bar("a step gets at most 3 ms slower", byMean <= 3 && byMedian <= 3 && failed === 0, `mean ${byMean.toFixed(2)} ms slower (95 %: ${(byMean - spread).toFixed(2)} to ${(byMean + spread).toFixed(2)}), median ${byMedian.toFixed(2)} ms, ${failed} steps failed`);
});

// ---- The load

const ledger = new Map();
const ended = new Map();
const failures = [];
let stopped = false;
/** One instance from its birth to its end; of one that is born before the load only what is left. */
async function live(name, birth) {
  const id = named(name);
  try {
    // Until the first answer tells the times, the start counts from before it was sent.
    ledger.set(id, [{ mark: 1, time: Date.now() }]);
    await start(id, kinds);
    for (const [index, offset] of course.entries()) {
      if (birth + offset < Date.now()) continue;
      await until(birth + offset);
      if (stopped) return;
      const last = index === course.length - 1;
      const steps = await step(id, { kinds, last });
      ledger.set(id, steps);
      if (last) ended.set(id, steps.at(-1).time);
    }
  } catch (error) { failures.push(String(error.cause ?? error)); }
}

const versions = new Map();
const { Memo } = temporal.api.common.v1;
/** When the rows of the last 20 seconds were committed: what the list can show, and since when. */
async function sample(hand, condition, values) {
  const { rows: found } = await hand.query(`SELECT workflow_id AS id, memo, (extract(epoch FROM pg_xact_commit_timestamp(xmin)) * 1000)::float8 AS at FROM ${table} WHERE ${condition}`, values);
  for (const { id, memo, at: committed } of found) {
    const mark = Number(Buffer.from(Memo.decode(memo).fields.changeMark.data).toString("utf8"));
    const known = versions.get(id) ?? new Map();
    if (!known.has(mark)) known.set(mark, committed);
    versions.set(id, known);
  }
}

const reserveMs = (quick ? 130 : 210) * 1_000;
const warmUpMs = 1_000 * course.at(-1) * startsPerSecond / 1_000 / 30 + 5_000;
const loadMs = Math.min(plan.loadMs, endsAt - Date.now() - reserveMs - warmUpMs - nearWindowMs - 20_000);
const looks = { near: [], far: [] };
const seen = { near: new Map(), far: new Map() };
const endsSeen = new Set();
async function look(kind, windowMs) {
  const began = Date.now();
  try {
    const steps = await ask(stepForms.time(began - windowMs).query);
    const ends = await ask(endForms[endForm](began - windowMs));
    for (const { id, mark } of [...steps.entries, ...ends.entries]) seen[kind].set(id, Math.max(mark, seen[kind].get(id) ?? 0));
    for (const { id } of ends.entries) endsSeen.add(id);
    return { ms: Date.now() - began, stepsMs: steps.ms, endsMs: ends.ms, entries: steps.entries.length + ends.entries.length, pages: steps.pages + ends.pages };
  } catch (error) {
    failures.push(`a ${kind} look: ${String(error.details ?? error)}`);
    return { ms: Infinity, stepsMs: Infinity, endsMs: Infinity, entries: 0, pages: 0 };
  }
}
await part("the near look under load", warmUpMs + nearWindowMs + plan.loadMs + 120_000, async () => {
  if (loadMs < plan.loadMs / 3) throw new Error(`only ${(loadMs / 1_000).toFixed(0)} s are left for the load`);
  const born = Date.now() + warmUpMs;
  const before = Math.ceil(course.at(-1) / 1_000 * startsPerSecond);
  // Instances in the midst of their course, thirty a second, and from `born` on five new ones a second.
  for (let index = 1; index <= before; index += 1) void until(Date.now() + index * 1_000 / 30).then(() => live(`before ${index}`, born - index * 1_000 / startsPerSecond));
  void (async () => { for (let index = 0; !stopped; index += 1) { await until(born + index * 1_000 / startsPerSecond); void live(`load ${index}`, Date.now()); } })();

  const from = born + nearWindowMs;
  const measured = { from, to: from + loadMs };
  const sampling = async () => {
    const hand = new pg.Client(database);
    await hand.connect();
    const [{ id: namespace }] = (await hand.query("SELECT namespace_id AS id FROM near_look_template")).rows;
    for (let next = from - 5_000; next < measured.to + 15_000; next += 2_000) {
      await until(next);
      await sample(hand, `namespace_id = $1 AND ${timeColumn} >= (now() AT TIME ZONE 'utc') - interval '20 seconds'`, [namespace]);
    }
    await hand.end();
  };
  let behind = 0;
  const looking = async (kind, windowMs, everyMs) => {
    for (let next = from; next < measured.to; next += everyMs) {
      await until(next);
      if (kind === "near" && Date.now() - next > 1_000) behind += 1;
      looks[kind].push(await look(kind, windowMs));
    }
  };
  const asking = async () => {
    await Promise.all([looking("near", nearWindowMs, 5_000), looking("far", farWindowMs, plan.farMs)]);
    await until(measured.to + 6_000);
    await look("near", nearWindowMs);
    await look("far", farWindowMs);
  };
  await Promise.all([asking(), sampling()]);

  const steps = [...ledger].flatMap(([id, all]) => all.map((one) => ({ id, ...one }))).filter(({ time }) => time >= measured.from && time < measured.to);
  const perSecond = steps.length / (loadMs / 1_000);
  const loaded = quick || perSecond >= 33;
  tell(`load: ${steps.length} steps in ${(loadMs / 1_000).toFixed(0)} s, ${perSecond.toFixed(1)} a second${loaded ? "" : ": TOO FEW, the bars on looks and steps say nothing"}; ${failures.length} failures${failures.length === 0 ? "" : `, the first: ${failures[0]}`}`);
  const doubt = loaded ? "" : "; THE LOAD WAS TOO SMALL";
  for (const [kind, all] of Object.entries(looks)) {
    const most = Math.max(...all.map(({ entries }) => entries));
    tell(`${all.length} ${kind} looks: ${shown(all.map(({ ms }) => ms))}; the steps alone: ${shown(all.map(({ stepsMs }) => stepsMs))}; the ends alone: ${shown(all.map(({ endsMs }) => endsMs))}; at most ${most} entries on ${Math.max(...all.map(({ pages }) => pages))} pages`);
  }
  const slow = looks.near.filter(({ ms }) => ms > 3_000).length / looks.near.length;
  bar("a near look takes longer than 3 s in at most 5 % of cases", loaded && slow <= 0.05, `${percent(slow)} of ${looks.near.length}, ${behind} began more than 1 s late${doubt}`);

  const listedAt = ({ id, mark }) => Math.min(Infinity, ...[...versions.get(id) ?? []].filter(([shownMark]) => shownMark >= mark).map(([, committed]) => committed));
  const delays = steps.map((one) => listedAt(one) - one.time);
  const known = delays.filter(Number.isFinite);
  const late = delays.filter((ms) => ms > 5_000).length / steps.length;
  tell(`from the step to the commit of its row: ${shown(known)}; ${delays.length - known.length} steps whose row the sampling never saw within 20 s, counted as late`);
  bar("at most 1 % of the steps are listed later than 5 s after they happened", loaded && late <= 0.01, `${percent(late)} of ${steps.length}${doubt}`);

  const reached = (kind, { id, mark }) => (seen[kind].get(id) ?? 0) >= mark;
  const byFarAlone = steps.filter((one) => !reached("near", one) && reached("far", one));
  const missing = steps.filter((one) => !reached("near", one) && !reached("far", one));
  const endedThen = [...ended].filter(([, time]) => time >= measured.from && time < measured.to);
  const endsMissing = endedThen.filter(([id]) => !endsSeen.has(id)).length;
  bar("no step is missing after the far look", loaded && missing.length === 0 && endsMissing === 0, `${missing.length} of ${steps.length} steps missing, ${byFarAlone.length} found by the far look alone, ${endsMissing} of ${endedThen.length} ends missing${doubt}`);
});

// ---- Statistics, and other forms, while the load goes on

await part("the plans under load", 4 * 60_000, async () => {
  const ask35 = async (when) => {
    await timed(`statistics ${when}, steps`, () => stepForms.time(Date.now() - nearWindowMs).query);
    const from = Date.now() - nearWindowMs;
    await planOf(`the steps, statistics ${when}`, stepForms.time(from).query, stepForms.time(from).sign);
    const { entries } = await timed(`statistics ${when}, ends`, () => endForms[endForm](Date.now() - nearWindowMs));
    const since = Date.now() - nearWindowMs;
    endsVisited.push({ when: `under load, statistics ${when}`, visited: await planOf(`the ends, statistics ${when}`, endForms[endForm](since), signOfEnd(since)), expected: entries.length });
  };
  const [gathered] = await rows(`SELECT last_analyze, last_autoanalyze, last_autovacuum, n_dead_tup, n_mod_since_analyze FROM pg_stat_user_tables WHERE relname = '${table}'`);
  tell(`statistics so far: ${JSON.stringify(gathered)}`);
  if (whole) kinds = allKinds;
  const changed = Date.now();
  await ask35("from before the load");
  await db.query(`ANALYZE ${table}`);
  await ask35("fresh");
  // As after a move of the database that left them behind, or before they were ever gathered.
  await db.query(`DELETE FROM pg_statistic WHERE starelid = '${table}'::regclass`);
  await ask35("lost");
  await db.query(`ANALYZE ${table}`);
  const together = await timed("steps and ends in one question, as the last step writes the time as well", () => `${ours} AND StepTime >= "${iso(Date.now() - nearWindowMs)}"`);
  const inOne = new Set(together.entries.map(({ id }) => id));
  const apart = await ask(endForms[endForm](Date.now() - nearWindowMs + 10_000));
  tell(`of ${apart.entries.length} ends of the last 25 s, ${apart.entries.filter(({ id }) => inOne.has(id)).length} stood in the one question asked just before`);
  if (whole) {
    await until(changed + nearWindowMs + 10_000);
    for (const kind of allKinds) {
      await timed(`forms beside each other, steps asked by "${kind}"`, () => stepForms[kind](Date.now() - nearWindowMs).query);
      const { query, sign } = stepForms[kind](Date.now() - nearWindowMs);
      await planOf(`the steps by "${kind}"`, query, sign);
    }
  }
});
stopped = true;

const decisive = closed > 0 ? "" : "; without closed copies this shows only that running ones are not read";
bar("the question for ends does not read the closed entries", endsVisited.length >= 4 && endsVisited.every(({ visited, expected }) => visited <= expected + 500),
  `${endsVisited.map(({ when, visited, expected }) => `${when}: ${visited} rows visited for ${expected} ends`).join("; ")}${decisive}`);
const after = await sizes();
tell(`the index of the attribute takes ${sizeOfAttribute(after)} after the trial (${sizeOfAttribute(sizesAtRest)} before), all together ${mb(after.reduce((sum, { bytes }) => sum + bytes, 0))} (${mb(sizesAtRest.reduce((sum, { bytes }) => sum + bytes, 0))} before)`);
tell(cutOff.length === 0 ? "measured to its end" : `NOT WHOLE, these parts are missing: ${cutOff.join(", ")}`);
process.exit(cutOff.length === 0 ? 0 : 1);
