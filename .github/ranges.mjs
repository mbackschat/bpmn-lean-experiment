// Asks a Temporal server on PostgreSQL for its running Workflows as the product does, page after page, and by ranges of the Workflow ID.
// Instances are named by digests, so ranges of equal width hold about equally many. The rows are copies of one that the server wrote
// itself: its list reads nothing else. usage: ranges.mjs <open> <closed>
import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { createRequire } from "node:module";

const { Client, Connection } = createRequire(new URL("../packages/temporal-host/package.json", import.meta.url))("@temporalio/client");
const pg = createRequire(new URL("../platform/foundation/postgresql-runtime/package.json", import.meta.url))("pg");
const [open, closed] = process.argv.slice(2).map(Number);
const walkForAtMostMs = 12 * 60_000;
const tell = (text) => { console.log(`READING ${open} open, ${closed} closed: ${text}`); };
const pause = (ms) => new Promise((resolve) => { setTimeout(resolve, ms); });
const named = (text) => `bpmn-process-sha256:${createHash("sha256").update(text).digest("hex")}`;

const db = new pg.Client({ connectionString: "postgresql://postgres:postgres@127.0.0.1:5432/temporal_visibility" });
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
      if (attempt === 60) throw new Error("no answer after 60 attempts");
    } catch (error) {
      if (attempt >= 60) throw new Error(`${what}: ${String(error)}`, { cause: error });
    }
    await pause(1_000);
  }
}

await untilReady("start", async () => await client.workflow.start("runProcess", {
  taskQueue: "bpmn", workflowId: named("template"), workflowIdConflictPolicy: "USE_EXISTING",
  memo: {
    intent: { protocol: "bpmn-definition-start", intentSha256: "0".repeat(64) },
    definition: { ref: { resourceName: "invoice.bpmn", sourceSha256: "0".repeat(64), processId: "invoice" }, version: 3 },
    processInstanceId: "00000000-0000-8000-8000-000000000000", changeMark: 12,
  },
}));
await untilReady("the first row", async () => (await rows("SELECT 1 FROM executions_visibility WHERE workflow_id = $1", [named("template")]))[0]);

// The statement can use only these. The other 50 belong to attributes that it does not name, and would fill the disk of the machine.
const usable = ["default_idx", "by_execution_time", "by_workflow_id", "by_workflow_type", "by_status", "by_task_queue", "by_root_workflow_id", "by_temporal_namespace_division"];
const indexes = await rows("SELECT indexname, indexdef FROM pg_indexes WHERE tablename = 'executions_visibility' AND indexname NOT LIKE '%pkey'");
const kept = closed === 0 ? indexes : indexes.filter(({ indexname }) => usable.includes(indexname));
if (!usable.every((name) => indexes.some(({ indexname }) => indexname === name))) throw new Error(`an index is missing: ${indexes.map(({ indexname }) => indexname).join(",")}`);
const columns = (await rows("SELECT column_name FROM information_schema.columns WHERE table_name = 'executions_visibility' AND is_generated = 'NEVER' ORDER BY ordinal_position")).map(({ column_name: name }) => name);
await db.query(`CREATE TEMP TABLE template AS SELECT ${columns.join(", ")} FROM executions_visibility WHERE workflow_id = '${named("template")}'`);
// The server's own Workflows stand in the same table, and the first row is one of them: 450,000 copies of it were filled in once (1 January 2027).
const [chosen] = await rows("SELECT count(*)::int AS count, min(task_queue) AS queue, min(workflow_type_name) AS type FROM template");
if (chosen.count !== 1 || chosen.queue !== "bpmn" || chosen.type !== "runProcess") throw new Error(`the template is not the product's: ${JSON.stringify(chosen)}`);
for (const { indexname } of indexes) await db.query(`DROP INDEX ${indexname}`);
const digest = (text) => `'bpmn-process-sha256:' || encode(sha256(convert_to(${text}, 'UTF8')), 'hex')`;
async function fill(count, { id, status, start, close }) {
  const values = { workflow_id: "made.id", root_workflow_id: "made.id", run_id: "made.run", root_run_id: "made.run", status: "made.status", start_time: "made.start", execution_time: "made.start", close_time: "made.close" };
  await db.query(`INSERT INTO executions_visibility (${columns.join(", ")}) SELECT ${columns.map((name) => values[name] ?? `template.${name}`).join(", ")}
    FROM template CROSS JOIN (SELECT ${id} AS id, gen_random_uuid()::text AS run, ${status} AS status, ${start} AS start, ${close} AS close FROM generate_series(1, ${count}) AS n) AS made`);
}
const filling = performance.now();
// Five a second start, which is 300 a minute, and run for an hour. One in twenty of the closed ones is an earlier Run of a chain that is open.
const ago = (seconds) => `(now() AT TIME ZONE 'utc') - (${seconds}) * interval '1 second'`;
if (closed > 0) {
  await fill(closed, {
    id: `CASE WHEN n % 20 = 0 THEN ${digest(`'open ' || (n / 20 % ${open} + 1)`)} ELSE ${digest("'closed ' || n")} END`, status: "CASE WHEN n % 20 = 0 THEN 6 ELSE 2 END",
    start: ago("3600 + n * 0.2"), close: ago("n * 0.2"),
  });
}
await fill(open, { id: digest("'open ' || n"), status: "1", start: ago("n * 0.2"), close: "NULL::timestamp" });
await db.query("SET maintenance_work_mem = '1GB'");
await db.query("SET max_parallel_maintenance_workers = 0");
for (const { indexdef } of kept) await db.query(indexdef);
await db.query("VACUUM (ANALYZE, PARALLEL 0) executions_visibility");
await db.query("CHECKPOINT");
const [facts] = await rows(`SELECT pg_size_pretty(pg_table_size('executions_visibility')) AS rows, pg_size_pretty(pg_indexes_size('executions_visibility')) AS indexes, datcollate, datlocprovider, version() AS version
  FROM pg_database WHERE datname = current_database()`);
tell(`filled in ${((performance.now() - filling) / 1_000).toFixed(0)} s with ${kept.length} of ${indexes.length} indexes: ${JSON.stringify(facts)}`);
const running = new Set((await rows("SELECT workflow_id FROM executions_visibility WHERE status = 1 AND workflow_id LIKE 'bpmn-process-sha256:%'")).map(({ workflow_id: id }) => id));

const asked = `TaskQueue = "bpmn" AND WorkflowType = "runProcess" AND ExecutionStatus = "Running"`;
async function page(query, pageSize, nextPageToken = null) {
  const began = performance.now();
  const answer = await connection.withDeadline(Date.now() + 60_000, async () => await connection.workflowService.listWorkflowExecutions({ namespace: "default", query, pageSize, nextPageToken }));
  const next = answer.nextPageToken;
  return { ms: performance.now() - began, ids: (answer.executions ?? []).map(({ execution }) => execution.workflowId), next: next == null || next.length === 0 ? null : next };
}
const shown = (times) => {
  const sorted = times.toSorted((a, b) => a - b);
  const at = (share) => sorted[Math.min(sorted.length - 1, Math.floor(sorted.length * share))].toFixed(0);
  return `half under ${at(0.5)} ms, 95 % under ${at(0.95)} ms, longest ${at(1)} ms`;
};

/** Range `index` of `ranges` of equal width. After the last digit comes a letter that no digest has. */
function range(index, ranges) {
  const edge = (number) => `bpmn-process-sha256:${number === ranges ? "g" : Math.floor(65_536 * number / ranges).toString(16).padStart(4, "0")}`;
  const [from, to] = [edge(index), edge(index + 1)];
  return { from, to, query: `${asked} AND WorkflowId >= "${from}" AND WorkflowId < "${to}"` };
}

async function byRanges(ranges, pageSize, atOnce) {
  const [times, questions, seen] = [[], [], new Map()];
  let [next, outside, most] = [0, 0, 0];
  const began = performance.now();
  await Promise.all(Array.from({ length: atOnce }, async () => {
    while (next < ranges) {
      const { from, to, query } = range(next++, ranges);
      let [token, inRange] = [null, 0];
      const beganRange = performance.now();
      do {
        const answer = await page(query, pageSize, token);
        questions.push(answer.ms);
        inRange += answer.ids.length;
        for (const id of answer.ids) {
          seen.set(id, (seen.get(id) ?? 0) + 1);
          if (id < from || id >= to) outside += 1;
        }
        token = answer.next;
      } while (token !== null);
      most = Math.max(most, inRange);
      times.push(performance.now() - beganRange);
    }
  }));
  const tookMs = performance.now() - began;
  const missing = [...running].filter((id) => !seen.has(id)).length;
  const others = [...seen.keys()].filter((id) => !running.has(id)).length;
  const twice = [...seen.values()].filter((count) => count > 1).length;
  tell(`${ranges} ranges, pages of ${pageSize}, ${atOnce} at once: all ${seen.size} in ${(tookMs / 1_000).toFixed(1)} s and ${questions.length} questions; a range: ${shown(times)}, at most ${most} in one; a question: ${shown(questions)}`);
  tell(`  ${missing} missing, ${twice} twice, ${others} that do not run, ${outside} outside the range by bytes (0 is wanted for each)`);
}

const places = [];
/** As today: one page after the other, each told where it begins by the one before. */
async function byPages(pageSize) {
  const [times, seen] = [[], new Set()];
  const began = performance.now();
  const pages = Math.ceil(running.size / pageSize);
  let token = null;
  try {
    do {
      const answer = await page(asked, pageSize, token);
      if (times.length % Math.max(1, Math.floor(pages / 10)) === 0) {
        places.push(token);
        tell(`  page ${times.length + 1} of ${pages}: ${answer.ms.toFixed(0)} ms`);
      }
      times.push(answer.ms);
      for (const id of answer.ids) seen.add(id);
      token = answer.next;
    } while (token !== null && performance.now() - began < walkForAtMostMs);
  } catch (error) {
    tell(`  page ${times.length + 1} failed: ${String(error.details ?? error)}`);
  }
  tell(`as today, pages of ${pageSize}: ${seen.size} of ${running.size} in ${((performance.now() - began) / 1_000).toFixed(1)} s and ${times.length} questions${token === null ? "" : ", cut off"}; a question: ${shown(times)}`);
}

/** How PostgreSQL carries out the question that the server asks it, with the parameters and the plan that it really uses. */
async function planOf(what, run) {
  for (const [name, value] of [["log_analyze", "on"], ["log_buffers", "on"], ["log_min_duration", "0"]]) await db.query(`ALTER SYSTEM SET auto_explain.${name} = '${value}'`);
  await db.query("SELECT pg_reload_conf()");
  await pause(1_500);
  const since = new Date().toISOString();
  let failed = "";
  try { await run(); } catch (error) { failed = `, failed: ${String(error.details ?? error)}`; }
  await db.query("ALTER SYSTEM SET auto_explain.log_min_duration = '-1'");
  await db.query("SELECT pg_reload_conf()");
  await pause(1_500);
  const log = execFileSync("sh", ["-c", `docker logs --since ${since} postgresql 2>&1`], { encoding: "utf8", maxBuffer: 64 * 1_024 * 1_024 });
  const plan = log.split(/(?=^.*duration: [0-9.]+ ms +plan:)/mu).filter((entry) => entry.includes("executions_visibility") && entry.includes("plan:") && entry.includes("LIMIT")).at(-1);
  tell(`plan of ${what}${failed}: ${plan === undefined ? "none in the log" : ""}`);
  for (const line of (plan ?? "").split("\n").filter((text) => /duration:|cost=|Cond:|Filter:|Removed|Buffers:|Sort (?:Key|Method)|Index Searches/u.test(text))) tell(`    ${line.trim().slice(0, 400)}`);
}

await untilReady("the list", async () => (await page(asked, 1)).ids.length === 1 ? true : undefined);
// What the server itself counts must be what was filled in, or the times below are those of an almost empty list.
const counted = Number((await connection.workflowService.countWorkflowExecutions({ namespace: "default", query: asked })).count);
tell(`the server counts ${counted}, filled in and the template: ${open + 1}, running in the table: ${running.size}`);
if (counted !== open + 1 || running.size !== open + 1) throw new Error("THE FILL IS WRONG, nothing was measured");
await byRanges(1_024, 1_000, 1);
await byRanges(1_024, 1_000, 1);
await byRanges(1_024, 1_000, 4);
await byRanges(256, 1_000, 1);
await byRanges(64, 1_000, 1);
await planOf("one range of 1024", async () => { await page(range(300, 1_024).query, 1_000); });
await planOf("one range of 64", async () => { await page(range(20, 64).query, 1_000); });
await byPages(500);
await planOf("the first page as today", async () => { await page(asked, 500); });
await planOf(`page ${(places.length - 1) * Math.max(1, Math.floor(Math.ceil(running.size / 500) / 10)) + 1} as today`, async () => { await page(asked, 500, places.at(-1)); });
tell("measured to its end");
await db.end();
await connection.close();
