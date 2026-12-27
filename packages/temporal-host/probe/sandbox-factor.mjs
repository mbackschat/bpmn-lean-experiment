// How much slower is one long kernel step in the Temporal Workflow sandbox than in plain Node on this machine, and through what?
// `node packages/temporal-host/probe/sandbox-factor.mjs [minutes] [arms] [sizes]` runs the arms in turn, each in a fresh process, one process at a time, until the
// minutes are spent, and prints JSON lines (`SF …`) and a summary. A probe of a branch that is never merged.
import { spawn, execFileSync } from "node:child_process";
import { mkdirSync, mkdtempSync, readFileSync, readdirSync, rmSync, existsSync, writeFileSync } from "node:fs";
import { createRequire } from "node:module";
import os from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";
import vm from "node:vm";
import { Worker as Thread, isMainThread, parentPort, workerData } from "node:worker_threads";

const self = fileURLToPath(import.meta.url);
const root = path.resolve(path.dirname(self), "../../..");
const meterPath = path.join(root, "packages/temporal-host/probe/sandbox-meter.cjs");
const require = createRequire(import.meta.url);
const { meter, round } = require(meterPath);
const host = (name) => import(path.join(root, `packages/temporal-host/dist/${name}.js`));

/** Loop counts of `automatic-loop-tail`; a loop is three micro-steps, and 33,332 is the scenario at the closure bound. */
const L = 33_332, M = 16_666, S = 8_333;
/** Where the start path runs. Each arm differs from the one above it by one thing. */
const arms = {
  plain: { thread: false, context: "dist" },              // the package's own modules, as the test's comparison run
  bundle: { thread: false, context: "main", bound: true }, // the same code as one Webpack bundle
  thread: { thread: true, context: "main", bound: true },  // in a worker thread: its heap configuration
  vm: { thread: true, context: "vm", bound: true },        // in a contextified global
  sdk: { thread: true, context: "sdk", bound: true },      // in the SDK's own context: frozen globals, promise hooks, module proxy
  sdkFresh: { thread: true, context: "sdk", bound: true, fresh: 40 }, // modules evaluated anew per run after 40 runs, as per Workflow
  vmUnbound: { thread: true, context: "vm", bound: false, sizes: [S, S] }, // control: TD-007's cost, which the probe must see
  worker: {},                                              // the real Worker, server, client and Queries
};

const line = (value) => console.log(`SF ${JSON.stringify(value)}`);
const startText = (inputs, loops) => {
  const start = structuredClone(inputs.scenario.stimuli[0]);
  start.variables.find(({ name }) => name === "limit").value.value = loops;
  return JSON.stringify(start);
};

// ---------------------------------------------------------------- the arms without a Worker

async function loader({ context, bound }, dir) {
  if (context === "dist") { const { startPath } = await import("./sandbox-start.mjs"); return () => startPath; }
  const code = readFileSync(path.join(dir, bound ? "bound.js" : "unbound.js"), "utf8");
  const load = "__TEMPORAL__.importWorkflows().startPath";
  if (context === "main") {
    // The bundle's entry replaces the realm's clock and timers (`overrideGlobals`); this process keeps its own.
    const names = ["Date", "setTimeout", "clearTimeout", "WeakRef", "FinalizationRegistry"];
    const kept = names.map((name) => [name, Object.getOwnPropertyDescriptor(globalThis, name)]);
    const random = Math.random;
    const now = Date.now, parse = Date.parse, utc = Date.UTC;
    globalThis.__webpack_module_cache__ = {};
    new vm.Script(code, { filename: "bundle.js" }).runInThisContext();
    for (const [name, descriptor] of kept) Object.defineProperty(globalThis, name, descriptor);
    Object.assign(Date, { now, parse, UTC: utc }); Math.random = random;
    const startPath = vm.runInThisContext(load);
    return () => startPath;
  }
  if (context === "vm") {
    const sandbox = vm.createContext({ __webpack_module_cache__: {} }, { microtaskMode: "afterEvaluate" });
    vm.runInContext("globalThis.AsyncLocalStorage = class {}; globalThis.TextEncoder = class {}; globalThis.TextDecoder = class {};", sandbox);
    new vm.Script(code, { filename: "bundle.js" }).runInContext(sandbox);
    vm.runInContext(`globalThis.__probe = ${load}`, sandbox);
    return () => inside(sandbox);
  }
  const { ReusableVMWorkflowCreator } = require("@temporalio/worker/lib/workflow/reusable-vm");
  const { parseWorkflowCode } = require("@temporalio/worker/lib/worker");
  const creator = await ReusableVMWorkflowCreator.create(parseWorkflowCode(code), 5_000, new Set(), undefined);
  return (fresh) => {
    // As per Workflow: the SDK's module cache is the current activator's, so a new one evaluates every module again.
    if (fresh) creator.context.__TEMPORAL_ACTIVATOR__ = { moduleCache: new Map(), workflowSandboxDestructors: [] };
    vm.runInContext(`globalThis.__probe = ${load}`, creator.context);
    return inside(creator.context);
  };
}
/** Calls the start path through a timed script entry, as the SDK does; the bound is only this probe's hang guard. */
const entry = new vm.Script("__probe(...__args)");
const inside = (sandbox) => (...args) => { sandbox.__args = args; return entry.runInContext(sandbox, { timeout: 60_000 }); };

async function measureArm(name, dir, sizes, say) {
  const arm = arms[name];
  const inputs = JSON.parse(readFileSync(path.join(dir, "inputs.json"), "utf8"));
  const program = JSON.stringify(inputs.program);
  const load = await loader(arm, dir);
  let startPath = load(false);
  const now = () => performance.now();
  for (let i = 0; i < (arm.fresh ?? 0); i += 1) load(true)(program, startText(inputs, 20), now);
  for (const [index, loops] of (arm.sizes ?? sizes).entries()) {
    if (arm.fresh !== undefined) startPath = load(true);
    const start = startText(inputs, loops);
    const { value, cost } = await meter(() => startPath(program, start, now));
    say({ arm: name, index, loops, ...cost, admitMs: round(value.admitMs), stepMs: round(value.stepMs), judgeMs: round(value.judgeMs), code: value.code });
  }
  const { heap_size_limit: limit } = (await import("node:v8")).getHeapStatistics();
  say({ arm: name, heapLimitMiB: Math.round(limit / 2 ** 20) });
}

// ---------------------------------------------------------------- the real Worker

/** Each thread's CPU and run-queue time so far, by thread, and the server's; empty where there is no /proc. */
function threads() {
  const seen = new Map();
  const add = (pid, prefix) => {
    for (const tid of readdirSync(`/proc/${pid}/task`)) {
      try {
        const [cpu, wait] = readFileSync(`/proc/${pid}/task/${tid}/schedstat`, "utf8").split(" ");
        seen.set(`${prefix}${tid}`, { name: prefix + readFileSync(`/proc/${pid}/task/${tid}/comm`, "utf8").trim(), cpu: Number(cpu) / 1e6, wait: Number(wait) / 1e6 });
      } catch { /* the thread ended */ }
    }
  };
  if (!existsSync("/proc/self/task")) return seen;
  add("self", "");
  for (const tid of readdirSync("/proc/self/task")) {
    try { for (const pid of readFileSync(`/proc/self/task/${tid}/children`, "utf8").trim().split(" ")) if (pid !== "") add(pid, "server:"); } catch { /* ended */ }
  }
  return seen;
}
function spent(before, after) {
  const by = new Map();
  for (const [tid, { name, cpu, wait }] of after) {
    const old = before.get(tid) ?? { cpu: 0, wait: 0 };
    // The server is many threads: one sum. Of this process every thread stays apart.
    const key = name.startsWith("server:") ? "server" : `${name}#${tid}`;
    const sum = by.get(key) ?? { cpu: 0, wait: 0 };
    by.set(key, { cpu: sum.cpu + cpu - old.cpu, wait: sum.wait + wait - old.wait });
  }
  return [...by].filter(([, { cpu }]) => cpu > 20).sort(([, a], [, b]) => b.cpu - a.cpu).slice(0, 8).map(([name, { cpu, wait }]) => [name, Math.round(cpu), Math.round(wait)]);
}
const entriesOf = (file, from) => existsSync(file) ? readFileSync(file, "utf8").split("\n").filter(Boolean).slice(from).map((text) => JSON.parse(text)) : [];

async function measureWorker(dir, sizes, warm, record, say) {
  const { createCachedLocalEnvironment } = await host("ephemeral-server");
  const { createHostWorker } = await host("worker");
  const { ProcessClient, Scheduling } = await host("client");
  const { runScenario } = await import(path.join(root, "packages/kernel/dist/index.js"));
  const inputs = JSON.parse(readFileSync(path.join(dir, "inputs.json"), "utf8"));
  const taskQueue = "sandbox-factor";
  const environment = await createCachedLocalEnvironment({ identity: taskQueue, downloadDirectory: path.join(root, ".cache/temporal-cli/") });
  const open = async () => {
    const worker = await createHostWorker({ connection: environment.nativeConnection, taskQueue, scriptTimeoutMs: 1_000, effects: async () => { throw new Error("no effect expected"); } });
    const ran = worker.run();
    ran.catch((error) => { say({ arm: "worker", warm, died: String(error).slice(0, 300) }); process.exit(3); });
    return { close: async () => { worker.shutdown(); await ran; } };
  };
  const worker = await open();
  const client = new ProcessClient(environment.client, taskQueue);
  const config = { scheduling: Scheduling.External, effectStartToCloseMs: 60_000, historyEventBudget: null };
  let count = 0;
  const begin = async (loops) => {
    const workflowId = `sandbox-factor-${process.pid}-${count += 1}`;
    const { outcome, code } = await client.start({ workflowId, program: inputs.program, config, start: JSON.parse(startText(inputs, loops)) });
    return { workflowId, verdict: `${outcome}:${code}` };
  };
  const complete = ({ workflowId }) => client.command(workflowId, inputs.scenario.stimuli[1]);
  const phase = async (name, index, loops, run) => {
    const from = entriesOf(record, 0).length, before = threads(), at = performance.now();
    // A Query that times out in the sandbox stops the Worker and leaves later calls hanging (TD-008): report it and end.
    const hung = setTimeout(() => { say({ arm: "worker", warm, phase: name, index, loops, hung: true, vm: entriesOf(record, from) }); process.exit(4); }, 45_000);
    const value = await run().catch((error) => ({ verdict: String(error).slice(0, 200) }));
    clearTimeout(hung);
    const wallMs = round(performance.now() - at), used = spent(before, threads());
    await new Promise((done) => setTimeout(done, 100));
    say({ arm: "worker", warm, phase: name, index, loops, wallMs, verdict: value.verdict, vm: entriesOf(record, from), threads: used });
    return value;
  };
  for (let i = 0; i < warm; i += 1) await complete(await begin(20));
  for (const [index, loops] of sizes.entries()) {
    // `ProcessClient.start`, as the test calls it: the start activation and, once the host refused the start, the `hostView`
    // Query of the closed Run. `vm` lists every long entry into the VM, so a step that runs twice shows twice.
    await phase("start", index, loops, () => begin(loops));
    // The same scenario on the plain kernel, on this process's main thread while its Worker and server idle.
    const scenario = structuredClone(inputs.scenario); scenario.stimuli[0] = JSON.parse(startText(inputs, loops));
    const { cost } = await meter(() => { runScenario(inputs.program, scenario); });
    say({ arm: "worker", warm, phase: "plainAfter", index, loops, ...cost });
  }
  await worker.close();
  await environment.teardown();
}

// ---------------------------------------------------------------- the parent

const cpuTimes = () => {
  if (!existsSync("/proc/stat")) return null;
  const [user, nice, system, idle, iowait, irq, soft, steal] = readFileSync("/proc/stat", "utf8").split("\n")[0].split(/\s+/).slice(1).map(Number);
  return { busy: user + nice + system + irq + soft, idle: idle + iowait, steal };
};
function child(name, dir, sizes, extra, flags = []) {
  return new Promise((done) => {
    const record = path.join(dir, `record-${name}.jsonl`);
    rmSync(record, { force: true });
    const before = cpuTimes();
    const started = spawn(process.execPath, [...flags, ...(name === "worker" ? ["--require", meterPath] : []), self, "--child", name, dir, JSON.stringify(sizes), String(extra)], {
      cwd: root, stdio: ["ignore", "pipe", "pipe"], env: { ...process.env, ...(name === "worker" ? { SF_RECORD: record } : {}) },
    });
    let out = "", err = "";
    started.stdout.on("data", (data) => { out += data; });
    started.stderr.on("data", (data) => { err = (err + data).slice(-3_000); });
    const guard = setTimeout(() => started.kill("SIGKILL"), 170_000);
    started.on("close", (code, signal) => {
      clearTimeout(guard);
      const after = cpuTimes();
      const rows = out.split("\n").filter((text) => text.startsWith("SF ")).map((text) => JSON.parse(text.slice(3)));
      done({ rows, failure: code === 0 ? null : { arm: name, code, signal, err: err.slice(-1_200) }, stealTicks: before === null ? null : after.steal - before.steal });
    });
  });
}
const median = (values) => { const v = values.filter((x) => typeof x === "number").sort((a, b) => a - b); return v.length === 0 ? null : round(v.length % 2 ? v[(v.length - 1) / 2] : (v[v.length / 2 - 1] + v[v.length / 2]) / 2); };
const ratio = (n) => n === null ? null : Math.round(n * 1000) / 1000;

function summarize(rows) {
  // The Worker's own figures are its workflow thread's entries into the VM.
  const flat = rows.flatMap((row) => {
    if (row.arm !== "worker") return row.loops === undefined ? [] : [row];
    if (row.phase === "plainAfter") return [{ ...row, arm: `plainAfter:warm${row.warm}` }];
    if (row.phase !== "start") return [];
    // Finished step runs of this start: the first is the start activation, a later one the same step again.
    const steps = row.vm.filter(({ failed, jobs }) => failed === null && jobs.includes("initializeWorkflow"));
    return [{ ...row, cpuMs: null, arm: `workerStartCall:warm${row.warm}` },
      ...steps.map((vmEntry, at) => ({ ...row, ...vmEntry, arm: `worker${at === 0 ? "Step" : "StepAgain"}:warm${row.warm}` }))];
  });
  for (const arm of [...new Set(flat.map((row) => row.arm))]) {
    const own = flat.filter((row) => row.arm === arm);
    for (const index of [...new Set(own.map((row) => row.index))].sort()) {
      const at = own.filter((row) => row.index === index);
      const paired = at.flatMap((row) => { const same = flat.filter((other) => other.arm === "plain" && other.round === row.round && other.loops === row.loops); const base = same.find((other) => other.index === index) ?? same[0]; return base === undefined || row.cpuMs === null ? [] : [{ cpu: row.cpuMs / base.cpuMs, wall: row.wallMs / base.wallMs }]; });
      line({ summary: arm, index, loops: at[0].loops, n: at.length, wallMs: median(at.map((r) => r.wallMs)), maxWallMs: Math.max(...at.map((r) => r.wallMs)), cpuMs: median(at.map((r) => r.cpuMs)), gcMs: median(at.map((r) => r.gcMs)), waitMs: median(at.map((r) => r.waitMs)), stepMs: median(at.map((r) => r.stepMs)),
        cpuOverPlain: ratio(mid(paired.map((p) => p.cpu))), wallOverPlain: ratio(mid(paired.map((p) => p.wall))), wallOverPlainRange: paired.length === 0 ? null : [ratio(Math.min(...paired.map((p) => p.wall))), ratio(Math.max(...paired.map((p) => p.wall)))] });
    }
    // Fixed cost and cost per micro-step from the warm runs of each round (index 1 and later).
    const lines = [...new Set(own.map((row) => row.round))].flatMap((n) => {
      const warm = own.filter((row) => row.round === n && row.index > 0 && row.cpuMs !== null), low = warm.toSorted((a, b) => a.loops - b.loops)[0], high = warm.toSorted((a, b) => b.loops - a.loops)[0];
      if (low === undefined || high.loops === low.loops) return [];
      const per = (high.cpuMs - low.cpuMs) / (high.loops - low.loops);
      return [{ us: per * 1000 / 3, fixed: low.cpuMs - per * low.loops }];
    });
    if (lines.length > 0) line({ fit: arm, n: lines.length, cpuMicrosPerMicroStep: ratio(mid(lines.map((l) => l.us))), fixedCpuMs: median(lines.map((l) => l.fixed)) });
  }
}
/** The unrounded median, for ratios. */
const mid = (values) => { const v = values.toSorted((a, b) => a - b); return v.length === 0 ? null : v.length % 2 ? v[(v.length - 1) / 2] : (v[v.length / 2 - 1] + v[v.length / 2]) / 2; };

function hottest(dir) {
  for (const file of readdirSync(dir).filter((name) => name.endsWith(".cpuprofile"))) {
    const { nodes, samples, timeDeltas } = JSON.parse(readFileSync(path.join(dir, file), "utf8"));
    const names = new Map(nodes.map((node) => [node.id, node.callFrame.functionName || "(anonymous)"])), sums = new Map();
    samples.forEach((id, i) => sums.set(names.get(id), (sums.get(names.get(id)) ?? 0) + timeDeltas[i]));
    const total = [...sums].filter(([name]) => name !== "(idle)" && name !== "(program)").reduce((sum, [, us]) => sum + us, 0);
    // A profile without a kernel step (a parent thread) says nothing here.
    if (total < 500_000) continue;
    line({ profile: path.basename(dir), busyMs: Math.round(total / 1000), top: [...sums].filter(([name]) => name !== "(idle)").sort(([, a], [, b]) => b - a).slice(0, 18).map(([name, us]) => [name, Math.round(us / 1000)]) });
  }
}

async function parent(minutes, names, sizes) {
  const until = performance.now() + minutes * 60_000;
  mkdirSync(path.join(root, ".cache"), { recursive: true });
  const dir = mkdtempSync(path.join(root, ".cache/sandbox-factor-"));
  const scenarioPath = "scenarios/open-rows/cycle-compositions/automatic-loop-tail-at-closure-bound.scenario.json";
  const scenario = JSON.parse(readFileSync(path.join(root, scenarioPath), "utf8"));
  const { scenarioKernelInput } = await import(path.join(root, "packages/differential/test/scenario-discovery.ts"));
  const input = await scenarioKernelInput(scenarioPath, scenario.bpmn, scenario.profile);
  writeFileSync(path.join(dir, "inputs.json"), JSON.stringify({ program: input.program, scenario }));
  // The host's own bundling and binding, on the start path instead of the Workflows.
  const { bundleWorkflowCode, DefaultLogger } = require("@temporalio/worker");
  const { bindBuiltIns, concatenateModules } = await host("worker");
  const built = await bundleWorkflowCode({ workflowsPath: path.join(root, "packages/temporal-host/probe/sandbox-start.mjs"), logger: new DefaultLogger("ERROR"), webpackConfigHook: concatenateModules });
  writeFileSync(path.join(dir, "unbound.js"), built.code);
  writeFileSync(path.join(dir, "bound.js"), bindBuiltIns(built).code);
  const cpus = os.cpus();
  line({ machine: { cpu: cpus[0].model, mhz: cpus[0].speed, cores: cpus.length, memGiB: Math.round(os.totalmem() / 2 ** 30), node: process.version, v8: process.versions.v8, load: os.loadavg(), replica: process.env.REPLICA ?? null, commit: execFileSync("git", ["rev-parse", "HEAD"], { cwd: root, encoding: "utf8" }).trim() } });
  const all = [];
  let longest = 0;
  for (let n = 0; ; n += 1) {
    const began = performance.now();
    // Each round starts one arm later, so no arm always follows the same one.
    for (const [i] of names.entries()) {
      const name = names[(i + n) % names.length];
      const { rows, failure, stealTicks } = await child(name, dir, sizes, n % 2 === 0 ? 0 : 80);
      for (const row of rows) { all.push({ round: n, ...row }); line({ round: n, ...row }); }
      if (failure !== null) line({ round: n, failure });
      if (stealTicks !== 0 && stealTicks !== null) line({ round: n, arm: name, stealTicks });
    }
    longest = Math.max(longest, performance.now() - began);
    if (performance.now() + longest > until) break;
  }
  summarize(all);
  const starts = all.filter((row) => row.arm === "worker" && row.phase === "start");
  line({ starts: starts.length, byStepRuns: Object.fromEntries([1, 2, 3, 4].map((n) => [n, starts.filter((row) => row.vm.filter(({ jobs }) => jobs.includes("initializeWorkflow")).length === n).length])),
    timedOutEntries: starts.flatMap((row) => row.vm).filter(({ failed }) => failed !== null).length });
  if (minutes >= 1) for (const name of ["plain", "sdkFresh", "worker"].filter((arm) => names.includes(arm))) {
    const profiles = path.join(dir, `profile-${name}`);
    mkdirSync(profiles);
    await child(name, dir, [M], 0, ["--cpu-prof", `--cpu-prof-dir=${profiles}`]);
    hottest(profiles);
  }
  rmSync(dir, { recursive: true, force: true });
}

if (!isMainThread) {
  await measureArm(workerData.name, workerData.dir, workerData.sizes, (row) => parentPort.postMessage(row));
} else if (process.argv[2] === "--child") {
  const [name, dir, sizesText, extra] = process.argv.slice(3);
  const sizes = JSON.parse(sizesText);
  if (name === "worker") { await measureWorker(dir, sizes, Number(extra), process.env.SF_RECORD, line); process.exit(0); }
  if (!arms[name].thread) await measureArm(name, dir, sizes, line);
  else await new Promise((done, fail) => {
    const thread = new Thread(self, { workerData: { name, dir, sizes } });
    thread.on("message", line); thread.on("error", fail); thread.on("exit", done);
  });
} else {
  const [minutes = "13", names, sizes] = process.argv.slice(2);
  await parent(Number(minutes), names === undefined ? Object.keys(arms) : names.split(","), sizes === undefined ? [L, M, S, L] : sizes.split(",").map(Number));
}
