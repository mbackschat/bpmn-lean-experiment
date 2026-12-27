// In-memory world: the compiled Workflows (chain, ingress, deployment, shards), the compiled Activities and the compiled
// clients of one population, on a fake Temporal whose every call passes a gate the probe orders. Reads the clone, writes nothing.
import { AsyncLocalStorage } from "node:async_hooks";
import { createRequire, registerHooks } from "node:module";
import { pathToFileURL } from "node:url";
import { readFile } from "node:fs/promises";
export const clone = process.env.CENSUS_CLONE;
const dist = `${clone}/packages/temporal-host/dist`;
const req = createRequire(`${clone}/packages/temporal-host/package.json`);
const common = await import(pathToFileURL(req.resolve("@temporalio/client")).href);
const act = await import(pathToFileURL(req.resolve("@temporalio/activity")).href);
const { ApplicationFailure } = act;
const { ActivityFailure, CancelledFailure, WorkflowNotFoundError, WorkflowUpdateFailedError, WorkflowExecutionAlreadyStartedError } = common;
const { MockActivityEnvironment } = await import(pathToFileURL(req.resolve("@temporalio/testing")).href);
const als = new AsyncLocalStorage();
const realNow = Date.now.bind(Date);
export const clock = { now: 1_000_000 };
Date.now = () => als.getStore()?.run ? clock.now + (als.getStore().run.skew ?? 0) : clock.now;
class Continue extends Error { constructor(args) { super("continue"); this.args = args; } }
const here = () => als.getStore().run;
class Scope {
  constructor() { this.cancels = new Set(); this.cancelled = false; }
  run(fn) { return als.run({ run: here(), scope: this }, fn); }
  cancel() { this.cancelled = true; for (const c of this.cancels) c(); this.cancels.clear(); }
}
let W = null;
function cancellable(make) {
  const scope = als.getStore().scope;
  return new Promise((resolve, reject) => {
    if (scope) scope.cancels.add(() => reject(new CancelledFailure("cancelled")));
    make(resolve, reject);
  });
}
globalThis.censusSdk = {
  defineUpdate: (name) => ({ type: "update", name }), defineQuery: (name) => ({ type: "query", name }), defineSignal: (name) => ({ type: "signal", name }),
  workflowInfo: () => { const r = here(); return { workflowId: r.id, runId: r.runId, workflowType: r.type, historyLength: r.events, historySize: r.events * 200, continueAsNewSuggested: r.suggest || r.events >= 4096 || r.total >= 1800, taskQueue: "q", unsafe: { isReplaying: false } }; },
  setHandler: (def, fn, opts) => { const r = here(); r.handlers.set(def.name, { fn, opts }); for (const u of r.buffered.filter((x) => x.name === def.name)) { r.buffered.splice(r.buffered.indexOf(u), 1); W.dispatch(r, u); } },
  condition: (pred) => { const r = here(); return new Promise((res) => { if (pred()) res(true); else r.conds.push({ pred, res }); }); },
  sleep: (ms) => { const r = here(); return cancellable((res) => W.timers.push({ kind: "wf", at: clock.now + Math.max(1, ms), res: () => W.job(r, { kind: "timer", run: () => { r.events += 2; res(); } }) })); },
  scheduleActivity: (name, args) => W.activity(here(), name, args),
  proxyActivities: () => new Proxy({}, { get: (_t, name) => (...args) => W.activity(here(), name, args) }),
  continueAsNew: (args) => { throw new Continue(args); },
  allHandlersFinished: () => here().active === 0,
  isCancellation: (e) => e instanceof CancelledFailure, CancellationScope: Scope, ApplicationFailure, ActivityFailure,
};
registerHooks({ resolve(spec, ctx, next) {
  if (spec === "@temporalio/workflow" && ctx.parentURL?.startsWith(pathToFileURL(dist).href)) {
    return { url: "data:text/javascript," + encodeURIComponent(`export const {${Object.keys(globalThis.censusSdk).join(",")}}=globalThis.censusSdk;`), shortCircuit: true };
  }
  return next(spec, ctx);
} });
export const load = (f) => import(pathToFileURL(`${dist}/${f}.js`).href);
export const workflows = await load("workflows");
export const { kernelPort } = await load("kernel-port");
export const { populationPort } = await load("population-port");
const Acts = await load("activities");
const { PopulationClient } = await load("population-client");
const { ProcessClient } = await load("client");
export const Adr = await load("population-address");
const { readKernelProgram, kernelProfileOptions } = await import(pathToFileURL(`${clone}/packages/bpmn-source/dist/index.js`).href);
export const profile = JSON.parse(await readFile(`${clone}/profiles/cibseven-2.2.0/profile.json`, "utf8"));
export async function program(text, relations = profile.bpmn.relationships) {
  const read = await readKernelProgram({ bytes: new TextEncoder().encode(text), overlay: null, profile: "cibseven-2.2.0", limits: { maxBytes: 1048576, parserDeadlineMs: 5000 } }, kernelProfileOptions(relations));
  if (read.kind !== "read") throw new Error(JSON.stringify(read).slice(0, 900));
  const json = JSON.parse(JSON.stringify(read.program));
  const refused = kernelPort.admit(kernelPort.decodeProgram(json));
  if (refused !== null) throw new Error(`admission ${refused}`);
  return json;
}
const copy = (v) => v === undefined ? undefined : JSON.parse(JSON.stringify(v));
const tick = () => new Promise((r) => setImmediate(r));
const { ServiceError } = common;
process.on('unhandledRejection', (e) => { console.log('UNHANDLED', e.stack.slice(0, 900)); process.exit(3); });
const grpc = (code, message) => new ServiceError(message, { cause: Object.assign(new Error(message), { code, details: message, metadata: {} }) });
const hold = globalThis.setTimeout;
globalThis.setTimeout = (fn, ms, ...rest) => W === null || !(ms > 0) || als.getStore()?.real ? hold(fn, ms, ...rest) : (W.timers.push({ kind: "poll", at: clock.now + ms, res: () => fn(...rest) }), { unref() {} });
/** Workflow Tasks as the pinned SDK runs them: jobs in one batch, Updates first; conditions looked at after each job without a
 *  microtask between, then rounds of microtasks and conditions; answers leave, and free their places, when the task ends. */
export class World {
  constructor({ effects = async () => ({ kind: "success", outputs: [] }), pick = null, fault = () => null, places = 10, total = 2000, slots = 100, activityMs = 60000 } = {}) {
    W = this; clock.now = 1_000_000; this.places = places; this.totalMax = total; this.slots = slots; this.activityMs = activityMs; this.slotQueue = []; this.busy = 0;
    this.runs = new Map(); this.timers = []; this.gates = []; this.log = []; this.ordinal = 0; this.pick = pick; this.fault = fault; this.refusals = {}; this.maxHeld = {}; this.queryBusy = () => false; this.leaked = 0;
    this.acts = Acts.createHostActivities({ effects, scriptTimeoutMs: 1000 });
    this.client = this.makeClient();
  }
  gate(label) { const actor = als.getStore()?.actor ?? label; return new Promise((res) => this.gates.push({ label, actor, res })); }
  async settle(limit = 4e5) {
    for (let i = 0, quiet = 0; i < limit; i++) {
      await tick(); for (let k = 0; this.executing; k++) { if (k > 5000) throw new Error('a task does not end'); await tick(); }
      if (this.eager && this.timers.length > 0 && this.eager()) { const due = this.timers.reduce((a, t) => t.at < a.at ? t : a); if (due.at < clock.now + 4000) { this.timers.splice(this.timers.indexOf(due), 1); clock.now = Math.max(clock.now, due.at); due.res(); await tick(); await tick(); quiet = 0; continue; } }
      const free = this.blocked ? this.gates.filter((g) => !this.blocked(g.label)) : this.gates;
      if (free.length > 0) { const g = free[this.pick === null ? 0 : this.pick(free)]; this.gates.splice(this.gates.indexOf(g), 1); g.res(); await tick(); await tick(); quiet = 0; continue; }
      if (++quiet > 3) return;
    }
    throw new Error("the world does not settle: executing " + this.executing + " gates " + this.gates.slice(0, 5).map((g) => g.label).join("; "));
  }
  async nextTimer() { const due = this.timers.reduce((a, t) => a === undefined || t.at < a.at ? t : a, undefined); if (due === undefined) return false; this.timers.splice(this.timers.indexOf(due), 1); clock.now = Math.max(clock.now, due.at); due.res(); await this.settle(); return true; }
  sleep(ms) { return new Promise((res) => this.timers.push({ kind: "sleep", at: clock.now + ms, res })); }
  job(run, job) { if (run.status !== "RUNNING") { job.gone?.(); return; } run.inbox.push(job); if (!run.scheduled) { run.scheduled = true; this.task(run); } }
  async task(run) {
    await als.run({ run: null, actor: `wft ${run.id}` }, () => this.gate(`wft ${run.id}`));
    this.executing = true; run.scheduled = false; run.events += 3;
    const jobs = [...run.inbox.filter((j) => j.kind === "update"), ...run.inbox.filter((j) => j.kind !== "update")]; run.inbox = [];
    const before = run.total;
    const conds = () => { let n = 0; for (;;) { let hit = 0; for (const c of [...run.conds]) if (als.run({ run }, c.pred)) { run.conds.splice(run.conds.indexOf(c), 1); c.res(true); hit++; } n += hit; if (hit === 0) return n; } };
    for (const j of jobs) { if (j.kind === "update") { if (run.handlers.has(j.u.name)) this.dispatch(run, j.u); else run.buffered.push(j.u); } else if (j.kind !== "init") als.run({ run }, j.run); if (j.kind !== "init") conds(); }
    if (jobs.some((j) => j.kind === "init")) { this.body(run); conds(); }
    do { await tick(); await tick(); } while (conds() > 0);
    if (jobs.length > 0 && jobs.every((j) => j.kind === "update") && run.total === before) run.events -= 3;
    for (const u of run.buffered.splice(0)) run.outbox.push(() => u.fail(new Error(`no handler ${u.name}`)));
    for (const out of run.outbox.splice(0)) out(); this.executing = false;
    if (run.status !== "RUNNING") {
      for (const u of [...run.open.values()]) { this.log.push(`dropped ${u.name} ${run.id}`); u.fail(new WorkflowUpdateFailedError("Workflow Update failed", ApplicationFailure.create({ message: "accepted, then the Workflow closed", type: "AcceptedUpdateCompletedWorkflow" }))); }
      if (run.next) { const n = run.next; run.next = null; this.start(run.id, run.type, n).memo = run.memo; }
      for (const j of run.inbox.splice(0)) if (j.kind === "update") j.u.moved();
    }
  }
  body(run) {
    run.done = als.run({ run }, () => workflows[run.type](copy(run.args))).then(
      (result) => { run.status = "COMPLETED"; run.result = result; run.conds = []; },
      (error) => { run.conds = []; if (error instanceof Continue) { run.status = "CONTINUED"; run.next = copy(error.args); this.log.push(`${clock.now} continue ${run.id} events ${run.events} updates ${run.total}`); return; }
        run.status = "FAILED"; run.error = error; this.log.push(`failed ${run.id} ${error.stack}`); });
  }
  dispatch(run, u) {
    const h = run.handlers.get(u.name);
    try { als.run({ run }, () => h.opts?.validator?.(...copy(u.args))); }
    catch (error) { if (!(error instanceof ApplicationFailure)) this.log.push(`validator ${error.stack}`); run.outbox.push(() => { run.updates.delete(u.id); u.fail(new WorkflowUpdateFailedError("Workflow Update failed", error)); }); return; }
    run.active++; run.total++; run.events += 1; run.open.set(u.id, u);
    als.run({ run }, async () => h.fn(...copy(u.args))).then((v) => () => u.settle(copy(v)), (e) => { if (!(e instanceof ApplicationFailure)) this.log.push(`handler ${u.name} ${e.stack}`); return () => u.fail(new WorkflowUpdateFailedError("Workflow Update failed", e)); })
      .then((out) => { run.active--; run.events += 1; run.open.delete(u.id); run.outbox.push(out); });
  }
  start(id, type, args) {
    const run = { id, type, runId: `${id}#${++this.ordinal}`, handlers: new Map(), conds: [], active: 0, events: 3, total: 0, held: 0, suggest: false, status: "RUNNING", updates: new Map(), open: new Map(), buffered: [], inbox: [], outbox: [], scheduled: false, result: null, args, startedAt: clock.now };
    this.runs.set(id, run); this.job(run, { kind: "init" }); return run;
  }
  running(id) { const run = this.runs.get(id); if (run === undefined || run.status === "COMPLETED" || run.status === "FAILED") throw new WorkflowNotFoundError("not found", id, undefined); return run; }
  /** One attempt at the server. */
  update(id, name, args, updateId = `u${++this.ordinal}`) {
    const held = this.runs.get(id);
    if (updateId !== undefined && held?.updates.has(updateId)) return held.updates.get(updateId);
    const run = this.running(id);
    if (run.held >= this.places) { const k = `${run.type} ${name}`; this.refusals[k] = (this.refusals[k] ?? 0) + 1; throw grpc(8, "limit on number of concurrent in-flight updates has been reached"); }
    if (run.total + run.held - run.open.size >= this.totalMax) { const k = `total ${run.type} ${name}`; this.refusals[k] = (this.refusals[k] ?? 0) + 1; throw grpc(9, "The limit on the total number of distinct updates in this workflow has been reached"); }
    run.held++; this.maxHeld[run.type] = Math.max(this.maxHeld[run.type] ?? 0, run.held);
    const answer = new Promise((resolve, reject) => {
      let over = false; const once = (f) => (v) => { if (over) return; over = true; run.held--; f(v); };
      const u = { id: updateId, name, args: copy(args), settle: once(resolve), fail: once(reject), moved: () => { run.updates.delete(updateId); once(reject)(grpc(14, "workflow update aborted, the Run continued")); } };
      this.job(run, { kind: "update", u, gone: u.moved });
    });
    answer.catch(() => {}); run.updates.set(updateId, answer); return answer;
  }
  /** As the SDK's client: ten attempts for the retryable statuses. */
  async call(label, attempt) {
    for (let n = 1; ; n++) {
      await this.gate(label);
      try { return await attempt(); }
      catch (error) { const code = error instanceof ServiceError ? error.cause.code : 0; if (n >= 10 || (code !== 8 && code !== 14)) throw error; await this.sleep(Math.min(5000, 1.7 ** n * (code === 8 ? 1000 : 100))); }
    }
  }
  makeClient() {
    const query = (id, def, args) => this.call(`query ${def.name} ${id}`, async () => { const run = this.runs.get(id); if (!run) throw new WorkflowNotFoundError("not found", id, undefined); if (this.queryBusy(run)) throw grpc(8, "query buffer full");
      while (!run.handlers.has(def.name)) await this.sleep(5); return copy(als.run({ run }, () => run.handlers.get(def.name).fn(...copy(args)))); });
    const wf = {
      getHandle: (id) => ({
        workflowId: id, query: async (def, ...args) => { const v = await query(id, def, args); await this.gate(`queryAnswer ${def.name} ${id}`); return v; },
        executeUpdate: async (def, { args, updateId }) => { const v = await this.call(`update ${def.name} ${id}`, () => this.update(id, def.name, args, updateId)); await this.gate(`updateAnswer ${def.name} ${id}`); this.lose(`updateAnswer ${def.name} ${id}`); return v; },
        describe: async () => { const run = this.runs.get(id); if (!run) throw new WorkflowNotFoundError("not found", id, undefined); return { workflowId: id, type: run.type, taskQueue: "q", status: { name: run.status }, memo: run.memo }; },
        result: async () => { const run = this.runs.get(id); await run.done; return copy(run.result); },
      }),
      start: async (type, options) => { await this.gate(`start ${options.workflowId}`); this.begin(type, options); },
      executeUpdateWithStart: async (def, { args = [], updateId, startWorkflowOperation: op }) => {
        const { workflowTypeOrFunc: type, options } = op; const id = options.workflowId;
        const v = await this.call(`updateWithStart ${def.name} ${id}`, () => { this.begin(type, options); return this.update(id, def.name, args, updateId); });
        await this.gate(`updateAnswer ${def.name} ${id}`); this.lose(`updateAnswer ${def.name} ${id}`); return v;
      },
    };
    return { workflow: wf, withAbortSignal: (_s, fn) => fn(), options: { namespace: "default" } };
  }
  lose(label) { if (this.fault(label)) { this.log.push(`lost ${label}`); throw new Error(`transport: the answer of ${label} was lost`); } }
  begin(type, options) {
    const held = this.runs.get(options.workflowId);
    const live = held && (held.status === "RUNNING" || held.status === "CONTINUED");
    if (held && (live || options.workflowIdReusePolicy === "REJECT_DUPLICATE")) {
      if (live && options.workflowIdConflictPolicy === "USE_EXISTING") return;
      throw new WorkflowExecutionAlreadyStartedError("already started", options.workflowId, type);
    }
    this.start(options.workflowId, type, options.args[0]).memo = options.memo;
  }
  async slot() { if (this.busy >= this.slots) await new Promise((res) => this.slotQueue.push(res)); else this.busy++; }
  free() { const next = this.slotQueue.shift(); if (next) next(); else this.busy--; }
  activity(run, name, args) {
    const given = copy(args); const label = `activity ${name} ${run.id}`;
    return cancellable((resolve, reject) => {
      (async () => {
        for (let attempt = 1; ; attempt++) {
          await this.gate(`${label} ${attempt}`); await this.slot();
          let freed = false; const free = () => { if (!freed) { freed = true; this.free(); } };
          try {
            const env = new MockActivityEnvironment({ taskQueue: "q", attempt }, { client: this.client });
            const work = als.run({ run: null, actor: label }, () => env.run(this.acts[name], ...given));
            let timer; const limit = new Promise((_r, no) => { timer = { kind: "limit", at: clock.now + this.activityMs, res: () => { env.cancel("TIMED_OUT"); no(new Error("start to close")); } }; this.timers.push(timer); });
            work.catch(() => {});
            const value = await Promise.race([work, limit]).finally(() => { const i = this.timers.indexOf(timer); if (i >= 0) this.timers.splice(i, 1); });
            free(); await this.gate(`${label} done`);
            return this.job(run, { kind: "activity", run: () => { run.events += 3; resolve(copy(value)); } });
          } catch (error) {
            free();
            if (run.status !== "RUNNING") return;
            if (error instanceof ApplicationFailure && error.nonRetryable) { this.log.push(`fails ${label}: ${error.message}`); return this.job(run, { kind: "activity", run: () => { run.events += 3; reject(new ActivityFailure("Activity task failed", name, "id", "NON_RETRYABLE_FAILURE", "w", error)); } }); }
            this.log.push(`${clock.now} retry ${label} ${attempt}: ${error.message.slice(0, 90)}`);
            await this.sleep(1000 * Math.min(60, 2 ** (attempt - 1)));
          }
        }
      })();
    });
  }
  adr = Adr;
  population(config, name = "P", rest = [null, null, null]) { return new PopulationClient(this.client, "q", name, config, ...rest); }
  processes() { return new ProcessClient(this.client, "q"); }
  registry(run) { const out = []; for (const lookup of [{ kind: "message", name: "order-confirmed", channel: null, deployments: null }, { kind: "signal", address: { name: "orders-recalled" } }]) { let after = null; for (;;) { const page = als.run({ run }, () => run.handlers.get("registryLookup").fn(Adr.keyedLookup(lookup), after)); out.push(...page.chains); if (!page.more) break; after = page.chains.at(-1); } } return [...new Set(out)]; }
  waits(run) { const v = JSON.parse(als.run({ run }, () => run.handlers.get("hostView").fn(0)).text); return (v.view?.addresses ?? []).length > 0; }
  ask(id, name, ...args) { const run = this.runs.get(id); return als.run({ run }, () => run.handlers.get(name).fn(...args)); }
}
/** Runs the world until `promise` settles or `ms` of its time passed. */
export async function until(world, promise, ms = 600000) {
  let out; promise.then((value) => { out = { value }; }, (error) => { out = { error }; });
  const end = clock.now + ms; await world.settle();
  while (out === undefined && clock.now < end) if (!await world.nextTimer()) break;
  return out ?? { pending: true };
}
export async function done(world, promise, hold) {
  let out; promise.then((value) => { out = { value }; }, (error) => { out = { error }; });
  for (let i = 0; i < world.patience + 1 && out === undefined; i++) { await world.settle(hold); if (out === undefined && world.patience > 0) await new Promise((r) => setTimeout(r, 10)); }
  return out ?? { pending: true };
}
export const durable = { scheduling: "durable", effectStartToCloseMs: 60000, historyEventBudget: null };
export const flow = (id, a, b) => `<bpmn:sequenceFlow id="${id}" sourceRef="${a}" targetRef="${b}" />`;
export const xml = (id, body, defs = "") => `<?xml version="1.0" encoding="UTF-8"?><bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:xsi="http://www.w3.org/2001/XMLSchema-instance" xmlns:camunda="http://camunda.org/schema/1.0/bpmn" id="D_${id}" targetNamespace="urn:probe:${id}">${defs}<bpmn:signal id="Sig" name="S" /><bpmn:message id="Msg" name="M" /><bpmn:process id="${id}" isExecutable="true" camunda:historyTimeToLive="P1D">${body}</bpmn:process></bpmn:definitions>`;

/** Runs `fn` as one named client, so the scheduler ranks all of its calls together. */
export const as = (actor, fn) => als.run({ run: null, actor }, fn);
/** Probabilistic concurrency testing: one random priority an actor, `changes` points at which the running actor falls behind all. */
export function priorities(random, changes = 2, span = 400) {
  const rank = new Map(); const points = new Set(Array.from({ length: changes }, () => Math.floor(random() * span))); let step = 0, low = 0;
  return (open) => {
    for (const g of open) if (!rank.has(g.actor)) rank.set(g.actor, 1 + random());
    let best = 0; open.forEach((g, i) => { if (rank.get(g.actor) > rank.get(open[best].actor)) best = i; });
    if (points.has(step++)) { rank.set(open[best].actor, --low); }
    return best;
  };
}
