/**
 * Whether the actions and completions of healthy instances go on beside silent ones (`.github/completions-beside.md` has the question, the parts and the bars).
 * usage: node sendings-beside.measure.ts cured|today <seconds that the whole may take>. A figure begins with READING, a verdict with RESULT.
 * The Worker is the product's own with all its families, its settings, lists and leases, on a real PostgreSQL. Only the engine is a stand-in.
 */
import assert from "node:assert/strict";
import { setTimeout as pause } from "node:timers/promises";

import { OperatePostgresqlRecoveryFamily, PostgresqlIncidentActionRepository, PostgresqlOperateRecoveryCandidateSource } from "@bpmn-lean/platform-operate";
import type { IncidentActionBinding } from "@bpmn-lean/platform-operate";
import { PostgresqlWorkRecoveryCandidateSource, PostgresqlWorkRepository, WorkPostgresqlRecoveryFamily } from "@bpmn-lean/platform-work";
import type { WorkCompletionBinding } from "@bpmn-lean/platform-work";

import { migratedDatabase } from "../../../../foundation/postgresql-runtime/test/support/migrated-database.ts";
import { incidentAudit } from "../../../../modules/operate/test/support/incident-action-repository-contract.ts";
import { processPublication } from "../../../../modules/operate/test/support/process-instance-repository-contract.ts";
import { claimInput, completionAudit, completionBinding } from "../../../../modules/work/test/support/work-repository-contract.ts";
import { openLists, retryOf, reviewOf } from "../support/open-lists.ts";

const { createRecoveryWorker } = await import(new URL("../../dist/composition.js", import.meta.url).href) as typeof import("../../src/composition.ts");
const { readRecoveryWorkerConfig } = await import(new URL("../../dist/config.js", import.meta.url).href) as typeof import("../../src/config.ts");

const [lane, secondsText] = process.argv.slice(2);
assert.ok(lane === "cured" || lane === "today");
const endsAt = Date.now() + Number(secondsText) * 1_000;
const baseUrl = process.env.BPMN_TEST_POSTGRES_URL!;

/** How long an engine that works takes. */
const answerMs = 30;
/** How often the database is asked what is stored by now, so a time of storing is at most this much too late. */
const lookMs = 50;

type Kind = "actions" | "completions";
const familyOf: Readonly<Record<Kind, string>> = { actions: "operate.incident-action", completions: "work.completion" };

const results = new Map<string, string>([...["actions", "completions"].flatMap((kind) => ["A", "B1", "B2", "B3", "C1", "C2", "D1", "D2"].map((name) => `${kind} ${name}`)), "actions E1", "actions E2", "actions F1", "actions F2"]
  .map((name) => [name, "NOT MEASURED"]));
const tell = (text: string) => { console.log(`READING ${lane}: ${text}`); };
const bar = (name: string, holds: boolean, figures: string) => {
  assert.ok(results.has(name), `no bar is called ${name}`);
  results.set(name, `${holds ? "HOLDS" : "FALLS"}: ${figures}`);
  console.log(`RESULT ${lane}${lane === "today" ? " (the cure is out, RED IS WANTED HERE)" : ""}: ${name}: ${results.get(name)!}`);
};
const s = (ms: number): string => `${(ms / 1_000).toFixed(2)} s`;

async function part(name: string, limitMs: number, run: () => Promise<void>): Promise<void> {
  const limit = Math.min(limitMs, endsAt - Date.now() - 10_000);
  const began = Date.now();
  let timer: ReturnType<typeof setTimeout> | undefined;
  try {
    assert.ok(limit > 20_000, "no time is left for it");
    await Promise.race([run(), new Promise<never>((_, reject) => { timer = setTimeout(() => { reject(new Error(`cut off after ${s(limit)}`)); }, limit); })]);
  } catch (error) {
    tell(`PART NOT WHOLE, ${name}: ${String(error instanceof Error ? error.stack : error).slice(0, 900)}`);
  } finally {
    clearTimeout(timer);
    tell(`${name} took ${s(Date.now() - began)}`);
  }
}

// ---- The engine

/** It takes an input once under its identifier. A silent instance keeps what it was sent and answers once it wakes, if somebody still waits. */
class StandIn {
  /** How long the answer of an instance takes, `null` while it is silent. */
  answers: (instance: string) => number | null = () => answerMs;
  readonly firstAsked = new Map<string, number>();
  readonly stored = new Map<string, number>();
  /** What was sent again although its end was stored, which must never be. */
  readonly afterItsEnd: string[] = [];
  readonly underWay = new Map<string, number>();
  asked = 0;
  now = 0;
  most = 0;
  readonly mostOfInstance = new Map<string, number>();

  async ask<Answer>(instance: string, commandId: string, sendBeforeEpochMs: number, answer: Answer): Promise<Answer> {
    if (Date.now() >= sendBeforeEpochMs) throw new Error("the attempt is over");
    if (this.stored.has(commandId)) this.afterItsEnd.push(commandId);
    if (!this.firstAsked.has(commandId)) this.firstAsked.set(commandId, Date.now());
    this.asked += 1;
    this.most = Math.max(this.most, this.now += 1);
    const ofInstance = (this.underWay.get(instance) ?? 0) + 1;
    this.underWay.set(instance, ofInstance);
    this.mostOfInstance.set(instance, Math.max(this.mostOfInstance.get(instance) ?? 0, ofInstance));
    try {
      const began = Date.now();
      for (;;) {
        const takes = this.answers(instance);
        if (takes !== null && Date.now() - began >= takes) return answer;
        if (Date.now() >= sendBeforeEpochMs) throw new Error("the engine did not answer in time");
        await pause(takes === null ? 20 : Math.max(1, Math.min(takes - (Date.now() - began), sendBeforeEpochMs - Date.now())));
      }
    } finally {
      this.now -= 1;
      this.underWay.set(instance, this.underWay.get(instance)! - 1);
    }
  }

  get began(): number {
    return Math.min(...this.firstAsked.values());
  }
}

/** A database, its instances, what is given on them, and the Worker. Every part has one of its own. */
async function scene(kind: Kind, name: string) {
  const { runtime, connectionString, createMigrated, drop } = migratedDatabase(baseUrl, `beside-${kind}-${name}`);
  await createMigrated();
  const lists = openLists(runtime);
  const engine = new StandIn();
  const actions = new PostgresqlIncidentActionRepository(runtime);
  const work = new PostgresqlWorkRepository(runtime);
  const given = new Set<string>();
  const failures = new Map<string, number>();

  /** Gives one action, or a completion whose person has gone, and returns when that is stored. */
  const give = async (instance: string, number = 1, isCancel = false): Promise<string> => {
    const actionId = `${isCancel ? "cancel" : "do"}-${instance}-${String(number).padStart(4, "0")}`;
    given.add(actionId);
    if (kind === "actions") {
      const retry = retryOf(instance);
      const incidentId = { ...retry.incident.id, generation: number };
      const { instance: hostingInstance, locator } = processPublication(instance);
      const binding: IncidentActionBinding = isCancel
        ? { actionId, actorId: "otto", hostingInstance, locator, interaction: { kind: "cancelInstance", processInstanceId: instance } }
        : { ...retry, actionId, incident: { ...retry.incident, id: incidentId }, interaction: { kind: "retryIncident", incidentId } };
      await actions.reserve(binding, incidentAudit(binding, "reserved"));
      return actionId;
    }
    const task = reviewOf(instance);
    const own = <Event extends object>(event: Event) => ({ ...event, ...task });
    const { audit: { claimed, idempotent, conflict }, ...claim } = claimInput(`claim-${instance}`, "ada", 0, `claim-${instance}`);
    await work.claimTask({ ...claim, task, audit: { claimed: own(claimed), idempotent: own(idempotent), conflict: own(conflict) } });
    const binding: WorkCompletionBinding = { ...completionBinding(actionId), actorId: "ada", task };
    assert.equal((await work.reserveCompletion({ binding, audit: completionAudit(binding, "reserved") })).kind, "reserved");
    await work.beginCompletionSubmission(actionId, binding);
    // It belongs to its person for a minute, and only then to the Worker.
    const { rowCount } = await runtime.query({ text: "UPDATE bpmn_platform.work_completions SET submission_started_at = submission_started_at - interval '61 seconds' WHERE action_id = $1", values: [Buffer.from(actionId)] });
    assert.equal(rowCount, 1);
    return actionId;
  };

  /** Registers the instances and lets each be read once, so that the Worker has nothing else to do about them. */
  const begin = async (instances: readonly string[]): Promise<void> => {
    await lists.start(...instances);
    await lists.look();
    await lists.turn();
  };

  const offered = async (): Promise<number> => kind === "actions"
    ? (await new PostgresqlOperateRecoveryCandidateSource(runtime).listCandidateKeys(OperatePostgresqlRecoveryFamily.IncidentAction, 1_000)).length
    : (await new PostgresqlWorkRecoveryCandidateSource(runtime).listCandidateKeys(WorkPostgresqlRecoveryFamily.WorkCompletion, 1_000)).length;
  /** The list of the program under test has to offer what was given, or nothing of the part says anything. */
  const counted = async (wanted: number): Promise<void> => {
    const own = await offered();
    assert.equal(own, wanted, `THE FILL IS WRONG, nothing was measured: the list offers ${String(own)}`);
    tell(`${kind} ${name}: ${String(given.size)} given, the program under test offers ${String(own)}`);
  };

  const outbox = kind === "actions" ? "operate_incident_action_audit_outbox" : "work_audit_outbox";
  const look = async (): Promise<void> => {
    const { rows } = await runtime.query({ text: `SELECT action_id, action_outcome FROM bpmn_platform.${outbox} WHERE action_outcome IN ('committed', 'rejected', 'outcomeUnknown')` });
    const now = Date.now();
    for (const { action_id: id, action_outcome: outcome } of rows) {
      const actionId = Buffer.from(id as Uint8Array).toString();
      if (!given.has(actionId) || engine.stored.has(actionId)) continue;
      engine.stored.set(actionId, now);
      if (outcome !== "committed") failures.set(`STORED AS ${String(outcome)}`, (failures.get(`STORED AS ${String(outcome)}`) ?? 0) + 1);
    }
  };
  const until = async (limitMs: number, isOver: () => boolean): Promise<boolean> => {
    for (const stop = Date.now() + limitMs; Date.now() < stop;) {
      await look();
      if (isOver()) return true;
      await pause(lookMs);
    }
    return false;
  };

  const start = async (workerId: string): Promise<Readonly<{ stop: () => Promise<number> }>> => {
    const silence: unknown = new Proxy(async () => { throw new Error("the stand-in has no such answer"); }, { get: (_, key) => key === "then" ? undefined : silence });
    const command = (request: Readonly<{ hostingProcessInstanceId: string }>, commandId: string, before: number) =>
      engine.ask(request.hostingProcessInstanceId, commandId, before, { kind: "semantic", commandId, outcome: "committed", code: null });
    const operations = {
      runningInstances: async () => await Promise.resolve({ instances: [...instancesOf(given)].map((processInstanceId) => ({ processInstanceId, mark: "run:1" })), next: null }),
      submitIncidentOperation: async (request: Readonly<{ hostingProcessInstanceId: string; stimulus: Readonly<{ commandId: string }> }>, before: number) => await command(request, request.stimulus.commandId, before),
      cancelInstance: async (request: Readonly<{ hostingProcessInstanceId: string; commandId: string }>, before: number) => await command(request, request.commandId, before),
    };
    const completing = {
      completeWork: async (request: Readonly<{ hostingProcessInstanceId: string; stimulus: Readonly<{ commandId: string }> }>, before: number) => {
        const { code: _, ...answer } = await command(request, request.stimulus.commandId, before);
        return { ...answer, reason: null };
      },
    };
    const withRest = (own: object) => new Proxy(own, { get: (target, key) => Reflect.get(target, key) ?? silence });
    const whole = withRest({ processReading: { read: lists.read }, processOperations: withRest(operations), processWork: withRest(completing), close: async () => undefined, ensureConnected: async () => undefined });
    const worker = await createRecoveryWorker(readRecoveryWorkerConfig({
      PLATFORM_POSTGRESQL_RUNTIME_URL: connectionString, PLATFORM_RECOVERY_WORKER_ID: workerId, PLATFORM_PROJECTION_REFRESH_AFTER_MS: "5000",
      PLATFORM_ENGINE_DEPLOYMENT_JSON: JSON.stringify({ profiles: {}, servedRequirements: { timers: true, messages: true, effects: true, userTasks: true, calls: true } }),
    }), {
      createEngineRuntime: () => whole as never, checkReadiness: async () => undefined, report: () => undefined,
      reportFailure: (family, error) => {
        const failure = `${family}: ${String(error instanceof Error ? error.message : error).slice(0, 120)}`;
        failures.set(failure, (failures.get(failure) ?? 0) + 1);
      },
    });
    worker.run().catch((error: unknown) => { failures.set(`THE WORKER ENDED: ${String(error)}`, 1); });
    let stopped: Promise<number> | null = null;
    return { stop: () => stopped ??= (async () => { const began = Date.now(); await worker.close(); return Date.now() - began; })() };
  };

  return { engine, give, begin, counted, until, start, given, failures,
    end: async (): Promise<void> => {
      tell(`${kind} ${name}: at most ${String(engine.most)} questions at once, ${String(engine.asked)} in all; sent again after its end was stored: ${String(engine.afterItsEnd.length)}; failures told: ${JSON.stringify([...failures])}`);
      await drop();
    } };
}

const instancesOf = (given: ReadonlySet<string>): ReadonlySet<string> => new Set([...given].map((id) => id.slice(id.indexOf("-") + 1, id.lastIndexOf("-"))));
// The silent ones come first in every order of the lists, by key and by age.
const silentOnes = (count: number): string[] => Array.from({ length: count }, (_, index) => `silent-${String(index).padStart(4, "0")}`);
const wellOnes = (count: number): string[] => Array.from({ length: count }, (_, index) => `well-${String(index).padStart(4, "0")}`);
const isSilentOne = (instance: string): boolean => instance.startsWith("silent");

/** Runs `body` with a Worker, and ends the Worker and the scene also where a part is cut off. */
async function played(kind: Kind, name: string, limitMs: number, body: (scene: Awaited<ReturnType<typeof makeScene>>) => Promise<void>): Promise<void> {
  const own: { scene: Awaited<ReturnType<typeof makeScene>> | null } = { scene: null };
  await part(`${kind} ${name}`, limitMs, async () => {
    own.scene = await makeScene(kind, name);
    await body(own.scene);
  });
  await Promise.race([(async () => { await own.scene?.stopAll(); await own.scene?.end(); })().catch((error: unknown) => { tell(`${kind} ${name}: its end failed: ${String(error)}`); }), pause(45_000)]);
}
async function makeScene(kind: Kind, name: string) {
  const own = await scene(kind, name);
  const workers: Readonly<{ stop: () => Promise<number> }>[] = [];
  return { ...own,
    work: async (): Promise<Readonly<{ stop: () => Promise<number> }>> => { const worker = await own.start(`worker-${String(workers.length + 1)}`); workers.push(worker); return worker; },
    stopAll: async (): Promise<void> => { await Promise.all(workers.map(async ({ stop }) => await stop())); } };
}

// ---- The parts

const plainMs = new Map<Kind, number>();

/** From the first question of the family to the last of the 200 that is stored. */
async function beside(kind: Kind, silent: number, limitMs: number): Promise<void> {
  const name = `beside-${String(silent)}`;
  await played(kind, name, limitMs + 60_000 + (silent > 1 ? 70_000 : 0), async ({ engine, give, begin, counted, until, work }) => {
    engine.answers = (instance) => isSilentOne(instance) ? null : answerMs;
    const [silents, wells, late] = [silentOnes(silent), wellOnes(200), Array.from({ length: 12 }, (_, index) => `well-late-${String(index).padStart(2, "0")}`)];
    await begin([...silents, ...wells, ...silent > 1 ? late : []]);
    const ids: string[] = [];
    for (const instance of silents) await give(instance);
    for (const instance of wells) ids.push(await give(instance));
    await counted(silent + 200);
    await work();
    const isThrough = await until(limitMs, () => ids.every((id) => engine.stored.has(id)));
    const through = ids.filter((id) => engine.stored.has(id));
    const lastMs = Math.max(...through.map((id) => engine.stored.get(id)!)) - engine.began;
    const figures = isThrough ? `the last of 200 stored ${s(lastMs)} after the first question` : `${String(through.length)} of 200 stored within ${s(limitMs)}`;
    if (silent === 0) {
      if (isThrough) plainMs.set(kind, lastMs);
      return bar(`${kind} A`, isThrough, figures);
    }
    const plain = plainMs.get(kind);
    if (plain === undefined) throw new Error("the time without a silent one is missing, so nothing can be compared");
    const allowed = silent === 1 ? 2_000 : 5_000;
    bar(`${kind} ${silent === 1 ? "B1" : "B2"}`, isThrough && lastMs <= plain + allowed, `${figures}, ${s(plain)} without a silent one; at most ${s(allowed)} later is allowed; ${String(silents.filter((id) => engine.firstAsked.has(`do-${id}-0001`)).length)} silent ones were tried`);
    if (silent === 1) return;
    // Now only silent ones are left.
    const waits: number[] = [];
    for (const instance of late) {
      const next = Date.now() + 5_000;
      const before = Date.now();
      const id = await give(instance);
      await until(4_900, () => engine.firstAsked.has(id));
      waits.push(engine.firstAsked.has(id) ? Math.max(0, engine.firstAsked.get(id)! - before) : Infinity);
      await pause(Math.max(0, next - Date.now()));
    }
    bar(`${kind} B3`, Math.max(...waits) <= 3_500, `12 new ones, one each 5 s while only silent ones are left, sent after ${waits.map((ms) => ms === Infinity ? "over 4.9 s" : s(ms)).join(", ")}; at most 3.5 s is allowed`);
  });
}

/** 300 are due and the engine is silent for a minute. */
async function outage(kind: Kind): Promise<void> {
  await played(kind, "outage", 330_000, async ({ engine, give, begin, counted, until, work, given }) => {
    let isAwake = false;
    engine.answers = () => isAwake ? answerMs : null;
    const wells = wellOnes(300);
    await begin(wells);
    for (const instance of wells) await give(instance);
    await counted(300);
    await work();
    assert.ok(await until(30_000, () => engine.firstAsked.size > 0));
    await until(Math.max(0, engine.began + 60_000 - Date.now()), () => false);
    bar(`${kind} C1`, engine.most <= 40, `at most ${String(engine.most)} questions at once in a minute of silence, ${String(engine.asked)} in all; at most 40 is allowed`);
    isAwake = true;
    const woke = Date.now();
    const isThrough = await until(200_000, () => engine.stored.size === given.size);
    const lastMs = Math.max(...engine.stored.values()) - woke;
    bar(`${kind} C2`, isThrough && lastMs <= 60_000, `${String(engine.stored.size)} of 300 stored, the last ${s(lastMs)} after the engine answered again; at most 60 s is allowed`);
  });
}

/** A Worker is told to stop with questions under way, and a second one does the rest. */
async function stop(kind: Kind): Promise<void> {
  await played(kind, "stop", 240_000, async ({ engine, give, begin, counted, until, work, given }) => {
    const order = new Map<string, number>(wellOnes(300).map((instance, index) => [instance, index]));
    let isAwake = false;
    // Every other one is silent, and a third of these answers after seven seconds, shortly before its attempt ends.
    engine.answers = (instance) => { const place = order.get(instance)!; return isAwake || place % 2 === 0 ? answerMs : place % 3 === 0 ? 7_000 : null; };
    await begin([...order.keys()]);
    for (const instance of order.keys()) await give(instance);
    await counted(300);
    const first = await work();
    await until(30_000, () => engine.now >= 30);
    const underWay = engine.now;
    const took = await first.stop();
    bar(`${kind} D1`, underWay >= 30 && took <= 35_000, `${String(underWay)} questions under way when it was told, ended after ${s(took)}; at least 30 under way is wanted and at most 35 s is allowed`);
    isAwake = true;
    await work();
    const isThrough = await until(120_000, () => engine.stored.size === given.size);
    bar(`${kind} D2`, isThrough && engine.afterItsEnd.length === 0, `${String(engine.stored.size)} of 300 stored after a second Worker went on; sent again after its end was stored: ${String(engine.afterItsEnd.length)}, 0 is allowed`);
  });
}

/** 200 Retries of one instance that answers. */
async function oneWell(): Promise<void> {
  await played("actions", "one-well", 240_000, async ({ engine, give, begin, counted, until, work }) => {
    await begin(["well-0000"]);
    const ids: string[] = [];
    for (let number = 1; number <= 200; number += 1) ids.push(await give("well-0000", number));
    await counted(lane === "cured" ? 3 : 200);
    await work();
    const isThrough = await until(180_000, () => ids.every((id) => engine.stored.has(id)));
    const lastMs = Math.max(...engine.stored.values()) - engine.began;
    const most = engine.mostOfInstance.get("well-0000") ?? 0;
    tell(`200 Retries of one healthy instance: ${(engine.stored.size / (lastMs / 1_000)).toFixed(1)} a second, compare it with the other lane`);
    bar("actions E1", isThrough && most <= 3, `${String(engine.stored.size)} of 200 stored, the last ${s(lastMs)} after the first question, at most ${String(most)} of them at once; at most 3 is allowed`);
    const order = [...engine.firstAsked.keys()];
    const overtaken = order.filter((id, place) => Math.abs(ids.indexOf(id) - place) > 2).length;
    bar("actions E2", overtaken === 0, `${String(overtaken)} of 200 were sent more than two places away from the order in which they were given; 0 is allowed`);
  });
}

/** 200 Retries of a silent instance, and then its Cancel and an action of another instance. */
async function oneSilent(): Promise<void> {
  await played("actions", "one-silent", 120_000, async ({ engine, give, begin, counted, until, work }) => {
    engine.answers = (instance) => isSilentOne(instance) ? null : answerMs;
    await begin(["silent-0000", "well-0000"]);
    for (let number = 1; number <= 200; number += 1) await give("silent-0000", number);
    await counted(lane === "cured" ? 3 : 200);
    await work();
    await until(5_000, () => false);
    const waits: number[] = [];
    for (const [instance, isCancel] of [["silent-0000", true], ["well-0000", false]] as const) {
      const before = Date.now();
      const id = await give(instance, 1, isCancel);
      await until(20_000, () => engine.firstAsked.has(id));
      waits.push(engine.firstAsked.has(id) ? Math.max(0, engine.firstAsked.get(id)! - before) : Infinity);
    }
    await until(30_000, () => false);
    const retries = [...engine.firstAsked.keys()].filter((id) => id.startsWith("do-silent")).length;
    bar("actions F1", waits.every((ms) => ms <= 3_500), `its Cancel was sent after ${s(waits[0]!)} and the action of another instance after ${s(waits[1]!)}; at most 3.5 s is allowed`);
    bar("actions F2", retries <= 3, `${String(retries)} of its 200 Retries were sent; at most 3 is allowed, so that Temporal has places left for its Cancel and its people`);
  });
}

tell(`the source under test is ${"listUnansweredActions" in PostgresqlOperateRecoveryCandidateSource.prototype ? "cured" : "today's"}`);
assert.equal("listUnansweredActions" in PostgresqlOperateRecoveryCandidateSource.prototype, lane === "cured", "the wrong source was built, nothing was measured");
for (const kind of ["actions", "completions"] as const) {
  for (const silent of [0, 1, 100]) await beside(kind, silent, lane === "today" && silent > 1 ? 90_000 : 60_000);
  await outage(kind);
  await stop(kind);
}
await oneWell();
await oneSilent();
for (const [name, result] of results) if (result === "NOT MEASURED") console.log(`RESULT ${lane}: ${name}: NOT MEASURED`);
process.exit([...results.values()].includes("NOT MEASURED") ? 1 : 0);
