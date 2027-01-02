/**
 * Whether the actions and completions of healthy instances go on beside silent ones (`.github/completions-beside.md` has the question, the parts and the bars).
 * usage: node sendings-beside.measure.ts cured|without|today <seconds that the whole may take>. `without` lacks the two cures of this trial, and `today` is the release before the change. A figure begins with READING, a verdict with RESULT.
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
assert.ok(lane === "cured" || lane === "without" || lane === "today");
const endsAt = Date.now() + Number(secondsText) * 1_000;
const baseUrl = process.env.BPMN_TEST_POSTGRES_URL!;

/** How long an engine that works takes. */
const answerMs = 30;
/** How often the database is asked what is stored by now, so a time of storing is at most this much too late. */
const lookMs = 50;

type Kind = "actions" | "completions";
const familyOf: Readonly<Record<Kind, string>> = { actions: "operate.incident-action", completions: "work.completion" };

const names = lane === "today" ? ["E1", "E2"] : ["E1", "E2", "G1", "G2", "H1", "H2", "H3", "J1", "J2", ...lane === "cured" ? ["K1"] : []];
const results = new Map(names.map((name) => [name, "NOT MEASURED"]));
const tell = (text: string) => { console.log(`READING ${lane}: ${text}`); };
const bar = (name: string, holds: boolean, figures: string) => {
  assert.ok(results.has(name), `no bar is called ${name}`);
  results.set(name, `${holds ? "HOLDS" : "FALLS"}: ${figures}`);
  console.log(`RESULT ${lane}${lane === "cured" ? "" : " (a cure is out, .github/completions-beside-2.md says which bars are wanted red)"}: ${name}: ${results.get(name)!}`);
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
  /** How often one action was under way at the same moment, by its identifier. */
  readonly underWayOfOne = new Map<string, number>();
  readonly mostOfOne = new Map<string, number>();

  async ask<Answer>(instance: string, commandId: string, sendBeforeEpochMs: number, answer: Answer): Promise<Answer> {
    if (Date.now() >= sendBeforeEpochMs) throw new Error("the attempt is over");
    if (this.stored.has(commandId)) this.afterItsEnd.push(commandId);
    if (!this.firstAsked.has(commandId)) this.firstAsked.set(commandId, Date.now());
    this.asked += 1;
    this.most = Math.max(this.most, this.now += 1);
    const ofInstance = (this.underWay.get(instance) ?? 0) + 1;
    this.underWay.set(instance, ofInstance);
    this.mostOfInstance.set(instance, Math.max(this.mostOfInstance.get(instance) ?? 0, ofInstance));
    const ofOne = (this.underWayOfOne.get(commandId) ?? 0) + 1;
    this.underWayOfOne.set(commandId, ofOne);
    this.mostOfOne.set(commandId, Math.max(this.mostOfOne.get(commandId) ?? 0, ofOne));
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
      this.underWayOfOne.set(commandId, this.underWayOfOne.get(commandId)! - 1);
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

  /** How long the program under test takes to name what is due, with every place free. */
  const lookTakes = async (): Promise<number> => {
    const began = performance.now();
    await offered();
    return performance.now() - began;
  };

  return { engine, give, begin, counted, until, start, given, failures, lookTakes,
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

/** 200 Retries of one instance that answers. */
async function oneWell(): Promise<void> {
  await played("actions", "one-well", 240_000, async ({ engine, give, begin, counted, until, work }) => {
    await begin(["well-0000"]);
    const ids: string[] = [];
    for (let number = 1; number <= 200; number += 1) ids.push(await give("well-0000", number));
    await counted(lane === "today" ? 200 : 3);
    await work();
    const isThrough = await until(180_000, () => ids.every((id) => engine.stored.has(id)));
    const lastMs = Math.max(...engine.stored.values()) - engine.began;
    const most = engine.mostOfInstance.get("well-0000") ?? 0;
    const aSecond = engine.stored.size / (lastMs / 1_000);
    tell(`200 Retries of one healthy instance: ${aSecond.toFixed(1)} a second, compare it with the other lanes`);
    bar("E1", isThrough && most <= 3 && aSecond >= 12.6, `${aSecond.toFixed(1)} a second, at least 12.6 is wanted, half of what the release before the change reached in the first trial; ${String(engine.stored.size)} of 200 stored, the last ${s(lastMs)} after the first question, at most ${String(most)} of them at once; at most 3 is allowed`);
    const order = [...engine.firstAsked.keys()];
    const overtaken = order.filter((id, place) => Math.abs(ids.indexOf(id) - place) > 2).length;
    bar("E2", overtaken === 0, `${String(overtaken)} of 200 were sent more than two places away from the order in which they were given; 0 is allowed`);
  });
}

/** Three Retries of an instance get no answer for 200 s, a fourth is given shortly before the instance answers again. */
async function fourth(): Promise<void> {
  await played("actions", "fourth", 420_000, async ({ engine, give, begin, counted, until, work }) => {
    let isAwake = false;
    engine.answers = () => isAwake ? answerMs : null;
    await begin(["silent-0000"]);
    const ids: string[] = [];
    for (let number = 1; number <= 3; number += 1) ids.push(await give("silent-0000", number));
    await counted(3);
    await work();
    assert.ok(await until(30_000, () => engine.firstAsked.size === 3), "the three were not sent");
    await until(Math.max(0, engine.began + 190_000 - Date.now()), () => false);
    ids.push(await give("silent-0000", 4));
    await until(Math.max(0, engine.began + 200_000 - Date.now()), () => false);
    const wasHeldBack = !engine.firstAsked.has(ids[3]!);
    bar("G1", wasHeldBack && engine.firstAsked.size === 3, `${String(engine.firstAsked.size)} of the four were sent while the instance was silent; the three alone are wanted`);
    isAwake = true;
    const woke = Date.now();
    const isThrough = await until(180_000, () => ids.every((id) => engine.stored.has(id)));
    const waited = (engine.firstAsked.get(ids[3]!) ?? Infinity) - woke;
    bar("G2", isThrough && waited <= 70_000, `the fourth was sent ${s(waited)} after the instance answered again, and ${String(engine.stored.size)} of 4 are stored; at most 70 s is allowed`);
  });
}

/** Two Workers at once: healthy instances, silent ones, and many Retries of one. */
async function twoWorkers(): Promise<void> {
  await played("actions", "two-workers", 240_000, async ({ engine, give, begin, counted, until, work }) => {
    engine.answers = (instance) => isSilentOne(instance) ? null : answerMs;
    const [silents, wells] = [silentOnes(30), wellOnes(150)];
    await begin([...silents, ...wells, "well-many"]);
    const ids: string[] = [];
    for (const instance of silents) await give(instance);
    for (const instance of wells) ids.push(await give(instance));
    for (let number = 1; number <= 100; number += 1) ids.push(await give("well-many", number));
    await counted(183);
    await Promise.all([work(), work()]);
    const isThrough = await until(60_000, () => ids.every((id) => engine.stored.has(id)));
    // The silent ones are asked again and again meanwhile.
    await until(45_000, () => false);
    const often = [...engine.mostOfOne].filter(([, most]) => most > 1);
    bar("H1", often.length === 0 && engine.mostOfOne.size >= 250, `${String(often.length)} of ${String(engine.mostOfOne.size)} actions were under way twice at the same moment, none of at least 250 is wanted ${JSON.stringify(often.slice(0, 5))}`);
    bar("H2", isThrough && engine.afterItsEnd.length === 0, `${String(ids.filter((id) => engine.stored.has(id)).length)} of 250 stored; sent again after its end was stored: ${String(engine.afterItsEnd.length)}, 0 is allowed`);
    const most = engine.mostOfInstance.get("well-many") ?? 0;
    bar("H3", most <= 6, `at most ${String(most)} Retries of one instance under way at once by two Workers; three for each Worker are allowed`);
    tell(`two-workers: ${String(engine.asked)} questions in all, at most ${String(engine.most)} at once`);
  });
}

/** One healthy instance with 5,000 Retries, and the action of another one beside them. */
async function thousands(): Promise<void> {
  await played("actions", "thousands", 300_000, async ({ engine, give, begin, counted, until, work, lookTakes }) => {
    await begin(["well-many", "well-0000"]);
    for (let number = 1; number <= 5_000; number += 1) await give("well-many", number);
    await counted(3);
    const looks: number[] = [];
    for (let turn = 0; turn < 20; turn += 1) looks.push(await lookTakes());
    looks.sort((left, right) => left - right);
    tell(`one look at 5,000 open Retries of one instance: median ${looks[10]!.toFixed(0)} ms, longest ${looks[19]!.toFixed(0)} ms`);
    await work();
    assert.ok(await until(30_000, () => engine.firstAsked.size > 0));
    await until(20_000, () => false);
    const aSecond = engine.stored.size / ((Date.now() - engine.began) / 1_000);
    bar("J1", aSecond >= 10, `${aSecond.toFixed(1)} a second beside 5,000 open ones; at least 10 is wanted`);
    const waits: number[] = [];
    for (let number = 1; number <= 5; number += 1) {
      const before = Date.now();
      const id = await give("well-0000", number);
      await until(10_000, () => engine.firstAsked.has(id));
      waits.push((engine.firstAsked.get(id) ?? Infinity) - before);
    }
    bar("J2", waits.every((ms) => ms <= 3_500), `five actions of another instance were sent after ${waits.map(s).join(", ")}; at most 3.5 s is allowed`);
  });
}

/** What the guide of the Worker says of a new completion while the Worker asks a hundred silent ones for the first time. */
async function newOnes(): Promise<void> {
  await played("completions", "new-ones", 240_000, async ({ engine, give, begin, counted, until, work }) => {
    engine.answers = (instance) => isSilentOne(instance) ? null : answerMs;
    const [silents, late] = [silentOnes(100), wellOnes(16)];
    await begin([...silents, ...late]);
    for (const instance of silents) await give(instance);
    await counted(100);
    await work();
    assert.ok(await until(30_000, () => engine.firstAsked.size > 4));
    const waits: number[] = [];
    for (const instance of late) {
      const next = Date.now() + 5_130;
      const before = Date.now();
      const id = await give(instance);
      await until(5_000, () => engine.firstAsked.has(id));
      waits.push((engine.firstAsked.get(id) ?? Infinity) - before);
      await pause(Math.max(0, next - Date.now()));
    }
    bar("K1", waits.every((ms) => ms <= 4_500), `16 new ones were sent after ${waits.map(s).join(", ")}; the guide says about two seconds and four at the latest, at most 4.5 s is allowed`);
  });
}

tell(`the source under test is ${"listUnansweredActions" in PostgresqlOperateRecoveryCandidateSource.prototype ? "the change" : "the release before it"}`);
assert.equal("listUnansweredActions" in PostgresqlOperateRecoveryCandidateSource.prototype, lane !== "today", "the wrong source was built, nothing was measured");
await oneWell();
if (lane !== "today") {
  await fourth();
  await twoWorkers();
  await thousands();
}
if (lane === "cured") await newOnes();
for (const [name, result] of results) if (result === "NOT MEASURED") console.log(`RESULT ${lane}: ${name}: NOT MEASURED`);
process.exit([...results.values()].includes("NOT MEASURED") ? 1 : 0);
