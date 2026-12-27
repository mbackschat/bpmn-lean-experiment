/**
 * One population scenario through the whole host under a chosen order of events: the compiled Workflows, Activities and
 * clients over the stand-in for Temporal, every step of the scenario sent by a client of its own, a group of them at once.
 * What happens is judged by `interleaving-oracle.ts`. Nothing here knows a command kind, a wait kind, an Activity or an
 * Update: a step is a population command, a deployment or an instance input, and an instance input goes to the client
 * method of its kind, so what a population scenario can say takes part once a scenario says it.
 */
import { createHash } from "node:crypto";

import { registryCapacity, type JsonValue } from "@bpmn-lean/temporal-host/host";

import { TemporalStandIn, type Move, type Scheduler } from "../../temporal-host/test/temporal-stand-in.ts";
import type { PopulationScenarioDocument } from "./scenario-discovery.ts";

// The host loads after the stand-in, whose hook gives its compiled modules their `@temporalio/workflow`.
export const workflows = { ...await import("@bpmn-lean/temporal-host/workflow") } as unknown as Readonly<Record<string, (args: never) => Promise<unknown>>>;
export const { createHostActivities } = await import("@bpmn-lean/temporal-host/worker");
export const { ProcessClient, PopulationClient, inputUpdateId, processInstanceWorkflowId } = await import("@bpmn-lean/temporal-host/client");

// Two registry shards whose lookups answer one chain a page: the shards and pages a large population has, in a small one.
Object.assign(registryCapacity, { shards: 2, pageEntries: 1 });

export type Json = Readonly<Record<string, unknown>>;

/** A scenario whose steps `from` up to `to` are sent at once and every other after the one before it. */
export interface Workload {
  readonly id: string;
  readonly document: PopulationScenarioDocument;
  /** One program a deployment, in deploy order (`populationPrograms`). */
  readonly sources: readonly unknown[];
  readonly from: number;
  readonly to: number;
  /** The ingress's lowered continuation bound, `null` for its own; under one, time passes for the Workflows too. */
  readonly continuationBytes: number | null;
}

/** One step a client sent, with what it was answered and when, counted in the stand-in's moves. */
export interface Operation {
  readonly step: Json;
  /** Its index in the document's steps, a deployment before the first step at -1. */
  readonly index: number;
  issued: number;
  answered: number;
  /** When nothing the step set going was still under way: a thrown Signal goes on after its step was answered. */
  ended: number;
  answer: Answered | null;
}

/**
 * An answer in the kernel runner's form. `refusal` is the host's own code: the host took no such step, for a reason the
 * kernel does not know, so the step has no place in any order.
 */
export interface Answered {
  readonly value: JsonValue;
  readonly refusal: string | null;
  /** Whether the one receiver a command found was gone when the command reached it, so it did nothing. */
  readonly gone?: boolean;
  /** The publication revision an instance input was answered with: its commit's, a start's that or a later one. */
  readonly revision?: number | null;
  /** A population command's place in the ingress's order, `null` when its client sent it more than once. */
  readonly ordinal: number | null;
}

/** What a run came to. */
export interface Outcome {
  readonly operations: readonly Operation[];
  /** Each instance's state observation at the end, by instance identity. */
  readonly states: readonly JsonValue[];
  /** Why the run did not come to its end, `null` when it did. */
  readonly stuck: string | null;
  readonly history: readonly string[];
}

export const isDeploy = (step: Json): boolean => step["kind"] === "deploy";
export const isInstance = (step: Json): boolean => step["kind"] === "instance";
const stimulusOf = (step: Json): Json => step["stimulus"] as Json;
export const commandIdOf = (step: Json): string => isDeploy(step) ? `deploy ${String(step["definitionRef"])}`
  : (isInstance(step) ? stimulusOf(step) : step)["commandId"] as string;

/** `document` with every step's inherited time written out, the group's steps at the time of its last: one instant for all. */
function timed(document: PopulationScenarioDocument, from: number, to: number): PopulationScenarioDocument {
  let clock = 0;
  const times = (document.steps as readonly Json[]).map((step) => clock = (step["at"] as number | undefined) ?? clock);
  return { ...document, steps: (document.steps as readonly Json[]).map((step, index) => {
    const at = times[index >= from && index < to ? to - 1 : index]!;
    if (!isInstance(step)) return { ...step, at };
    const { at: _own, ...stimulus } = stimulusOf(step);
    return { ...step, at, stimulus };
  }) };
}

export function grouped(workload: Omit<Workload, "from" | "to">, from: number, to: number): Workload {
  return { ...workload, document: timed(workload.document, from, to), from, to };
}

/** The definitions no step deploys, which deploy before the first step, and then the steps. */
export function operationsOf({ document }: Workload): readonly Pick<Operation, "step" | "index">[] {
  const steps = document.steps as readonly Json[];
  const named = new Set(steps.filter(isDeploy).map((step) => step["definitionRef"]));
  return [
    ...document.definitions.filter(({ definitionRef }) => !named.has(definitionRef)).map(({ definitionRef }) =>
      ({ index: -1, step: { kind: "deploy", definitionRef, at: 0 } })),
    ...steps.map((step, index) => ({ index, step })),
  ];
}

/** A code of the host's own, which no kernel answer carries. */
const hostRefusal = (code: unknown): string | null => typeof code === "string" &&
  (code.startsWith("host.") || code.startsWith("host-") || ["workflow-unknown", "workflow-already-started"].includes(code)) ? code : null;

const population = "P";
const config = { scheduling: "external", effectStartToCloseMs: 60_000, historyEventBudget: null } as ConstructorParameters<typeof PopulationClient>[3];
/** How often a client sends a request again that brought an error, with the same command identifier. */
const resends = 25;

/** Runs `workload`, its order of events decided by `scheduler`. */
export async function run(workload: Workload, scheduler: Scheduler): Promise<Outcome> {
  let clock = 0;
  const temporal = new TemporalStandIn({
    workflows, scheduler, activities: { ...createHostActivities({ effects: async () => { throw new Error("no effect runs"); }, scriptTimeoutMs: 1_000 }) },
    nameOf: (type, _workflowId, args) => shortName(type, args as Json),
    ...(workload.continuationBytes === null ? { clock: () => clock } : {}),
  });
  const processes = new ProcessClient(temporal.client(), "q");
  const ingress = new PopulationClient(temporal.client(), "q", population, config, null, workload.continuationBytes);
  const deployed = new Map<string, number>();
  let deployments = 0;

  /**
   * A start sent once and, when its Workflow ID is taken already, answered by what the chain there retains of it, as the
   * engine API answers one sent again (`dispatchStart`); one that has no verdict yet is sent again.
   */
  const started = async (request: Parameters<typeof processes.start>[0]): Promise<Awaited<ReturnType<typeof processes.start>>> => {
    const answer = await processes.start({ ...request, memo: { start: request.start } });
    if (answer.code !== "workflow-already-started") return answer;
    const retained = await processes.describe(request.workflowId);
    if (retained === null || JSON.stringify(retained.memo?.["start"]) !== JSON.stringify(request.start)) return answer;
    const { view, revision } = await processes.hostView(request.workflowId);
    if (view !== null) return { outcome: "committed", code: null, revision };
    if (retained.running) throw new Error("the start has no verdict yet");
    return { outcome: "rejected", code: "host-start-not-committed", revision: null };
  };

  /** Sends the step once, an instance input under the name the engine API gives it, and answers in the kernel runner's form. */
  const send = async (step: Json, deploymentId: number): Promise<Answered> => {
    if (isDeploy(step)) {
      const program = workload.sources[deploymentId - 1] as JsonValue;
      const definitionRef = step["definitionRef"] as string;
      const digest = createHash("sha256").update(JSON.stringify(program)).digest("hex");
      const answer = await ingress.registerDeployment({ deploymentRequestId: `request-${String(deploymentId)}`, digest, program });
      if ("refused" in answer) {
        return { ordinal: null, refusal: hostRefusal(answer.refused),
          value: { definitionRef, outcome: { kind: "deploymentRefused", code: answer.refused } } };
      }
      deployed.set(definitionRef, answer.deploymentId);
      return { ordinal: null, refusal: null, value: { deploymentId: answer.deploymentId, definitionRef,
        versions: answer.versions.map(([key, version]) => ({ key, version })), outcome: { kind: "deployed" } } };
    }
    if (!isInstance(step)) {
      const { at: _at, ...command } = step;
      const answer = await ingress.command(step["kind"] as string, command as JsonValue & { commandId: string });
      if ("refused" in answer) return { ordinal: null, refusal: answer.refused, value: { refused: answer.refused } };
      const { commandId, ordinal, resolution } = answer;
      const { kind, outcome, code } = resolution as Json;
      return { ordinal, refusal: hostRefusal(code), gone: kind === "failed" && outcome === "rejected", value: { commandId, resolution } };
    }
    if (deploymentId === 0) return { ordinal: null, refusal: "host-definition-not-deployed", value: null };
    const stimulus = { ...stimulusOf(step), at: step["at"] } as JsonValue;
    const workflowId = processInstanceWorkflowId(population, step["instanceId"] as string);
    const kind = stimulusOf(step)["kind"] as "start" | "command" | "deliver" | "timerFire" | "effectResult";
    const answer = kind === "start"
      ? await started({ workflowId, program: workload.sources[deploymentId - 1] as JsonValue, config,
        population: { population, deploymentId }, start: stimulus })
      : await processes[kind](workflowId, stimulus, inputUpdateId(kind, stimulus));
    return { ordinal: null, revision: answer.revision, refusal: answer.code === "workflow-closed" ? answer.code : hostRefusal(answer.code),
      value: answer.code === null ? { outcome: answer.outcome } : { outcome: answer.outcome, code: answer.code } };
  };

  /** A client of its own for the step, which sends it until an answer arrives: an error tells it nothing about the step. */
  const client = async (operation: Operation): Promise<void> => {
    const { step } = operation;
    if (isDeploy(step)) deployments += 1;
    const ordinal = deployments;
    await temporal.turn(`${commandIdOf(step)} is sent`);
    operation.issued = temporal.history.length;
    const deploymentId = isDeploy(step) ? ordinal : deployed.get(step["definitionRef"] as string) ?? 0;
    for (let attempt = 1; ; attempt += 1) {
      try {
        const answer = await send(step, deploymentId);
        // Sent again, a command takes a new number and is answered from the ledger: the number is not where it took effect.
        operation.answer = attempt === 1 ? answer : { ...answer, ordinal: null };
        break;
      } catch (error) {
        if (attempt < resends) continue;
        operation.answer = { ordinal: null, refusal: null, value: { threw: String(error) } };
        break;
      }
    }
    operation.answered = temporal.history.length;
  };

  /** Whether something the answered step set going is still under way: the Signals it threw, until the ingress settled them. */
  const goesOn = ({ step, answer }: Operation): boolean => {
    if (!isInstance(step)) return false;
    const reached = answer?.revision ?? 0;
    const workflowId = processInstanceWorkflowId(population, step["instanceId"] as string);
    const holds = (revision: number): boolean =>
      ((temporal.peek(workflowId, "pendingIntents", revision, 0) as { readonly text: string } | undefined)?.text ?? "null") !== "null";
    // A start is answered with the chain's head, which a later input may have moved past the start's own commit.
    if (!holds(reached) && !(stimulusOf(step)["kind"] === "start" && Array.from({ length: reached }, (_, revision) => revision).some(holds))) return false;
    // A closed chain is told of no settlement any more.
    return temporal.run(workflowId)?.status === "RUNNING" || workflowsOf(temporal, "runPopulationIngress").some((id) => temporal.peek(id, "populationBacklog") !== 0);
  };
  const settled = (operation: Operation): boolean => {
    if (operation.answer === null) return false;
    if (operation.ended === Number.POSITIVE_INFINITY && !goesOn(operation)) operation.ended = temporal.history.length;
    return operation.ended !== Number.POSITIVE_INFINITY;
  };

  const operations: Operation[] = operationsOf(workload).map(({ step, index }) => ({ step, index, issued: Number.POSITIVE_INFINITY,
    answered: Number.POSITIVE_INFINITY, ended: Number.POSITIVE_INFINITY, answer: null }));
  let stuck: string | null = null;
  try {
    for (let next = 0; next < operations.length && stuck === null;) {
      const first = operations[next]!;
      const group = first.index >= workload.from && first.index < workload.to
        ? operations.filter(({ index }) => index >= workload.from && index < workload.to) : [first];
      next += group.length;
      clock = first.step["at"] as number;
      for (const operation of group) void temporal.as(`client of ${commandIdOf(operation.step)}`, () => client(operation));
      // Every step is asked after every move, since the first to be asked would hide when the others ended.
      if (await temporal.settle(() => group.map(settled).every((done) => done))) continue;
      stuck = `unanswered: ${group.filter((operation) => !settled(operation)).map(({ step }) => commandIdOf(step)).join(", ")}`;
    }
    if (stuck === null) await temporal.settle();
  } catch (error) {
    stuck = error instanceof Error ? error.message : String(error);
  }
  const failing = temporal.history.find((line) => line.startsWith("  failing"));
  return { operations, stuck: failing?.trim() ?? stuck, history: temporal.history, states: statesOf(temporal) };
}

/** The identifiers of the Workflows of `type`. */
const workflowsOf = (temporal: TemporalStandIn, type: string): readonly string[] =>
  [...temporal.executions.keys()].filter((workflowId) => temporal.run(workflowId)?.type === type);

/** The state observation of every instance the population holds, by identity. */
function statesOf(temporal: TemporalStandIn): readonly JsonValue[] {
  return workflowsOf(temporal, "runProcess").flatMap((workflowId) => {
    let text = "";
    for (;;) {
      const page = temporal.peek(workflowId, "observation", text.length) as { readonly length: number; readonly text: string } | undefined;
      if (page === undefined) return [];
      text += page.text;
      if (text.length >= page.length) return text === "null" ? [] : [JSON.parse(text) as JsonValue];
    }
  }).sort((left, right) => {
    const [a, b] = [left, right].map((state) => (state as Json)["instanceId"] as string) as [string, string];
    return a < b ? -1 : a > b ? 1 : 0;
  });
}

/** A Workflow's name in labels: what it hosts, by its arguments. */
function shortName(type: string, args: Json): string {
  const what = (["shard", "deploymentId", "start", "request"] as const).flatMap((key) => {
    const value = args[key];
    return typeof value === "number" ? [String(value)] : value === undefined ? [] : [(value as Json)["instanceId"] as string ?? key];
  });
  return [type.replace(/^run/u, "").replace(/Population/u, ""), ...what].join(" ");
}

/**
 * Decisions that make one order of events, few enough to read once `shrink` is done with them. An actor without a rank
 * goes as soon as it can, in the order the actors came up.
 */
export interface Plan {
  /** The actors that wait for others, each with its rank; the higher goes first, all below one without a rank. */
  readonly ranks: readonly (readonly [actor: string, rank: number])[];
  /** The moves whose actor falls behind every other just before it makes them. */
  readonly held: readonly string[];
  /** The answers lost on their way. */
  readonly lost: readonly string[];
  /** The Workflow Tasks that tell their Run to continue as new. */
  readonly suggested: readonly string[];
}
export const nothing: Plan = { ranks: [], held: [], lost: [], suggested: [] };

/**
 * Makes the move of the highest rank. An actor whose own timer fired falls behind all others, since one that polls would
 * otherwise never let another go.
 */
function byRank(rankOf: (actor: string) => number, unranked: (actor: string) => boolean, holds: (move: Move) => boolean): Scheduler["pick"] {
  const fallen = new Map<string, number>();
  let low = 0;
  const fall = (actor: string): void => {
    low -= 1;
    fallen.set(actor, low);
  };
  const rank = (move: Move): number => fallen.get(move.actor) ?? (move.timer && unranked(move.actor) ? Number.NEGATIVE_INFINITY : rankOf(move.actor));
  return (open) => {
    for (;;) {
      let best = 0;
      for (let index = 1; index < open.length; index += 1) if (rank(open[index]!) > rank(open[best]!)) best = index;
      const move = open[best]!;
      if (holds(move)) {
        fall(move.actor);
        continue;
      }
      if (move.timer) fall(move.actor);
      return best;
    }
  };
}

/** The scheduler that decides as `plan` says. */
export function following(plan: Plan): Scheduler {
  const ranks = new Map(plan.ranks);
  const held = new Set(plan.held);
  return {
    pick: byRank((actor) => ranks.get(actor) ?? 1, (actor) => !ranks.has(actor), ({ label }) => held.delete(label)),
    loses: ({ label }) => plan.lost.includes(label),
    suggests: ({ label }) => plan.suggested.includes(label),
  };
}

/** A sequence of numbers in [0, 1) that `seed` alone decides (mulberry32). */
export function numbers(seed: number): () => number {
  let state = seed >>> 0;
  return () => {
    state = (state + 0x6d2b79f5) >>> 0;
    let mixed = Math.imul(state ^ (state >>> 15), state | 1);
    mixed = (mixed + Math.imul(mixed ^ (mixed >>> 7), mixed | 61)) ^ mixed;
    return ((mixed ^ (mixed >>> 14)) >>> 0) / 4_294_967_296;
  };
}

/**
 * Probabilistic concurrency testing (Burckhardt et al., ASPLOS 2010): every actor a random rank, and at up to three of the
 * run's about `moves` moves the leading actor falls behind all others. An order that shows a defect usually needs only
 * that one actor be slow at one or two places, which a uniform choice at every move almost never gives. In half of the
 * runs each, answers are lost and Runs told to continue as new. `plan` is what was decided so far.
 */
export function exploring(random: () => number, moves: number): { readonly scheduler: Scheduler; readonly plan: () => Plan } {
  const ranks = new Map<string, number>();
  const plan = { held: [] as string[], lost: [] as string[], suggested: [] as string[] };
  const falls = new Set(Array.from({ length: Math.floor(random() * 4) }, () => Math.floor(random() * moves)));
  const rate = (): number => random() < 0.5 ? 0 : 0.02 + random() * 0.1;
  const [losing, suggesting] = [rate(), rate()];
  let made = 0;
  const rankOf = (actor: string): number => {
    const known = ranks.get(actor);
    if (known !== undefined) return known;
    const rank = random();
    ranks.set(actor, rank);
    return rank;
  };
  const decided = (into: string[], move: Move, yes: boolean): boolean => {
    if (yes) into.push(move.label);
    return yes;
  };
  return {
    scheduler: {
      pick: byRank(rankOf, () => false, (move) => {
        made += 1;
        return decided(plan.held, move, falls.delete(made));
      }),
      loses: (move) => decided(plan.lost, move, random() < losing),
      suggests: (move) => decided(plan.suggested, move, random() < suggesting),
    },
    plan: () => ({ ranks: [...ranks], ...plan }),
  };
}
