/**
 * One population scenario through the whole host under a chosen order of events: the compiled Workflows, Activities and
 * clients over the stand-in for Temporal, every step of the scenario sent by a client of its own, a group of them at once.
 * What happens is judged by `interleaving-oracle.ts`. Nothing here knows a command kind, a wait kind, an Activity or an
 * Update: a step is a population command, a deployment or an instance input, and an instance input goes to the client
 * method of its kind, so what a population scenario can say takes part once a scenario says it.
 */
import { createHash } from "node:crypto";

import { ChainState, registryCapacity, type JsonValue } from "@bpmn-lean/temporal-host/host";

import { TemporalStandIn, type Move, type Scheduler } from "../../temporal-host/test/temporal-stand-in.ts";
import type { PopulationScenarioDocument } from "./scenario-discovery.ts";
import { createdIngress } from "../../temporal-host/test/fixtures/created-ingress.ts";

// The host loads after the stand-in, whose hook gives its compiled modules their `@temporalio/workflow`.
export const workflows = { ...await import("@bpmn-lean/temporal-host/workflow") } as unknown as Readonly<Record<string, (args: never) => Promise<unknown>>>;
export const { createHostActivities } = await import("@bpmn-lean/temporal-host/worker");
export const { ProcessClient, PopulationClient, inputUpdateId, processInstanceWorkflowId } = await import("@bpmn-lean/temporal-host/client");

/** The registry's bounds of one run: few shards whose lookups answer a chain or two a page, as a large population has them. */
export interface RegistryBounds {
  readonly shards: number;
  readonly pageEntries: number;
}
export const smallRegistry: RegistryBounds = { shards: 2, pageEntries: 1 };

/** How many moves one run may make; one that makes more is unfinished. The test prints the most a run made. */
export const movesBound = 20_000;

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
  readonly registry: RegistryBounds;
  /**
   * Who sends each step, by the step's index: of the steps sent at once, one caller's go one after another, each once the
   * last was answered. `null` gives every step a caller of its own.
   */
  readonly callers: readonly number[] | null;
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
  /** A population command's place in the ingress's order, where it was performed; `null` when that is not known. */
  readonly ordinal: number | null;
}

/** What a run came to. */
export interface Outcome {
  readonly operations: readonly Operation[];
  /** Each instance's state observation at the end, by instance identity. */
  readonly states: readonly JsonValue[];
  /** Why the run stood still, `null` when it did not. */
  readonly stuck: string | null;
  /** Whether the run came to `movesBound` with moves left to make, so nobody knows how it ends. */
  readonly unfinished: boolean;
  readonly history: readonly string[];
  /** What happened, by kind: what every request brought, and what `history` tells beside the moves. */
  readonly happened: ReadonlySet<string>;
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
const config = { scheduling: "external", effectStartToCloseMs: 60_000, historyEventBudget: null } as ConstructorParameters<typeof PopulationClient>[2];
/** How often a client sends a request again that brought an error, with the same command identifier. */
const resends = 25;

/** The kind of what `label` names: its request, Activity or task and the type of Workflow, without the one Workflow or number. */
export const kindOf = (label: string): string => label.endsWith(" is sent") ? "is sent"
  : /^(?:answer of )?\S+(?: (?:of |at )?[A-Z][a-z]\w*)?/u.exec(label)?.[0] ?? label;

/** The words an answer tells its kind by, and whether pages follow it. */
function wordsOf(value: unknown, depth = 0): readonly string[] {
  if (value === null || typeof value !== "object" || depth > 4) return [];
  if (Array.isArray(value)) return value.flatMap((entry) => wordsOf(entry, depth + 1));
  return Object.entries(value).flatMap(([key, held]) => ["kind", "code", "refused", "outcome"].includes(key) && typeof held === "string" ? [`${key} ${held}`]
    : key === "more" && held === true ? ["more pages"] : wordsOf(held, depth + 1));
}

/** What `history` tells beside the moves, by kind, each with the Activities under way when it happened. */
function eventsOf(history: readonly string[]): readonly string[] {
  const under = new Map<string, number>();
  return history.flatMap((line) => {
    const begins = /^(\w+) of (.*?)( #\d+)? begins( #\d+)?$/u.exec(line);
    if (begins !== null) {
      under.set(begins[1]!, (under.get(begins[1]!) ?? 0) + 1);
      return begins[4] === undefined ? [] : [`begins again: ${begins[1]!}`];
    }
    const answered = /^answer of (\w+) of /u.exec(line);
    if (answered !== null) under.set(answered[1]!, (under.get(answered[1]!) ?? 0) - 1);
    const told = /^  ([a-z ]+?)(?: for (\w+) at|:) (.*)$/u.exec(line);
    if (told === null || told[1]!.startsWith("suggested")) return [];
    const what = `${told[1]!}: ${told[2] === undefined ? "" : `${told[2]} at `}${told[1] === "lost" || told[1] === "repeated" ? kindOf(told[3]!) : told[3]!.split(" ")[0]!}`;
    return [what, ...[...under].flatMap(([activity, count]) => count > 0 && !/^(?:lost|repeated)/u.test(what) ? [`${what} during ${activity}`] : [])];
  });
}

/** Runs `workload`, its order of events decided by `scheduler`; `atOnce` is called before the steps that are sent at once. */
export async function run(workload: Workload, scheduler: Scheduler, atOnce: () => void = () => undefined): Promise<Outcome> {
  Object.assign(registryCapacity, workload.registry);
  const happened = new Set<string>();
  let clock = 0;
  const temporal = new TemporalStandIn({
    workflows, scheduler, activities: { ...createHostActivities({ effects: async () => { throw new Error("no effect runs"); }, scriptTimeoutMs: 1_000 }) },
    nameOf: (type, _workflowId, args) => shortName(type, args as Json),
    ...(workload.continuationBytes === null ? { clock: () => clock } : {}),
    heard: (request, value) => { for (const word of wordsOf(value)) happened.add(`${kindOf(request)}: ${word}`); },
  });
  const processes = new ProcessClient(temporal.client(), "q");
  const ingress = new PopulationClient(temporal.client(), population, config);
  createdIngress(temporal, config, { continuationBytes: workload.continuationBytes }, population);
  const deployed = new Map<string, number>();
  let deployments = 0;

  /**
   * A start sent once and, when its Workflow ID is taken already, answered by what the chain there retains of it, as the
   * engine API answers one sent again (`sendableStart`); one that is not confirmed yet is sent again.
   */
  const started = async (request: Parameters<typeof processes.start>[0]): Promise<Awaited<ReturnType<typeof processes.start>>> => {
    const answer = await processes.start({ ...request, memo: { start: request.start } });
    if (answer.code !== "workflow-already-started") return answer;
    const retained = await processes.describe(request.workflowId);
    if (retained === null || JSON.stringify(retained.memo?.["start"]) !== JSON.stringify(request.start)) return answer;
    const { view, revision, startAnswered } = await processes.hostView(request.workflowId);
    if (startAnswered) return { outcome: "committed", code: null, revision };
    if (view !== null || retained.chain === ChainState.Running) throw new Error("the start is not confirmed yet");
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
    const input = stimulusOf(step)["kind"] as "start" | "command" | "deliver" | "timerFire" | "effectResult" | "cancelInstance";
    // A cancellation of the instance travels as a command (`kernel-port.ts`, `route`).
    const kind = input === "cancelInstance" ? "command" : input;
    const answer = kind === "start"
      ? await started({ workflowId, program: workload.sources[deploymentId - 1] as JsonValue, config,
        population: { population, deploymentId }, start: stimulus })
      : await processes[kind](workflowId, stimulus, inputUpdateId(kind, stimulus));
    return { ordinal: null, revision: answer.revision, refusal: answer.code === "workflow-closed" ? answer.code : hostRefusal(answer.code),
      value: answer.code === null ? { outcome: answer.outcome } : { outcome: answer.outcome, code: answer.code } };
  };

  /** The number under which the ingress performed the command, as its record keeps it. */
  const performedAs = (commandId: string): number | null => workflowsOf(temporal, "runCommandRecord")
    .map((workflowId) => (temporal.run(workflowId)!.args as { readonly record: { readonly answer: { readonly commandId: string; readonly ordinal: number } } }).record.answer)
    .find((answer) => answer.commandId === commandId)?.ordinal ?? null;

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
        // Sent again, by this client or by Temporal's own when no answer arrives, a command is answered from the ledger under
        // a new number, which is not where it took effect. Where another step under the same identifier was sent by now, that
        // one may be what the ingress performed; whichever was not changed nothing, and an Update it joins tells it the
        // other's number.
        const alone = !operations.some((other) => other !== operation && other.issued !== Number.POSITIVE_INFINITY && !isInstance(other.step) &&
          commandIdOf(other.step) === commandIdOf(step));
        operation.answer = answer.ordinal === null ? answer : { ...answer, ordinal: alone ? performedAs(commandIdOf(step)) : null };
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
  let unfinished = false;
  try {
    for (let next = 0; next < operations.length && stuck === null;) {
      const first = operations[next]!;
      const group = first.index >= workload.from && first.index < workload.to
        ? operations.filter(({ index }) => index >= workload.from && index < workload.to) : [first];
      next += group.length;
      clock = first.step["at"] as number;
      if (group.length > 1) atOnce();
      const last = new Map<number, Promise<void>>();
      for (const operation of group) {
        const caller = workload.callers?.[operation.index] ?? -1 - operation.index;
        const before = last.get(caller);
        last.set(caller, temporal.as(`client of ${commandIdOf(operation.step)}`, async () => {
          await before;
          await client(operation);
        }));
      }
      // Every step is asked after every move, since the first to be asked would hide when the others ended.
      if (await temporal.settle(() => group.map(settled).every((done) => done), { limit: movesBound - temporal.history.length })) continue;
      stuck = `unanswered: ${group.filter((operation) => !settled(operation)).map(({ step }) => commandIdOf(step)).join(", ")}`;
    }
    if (stuck === null) await temporal.settle(undefined, { limit: movesBound - temporal.history.length });
  } catch (error) {
    unfinished = temporal.history.length >= movesBound;
    if (!unfinished) stuck = error instanceof Error ? error.message : String(error);
  }
  const failing = temporal.history.find((line) => line.startsWith("  failing"));
  for (const event of eventsOf(temporal.history)) happened.add(event);
  return { operations, stuck: failing?.trim() ?? stuck, unfinished, history: temporal.history, states: statesOf(temporal), happened };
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
  /** The answers nobody was left to take, whose caller calls anew. */
  readonly lost: readonly string[];
  /** The answers that did not arrive, whose client made the same call again. */
  readonly repeated: readonly string[];
  /** The Workflow Tasks that tell their Run to continue as new. */
  readonly suggested: readonly string[];
}
export const nothing: Plan = { ranks: [], held: [], lost: [], repeated: [], suggested: [] };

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

/** The scheduler that decides as `plan` says, and the decisions about a move the run has not come to. */
export function following(plan: Plan): { readonly scheduler: Scheduler; readonly unmet: () => readonly string[] } {
  const ranks = new Map(plan.ranks);
  const [held, lost, repeated, suggested] = [new Set(plan.held), new Set(plan.lost), new Set(plan.repeated), new Set(plan.suggested)];
  return {
    scheduler: {
      pick: byRank((actor) => ranks.get(actor) ?? 1, (actor) => !ranks.has(actor), ({ label }) => held.delete(label)),
      // A label names one move, which is asked about once.
      loses: ({ label }) => lost.delete(label),
      repeats: ({ label }) => repeated.delete(label),
      suggests: ({ label }) => suggested.delete(label),
    },
    unmet: () => [...held, ...lost, ...repeated, ...suggested],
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

/** The seeds `text` names as `<first>-<last>`. */
export function seedsOf(text: string): readonly [first: number, last: number] {
  const range = /^(\d+)-(\d+)$/u.exec(text);
  const [first, last] = [Number(range?.[1]), Number(range?.[2])];
  if (!(first <= last)) throw new Error(`${text} names no seeds: they are <first>-<last>, the last not before the first`);
  return [first, last];
}

/** Divides the chance that the leading actor falls at a move of a new kind, so that a run falls about as often as it means to. */
const kindsOfARun = 50;
/** The chance that a kind of move is slow, or an answer or task of a kind often lost or told to continue as new, all through a run. */
const habitual = 0.06;
/**
 * The most answers of one kind a run loses, and tasks of one kind it tells to continue as new. An Activity that needs
 * twenty answers in one attempt hardly ever got them all while each second one was lost, and a client gives up after `resends`.
 */
const mostOfAKind = 6;

/**
 * Probabilistic concurrency testing (Burckhardt et al., ASPLOS 2010): every actor a random rank, and up to about three
 * times, once steps are sent at once (`atOnce`), the leading actor falls behind all others. An order that shows a defect
 * usually needs only that one actor be slow at one or two places, which a uniform choice at every move almost never gives.
 * In half of the runs each, callers die, answers do not arrive and Runs are told to continue as new. The more moves of a kind there were, the
 * less likely the next one is chosen for any of the three, so what happens once in a run is chosen as often as what
 * happens at every turn; and a few kinds have it for a habit, since some orders need it of several moves of one kind.
 * `plan` is what was decided so far.
 */
export function exploring(random: () => number):
  { readonly scheduler: Scheduler; readonly atOnce: () => void; readonly plan: () => Plan } {
  const ranks = new Map<string, number>();
  const plan = { held: [] as string[], lost: [] as string[], repeated: [] as string[], suggested: [] as string[] };
  const falling = Math.floor(random() * 4) / kindsOfARun;
  const rate = (): number => random() < 0.5 ? 0 : 0.05 + random() * 0.3;
  const [losing, repeating, suggesting] = [rate(), rate(), rate()];
  let together = false;
  const seen = new Map<string, { count: number; chosen: number; readonly habit: boolean }>();
  /** Whether a decision of probability `chance` for the first move of its kind falls on `move`; before `atOnce` seldom. */
  const chosen = (decision: string, move: Move, chance: number, always = 0.5, most = mostOfAKind): boolean => {
    if (!together) return random() < chance / 20;
    const kind = `${decision} ${kindOf(move.label)}`;
    const known = seen.get(kind) ?? { count: 0, chosen: 0, habit: chance > 0 && random() < habitual };
    seen.set(kind, known);
    known.count += 1;
    const yes = random() < (known.habit ? always : chance / known.count) && known.chosen < most;
    if (yes) known.chosen += 1;
    return yes;
  };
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
  /** The moves whose fall is decided: the one that leads although it fell goes, or nothing would. */
  const weighed = new Set<string>();
  const falls = (move: Move): boolean => {
    if (!together || weighed.has(move.label)) return false;
    weighed.add(move.label);
    return decided(plan.held, move, chosen("falls", move, falling, 1, Number.POSITIVE_INFINITY));
  };
  return {
    scheduler: {
      pick: byRank(rankOf, () => false, falls),
      loses: (move) => decided(plan.lost, move, chosen("loses", move, losing)),
      repeats: (move) => decided(plan.repeated, move, chosen("repeats", move, repeating)),
      suggests: (move) => decided(plan.suggested, move, chosen("suggests", move, suggesting)),
    },
    atOnce: () => { together = true; },
    plan: () => ({ ranks: [...ranks], ...plan }),
  };
}
