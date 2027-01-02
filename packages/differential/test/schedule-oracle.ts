/**
 * The schedule oracle: admission's `flow.concurrentWrite` and `flow.concurrentInterference` refusals under
 * `BranchSchedule.orderInvariant` claim to refuse exactly the models where two queue orders of one closure commit
 * different results. The oracle checks that claim by running a program, past the admission gate (`runStepScheduled`),
 * under every order K3's choice relation offers (`ScheduleTag.Choose`), and comparing what each order commits.
 *
 * Orders are enumerated by prefix replay: a run records the option count and the pick at every choice point with more
 * than one option, and the next run replays the picks up to the last point that has an option left, takes that option
 * and then the first option everywhere after it. An input runs under every order from each different result of the inputs
 * before it, and orders with one result, its durable state included, are followed once, so the orders of two inputs add up
 * instead of multiplying. The runs of one input stop at `cap` orders, and the verdict says so, since a race beyond the cap is
 * unseen.
 *
 * Two orders' observations differ in a race tier, the highest that separates them. Every list is ordered data, a
 * variable's typed lists included, except the journal, a multiset of whole entries, and the population's broadcast
 * intents ([#216]), whose order alone is no more than a hazard:
 * - `data`: an input's outcome, or the committed status, failure, variables, scopes' variables or open waits;
 * - `journal`: the rest of the host view, the journal compared as a multiset of whole entries and the broadcast intents
 *   as a multiset of whole intents (K3's `scheduleDisagreement` compares the journal alike), and the committed state as
 *   the host keeps it (`encodeState`), compared exactly and under no renaming: what an order changes there without
 *   publishing it, a parked arrival or a counter, a later input reads;
 * - `listOrder`: only the order of the broadcast intents.
 *
 * Each different state an order commits is held to the rule the order check's excuses rest on, that a run of an element stands where
 * `standingPlaces` says (`misplacedIn`), and to what the check takes to stand together and to begin on an entry (`apartIn`,
 * `begunUnnamed`): a breach is a finding of its own, also where no two orders differ.
 *
 * The kernel's own order (`ScheduleTag.Default`, the one a host runs) runs each sequence too, whole and never mixed with a
 * choice, since the relation does not list all it does (K5b's B8: a compensation run's readiness begins before the batch
 * that queued it has drained). Its result counts as one order's, and it has to be some explored order's (`own`).
 *
 * The verdict is relative to K3's choice relation, the commands tried and the values they write: it falsifies a refusal
 * or an admission, never proves one. A bound that stops it names itself (`Cut`): the orders of one input, those of the model or
 * the time, with the first choice no order took, or the first input none ran. An observer (`Observer`) may read each explored run,
 * before its key is formed, and decides nothing. Commands adapt to the model (`commandsFor`): start variants, each open User Task's
 * completion, `setVariables` of every name the model reads and of each alone, aimed at the first open wait, a Signal
 * broadcast to each open Signal subscription, `removeVariables` of the read names as `setVariables` writes them, the
 * run of each standing job, each Timer's firing and each effect's success and business Errors, to a bounded depth, each under every ranking where it raises a contest of Conditional items (`tries`); one the own order does not commit ends its sequence, since another order may; each value is the literal an equality condition on its name compares with, so a condition that a
 * modeled writer's value makes false and the command's makes true separates the orders that write last, which a
 * presence condition (`isPresent`) never does, and a removal lets a later write land where a deleted name's declaration
 * stands (audit B1).
 *
 * [#216]: https://github.com/mbackschat/bpmn-lean-experiment/issues/216
 */
// guard-exception(16): lean-law Kernel.Step.Schedule: the oracle runs and observes the closure under every schedule choice, which Lean states over its K3 schedule but its runner never runs beyond the default, so no batch entry can replay these
import { encodeState, firingStimulusFromJson, hostView, hostViewJson, observationJson } from "@bpmn-lean/kernel";
// guard-exception(16): lean-law Kernel.Step.Schedule: the oracle runs and observes the closure under every schedule choice, which Lean states over its K3 schedule but its runner never runs beyond the default, so no batch entry can replay these
import { inputCompletions } from "@bpmn-lean/kernel/admission";
import type { Input, Outcome, Program, State, TimerFiring } from "@bpmn-lean/kernel";
// guard-exception(16): lean-law Kernel.Step.Schedule: the oracle runs and observes the closure under every schedule choice, which Lean states over its K3 schedule but its runner never runs beyond the default, so no batch entry can replay these
import { runStepScheduled, runViewJson, runViewOf, ScheduleTag, type Schedule } from "@bpmn-lean/kernel/testing";

import { decodeProgram, DeliveryTriggerTag, HaltTag, InputTag, SignalReach } from "../../kernel/test/lean-paired.ts";
import { splitFacts } from "./schedule-agreement.ts";
import { misplacedIn, placesOf, type Places } from "./schedule-oracle-places.ts";
import { apartIn, begunUnnamed, claimsOf, type Claims } from "./schedule-oracle-together.ts";
import { type Choice, type Observer, type Reach, ReachTally } from "./schedule-oracle-reach.ts";

type Json = Record<string, unknown>;
export type Stimulus = Json;

/** The race tiers, lowest first; a verdict carries the highest any two orders differ in. */
export const RaceTier = Object.freeze({ None: "none", ListOrder: "listOrder", Journal: "journal", Data: "data" });
export type RaceTier = typeof RaceTier[keyof typeof RaceTier];
const tierRank: Readonly<Record<RaceTier, number>> = { [RaceTier.None]: 0, [RaceTier.ListOrder]: 1, [RaceTier.Journal]: 2, [RaceTier.Data]: 3 };
export const higherTier = (a: RaceTier, b: RaceTier): RaceTier => (tierRank[a] >= tierRank[b] ? a : b);

/**
 * One input's observation, as the three keys the tiers compare. Every list keeps its order and multiplicity, a variable's
 * typed list and a nested one included, but two paths whose order is excluded by design: the facts in run order
 * (`splitFacts`: the journal and an input's writes, opened items and decisions), always multisets of whole entries, and
 * the population's broadcast intents ([#216]), a multiset of whole intents in `unordered` and in
 * their order in `exact`. `data` is the data alone.
 *
 * [#216]: https://github.com/mbackschat/bpmn-lean-experiment/issues/216
 */
export type Keys = Readonly<{ exact: string; unordered: string; data: string }>;

/** `entries` as a multiset: each whole entry as its text, in text order. */
const multisetOf = (entries: readonly unknown[]): string[] => entries.map((entry) => JSON.stringify(entry)).sort();

/**
 * The keys of a committed state: `view` is its `runViewJson`, `observed` its `observationJson` and `durable` the text of
 * its `encodeState`, which holds neither the journal nor the intents.
 */
export function keysOfView(view: Json, observed: ReturnType<typeof observationJson>, durable: string): Keys {
  const [facts, shown] = splitFacts(view);
  const { openWaits, status, failure, broadcasts, ...rest } = shown;
  const data = observed.ok
    ? { status, failure, openWaits, variables: (observed.value as Json).variables, scopes: (observed.value as Json).scopes }
    : { status, failure, openWaits, observationFailed: observed.failure };
  const whole = (intents: (broadcasts: readonly unknown[]) => readonly unknown[]): string => JSON.stringify({
    data,
    rest: { ...rest, ...(broadcasts === undefined ? {} : { broadcasts: intents(broadcasts as unknown[]) }) },
    facts,
    durable,
  });
  return { exact: whole((intents) => intents), unordered: whole(multisetOf), data: JSON.stringify(data) };
}

function keysOf(program: Program, outcome: Outcome): Keys {
  if (!outcome.ok) {
    // The element a run failed at (`HaltTag.Located`) is no part of the answer: only a job's kept failure names it.
    const failed = outcome.failure.tag === HaltTag.Located ? outcome.failure.failure : outcome.failure;
    const text = JSON.stringify({ failed });
    return { exact: text, unordered: text, data: text };
  }
  const shown = runViewOf(program, outcome.value, hostView(program, outcome.value));
  return keysOfView(runViewJson(shown) as Json, observationJson(program, outcome.value), durableText(outcome.value));
}

/** A committed state's `encodeState` as text; a Decimal's coefficient is a `bigint`, which JSON has no form for. */
const durableText = (state: State): string =>
  JSON.stringify(encodeState(state), (_, value: unknown) => (typeof value === "bigint" ? `${String(value)}n` : value));

/** The tier of the orders compared, from the number of distinct keys of each kind they produced. */
const tierOfCounts = (data: number, unordered: number, exact: number): RaceTier =>
  data > 1 ? RaceTier.Data : unordered > 1 ? RaceTier.Journal : exact > 1 ? RaceTier.ListOrder : RaceTier.None;

/** The sequence of `keys` as one text under `kind`. */
const joined = (keys: readonly Keys[], kind: keyof Keys): string => keys.map((key) => key[kind]).join("\n");

/** The tier two orders' keys of the same inputs differ in. */
export function tierBetween(first: readonly Keys[], second: readonly Keys[]): RaceTier {
  const distinct = (kind: keyof Keys): number => new Set([joined(first, kind), joined(second, kind)]).size;
  return tierOfCounts(distinct("data"), distinct("unordered"), distinct("exact"));
}

/** A program decoded from its wire form; a decode failure is a defect of the model, thrown. */
export function programOf(json: Json): Program {
  const decoded = decodeProgram(json);
  if (!decoded.ok) throw new Error(`the model does not decode: ${decoded.refusal}`);
  return decoded.value;
}

/**
 * The kernel input of the stimulus at `index`. A Signal delivery marked `broadcast` reaches its occurrence as one
 * receiver of a broadcast does (`reachOccurrence`), each receiver its own step; the wire form only targets one, which
 * `SignalDelivery.broadcastOnly` rejects.
 */
function inputOf(raw: Stimulus, index: number): readonly [Input, TimerFiring | null] {
  const { broadcast, ...wire } = raw;
  const parsed = firingStimulusFromJson({ commandId: `c${String(index)}`, ...wire });
  if (!parsed.ok) throw new Error(`stimulus ${String(index)}: ${parsed.refusal}`);
  const [, input, firing] = parsed.value;
  if (broadcast !== true) return [input, firing];
  if (input.tag !== InputTag.Deliver || input.payload.trigger.tag !== DeliveryTriggerTag.Signal) {
    throw new Error(`stimulus ${String(index)}: only a Signal delivery is broadcast`);
  }
  const trigger = { ...input.payload.trigger, reach: SignalReach.Broadcast };
  return [{ tag: InputTag.Deliver, payload: { ...input.payload, trigger } }, firing];
}

/** One order: the picks of an explored one, or the kernel's own, which picks nothing. */
export type Order = readonly number[] | "own";

export type OrderVerdict = Readonly<{
  /** The tier the results differ in, the kernel's own order's among them. */
  tier: RaceTier;
  /** The orders this call ran, without the kernel's own: none of an input another call explored (`Layers`). */
  orders: number;
  /** The orders of the last input. */
  lastOrders: number;
  truncated: boolean;
  /** Two orders that differ in `tier`, or `null` when none do. */
  witness: readonly [Order, Order] | null;
  /** Whether an explored order commits what the kernel's own order commits, at each input; `null` where none does and a bound cut the exploration off. */
  own: boolean | null;
  /** Whether an explored order runs the units in the kernel's own order, at each input; `null` as for `own`. */
  ownRun: boolean | null;
  /** The explored orders of the last input that stop at the closure's bound, and whether the kernel's own does. */
  stopped: number;
  ownStopped: boolean;
  /** The first thing found in a committed state against the rules (`firstMisplaced`), with the picks that led there, or `null`. */
  misplaced: string | null;
}>;

/** How `everyOrder` runs a sequence near a bound of its last closure. */
type Edge = Readonly<{ last: Program; committing: boolean }>;

/** The bound that stopped a search: the orders of one input, those of the whole model, or the time. */
export const CutCause = Object.freeze({ Cap: "orders of one input", Total: "orders in all", Time: "time" });
export type CutCause = typeof CutCause[keyof typeof CutCause];

/**
 * Where a bound stopped the orders of one input: `from` are the picks that led to the result it was run from, and `next` those of the
 * first order not run, whose last is the first choice not taken, or `null` where no order of the input ran from that result at all.
 */
export type Cut = Readonly<{ cause: CutCause; from: readonly number[]; next: readonly number[] | null }>;

/** What the orders of a sequence of inputs lead to; `states` are its different committed results, each with the first order that led there, and `own` the kernel's own order's, `null` once it commits none. */
type Layer = Omit<OrderVerdict, "orders" | "own"> & Readonly<{
  states: ReadonlyArray<Readonly<{ state: State | null; picks: readonly number[] }>>;
  own: State | null;
  met: boolean | null;
  /** Whether the kernel's own order ran the last input, which it does not once it failed an earlier one. */
  compared: boolean;
  /** Where a bound stopped the last input's orders, or `null`; `truncated` tells of an earlier input's too. */
  cut: Cut | null;
  /** What the last input's explored runs reach, `null` where no observer read them. */
  reach: Reach | null;
}>;

/** The layers explored so far, by the text of the stimuli that lead to each. */
export type Layers = Map<string, Layer>;

const unexplored: Layer = {
  tier: RaceTier.None, lastOrders: 0, truncated: false, witness: null, met: true, ownRun: true, stopped: 0, ownStopped: false, misplaced: null, states: [{ state: null, picks: [] }], own: null,
  compared: false, cut: null, reach: null,
};

/** The units a committed input ran, in run order. */
const unitsOf = (outcome: Outcome): string =>
  outcome.ok ? JSON.stringify(outcome.value.journal.map(({ cause, element, started }) => [cause, element, started.map(({ occurrence }) => occurrence)])) : "";

/** The code an input failed with, `null` where it committed or asks its host. */
function codeOf(outcome: Outcome): string | null {
  if (outcome.ok) return null;
  const failure = outcome.failure.tag === HaltTag.Located ? outcome.failure.failure : outcome.failure;
  return failure.tag === HaltTag.Request ? null : failure.code;
}

/**
 * The outcome of `stimuli` under the schedule that takes `pick` at every choice, up to the first input that does not
 * commit: the settle-agreement witnesses name the two picks they compare, where `everyOrder` reports a tier only.
 */
export function outcomeUnder(program: Program, stimuli: readonly Stimulus[], pick: (options: number, round: number) => number): Outcome {
  let state: State | null = null;
  let outcome: Outcome | null = null;
  for (const [input, firing] of stimuli.map(inputOf)) {
    outcome = runStepScheduled(program, state, input, firing, { tag: ScheduleTag.Choose, pick });
    if (!outcome.ok) return outcome;
    state = outcome.value;
  }
  if (outcome === null) throw new Error("no stimulus");
  return outcome;
}

/**
 * The records one closure of `stimuli`'s run left together though no closure admission walks completes both their subjects
 * (`inputCompletions`), each pair once, and how many pairs one closure left. The compensation order checks compare only the pairs
 * those walks complete, and a pair they miss may run its handlers in the wrong order under every schedule alike, which no comparison of
 * two orders shows.
 */
export function unforeseenRecords(program: Program, stimuli: readonly Stimulus[]): Readonly<{ pairs: number; unforeseen: string[] }> {
  const closures = inputCompletions(program);
  const left = new Set<string>(), unforeseen = new Set<string>();
  let state: State | null = null;
  for (const [input, firing] of stimuli.map(inputOf)) {
    const outcome: Outcome = runStepScheduled(program, state, input, firing, { tag: ScheduleTag.Choose, pick: () => 0 });
    if (!outcome.ok) break;
    state = outcome.value;
    const records = encodeState(state).slots.compensation.retained;
    for (const [index, first] of records.entries()) {
      for (const second of records.slice(index + 1)) {
        if (first.closure !== second.closure || first.subject === second.subject) continue;
        const pair = `${first.subject}, ${second.subject}`;
        left.add(pair);
        if (!closures.some((completed) => completed === null || (completed.includes(first.subject) && completed.includes(second.subject)))) unforeseen.add(pair);
      }
    }
  }
  return { pairs: left.size, unforeseen: [...unforeseen] };
}

/** One open wait of the host view: its occurrence, and its User Task where it is one. */
export type Wait = Readonly<{ id: Readonly<{ elementId: string; activation: number }>; userTask?: unknown }>;

/** The waits open after `stimuli` in the kernel's own order, none where it does not commit them. */
export function waitsAfter(json: Json, stimuli: readonly Stimulus[]): readonly Wait[] {
  const program = programOf(json);
  const outcome = outcomeUnder(program, stimuli, () => 0);
  return outcome.ok ? (hostViewJson(hostView(program, outcome.value)) as unknown as { openWaits: Wait[] }).openWaits : [];
}

/** What a host may bring by itself after `stimuli` (`hostInputs`), none where the kernel's own order does not commit those. */
export function hostInputsAfter(json: Json, stimuli: readonly Stimulus[]): Stimulus[] {
  const program = programOf(json);
  const state = stateAfter(program, stimuli);
  return state === null ? [] : hostInputs((hostViewJson(hostView(program, state)) as unknown as { openWaits: OpenWait[] }).openWaits, vocabularyOf(json), state.logicalTimeMs);
}

/** What stands where `places` does not put it in the states the kernel's own order commits along `stimuli`: one order, so it needs no race. */
export function misplacedAlong(program: Program, stimuli: readonly Stimulus[], places: Places): string[] {
  return stimuli.flatMap((_, index) => {
    const state = stateAfter(program, stimuli.slice(0, index + 1));
    return state === null ? [] : misplacedIn(program, places, state);
  });
}

/** The state the kernel's own order commits after `stimuli`, or `null`. */
export function stateAfter(program: Program, stimuli: readonly Stimulus[]): State | null {
  let state: State | null = null;
  for (const [index, stimulus] of stimuli.entries()) {
    state = defaultStep(program, state, stimulus, index);
    if (state === null) return null;
  }
  return state;
}

/** What the last closure of `stimuli` began and ended in the kernel's own order, each with its element, and the journal causes of its units; `null` where that order does not commit them. */
export function lastClosure(json: Json, stimuli: readonly Stimulus[]): Readonly<{ started: readonly string[]; cancelled: readonly string[]; causes: readonly string[] }> | null {
  const state = stateAfter(programOf(json), stimuli);
  if (state === null) return null;
  const { journal } = state;
  return {
    started: journal.flatMap((unit) => unit.started.map(({ occurrence }) => occurrence.element)),
    cancelled: journal.flatMap((unit) => unit.ended.filter(([, terminal]) => terminal === "cancelled").map(([occurrence]) => occurrence.element)),
    causes: journal.map(({ cause }) => (cause.tag === "signal" ? cause.name : cause.tag)),
  };
}

/** The text the instance's own variable `name` holds after `stimuli`, or `null` where it holds none or the kernel commits none of them. */
export function textAfter(json: Json, stimuli: readonly Stimulus[], name: string): string | null {
  const outcome = outcomeUnder(programOf(json), stimuli, () => 0);
  if (!outcome.ok) return null;
  const [, own] = encodeState(outcome.value).variables.find(([scope]) => scope === "") ?? [];
  const value = own?.find(([held]) => held === name)?.[1];
  return value?.tag === "string" ? value.value : null;
}

const rulesKnown = new WeakMap<Program, Readonly<{ places: Places; claims: Claims }>>();

/** What stands in `state` where or beside what the rules do not put it, or began there against them, or `null`. */
function firstMisplaced(program: Program, state: State): string | null {
  const rules = rulesKnown.get(program) ?? { places: placesOf(program), claims: claimsOf(program) };
  rulesKnown.set(program, rules);
  return misplacedIn(program, rules.places, state)[0] ?? apartIn(program, rules.claims, state)[0] ?? begunUnnamed(program, rules.claims, state)[0] ?? null;
}

/** Every order of one input after `before`: from each of its results, up to `cap` runs in all, and the kernel's own order after its own. */
function extended(program: Program, [input, firing]: readonly [Input, TimerFiring | null], before: Layer, first: boolean, cap: number, deadline: number, committing: boolean, observe: Observer | undefined): Layer {
  /** The first order that led to each key, by the key's kind. */
  const seen: Readonly<Record<keyof Keys, Map<string, Order>>> = { exact: new Map(), unordered: new Map(), data: new Map() };
  const note = (outcome: Outcome, order: Order): string => {
    const keys = keysOf(program, outcome);
    if (!(committing && codeOf(outcome) === "closure-bound")) for (const kind of ["exact", "unordered", "data"] as const) if (!seen[kind].has(keys[kind])) seen[kind].set(keys[kind], order);
    return keys.unordered;
  };
  const states = new Map<string, Layer["states"][number]>();
  const ran = new Set<string>();
  let [orders, stopped, { truncated }] = [0, 0, before];
  let cut: Cut | null = null;
  let { misplaced } = before;
  const hold = (state: State, order: Order): void => {
    const wrong = misplaced === null ? firstMisplaced(program, state) : null;
    if (wrong !== null) misplaced = `${wrong}, picks ${order === "own" ? order : `[${order.join(",")}]`}`;
  };
  const reach = observe === undefined ? null : new ReachTally();
  for (const from of before.states) {
    for (let prefix: number[] | null = []; prefix !== null;) {
      if (orders > 0 && (orders >= cap || performance.now() >= deadline)) {
        truncated = true;
        cut ??= { cause: orders >= cap ? CutCause.Cap : CutCause.Time, from: from.picks, next: prefix.length === 0 ? null : prefix };
        break;
      }
      const replayed: readonly number[] = prefix;
      const counts: number[] = [];
      const taken: number[] = [];
      const choices: Choice[] = [];
      const pick = (options: number, round: number): number => {
        if (options <= 1) return 0;
        choices.push({ options, round });
        const picked = replayed[counts.length] ?? 0;
        counts.push(options);
        taken.push(picked);
        return picked;
      };
      const outcome = runStepScheduled(program, from.state, input, firing, { tag: ScheduleTag.Choose, pick });
      orders += 1;
      if (codeOf(outcome) === "closure-bound") stopped += 1;
      ran.add(unitsOf(outcome));
      const picks = [...from.picks, ...taken];
      if (observe !== undefined) reach?.add(observe({ program, from: from.state, outcome, choices }), picks);
      const key = note(outcome, picks);
      if (outcome.ok && !states.has(key)) {
        states.set(key, { state: outcome.value, picks });
        hold(outcome.value, picks);
      }
      let point: number = counts.length - 1;
      while (point >= 0 && taken[point] === counts[point]! - 1) point -= 1;
      prefix = point < 0 ? null : [...taken.slice(0, point), taken[point]! + 1];
    }
  }
  const both = (earlier: boolean | null, among: boolean): boolean | null => (among ? earlier : truncated ? null : false);
  let own: State | null = null;
  let [met, ownRun, ownStopped] = [before.met, before.ownRun, false];
  const compared = first || before.own !== null;
  if (compared) {
    const outcome = runStepScheduled(program, before.own, input, firing, { tag: ScheduleTag.Default });
    if (outcome.ok) own = outcome.value;
    ownStopped = codeOf(outcome) === "closure-bound";
    const { unordered } = keysOf(program, outcome);
    if (outcome.ok && !states.has(unordered)) hold(outcome.value, "own");
    if (met !== false) met = both(met, seen.unordered.has(unordered));
    if (ownRun !== false) ownRun = both(ownRun, ran.has(unitsOf(outcome)));
    note(outcome, "own");
  }
  const tier = tierOfCounts(seen.data.size, seen.unordered.size, seen.exact.size);
  const [left, right] = [...seen[tier === RaceTier.Data ? "data" : tier === RaceTier.Journal ? "unordered" : "exact"].values()];
  const earlier = higherTier(before.tier, tier) === before.tier;
  return {
    tier: earlier ? before.tier : tier, witness: earlier ? before.witness : [left!, right!], lastOrders: orders, truncated, met, ownRun, stopped, ownStopped,
    misplaced, states: [...states.values()], own, compared, cut, reach,
  };
}

/**
 * Every order of `stimuli`'s closures, up to `cap` runs of each and until `deadline` (a `performance.now()` time), either bound
 * marking the verdict truncated (see the module comment), and the kernel's own order beside them, a schedule of the whole
 * sequence. A call reads and extends the `layers` of the sequences other calls explored. Of an `edge`, `last` is the program the
 * last input runs, whose closure alone then meets its bounds, and `committing` leaves the orders that stop at a bound out of
 * every comparison but the two counts of them. `observe` reads each run this call makes; what it read stays with the layer, so a
 * prefix two sequences share is read once (`prefixesOf`).
 */
export function everyOrder(
  program: Program, stimuli: readonly Stimulus[], cap: number, deadline = Infinity, layers: Layers = new Map(), edge?: Edge, observe?: Observer,
): OrderVerdict {
  let layer = unexplored;
  let orders = 0;
  let text = "";
  for (const [index, stimulus] of stimuli.entries()) {
    if (index > 0 && layer.states.length === 0 && layer.own === null) break;
    text += `${JSON.stringify(stimulus)}\n`;
    const bounded = index === stimuli.length - 1 ? edge : undefined;
    const known = bounded === undefined ? layers.get(text) : undefined;
    layer = known ?? extended(bounded?.last ?? program, inputOf(stimulus, index), layer, index === 0, cap, deadline, bounded?.committing ?? false, observe);
    if (known !== undefined) continue;
    orders += layer.lastOrders;
    if (bounded === undefined) layers.set(text, layer);
  }
  const { tier, witness, truncated, met, ownRun, stopped, ownStopped, misplaced, lastOrders } = layer;
  return { tier, witness, truncated, own: met, ownRun, stopped, ownStopped, misplaced, orders, lastOrders };
}

/** What was found of one explored sequence of inputs, each a prefix of a searched one. */
export type Prefix = Readonly<{
  sequence: string;
  inputs: number;
  tier: RaceTier;
  /** Whether every order of every input ran. */
  complete: boolean;
  cut: Cut | null;
  /** Whether an explored order commits what the kernel's own order commits, and whether one also runs its units in that order: yes, no though all ran, or `null` for unknown since a bound cut some off; both `undefined` where the own order ran no such input. */
  own: boolean | null | undefined;
  ownRun: boolean | null | undefined;
  reach: Reach | null;
}>;

/** Each prefix `layers` hold, whose searches ran up to `cap` orders of one input; one stopped at fewer met the bound of the whole model. */
export const prefixesOf = (layers: Layers, cap: number): Prefix[] => [...layers].map(([text, { tier, truncated, cut, lastOrders, compared, met, ownRun, reach }]) => {
  const stimuli = text.trimEnd().split("\n").map((line) => JSON.parse(line) as Stimulus);
  return {
    sequence: describe(stimuli), inputs: stimuli.length, tier, complete: !truncated, reach,
    cut: cut !== null && cut.cause === CutCause.Cap && lastOrders < cap ? { ...cut, cause: CutCause.Total } : cut,
    own: compared ? met : undefined, ownRun: compared ? ownRun : undefined,
  };
});

/** What the orders of one closure do near its two bounds (`atBounds`). */
export type BoundVerdict = Readonly<{
  /** The units the kernel's own order runs after the input's own micro-step, and the least `closureWork` it commits within. */
  units: number;
  work: number;
  orders: number;
  truncated: boolean;
  /** What two orders do differently though the bounds do not excuse it, or `null`. */
  wrong: string | null;
  /** The explored orders that commit one below `work`, where the own order stops, and those that stop at `work`, where it commits. */
  cheaper: number;
  dearer: number;
}>;

/**
 * The orders of `stimuli`'s last closure where its bounds are just wide enough for the kernel's own order and one short of it,
 * or `null` where that order does not commit the sequence. The step bound counts units, and orders that agree run equally many,
 * so each order stops at it or none does. The work bound counts the entries each unit scans, which depends on when it runs, so
 * there one order may stop where another commits (K5b's M7 leaves it out of the agreement): only those that commit have to agree.
 */
export function atBounds(program: Program, stimuli: readonly Stimulus[], cap: number, deadline = Infinity): BoundVerdict | null {
  const inputs = stimuli.map(inputOf);
  const { bounds } = program.options;
  const bounded = (over: Partial<typeof bounds>): Program => ({ ...program, options: { ...program.options, bounds: { ...bounds, ...over } } });
  const before = stateAfter(program, stimuli.slice(0, -1));
  if (before === null) return null;
  const own = (last: Program): Outcome => runStepScheduled(last, before, ...inputs.at(-1)!, { tag: ScheduleTag.Default });
  const settled = own(program);
  if (!settled.ok) return null;
  const units = settled.value.journal.length - 1;
  let [stops, work] = [-1, 64];
  while (work < bounds.closureWork && !own(bounded({ closureWork: work })).ok) [stops, work] = [work, work * 4];
  while (work - stops > 1) {
    const middle = Math.floor((stops + work) / 2);
    if (own(bounded({ closureWork: middle })).ok) work = middle; else stops = middle;
  }
  const layers: Layers = new Map();
  const at = (over: Partial<typeof bounds>, committing: boolean): OrderVerdict => everyOrder(program, stimuli, cap, deadline, layers, { last: bounded(over), committing });
  const enough = at({ closureSteps: units }, false);
  const short = units === 0 ? null : at({ closureSteps: units - 1 }, false);
  const exact = at({ closureWork: work }, true);
  const less = work === 0 ? null : at({ closureWork: work - 1 }, true);
  const ran = [enough, short, exact, less].filter((verdict) => verdict !== null);
  const differs = ({ tier }: OrderVerdict): boolean => tier === RaceTier.Data || tier === RaceTier.Journal;
  const wrong = differs(enough) || enough.stopped > 0 || enough.ownStopped ? `${String(units)} steps are not enough for every order`
    : short !== null && (differs(short) || short.stopped < short.lastOrders || !short.ownStopped) ? `${String(units - 1)} steps are enough for some order`
    : differs(exact) || (less !== null && differs(less)) ? `the orders that commit within about ${String(work)} entries differ`
    : null;
  return {
    units, work, orders: ran.reduce((sum, verdict) => sum + verdict.orders, 0), truncated: ran.some((verdict) => verdict.truncated), wrong,
    cheaper: less === null ? 0 : less.lastOrders - less.stopped, dearer: exact.stopped,
  };
}

// Commands.

/** The names a model reads and writes, its collections, the literal each equality condition compares a name with, and the Error codes it catches. */
export type Vocabulary = Readonly<{
  reads: readonly string[]; writes: readonly string[]; collections: readonly string[]; equals: ReadonlyMap<string, string>; codes: readonly string[];
}>;

/** The variable names an expression, a value source or any part of a model reads: `isPresent`, `isNull`, `stringEquals`, `variable`. */
export function namesRead(value: unknown): string[] {
  const found = new Set<string>();
  const walk = (inner: unknown): void => {
    if (Array.isArray(inner)) { for (const item of inner) walk(item); return; }
    if (inner === null || typeof inner !== "object") return;
    for (const [field, nested] of Object.entries(inner as Json)) {
      const named = nested !== null && typeof nested === "object" ? (nested as Json).name : undefined;
      if (["isPresent", "isNull", "stringEquals", "variable"].includes(field) && typeof named === "string") found.add(named);
      walk(nested);
    }
  };
  walk(value);
  return [...found].sort();
}

/** Read off the wire form: `namesRead`, output targets (a Call's copies' too) as writes, collections, and each equality's first literal. */
export function vocabularyOf(json: unknown): Vocabulary {
  const writes = new Set<string>();
  const collections = new Set<string>();
  const equals = new Map<string, string>();
  const codes = new Set<string>();
  const walk = (value: unknown): void => {
    if (Array.isArray(value)) { for (const item of value) walk(item); return; }
    if (value === null || typeof value !== "object") return;
    for (const [field, inner] of Object.entries(value as Json)) {
      const object = inner !== null && typeof inner === "object" ? inner as Json : null;
      if (field === "stringEquals" && typeof object?.name === "string" && typeof object.value === "string" && !equals.has(object.name)) {
        equals.set(object.name, object.value);
      }
      const collected = ((object?.items as Json | undefined)?.variable as Json | undefined)?.name;
      if (field === "collection" && typeof collected === "string") collections.add(collected);
      const caught = field === "trigger" ? ((object?.error as Json | undefined)?.payload as Json | undefined)?.code : undefined;
      if (typeof caught === "string") codes.add(caught);
      if (field === "outputs" && Array.isArray(inner)) {
        for (const entry of inner) {
          // A Call's outputs are copies, each wrapping its mapping.
          const target = (entry as Json).target ?? (((entry as Json).copy as Json | undefined)?.mapping as Json | undefined)?.target;
          if (typeof target === "string") writes.add(target);
        }
      }
      walk(inner);
    }
  };
  walk(json);
  return { reads: namesRead(json), writes: [...writes].sort(), collections: [...collections].sort(), equals, codes: [...codes].sort() };
}

/** `json` with every name it reads or writes declared at the process, so a write needs no undeclared-write option. */
export function declaringAll(json: Json): Json {
  const vocabulary = vocabularyOf(json);
  return { ...json, variables: [...new Set([...vocabulary.reads, ...vocabulary.writes])].sort() };
}

const text = (value: string): Json => ({ kind: "string", value });
/** The command value of `name`: a two-item list for a collection, else the literal an equality on it compares with. */
const valueOf = (vocabulary: Vocabulary, name: string): Json =>
  vocabulary.collections.includes(name) ? { kind: "list", value: [text("cmd1"), text("cmd2")] } : text(vocabulary.equals.get(name) ?? "cmd");
const bindings = (vocabulary: Vocabulary, names: readonly string[]): Json[] => names.map((name) => ({ name, value: valueOf(vocabulary, name) }));
/** Every read name together, then each alone. */
const nameSets = (reads: readonly string[]): string[][] =>
  [...(reads.length > 0 ? [[...reads]] : []), ...(reads.length > 1 ? reads.map((name) => [name]) : [])];

/** The state the kernel's own order commits after `stimulus`, at `index` after `state`, or `null` when it does not commit. */
function defaultStep(program: Program, state: State | null, stimulus: Stimulus, index: number): State | null {
  const outcome = runStepScheduled(program, state, ...inputOf(stimulus, index), { tag: ScheduleTag.Default });
  return outcome.ok ? outcome.value : null;
}

/** Whether `stimulus` reaches a choice between two units or joins, or commits where the kernel's own order does not. Where neither holds, that order alone tells what it does. */
function reachesChoice(program: Program, state: State | null, stimulus: Stimulus, index: number): boolean {
  let chose = false;
  const pick = (options: number): number => { chose ||= options > 1; return 0; };
  return runStepScheduled(program, state, ...inputOf(stimulus, index), { tag: ScheduleTag.Choose, pick }).ok || chose;
}

/** The refusals of a contest the input's ranking leaves undecided (CIB-LIM-0053). */
const undecided: readonly string[] = ["conditions-simultaneous", "gateway-arms-simultaneous"];

/** The elements of `json` that open a Conditional subscription: a catch Event's, a start Event's and a boundary's. */
function conditionalsOf(json: Json): string[] {
  return subscriptionsOf(json).filter(([, subscription]) => (subscription?.trigger as Json | undefined)?.condition !== undefined).map(([id]) => id);
}

/** Every order of `ids` up to three of them; of more, each ordered pair before the rest. */
function rankings(ids: readonly string[]): string[][] {
  if (ids.length < 2) return [[...ids]];
  return ids.flatMap((id) => {
    const rest = ids.filter((other) => other !== id);
    return ids.length <= 3 ? rankings(rest).map((order) => [id, ...order]) : rest.map((second) => [id, second, ...rest.filter((other) => other !== second)]);
  });
}

/**
 * `stimulus` with the state the kernel's own order commits after it, or `null` where that order does not commit it: another
 * order may, so it stays unless no order has a choice there (`reachesChoice`). Where the own order refuses it for a contest it
 * does not rank, each ranking follows alike.
 */
function tries(program: Program, json: Json, state: State | null, stimulus: Stimulus, index: number): Array<readonly [Stimulus, State | null]> {
  const outcome = runStepScheduled(program, state, ...inputOf(stimulus, index), { tag: ScheduleTag.Default });
  if (outcome.ok) return [[stimulus, outcome.value]];
  const failing = (command: Stimulus): Array<readonly [Stimulus, null]> => reachesChoice(program, state, command, index) ? [[command, null]] : [];
  const code = codeOf(outcome);
  if (code === null || !undecided.includes(code)) return failing(stimulus);
  const ranked = rankings(conditionalsOf(json)).flatMap((order): Array<readonly [Stimulus, State | null]> => {
    const choosing: Stimulus = { ...stimulus, conditionChoices: order.map((elementId) => ({ elementId })) };
    const after = defaultStep(program, state, choosing, index);
    return after === null ? failing(choosing) : [[choosing, after]];
  });
  return [...ranked, ...failing(stimulus)];
}

/** The start variants: no variables, every read name, and each read name alone. */
export function startsFor(vocabulary: Vocabulary): Stimulus[] {
  return [[], ...nameSets(vocabulary.reads)].map((names) => ({ kind: "start", instanceId: "I", variables: bindings(vocabulary, names) }));
}

/** The wire subscription of each element of `json`, a catch Event's or a start Event's, and of each boundary, else `null`. */
function subscriptionsOf(json: Json): Array<readonly [string, Json | null]> {
  return ((json.elements as Json[] | undefined) ?? []).flatMap((element) => {
    const body = Object.values(element)[0] as Json;
    const payload = body.payload as Json;
    const own = (((payload.role as Json | undefined)?.catch as Json | undefined)?.subscription ?? payload.subscription) as Json | null | undefined;
    const attached = (((payload.envelope as Json | undefined)?.boundaries as Json[] | undefined) ?? [])
      .map((entry) => [entry.id as string, entry.subscription as Json] as const);
    return [[(body.header as Json).id as string, own ?? null] as const, ...attached];
  });
}

/** The wire Signal trigger `elementId`'s subscription waits for, else `null`. */
function signalTriggerOf(json: Json, elementId: string): Json | null {
  const subscription = subscriptionsOf(json).find(([id]) => id === elementId)?.[1];
  const ref = ((((subscription?.trigger as Json | undefined)?.signal as Json | undefined)?.payload as Json | undefined)?.signalRef) as Json | undefined;
  if (ref === undefined) return null;
  return { kind: "signal", signalRef: { id: ref.localName, ...(ref.namespace === null ? {} : { namespace: ref.namespace }) } };
}

type OpenWait = Readonly<{ id: Json; userTask?: unknown; ends: Readonly<{ by: string; input?: string; dueMs?: number }> }>;

/** What a host brings by itself at logical time `now`: each open Timer's firing and each open job's run when it is due, then each open effect's success and its failure with each Error code the model catches. */
function hostInputs(waits: readonly OpenWait[], vocabulary: Vocabulary, now: number): Stimulus[] {
  return [
    ...waits.flatMap(({ id, ends: { dueMs } }): Stimulus[] => dueMs === undefined ? [] : [{ kind: "timerFire", occurrence: id, logicalTimeMs: dueMs, at: Math.max(dueMs, now) }]),
    ...waits.flatMap(({ id, ends }) => ends.input !== "effectResult" ? [] : [{ kind: "success" }, ...vocabulary.codes.map((code) => ({ kind: "businessFailure", code }))]
      .map((outcome): Stimulus => ({ kind: "effectResult", occurrence: id, outcome: { ...outcome, outputs: [] } }))),
  ];
}

/**
 * The commands to try at `state`, the state the kernel's own order commits after a sequence of `length` stimuli, each
 * with the state it commits there in that order: each open User Task's completion, bare and with every read name;
 * `setVariables` of every read name and of each alone, aimed at the first open wait, or without one at the first element
 * whose first activation takes it; then a broadcast of each open Signal subscription's Signal to it alone; then
 * `removeVariables` of every read name and of each alone, aimed as `setVariables` is; then what a host brings by itself
 * (`hostInputs`). The Signal, removal, job, Timer and effect inputs come after the
 * others, so a sequence the others reach keeps its place in the search. Last come the commands the own order does not
 * commit and another order may (`tries`), with no state: a sequence ends with one.
 */
export function commandsFor(program: Program, json: Json, vocabulary: Vocabulary, state: State, length: number): Array<readonly [Stimulus, State | null]> {
  const view = hostViewJson(hostView(program, state)) as { status: string; openWaits: OpenWait[] };
  if (view.status !== "running") return [];
  const out: Array<readonly [Stimulus, State | null]> = [];
  const tried = (command: Stimulus): boolean => {
    const found = tries(program, json, state, command, length);
    out.push(...found);
    return found.length > 0;
  };
  for (const wait of view.openWaits) {
    if (wait.userTask === undefined) continue;
    tried({ kind: "command", occurrence: wait.id, action: { kind: "completeUserTask", values: [] } });
    if (vocabulary.reads.length > 0) {
      tried({ kind: "command", occurrence: wait.id, action: { kind: "completeUserTask", values: bindings(vocabulary, vocabulary.reads) } });
    }
  }
  const targets = view.openWaits.length > 0 ? [view.openWaits[0]!.id]
    : ((json.elements as Json[] | undefined) ?? []).map((element) =>
      ({ processInstanceId: "I", elementId: ((Object.values(element)[0] as Json).header as Json).id, activation: 1 }));
  const firstTaken = (action: (names: string[]) => Json): void => {
    for (const names of nameSets(vocabulary.reads)) targets.some((occurrence) => tried({ kind: "command", occurrence, action: action(names) }));
  };
  firstTaken((names) => ({ kind: "setVariables", values: bindings(vocabulary, names) }));
  for (const wait of view.openWaits) {
    const trigger = wait.ends.input === "deliver" ? signalTriggerOf(json, wait.id.elementId as string) : null;
    if (trigger !== null) tried({ kind: "deliver", occurrence: wait.id, trigger, broadcast: true });
  }
  firstTaken((names) => ({ kind: "removeVariables", names }));
  for (const input of hostInputs(view.openWaits, vocabulary, state.logicalTimeMs)) tried(input);
  return [...out.filter(([, next]) => next !== null), ...out.filter(([, next]) => next === null)];
}

export type Bounds = Readonly<{
  /** Commands after the start. */
  depth: number;
  /** Orders of one input, after every result of the inputs before it. */
  cap: number;
  /** Orders per model, over every sequence. */
  total: number;
  /** The `performance.now()` time the model's exploration stops at, mid-enumeration, marking it truncated; none when absent. */
  deadline?: number;
}>;

export type ModelVerdict = Readonly<{
  tier: RaceTier;
  sequences: number;
  orders: number;
  truncated: boolean;
  /** The first sequence whose orders differ in `tier`, described with two orders' picks that differ so, or `null`. */
  racing: string | null;
  /** The first sequence for which no order commits what the kernel's own order does, all of them explored, or `null`. */
  apart: string | null;
  /** The first sequence that commits a state against the rules of where work stands (`firstMisplaced`), with that breach, or `null`. */
  misplaced: string | null;
  /** The sequences whose units no explored order runs in the kernel's own order, all of them explored. */
  unlisted: number;
  /** The sequences with more than one order, by the kind of their last input (`kindOf`), `failing` those the own order does not commit. */
  chosen: ReadonlyMap<string, number>;
  /** What each explored prefix showed, a sequence's earlier inputs among them. */
  prefixes: readonly Prefix[];
  /** The first sequence of which a bound let no order run, with that bound, or `null`; those after it did not run either. */
  skipped: Readonly<{ cause: CutCause; sequence: string }> | null;
}>;

/**
 * Every command sequence of `json` (wired and decoded as given) up to `bounds.depth` commands after a start, each run
 * under every order; `scripted` sequences run besides the adaptive ones. Exploration stops at the first data race. `observe` reads
 * the explored runs (`everyOrder`).
 */
export function checkModel(json: Json, bounds: Bounds, scripted: readonly (readonly Stimulus[])[] = [], observe?: Observer): ModelVerdict {
  const program = programOf(json);
  const vocabulary = vocabularyOf(json);
  let tier: RaceTier = RaceTier.None;
  let racing: string | null = null;
  let apart: string | null = null;
  let misplaced: string | null = null;
  let unlisted = 0;
  let sequences = 0;
  let orders = 0;
  let truncated = false;
  let skipped: ModelVerdict["skipped"] = null;
  const chosen = new Map<string, number>();
  const layers: Layers = new Map();
  const deadline = bounds.deadline ?? Infinity;
  const visit = (sequence: readonly Stimulus[], failing = false): boolean => {
    if (orders >= bounds.total || performance.now() >= deadline) {
      truncated = true;
      skipped ??= { cause: orders >= bounds.total ? CutCause.Total : CutCause.Time, sequence: describe(sequence) };
      return false;
    }
    const result = everyOrder(program, sequence, Math.min(bounds.cap, bounds.total - orders), deadline, layers, undefined, observe);
    sequences += 1;
    orders += result.orders;
    truncated ||= result.truncated;
    if (result.lastOrders > 1) for (const kind of [kindOf(sequence.at(-1)!), ...(failing ? ["failing"] : [])]) chosen.set(kind, (chosen.get(kind) ?? 0) + 1);
    if (result.own === false) apart ??= describe(sequence);
    if (result.misplaced !== null) misplaced ??= `${describe(sequence)}: ${result.misplaced}`;
    if (result.ownRun === false) unlisted += 1;
    if (higherTier(tier, result.tier) !== tier) {
      tier = result.tier;
      racing = `${describe(sequence)}, picks ${result.witness?.map((picks) => (picks === "own" ? picks : `[${picks.join(",")}]`)).join(" against ") ?? ""}`;
    }
    return tier !== RaceTier.Data;
  };
  const verdict = (): ModelVerdict => ({ tier, sequences, orders, truncated, racing, apart, misplaced, unlisted, chosen, prefixes: prefixesOf(layers, bounds.cap), skipped });
  for (const sequence of scripted) if (!visit(sequence)) return verdict();
  // Each sequence carries the state the kernel's own order commits after it, which its commands extend.
  let frontier: Array<readonly [Stimulus[], State | null]> = startsFor(vocabulary)
    .flatMap((start) => tries(program, json, null, start, 0)).map(([start, state]) => [[start], state]);
  for (let level = 0; level <= bounds.depth && frontier.length > 0; level += 1) {
    const next: Array<readonly [Stimulus[], State | null]> = [];
    // A sequence the own order does not commit ends there, so it waits until those that go on had their orders.
    for (const [sequence, state] of [...frontier.filter(([, after]) => after !== null), ...frontier.filter(([, after]) => after === null)]) {
      if (!visit(sequence, state === null)) return verdict();
      if (level < bounds.depth && state !== null) {
        for (const [command, after] of commandsFor(program, json, vocabulary, state, sequence.length)) next.push([[...sequence, command], after]);
      }
    }
    frontier = next;
  }
  return verdict();
}

/** The kind of an input as the lanes count it: a command's action, an effect result's outcome, and a job's run apart from a Timer's firing. */
export function kindOf(stimulus: Stimulus): string {
  if (stimulus.kind === "command") return (stimulus.action as Json).kind as string;
  if (stimulus.kind === "effectResult") return (stimulus.outcome as Json).kind as string;
  if (stimulus.kind === "timerFire") return (stimulus.occurrence as Json).role === "job" ? "job" : "timer";
  return stimulus.kind as string;
}

/** One input of a sequence, without its ranking (`describe`). */
function described(stimulus: Stimulus): string {
  const names = (values: unknown): string => ((values as Json[] | undefined) ?? []).map((entry) => entry.name as string).join(",");
  if (stimulus.kind === "start") return `start(${names(stimulus.variables)})`;
  if (stimulus.kind === "deliver") return `${stimulus.broadcast === true ? "broadcast" : "deliver"}(${(stimulus.occurrence as Json).elementId as string})`;
  const at = (stimulus.occurrence as Json).elementId as string;
  if (stimulus.kind === "timerFire") return `${kindOf(stimulus)}(${at})`;
  if (stimulus.kind === "effectResult") return `${kindOf(stimulus)}(${at}${(stimulus.outcome as Json).code === undefined ? "" : ` with ${(stimulus.outcome as Json).code as string}`})`;
  const action = stimulus.action as Json;
  if (action.kind === "setVariables") return `set(${names(action.values)})@${at}`;
  if (action.kind === "removeVariables") return `remove(${((action.names as string[] | undefined) ?? []).join(",")})@${at}`;
  const values = names(action.values);
  return `${String(action.kind)}(${at}${values === "" ? "" : ` with ${values}`})`;
}

/** A command sequence in one line: `start(a,b) ranking B1,B2 ; set(a)@C ; completeUserTask(U with a) ; broadcast(K) ; remove(a)@C ; job(T) ; timer(B) ; businessFailure(T with E)`. */
export function describe(sequence: readonly Stimulus[]): string {
  return sequence.map((stimulus) => {
    const order = ((stimulus.conditionChoices as Json[] | undefined) ?? []).map((choice) => choice.elementId as string);
    return `${described(stimulus)}${order.length === 0 ? "" : ` ranking ${order.join(",")}`}`;
  }).join(" ; ");
}
