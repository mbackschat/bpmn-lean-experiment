/**
 * The schedule oracle: admission's `flow.concurrentWrite` and `flow.concurrentInterference` refusals under
 * `BranchSchedule.orderInvariant` claim to refuse exactly the models where two queue orders of one closure commit
 * different results. The oracle checks that claim by running a program, past the admission gate (`runStepScheduled`),
 * under every order K3's choice relation offers (`ScheduleTag.Choose`), and comparing what each order commits.
 *
 * Orders are enumerated by prefix replay: a run records the option count and the pick at every choice point with more
 * than one option, and the next run replays the picks up to the last point that has an option left, takes that option
 * and then the first option everywhere after it. A command sequence's runs stop at `cap` orders, and the verdict says
 * so, since a race beyond the cap is unseen.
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
 * The verdict is relative to K3's choice relation, the commands tried and the values they write: it falsifies a refusal
 * or an admission, never proves one. Commands adapt to the model (`commandsFor`): start variants, each open User Task's
 * completion, `setVariables` of every name the model reads and of each alone, aimed at the first open wait, a Signal
 * broadcast to each open Signal subscription, `removeVariables` of the read names as `setVariables` writes them, and the
 * run of each standing job, to a bounded depth, each under every ranking where it raises a contest of Conditional items (`tries`); each value is the literal an equality condition on its name compares with, so a condition that a
 * modeled writer's value makes false and the command's makes true separates the orders that write last, which a
 * presence condition (`isPresent`) never does, and a removal lets a later write land where a deleted name's declaration
 * stands (audit B1).
 *
 * [#216]: https://github.com/mbackschat/bpmn-lean-experiment/issues/216
 */
// guard-exception(16): lean-law Kernel.Step.Schedule: the oracle runs and observes the closure under every schedule choice, which Lean states over its K3 schedule but its runner never runs beyond the default, so no batch entry can replay these
import { encodeState, firingStimulusFromJson, hostView, hostViewJson, inputCompletions, observationJson } from "@bpmn-lean/kernel";
import type { Input, Outcome, Program, State, TimerFiring } from "@bpmn-lean/kernel";
// guard-exception(16): lean-law Kernel.Step.Schedule: the oracle runs and observes the closure under every schedule choice, which Lean states over its K3 schedule but its runner never runs beyond the default, so no batch entry can replay these
import { runStepScheduled, runViewJson, runViewOf, ScheduleTag, type Schedule } from "@bpmn-lean/kernel/testing";

import { decodeProgram, DeliveryTriggerTag, HaltTag, InputTag, SignalReach } from "../../kernel/test/lean-paired.ts";
import { splitFacts } from "./schedule-agreement.ts";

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

export type OrderVerdict = Readonly<{
  tier: RaceTier;
  orders: number;
  truncated: boolean;
  /** The pick sequences of two orders that differ in `tier`, or `null` when none do. */
  witness: readonly [readonly number[], readonly number[]] | null;
}>;

/** The keys of each input of `inputs` under one schedule, up to and including the first that does not commit. */
function runOnce(program: Program, inputs: ReadonlyArray<readonly [Input, TimerFiring | null]>, choice: Schedule): Keys[] {
  let state: State | null = null;
  const keys: Keys[] = [];
  for (const [input, firing] of inputs) {
    const outcome = runStepScheduled(program, state, input, firing, choice);
    keys.push(keysOf(program, outcome));
    if (!outcome.ok) return keys;
    state = outcome.value;
  }
  return keys;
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

/** The text the instance's own variable `name` holds after `stimuli`, or `null` where it holds none or the kernel commits none of them. */
export function textAfter(json: Json, stimuli: readonly Stimulus[], name: string): string | null {
  const outcome = outcomeUnder(programOf(json), stimuli, () => 0);
  if (!outcome.ok) return null;
  const [, own] = encodeState(outcome.value).variables.find(([scope]) => scope === "") ?? [];
  const value = own?.find(([held]) => held === name)?.[1];
  return value?.tag === "string" ? value.value : null;
}

/**
 * Every order of `stimuli`'s closures, up to `cap` runs and until `deadline` (a `performance.now()` time), either bound
 * marking the verdict truncated (see the module comment).
 */
export function everyOrder(program: Program, stimuli: readonly Stimulus[], cap: number, deadline = Infinity): OrderVerdict {
  const inputs = stimuli.map(inputOf);
  let prefix: number[] = [];
  const exact = new Map<string, number[]>();
  const unordered = new Set<string>();
  const datas = new Set<string>();
  let firstData: number[] | null = null;
  let firstUnordered: number[] | null = null;
  let orders = 0;
  for (;;) {
    const counts: number[] = [];
    const taken: number[] = [];
    const pick = (options: number): number => {
      if (options <= 1) return 0;
      const picked = counts.length < prefix.length ? prefix[counts.length]! : 0;
      counts.push(options);
      taken.push(picked);
      return picked;
    };
    const keys = runOnce(program, inputs, { tag: ScheduleTag.Choose, pick });
    orders += 1;
    const exactKey = joined(keys, "exact");
    const unorderedKey = joined(keys, "unordered");
    const dataKey = joined(keys, "data");
    if (!exact.has(exactKey)) exact.set(exactKey, taken);
    if (unordered.size > 0 && !unordered.has(unorderedKey)) firstUnordered ??= taken;
    if (datas.size > 0 && !datas.has(dataKey)) firstData ??= taken;
    unordered.add(unorderedKey);
    datas.add(dataKey);
    let point = counts.length - 1;
    while (point >= 0 && taken[point] === counts[point]! - 1) point -= 1;
    if (point < 0) return verdict(false);
    if (orders >= cap || performance.now() >= deadline) return verdict(true);
    prefix = [...taken.slice(0, point), taken[point]! + 1];
  }

  function verdict(truncated: boolean): OrderVerdict {
    const [first, second] = [...exact.values()];
    const tier = tierOfCounts(datas.size, unordered.size, exact.size);
    const other = tier === RaceTier.Data ? firstData : tier === RaceTier.Journal ? firstUnordered : second ?? null;
    return { tier, orders, truncated, witness: tier === RaceTier.None || other === null ? null : [first!, other] };
  }
}

// Commands.

/** The names a model reads and writes, its collections, and the literal each equality condition compares a name with. */
export type Vocabulary = Readonly<{ reads: readonly string[]; writes: readonly string[]; collections: readonly string[]; equals: ReadonlyMap<string, string> }>;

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
  return { reads: namesRead(json), writes: [...writes].sort(), collections: [...collections].sort(), equals };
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
 * `stimulus` with the state the kernel's own order commits after it; where that order refuses it for a contest it does
 * not rank, each ranking under which it commits instead, or itself where there is none.
 */
function tries(program: Program, json: Json, state: State | null, stimulus: Stimulus, index: number): Array<readonly [Stimulus, State | null]> {
  const outcome = runStepScheduled(program, state, ...inputOf(stimulus, index), { tag: ScheduleTag.Default });
  if (outcome.ok) return [[stimulus, outcome.value]];
  const { failure } = outcome;
  const code = failure.tag === HaltTag.Located ? failure.failure.code : failure.tag === HaltTag.Request ? null : failure.code;
  if (code === null || !undecided.includes(code)) return [[stimulus, null]];
  const ranked = rankings(conditionalsOf(json)).flatMap((order): Array<readonly [Stimulus, State]> => {
    const choosing: Stimulus = { ...stimulus, conditionChoices: order.map((elementId) => ({ elementId })) };
    const after = defaultStep(program, state, choosing, index);
    return after === null ? [] : [[choosing, after]];
  });
  return ranked.length === 0 ? [[stimulus, null]] : ranked;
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

/**
 * The commands to try at `state`, the state the kernel's own order commits after a sequence of `length` stimuli, each
 * with the state it commits there in that order: each open User Task's completion, bare and with every read name;
 * `setVariables` of every read name and of each alone, aimed at the first open wait, or without one at the first element
 * whose first activation takes it; then a broadcast of each open Signal subscription's Signal to it alone; then
 * `removeVariables` of every read name and of each alone, aimed as `setVariables` is; then the run of each job that stands
 * for an `asyncBefore` or `asyncAfter`. Every command but a bare completion is left out where the kernel's own order does
 * not commit it. The Signal, removal and job commands come after the others, so a sequence the others reach keeps its place
 * in the search.
 */
export function commandsFor(program: Program, json: Json, vocabulary: Vocabulary, state: State, length: number): Array<readonly [Stimulus, State | null]> {
  const view = hostViewJson(hostView(program, state)) as { status: string; openWaits: Array<{ id: Json; userTask?: unknown; input?: string }> };
  if (view.status !== "running") return [];
  const out: Array<readonly [Stimulus, State | null]> = [];
  const tried = (command: Stimulus): boolean => {
    const committed = tries(program, json, state, command, length).filter(([, next]) => next !== null);
    out.push(...committed);
    return committed.length > 0;
  };
  for (const wait of view.openWaits) {
    if (wait.userTask === undefined) continue;
    // A bare completion stays even where the kernel's own order fails it, since another order may commit it.
    const complete: Stimulus = { kind: "command", occurrence: wait.id, action: { kind: "completeUserTask", values: [] } };
    out.push(...tries(program, json, state, complete, length));
    if (vocabulary.reads.length > 0) {
      tried({ kind: "command", occurrence: wait.id, action: { kind: "completeUserTask", values: bindings(vocabulary, vocabulary.reads) } });
    }
  }
  const targets = view.openWaits.length > 0 ? [view.openWaits[0]!.id]
    : ((json.elements as Json[] | undefined) ?? []).map((element) =>
      ({ processInstanceId: "I", elementId: ((Object.values(element)[0] as Json).header as Json).id, activation: 1 }));
  const firstCommitting = (action: (names: string[]) => Json): void => {
    for (const names of nameSets(vocabulary.reads)) targets.some((occurrence) => tried({ kind: "command", occurrence, action: action(names) }));
  };
  firstCommitting((names) => ({ kind: "setVariables", values: bindings(vocabulary, names) }));
  for (const wait of view.openWaits) {
    const trigger = wait.input === "deliver" ? signalTriggerOf(json, wait.id.elementId as string) : null;
    if (trigger !== null) tried({ kind: "deliver", occurrence: wait.id, trigger, broadcast: true });
  }
  firstCommitting((names) => ({ kind: "removeVariables", names }));
  for (const wait of view.openWaits) if (wait.id.role === "job") tried({ kind: "timerFire", logicalTimeMs: 0, occurrence: wait.id });
  return out;
}

export type Bounds = Readonly<{
  /** Commands after the start. */
  depth: number;
  /** Orders per command sequence. */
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
}>;

/**
 * Every command sequence of `json` (wired and decoded as given) up to `bounds.depth` commands after a start, each run
 * under every order; `scripted` sequences run besides the adaptive ones. Exploration stops at the first data race.
 */
export function checkModel(json: Json, bounds: Bounds, scripted: readonly (readonly Stimulus[])[] = []): ModelVerdict {
  const program = programOf(json);
  const vocabulary = vocabularyOf(json);
  let tier: RaceTier = RaceTier.None;
  let racing: string | null = null;
  let sequences = 0;
  let orders = 0;
  let truncated = false;
  const deadline = bounds.deadline ?? Infinity;
  const visit = (sequence: readonly Stimulus[]): boolean => {
    if (orders >= bounds.total || performance.now() >= deadline) { truncated = true; return false; }
    const result = everyOrder(program, sequence, Math.min(bounds.cap, bounds.total - orders), deadline);
    sequences += 1;
    orders += result.orders;
    truncated ||= result.truncated;
    if (higherTier(tier, result.tier) !== tier) {
      tier = result.tier;
      racing = `${describe(sequence)}, picks ${result.witness?.map((picks) => `[${picks.join(",")}]`).join(" against ") ?? ""}`;
    }
    return tier !== RaceTier.Data;
  };
  for (const sequence of scripted) if (!visit(sequence)) return { tier, sequences, orders, truncated, racing };
  // Each sequence carries the state the kernel's own order commits after it, which its commands extend.
  let frontier: Array<readonly [Stimulus[], State | null]> = startsFor(vocabulary)
    .flatMap((start) => tries(program, json, null, start, 0)).map(([start, state]) => [[start], state]);
  for (let level = 0; level <= bounds.depth && frontier.length > 0; level += 1) {
    const next: Array<readonly [Stimulus[], State | null]> = [];
    for (const [sequence, state] of frontier) {
      if (!visit(sequence)) return { tier, sequences, orders, truncated, racing };
      if (level < bounds.depth && state !== null) {
        for (const [command, after] of commandsFor(program, json, vocabulary, state, sequence.length)) next.push([[...sequence, command], after]);
      }
    }
    frontier = next;
  }
  return { tier, sequences, orders, truncated, racing };
}

/** One input of a sequence, without its ranking (`describe`). */
function described(stimulus: Stimulus): string {
  const names = (values: unknown): string => ((values as Json[] | undefined) ?? []).map((entry) => entry.name as string).join(",");
  if (stimulus.kind === "start") return `start(${names(stimulus.variables)})`;
  if (stimulus.kind === "deliver") return `${stimulus.broadcast === true ? "broadcast" : "deliver"}(${(stimulus.occurrence as Json).elementId as string})`;
  const at = (stimulus.occurrence as Json).elementId as string;
  if (stimulus.kind === "timerFire") return `job(${at})`;
  const action = stimulus.action as Json;
  if (action.kind === "setVariables") return `set(${names(action.values)})@${at}`;
  if (action.kind === "removeVariables") return `remove(${((action.names as string[] | undefined) ?? []).join(",")})@${at}`;
  const values = names(action.values);
  return `${String(action.kind)}(${at}${values === "" ? "" : ` with ${values}`})`;
}

/** A command sequence in one line: `start(a,b) ranking B1,B2 ; set(a)@C ; completeUserTask(U with a) ; broadcast(K) ; remove(a)@C ; job(T)`. */
export function describe(sequence: readonly Stimulus[]): string {
  return sequence.map((stimulus) => {
    const order = ((stimulus.conditionChoices as Json[] | undefined) ?? []).map((choice) => choice.elementId as string);
    return `${described(stimulus)}${order.length === 0 ? "" : ` ranking ${order.join(",")}`}`;
  }).join(" ; ");
}
