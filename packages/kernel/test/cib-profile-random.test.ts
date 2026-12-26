/**
 * Random models under the CIB profiles' options, and under the cumulative one with held InputSets. Each model admission
 * accepts takes a start and a short random walk over what it leaves open, and no input may throw or end in an invariant
 * failure: an admitted program never brings the kernel where its own closure cannot account for its work. The draws aim
 * at work one input queues whose occurrence something else removes first (`queued-work-occurrence-gone`): a Signal thrown
 * inside the scope that hears it, a marked Event Sub-Process, a held handler of a called process whose caller hears the
 * same Signal.
 *
 * The seeds alone decide a run. `unsupported`, `rejected`, `rolledBack` and a model's own semantic failure are outcomes
 * an admitted model may have, so they are only counted. A floor on the admitted models and on their inputs keeps the test
 * from passing because nothing drawn runs. Each run goes through lean-paired.ts, so the Lean kernel answers it too.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { admit, decodeProgram, FailureTag, hostViewJson, InputTag, step, stimulusFromJson } from "./lean-paired.ts";
import type { State } from "@bpmn-lean/kernel";

import {
  activity, base, bool, boundary, callWork, catchEvent, definitionRef, duration, elementId, end, errorTrigger, escalationTrigger,
  eventEnvelope, eventSubProcess, flow, gateway, hears, juel, literalValue, mapping, message, scope, start, text, throws, throwing,
  userWork, variable, wired, withEventEnvelope,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";
import { catalogProfile, cibCumulativeProfile, profileKernelOptions } from "../../differential/test/kernel-program.ts";

type Draw = (bound: number) => number;

/** Mulberry32, as `differential/test/key-text-order.test.ts` draws its keys. */
function seeded(seed: number): Draw {
  let state = seed >>> 0;
  return (bound) => {
    state = (state + 0x6d2b79f5) >>> 0;
    let t = Math.imul(state ^ (state >>> 15), state | 1);
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
    return ((t ^ (t >>> 14)) >>> 0) % bound;
  };
}

/** The declared variables: the start gives `a` and `b`, and `late` has no value until an input writes it. */
const variables = ["a", "b", "late"];
const set = literalValue(bool(true));
const reads = (name: string): Json => juel({ identifier: { name } });
const when = (name: string): Json => ({ condition: { payload: { condition: reads(name), variableName: null, variableEvents: [] } } });
const raiseError: Json = { error: { payload: { code: "E", message: null } } };
const raiseEscalation: Json = { escalation: { payload: { code: "X" } } };
const parentOf = (element: Json): unknown => ((Object.values(element)[0] as Json).header as Json).parent;

/**
 * One drawn model in the IL's wire form, without options. Every block has one way in and one out, so each graph is
 * structured, and a zero draw takes the plainest choice everywhere, which shrinking relies on. `held` gives Activities
 * and Event Sub-Processes InputSets that may be unavailable (R-24), which admission takes under `localValues: outputSet`.
 */
function drawModel(draw: Draw, held: boolean): Json {
  const elements: Json[] = [];
  const flows: Json[] = [];
  const processes: (Json & { children: readonly string[] })[] = [];
  let named = 0;
  let blocks = 3 + draw(6);
  const id = (prefix: string): string => `${prefix}${++named}`;
  const chance = (percent: number): boolean => draw(100) >= 100 - percent;
  const pick = <T>(values: readonly T[]): T => values[draw(values.length)] as T;
  const link = (source: string, target: string, condition: Json | null = null): string => {
    const name = `f${flows.length}`;
    flows.push(flow(name, source, target, condition));
    return name;
  };
  const signalName = (): string => chance(10) ? "Other" : "Sig";
  const written = (): string => pick(["a", "b"]);
  const thrown = (percent: number): Json | string =>
    !chance(percent) ? "none" : chance(75) ? throws(signalName()) : chance(60) ? raiseEscalation : raiseError;
  const marks = (): Json => ({ asyncBefore: chance(20), asyncAfter: chance(8) });
  const outputs = (): Json => chance(15) ? { outputs: [mapping(written(), set)] } : {};
  const awaited = (percent: number): Json => held && chance(percent)
    ? { inputs: [mapping("local", variable(chance(60) ? "late" : "missing"), "dataAssociation")] } : {};
  const inputs = (): Json => held ? awaited(15) : chance(5) ? { inputs: [mapping("local", reads("missing"))] } : {};

  /** A catching trigger; `scoped` adds Error and Escalation, which only a scope's handler catches. */
  const trigger = (scoped: boolean): Json => {
    const kind = draw(scoped ? 11 : 9);
    if (kind === 5 || kind === 6) return when(written());
    if (kind === 7) { const name = id("M"); return message({ messageRef: name, name: text(name) }); }
    if (kind === 8) return duration("PT1S");
    if (kind === 9) return errorTrigger({ code: chance(50) ? "E" : null });
    if (kind === 10) return escalationTrigger({ code: chance(50) ? "X" : null });
    return hears(signalName());
  };
  /** Whether no earlier handler of the same host or level hears `heard`: admission refuses a second one. */
  const fresh = (heard: Json, seen: Set<string>): boolean => {
    const key = JSON.stringify(heard);
    if (seen.has(key)) return false;
    seen.add(key);
    return true;
  };
  /** The boundary Events of a host in `parent`, each with its own path through a User Task to an End there. */
  const boundaries = (parent: string | null, scoped: boolean): Json[] => {
    const attached: Json[] = [];
    const seen = new Set<string>();
    for (let more = chance(scoped ? 45 : 30); more; more = chance(25)) {
      const heard = trigger(scoped);
      if (!fresh(heard, seen)) continue;
      const [event, task, done] = [id("B"), id("T"), id("E")];
      const interrupting = "error" in heard || chance(65);
      attached.push(boundary(event, heard, { interrupting, envelope: eventEnvelope({ asyncAfter: chance(8) }) }));
      elements.push(activity(task, userWork(), {}, parent), end(done, thrown(20), parent));
      link(event, task);
      link(task, done);
    }
    return attached;
  };
  /** An Event Sub-Process of `parent`, `start -> User Task -> End`, whose End may throw inside `parent`'s own handlers. */
  const handler = (parent: string | null, seen: Set<string>): void => {
    const heard = trigger(true);
    if (!fresh(heard, seen)) return;
    const [host, task, done] = [id("H"), id("T"), id("E")];
    // Admission refuses a job or a held InputSet on a handler of a raise (`job.asynchronous.eventSubProcess`, `flow.heldFrame`).
    const raised = "error" in heard || "escalation" in heard;
    const kind = eventSubProcess(heard, "error" in heard || chance(75));
    elements.push(scope(host, kind, {}, raised ? {} : { asyncBefore: chance(40), ...awaited(70) }, parent),
      start(`${host}S`, heard, [], host), activity(task, userWork(), {}, host), end(done, thrown(15), host));
    link(`${host}S`, task);
    link(task, done);
  };
  /** A manual Task that heads a gateway's arm, so the gateway's flow ends at it whatever the arm draws. */
  const head = (parent: string | null): string => {
    const task = id("T");
    elements.push(activity(task, "manual", {}, parent));
    return task;
  };
  /** One block behind `from` in `parent`; returns the node the next flow leaves. */
  const block = (from: string, parent: string | null, depth: number): string => {
    blocks -= 1;
    const kind = draw(depth < 2 && blocks > 0 ? 16 : 6);
    if (kind === 1 || kind === 4) {
      const event = id("X");
      elements.push(throwing(event, chance(80) ? throws(signalName()) : raiseEscalation, parent));
      link(from, event);
      return event;
    }
    if (kind === 2) {
      const event = id("W");
      elements.push(withEventEnvelope(catchEvent(event, trigger(false), [], parent), marks()));
      link(from, event);
      return event;
    }
    if (kind === 3) {
      const [writer, entry, done] = [id("P"), id("S"), id("E")];
      elements.push(scope(writer, "embedded", {}, { outputs: [mapping(written(), set)], ...marks() }, parent),
        start(entry, null, [], writer), end(done, thrown(20), writer));
      link(entry, done);
      link(from, writer);
      return writer;
    }
    if (kind === 6 || kind === 7) {
      const exclusive = kind === 7;
      const [fork, join, after] = [id("G"), id("G"), id("T")];
      const [first, second] = [head(parent), head(parent)];
      link(from, fork);
      const taken = link(fork, first, exclusive ? reads(written()) : null);
      const other = link(fork, second);
      link(chance(60) ? block(first, parent, depth + 1) : first, join);
      const last = chance(60) ? block(second, parent, depth + 1) : second;
      if (chance(25)) {
        const done = id("E");
        elements.push(end(done, thrown(70), parent));
        link(last, done);
      } else link(last, join);
      const onward = link(join, after);
      const splits = exclusive ? { exclusive: { candidates: [taken], default: other } } : "parallel";
      const joins = exclusive ? { exclusive: { candidates: [], default: onward } } : "parallel";
      elements.push(withEventEnvelope(gateway(fork, splits, {}, parent), marks()),
        withEventEnvelope(gateway(join, joins, {}, parent), marks()), activity(after, "manual", {}, parent));
      return after;
    }
    if (kind === 8 || kind === 9) {
      const host = id("P");
      const envelope = { ...marks(), ...outputs(), ...inputs(), boundaries: boundaries(parent, true) };
      elements.push(scope(host, "embedded", {}, envelope, parent));
      level(host, depth + 1);
      link(from, host);
      return host;
    }
    if (kind >= 10) {
      const [host, called] = [id("C"), id("Called")];
      const work = callWork({
        calledElement: text(called),
        inputs: ["a", "b"].map((name) => mapping(name, reads(name), "callVariable")),
        outputs: chance(30) ? [mapping(written(), set, "callVariable")] : [],
      });
      elements.push(activity(host, work, { ...marks(), boundaries: boundaries(parent, true) }, parent));
      const before = elements.length;
      level(null, depth + 1);
      const claimed = new Set(processes.flatMap((inner) => inner.children));
      const children = elements.slice(before).filter((element) => parentOf(element) === null).map(elementId)
        .filter((child) => !claimed.has(child));
      processes.push({
        definition: definitionRef(called), children, variables, executable: true, declarations: [],
        priorities: { job: null, task: null }, listeners: [],
      });
      link(from, host);
      return host;
    }
    const task = id("T");
    elements.push(activity(task, userWork(), { ...marks(), ...outputs(), ...inputs(), boundaries: boundaries(parent, false) }, parent));
    link(from, task);
    return task;
  };
  /** A process or Sub-Process body: a start, blocks, an End that may throw, and the level's Event Sub-Processes. */
  const level = (parent: string | null, depth: number): void => {
    const [entry, done] = [id("S"), id("E")];
    // Admission refuses a job before a called process's start (`job.asynchronous.calledStart`).
    elements.push(withEventEnvelope(start(entry, null, [], parent), { asyncBefore: depth === 0 && chance(5) }));
    let from = block(entry, parent, depth);
    while (blocks > 0 && chance(50)) from = block(from, parent, depth);
    elements.push(end(done, thrown(40), parent));
    link(from, done);
    const heard = new Set<string>();
    for (let more = chance(70); more; more = chance(30)) handler(parent, heard);
  };
  level(null, 0);
  return wired({ ...base(), variables, processes, elements, flows });
}

type Wait = Readonly<{ id: Json; input?: string; deadlineMs?: number; channel?: Json }>;
type View = Readonly<{ status: string; openWaits: readonly Wait[]; addresses?: readonly Readonly<{ occurrence: Json; signal?: Json }>[] }>;

/** The next input over what `view` leaves open: mostly one a wait takes, sometimes a variable write beside a User Task. */
function nextInput(view: View, now: number, draw: Draw): Json | null {
  const open = view.openWaits.filter((wait) => wait.input !== undefined);
  const tasks = open.filter((wait) => wait.input === InputTag.Command);
  const any = <T>(values: readonly T[]): T => values[draw(values.length)] as T;
  const written = (): Json[] => [{ name: any(variables), value: bool(draw(4) > 0) }];
  const command = (wait: Wait, action: Json): Json => ({ kind: "command", occurrence: wait.id, action });
  if (tasks.length > 0 && draw(6) === 0) return command(any(tasks), { kind: "setVariables", values: written() });
  if (open.length === 0) return null;
  const wait = any(open);
  if (wait.input === InputTag.Command) return command(wait, { kind: "completeUserTask", values: draw(4) === 0 ? written() : [] });
  if (wait.input === InputTag.TimerFire) {
    // A job publishes no deadline: it is due at the time it stood, which is the current one unless a timer moved it.
    const due = wait.deadlineMs ?? now;
    return { kind: "timerFire", occurrence: wait.id, logicalTimeMs: due, ...(now > due ? { at: now } : {}) };
  }
  assert.equal(wait.input, InputTag.Deliver, "a drawn model opens a wait the walk does not serve");
  if (wait.channel !== undefined) return { kind: "deliver", occurrence: wait.id, trigger: { kind: "message", channel: wait.channel } };
  const address = view.addresses?.find((entry) => JSON.stringify(entry.occurrence) === JSON.stringify(wait.id));
  return { kind: "deliver", occurrence: wait.id, trigger: { kind: "signal", ...address?.signal } };
}

/** Names on both sides of a called instance's `call:…`, which is the order a throw's receivers fire in. */
const instanceNames = ["I", "Instance_1", "z", "order-7", "start:1:c0:1"];
/**
 * The start and up to three inputs more. Each input adds cases the pairing lane replays through Lean, and of the failures
 * the draws found in older kernels all but one needed at most three (2026-12-26).
 */
const walkLength = 4;

/**
 * The option families, the cumulative and scope-chain profiles as the catalog derives them and the cumulative one with
 * held InputSets, each with the seeds `first` onwards it draws and the floors under what runs of them.
 */
const cumulative = cibCumulativeProfile();
const families = [
  { name: "cumulative CIB", profile: cumulative, override: {}, held: false, first: 1, models: 140, floor: { models: 110, inputs: 300 } },
  { name: "scope-chain CIB", profile: catalogProfile(["CIB-EXT-0020"]), override: {}, held: false, first: 1001, models: 80, floor: { models: 60, inputs: 200 } },
  { name: "held-input", profile: cumulative, override: { localValues: "outputSet" }, held: true, first: 2001, models: 500, floor: { models: 400, inputs: 1100 } },
] as const;
type Family = (typeof families)[number];

/**
 * The model `draw` draws for `family`, walked from its start under the name and inputs of `seed`: `null` when admission
 * refuses it, else what ran and the first fault, an invariant failure's code or what was thrown.
 */
function attempt(family: Family, seed: number, draw: Draw, outcomes: Map<string, number>):
  Readonly<{ program: Json; inputs: readonly Json[]; fault: string | null }> | null {
  const program = { ...drawModel(draw, family.held), options: { ...profileKernelOptions(family.profile), ...family.override } };
  const inputs: Json[] = [];
  try {
    const decoded = decodeProgram(program);
    assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
    if (admit(decoded.value) !== null) return null;
    const walk = seeded(seed * 31 + 7);
    let state: State | null = null;
    let next: Json | null = {
      kind: "start", instanceId: instanceNames[seed % instanceNames.length],
      variables: ["a", "b"].map((name) => ({ name, value: bool(false) })),
    };
    while (next !== null && inputs.length < walkLength) {
      const raw = { commandId: `c${inputs.length}`, ...next };
      inputs.push(raw);
      const input = stimulusFromJson(raw);
      assert.ok(input.ok, input.ok ? "" : input.refusal);
      const outcome = step(decoded.value, state, input.value[1]);
      if (outcome.ok) state = outcome.value;
      else {
        const { failure } = outcome;
        const code = "code" in failure ? failure.code : failure.tag;
        outcomes.set(`${failure.tag} ${code}`, (outcomes.get(`${failure.tag} ${code}`) ?? 0) + 1);
        if (failure.tag === FailureTag.SemanticFailure && "cause" in failure && String(failure.cause) === "invariant") {
          return { program, inputs, fault: code };
        }
      }
      if (state === null) break;
      const view = hostViewJson(decoded.value, state) as View;
      next = view.status === "running" ? nextInput(view, state.logicalTimeMs, walk) : null;
    }
  } catch (error) {
    return { program, inputs, fault: `threw ${String(error)}` };
  }
  return { program, inputs, fault: null };
}

/**
 * The fault of `seed` on the smallest model found that still has it: runs of draws are cut from `tape`, then single draws
 * zeroed, wherever the same fault survives. The printed model and inputs replay under the family's options.
 */
function shrunk(family: Family, seed: number, tape: readonly number[], fault: string): string {
  const replayed = (draws: readonly number[]) => {
    let at = 0;
    return attempt(family, seed, (bound) => (draws[at++] ?? 0) % bound, new Map());
  };
  let best = tape;
  const keep = (tried: readonly number[]): void => { if (replayed(tried)?.fault === fault) best = tried; };
  for (const run of [16, 4, 1]) for (let at = best.length - run; at >= 0; at -= 1) keep(best.toSpliced(at, run));
  for (let at = 0; at < best.length; at += 1) if (best[at] !== 0) keep(best.with(at, 0));
  const found = replayed(best);
  const { options: _options, ...program } = found?.program ?? {};
  return [
    `seed ${seed}: ${fault}`,
    `options: those of ${family.profile} with ${JSON.stringify(family.override)}`,
    `program: ${JSON.stringify(program)}`,
    `inputs: ${JSON.stringify(found?.inputs)}`,
  ].join("\n");
}

for (const family of families) {
  test(`random ${family.name} models end no input in an invariant failure`, (t) => {
    const outcomes = new Map<string, number>();
    const faults: { seed: number; fault: string; tape: number[] }[] = [];
    let admitted = 0;
    let inputs = 0;
    for (let seed = family.first; seed < family.first + family.models; seed += 1) {
      const source = seeded(seed);
      const tape: number[] = [];
      const found = attempt(family, seed, (bound) => { const value = source(bound); tape.push(value); return value; }, outcomes);
      if (found === null) continue;
      admitted += 1;
      inputs += found.inputs.length;
      if (found.fault !== null) faults.push({ seed, fault: found.fault, tape });
    }
    t.diagnostic(`${admitted} of ${family.models} models admitted, ${inputs} inputs; ${[...outcomes].map(([of, n]) => `${of} ${n}`).join(", ")}`);
    const [smallest] = faults.toSorted((left, right) => left.tape.length - right.tape.length);
    if (smallest !== undefined) {
      assert.fail(`${faults.length} models fail, at seeds ${faults.map(({ seed }) => seed).join(", ")}; the smallest:\n` +
        shrunk(family, smallest.seed, smallest.tape, smallest.fault));
    }
    assert.ok(admitted >= family.floor.models, `${admitted} models admitted, under the floor ${family.floor.models}`);
    assert.ok(inputs >= family.floor.inputs, `${inputs} inputs, under the floor ${family.floor.inputs}`);
  });
}
