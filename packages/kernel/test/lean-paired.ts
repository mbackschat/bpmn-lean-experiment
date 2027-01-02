/**
 * The kernel unit tests' only access to the TypeScript kernel: each function here runs the kernel as the test asks and
 * records the `kernelRun --batch` case that replays the same documents against the Lean kernel, with the TypeScript
 * answer (`runBatchCase`) beside it. `packages/differential/test/kernel-unit-pairing.integration-test.ts` runs the unit
 * suite with `KERNEL_LEAN_PAIRS` naming a directory, replays every recorded case through Lean and requires the same
 * answer; without the variable nothing is recorded.
 *
 * A case is built from wire documents only, so the helper remembers the wire form behind every value it hands out: the
 * program JSON a `Program` was decoded from, the stimulus JSON and Timer firing behind an `Input`, and the stimuli whose
 * steps committed a `State`. A value the helper did not hand out has no wire form, so passing one throws: a test that
 * builds a `State` or an `Input` by hand reaches no Lean answer and must state its documents instead. A step of a program
 * admission refuses records an `ungated` case, which runs without the admission gate and reports the refusal beside it.
 *
 * Kernel enums are re-exported for building and reading values; they carry no behavior. `rootScope` is the process
 * root's scope occurrence key, the empty key of `Kernel/State/Key.lean`, held as the kernel holds a key.
 */
import { appendFileSync, mkdirSync } from "node:fs";
import path from "node:path";
import { beforeEach } from "node:test";

import * as kernel from "@bpmn-lean/kernel";
import * as kernelAdmission from "@bpmn-lean/kernel/admission";
import * as kernelTesting from "@bpmn-lean/kernel/testing";
import type {
  Decoded, Input, JsonValue, Outcome, Program, ScopeOccurrenceId, State, TimerFiring,
} from "@bpmn-lean/kernel";

export {
  CodecRefusalCode, CommandTag, DefinitionSelectorTag, DeliveryTriggerTag, DeploymentOutcomeTag, EffectOutcomeTag,
  ElementTag, EventRoleTag, FailureTag, FanOutEntryTag, FanOutNextTag, GatewayKindTag, HaltTag, InputTag, MappingDialect,
  MessageAddressTag, MultiInstanceMode, PendingTag, Placement, PublishMode, ReceiverTag, ResolutionTag, ScopeKindTag,
  SignalAddressTag, SignalReach, StartTriggerTag, StimulusTag, ThrowTag, TimerScheduleTag, TriggerTag, UnlistedThrow,
  UnlistedTrigger, WorkTag,
} from "@bpmn-lean/kernel";
export { Check, VisitTag } from "@bpmn-lean/kernel/admission";
export { ShapeTag } from "@bpmn-lean/kernel/testing";

export const rootScope = "" as ScopeOccurrenceId;

/** A tree node of a keyed family of `State` (`OrderedMap`), read as data. */
type Tree<K, V> = Readonly<{ key: K; value: V; left: Tree<K, V>; right: Tree<K, V> }> | null;

/** The entries of one of a state's keyed families in key order, walked off its tree as data: reading runs no kernel step. */
export function entriesOf<K, V>(map: Tree<K, V>): (readonly [K, V])[] {
  const found: (readonly [K, V])[] = [];
  const walk = (at: Tree<K, V>): void => {
    if (at === null) return;
    walk(at.left);
    found.push([at.key, at.value]);
    walk(at.right);
  };
  walk(map);
  return found;
}

/** A state's variables in key order, each scope occurrence's set walked to its bindings in name order (`entriesOf`). */
export function variablesOf<K, V>(map: Tree<K, Tree<string, V>>): (readonly [K, (readonly [string, V])[]])[] {
  return entriesOf(map).map(([scope, set]) => [scope, entriesOf(set)] as const);
}

/** The values of one of a state's keyed families in key order (`entriesOf`). */
export function valuesOf<K, V>(map: Tree<K, V>): readonly V[] {
  return entriesOf(map).map(([, value]) => value);
}

type Json = Record<string, unknown>;

const sink = process.env["KERNEL_LEAN_PAIRS"];
const recorded = new Set<string>();
let currentTest = "<module>";
/**
 * Whether this process runs a test file. A program a test spawns (the cost witness, the key-order cases) imports this
 * helper too, and `beforeEach` there would start node:test's harness, whose report on exit corrupts the JSON the program
 * writes to its parent (stack55's Verify run 50578901600); such a program records under its own file name instead.
 */
const runsTestFile = /\.(?:[a-z-]+-)?test\.ts$/u.test(process.argv[1] ?? "");
if (sink !== undefined) {
  mkdirSync(sink, { recursive: true });
  if (runsTestFile) beforeEach((context) => { currentTest = context.fullName; });
}

/** The TypeScript answer to a batch case, in the form `kernelRun --batch` prints it. */
function batchAnswer(batchCase: Json): Json {
  try {
    return { answer: JSON.parse(JSON.stringify(kernelTesting.runBatchCase(batchCase))) as unknown };
  } catch (error: unknown) {
    return { error: error instanceof Error ? error.message : String(error) };
  }
}

/**
 * Record `batchCase` once per process when recording is on. The TypeScript answer is the one to the case as written, which
 * Lean reads too: an infinite number, as `1e400` parses, is written as `null`.
 */
function record(batchCase: Json): void {
  if (sink === undefined) return;
  const text = JSON.stringify(batchCase);
  if (recorded.has(text)) return;
  recorded.add(text);
  const line = { file: path.basename(process.argv[1] ?? "unknown"), test: currentTest, case: batchCase, expected: batchAnswer(JSON.parse(text) as Json) };
  appendFileSync(path.join(sink, `${String(process.pid)}.jsonl`), `${JSON.stringify(line)}\n`, "utf8");
}

const programJson = new WeakMap<Program, unknown>();
const stimulusJson = new WeakMap<Input, readonly [unknown, TimerFiring | null]>();
const pathOf = new WeakMap<State, readonly unknown[]>();

function wireOf<K extends object, V>(map: WeakMap<K, V>, key: K, what: string): V {
  const value = map.get(key);
  if (value === undefined) throw new Error(`lean-paired: the ${what} was not handed out by this helper, so it has no wire form`);
  return value;
}

/** The run of `stimuli` over `program`; `ungated` steps it past an admission refusal, as `step` does. */
const run = (program: Program, stimuli: readonly unknown[], ungated = false): Json =>
  ({ entry: ungated && kernelAdmission.admit(program) !== null ? "ungated" : "hostView", program: wireOf(programJson, program, "program"), scenario: { stimuli } });

/** The strict program codec over `json`; the decode is replayed from the JSON's text. */
export function decodeProgram(json: unknown): Decoded<Program> {
  record({ entry: "decode", text: JSON.stringify(json) });
  const decoded = kernel.decodeProgram(json);
  if (decoded.ok) programJson.set(decoded.value, json);
  return decoded;
}

/** The strict codecs over a program text. */
export function parseStrict(text: string): Decoded<unknown> {
  record({ entry: "decode", text });
  return kernel.parseStrict(text);
}

/** The program's canonical encoding, which the decode case replays. */
export function encodeProgram(program: Program): JsonValue {
  wireOf(programJson, program, "program");
  return kernel.encodeProgram(program);
}

/** The admission registry's verdict; the replay is a run of no input, which also reads the host requirements. */
export function admit(program: Program): string | null {
  record(run(program, []));
  return kernelAdmission.admit(program);
}

/** The admission registry's every refusal, replayed as the `admitAll` fixture. */
export function admitAll(program: Program): ReturnType<typeof kernelAdmission.admitAll> {
  record({ entry: "fixture", fixture: { entry: "admitAll", programs: [wireOf(programJson, program, "program")], input: {} } });
  return kernelAdmission.admitAll(program);
}

/** The admission registry's located verdict, replayed as the `admitLocated` fixture. */
export function admitLocated(program: Program): ReturnType<typeof kernelAdmission.admitLocated> {
  record({ entry: "fixture", fixture: { entry: "admitLocated", programs: [wireOf(programJson, program, "program")], input: {} } });
  return kernelAdmission.admitLocated(program);
}

/** The stimulus codec over `json`, remembering the stimulus and the Timer firing it states. */
export function stimulusFromJson(json: unknown): Decoded<readonly [string, Input]> {
  record({ entry: "stimulus", stimulus: json });
  const decoded = kernel.firingStimulusFromJson(json);
  if (!decoded.ok) return decoded;
  const [commandId, input, firing] = decoded.value;
  stimulusJson.set(input, [json, firing]);
  return { ok: true, value: [commandId, input] };
}

/** Whether each program asked so far asks its host for timers. */
const timersOf = new WeakMap<Program, boolean>();

/**
 * A backstop: a state that `step` below commits holds no job of a program that asks its host for no timers
 * (`hostRequirements`), where the job would wait for a firing that never comes. It proves no position complete, since a
 * Timer elsewhere in the program hides an undeclared job, and the other runners of this file do not ask; the declared
 * positions are tested one at a time, each without a Timer beside it. The jobs of
 * two positions stay undeclared while admission refuses them: a boundary's `asyncBefore` (`job.asynchronous.boundary`) and
 * a Signal thrown with `camunda:async` (`throw.signal.asynchronous`).
 */
function requireDeclaredJobs(program: Program, state: State): void {
  const timers = timersOf.get(program) ?? kernel.hostRequirements(program).timers;
  timersOf.set(program, timers);
  if (timers) return;
  const undeclared = valuesOf(state.openItems).filter(({ element, kind }) => {
    if (kind.tag !== kernel.OpenKindTag.Job) return false;
    const exempt = (kind.detail.phase.tag as string) === "delivery" || kernel.programElement(program, element) === null;
    return !exempt || kernelAdmission.admit(program) === null;
  });
  if (undeclared.length > 0) throw new Error(`a job waits at ${undeclared.map(({ element }) => element).join(", ")}, and the program asks for no timers`);
}

/**
 * One input through the runner's step (`runStep`, which refuses a Timer firing that is not on time) from `state`, or from
 * no instance; the replay runs every stimulus that committed `state`, then this one. A failure is returned without the
 * element it happened at (`HaltTag.Located`), which a job's failed run records and its wait shows (`lastFailure`).
 */
export function step(program: Program, state: State | null, input: Input): Outcome {
  const [json, firing] = wireOf(stimulusJson, input, "input");
  const stimuli = [...(state === null ? [] : wireOf(pathOf, state, "state")), json];
  record(run(program, stimuli, true));
  const outcome = kernel.runStep(program, state, input, firing);
  if (outcome.ok) {
    pathOf.set(outcome.value, stimuli);
    requireDeclaredJobs(program, outcome.value);
  } else if (outcome.failure.tag === kernel.HaltTag.Located) return { ok: false, failure: outcome.failure.failure };
  return outcome;
}

/**
 * The runner's run of `stimuli` over `program` (`ungatedRun` past an admission refusal, else a host-view run), whose
 * harness failure throws as the replay's is an `{error}`.
 */
export function runStimuli(program: Program, stimuli: readonly unknown[]): unknown {
  const batchCase = run(program, stimuli, true);
  record(batchCase);
  return kernelTesting.runBatchCase(batchCase);
}

/** The host view of a committed state, which the run that committed it replays. */
export function hostView(program: Program, state: State): ReturnType<typeof kernel.hostView> {
  wireOf(pathOf, state, "state");
  return kernel.hostView(program, state);
}

/** The host view of a committed state in its published form (`kernelRun --host-view`). */
export function hostViewJson(program: Program, state: State): unknown {
  return kernel.hostViewJson(hostView(program, state));
}

/** The canonical result of a scenario run, replayed as a host-view run. */
export function runScenario(program: unknown, scenario: unknown): unknown {
  record({ entry: "hostView", program, scenario });
  return kernel.runScenario(program, scenario);
}

/** A host-view run. */
export function runHostView(program: unknown, scenario: unknown): unknown {
  record({ entry: "hostView", program, scenario });
  return kernel.runHostView(program, scenario);
}

/** A population run over its deployment sources and the steps' digests. */
export function runPopulation(sources: readonly unknown[], scenario: unknown, digests: readonly string[]): unknown {
  record({ entry: "population", sources, scenario, digests });
  return kernel.runPopulation(sources, scenario, digests);
}

/** A kernel fixture's answer (`kernelRun --fixture`). */
export function runFixture(fixture: unknown): unknown {
  record({ entry: "fixture", fixture });
  return kernel.runFixture(fixture);
}

/** The answer of the kernel fixture `entry` over the admitted wire `programs` and `input` (`kernelRun --fixture`). */
export function fixture(entry: string, programs: readonly unknown[], input: unknown): unknown {
  return runFixture({ entry, programs, input });
}

/** The program's host requirements, which a run of no input replays. */
export function hostRequirements(program: Program): ReturnType<typeof kernel.hostRequirements> {
  record(run(program, []));
  return kernel.hostRequirements(program);
}

/** The program's definition capabilities in their published form, which a run of no input replays. */
export function definitionCapabilities(program: Program): unknown {
  record(run(program, []));
  return kernel.capabilitiesJson(kernel.definitionCapabilities(program));
}

/** The root starts of an admitted program, replayed as the `rootStarts` fixture. */
export function rootStarts(program: Program): ReturnType<typeof kernel.rootStarts> {
  record({ entry: "fixture", fixture: { entry: "rootStarts", programs: [wireOf(programJson, program, "program")], input: {} } });
  return kernel.rootStarts(program);
}

/** Whether an admitted program refuses Signal variables, replayed as the `refusesSignalVariables` fixture. */
export function refusesSignalVariables(program: Program): boolean {
  record({ entry: "fixture", fixture: { entry: "refusesSignalVariables", programs: [wireOf(programJson, program, "program")], input: {} } });
  return kernel.refusesSignalVariables(program);
}

/** The identifiers an admitted program publishes, replayed as the `publishedReferences` fixture. */
export function publishedReferences(program: Program): readonly string[] {
  record({ entry: "fixture", fixture: { entry: "publishedReferences", programs: [wireOf(programJson, program, "program")], input: {} } });
  return kernel.publishedReferences(program);
}

/** The literal names and Signal namespaces an admitted program publishes, replayed as the `publishedNames` fixture. */
export function publishedNames(program: Program): readonly string[] {
  record({ entry: "fixture", fixture: { entry: "publishedNames", programs: [wireOf(programJson, program, "program")], input: {} } });
  return kernel.publishedNames(program);
}

/**
 * The registry's evaluator over an IL expression, wire bindings and, when given, a stimulus's script `answers`, as
 * `kernelRun --batch` answers `evaluate`.
 */
export function evaluate(expression: unknown, variables: readonly unknown[], nowMs = 0, answers?: readonly unknown[]): unknown {
  const batchCase = { entry: "evaluate", expression, variables, nowMs, ...(answers === undefined ? {} : { answers }) };
  record(batchCase);
  return kernelTesting.runBatchCase(batchCase);
}

/** One rule of Java's `double` over text operands, as `kernelRun --batch` answers `double`: a `BigDecimal` as a pair. */
export function double(operation: string, operands: readonly string[]): string | readonly string[] | null {
  const batchCase = { entry: "double", operation, operands };
  record(batchCase);
  return kernelTesting.runBatchCase(batchCase) as string | readonly string[] | null;
}

/** A name set as the IL's accounts give it: the names, or every name. */
export type Reads = Readonly<{ names: readonly string[]; all: boolean }>;

/** What the IL's accounts say each element of `program` reads, as `kernelRun --batch` answers `reads`. */
export function elementReads(program: Json): readonly Readonly<{ run: Reads; held: Reads }>[] {
  const batchCase = { entry: "reads", program };
  record(batchCase);
  return kernelTesting.runBatchCase(batchCase) as readonly Readonly<{ run: Reads; held: Reads }>[];
}

/** The fields of an element as its codec reads them: a program's structure, no behavior Lean could answer. */
export const elementFields = (): kernelTesting.Shape => kernelTesting.elementShape;

export type { Json as PairedJson };
