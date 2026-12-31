/**
 * Binds the host's `KernelPort` to the TypeScript kernel, one of the two modules of this package that bind the ports'
 * type parameters to it (with `population-port.ts`), and the package's one input mapper: the one place that matches
 * kernel input kinds, effect outcomes, failures and work kinds.
 *
 * Every name is the Lean name in TypeScript casing (`Kernel.Run.runStep` → `runStep`, `Kernel.Run.hostViewJson` →
 * `hostViewJson`), so a kernel rename is a change here alone. Views are taken in the runner's JSON rendering, which
 * the Lean runner's `--host-view` mode prints identically.
 */
import {
  occurrenceFromJson,
  InputTag,
  EffectOutcomeTag,
  FailureCauseTag,
  FailureTag,
  recorded,
  type Failure,
  type RecordedFailure,
  WorkTag,
  bindingsFromJson,
  capabilitiesJson,
  compareStrings,
  decodeProgram,
  definitionCapabilities,
  elementActivity,
  elementHeader,
  failureCode,
  failureName,
  hostRequirements,
  hostView,
  hostViewJson,
  firingStimulusFromJson,
  observationJson,
  programProcessOf,
  programPublishesOccurrences,
  runStep,
  taskValuesJson,
  type EffectOutcome,
  type Outcome,
  type Input,
  type TimerFiring,
  type OccurrenceRef,
  type Program,
  type State,
  type Work,
  encodeState,
  decodeState,
  type WireState,
  type WaitEnds as KernelWaitEnds,
} from "@bpmn-lean/kernel";

import { canonicalJson } from "./canonical-json.js";
import { CapacityBound, capacityCode, chainCapacity } from "./capacity.js";
import { closureBoundCode } from "./run-weight.js";
import { assertNever, hostWork, WorkKind } from "./host-machine.js";
import {
  EffectResultKind,
  Route,
  type Binding,
  type HostView,
  type JsonValue,
  type KernelPort,
  type OccurrenceId,
  type ScriptResult,
  type ScriptSource,
  type WaitEnds,
  type WaitView,
} from "./port.js";
import { readScriptFailure } from "./script-ends.js";
import { expandStrings, fromWire, internStrings, toWire } from "./wire-codec.js";

function decoded<T>(result: { readonly ok: true; readonly value: T } | { readonly ok: false; readonly refusal: string }, what: string): T {
  if (!result.ok) throw new TypeError(`${what}: ${result.refusal}`);
  return result.value;
}

/** A published identity as the kernel's own: the kernel's decoder, so a role reads one way in both. */
function reference(id: OccurrenceId): OccurrenceRef {
  return decoded(occurrenceFromJson(id), "occurrence");
}

function bindings(values: readonly Binding[]) {
  return decoded(bindingsFromJson(values), "effect outputs");
}

function route(input: Input): Route {
  switch (input.tag) {
    case InputTag.Start: return Route.Start;
    case InputTag.Command: return Route.Command;
    case InputTag.Deliver: return Route.Deliver;
    case InputTag.TimerFire: return Route.TimerFire;
    case InputTag.EffectResult: return Route.EffectResult;
    // HD4: general cancellation rides the command Update.
    case InputTag.CancelInstance: return Route.Command;
  }
  return assertNever(input);
}

/** A handler's field, whose declared type nothing held it to. */
function textField(value: unknown, field: string): string {
  if (typeof value !== "string") throw new TypeError(`${field} is not text`);
  return value;
}

/** `outputs` by name in the kernel's order; anything else than a list of named entries stays, for the decoder to refuse. */
function inNameOrder(outputs: unknown): unknown {
  const named = (entry: unknown): entry is Binding =>
    typeof entry === "object" && entry !== null && "name" in entry && typeof entry.name === "string";
  return Array.isArray(outputs) && outputs.every(named)
    ? outputs.toSorted((left, right) => compareStrings(left.name, right.name)) : outputs;
}

/**
 * The effect result of `answer`, a handler's answer as JSON carries it, or why the kernel cannot read it. The Activity
 * and the Workflow both ask before the kernel's decoder sees an answer, since a throw there would stop the whole instance.
 * The kernel takes outputs in name order alone, each name once, so their order says nothing, and a handler need not know it.
 * Whoever reaches the server may complete an Activity with any text, and a Script's failure is published, so only a Script's
 * answer (`ofScript`) names one, and only by a code of the host's.
 */
export function readEffectResult(answer: unknown, ofScript: boolean): { readonly result: ScriptResult } | { readonly refusal: string } {
  if (typeof answer !== "object" || answer === null || !("kind" in answer) ||
      !Object.values<unknown>(EffectResultKind).includes(answer.kind)) return { refusal: "it names no known kind of result" };
  if ("scriptFailure" in answer && (!ofScript || answer.kind !== EffectResultKind.TechnicalFailure || readScriptFailure(answer.scriptFailure) === null)) {
    return { refusal: "it names no known failure of a Script" };
  }
  const result = ("outputs" in answer ? { ...answer, outputs: inNameOrder(answer.outputs) } : answer) as ScriptResult;
  try {
    effectOutcome(result);
    return { result };
  } catch (error) {
    return { refusal: error instanceof Error ? error.message : String(error) };
  }
}

function effectOutcome(result: ScriptResult): EffectOutcome {
  switch (result.kind) {
    case EffectResultKind.Success:
      // A script this host runs reaches no `execution`, so it reports no variable operation (R-48); the request loop that
      // would carry them is PLAN:H3's.
      return { tag: EffectOutcomeTag.Success, outputs: bindings(result.outputs), locals: [], operations: [] };
    case EffectResultKind.BusinessFailure:
      return { tag: EffectOutcomeTag.BusinessFailure, code: textField(result.code, "code"),
        message: result.message == null ? null : textField(result.message, "message"), outputs: bindings(result.outputs) };
    case EffectResultKind.TechnicalFailure:
      return { tag: EffectOutcomeTag.TechnicalFailure, message: "scriptFailure" in result ? result.scriptFailure : null, worker: null, cause: { tag: FailureCauseTag.Reported } };
    case EffectResultKind.Unsupported:
      return { tag: EffectOutcomeTag.Unsupported, code: textField(result.code, "code") };
  }
  return assertNever(result);
}

function scriptWork(work: Work): Extract<Work, { tag: WorkTag.Script }>["payload"] | null {
  switch (work.tag) {
    case WorkTag.Script:
      return work.payload;
    case WorkTag.None:
    case WorkTag.Manual:
    case WorkTag.User:
    case WorkTag.Receive:
    case WorkTag.Service:
    case WorkTag.Send:
    case WorkTag.Rule:
    case WorkTag.Call:
      return null;
  }
  return assertNever(work);
}

/**
 * The Script Task a wait's effect belongs to, found by the element's published identity: its author's identifier and
 * the called definition it runs in, which tells apart two versions of one called definition that a program carries;
 * `null` for another element's effect. The element decides and not the effect's protocol, since a binding gives a Service
 * Task any protocol it likes. An effect of no element, or of more than one Script Task, is a host fault: taken for
 * a handler's, a Script Task would be handed to an effect handler.
 */
function scriptOf(program: Program, wait: WaitView): ScriptSource | null {
  if (hostWork(wait)?.kind !== WorkKind.Effect) return null;
  const definition = canonicalJson(wait.definition ?? null);
  const elements = program.elements.filter((element) => {
    const header = elementHeader(element);
    if (header.origin.sourceId !== wait.id.elementId) return false;
    const process = programProcessOf(program, header);
    return canonicalJson(process === null ? null : { ...process.definition }) === definition;
  });
  if (elements.length === 0) throw new TypeError(`no element is published as ${wait.id.elementId}`);
  const scripts = elements.flatMap((element): ScriptSource[] => {
    const activity = elementActivity(element);
    const script = activity === null ? null : scriptWork(activity[1].work);
    if (script === null) return [];
    const { format, source, resultVariable } = script;
    // Admission refuses a Script Task without an inline source (`work.script.source`, `work.script.resource`) or a
    // JavaScript format (`work.script.language`).
    if (source === null) throw new TypeError(`the Script Task published as ${wait.id.elementId} has no inline source`);
    if (format === null) throw new TypeError(`the Script Task published as ${wait.id.elementId} has no scriptFormat`);
    const { textBytes, canonicalBytes } = program.options.bounds;
    return [{ format, source, resultVariable, resultBounds: { textBytes, canonicalBytes } }];
  });
  if (scripts.length > 1) throw new TypeError(`${String(scripts.length)} Script Tasks are published as ${wait.id.elementId}`);
  return scripts[0] ?? null;
}

/**
 * A chain input as the host carries it: the kernel input and the Timer firing its stimulus stated, which the
 * single-instance run's step checks before the step (`Kernel.Run.runStep`); a host-made input states none.
 */
export type HostInput = Readonly<{ input: Input; firing: TimerFiring | null }>;

/**
 * A step's failure as the host records it. A host request, a script's or a listener's, is a host failure, never an
 * outcome: this host runs no request loop yet (SCRIPT-SEMANTICS-SPEC "Host-evaluated values inside a transition", item 9;
 * PLAN:H3), and admission refuses every script site and every listener, so no admitted program reaches one; a program
 * that could is marked `Requirements.requests`.
 */
export function hostRecorded(failure: Failure): RecordedFailure {
  const record = recorded(failure);
  if (!record.ok) throw new Error(record.error);
  return record.value;
}

/** Each program by the one the host steps (`programWithinHost`), so that the kernel, which indexes a program by its object, does it once. */
const heldPrograms = new WeakMap<Program, Program>();

/**
 * `program` as the host steps it: its closures run at most `chainCapacity.closureUnits` units. One with a Link Event keeps
 * its own budget, since a unit at a Link Event publishes no transition (the kernel's `programPublishesOccurrences`).
 */
export function programWithinHost(program: Program): Program {
  const { options, elements } = program;
  if (options.bounds.closureSteps <= chainCapacity.closureUnits) return program;
  const known = heldPrograms.get(program);
  if (known !== undefined) return known;
  const allPublished = elements.every((element) => programPublishesOccurrences(program, elementHeader(element).id));
  const held = allPublished ? { ...program, options: { ...options, bounds: { ...options.bounds, closureSteps: chainCapacity.closureUnits } } } : program;
  heldPrograms.set(program, held);
  return held;
}

const batchRefused = capacityCode(CapacityBound.PublicationBatch);

/**
 * `outcome` of a step of `programWithinHost(program)`, told as the host tells it: a closure the kernel stopped at the
 * host's units outgrows its publication batch. The kernel has one code for its two closure bounds, so one that scans too
 * many state entries first is told alike.
 */
export function outcomeWithinHost(program: Program, outcome: Outcome): Outcome {
  return !outcome.ok && outcome.failure.tag === FailureTag.Unsupported && outcome.failure.code === closureBoundCode &&
      programWithinHost(program) !== program
    ? { ok: false, failure: { tag: FailureTag.Unsupported, code: batchRefused } } : outcome;
}

/** How a wait ends is one type to the host and to the kernel, both ways: a way the kernel adds does not compile here until the host knows it. */
type Same<Host, Kernel> = [Host] extends [Kernel] ? [Kernel] extends [Host] ? true : never : never;
export const sameEnds: Same<WaitEnds, KernelWaitEnds> = true;

export const kernelPort: KernelPort<Program, State, HostInput> = {
  decodeProgram: (json) => decoded(decodeProgram(json), "program"),
  requirements: hostRequirements,
  capabilities: (program) => capabilitiesJson(definitionCapabilities(program)),
  decodeStimulus: (json) => {
    // Only the host's request loop authors answers (SCRIPT-SEMANTICS-SPEC, host-evaluated values item 3).
    if (typeof json === "object" && json !== null && !Array.isArray(json) && Object.hasOwn(json, "answers")) {
      throw new Error("stimulus-answers: answers to host requests are host-authored, never a caller's");
    }
    const [commandId, input, firing] = decoded(firingStimulusFromJson(json), "stimulus");
    return { commandId, input: { input, firing } };
  },
  route: (held) => route(held.input),
  // A host-made input states no ranking, so a Conditional contest it raises stays `unsupported` (CIB-LIM-0053): a
  // ranking the Workflow chose would be a choice no stimulus made. Nor an issuer, which neither input admits.
  timerInput: (timer, deadlineMs, atMs) => ({
    input: {
      tag: InputTag.TimerFire,
      payload: { occurrence: reference(timer), logicalTimeMs: deadlineMs, atMs, conditionChoices: [], issuer: null, answers: [] },
    },
    firing: null,
  }),
  readEffectResult,
  effectInput: (effect, result, atMs) => ({
    input: {
      tag: InputTag.EffectResult,
      payload: { occurrence: reference(effect), outcome: effectOutcome(result), atMs, conditionChoices: [], issuer: null, answers: [] },
    },
    firing: null,
  }),
  // The single-instance run's step, not the bare step: a chain is the degenerate population, so a Timer start that is
  // not on time is refused before the step exactly as the kernel runner refuses it (`Kernel.Run.runStep`).
  step: (program, before, held) => {
    const outcome = outcomeWithinHost(program, runStep(programWithinHost(program), before, held.input, held.firing));
    if (outcome.ok) return { committed: true, state: outcome.value };
    const failure = hostRecorded(outcome.failure);
    const code = failureCode(failure);
    return { committed: false, rejected: failure.tag === FailureTag.Rejected, outcome: failureName(failure), code, capacity: code === batchRefused };
  },
  // The rendering is `Kernel.Run.hostViewJson`'s, which `HostView` types field by field; `sameEnds` holds the one part the
  // host acts on to the kernel's own type.
  hostView: (program, state) => hostViewJson(hostView(program, state)) as unknown as HostView,
  logicalTimeMs: (state) => state.logicalTimeMs,
  // Only a kernel defect fails an observation (an invariant failure); the host cannot publish such a state.
  observation: (program, state) => {
    const observed = observationJson(program, state);
    if (!observed.ok) throw new Error(`observation-invariant: ${failureCode(hostRecorded(observed.failure))}`);
    return observed.value as JsonValue;
  },
  taskValues: (program, state, task, names) => taskValuesJson(program, state, reference(task), names),
  encodeState: (state) => internStrings(toWire(encodeState(state))),
  decodeState: (program, json) => decodeState(program, fromWire(expandStrings(json)) as WireState),
  scriptOf,
};
