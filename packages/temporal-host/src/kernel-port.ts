/**
 * Binds the host's `KernelPort` to the TypeScript kernel, one of the two modules of this package that import it (with
 * `population-port.ts`), and the package's one input mapper: the one place that matches kernel input kinds, effect outcomes, failures and work kinds.
 *
 * Every name is the Lean name in TypeScript casing (`Kernel.Step.step` → `step`, `Kernel.Run.hostViewJson` →
 * `hostViewJson`), so a kernel rename is a change here alone. Views are taken in the runner's JSON rendering, which
 * the Lean runner's `--host-view` mode prints identically.
 */
import {
  InputTag,
  EffectOutcomeTag,
  FailureTag,
  WorkTag,
  admit,
  bindingsFromJson,
  capabilitiesJson,
  decodeProgram,
  definitionCapabilities,
  elementActivity,
  elementHeader,
  failureCode,
  failureName,
  hooks,
  hostRequirements,
  hostView,
  hostViewJson,
  firingStimulusFromJson,
  observationJson,
  occurrenceList,
  occurrenceMapOf,
  parkedList,
  parkedMapOf,
  restoreIndexes,
  runStep,
  stimulusFromJson,
  type EffectOutcome,
  type Input,
  type TimerFiring,
  type Occurrence,
  type OccurrenceRef,
  type Parked,
  type Program,
  type State,
} from "@bpmn-lean/kernel";

import { canonicalJson } from "./canonical-json.js";
import { assertNever } from "./host-machine.js";
import {
  EffectResultKind,
  Route,
  type Binding,
  type EffectResult,
  type HostView,
  type JsonValue,
  type KernelPort,
  type OccurrenceId,
  type ScriptSource,
  type WaitView,
} from "./port.js";
import { expandStrings, fromWire, internStrings, toWire } from "./wire-codec.js";

function decoded<T>(result: { readonly ok: true; readonly value: T } | { readonly ok: false; readonly refusal: string }, what: string): T {
  if (!result.ok) throw new TypeError(`${what}: ${result.refusal}`);
  return result.value;
}

function reference(id: OccurrenceId): OccurrenceRef {
  return { processInstanceId: id.processInstanceId, element: id.elementId, activation: id.activation };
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

function effectOutcome(result: EffectResult): EffectOutcome {
  switch (result.kind) {
    case EffectResultKind.Success:
      return { tag: EffectOutcomeTag.Success, outputs: bindings(result.outputs) };
    case EffectResultKind.BusinessFailure:
      return { tag: EffectOutcomeTag.BusinessFailure, code: result.code, message: result.message, outputs: bindings(result.outputs) };
    case EffectResultKind.TechnicalFailure:
      return { tag: EffectOutcomeTag.TechnicalFailure };
    case EffectResultKind.Unsupported:
      return { tag: EffectOutcomeTag.Unsupported, code: result.code };
  }
  return assertNever(result);
}

/**
 * The Script Task a wait's effect belongs to, found by the element's published identity: its author's identifier and
 * the called definition it runs in, which tells apart two versions of one called definition that a program carries.
 * More than one Script Task under that identity is a host fault rather than a guess.
 */
function scriptOf(program: Program, wait: WaitView): ScriptSource | null {
  const definition = canonicalJson(wait.definition ?? null);
  const scripts = program.elements.flatMap((element): ScriptSource[] => {
    const activity = elementActivity(element);
    const { origin } = elementHeader(element);
    if (activity === null || origin.sourceId !== wait.id.elementId || canonicalJson(origin.definition) !== definition) return [];
    const work = activity[1].work;
    if (work.tag !== WorkTag.Script) return [];
    const { format, source, resultVariable } = work.payload;
    // Admission refuses a Script Task without an inline source (`work.script.source`, `work.script.resource`).
    if (source === null) throw new TypeError(`the Script Task published as ${wait.id.elementId} has no inline source`);
    return [{ format, source, resultVariable }];
  });
  if (scripts.length > 1) throw new TypeError(`more than one Script Task is published as ${wait.id.elementId}`);
  return scripts[0] ?? null;
}

/**
 * A chain input as the host carries it: the kernel input and the Timer firing its stimulus stated, which the
 * single-instance run's step checks before the step (`Kernel.Run.runStep`); a host-made input states none.
 */
export type HostInput = Readonly<{ input: Input; firing: TimerFiring | null }>;

/** The kernel's owners of what the Script evaluator must match: the JavaScript format names and the String bound. */
export { defaultBounds, isJavascriptFormat } from "@bpmn-lean/kernel";

export const kernelPort: KernelPort<Program, State, HostInput> = {
  decodeProgram: (json) => decoded(decodeProgram(json), "program"),
  admit,
  requirements: hostRequirements,
  capabilities: (program) => capabilitiesJson(definitionCapabilities(program)),
  decodeStimulus: (json) => {
    const [commandId, input, firing] = decoded(firingStimulusFromJson(json), "stimulus");
    return { commandId, input: { input, firing } };
  },
  route: (held) => route(held.input),
  // A host-made input states no ranking, so a Conditional contest it raises stays `unsupported` (CIB-LIM-0053): a
  // ranking the Workflow chose would be a choice no stimulus made.
  timerInput: (timer, deadlineMs, atMs) => ({
    input: { tag: InputTag.TimerFire, payload: { occurrence: reference(timer), logicalTimeMs: deadlineMs, atMs, conditionChoices: [] } }, firing: null,
  }),
  effectInput: (effect, result, atMs) => ({
    input: { tag: InputTag.EffectResult, payload: { occurrence: reference(effect), outcome: effectOutcome(result), atMs, conditionChoices: [] } }, firing: null,
  }),
  // The single-instance run's step, not the bare step: a chain is the degenerate population, so a Timer start that is
  // not on time is refused before the step exactly as the kernel runner refuses it (`Kernel.Run.runStep`).
  step: (program, before, held) => {
    const outcome = runStep(program, before, held.input, held.firing);
    if (outcome.ok) return { committed: true, state: outcome.value };
    return {
      committed: false,
      rejected: outcome.failure.tag === FailureTag.Rejected,
      outcome: failureName(outcome.failure),
      code: failureCode(outcome.failure),
    };
  },
  // The rendering is `Kernel.Run.hostViewJson`'s, which `HostView` types field by field.
  hostView: (program, state) => hostViewJson(hostView(program, state)) as unknown as HostView,
  // Only a kernel defect fails an observation (an invariant failure); the host cannot publish such a state.
  observation: (program, state) => {
    const observed = observationJson(program, state);
    if (!observed.ok) throw new Error(`observation-invariant: ${failureCode(observed.failure)}`);
    return observed.value as JsonValue;
  },
  // Without the last input's journal and intents: the host published them when it committed the input, and `step` empties
  // both before every input (`onRunning`, `initial`), so no later input reads them; carried, they would charge the state
  // and continuation bounds with a second copy of the publication (2,066,022 of long-burst's 2,067,466 bytes, 2026-11-13).
  // Nor the closure's unit-keyed families, the running micro-step's batches and the closure's issuer and issue table:
  // every committed state holds them empty, the issuer the seed's (`orderJournal`, DC4; `queueBatch`; `compact`, DC12),
  // and a unit key is never a wire value. Nor the busy index, which `busyScopes` derives (DC21), nor the running-context
  // index, which the runs determine (DC29): decoding rebuilds both (`restoreIndexes`). Nor the idle reports and the
  // token index, empty at commit (`orderJournal`). The occurrences and the parked arrivals travel as their list views
  // (`occurrenceList`, `parkedList`), the decode rebuilding their maps.
  encodeState: (state) => {
    const {
      queuedTokens, queuedSignals, outboxes, transitions, batchTokens, batchSignals, batchIntents, issuing, issueNext, issued, busyCount,
      idled, tokensIn, ...committed
    } = state;
    if (queuedTokens !== null || queuedSignals !== null || outboxes !== null || transitions !== null || idled !== null || tokensIn !== null) {
      throw new Error("a committed state holds a unit key");
    }
    if (issued !== null || issueNext !== 0 || issuing !== null) throw new Error("a committed state holds an issue");
    if (batchTokens.length > 0 || batchSignals.length > 0 || batchIntents.length > 0) throw new Error("a committed state holds a running batch");
    const { holders, ...compensation } = committed.slots.compensation;
    const parked = parkedList(committed.slots.parked);
    const occurrences = occurrenceList(committed.occurrences);
    return internStrings(toWire({ ...committed, occurrences, slots: { ...committed.slots, parked, compensation }, journal: [], intents: [] }));
  },
  // The host decodes only what `encodeState` produced for this program.
  decodeState: (json): State => {
    const wire = fromWire(expandStrings(json)) as State & { readonly occurrences: readonly Occurrence[]; readonly slots: { readonly parked: readonly Parked[] } };
    return restoreIndexes({
      ...wire, occurrences: occurrenceMapOf(wire.occurrences), slots: { ...wire.slots, parked: parkedMapOf(wire.slots.parked) }, batchTokens: [], batchSignals: [], batchIntents: [],
      queuedTokens: null, queuedSignals: null, outboxes: null, transitions: null, issuing: null, issueNext: 0, issued: null,
      busyCount: null, idled: null, tokensIn: null,
    });
  },
  scriptOf,
};
