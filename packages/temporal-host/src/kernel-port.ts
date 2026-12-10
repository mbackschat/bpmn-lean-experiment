/**
 * Binds the host's `KernelPort` to the TypeScript kernel, one of the two modules of this package that import it (with
 * `population-port.ts`), and the package's one input mapper: the one place that matches kernel input kinds, effect outcomes, failures and work kinds.
 *
 * Every name is the Lean name in TypeScript casing (`Kernel.Step.step` → `step`, `Kernel.Run.hostViewJson` →
 * `hostViewJson`), so a kernel rename is a change here alone. Views are taken in the runner's JSON rendering, which
 * the Lean runner's `--host-view` mode prints identically.
 */
import {
  occurrenceFromJson,
  InputTag,
  EffectOutcomeTag,
  FailureTag,
  recorded,
  type Failure,
  type RecordedFailure,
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
  heldList,
  heldMapOf,
  itemOrdinalsOf,
  multiInstanceList,
  iterationList,
  runIndexes,
  type Iteration,
  multiInstanceMapOf,
  itemList,
  openItemsOf,
  occurrenceList,
  IterationTag,
  occurrenceIdScope,
  occurrenceMapOf,
  orderedEntries,
  parkedList,
  parkedMapOf,
  runList,
  runMapOf,
  recordsOfSorted,
  joinsList,
  joinsOfList,
  runningOfSorted,
  instancesList,
  instancesOfList,
  orderedValues,
  type InstanceData,
  scopeList,
  scopeMapOf,
  scopeParent,
  slotOrdinalsOf,
  variablesList,
  variablesMapOf,
  variableList,
  variableSetOf,
  restoreIndexes,
  runStep,
  stimulusFromJson,
  type EffectOutcome,
  type Input,
  type TimerFiring,
  type Binding as KernelBinding,
  type Compensable,
  type CompensableChild,
  type CompensationRun,
  type Compensations,
  type FeatureSlots,
  type Held,
  type MultiInstanceRun,
  type Occurrence,
  type OccurrenceId as KernelOccurrenceId,
  type OccurrenceRef,
  type OpenItem,
  type Parked,
  type Program,
  type ScopeOccurrence,
  type Issue,
  type ScopeOccurrenceId,
  type ScopeSlot,
  type ActivationSlot,
  activationsOf,
  instanceText,
  utf8ByteSize,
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

function effectOutcome(result: EffectResult): EffectOutcome {
  switch (result.kind) {
    case EffectResultKind.Success:
      return { tag: EffectOutcomeTag.Success, outputs: bindings(result.outputs) };
    case EffectResultKind.BusinessFailure:
      return { tag: EffectOutcomeTag.BusinessFailure, code: result.code, message: result.message, outputs: bindings(result.outputs) };
    case EffectResultKind.TechnicalFailure:
      return { tag: EffectOutcomeTag.TechnicalFailure, message: null };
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
    // Admission refuses a Script Task without an inline source (`work.script.source`, `work.script.resource`) or a
    // JavaScript format (`work.script.language`).
    if (source === null) throw new TypeError(`the Script Task published as ${wait.id.elementId} has no inline source`);
    if (format === null) throw new TypeError(`the Script Task published as ${wait.id.elementId} has no scriptFormat`);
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

/**
 * A step's failure as the host records it. A script request is a host failure, never an outcome: this host runs no
 * request loop yet (SCRIPT-SEMANTICS-SPEC "Host-evaluated values inside a transition", item 9), and admission refuses
 * every script site, so no admitted program reaches one.
 */
export function hostRecorded(failure: Failure): RecordedFailure {
  const record = recorded(failure);
  if (!record.ok) throw new Error(record.error);
  return record.value;
}

/** A committed state as `encodeState` writes it: every keyed family as its list view. */
type WireState = Omit<
  State, "scopes" | "occurrences" | "variables" | "openItems" | "itemOrdinals" | "scopeOrdinals" | "occurrenceOrdinals" | "activations" | "slots"
> & {
  readonly scopes: readonly ScopeOccurrence[];
  readonly occurrences: readonly Occurrence[];
  readonly variables: readonly (readonly [ScopeOccurrenceId, readonly KernelBinding[]])[];
  readonly openItems: readonly OpenItem[];
  readonly itemOrdinals: readonly (readonly [KernelOccurrenceId, number])[];
  readonly scopeOrdinals: readonly (readonly [ScopeSlot, number])[];
  readonly occurrenceOrdinals: readonly (readonly [ScopeSlot, number])[];
  readonly activations: readonly (readonly [ActivationSlot, number])[];
  readonly slots: Omit<FeatureSlots, "parked" | "parkedIndex" | "parkedBy" | "touchedBodies" | "held" | "multiInstances" | "compensation" | "instances"> & {
    readonly instances: readonly (InstanceData & { readonly root: ScopeOccurrenceId })[];
    readonly parked: readonly Parked[];
    readonly held: readonly Held[];
    readonly multiInstances: readonly WireMultiInstanceRun[];
    readonly compensation: Omit<Compensations, "retained" | "runs" | "holders" | "resumes" | "triggers" | "touchedRuns" | "touchedRetained" | "retainedIn"> & {
      readonly retained: readonly WireCompensable[];
      readonly runs: readonly WireRun[];
    };
  };
};

/** A record whose variable snapshot, and each kept child's, travels as its list view in name order. */
type WireChild = Omit<CompensableChild, "snapshot"> & { readonly snapshot: readonly KernelBinding[] };
/**
 * A record's children and a run's pending records travel as their list view in completion order; `running` as
 * `[context, record]` pairs in context order, `joins` as the completions in readiness-ordinal order, so an index is the
 * ordinal, and `readied` as completions. A committed state holds committed completions only, plain numbers.
 */
/** A Multi-Instance run as the codec writes it: its instances as their list view, without the indexes over them. */
type WireMultiInstanceRun = Omit<MultiInstanceRun, "iterations" | "begun" | "completed" | "active"> & { readonly instances: readonly Iteration[] };
type WireCompensable = Omit<Compensable, "snapshot" | "children"> & { readonly snapshot: readonly KernelBinding[]; readonly children: readonly WireChild[] };
type WireRun = Omit<CompensationRun, "pending" | "running" | "joins" | "readied"> & {
  readonly pending: readonly WireCompensable[];
  readonly running: readonly (readonly [ScopeOccurrenceId, WireCompensable])[];
  readonly joins: readonly Issue[];
  readonly readied: readonly Issue[];
};

function wireRecord(record: Compensable): WireCompensable {
  return {
    ...record, snapshot: variableList(record.snapshot),
    children: orderedValues(record.children).map((child) => ({ ...child, snapshot: variableList(child.snapshot) })),
  };
}

function wireRun(run: CompensationRun): WireRun {
  return {
    ...run, pending: orderedValues(run.pending).map(wireRecord),
    running: orderedEntries(run.running).map(([context, record]) => [context, wireRecord(record)] as const),
    joins: joinsList(run.joins), readied: orderedEntries(run.readied).map(([completion]) => completion),
  };
}

/** A Multi-Instance run as the codec writes it: its instances' list view in the place the instances held, no index. */
function wireMultiInstanceRun({ iterations, begun: _begun, completed: _completed, active: _active, results, ...run }: MultiInstanceRun): WireMultiInstanceRun {
  return { ...run, instances: iterationList({ iterations }), ...(results === undefined ? {} : { results }) };
}

function snapshotOf(bindings: readonly KernelBinding[]): Compensable["snapshot"] {
  return keyed("slots.compensation.snapshot", variableSetOf(bindings));
}

function stateRecord(record: WireCompensable): Compensable {
  return {
    ...record, snapshot: snapshotOf(record.snapshot),
    children: keyed("slots.compensation.children", recordsOfSorted(record.children.map((child) =>
      [child.completion, { ...child, snapshot: snapshotOf(child.snapshot) }] as const))),
  };
}

function stateRun(run: WireRun): CompensationRun {
  return {
    ...run, pending: keyed("slots.compensation.pending", recordsOfSorted(run.pending.map((record) => [record.completion, stateRecord(record)] as const))),
    running: keyed("slots.compensation.running", runningOfSorted(run.running.map(([context, record]) => [context, stateRecord(record)] as const))),
    joins: keyed("slots.compensation.joins", joinsOfList(run.joins)),
    readied: keyed("slots.compensation.readied", recordsOfSorted(run.readied.map((completion) => [completion, true as const] as const))),
  };
}

/**
 * A keyed family's map decoded from its list view, which the kernel builds without comparing keys and refuses (`undefined`)
 * when the list is not in key order: such a list would build a tree whose searches miss entries it holds, so the decode
 * fails closed, naming the family.
 */
function keyed<M>(family: string, map: M | undefined): M {
  if (map === undefined) throw new Error(`state-decode-unsorted: ${family}`);
  return map;
}

/**
 * Fails closed, naming the family, when an entry of a decoded list carries a scope occurrence its key disagrees with. The
 * clearing's key-range reads find an entry under the scope occurrence its key leads with (`Laws.State.RangeKeyed`, DC21),
 * where a committed state's every entry stands (`WellFormed`); such an entry would sit where those reads miss it, as an
 * unsorted list's would sit where a search misses it. Checked here rather than dropped from the wire: a run's body scope
 * occurrence is a child of its key's, which no key alone carries.
 */
function rangeKeyed(family: string, agrees: boolean): void {
  if (!agrees) throw new Error(`state-decode-range-keyed: ${family}`);
}

export const kernelPort: KernelPort<Program, State, HostInput> = {
  decodeProgram: (json) => decoded(decodeProgram(json), "program"),
  admit,
  requirements: hostRequirements,
  capabilities: (program) => capabilitiesJson(definitionCapabilities(program)),
  decodeStimulus: (json) => {
    // Only the host's request loop authors script answers (SCRIPT-SEMANTICS-SPEC, host-evaluated values item 3).
    if (typeof json === "object" && json !== null && !Array.isArray(json) && Object.hasOwn(json, "answers")) {
      throw new Error("stimulus-answers: script answers are host-authored, never a caller's");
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
    const outcome = runStep(program, before, held.input, held.firing);
    if (outcome.ok) return { committed: true, state: outcome.value };
    const failure = hostRecorded(outcome.failure);
    return { committed: false, rejected: failure.tag === FailureTag.Rejected, outcome: failureName(failure), code: failureCode(failure) };
  },
  // The rendering is `Kernel.Run.hostViewJson`'s, which `HostView` types field by field.
  hostView: (program, state) => hostViewJson(hostView(program, state)) as unknown as HostView,
  // Only a kernel defect fails an observation (an invariant failure); the host cannot publish such a state.
  observation: (program, state) => {
    const observed = observationJson(program, state);
    if (!observed.ok) throw new Error(`observation-invariant: ${failureCode(hostRecorded(observed.failure))}`);
    return observed.value as JsonValue;
  },
  // Without the last input's journal and intents: the host published them when it committed the input, and `step` empties
  // both before every input (`onRunning`, `initial`), so no later input reads them; carried, they would charge the state
  // and continuation bounds with a second copy of the publication (2,066,022 of long-burst's 2,067,466 bytes, 2026-11-13).
  // Nor the closure's unit-keyed families, the running micro-step's batches and the closure's issuer and issue table:
  // every committed state holds them empty, the issuer the seed's (`orderJournal`, DC4; `queueBatch`; `compact`, DC12),
  // and a unit key is never a wire value. Nor the busy and reach indexes, which `busyScopes` and `reachEntries` derive
  // (DC21), nor the owner, attachment and element indexes, which the scope occurrences and the open items determine (DC21),
  // nor the called-instance index and the committed idle reports, which the scope occurrences and the busy index determine
  // (`idleSeed`), nor the running-context, resume and trigger indexes, which the runs determine (DC29), nor the retained-record index,
  // which the retained records determine, nor the parking order
  // index, which the parked arrivals determine at rank 0, a run rank living only in a settle record (DC4): decoding rebuilds them
  // (`restoreIndexes`). Nor the offer seed, which decoding widens to every parked arrival's scope occurrence (`restoreIndexes`). Nor the idle reports, the token index, the offer index, the reach reports and the instances the closure left, empty at commit (`orderJournal`), nor the closure's marks of the compensation runs and records and of the Multi-Instance runs it touched (`touchedRuns`, `touchedRetained`, `touchedBodies`), which the commit clears: the encoder refuses a state that still holds one, and the decode sets them empty. Every keyed family travels as its list view in key order, the decode
  // rebuilding its map (`keyed`).
  encodeState: (state) => {
    const {
      queuedTokens, queuedSignals, outboxes, transitions, offerRounds, batchTokens, batchSignals, batchIntents, issuing, issueNext, issued, busyCount,
      idled, idleSeed, tokensIn, owners, attached, elements, reachIn, reporting, offerSeed, calledIn, leftInstances, ...committed
    } = state;
    if (
      queuedTokens !== null || queuedSignals !== null || outboxes !== null || transitions !== null || offerRounds !== null || idled !== null ||
      tokensIn !== null || reporting !== null ||
      leftInstances !== null
    ) {
      throw new Error("a committed state holds a unit key");
    }
    if (issued !== null || issueNext !== 0 || issuing !== null) throw new Error("a committed state holds an issue");
    if (batchTokens.length > 0 || batchSignals.length > 0 || batchIntents.length > 0) throw new Error("a committed state holds a running batch");
    const { holders, resumes, triggers, touchedRuns, touchedRetained, retainedIn, ...compensation } = committed.slots.compensation;
    if (touchedRuns !== null || touchedRetained !== null) throw new Error("a committed state holds a closure's compensation mark");
    const { parkedIndex, parkedBy, touchedBodies, ...kept } = committed.slots;
    if (orderedEntries(parkedIndex).some(([place]) => place.tie.rank !== 0)) throw new Error("a committed state holds a run rank");
    if (parkedBy !== null) throw new Error("a committed state holds a unit key");
    if (touchedBodies !== null) throw new Error("a committed state holds a closure's Multi-Instance mark");
    const slots = {
      ...kept, parked: parkedList(committed.slots.parked), held: heldList(committed.slots.held),
      multiInstances: multiInstanceList(committed.slots.multiInstances).map(wireMultiInstanceRun),
      compensation: { ...compensation, retained: orderedValues(compensation.retained).map(wireRecord), runs: runList(compensation.runs).map(wireRun) },
      instances: instancesList(committed.slots.instances),
    };
    const occurrences = occurrenceList(committed.occurrences);
    const scopes = scopeList(committed.scopes);
    const openItems = itemList(committed.openItems);
    const variables = variablesList(committed.variables);
    const ordinals = {
      itemOrdinals: orderedEntries(committed.itemOrdinals), scopeOrdinals: orderedEntries(committed.scopeOrdinals),
      occurrenceOrdinals: orderedEntries(committed.occurrenceOrdinals), activations: orderedEntries(committed.activations),
    };
    return internStrings(toWire({ ...committed, scopes, occurrences, variables, openItems, ...ordinals, slots, journal: [], intents: [] }));
  },
  // The host decodes only what `encodeState` produced for this program. A committed state calls no instance past the
  // program's identity bound (OD14), which the commit's `boundIdentities` checks only for the names its closure started
  // in, relying on its start state's: the decode checks every name once, so a restored state meets that as a committed
  // one does.
  decodeState: (program, json): State => {
    const wire = fromWire(expandStrings(json)) as WireState;
    rangeKeyed("occurrences", wire.occurrences.every((occurrence) => occurrenceIdScope(occurrence.id) === occurrence.scope));
    rangeKeyed("openItems", wire.openItems.every((item) => occurrenceIdScope(item.id.occurrence) === item.scope));
    rangeKeyed("slots.multiInstances", wire.slots.multiInstances.every((run) => scopeParent(run.scope) === occurrenceIdScope(run.occurrence)));
    rangeKeyed("slots.held", wire.slots.held.every((held) => held.scope === occurrenceIdScope(held.occurrence)));
    // `runIndexes` rebuilds a run's indexes from its instances, so they meet `Laws.State.Coherent` only if every running
    // instance runs in a child of the body's scope occurrence (`under`, which `instanceRunning`'s key range reads) and the
    // waiting instances are the last ones (`waiting`, where the next begin starts).
    rangeKeyed("slots.multiInstances.instances", wire.slots.multiInstances.every((run) =>
      run.instances.every((iteration, index) =>
        (iteration.tag !== IterationTag.Active || scopeParent(iteration.scope) === run.scope)
        && (iteration.tag === IterationTag.Waiting || index === 0 || run.instances[index - 1]!.tag !== IterationTag.Waiting))));
    const compensation = {
      ...wire.slots.compensation,
      retained: keyed("slots.compensation.retained", recordsOfSorted(wire.slots.compensation.retained.map((record) => [record.completion, stateRecord(record)] as const))),
      runs: keyed("slots.compensation.runs", runMapOf(wire.slots.compensation.runs.map(stateRun))), holders: null, resumes: null,
      triggers: null, touchedRuns: null, touchedRetained: null, retainedIn: null,
    };
    const slots: FeatureSlots = {
      ...wire.slots, instances: keyed("slots.instances", instancesOfList(wire.slots.instances)), parked: parkedMapOf(wire.slots.parked), parkedIndex: null, parkedBy: null, touchedBodies: null, held: keyed("slots.held", heldMapOf(wire.slots.held)),
      multiInstances: keyed("slots.multiInstances", multiInstanceMapOf(wire.slots.multiInstances.map(({ instances, ...run }) => ({ ...run, ...runIndexes(instances) })))), compensation,
    };
    const bound = program.options.bounds.instanceIdentityBytes;
    if (wire.scopes.some((scope) => scope.calledInstance !== null && utf8ByteSize(instanceText(scope.calledInstance)) > bound)) {
      throw new Error("state-decode-instance-identity-bound");
    }
    return restoreIndexes({
      ...wire, scopes: keyed("scopes", scopeMapOf(wire.scopes)), occurrences: keyed("occurrences", occurrenceMapOf(wire.occurrences)),
      variables: keyed("variables", variablesMapOf(wire.variables)), openItems: keyed("openItems", openItemsOf(wire.openItems)), slots, batchTokens: [], batchSignals: [], batchIntents: [],
      itemOrdinals: keyed("itemOrdinals", itemOrdinalsOf(wire.itemOrdinals)), scopeOrdinals: keyed("scopeOrdinals", slotOrdinalsOf(wire.scopeOrdinals)),
      occurrenceOrdinals: keyed("occurrenceOrdinals", slotOrdinalsOf(wire.occurrenceOrdinals)),
      activations: keyed("activations", activationsOf(wire.activations)),
      queuedTokens: null, queuedSignals: null, outboxes: null, transitions: null, offerRounds: null, issuing: null, issueNext: 0, issued: null,
      busyCount: null, idled: null, idleSeed: null, tokensIn: null, owners: null, attached: null, elements: null, reachIn: null, reporting: null, offerSeed: null, calledIn: null,
      leftInstances: null,
    });
  },
  scriptOf,
};
