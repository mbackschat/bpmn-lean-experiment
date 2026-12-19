/**
 * The State codec: a committed state to its wire form and back, the one way the host reads or carries a State. It has no
 * Lean pair: Lean never serializes a state, so this module is guard 8's one named exemption (owner decision 2026-12-12),
 * and `packages/differential/test/state-codec.test.ts` replaces the pair as its oracle, a round trip of every committed
 * state of the corpus's single-instance scenarios and a type-level check that the wire covers every State field. The
 * host adds only the JSON mapping (`wire-codec.ts`), so a change of a State field is made here and nowhere else.
 */
import {
  instancesList, instancesOfList, heldList, heldMapOf, itemList, itemOrdinalsOf, joinsList, joinsOfList, multiInstanceList,
  multiInstanceMapOf, occurrenceList, occurrenceMapOf, openItemsOf, orderedEntries, orderedValues, parkedList, parkedMapOf, recordsOfSorted,
  runAwaitingList, runAwaitingOf, runIndexes, runList, runMapOf, runningIn, runningOfSorted, scopeList, scopeMapOf, slotOrdinalsOf, started, variableList, variableSetOf, variablesList,
  variablesMapOf, interruptedOf, endRaisedOf, iterationList,
  type Compensable, type CompensableChild, type CompensationRun, type Compensations, type FeatureSlots, type HeldEntry, type Issue, type Iteration,
  type InstanceData, type MultiInstanceRun, type Occurrence, type OpenItem, type Parked, type ScopeOccurrence, type State, type Binding as KernelBinding,
  type ScopeOccurrenceId, type OccurrenceId as KernelOccurrenceId, instanceText, occurrenceIdScope, scopeParent,
} from "../state.js";
import { utf8ByteSize, type Program } from "../il/types.js";
import { activationsOf, type ActivationSlot } from "./issue.js";
import { restoreIndexes } from "./rename.js";

/** A key of the scope ordinal tables, which `state/key.ts` owns and `state.ts` does not re-export. */
type ScopeSlot = NonNullable<State["scopeOrdinals"]>["key"];

/** The State fields `encodeState` leaves off the wire, each explained at it; `decodeState` sets or rebuilds every one. */
type WireOmitted =
  | "queuedTokens" | "queuedSignals" | "outboxes" | "transitions" | "offerRounds" | "batchTokens" | "batchSignals" | "batchIntents"
  | "issuing" | "issueNext" | "issued" | "busyCount" | "idled" | "idleSeed" | "tokensIn" | "owners" | "attached" | "elements" | "reachIn"
  | "reporting" | "offerSeed" | "calledIn" | "leftInstances" | "refs" | "transients";

/** A committed state as `encodeState` writes it: every keyed family as its list view, without the families the wire omits. */
export type WireState = Omit<
  State, WireOmitted | "scopes" | "occurrences" | "variables" | "interrupted" | "endRaised" | "openItems" | "itemOrdinals" | "scopeOrdinals" | "occurrenceOrdinals" | "activations" | "slots"
> & {
  readonly scopes: readonly ScopeOccurrence[];
  readonly occurrences: readonly Occurrence[];
  readonly variables: readonly (readonly [ScopeOccurrenceId, readonly KernelBinding[]])[];
  readonly interrupted: readonly ScopeOccurrenceId[];
  readonly endRaised: readonly KernelOccurrenceId[];
  readonly openItems: readonly OpenItem[];
  readonly itemOrdinals: readonly (readonly [KernelOccurrenceId, number])[];
  readonly scopeOrdinals: readonly (readonly [ScopeSlot, number])[];
  readonly occurrenceOrdinals: readonly (readonly [ScopeSlot, number])[];
  readonly activations: readonly (readonly [ActivationSlot, number])[];
  readonly slots: Omit<FeatureSlots, "parked" | "parkedIndex" | "parkedBy" | "touchedBodies" | "held" | "multiInstances" | "compensation" | "instances"> & {
    readonly instances: readonly (InstanceData & { readonly root: ScopeOccurrenceId })[];
    readonly parked: readonly Parked[];
    readonly held: readonly HeldEntry[];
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
type WireMultiInstanceRun = Omit<MultiInstanceRun, "iterations" | "begun" | "completed" | "terminated" | "active" | "awaiting"> & {
  readonly instances: readonly Iteration[];
  /** The kept writes' list view in item order (`runAwaitingList`), absent when the run keeps none. */
  readonly awaiting?: readonly (readonly [number, readonly KernelBinding[]])[];
};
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
function wireMultiInstanceRun(whole: MultiInstanceRun): WireMultiInstanceRun {
  const { iterations, begun: _begun, completed: _completed, terminated: _terminated, active: _active, results, awaiting, ...run } = whole;
  return {
    ...run, instances: iterationList({ iterations }), ...(results === undefined ? {} : { results }),
    ...(awaiting === undefined ? {} : { awaiting: runAwaitingList(whole) }),
  };
}

/** A wire run as the state holds it: its indexes rebuilt over its instances, its kept writes keyed by item. */
function stateMultiInstanceRun({ instances, awaiting, ...run }: WireMultiInstanceRun): MultiInstanceRun {
  const indexes = runIndexes(instances);
  if (awaiting === undefined) return { ...run, ...indexes };
  // `runAwait` never leaves an empty map, so a present list is never empty (`withAwaiting` in `state/multi-instance-run.ts`).
  if (awaiting.length === 0) throw new Error("state-decode-unsorted: slots.multiInstances.awaiting");
  return { ...run, ...indexes, awaiting: wireKeyed("slots.multiInstances.awaiting", runAwaitingOf(awaiting)) };
}

function snapshotOf(bindings: readonly KernelBinding[]): Compensable["snapshot"] {
  return wireKeyed("slots.compensation.snapshot", variableSetOf(bindings));
}

function stateRecord(record: WireCompensable): Compensable {
  return {
    ...record, snapshot: snapshotOf(record.snapshot),
    children: wireKeyed("slots.compensation.children", recordsOfSorted(record.children.map((child) =>
      [child.completion, { ...child, snapshot: snapshotOf(child.snapshot) }] as const))),
  };
}

function stateRun(run: WireRun): CompensationRun {
  return {
    ...run, pending: wireKeyed("slots.compensation.pending", recordsOfSorted(run.pending.map((record) => [record.completion, stateRecord(record)] as const))),
    running: wireKeyed("slots.compensation.running", runningOfSorted(run.running.map(([context, record]) => [context, stateRecord(record)] as const))),
    joins: wireKeyed("slots.compensation.joins", joinsOfList(run.joins)),
    readied: wireKeyed("slots.compensation.readied", recordsOfSorted(run.readied.map((completion) => [completion, true as const] as const))),
  };
}

/**
 * A keyed family's map decoded from its list view, which the kernel builds without comparing keys and refuses (`undefined`)
 * when the list is not in key order: such a list would build a tree whose searches miss entries it holds, so the decode
 * fails closed, naming the family.
 */
function wireKeyed<M>(family: string, map: M | undefined): M {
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

/**
 * A committed state as the wire carries it, which the host writes as JSON (`wire-codec.ts`): the host's one view of a
 * State, opaque to it apart from this codec (docs/kernel/ARCHITECTURE-SPEC.md). Without the last input's journal and
 * intents: the host published them when it committed the input, and `step` empties both before every input (`onRunning`,
 * `initial`), so no later input reads them; carried, they would charge the state and continuation bounds with a second
 * copy of the publication (2,066,022 of long-burst's 2,067,466 bytes, 2026-11-13). Nor the closure's unit-keyed families,
 * the running micro-step's batches and the closure's issuer and issue table: every committed state holds them empty, the
 * issuer the seed's (`orderJournal`, DC4; `queueBatch`; `compact`, DC12), and a unit key is never a wire value. Nor the
 * busy and reach indexes, which `busyScopes` and `reachEntries` derive (DC21), nor the owner, attachment, element
 * and reference indexes, which the scope occurrences, the open items and the occurrences determine (DC21), nor the called-instance index and the
 * committed idle reports, which the scope occurrences and the busy index determine (`idleSeed`), nor the running-context,
 * resume and trigger indexes, which the runs determine (DC29), nor the retained-record index, which the retained records
 * determine, nor the parking order index, which the parked arrivals determine at rank 0, a run rank living only in a settle
 * record (DC4): decoding rebuilds them (`restoreIndexes`). Nor the offer seed, which decoding widens to every parked
 * arrival's scope occurrence (`restoreIndexes`). Nor the idle reports, the token index, the offer index, the reach reports
 * and the instances the closure left, empty at commit (`orderJournal`), nor the closure's marks of the compensation runs
 * and records and of the Multi-Instance runs it touched (`touchedRuns`, `touchedRetained`, `touchedBodies`), which the
 * commit clears, nor the closure's transient variables, which it drops: the encoder refuses a state that still holds one, and the decode sets them empty. Every keyed family
 * travels as its list view in key order, the decode rebuilding its map (`wireKeyed`).
 */
export function encodeState(state: State): WireState {
  const {
    queuedTokens, queuedSignals, outboxes, transitions, offerRounds, batchTokens, batchSignals, batchIntents, issuing, issueNext, issued, busyCount,
    idled, idleSeed, tokensIn, owners, attached, elements, reachIn, reporting, offerSeed, calledIn, leftInstances, refs, transients, ...committed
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
  if (transients !== undefined) throw new Error("a committed state holds a transient variable");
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
  const interrupted = orderedEntries(committed.interrupted).map(([scope]) => scope);
  const endRaised = orderedEntries(committed.endRaised).map(([id]) => id);
  const ordinals = {
    itemOrdinals: orderedEntries(committed.itemOrdinals), scopeOrdinals: orderedEntries(committed.scopeOrdinals),
    occurrenceOrdinals: orderedEntries(committed.occurrenceOrdinals), activations: orderedEntries(committed.activations),
  };
  return { ...committed, scopes, occurrences, variables, interrupted, endRaised, openItems, ...ordinals, slots, journal: [], intents: [] };
}

/**
 * The state `encodeState` wrote for `program`, rebuilt. A committed state calls no instance past the program's identity
 * bound (OD14), which the commit's `boundIdentities` checks only for the names its closure started in, relying on its
 * start state's: the decode checks every name once, so a restored state meets that as a committed one does.
 */
export function decodeState(program: Program, wire: WireState): State {
  rangeKeyed("occurrences", wire.occurrences.every((occurrence) => occurrenceIdScope(occurrence.id) === occurrence.scope));
  rangeKeyed("openItems", wire.openItems.every((item) => occurrenceIdScope(item.id.occurrence) === item.scope));
  rangeKeyed("slots.multiInstances", wire.slots.multiInstances.every((run) => scopeParent(run.scope) === occurrenceIdScope(run.occurrence)));
  rangeKeyed("slots.held", wire.slots.held.every((held) => held.scope === occurrenceIdScope(held.occurrence)));
  // `runIndexes` rebuilds a run's indexes from its instances, so they meet `Laws.State.Coherent` only if every running
  // instance runs in a child of the body's scope occurrence (`under`, which `instanceRunning`'s key range reads) and the
  // waiting instances are the last ones (`waiting`, where the next begin starts).
  rangeKeyed("slots.multiInstances.instances", wire.slots.multiInstances.every((run) =>
    run.instances.map(runningIn).every((scope) => scope === null || scopeParent(scope) === run.scope)
    && run.instances.every((iteration, index) => !started(iteration) || index === 0 || started(run.instances[index - 1]!))));
  // An instance keeps writes only while it runs, until its `asyncAfter` job counts it (`Laws.State.Coherent.awaits`).
  rangeKeyed("slots.multiInstances.awaiting", wire.slots.multiInstances.every((run) =>
    (run.awaiting ?? []).every(([index]) => index < run.instances.length && runningIn(run.instances[index]!) !== null)));
  const compensation = {
    ...wire.slots.compensation,
    retained: wireKeyed("slots.compensation.retained", recordsOfSorted(wire.slots.compensation.retained.map((record) => [record.completion, stateRecord(record)] as const))),
    runs: wireKeyed("slots.compensation.runs", runMapOf(wire.slots.compensation.runs.map(stateRun))), holders: null, resumes: null,
    triggers: null, touchedRuns: null, touchedRetained: null, retainedIn: null,
  };
  const slots: FeatureSlots = {
    ...wire.slots, instances: wireKeyed("slots.instances", instancesOfList(wire.slots.instances)), parked: parkedMapOf(wire.slots.parked), parkedIndex: null, parkedBy: null, touchedBodies: null, held: wireKeyed("slots.held", heldMapOf(wire.slots.held)),
    multiInstances: wireKeyed("slots.multiInstances", multiInstanceMapOf(wire.slots.multiInstances.map(stateMultiInstanceRun))), compensation,
  };
  const bound = program.options.bounds.instanceIdentityBytes;
  if (wire.scopes.some((scope) => scope.calledInstance !== null && utf8ByteSize(instanceText(scope.calledInstance)) > bound)) {
    throw new Error("state-decode-instance-identity-bound");
  }
  return restoreIndexes({
    ...wire, scopes: wireKeyed("scopes", scopeMapOf(wire.scopes)), occurrences: wireKeyed("occurrences", occurrenceMapOf(wire.occurrences)),
    variables: wireKeyed("variables", variablesMapOf(wire.variables)),
    interrupted: wireKeyed("interrupted", interruptedOf(wire.interrupted)),
    endRaised: wireKeyed("endRaised", endRaisedOf(wire.endRaised)),
    openItems: wireKeyed("openItems", openItemsOf(wire.openItems)), slots, batchTokens: [], batchSignals: [], batchIntents: [],
    itemOrdinals: wireKeyed("itemOrdinals", itemOrdinalsOf(wire.itemOrdinals)), scopeOrdinals: wireKeyed("scopeOrdinals", slotOrdinalsOf(wire.scopeOrdinals)),
    occurrenceOrdinals: wireKeyed("occurrenceOrdinals", slotOrdinalsOf(wire.occurrenceOrdinals)),
    activations: wireKeyed("activations", activationsOf(wire.activations)),
    queuedTokens: null, queuedSignals: null, outboxes: null, transitions: null, offerRounds: null, issuing: null, issueNext: 0, issued: null,
    busyCount: null, idled: null, idleSeed: null, tokensIn: null, owners: null, attached: null, elements: null, reachIn: null, reporting: null, offerSeed: null, calledIn: null,
    leftInstances: null, refs: null,
  });
}
