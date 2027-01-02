/**
 * Kernel runtime state, transcribed from `Kernel/State.lean`.
 *
 * Flat and identifier-indexed: scope occurrences refer to their parent by identifier, tokens sit on sequence flows,
 * every begun flow-node occurrence is one `Occurrence`, and every open interaction is one `OpenItem`. The top-level
 * shape is fixed; a feature keeps its own data in its slot of `FeatureSlots`, which is always present and empty by
 * default. Every operation returns a new state; nothing is mutated. A Lean function `State.f` is exported as `f`;
 * any other `T.f` as `tF`.
 *
 * Occurrences and activations are created and removed only here, in `state/removal.ts` and in `step.ts`; variables are written only through
 * `state/variables.ts`' `setVariable`, whose one caller is `feature/data.ts`; flow tokens are added only by `emit`, whose one caller is
 * `feature/flow.ts`, and deferred begins only by `deferBegins`, whose one caller is `feature/multi-instance.ts`
 * (guard 17).
 */
import {
  type Value, VariableEvent, compareStrings, definitionRefEquals, elementEvent, programChildren, programElement, programItemScope, programProcessChildren,
  type CalledProcess, type Element, type ElementId, type FlowId, type Program,
} from "./il/types.js";
import { type Binding, type JobDefinitionRef, JobPhaseTag, type OpenKind, OpenKindTag, openKindCreated, SuspensionState, suspensionOf } from "./state/wait.js";
export {
  type Binding, type ConditionalWaitDetail, type EffectDetail, type IncidentDetail, InputTag, type Issuer, type MessageChannel,
  messageChannelEquals, type MessageWaitDetail, type OpenKind, OpenKindTag, openKindView, type JobDefinitionRef, optionalChannelEquals,
  type SendDescriptor, type SignalAddress, SignalAddressTag, signalAddressMatches, type SignalWaitDetail, type TimerDetail,
  type UserTaskDetail, Delegation, type WaitView, type CallerInput, type Closing, ClosingTag, closingDeadlineMs, closingInput, type IncidentSubject, IncidentSubjectTag, type FailedRun, type JobDetail, type JobFailure, jobIncidentOpen, jobSuspension, openIncident, timerFollowUp, timerIncidentOpen,
  type StoredSuspension, SuspensionState, suspensionOf, type JobPhase, JobPhaseTag, jobPhaseMapFlows, jobPhaseView,
} from "./state/wait.js";
import { type BroadcastIntent, type DeliveryInput, noStartTrigger, type SignalFiring, type StartTrigger } from "./state/input.js";
export {
  type BroadcastIntent, type CommandAction, CommandActionTag, type CommandInput, type CommandSubject, CommandSubjectTag, type ConditionChoice, type CorrelationMatch, type CriterionTarget,
  CriterionTargetTag, type DeliveryInput, type DeliveryTrigger, DeliveryTriggerTag, type EffectInput,
  type EffectOutcome, EffectOutcomeTag, type EvalContext, type Input, noStartTrigger, type OccurrenceRef, nameRef, type WorkerReport, type FailureCause, FailureCauseTag,
  type MigrationInstruction, type MigrationPlan, type ModifyInstruction, ModifyInstructionTag, type UserTaskUpdate, UserTaskUpdateTag, type PlacementSite, PlacementSiteTag, type SignalFiring, SignalReach, type StartInput, type StartTrigger, StartTriggerTag, type TimerInput, type CancelInstanceInput, type TransientMark, VariableTarget,
} from "./state/input.js";
import {
  type ActiveIndex, activeMerge, cancelsInstances, insertRun, instanceRunning, type Iteration, iterationList, IterationTag, lookupRun, multiInstanceList,
  type MultiInstanceMap, multiInstanceMapOf, type MultiInstanceRun, runActiveIndex, runAwait, runAwaiting, runAwaitingList, runAwaitingOf, runBeginAt, runFill,
  runAllEnded, runTerminate, runIndexes, runningIn, started, waitingFor,
} from "./state/multi-instance-run.js";
import {
  type Compensable, type CompensableChild, type Records, recordsOfSorted, joinsList, joinsOfList, runningOfSorted, instancesList, instancesOfList, type CompensationRun, type Compensations, compensationsDropReach, compensationsDropScopes, compensationsGet, compensationsHeld,
  compareRunKey, compensationsHolder, compensationsMoveRuns, compensationsPutReach, compensationsPutRun, compensationsRemoveReach, compensationsRemoveRun, compensationsRestoredIn, compensationsUnholdContext, type FeatureSlots,
  compensationsDropRetainedIn, compensationsRetainedWithin, retainedOf, retainedReindex, type RetainedIndex,
  featureSlotsClear, holdersOf, resumesOf, runTriggersOf, featureSlotsKeptAlive, resumeSuspended, type InstanceData,
  type Leave, leaveFlows, leaveOutgoing, leaveRaised, LeaveTag, type Parked, type ParkedMap, parkedEquals, parkedLeastBy, parkedList, parkedMapOf, type Held, type HeldEntry,
  type DecidedCatch, type HeldMap, type Resume, type RunEnd, RunEndTag, runAnchor, insertHeld, putRun, insertVariable, insertVariableIfNew, ResumeTag,
  type ScopeOccurrenceId, type Suspended, type Variables, variablesOfBindings, heldList, heldMapOf,
  type RunMap, runList, runMapOf, variableList, variableSetOf, variablesList, variablesMapOf, interruptedOf, endRaisedOf, parkedPickStep, parkedReport, parkedReported, compareParkedPlace, type ParkedIndex, type ParkedPlace, placeOfArrival,
} from "./state/slots.js";
import { type InstanceFailure, type Origin, type Raised, raisedIsCancel, RaisedTag } from "./state/raise.js";
export { type InstanceFailure, type Origin, type Raised, raisedIsCancel, RaisedTag };
import { type Fired, FiredTag, type WriteEvent } from "./state/fired.js";
export { type Fired, FiredTag, type WriteEvent };
import {
  type BeginRequest, beginRequest, type CancelTarget, CancelTargetTag, type DeferredAction, DeferredActionTag, type Token, tokenArrivalFlow, tokenReach,
  TokenTag,
} from "./state/token.js";
export {
  type BeginRequest, beginRequest, type CancelTarget, CancelTargetTag, type DeferredAction, DeferredActionTag, type Token, tokenArrivalFlow, tokenReach,
  TokenTag,
};
import {
  type Cause, CauseTag, type InstanceFact, instanceFacts, type StartedFact, Terminal, type Transition, type WriteSource, WriteSourceTag,
  mapDecisions, mapDropped, mapOpened, mapWriteFact, type DecisionEvaluation, type DecisionFact, type DroppedFact, type OpenedFact, type ScopeName, ScopeNameTag, type WriteFact,
} from "./state/journal.js";
import { type Draft, draftTransition, emptyDraft, type RemovedFrame } from "./state/draft.js";
export { type Draft, draftTransition, emptyDraft, type RemovedFrame };
export {
  type Cause, CauseTag, type InstanceFact, instanceFacts, type StartedFact, Terminal, type Transition, type WriteSource, WriteSourceTag,
  mapDecisions, mapDropped, mapOpened, mapWriteFact, type DecisionEvaluation, type DecisionFact, type DroppedFact, type OpenedFact, type ScopeName, ScopeNameTag, type WriteFact,
};
export {
  type ActiveIndex, activeMerge, cancelsInstances, insertRun, instanceRunning, type Iteration, iterationList, IterationTag, lookupRun, multiInstanceList,
  type MultiInstanceMap, multiInstanceMapOf, type MultiInstanceRun, runActiveIndex, runAwait, runAwaiting, runAwaitingList, runAwaitingOf, runBeginAt, runFill,
  runAllEnded, runTerminate, runIndexes, runningIn, started, waitingFor,
};
export {
  type Compensable, type CompensableChild, type Records, recordsOfSorted, joinsList, joinsOfList, runningOfSorted, instancesList, instancesOfList, type CompensationRun, type Compensations, compensationsDropReach, compensationsDropScopes, compensationsGet, compensationsHeld,
  compareRunKey, compensationsHolder, compensationsMoveRuns, compensationsPutReach, compensationsPutRun, compensationsRemoveReach, compensationsRemoveRun, compensationsRestoredIn, compensationsUnholdContext, type FeatureSlots,
  compensationsDropRetainedIn, compensationsRetainedWithin, retainedOf, retainedReindex, type RetainedIndex,
  featureSlotsClear, holdersOf, resumesOf, runTriggersOf, featureSlotsKeptAlive, resumeSuspended, type InstanceData,
  type Leave, leaveFlows, leaveOutgoing, leaveRaised, LeaveTag, type Parked, type ParkedMap, parkedEquals, parkedLeastBy, parkedList, parkedMapOf, type Held, type HeldEntry,
  type DecidedCatch, type HeldMap, type Resume, type RunEnd, RunEndTag, runAnchor, insertHeld, putRun, insertVariable, insertVariableIfNew, ResumeTag,
  type ScopeOccurrenceId, type Suspended, type Variables, variablesOfBindings, heldList, heldMapOf,
  type RunMap, runList, runMapOf, variableList, variableSetOf, variablesList, variablesMapOf, interruptedOf, endRaisedOf, parkedPickStep, parkedReport, parkedReported, compareParkedPlace, type ParkedIndex, type ParkedPlace, placeOfArrival,
};

import {
  ActivationRole, activationRoleIsBody, childScope, compareInstanceName, compareIssue, compareOccurrenceId, compareScopeOccurrenceId, compareUnitKey, type InstanceName, type Issue,
  occurrenceId, type OccurrenceId, occurrenceIdParts, occurrenceIdScope, type OccurrenceKey, type OccurrenceName, rootScope, sameInstanceName, scopeParent, type ScopeSlot,
  freshIssue, freshIssueOf, signalUnit, tokenUnit, type UnitKey,
} from "./state/key.js";
import {
  type Continuation, ContinuationTag, continuationBody, continuationHome, flowContinuation, type FlowSource, type Occurrence, type OccurrenceMap, type ScopeMap,
  type ScopeOccurrence,
  scopeOccurrenceParent, insertOccurrence, insertScope, occurrenceList, occurrenceMapOf, scopeList, scopeMapOf, itemOrdinalsOf, slotOrdinalsOf,
  type OrderedMap, orderedAny, orderedEntries, orderedErase, orderedGet, orderedHas, orderedInsert, orderedInsertIfNew, orderedPut, orderedSize,
  orderedFilter, orderedFind, orderedSelect, orderedValues, orderedMaxKey, orderedMinKey, orderedGetD, orderedMapValues, orderedModify,
} from "./state/occurrence.js";
export {
  type Continuation, ContinuationTag, continuationBody, continuationHome, flowContinuation, type FlowSource, type Occurrence, type OccurrenceMap, type ScopeMap,
  type ScopeOccurrence,
  scopeOccurrenceParent, insertOccurrence, insertScope, occurrenceList, occurrenceMapOf, scopeList, scopeMapOf, itemOrdinalsOf, slotOrdinalsOf,
};
import {
  type AttachedIndex, busyMark, busyUnmark, type CalledIndex, calledNames, countUnmark, type ElementIndex, idleReport, idleReportedScopes, idleSeedOf, itemIndexesMoved, type LeftInstances,
  leftRecord, occurrenceBusy, openItemBusy, ownedIn, type OwnerIndex, openItemReach, ownersDrop, ownersPut, scopeReach, type TokenIndex, tokensAdd, tokensReplaced, tokensTake,
} from "./state/busy.js";
export { itemByElement, itemsIn } from "./state/busy.js";
export { busyMark, busyUnmark, idleReport, idleReportedScopes, idleSeedOf, occurrenceBusy, openItemBusy, openItemReach, scopeReach, type TokenIndex, tokensReplaced, tokensTake };
import { reachKey, ReachKeyTag, type ReachEntry, type ReachIndex, reachMark, reachUnmark } from "./state/reach.js";
export { reachKey, reachKeyParts, reachKeys, ReachKeyTag, type ReachEntry, type ReachIndex, type ReachKey, reachMark, reachUnmark } from "./state/reach.js";
export { heldReach, parkedReach, runReach, suspendedReach } from "./state/slots.js";
import { type ActivationSlot, type ClaimSlot, ClaimSlotTag, compareActivationSlot, compareOccurrenceKey, type IssuingUnit, type IssueTable, issuerOfRun, seedUnit } from "./state/issue.js";
import {
  compareItemKey, insertItem, type ItemKey, itemAt, itemKeyText, inOpenOrder, itemList, ItemRole, itemsInOrder, type OpenItem, type OpenItems, openItemsOf, sameItemKey,
  type ItemSite, ItemSiteTag, siteRole, waitSite,
} from "./state/items.js";
export {
  compareItemKey, insertItem, type ItemKey, itemAt, itemKeyText, inOpenOrder, itemList, ItemRole, itemsInOrder, type OpenItem, type OpenItems, openItemsOf, sameItemKey,
  type ItemSite, waitSite,
};
export { openItemAttachedTo, openItemPassive, siteHost, siteMapHost, sitePassive, siteRole, siteView, type SiteView, ItemSiteTag } from "./state/items.js";
export { orderedFilter, orderedFind, orderedGetD, orderedInsertIfNew, orderedMapValues, orderedModify, orderedSelect, orderedValues, orderedMaxKey, orderedMinKey };
// The closure's unit keys and keyed maps reach the step through this hub, as `Kernel.State` re-exports them (guard 15).
export {
  breadthUnitKey, childScope, compareIssue, compareOccurrenceId, compareScopeOccurrenceId, compareScopeSlot, compareUnitKey,
  committedOrdinal, type FreshIssue, freshIssue, occurrenceAnchor, tokenUnit,
  type Issue, issueNumber, freshIssueOf, issuerLead, issuerText, occurrenceId, pushUnit, rootScope, type UnitRoot, type UnitStep, UnitStepTag, occurrenceIdParts, occurrenceIdScope, sameIssuerFields, sameUnitKey, scopeEncloses, scopeHead, scopeParent, scopeSegments,
  type UnitKey, unitRoot, UnitRootTag, calledBy, calledInstanceId, type InstanceName, instanceText, instanceTextWith, renameInstanceName, type OccurrenceName,
  compareOccurrenceName, compareInstanceName, ActivationRole, type OccurrenceId, type OccurrenceKey, roleRank, sameInstanceName, type NamedRole, roleMember, spelledRole,
  activationRoleIsBody, activationRoleIsElement, activationRoleIsFlowNode, activationRoleIsJob, activationRolePublished,
  activationRoleSharesCounter,
  activationRoleSpelled,
} from "./state/key.js";
export {
  type ActivationSlot, type ClaimSlot, ClaimSlotTag, compareActivationSlot, compareClaimSlot, compareIssuePlace, compareOccurrenceKey, committedScope, finishUnit, idleUnit, type Issued, type IssuingUnit,
  type IssueTable, issueNotAfter, issuerOf, type ListenerHolder, ListenerHolderTag, listenerKey, occurrenceFresh, positionOutsideIssueTable, positionUnit, offerBase, offerUnit, readyUnit, scopeFresh, seedUnit,
} from "./state/issue.js";
export {
  type OrderedMap, orderedAny, orderedCount, orderedEntries, orderedErase, orderedGet, orderedHas, orderedInsert, orderedPut, orderedSize, orderedTake,
  orderedKeyAbove, orderedKeyBelow,
} from "./state/occurrence.js";
export {
  type Answer, AnswerTag, type Answers, answerTo, type HostAnswer, HostAnswerTag, type HostRequest, HostRequestTag, type ListenerAnswer, ListenerAnswerTag,
  listenerAnswer, listenerAnswers, ListenerEvent, type ListenerRequest, sameKey, scriptAnswers, type ScriptRequest, valueIdentical,
  type VariableOp, VariableOpTag,
} from "./state/request.js";
import {
  committed, type Failure, failed, failedWith, FailureTag, haltCode, haltFailure, HaltTag, locatedFailure, type StepFailure, rollBack, type RecordedFailure, recorded, requested, type Result, SemanticCause,
  semanticFailure,
} from "./state/failure.js";
export {
  committed, type Failure, failed, failedWith, FailureTag, haltCode, haltFailure, HaltTag, locatedFailure, type StepFailure, rollBack, type RecordedFailure, recorded, requested, type Result, SemanticCause,
  semanticFailure,
};
import { InstanceStatus, type Signal, SignalTag } from "./state/signal.js";
export {
  activityOutputs, completeSignal, InstanceStatus, instanceStatusEndMark, instanceStatusIsRunning, instanceStatusName, type Outputs, OutputsTag, outputValues, type Signal, SignalTag,
  WriteRule, type Writer,
} from "./state/signal.js";

/** Record the Error that began the handler the root now ends with, or that none did: the one writer of `handledError`. */
/**
 * The unit `state` issues under: the running micro-step's, the seed's between micro-steps (Lean's `State.issuing`).
 * Declared beside `State`, not in `state/issue.ts`, since Lean's `Kernel.State.Issue` sits below `Kernel.State`.
 */
export function issuerUnit(state: State): UnitKey {
  return state.issuing?.unit ?? seedUnit;
}

/**
 * The issuer of the micro-step of `unit` that starts on `state`: its run ordinal in the closure is the number of
 * transitions the closure journalled before it, since every unit that ran journalled one (`journalDraft`).
 */
export function issuerFor(state: State, unit: UnitKey): IssuingUnit {
  return issuerOfRun(unit, orderedSize(state.transitions));
}

export function handling(state: State, failure: InstanceFailure | null): State {
  return { ...state, handledError: failure };
}

/** Record that an interrupting Event Sub-Process ended the work in `scope`: the one writer of `interrupted`. */
export function interrupt(state: State, scope: ScopeOccurrenceId): State {
  return { ...state, interrupted: orderedInsert(state.interrupted, scope, true, compareScopeOccurrenceId) };
}

/**
 * Lean's `State.carryUnoffered`: hand `carried` and after it the micro-step's writes no stage offered yet to a later
 * dispatch point, and mark them offered, so `conclude` does not offer them first: a raising listener's raise
 * (`raiseCarrying`) and an interrupting catcher that begins at once (`feature/propagation.ts`), whose begin offers them.
 * CIB delays such a write's dispatch to the catcher's activity start, after the catch removed the event scope it
 * interrupts or cancels (`VariableListenerInvocationListener.java:74-80`, `PvmAtomicOperationActivityStart.java:30-34`).
 */
export function carryUnoffered(state: State, carried: readonly WriteEvent[]): readonly [State, WriteEvent[]] {
  return [{ ...state, draft: { ...state.draft, offered: state.writes.length } }, [...carried, ...state.writes.slice(state.draft.offered)]] as const;
}

/**
 * Lean's `State.raiseCarrying`: queue the raise of `event` from `origin` carrying, after the writes `origin` already
 * carries (a begin's carried ones), the micro-step's writes no stage offered yet (`carryUnoffered`): the raise offers
 * them once its catch is decided (`signalRun`). A raising listener reaches no dispatch point of its own, and CIB offers
 * its writes first at the catcher's begin, after the catch removed the thrower's event scope (R-18's witness 6).
 */
export function raiseCarrying(state: State, event: Raised, origin: Origin): State {
  const [marked, offers] = carryUnoffered(state, origin.offers ?? []);
  return signal(marked, { tag: SignalTag.Raise, event, origin: { ...origin, offers } });
}

/** Mark the occurrence `id` as one whose end listeners raised (`State.endRaised`). */
export function markEndRaised(state: State, id: OccurrenceId): State {
  return { ...state, endRaised: orderedInsert(state.endRaised, id, true, compareOccurrenceId) };
}

export interface State {
  readonly instanceId: string;
  readonly status: InstanceStatus;
  /** Lean's `scopeMap` through its list view `State.scopes`: in key order, which readers look up or filter, never order by. */
  readonly scopes: ScopeMap;
  /** Lean's `occurrenceMap`: read by key or filtered, its list view (`occurrenceList`) taken in key order, never ordered by. */
  readonly occurrences: OccurrenceMap;
  /**
   * The running micro-step's batch: the tokens it queued, in order; `queueBatch` moves them into `queuedTokens` (DC4).
   * Named for the batch, so no read can take it for the closure's queue (`allTokens` reads both).
   */
  readonly batchTokens: readonly Token[];
  /** The closure's queued tokens, each keyed by the unit that queued it and its index in its batch; empty at commit. */
  readonly queuedTokens: OrderedMap<UnitKey, Token>;
  /**
   * Each scope occurrence's own variables, keyed by (scope occurrence, name) (DC25, DC21): content, with no order of
   * entry, each set keyed by name (`Variables`).
   */
  readonly variables: OrderedMap<ScopeOccurrenceId, Variables>;
  readonly openItems: OpenItems;
  /** The next item ordinal of each occurrence that opened an item, advanced at commit (DC12), pruned with it. */
  readonly itemOrdinals: OrderedMap<OccurrenceId, number>;
  /** The next ordinal of each element in each scope occurrence that entered one, advanced at commit, pruned with it. */
  readonly scopeOrdinals: OrderedMap<ScopeSlot, number>;
  /** The next ordinal of each element in each scope occurrence that issued an occurrence of it, likewise. */
  readonly occurrenceOrdinals: OrderedMap<ScopeSlot, number>;
  /**
   * The running micro-step's unit, whose issues are its fresh issues, and the index of its next issue (DC12): set when a
   * micro-step begins (`microStep`; `offerParked` for an offer it computes first) and reset when it concludes. Between
   * micro-steps Lean's reads the seed's key, which no micro-step runs under; this one reads `null`, which `issue` reads as
   * the seed's, so a state carries no unit key between micro-steps.
   */
  readonly issuing: IssuingUnit | null;
  readonly issueNext: number;
  /**
   * Every identity issued in the closure in progress, with the slot it takes its committed ordinal in and its issuer:
   * written at issue, emptied by the commit's compaction, which renames each to its ordinal (`step/commit.ts#compact`).
   * Empty at commit.
   */
  readonly issued: IssueTable;
  readonly activations: OrderedMap<ActivationSlot, number>;
  /**
   * `nextOrder` when the closure in progress began (`step.ts`'s `onRunning`), the closure stamp of every record it
   * completes (`Compensable.closure`): records of one closure share it, and a later closure's is greater whenever an
   * earlier one completed a record, since a record's completion is an order position the commit numbers from `nextOrder`
   * (DC13).
   */
  readonly completionBase: number;
  /**
   * The counter of issued order positions (DC13): an open item's `position` and a compensation record's `completion` are
   * the running unit's issues in the position slot (`issuePosition`), numbered from here at commit in the closure's
   * position order, which advances it.
   */
  readonly nextOrder: number;
  readonly logicalTimeMs: number;
  /** The running micro-step's batch of signals, in order; moved into `queuedSignals` like `batchTokens`. */
  readonly batchSignals: readonly Signal[];
  /** The closure's queued signal batches, each signal keyed like a queued token; empty at commit (DC2, DC4). */
  readonly queuedSignals: OrderedMap<UnitKey, Signal>;
  /** Every variable write since the last drain, same-value writes included: `Step` hands them to `Hooks.written`. */
  readonly writes: readonly WriteEvent[];
  /**
   * The variables the closure in progress wrote for its transaction alone (`Writer.transients`), a scope occurrence and a
   * name of its own variables each, absent for none. `variables` binds them, so conditions and expressions read them, until
   * the commit drops them (`state/variables.ts#dropTransients`), as CIB keeps a transient variable in its scope's store and
   * never inserts it (`VariableInstanceEntity.java:141-152`). An entry whose scope occurrence is gone names nothing, since no
   * key is issued twice.
   */
  readonly transients?: readonly (readonly [ScopeOccurrenceId, string])[];
  /** The running micro-step's broadcast intents, in the order it made them; moved into `outboxes` like `batchTokens`. */
  readonly batchIntents: readonly BroadcastIntent[];
  /** The intents of the closure's micro-steps, keyed by the unit that made each batch; empty at commit (DC4). */
  readonly outboxes: OrderedMap<UnitKey, readonly BroadcastIntent[]>;
  readonly slots: FeatureSlots;
  /** Present exactly when `status` is `failed`. */
  readonly failure: InstanceFailure | null;
  /**
   * The Error that began the interrupting Event Sub-Process the root scope occurrence ends with, where its end ends the
   * instance (`ctxInterruptionEndsInstance`): the instance fails with it once the handler completes, which may be in a later input.
   * Written with the clearing of the root (`handling`), so it belongs to the handler that stands.
   */
  readonly handledError: InstanceFailure | null;
  /**
   * The scope occurrences an interrupting Event Sub-Process cleared and runs in (`interrupt`): the Activity that owns one
   * is Failing or Terminating from then on (BPMN 2.0.2 §13.3.2), so it never completes. Dropped with the scope occurrence,
   * like its variables.
   */
  readonly interrupted: OrderedMap<ScopeOccurrenceId, true>;
  /**
   * The occurrences whose end listeners raised (`markEndRaised`): a removal that cancels one leaves it out of
   * `Draft.cancelled`, so its end listeners do not run again, as CIB runs only its built-in ones then
   * (`PvmExecutionImpl.java:362-368`, `AbstractEventAtomicOperation.java:41-43`). Dropped with the occurrence.
   */
  readonly endRaised: OrderedMap<OccurrenceId, true>;
  /** The occurrence facts of a committed input, in run order (`orderJournal`); empty while the closure runs. */
  readonly journal: readonly Transition[];
  /**
   * A committed input's broadcast intents in run order (`orderJournal`), which a host publishes as the input's own; empty
   * while the closure runs.
   */
  readonly intents: readonly BroadcastIntent[];
  /** The transitions of the closure in progress, each keyed by the unit that ran it; empty at commit (DC4). */
  readonly transitions: OrderedMap<UnitKey, Transition>;
  /** Lean's offer index (DC21, DC29): the offers among `transitions` under each round-0 offer unit (`offerCounted`). */
  readonly offerRounds: OrderedMap<UnitKey, number>;
  readonly draft: Draft;
  /**
   * Lean's busy index (DC21, DC29): each scope occurrence's multiplicity in `busyEntries`, no entry for zero. Written with
   * the entries it counts, only by the State layer and `step`; the commit's renaming (`renameTouched`) recounts it or moves
   * it at the entries the closure touched, and the host's decode recounts it (`recountBusy`).
   */
  readonly busyCount: OrderedMap<ScopeOccurrenceId, number>;
  /** Lean's `State.idled` (`idleReport`): what `step/idle.ts` indexes; at commit only the seed unit's, in `idleSeed` (`idleSeedOf`). */
  readonly idled: OrderedMap<UnitKey, OrderedMap<ScopeOccurrenceId, true>>;
  readonly idleSeed: OrderedMap<ScopeOccurrenceId, true>;
  /** Lean's `State.tokensIn`: the keys of the queued tokens under the scope occurrence each keeps busy; empty at commit. */
  readonly tokensIn: TokenIndex;
  /** Lean's owner index `State.owners` (DC21), written by the State layer, rebuilt or moved by `renameTouched`, rebuilt on decode. */
  readonly owners: OwnerIndex;
  /** Lean's attachment index `State.attached` (DC21), written by the State layer, rebuilt or moved by `renameTouched`, rebuilt on decode. */
  readonly attached: AttachedIndex;
  /** Lean's element index `State.elements` (DC21), written by the State layer, rebuilt or moved by `renameTouched`, rebuilt on decode. */
  readonly elements: ElementIndex;
  /**
   * Lean's reach index `State.reachIn` (DC21), written by the State layer and the step, recounted or moved by
   * `renameTouched`, recounted on decode.
   */
  readonly reachIn: ReachIndex;
  /**
   * Lean's `State.reporting`: the running micro-step's reach reports (`reachReported`), each one cons, written only by
   * the State layer; the closure reads them once after each micro-step and empties them, as the commit does.
   */
  readonly reporting: ReportList;
  /**
   * Lean's `State.offerSeed`: the scope occurrences of the arrivals the last commit renamed (`renameTouched`), whose join
   * slots the next closure offers again beside its first unit's reports; every parked one's on decode (`restoreIndexes`).
   */
  readonly offerSeed: ReportList;
  /** Lean's called-instance index `State.calledIn` (DC21, DC24): how many standing scope occurrences call each name. */
  readonly calledIn: CalledIndex;
  /** Lean's `State.leftInstances`: the called instances the closure's scope removals left, read by the commit's prune; emptied at commit. */
  readonly leftInstances: LeftInstances;
  /**
   * Lean's reference index `State.refs` (DC21): each occurrence's identity under its public key (`keyOf`), written with
   * the occurrences by the State layer, rebuilt or moved by `renameTouched`, rebuilt on decode.
   */
  readonly refs: RefIndex;
}

/** Lean's `RefIndex` (`State.refs`): an occurrence's identity under its public key, which no two occurrences share. */
export type RefIndex = OrderedMap<OccurrenceKey, OccurrenceId>;


export type Outcome = Result<State>;

// State operations

/**
 * `bindings` with only the last binding of each name, where that binding stands: a variable set holds one value per
 * name, as a Data Association's copy replaces its target's value (BPMN 2.0.2 §10.4.2) and CIB keys a scope's variables
 * by name (`VariableStore.java:39`), so a name bound twice keeps the value bound last (#147).
 */
export function keyed(bindings: readonly Binding[]): readonly Binding[] {
  const kept: Binding[] = [];
  for (let index = bindings.length - 1; index >= 0; index -= 1) {
    const binding = bindings[index] as Binding;
    if (!kept.some(([name]) => name === binding[0])) kept.unshift(binding);
  }
  return kept;
}

export const root: ScopeOccurrenceId = rootScope;

/**
 * Lean's `State.startWrites`: the variable events of a fresh instance's `bindings` at its root, in their order: a name's
 * first binding creates it and a later one updates it, as CIB's `setVariable` raises them
 * (`VariableListenerInvocationListener.java:41-48`).
 */
export function startWrites(bindings: readonly Binding[]): WriteEvent[] {
  const seen = new Set<string>();
  return bindings.map(([name]) => {
    const kind = seen.has(name) ? VariableEvent.Update : VariableEvent.Create;
    seen.add(name);
    return { scope: root, name, kind };
  });
}

/**
 * A fresh process instance: one root scope occurrence with the given variables (`variablesOfBindings`), and its own
 * instance record in the draft, so the start's first micro-step publishes it. Their variable events (`startWrites`) are
 * pending in `writes`, which the start Event's begin offers (`step/begin.ts#offerDelayed`): CIB raises one for each
 * variable `setVariables` sets on the fresh instance (`PvmExecutionImpl.java:278-295`), delays it on the process instance
 * (`PvmExecutionImpl.java:1999-2012`) and dispatches it at the start Event's activity start
 * (`PvmAtomicOperationActivityStart.java:30-34`, CIB-INT-0100).
 */
export function initial(instanceId: string, variables: readonly Binding[], businessKey: string | null = null): State {
  return {
    instanceId,
    status: InstanceStatus.Running,
    scopes: insertScope(null, { id: root, element: null, position: 0, occurrence: null, calledInstance: null, frame: false }),
    occurrences: null,
    batchTokens: [],
    queuedTokens: null,
    variables: orderedInsert(null, root, variablesOfBindings(variables), compareScopeOccurrenceId),
    openItems: null,
    itemOrdinals: null,
    scopeOrdinals: null,
    occurrenceOrdinals: null,
    issuing: null,
    issueNext: 0,
    issued: null, activations: null,
    completionBase: 1,
    nextOrder: 1,
    logicalTimeMs: 0,
    batchSignals: [],
    queuedSignals: null,
    writes: startWrites(variables),
    batchIntents: [],
    outboxes: null,
    slots: {
      parked: null, parkedIndex: null, parkedBy: null, touchedBodies: null,
      held: null,
      multiInstances: null,
      compensation: { retained: null, runs: null, holders: null, resumes: null, triggers: null, touchedRuns: null, touchedRetained: null, retainedIn: null },
      instances: orderedInsert(null, root, { businessKey, definition: null }, compareScopeOccurrenceId),
    },
    failure: null,
    handledError: null,
    interrupted: null,
    endRaised: null,
    journal: [],
    intents: [],
    transitions: null, offerRounds: null,
    draft: { ...emptyDraft, instances: [{ processInstanceId: instanceId, definition: null, businessKey, caller: null }],
      ...writesField(entryFacts(instanceScope(instanceId), instanceSource(instanceId), null, variableList(variablesOfBindings(variables)))) },
    busyCount: null,
    idled: null, idleSeed: null, tokensIn: null, owners: null, attached: null, elements: null, reachIn: null, reporting: null, offerSeed: null, calledIn: null, leftInstances: null, refs: null,
  };
}

/** Lean's `List ScopeOccurrenceId` of `State.reporting`, as cons cells, so a report is one allocation. */
export type ReportList = Readonly<{ scope: ScopeOccurrenceId; rest: ReportList }> | null;

/**
 * Lean's `State.reachReported`: the reports once a writer changes the reach entries of `scopes` and the records `ids`,
 * `scopes ++ ids.map scope ++ reporting` in Lean's order: every record's scope occurrence, parked or not; none while no
 * arrival is parked. The scopes are read only when one is, as Lean's inline definition evaluates them only there.
 */
export function reachReported(
  state: State, scopes: () => readonly ScopeOccurrenceId[], ids: readonly OccurrenceId[] = [],
): ReportList {
  let list = state.reporting;
  if (state.slots.parked === null) return list;
  for (let at = ids.length - 1; at >= 0; at -= 1) list = { scope: occurrenceIdScope(ids[at]!), rest: list };
  const listed = scopes();
  for (let at = listed.length - 1; at >= 0; at -= 1) list = { scope: listed[at]!, rest: list };
  return list;
}

export function emit(state: State, flows: readonly FlowId[], scope: ScopeOccurrenceId, source: FlowSource | null): State {
  const tokens = flows.map((flow): Token => ({ tag: TokenTag.Flow, flow, scope, source }));
  const entries = tokens.flatMap(tokenReach);
  return { ...state, batchTokens: [...state.batchTokens, ...tokens], busyCount: busyMark(state.busyCount, tokens.map((token) => token.scope)),
    reachIn: reachMark(state.reachIn, entries), reporting: reachReported(state, () => entries.map(([at]) => at)) };
}

/**
 * Defer the begins `requests` onto the work stack, the first on top: above every token queued before them, so under
 * `declarationDepthFirst` each begins, and runs to its next wait, join or end, before the next.
 */
export function deferBegins(state: State, requests: readonly BeginRequest[]): State {
  const deferred = requests.map((request): Token => ({ tag: TokenTag.Begin, request, scope: request.scope })).reverse();
  return { ...state, batchTokens: [...state.batchTokens, ...deferred], busyCount: busyMark(state.busyCount, deferred.map((token) => token.scope)) };
}

/**
 * Lean's `State.issue`, the one issuer of every identity inside a closure (DC12): the running unit's next issue, recorded
 * in the issue table with the slot it takes its committed ordinal in at commit.
 */
export function issue(state: State, slot: ClaimSlot): readonly [State, Issue] {
  const issuer = state.issuing ?? issuerFor(state, seedUnit);
  const fresh: Issue = freshIssueOf(issuer.lead, state.issueNext);
  const issued = orderedInsert(state.issued, fresh, { slot, unit: issuer.unit }, compareIssue);
  return [{ ...state, issueNext: state.issueNext + 1, issued }, fresh];
}

/** Lean's `State.issuePosition`: a fresh order position, the running unit's next issue in the position slot (DC13). */
export function issuePosition(state: State): readonly [State, Issue] {
  return issue(state, { tag: ClaimSlotTag.Position });
}

/**
 * A fresh key for an occurrence of `element` issued in `scope`: the running unit's next issue, which the commit renames
 * to the next ordinal of its (scope occurrence, element) counter. The one issuer of occurrence keys (KD1, DC12). The issue
 * comes beside the key, so a caller that needs the key's ordinal does not read it back from the key's text.
 */
export function issueOccurrence(state: State, scope: ScopeOccurrenceId, element: ElementId): readonly [State, OccurrenceId, Issue] {
  const [issued, ordinal] = issue(state, { tag: ClaimSlotTag.Occurrence, slot: { parent: scope, element } });
  return [issued, occurrenceId(scope, element, ordinal), ordinal];
}

export function signal(state: State, next: Signal): State { return signalAll(state, [next]); }

/** `signal` for each of `next` in turn, in one copy of the batch: a loop queues thousands at once. */
export function signalAll(state: State, next: readonly Signal[]): State { return { ...state, batchSignals: [...state.batchSignals, ...next] }; }

/**
 * Lean's `State.allTokens`: every queued token, the closure's queued content and the running micro-step's batch. A
 * membership view, read only as a multiset: its order is the map's key order, which is no order of entry (KD7).
 */
export function allTokens(state: State): readonly Token[] {
  return [...orderedEntries(state.queuedTokens).map(([, token]) => token), ...state.batchTokens];
}

/**
 * Lean's `State.queueBatch`: the running micro-step's batches under its unit key `unit` (DC4), each token keyed by its
 * batch index, each signal by its place among the ungrouped ones unless `grouped` gives it a root of its own
 * (`finishKey`, DC30), the intents as one entry. A grouped signal takes no place, since which unit of a closure queues it
 * depends on the schedule and the keys of the signals behind it must not. A token queued over another under its key
 * unmarks the one it replaces from `busyCount`, `tokensIn` and `reachIn`.
 */
export function queueBatch(state: State, unit: UnitKey, grouped: (index: number) => UnitKey | null = () => null): State {
  let { queuedTokens, busyCount, idled, tokensIn, reachIn } = state; // each token goes in the one descent that finds the token it replaces
  const unmarked: ReachEntry[] = [];
  state.batchTokens.forEach((token, index) => {
    const key = tokenUnit(unit, index);
    const [queued, replaced] = orderedPut(queuedTokens, key, token, compareUnitKey);
    queuedTokens = queued;
    tokensIn = tokensAdd(tokensReplaced(tokensIn, replaced?.scope, key), token.scope, key);
    if (replaced === undefined) return;
    [busyCount, idled, reachIn] = [busyUnmark(busyCount, [replaced.scope]), idleReport(idled, issuerUnit(state), [replaced.scope]), reachUnmark(reachIn, tokenReach(replaced))];
    unmarked.push(...tokenReach(replaced));
  });
  let { queuedSignals } = state;
  let place = 0;
  state.batchSignals.forEach((next, index) => {
    const root = grouped(index);
    queuedSignals = orderedInsert(queuedSignals, root ?? signalUnit(unit, place), next, compareUnitKey);
    if (root === null) place += 1;
  });
  return {
    ...state, queuedTokens, busyCount, idled, tokensIn, reachIn, reporting: reachReported(state, () => unmarked.map(([at]) => at)),
    queuedSignals,
    outboxes: state.batchIntents.length === 0 ? state.outboxes : orderedInsert(state.outboxes, unit, state.batchIntents, compareUnitKey),
    batchSignals: [], batchTokens: [], batchIntents: [],
  };
}

/** Lean's `State.scopeOf?`: the standing scope occurrence keyed `id`, by one lookup in the map (DC21). */
export function scopeOf(state: State, id: ScopeOccurrenceId): ScopeOccurrence | null {
  return orderedGet(state.scopes, id, compareScopeOccurrenceId) ?? null;
}

/** Whether `scope` is the root of a called process instance, which hides its caller's variables. */
export function calledRoot(state: State, scope: ScopeOccurrenceId): boolean {
  return (scopeOf(state, scope)?.calledInstance ?? null) !== null;
}

/** Lean's `State.ownedBy`: the scope occurrences `owner` owns, in key order, read off the owner index (DC21). */
export function ownedBy(state: State, owner: OccurrenceId): ScopeOccurrence[] { return ownedIn(state.owners, state.scopes, owner); }

/**
 * The local or child scope occurrence an occurrence `host` owns, when its inputs or its Scope gave it one. A called
 * instance's root belongs to the callee and is never the host's own.
 */
export function localScope(state: State, host: OccurrenceId): ScopeOccurrenceId | null {
  return ownedBy(state, host).find((entry) => entry.calledInstance === null)?.id ?? null;
}

/**
 * The scope occurrence an occurrence `host` reads from and writes outward from: its own scope (`localScope`), so its
 * input-mapped locals are visible (`PvmExecutionImpl.java:1304-1318`), otherwise `scope`, the enclosing one.
 */
/**
 * Lean's `State.callerFrame`: the scope occurrence a raise that reaches the called root `root`, standing in `parent`,
 * writes from for its Call: the Call's own (`ownScope`), as its normal return writes, since CIB passes a raised Call's
 * outputs and sets its boundary's catch variables on the Call's execution (`OutputVariablesPropagator.java:42`,
 * `BpmnExceptionHandler.java:146-149`).
 */
export function callerFrame(state: State, root: ScopeOccurrence, parent: ScopeOccurrenceId): ScopeOccurrenceId {
  return root.occurrence === null ? parent : ownScope(state, root.occurrence, parent);
}

export function ownScope(state: State, host: OccurrenceId, scope: ScopeOccurrenceId): ScopeOccurrenceId {
  return localScope(state, host) ?? scope;
}

/** Whether the scope occurrence `scope` stands. */
export function stands(state: State, scope: ScopeOccurrenceId): boolean {
  return scopeOf(state, scope) !== null;
}

/**
 * The root of the process instance `scope` belongs to: the nearest called-instance root, else the process root. The
 * search climbs `scope`'s key while its scope occurrences stand.
 */
export function instanceRoot(state: State, scope: ScopeOccurrenceId): ScopeOccurrenceId {
  for (let current = scope; current !== root; current = scopeParent(current) ?? root) {
    if (calledRoot(state, current)) return current;
    if (!stands(state, current)) return root;
  }
  return root;
}

/**
 * Whether nothing remains in `scope`, read from the busy index as the content it summarizes (DC29): Lean's `idle`, equal
 * to the absence of `scope` from `busyEntries` (`state/rename.ts`) wherever the index counts them (`Laws.State.idle_busyScopes`).
 */
export function idle(state: State, scope: ScopeOccurrenceId): boolean {
  return (orderedGet(state.busyCount, scope, compareScopeOccurrenceId) ?? 0) === 0;
}

/**
 * The entries a micro-step's scans run over: tokens, occurrences, open items, scope occurrences and queued signals.
 * `Step.closureWorkBound` sums it over a closure's micro-steps.
 */
export function entryCount(state: State): number {
  return state.batchTokens.length + orderedSize(state.queuedTokens) + orderedSize(state.occurrences) + orderedSize(state.openItems) +
    orderedSize(state.scopes) + state.batchSignals.length + orderedSize(state.queuedSignals);
}

/**
 * Lean's `State.instanceSuspended`: whether the process instance of `scope` is suspended, which every execution of it is,
 * as CIB suspends an instance's executions with it.
 */
export function instanceSuspended(state: State, scope: ScopeOccurrenceId): boolean {
  const data = orderedGet(state.slots.instances, instanceRoot(state, scope), compareScopeOccurrenceId);
  return data !== undefined && suspensionOf(data) === SuspensionState.Suspended;
}

/**
 * Lean's `State.definitionSuspended`: whether the job definition `definition` of the process instance of `scope` is
 * suspended, which a job created there under it reads (R-31, `openKindCreated`).
 */
export function definitionSuspended(state: State, scope: ScopeOccurrenceId, definition: JobDefinitionRef): boolean {
  const data = orderedGet(state.slots.instances, instanceRoot(state, scope), compareScopeOccurrenceId);
  return (data?.suspendedDefinitions ?? []).some((held) =>
    held.element === definition.element && held.kind === definition.kind && held.inner === definition.inner);
}

/** The name of the process instance of `scope`. */
export function instanceOf(state: State, scope: ScopeOccurrenceId): InstanceName {
  return scopeOf(state, instanceRoot(state, scope))?.calledInstance ?? state.instanceId;
}

/** Lean's `State.activationCount`: the last activation `slot`'s counter in `state` issued, 0 if it has none. */
export function activationCount(state: State, slot: ActivationSlot): number {
  return orderedGet(state.activations, slot, compareActivationSlot) ?? 0;
}

/**
 * A fresh activation of `element` under `role` in `processInstance`: the running unit's next issue, which the commit
 * numbers on the (process instance, element, role) counter in the closure's issue order (`compact`, KD5), so no hook
 * writes a counter and two units' activations commute.
 */
export function activate(state: State, processInstance: InstanceName, element: ElementId, role: ActivationRole): readonly [State, Issue] {
  return issue(state, { tag: ClaimSlotTag.Activation, slot: { processInstance, element, role } });
}

/**
 * A reservation for `element` in `scope`, numbered on its element's `role` counter: issued and numbered now, begun only when
 * its trigger arrives; a job's anchor (`ActivationRole.Job`) begins only as its job's run completes it. Its key is fresh,
 * so it joins the occurrences without displacing one (`insertIfNew`, so that no state loses a record to it).
 */
export function reserve(
  state: State, element: ElementId, scope: ScopeOccurrenceId, role: ActivationRole = ActivationRole.Element,
  continuation: Continuation = flowContinuation, released: FlowSource | null = null,
): readonly [State, Occurrence] {
  const [keyed, id, ordinal] = issueOccurrence(state, scope, element);
  const [issued, activation] = activate(keyed, instanceOf(state, scope), element, role);
  const occurrence: Occurrence = {
    id,
    element,
    scope,
    activation,
    role,
    position: ordinal,
    continuation,
    incoming: null,
    begun: false,
    released,
  };
  const occurrences = orderedInsertIfNew(issued.occurrences, occurrence.id, occurrence, compareOccurrenceId);
  const refs = orderedHas(issued.occurrences, occurrence.id, compareOccurrenceId) ? issued.refs
    : orderedInsert(issued.refs, keyOf(issued, occurrence), occurrence.id, compareOccurrenceKey);
  return [{ ...issued, occurrences, refs, reporting: reachReported(issued, () => [], [occurrence.id]) }, occurrence];
}

/**
 * Lean's `State.sourceTabled`: whether the commit numbers `source`'s activation where an anchor persists it (`released`): a
 * committed one, or a pending one the issue table holds as an activation (`activate`), as it holds every occurrence's.
 */
export function sourceTabled(state: State, source: FlowSource): boolean {
  return freshIssue(source.activation) === null
    || orderedGet(state.issued, source.activation, compareIssue)?.slot.tag === ClaimSlotTag.Activation;
}

/** Lean's `State.occurrence?`: the occurrence keyed `id`, by one lookup in the map (DC21). */
export function occurrenceOf(state: State, id: OccurrenceId): Occurrence | null {
  return orderedGet(state.occurrences, id, compareOccurrenceId) ?? null;
}

/**
 * Lean's `State.exitOwner?`: the occurrence an Error exit's compensation run in `scope` raises its Error again from, the
 * occurrence owning the scope occurrence, which stands with a cleared interior while the run compensates it.
 */
export function exitOwner(state: State, scope: ScopeOccurrenceId): Occurrence | null {
  const owner = scopeOf(state, scope)?.occurrence ?? null;
  return owner === null ? null : occurrenceOf(state, owner);
}

/** Lean's `State.exitOrigin`: where an Error exit's re-raise starts, its owner throwing it as the host, toward `decided`. */
export function exitOrigin(owner: Occurrence, decided: DecidedCatch): Origin {
  return { element: owner.element, scope: owner.scope, activation: owner.activation, thrower: owner.id, host: owner.id, patch: [], decided };
}

/** The public key of an occurrence. */
export function keyOf(state: State, occurrence: Occurrence): OccurrenceKey {
  return {
    processInstanceId: instanceOf(state, occurrence.scope),
    element: occurrence.element,
    activation: occurrence.activation,
    role: occurrence.role,
  };
}

/**
 * Lean's `State.parentKey`: the public key of the occurrence that owns the nearest scope occurrence from `scope` outward,
 * `null` once the search reaches its process instance's root or a scope occurrence that no longer stands.
 */
export function parentKey(state: State, scope: ScopeOccurrenceId): OccurrenceKey | null {
  for (let current = scope; current !== root; current = scopeParent(current) ?? root) {
    const entry = scopeOf(state, current);
    if (entry === null || entry.calledInstance !== null) return null;
    const owner = entry.occurrence === null ? null : occurrenceOf(state, entry.occurrence);
    if (owner !== null) return keyOf(state, owner);
  }
  return null;
}

/**
 * Lean's `State.scopeSource`: the source of a write made for the scope occurrence `scope`, the occurrence that owns the
 * nearest scope occurrence from it outward (`parentKey`), else its process instance.
 */
export function scopeSource(state: State, scope: ScopeOccurrenceId): WriteSource {
  const owner = parentKey(state, scope);
  return owner === null ? { tag: WriteSourceTag.Instance, name: instanceOf(state, scope) } : { tag: WriteSourceTag.Occurrence, key: owner };
}

/**
 * Lean's `State.occurrenceSource`: the source of a write the occurrence `id` makes; `scopeSource` of its scope occurrence
 * where it no longer stands, so naming a source refuses nothing.
 */
export function occurrenceSource(state: State, id: OccurrenceId): WriteSource {
  const occurrence = occurrenceOf(state, id);
  return occurrence === null ? scopeSource(state, occurrenceIdScope(id)) : { tag: WriteSourceTag.Occurrence, key: keyOf(state, occurrence) };
}

/** Lean's `State.refsOf`: the reference index of `state`'s occurrences, built in one pass, what the bulk renaming writes. */
export function refsOf(state: State): RefIndex {
  return orderedEntries(state.occurrences).reduce<RefIndex>((refs, [, occurrence]) =>
    orderedInsert(refs, keyOf(state, occurrence), occurrence.id, compareOccurrenceKey), null);
}

/** Lean's `State.refsErase`: `refs` without the public key in `state` of the record under `id`, if one stands. */
export function refsErase(state: State, refs: RefIndex, id: OccurrenceId): RefIndex {
  const occurrence = orderedGet(state.occurrences, id, compareOccurrenceId);
  return occurrence === undefined ? refs : orderedErase(refs, keyOf(state, occurrence), compareOccurrenceKey);
}

/** The writes `source`, a draft or a transition, holds. */
export function writeFacts(source: Readonly<{ writes?: readonly WriteFact[] }>): readonly WriteFact[] {
  return source.writes ?? [];
}

const writesField = (writes: readonly WriteFact[]): { writes?: readonly WriteFact[] } => writes.length === 0 ? {} : { writes };
const instanceScope = (name: InstanceName): ScopeName => ({ tag: ScopeNameTag.Instance, name });
const instanceSource = (name: InstanceName): WriteSource => ({ tag: WriteSourceTag.Instance, name });

/** Lean's `entryFacts`: the journal facts of `bindings` entering the scope `scope` names, whose own variables were `held`. */
export function entryFacts(scope: ScopeName, source: WriteSource, held: Variables, bindings: readonly Binding[]): WriteFact[] {
  return bindings.map(([name, value]) =>
    ({ scope, name, kind: orderedHas(held, name, compareStrings) ? VariableEvent.Update : VariableEvent.Create, value, source }));
}

/**
 * Lean's `State.instanceIndex?`: the zero-based index of the Multi-Instance instance whose scope occurrence is `scope`,
 * with its body's key: the item the body's run lists as running there (`runActiveIndex`), so from the `setRun` that
 * records its begin until the `runFill` that counts it. `null` for any other scope occurrence, a compensation context in
 * the body's scope included.
 */
function instanceIndex(state: State, scope: ScopeOccurrenceId): readonly [OccurrenceKey, number] | null {
  const parent = scopeParent(scope);
  const body = parent === null ? null : scopeOf(state, parent)?.occurrence ?? null;
  if (body === null) return null;
  const run = orderedGet(state.slots.multiInstances, body, compareOccurrenceId);
  const index = run === undefined ? null : runActiveIndex(run, scope);
  const owner = occurrenceOf(state, body);
  return index === null || owner === null ? null : [keyOf(state, owner), index];
}

/**
 * Lean's `State.scopeName?`: what publication calls the standing scope occurrence `scope`, the one naming `publish.ts` and
 * the journal's writes share. `null` where its owner is gone or nothing names it, as for an instance its run does not
 * list yet.
 */
export function scopeNamed(state: State, scope: ScopeOccurrence): ScopeName | null {
  if (scope.calledInstance !== null || scope.element === null) return instanceScope(instanceOf(state, scope.id));
  if (scope.occurrence !== null) {
    const owner = occurrenceOf(state, scope.occurrence);
    return owner === null ? null : { tag: ScopeNameTag.Occurrence, key: keyOf(state, owner) };
  }
  const record = compensationsRestoredIn(state.slots.compensation, scope.id);
  if (record !== null) return { tag: ScopeNameTag.Context, subject: record.occurrence };
  const found = instanceIndex(state, scope.id);
  return found === null ? null : { tag: ScopeNameTag.Item, body: found[0], index: found[1] };
}

/**
 * Lean's `State.scopeName`: `scopeNamed` of the scope occurrence `scope`, its process instance where it has no name, so
 * that recording a write refuses nothing.
 */
function scopeName(state: State, scope: ScopeOccurrenceId): ScopeName {
  const entry = scopeOf(state, scope);
  return (entry === null ? null : scopeNamed(state, entry)) ?? instanceScope(instanceOf(state, scope));
}

/** Lean's `State.recordWrites`: the journal facts `facts` of the running micro-step's writes, a plain edit of the draft. */
export function recordWrites(state: State, facts: readonly WriteFact[]): State {
  return facts.length === 0 ? state : { ...state, draft: { ...state.draft, writes: [...writeFacts(state.draft), ...facts] } };
}

/** Lean's `State.recordDropped`: the running micro-step's dropped firings `facts`, a plain edit of the draft. */
export function recordDropped(state: State, facts: readonly DroppedFact[]): State {
  return facts.length === 0 ? state : { ...state, draft: { ...state.draft, dropped: [...(state.draft.dropped ?? []), ...facts] } };
}

/** Lean's `State.recordDecision`: the running micro-step's decision `fact`, a plain edit of the draft. */
export function recordDecision(state: State, fact: DecisionFact): State {
  return { ...state, draft: { ...state.draft, decisions: [...(state.draft.decisions ?? []), fact] } };
}

/**
 * Lean's `State.recordWrite`: the journal fact that `source` sets `name` in `scope`'s own variables to `value`, or removes
 * it where `value` is null; recorded before the write itself, whose kind it reads off the variables held.
 */
export function recordWrite(state: State, scope: ScopeOccurrenceId, name: string, value: Value | null, source: WriteSource): State {
  const kind = value === null ? VariableEvent.Delete
    : orderedHas(ownVariableSet(state, scope), name, compareStrings) ? VariableEvent.Update : VariableEvent.Create;
  return recordWrites(state, [{ scope: scopeName(state, scope), name, kind, value, source }]);
}

/**
 * Lean's `State.recordOwned`: the journal facts of the scope occurrence the occurrence `owner` is about to enter with
 * `locals`, its own writer: named by its owner, so recorded before it is entered. Like every entry's facts they go to the
 * draft alone, never to `State.writes`, so no Conditional reads them as a write and nothing is released.
 */
export function recordOwned(state: State, owner: Occurrence, locals: readonly Binding[]): State {
  if (locals.length === 0) return state;
  const key = keyOf(state, owner);
  return recordWrites(state, entryFacts({ tag: ScopeNameTag.Occurrence, key }, { tag: WriteSourceTag.Occurrence, key }, null,
    variableList(variablesOfBindings(locals))));
}

/**
 * Lean's `State.recordSnapshot`: the journal facts of the compensation context entered with the snapshot
 * `restored` of `subject`, as `recordOwned`: named before a run holds the context, which is what names it later
 * (`scopeNamed`), and written by `subject`, whose execution CIB copies the variables from
 * (`CompensationUtil.java:110-122`, recorded there when the subject completes).
 */
export function recordSnapshot(state: State, subject: OccurrenceKey, restored: Variables): State {
  return recordWrites(state, entryFacts({ tag: ScopeNameTag.Context, subject }, { tag: WriteSourceTag.Occurrence, key: subject }, null,
    variableList(restored)));
}

/**
 * Lean's `State.bindingFacts`: the journal facts of `bindings` that `source` adds to the variables `scope` holds already
 * (`bindLocals`), read before they are bound and, as `recordOwned`'s, no write a Conditional reads.
 */
export function bindingFacts(state: State, scope: ScopeOccurrenceId, bindings: readonly Binding[], source: WriteSource): WriteFact[] {
  return entryFacts(scopeName(state, scope), source, ownVariableSet(state, scope), bindings);
}

/** The journal fact that `occurrence` started under `parent`, at the moment it begins. */
function recordStart(state: State, occurrence: Occurrence, parent: OccurrenceKey | null, sourceType: string): State {
  const fact: StartedFact = { occurrence: keyOf(state, occurrence), parent, sourceType };
  return { ...state, draft: { ...state.draft, started: [...state.draft.started, fact] } };
}

/** The journal fact that `occurrence` ended. */
export function recordEnd(state: State, key: OccurrenceKey, terminal: Terminal): State {
  return { ...state, draft: { ...state.draft, ended: [...state.draft.ended, [key, terminal] as const] } };
}

/**
 * Begin what `request` names: its reservation, placed in the request's scope, or a fresh occurrence numbered under
 * `role`. A reservation keeps its activation, so an armed subscription's number is its occurrence's number; one keyed
 * in another scope occurrence (an Event Sub-Process start, reserved in the parent) takes the unit's next issue there (DC26).
 * Its published parent is looked up from the scope occurrence it is published in, a compensation handler's being its
 * continuation's (`continuationHome`).
 */
export function beginOccurrence(
  state: State,
  request: BeginRequest,
  role: ActivationRole,
  sourceType: string,
): readonly [State, Occurrence] {
  const parent = parentKey(state, continuationHome(request.continuation) ?? request.scope);
  const reserved = request.reserved === null ? null : occurrenceOf(state, request.reserved);
  let current = state;
  let occurrence: Occurrence;
  if (reserved !== null && occurrenceIdParts(reserved.id).scope === request.scope) { occurrence = reserved; } else if (reserved !== null) {
    const occurrences = orderedErase(state.occurrences, reserved.id, compareOccurrenceId);
    const itemOrdinals = orderedErase(state.itemOrdinals, reserved.id, compareOccurrenceId);
    const unmarked = occurrenceBusy(reserved);
    const indexes = { busyCount: busyUnmark(state.busyCount, unmarked), idled: idleReport(state.idled, issuerUnit(state), unmarked) };
    // Reported whether or not an arrival is parked, as `withoutRecord` reports the record it drops.
    const reporting: ReportList = { scope: occurrenceIdScope(reserved.id), rest: state.reporting };
    const refs = refsErase(state, state.refs, reserved.id);
    const [issued, id] = issueOccurrence({ ...state, occurrences, itemOrdinals, ...indexes, reporting, refs }, request.scope, reserved.element);
    [current, occurrence] = [issued, { ...reserved, id }];
  } else {
    const [keyed, id, ordinal] = issueOccurrence(state, request.scope, request.element);
    const [issued, activation] = activate(keyed, instanceOf(state, request.scope), request.element, role);
    current = issued;
    occurrence = {
      id,
      element: request.element,
      scope: request.scope,
      activation,
      role,
      position: ordinal,
      continuation: flowContinuation,
      incoming: null,
      begun: true,
      released: null,
    };
  }
  const begun: Occurrence = { ...occurrence, scope: request.scope, continuation: request.continuation, incoming: request.incoming, begun: true };
  const reporting = reachReported(current, () => [], [begun.id]);
  const refs = orderedInsert(refsErase(current, current.refs, begun.id), keyOf(current, begun), begun.id, compareOccurrenceKey);
  return [recordStart({ ...current, occurrences: insertOccurrence(current.occurrences, begun), ...busyPut(current, begun), reporting, refs }, begun, parent, sourceType), begun];
}

/**
 * Lean's `State.busyPut` and `State.idlePut`: `occurrence`'s busy entries in place of those of the record under its key,
 * the ones it unmarks reported, written beside the insert of every occurrence that begins.
 */
function busyPut(state: State, occurrence: Occurrence): Pick<State, "busyCount" | "idled"> {
  const replaced = orderedGet(state.occurrences, occurrence.id, compareOccurrenceId);
  const unmarked = replaced === undefined ? [] : occurrenceBusy(replaced);
  return { busyCount: busyUnmark(busyMark(state.busyCount, occurrenceBusy(occurrence)), unmarked), idled: idleReport(state.idled, issuerUnit(state), unmarked) };
}

/** Start a reservation's occurrence where it stands: the journal fact only. */
export function startReserved(state: State, occurrence: Occurrence, sourceType: string): readonly [State, Occurrence] {
  if (occurrence.begun) return [state, occurrence];
  const begun: Occurrence = { ...occurrence, begun: true };
  const reporting = reachReported(state, () => [], [begun.id]);
  return [recordStart({ ...state, occurrences: insertOccurrence(state.occurrences, begun), ...busyPut(state, begun), reporting }, begun, parentKey(state, occurrence.scope), sourceType), begun];
}

/**
 * A fresh key for an item of `occurrence` in `role`: the running unit's next issue, which the commit renames to the
 * occurrence's next item ordinal (DC12).
 */
export function issueItem(state: State, occurrence: OccurrenceId, role: ItemRole): readonly [State, ItemKey] {
  const [issued, ordinal] = issue(state, { tag: ClaimSlotTag.Item, occurrence });
  return [issued, { occurrence, role, ordinal }];
}

/** Add `item`, an item of `occurrence`, under its own key, replacing an item with that key, and journal that it opened. */
export function putItem(state: State, item: OpenItem, occurrence: Occurrence): State {
  const held = itemAt(state.openItems, item.id);
  const replaced = held === undefined ? [] : openItemBusy(held);
  const idled = idleReport(state.idled, issuerUnit(state), replaced);
  const indexes = itemIndexesMoved(state, item.id, held, item);
  const reporting = reachReported(state, () => [...openItemReach(item), ...openItemReach(held)].map(([at]) => at));
  const draft = { ...state.draft, opened: [...(state.draft.opened ?? []), { occurrence: keyOf(state, occurrence), kind: item.kind }] };
  return { ...state, draft, openItems: insertItem(state.openItems, item), ...indexes, busyCount: busyUnmark(busyMark(state.busyCount, openItemBusy(item)), replaced), idled, reporting };
}

/**
 * An item waiting for the begun `occurrence`, with its key, which a reader of the item just opened looks it up by. Its kind
 * is the one a job created in the occurrence's instance takes (R-31, `openKindCreated`), as every opener's is, so an
 * intermediate Timer catch's Timer under a suspended Timer job definition opens suspended (`JobDeclaration.java:90-104`).
 */
export function openItemKey(state: State, kind: OpenKind, occurrence: Occurrence): readonly [State, ItemKey] {
  const created = openKindCreated((definition) => definitionSuspended(state, occurrence.scope, definition), occurrence.element, kind);
  const [positioned, position] = issuePosition(state);
  const [issued, id] = issueItem(positioned, occurrence.id, ItemRole.Wait);
  return [putItem(issued, { id, position, kind: created, element: occurrence.element, scope: occurrence.scope, site: waitSite }, occurrence), id];
}

/** An item waiting for the begun `occurrence`. */
export function openItem(state: State, kind: OpenKind, occurrence: Occurrence): State {
  return openItemKey(state, kind, occurrence)[0];
}

/**
 * A subscription item for `element` at `site`, with a fresh reservation numbered on the counter the site names
 * (`siteRole`: a job's on its job counter, `openJob`).
 */
export function openSubscription(
  state: State,
  kind: OpenKind,
  element: ElementId,
  scope: ScopeOccurrenceId,
  site: ItemSite,
  released: FlowSource | null = null,
): readonly [State, OpenItem] {
  const created = openKindCreated((definition) => definitionSuspended(state, scope, definition), element, kind);
  const [reserved, occurrence] = reserve(state, element, scope, siteRole(site), flowContinuation, released);
  const [positioned, position] = issuePosition(reserved);
  const [issued, id] = issueItem(positioned, occurrence.id, ItemRole.Subscription);
  const item: OpenItem = { id, position, kind: created, element, scope, site };
  return [putItem(issued, item, occurrence), item];
}

/**
 * Lean's `State.openInstanceJob`: a Multi-Instance instance staged at its generation behind its `asyncBefore` job (R-01):
 * a fresh reservation of `element` on its own counter in the instance's scope occurrence, continuing into the body
 * `body`, and its job at the `Staged` site, the one opener that pairs that phase, site, counter and continuation (hub
 * class H5). Its run begins the reservation (`fireInstance` in `feature/subscriptions.ts`). `priority` is the one its
 * creator evaluated (`instancePriorities` in `feature/multi-instance.ts`).
 */
export function openInstanceJob(
  state: State, dueMs: number, priority: string | null, element: ElementId, scope: ScopeOccurrenceId, body: OccurrenceId,
): readonly [State, OpenItem] {
  const [reserved, held] = reserve(state, element, scope, ActivationRole.Element, { tag: ContinuationTag.MultiInstance, body });
  const [positioned, position] = issuePosition(reserved);
  const [issued, id] = issueItem(positioned, held.id, ItemRole.Subscription);
  const detail = { phase: { tag: JobPhaseTag.Staged } as const, dueMs, retries: null, failures: 0, ...(priority === null ? {} : { priority }), cancellable: false, incidentHeld: false };
  const kind = openKindCreated((definition) => definitionSuspended(state, scope, definition), element, { tag: OpenKindTag.Job, detail });
  const item: OpenItem = { id, position, kind, element, scope, site: { tag: ItemSiteTag.Staged } };
  return [putItem(issued, item, held), item];
}

/**
 * Lean's `State.openInstanceAfterJob`: a Multi-Instance instance's `asyncAfter` job (R-04), opened once the instance
 * completed: a fresh reservation of `element` on its job counter in the instance's scope occurrence `scope`, continuing
 * into the body `body`, and its job at the job site in the `Counted` phase, the one opener that pairs that phase, site,
 * counter and continuation (hub class H5). Its run completes the anchor by no flow (`fireJob` in
 * `feature/subscriptions.ts`), whose continuation counts the instance. `priority` is the one its creator evaluated
 * (`instanceCompleted` in `feature/multi-instance.ts`).
 */
export function openInstanceAfterJob(
  state: State, dueMs: number, priority: string | null, element: ElementId, scope: ScopeOccurrenceId, body: OccurrenceId,
): readonly [State, OpenItem] {
  const [reserved, anchor] = reserve(state, element, scope, ActivationRole.Job, { tag: ContinuationTag.MultiInstance, body });
  const [positioned, position] = issuePosition(reserved);
  const [issued, id] = issueItem(positioned, anchor.id, ItemRole.Subscription);
  const detail = { phase: { tag: JobPhaseTag.Counted } as const, dueMs, retries: null, failures: 0, ...(priority === null ? {} : { priority }), cancellable: false, incidentHeld: false };
  const kind = openKindCreated((definition) => definitionSuspended(state, scope, definition), element, { tag: OpenKindTag.Job, detail });
  const item: OpenItem = { id, position, kind, element, scope, site: { tag: ItemSiteTag.Job } };
  return [putItem(issued, item, anchor), item];
}

/**
 * Lean's `State.openHandlerJob`: a Compensation Event Sub-Process's `asyncBefore` job (R-07), stood in its handler context
 * `context`, the scope occurrence `beginHandler` in `feature/compensation.ts` entered for the handler `element` below the
 * run's scope occurrence: a subscription on the handler's job counter there at the job site in the `Handler` phase, the
 * one opener of that phase (hub class H5). Its law takes the context to be entered for the handler (Lean's
 * `JobPhase.Stands`), so the job's run reads the run off the key (`fireJob` in `feature/subscriptions.ts`). `priority` is
 * the one its creator evaluated (`jobPriority` in `hooks.ts`).
 */
export function openHandlerJob(
  state: State, dueMs: number, priority: string | null, element: ElementId, context: ScopeOccurrenceId,
): readonly [State, OpenItem] {
  const detail = {
    phase: { tag: JobPhaseTag.Handler } as const, dueMs, retries: null, failures: 0, ...(priority === null ? {} : { priority }),
    cancellable: false, incidentHeld: false,
  };
  return openSubscription(state, { tag: OpenKindTag.Job, detail }, element, context, { tag: ItemSiteTag.Job });
}

export function closeItem(state: State, id: ItemKey): State {
  const open = itemAt(state.openItems, id);
  const closed = open === undefined ? [] : openItemBusy(open);
  const idled = idleReport(state.idled, issuerUnit(state), closed);
  const indexes = itemIndexesMoved(state, id, open, undefined);
  const reporting = reachReported(state, () => openItemReach(open).map(([at]) => at));
  return { ...state, openItems: orderedErase(state.openItems, id, compareItemKey), ...indexes, busyCount: busyUnmark(state.busyCount, closed), idled, reporting };
}

/**
 * Enter a new scope occurrence of `element` inside `parent`, with the given local variables (`variablesOfBindings`). The scope belongs
 * to `occurrence`, when it has one, and is its frame where `frame` says so (`ScopeOccurrence.frame`).
 */
export function enterScope(
  state: State,
  element: ElementId,
  parent: ScopeOccurrenceId,
  locals: readonly Binding[],
  occurrence: OccurrenceId | null,
  frame = false,
): readonly [State, ScopeOccurrenceId] {
  const [issued, ordinal] = issue(state, { tag: ClaimSlotTag.Scope, slot: { parent, element } });
  const id = childScope(parent, element, ordinal);
  const [positioned, position] = issuePosition(issued);
  const replaced = scopeOf(state, id), unmarked = [scopeOccurrenceParent(replaced)].flatMap((parent) => parent ?? []);
  const entry: ScopeOccurrence = { id, element, position, occurrence, calledInstance: null, frame };
  return [
    {
      ...positioned,
      scopes: insertScope(state.scopes, entry),
      owners: ownersPut(ownersDrop(state.owners, id, replaced?.occurrence ?? null), id, occurrence),
      variables: orderedInsert(state.variables, id, variablesOfBindings(locals), compareScopeOccurrenceId),
      busyCount: busyUnmark(busyMark(state.busyCount, [parent]), unmarked),
      reachIn: reachUnmark(reachMark(state.reachIn, scopeReach(entry)), scopeReach(replaced)),
      reporting: reachReported(state, () => [...scopeReach(entry), ...scopeReach(replaced)].map(([at]) => at)),
      calledIn: countUnmark(state.calledIn, calledNames([replaced]), compareInstanceName), leftInstances: leftRecord(state.leftInstances, calledNames([replaced])),
      idled: idleReport(state.idled, issuerUnit(state), [id, ...unmarked]),
    },
    id,
  ];
}

/**
 * Bind `locals` in `scope`'s own variables, the later of two bindings of one name winning, and log no write: a feature's
 * own locals that its behaviour sets and no Conditional or release reads as a write, as a Multi-Instance body's counters
 * (`MultiInstanceActivityBehavior:196-198`).
 */
export function bindLocals(state: State, scope: ScopeOccurrenceId, locals: readonly Binding[]): State {
  return {
    ...state,
    variables: orderedInsert(state.variables, scope,
      locals.reduce((set, [name, value]) => insertVariable(set, name, value), ownVariableSet(state, scope)), compareScopeOccurrenceId),
  };
}

/**
 * The elements the scope occurrence `scope` declares: for a called root, the process-level elements of the process its
 * Call bound (its `slots.instances` entry), not the Call Activity's, since a called Process behaves as a normal Process
 * (BPMN 2.0.2 §13.3.4); otherwise the children of its element.
 */
/**
 * Lean's `State.calledProcessAt?`: the process the Call that entered the called root `scope` bound (its `slots.instances`
 * entry); `null` for any other scope occurrence.
 */
export function calledProcessAt(state: State, program: Program, scope: ScopeOccurrenceId): CalledProcess | null {
  const bound = orderedGet(state.slots.instances, scope, compareScopeOccurrenceId)?.definition ?? null;
  if (bound === null || !calledRoot(state, scope)) return null;
  return program.processes.find((candidate) => definitionRefEquals(candidate.definition, bound)) ?? null;
}

export function childrenOf(state: State, program: Program, scope: ScopeOccurrenceId): readonly Element[] {
  const occurrence = scopeOf(state, scope);
  const bound = orderedGet(state.slots.instances, scope, compareScopeOccurrenceId)?.definition ?? null;
  if (occurrence !== null && occurrence.calledInstance !== null && bound !== null) {
    const process = program.processes.find((candidate) => definitionRefEquals(candidate.definition, bound));
    return process === undefined ? [] : programProcessChildren(program, process);
  }
  return programChildren(program, occurrence?.element ?? null);
}

/** Lean's `State.ownVariables`: the variables `scope` itself holds, in name order, none when it holds none. */
export function ownVariables(state: State, scope: ScopeOccurrenceId): readonly Binding[] {
  return variableList(ownVariableSet(state, scope));
}

/** Lean's `state.variables.getD scope ∅`: the variable set `scope` itself holds, empty when it holds none. */
export function ownVariableSet(state: State, scope: ScopeOccurrenceId): Variables {
  return orderedGetD(state.variables, scope, compareScopeOccurrenceId, null);
}

/**
 * The nearest occurrence of the Scope `element` from `scope` outward, up to the root of its process instance: the
 * occurrence whose frame holds the items `element` declares for a site in `scope`.
 */
export function declaring(state: State, scope: ScopeOccurrenceId, element: ElementId): ScopeOccurrenceId | null {
  for (let current: ScopeOccurrenceId | null = scope; current !== null; current = scopeParent(current)) {
    const frame = current;
    if (scopeOf(state, frame)?.element === element) return frame;
    if (calledRoot(state, frame) || !stands(state, frame)) return null;
  }
  return null;
}

/**
 * Whether the frame of `scope` shows its binding of `name` to a reader in `reader`. A Scope's item is accessible inside an
 * occurrence of the Scope alone (BPMN 2.0.2 §10.4.1), so there the name means the item and only an occurrence of that
 * Scope shows it: another frame's binding neither shadows the item nor stands in for it while it is unset. Anywhere else
 * the name is an ordinary variable's, which every frame shows (CIB-LIM-0213).
 */
export function shows(state: State, program: Program, reader: ScopeOccurrenceId, scope: ScopeOccurrenceId, name: string): boolean {
  const element = programItemScope(program, name);
  return element === null || scopeOf(state, scope)?.element === element || declaring(state, reader, element) === null;
}

/** Variables visible from `scope`, innermost first, up to the root of its process instance, each frame's as it `shows` them. */
export function visible(state: State, program: Program, scope: ScopeOccurrenceId): readonly Binding[] {
  const out: Binding[] = [];
  for (let current: ScopeOccurrenceId | null = scope; current !== null;) {
    const frame = current;
    out.push(...ownVariables(state, frame).filter(([name]) => shows(state, program, scope, frame, name)));
    if (frame === root || calledRoot(state, frame) || !stands(state, frame)) break;
    current = scopeParent(frame);
  }
  return out;
}

/**
 * What encloses the scope occurrence `scope`, read on its own behalf: what its parent sees, without a variable that has
 * the name of an item `scope`'s element declares. Inside the Scope that name is the item's, which only `scope`'s own frame
 * holds (`shows`), so a value around it never stands in for the item. A site that reads a standing Scope's own variables
 * apart from what is around them (its outputs, its Event Sub-Processes' start names) reads the rest here, never through
 * `visible` of the parent. Empty where `scope` has no parent.
 */
export function visibleAround(state: State, program: Program, scope: ScopeOccurrenceId): readonly Binding[] {
  const entry = scopeOf(state, scope);
  const parent = scopeOccurrenceParent(entry);
  if (entry === null || parent === null) return [];
  return visible(state, program, parent).filter(([name]) => {
    const item = programItemScope(program, name);
    return item === null || item !== entry.element;
  });
}

/**
 * What a site of `element` that stands outside it sees from `scope`, the mirror of `visibleAround`: the frames of `element`
 * from `scope` outward, its own and its loop's, without the items `element` declares, then what the scope occurrence around
 * them sees. Such a site is a flow out of the element, a boundary Event on it, its input or its loop: none is inside an
 * occurrence of the Scope (BPMN 2.0.2 §10.4.1), yet each reads the element's own locals or its loop's. Only the element's
 * own frame holds items, a loop's frames hold the loop's locals. A called instance's root has the element of its Call and is
 * no frame of it: there the walk ends, as every walk outward does. Where `scope` is no frame of `element` this is `visible`.
 */
export function visibleOutside(state: State, program: Program, element: ElementId, scope: ScopeOccurrenceId): readonly Binding[] {
  const passed: Binding[] = [];
  let outside = scope;
  while (outside !== root) {
    const entry = scopeOf(state, outside);
    if (entry === null || entry.element !== element || calledRoot(state, outside)) break;
    const owner = entry.occurrence === null ? null : occurrenceOf(state, entry.occurrence);
    const inner = owner !== null && !activationRoleIsBody(owner.role);
    passed.push(...ownVariables(state, outside).filter(([name]) => !(inner && programItemScope(program, name) === element)));
    outside = scopeParent(outside) ?? root;
  }
  const reads = passed.filter(([name]) => {
    const item = programItemScope(program, name);
    return item === null || item === element || declaring(state, outside, item) === null;
  });
  return [...reads, ...visible(state, program, outside)];
}

/**
 * Lean's `State.eventFrame`: whether the scope occurrence `entry` is an Event's frame (R-16), which holds the Event's locals
 * and is no level of the process: nothing but a compensation run a throw started lies in one.
 */
export function eventFrame(program: Program, entry: ScopeOccurrence): boolean {
  if (entry.calledInstance !== null || entry.element === null) return false;
  const element = programElement(program, entry.element);
  return element !== null && elementEvent(element) !== null;
}

/**
 * Lean's `State.publishedIn`: the scope occurrence a compensation handler begun in a context below `scope` is published
 * in: the nearest from `scope` outward that is neither an Event's frame nor without an occurrence of its own, as a context
 * is. CIB reads a handler's parent activity instance past the throwing execution
 * (`DefaultHistoryEventProducer.java:104-105`, `CompensationBehavior#getParentActivityInstanceId`), though the handler runs
 * below it and reads its locals.
 */
export function publishedIn(state: State, program: Program, scope: ScopeOccurrenceId): ScopeOccurrenceId {
  for (let current = scope; ;) {
    const entry = scopeOf(state, current);
    const outer = current === root ? null : scopeParent(current);
    const passed = entry !== null && entry.calledInstance === null && (entry.occurrence === null || eventFrame(program, entry));
    if (!passed || outer === null || !stands(state, outer)) return current;
    current = outer;
  }
}
