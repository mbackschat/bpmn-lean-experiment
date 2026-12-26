module

public import Kernel.State

/-! # The state's field table (DC29)

Every field of `State`, and of every structure a field's type names that a state module (`Kernel.State` and its
submodules) defines, is classified here, once, as content or index ([DC29](../../../docs/REWRITE-2-PROPOSAL.md)).
Content is what the state means: the laws and KD2′'s `Frame` compare it. An index is derived from content, kept
coherent with it by a law in `WellFormed`, and outside content and `Frame`; a body's read of an index is declared as a
read of the content it summarizes. `strip`, the content projection, reads this table alone, so adding an index is one
row: its field, the content it summarizes and how `strip` erases it.

A List-typed content field names why its order is semantic, or the container change that removes the order and the
open PLAN stage that owes it as `PLAN:<stage>` (`ListOrder`, `scripts/kernel-field-deferrals.test.ts`), because an
order of entry across units is schedule order in content (probes P02, P09, P10, P12, P13: compensation records,
variables, `held` and the activation counter). A key type, one with a lawful order, has no rows:
its fields are its key's components, which its order and the key laws cover; a value an inductive constructor carries is
part of the field that holds it. `scripts/kernel-fields.lean` fails a field without a row, a row without a field, an
index row whose summarized fields are not content, and a List-typed content field without an order reason, and checks
that every map key type in these fields has a lawful order. Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.State

open Kernel

/-- Why a List-typed content field's order is part of its meaning, or the container change that removes the order. -/
inductive ListOrder where
  /-- The order is semantic, for the reason given: an order one unit writes sequentially, a model's order or the run
  order the commit fixes, never an order of entry across units. -/
  | semantic (reason : String)
  /-- The order is storage order, not meaning, until the container change named keys the field (DC29); the change names
  the open PLAN stage that owes it as `PLAN:<stage>`. -/
  | container (change : String)

/-- A field's class (DC29). -/
inductive FieldClass where
  /-- Content; `order` is given exactly for a List-typed field. -/
  | content (order : Option ListOrder := none)
  /-- An index of the content fields `summarizes`, which `erase` resets. -/
  | index (summarizes : List Lean.Name) (erase : Kernel.State → Kernel.State)

/-- One row: a structure field, by its projection's name, and its class. -/
structure Field where
  field : Lean.Name
  fieldClass : FieldClass

/-- A content row whose order is semantic. -/
abbrev ordered (field : Lean.Name) (reason : String) : Field := ⟨field, .content (some (.semantic reason))⟩

/-- A content row whose storage order a later container change removes, naming its open PLAN stage. -/
abbrev keyedLater (field : Lean.Name) (change : String) : Field := ⟨field, .content (some (.container change))⟩

/-- A content row that holds no list. -/
abbrev content (field : Lean.Name) : Field := ⟨field, .content⟩

/-- The rows of `State`. -/
def stateRows : List Field := [
  content ``Kernel.State.instanceId,
  content ``Kernel.State.status,
  content ``Kernel.State.scopeMap,
  content ``Kernel.State.occurrenceMap,
  ordered ``Kernel.State.batchTokens "the running unit's batch in the order it queued it, its index segment's order (DC4)",
  content ``Kernel.State.queuedTokens,
  content ``Kernel.State.variables,
  content ``Kernel.State.openItems,
  content ``Kernel.State.itemOrdinals,
  content ``Kernel.State.scopeOrdinals,
  content ``Kernel.State.occurrenceOrdinals,
  content ``Kernel.State.issuing,
  content ``Kernel.State.issueNext,
  content ``Kernel.State.issued,
  content ``Kernel.State.activations,
  content ``Kernel.State.completionBase,
  content ``Kernel.State.nextOrder,
  content ``Kernel.State.logicalTimeMs,
  ordered ``Kernel.State.batchSignals "the running unit's batch in the order it queued it, its index segment's order (DC2, DC10)",
  content ``Kernel.State.queuedSignals,
  ordered ``Kernel.State.writes "the running unit's writes in the order it made them, which `Hooks.written` reads (PC-CONDITION-01)",
  ordered ``Kernel.State.transients "the closure's transient variables in no order any reader takes: read by membership, and dropped at commit (`State.dropTransients`)",
  ordered ``Kernel.State.batchIntents "the running unit's broadcast intents in the order it made them (DC4)",
  ordered ``Kernel.State.outboxes "each unit's intents in the order that unit made them, keyed by the unit (DC4)",
  content ``Kernel.State.slots,
  content ``Kernel.State.failure,
  content ``Kernel.State.handledError,
  content ``Kernel.State.interrupted,
  content ``Kernel.State.endRaised,
  ordered ``Kernel.State.journal "a committed input's transitions in run order, fixed at commit (`Step.orderJournal`)",
  ordered ``Kernel.State.intents "a committed input's broadcast intents in run order, fixed at commit (`Step.orderJournal`)",
  content ``Kernel.State.transitions,
  ⟨``Kernel.State.offerRounds, .index [``Kernel.State.transitions] fun state => { state with offerRounds := ∅ }⟩,
  content ``Kernel.State.draft]

/-- The rows of `State` after its draft: its indexes and the micro-step's reports. -/
def stateIndexRows : List Field := [
  ⟨``Kernel.State.busyCount, .index [``Kernel.State.queuedTokens, ``Kernel.State.batchTokens, ``Kernel.State.openItems,
    ``Kernel.State.occurrenceMap, ``Kernel.State.scopeMap, ``Kernel.FeatureSlots.parkedMap, ``Kernel.FeatureSlots.heldMap]
    fun state => { state with busyCount := ∅ }⟩,
  content ``Kernel.State.idled,
  ⟨``Kernel.State.tokensIn, .index [``Kernel.State.queuedTokens] fun state => { state with tokensIn := ∅ }⟩,
  ⟨``Kernel.State.owners, .index [``Kernel.State.scopeMap] fun state => { state with owners := ∅ }⟩,
  ⟨``Kernel.State.attached, .index [``Kernel.State.openItems] fun state => { state with attached := ∅ }⟩,
  ⟨``Kernel.State.elements, .index [``Kernel.State.openItems] fun state => { state with elements := ∅ }⟩,
  ⟨``Kernel.State.reachIn, .index [``Kernel.State.queuedTokens, ``Kernel.State.batchTokens, ``Kernel.State.openItems,
      ``Kernel.State.scopeMap, ``Kernel.FeatureSlots.parkedMap, ``Kernel.FeatureSlots.heldMap] fun state => { state with reachIn := ∅ }⟩,
  ordered ``Kernel.State.reporting "the running micro-step's reach reports in the order its writers made them, which `Step.OfferQueue.markReported` reads, empty between micro-steps (`Laws.Step.Unreported`)",
  ordered ``Kernel.State.offerSeed "the commit's renamed arrivals' scope occurrences in its arrivals' key order, which `Step.settleFrom` marks for the next closure's offer queue",
  ⟨``Kernel.State.calledIn, .index [``Kernel.State.scopeMap] fun state => { state with calledIn := ∅ }⟩,
  content ``Kernel.State.leftInstances,
  ⟨``Kernel.State.refs, .index [``Kernel.State.occurrenceMap, ``Kernel.State.scopeMap, ``Kernel.State.instanceId]
    fun state => { state with refs := ∅ }⟩]

/-- The rows of the entries of `State`'s collections. -/
def entryRows : List Field := [
  -- `ScopeOccurrence`
  content ``Kernel.ScopeOccurrence.id,
  content ``Kernel.ScopeOccurrence.element,
  content ``Kernel.ScopeOccurrence.position,
  content ``Kernel.ScopeOccurrence.occurrence,
  content ``Kernel.ScopeOccurrence.calledInstance,
  content ``Kernel.ScopeOccurrence.frame,
  -- `Occurrence`
  content ``Kernel.Occurrence.id,
  content ``Kernel.Occurrence.element,
  content ``Kernel.Occurrence.scope,
  content ``Kernel.Occurrence.activation,
  content ``Kernel.Occurrence.position,
  content ``Kernel.Occurrence.role,
  content ``Kernel.Occurrence.continuation,
  content ``Kernel.Occurrence.incoming,
  content ``Kernel.Occurrence.begun,
  content ``Kernel.Occurrence.released,
  -- `FlowSource`
  content ``Kernel.FlowSource.activation,
  content ``Kernel.FlowSource.role,
  -- `OpenItem`
  content ``Kernel.OpenItem.id,
  content ``Kernel.OpenItem.position,
  content ``Kernel.OpenItem.kind,
  content ``Kernel.OpenItem.element,
  content ``Kernel.OpenItem.scope,
  content ``Kernel.OpenItem.site,
  -- `WriteEvent`
  content ``Kernel.WriteEvent.scope,
  content ``Kernel.WriteEvent.name,
  content ``Kernel.WriteEvent.kind,
  -- `BroadcastIntent`
  content ``Kernel.BroadcastIntent.address,
  ordered ``Kernel.BroadcastIntent.variables "the throw's payload in the order its one unit evaluated the model's mappings",
  content ``Kernel.BroadcastIntent.businessKey,
  content ``Kernel.BroadcastIntent.origin,
  content ``Kernel.BroadcastIntent.issuer,
  -- `Issuer`
  content ``Kernel.Issuer.userId,
  ordered ``Kernel.Issuer.groupIds "the groups as the one issuing call names them (`IdentityService#setAuthentication`), an input's data, never an order of entry across units"]

/-- The rows of the journal, the draft and the failure. -/
def journalRows : List Field := [
  -- `InstanceFailure`
  content ``Kernel.InstanceFailure.code,
  content ``Kernel.InstanceFailure.message,
  content ``Kernel.InstanceFailure.occurrence,
  ordered ``Kernel.InstanceFailure.related "named roles in the fixed order the one failing unit lists them",
  -- `Transition`
  content ``Kernel.Transition.cause,
  content ``Kernel.Transition.element,
  content ``Kernel.Transition.owner,
  ordered ``Kernel.Transition.started "one unit's facts in the order it produced them",
  ordered ``Kernel.Transition.ended "one unit's facts in the order it produced them",
  ordered ``Kernel.Transition.ready "one unit's facts in the order it produced them",
  ordered ``Kernel.Transition.activated "one unit's facts in the order it produced them",
  ordered ``Kernel.Transition.instances "one unit's facts in the order it produced them",
  ordered ``Kernel.Transition.writes "one unit's facts in the order it produced them",
  ordered ``Kernel.Transition.dropped "one unit's facts in the order it produced them",
  ordered ``Kernel.Transition.opened "one unit's facts in the order it produced them",
  ordered ``Kernel.Transition.decisions "one unit's facts in the order it produced them",
  -- `Draft`
  ordered ``Kernel.Draft.started "the running unit's facts in the order it produces them",
  ordered ``Kernel.Draft.ended "the running unit's facts in the order it produces them",
  ordered ``Kernel.Draft.cancelled "the running unit's cancellations in its cancellation order, which `Hooks.cancelled` runs in (DC25)",
  ordered ``Kernel.Draft.ready "the running unit's facts in the order it produces them",
  ordered ``Kernel.Draft.activated "the running unit's facts in the order it produces them",
  ordered ``Kernel.Draft.instances "the running unit's facts in the order it produces them",
  ordered ``Kernel.Draft.writes "the running unit's facts in the order it produces them",
  ordered ``Kernel.Draft.dropped "the running unit's facts in the order it produces them",
  ordered ``Kernel.Draft.opened "the running unit's facts in the order it produces them",
  ordered ``Kernel.Draft.decisions "the running unit's facts in the order it produces them",
  ordered ``Kernel.Draft.frames "the running unit's removed scope occurrences in its removal order, which its cancellations' listeners read",
  content ``Kernel.Draft.offered]

/-- The rows of the facts a transition lists. -/
def factRows : List Field := [
  -- `StartedFact`
  content ``Kernel.StartedFact.occurrence,
  content ``Kernel.StartedFact.parent,
  content ``Kernel.StartedFact.sourceType,
  -- `InstanceFact`
  content ``Kernel.InstanceFact.processInstanceId,
  content ``Kernel.InstanceFact.definition,
  content ``Kernel.InstanceFact.businessKey,
  content ``Kernel.InstanceFact.caller,
  -- `WriteFact`
  content ``Kernel.WriteFact.scope,
  content ``Kernel.WriteFact.name,
  content ``Kernel.WriteFact.kind,
  content ``Kernel.WriteFact.value,
  content ``Kernel.WriteFact.source,
  -- `DroppedFact`
  content ``Kernel.DroppedFact.occurrence,
  content ``Kernel.DroppedFact.interruptedBy,
  -- `OpenedFact`
  content ``Kernel.OpenedFact.occurrence,
  content ``Kernel.OpenedFact.kind,
  -- `DecisionFact`
  content ``Kernel.DecisionFact.occurrence,
  content ``Kernel.DecisionFact.evaluation,
  -- `RemovedFrame`
  content ``Kernel.RemovedFrame.entry,
  content ``Kernel.RemovedFrame.variables,
  ordered ``Kernel.DecisionFact.required "the decisions a decision requires, in the order the definition lists them",
  content ``Kernel.DecisionEvaluation.decision,
  ordered ``Kernel.DecisionEvaluation.inputs "the table's input clauses in the definition's order",
  ordered ``Kernel.DecisionEvaluation.matched "the table's rules in the definition's order",
  content ``Kernel.DecisionEvaluation.collectResult,
  content ``Kernel.MatchedRule.ruleId,
  ordered ``Kernel.MatchedRule.outputs "the table's output clauses in the definition's order"]

/-- The rows of the feature slots. -/
def slotRows : List Field := [
  -- `FeatureSlots`
  content ``Kernel.FeatureSlots.parkedMap,
  ⟨``Kernel.FeatureSlots.parkedIndex, .index [``Kernel.FeatureSlots.parkedMap]
    fun state => { state with slots := { state.slots with parkedIndex := ∅ } }⟩,
  ordered ``Kernel.FeatureSlots.parkedBy "each unit's parking changes in the order that unit made them, keyed by the unit (DC4)",
  content ``Kernel.FeatureSlots.heldMap,
  content ``Kernel.FeatureSlots.multiInstanceMap,
  content ``Kernel.FeatureSlots.touchedBodies,
  content ``Kernel.FeatureSlots.compensation,
  content ``Kernel.FeatureSlots.instances,
  -- `HeldEntry`
  content ``Kernel.HeldEntry.scope,
  ordered ``Kernel.HeldEntry.writes "a held start's values in the order its release writes them, the start's own write order (R-24)",
  -- `Parked`
  content ``Kernel.Parked.occurrence,
  content ``Kernel.Parked.flow,
  -- `MultiInstanceRecord`
  content ``Kernel.MultiInstanceRecord.scope,
  content ``Kernel.MultiInstanceRecord.element,
  content ``Kernel.MultiInstanceRecord.members,
  content ``Kernel.MultiInstanceRecord.strings,
  content ``Kernel.MultiInstanceRecord.iterations,
  ⟨``Kernel.MultiInstanceRecord.begun, .index [``Kernel.MultiInstanceRecord.iterations] fun state => { state with
    slots := { state.slots with multiInstanceMap := state.slots.multiInstanceMap.map fun _ record => { record with begun := 0 } } }⟩,
  ⟨``Kernel.MultiInstanceRecord.completed, .index [``Kernel.MultiInstanceRecord.iterations] fun state => { state with
    slots := { state.slots with multiInstanceMap := state.slots.multiInstanceMap.map fun _ record => { record with completed := 0 } } }⟩,
  ⟨``Kernel.MultiInstanceRecord.terminated, .index [``Kernel.MultiInstanceRecord.iterations] fun state => { state with
    slots := { state.slots with multiInstanceMap := state.slots.multiInstanceMap.map fun _ record => { record with terminated := 0 } } }⟩,
  ⟨``Kernel.MultiInstanceRecord.active, .index [``Kernel.MultiInstanceRecord.iterations] fun state => { state with
    slots := { state.slots with multiInstanceMap := state.slots.multiInstanceMap.map fun _ record => { record with active := ∅ } } }⟩,
  ordered ``Kernel.MultiInstanceRecord.results "the result names one sequential body's instances left, one instance after another",
  ordered ``Kernel.MultiInstanceRecord.awaiting "one instance's writes in the order its completing unit made them, kept beside its activation until its `asyncAfter` job counts them (R-04)",
  -- `Compensations`
  content ``Kernel.Compensations.retained,
  content ``Kernel.Compensations.runMap,
  content ``Kernel.Compensations.touchedRuns,
  content ``Kernel.Compensations.touchedRetained,
  ⟨``Kernel.Compensations.holders, .index [``Kernel.Compensations.runMap]
    fun state => { state with slots := { state.slots with compensation := { state.slots.compensation with holders := ∅ } } }⟩,
  ⟨``Kernel.Compensations.resumes, .index [``Kernel.Compensations.runMap]
    fun state => { state with slots := { state.slots with compensation := { state.slots.compensation with resumes := ∅ } } }⟩,
  ⟨``Kernel.Compensations.triggers, .index [``Kernel.Compensations.runMap]
    fun state => { state with slots := { state.slots with compensation := { state.slots.compensation with triggers := ∅ } } }⟩,
  ⟨``Kernel.Compensations.retainedIn, .index [``Kernel.Compensations.retained]
    fun state => { state with slots := { state.slots with compensation := { state.slots.compensation with retainedIn := ∅ } } }⟩]

/-- The rows of each process instance's facts. -/
def instanceRows : List Field := [
  -- `InstanceData`
  content ``Kernel.InstanceData.businessKey,
  content ``Kernel.InstanceData.definition,
  content ``Kernel.InstanceData.suspension,
  keyedLater ``Kernel.InstanceData.suspendedDefinitions
    "a set keyed by the job definition once the suspension commands write it (R-31), PLAN:G",
  -- `JobDefinitionRef`
  content ``Kernel.JobDefinitionRef.element,
  content ``Kernel.JobDefinitionRef.kind,
  content ``Kernel.JobDefinitionRef.inner]

/-- The rows of the compensation records. -/
def compensationRows : List Field := [
  -- `Compensable`
  content ``Kernel.Compensable.subject,
  content ``Kernel.Compensable.handler,
  content ``Kernel.Compensable.scope,
  content ``Kernel.Compensable.occurrence,
  content ``Kernel.Compensable.completion,
  content ``Kernel.Compensable.closure,
  content ``Kernel.Compensable.rank,
  content ``Kernel.Compensable.snapshot,
  content ``Kernel.Compensable.children,
  -- `RunRecord`
  content ``Kernel.RunRecord.pending,
  content ``Kernel.RunRecord.running,
  content ``Kernel.RunRecord.leave,
  content ``Kernel.RunRecord.onEnd,
  content ``Kernel.RunRecord.joins,
  content ``Kernel.RunRecord.readied,
  -- `CompensableChild`
  content ``Kernel.CompensableChild.subject,
  content ``Kernel.CompensableChild.handler,
  content ``Kernel.CompensableChild.occurrence,
  content ``Kernel.CompensableChild.completion,
  content ``Kernel.CompensableChild.closure,
  content ``Kernel.CompensableChild.rank,
  content ``Kernel.CompensableChild.snapshot,
  ordered ``Kernel.CompensableChild.group "a group key: completion positions outermost first, a path"]

/-- The table, kept in blocks under guard 6's literal bound; rows follow each structure's field order. -/
def fields : List Field :=
  stateRows ++ stateIndexRows ++ entryRows ++ journalRows ++ factRows ++ slotRows ++ instanceRows ++ compensationRows

/-- The content projection: the state with every index the table lists erased (DC29), which KD2′'s `Frame` and every
law over several fields compare, so no law reads an index as content. -/
def strip (state : Kernel.State) : Kernel.State :=
  fields.foldl (init := state) fun state row =>
    match row.fieldClass with
    | .index _ erase => erase state
    | .content _ => state

end Kernel.Laws.State
