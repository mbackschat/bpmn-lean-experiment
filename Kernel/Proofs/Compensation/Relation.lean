module

public import Kernel.Proofs.Frame
public import Kernel.Laws.Compensation.Rules
public import Kernel.Laws.State.Sample

/-! # Proofs: the Compensation lane relation

The relation `Formed` the Compensation and Transaction lane ([PLAN, P5](../../../docs/PLAN.md#proof-wave)) carries
beside `Laws.State.WellFormed`, its clauses and the small states each clause rejects. It reads no feature, so the
lane's frame proofs (`Kernel.Proofs.Compensation.Formed`) lie in no feature's rebuild cone (guard 15); the statements
over the hooks are `Kernel.Proofs.Compensation`'s. Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Proofs.Compensation

open Kernel
open Kernel.Laws.State (scopeIds Counted triggerKey)
open Kernel.Laws.Compensation (ClaimsApart Advances Ready Filled)

/-! ## The lane relation -/

/-- Every retained record lies in a present scope occurrence. -/
def RetainedPresent (s : State) : Prop :=
  ∀ record ∈ s.slots.compensation.retained.values, record.scope ∈ scopeIds s

/-- Every run has a handler pending or running. -/
def RunsUnfinished (s : State) : Prop :=
  ∀ run ∈ s.slots.compensation.runs, run.pending ≠ ∅ ∨ run.running ≠ ∅

/-- The completion positions of `record` and of the records it keeps, at every depth. -/
def completionsOf (record : Compensable) : List Issue :=
  Laws.Compensation.heldCompletions record

/-- The completion positions of `records`, each with the records it keeps at every depth. -/
def completionsIn (records : List Compensable) : List Issue :=
  records.flatMap completionsOf

/-- The completion positions a compensation slot holds, each record once: the retained records and every pending one,
each with the children it keeps at every depth, and each running one by its own position only, since its children were
retained in its context when it began, or became its group's nested run's pending records
(`Compensation.beginHandler`). -/
def completions (compensation : Compensations) : List Issue :=
  completionsIn compensation.retained.values ++ compensation.runs.flatMap fun run =>
    completionsIn run.pending.values ++ run.running.values.map (·.completion)

/-- No completion position is held twice: `Compensation.completed` issues each record's afresh (`State.issuePosition`),
and a record moved into its Scope's children, its parent or a run keeps its own. `ClaimsApart` rests on it, since a
completion moves records outward. That every held position was issued, so a fresh one is held by no record, is no
clause here: `Laws.State.WellFormed` tables every held position (`Laws.State.RecordsTabled`). -/
def CompletionsApart (compensation : Compensations) : Prop :=
  (completions compensation).Nodup

/-- No run holds a pending record that may start under `precedes` (`Laws.Compensation.Ready`): every advance starts the
ones that may (`Laws.Compensation.Advances`), and every other change to a run leaves it settled or drops it. -/
def RunsSettled (precedes : Compensable → Compensable → Prop) (s : State) : Prop :=
  ∀ run ∈ s.slots.compensation.runs, ∀ record, ¬ Ready precedes run record

/-- No two runs share a scope occurrence and a trigger, the key `Compensation.advance` and `release` find a run by
(`isRun`). It holds of every state, the runs being a map under that key (`runsKeyed`). -/
def RunsKeyed (s : State) : Prop :=
  (s.slots.compensation.runs.map fun run => (run.scope, run.trigger)).Nodup

theorem runsKeyed (s : State) : RunsKeyed s := Laws.State.runList_keyed _

/-- Each readied join of `run` is one of its pending records that no record it holds pending or running blocks (#196
L1): `Compensation.newlyReady` marks a join only while none blocks it, an advance starts no readied record, and a run
holds only fewer records after it began, so `Compensation.ready` finds the join it begins unblocked. -/
def ReadiedUnblocked (precedes : Compensable → Compensable → Prop) (run : CompensationRun) : Prop :=
  ∀ completion ∈ run.readied, ∃ record, run.pending[completion]? = some record ∧
    ∀ other ∈ run.pending.values ++ run.running.values, ¬ precedes record other

/-- Every run's readied joins are unblocked (`ReadiedUnblocked`). -/
def RunsReadied (precedes : Compensable → Compensable → Prop) (s : State) : Prop :=
  ∀ run ∈ s.slots.compensation.runs, ReadiedUnblocked precedes run

/-- Every run's scope occurrence was issued, so a context entered later is no run's and a group's nested run takes a
key no run has: what the lane's hooks keep at the states between their primitives, where `WellFormed`'s stronger
`Laws.State.RunsStanding` is not in hand (`Tame`). -/
def RunsIssued (s : State) : Prop :=
  ∀ run ∈ s.slots.compensation.runs, Laws.State.ScopeIssued s run.scope

/-- A well-formed state's runs stand (`Laws.State.RunsStanding`), so their scope occurrences were issued. -/
theorem runsIssued_of {program : Program} {s : State} (wf : Laws.State.WellFormed program s) : RunsIssued s := fun run inside =>
  let ⟨entry, present, named⟩ := List.mem_map.mp (wf.covered.runsStanding run inside)
  named ▸ wf.issued.scopes entry present

/-- Whether a compensation run is a group's nested run (`RunEnd.group`), which only `Compensation.beginHandler` makes. -/
def endsGroup : RunEnd → Bool
  | .group => true
  | .resume _ => false

/-- A group's nested run stands in its context: `Compensation.beginHandler` enters the context before it adds the
run, and `Compensation.advance` drops the run before `Compensation.release` leaves the context. -/
def GroupsStanding (s : State) : Prop :=
  ∀ run ∈ s.slots.compensation.runs, endsGroup run.onEnd = true → run.scope ∈ scopeIds s

/-- The trigger a queued compensation or Cancel raise (`Laws.Step.triggersOf`) names in `s`: a compensation's own, and
for a Cancel raise its thrower while the raise's scope occurrence stands, the trigger of the compensation its catch
queues (`Feature.Propagation.leaveOccurrence`). -/
def queuedTrigger (s : State) : OccurrenceName ⊕ Origin → Option OccurrenceName
  | .inl trigger => some trigger
  | .inr origin =>
    if origin.scope ∈ scopeIds s then
      some { processInstanceId := s.instanceOf origin.scope, element := origin.element, activation := origin.activation, role := origin.role }
    else none

/-- The triggers `s`'s queued compensations and Cancel raises name (`queuedTrigger`). -/
def queuedTriggers (s : State) : List OccurrenceName :=
  (Laws.Step.triggersOf (Laws.State.allSignals s)).filterMap (queuedTrigger s)

/-- The triggers `s` keeps apart: its runs' but a group's nested runs', which share their outer run's, and the queued
ones. -/
def heldTriggers (s : State) : List OccurrenceName :=
  (s.slots.compensation.runs.filter (!endsGroup ·.onEnd)).map (·.trigger) ++ queuedTriggers s

/-- Every compensation trigger the state holds is held once and was counted, so a compensation `Step` performs takes a
key no run has (`CompensationsFresh`): the held triggers are distinct (`heldTriggers`); a group's nested run, which
takes the trigger of the run whose handler began it, shares none of the queued ones; every queued trigger's activation
was issued by its counter (`Laws.State.Counted`), as `WellFormed` keeps every run's (`Laws.State.RunTriggersCounted`), so
an occurrence begun afresh later is no thrower of one (`TriggersApart.heldCounted`); and a queued Cancel raise's scope
occurrence was issued, so no scope occurrence entered later makes it name a trigger (`queuedTrigger`). No trigger names an unbegun reservation: a throw's trigger is its begun occurrence's key,
which no other occurrence carries (`Laws.State.Distinct.keys`), and a reservation made later is numbered above every
counted activation; so a thrower `Step` begins, a reservation or a fresh issue, takes a key no held trigger has. -/
structure TriggersApart (s : State) : Prop where
  apart : (heldTriggers s).Nodup
  grouped : ∀ run ∈ s.slots.compensation.runs, endsGroup run.onEnd = true → run.trigger ∉ queuedTriggers s
  counted : ∀ trigger ∈ queuedTriggers s, Counted s (triggerKey trigger)
  issued : ∀ origin, .inr origin ∈ Laws.Step.triggersOf (Laws.State.allSignals s) → Laws.State.ScopeIssued s origin.scope
  unreserved : ∀ occurrence ∈ s.occurrences, occurrence.begun = false →
    ∀ trigger ∈ s.slots.compensation.runs.map (·.trigger) ++ queuedTriggers s,
      triggerKey trigger ≠ Laws.State.key s occurrence

/-- Every trigger a well-formed state holds is counted: a run's by `WellFormed`, a queued one by `TriggersApart`. -/
theorem TriggersApart.heldCounted {program : Program} {s : State} (formed : Laws.State.WellFormed program s)
    (apart : TriggersApart s) :
    ∀ trigger ∈ s.slots.compensation.runs.map (·.trigger) ++ queuedTriggers s, Counted s (triggerKey trigger) := by
  intro trigger member
  rcases List.mem_append.mp member with ran | queued
  · obtain ⟨run, inside, rfl⟩ := List.mem_map.mp ran
    exact formed.covered.runTriggers run inside
  · exact apart.counted trigger queued

/-- Every retained and pending record sits under its own completion position (DC29's coherence of a keyed map, the
`Records` key against `Compensable.completion`): the kernel's readiness reads a record's `completion` (`startable`,
`newlyReady`) where the run's joins key it, and a trigger takes the records it selects out of retention by their keys. -/
def RecordsKeyed (s : State) : Prop :=
  Laws.State.Keyed.KeyedOn (·.completion) s.slots.compensation.retained ∧
    ∀ run ∈ s.slots.compensation.runs, Laws.State.Keyed.KeyedOn (·.completion) run.pending

/-- Every running context's key is a child of its run's scope occurrence's key (`Compensation.beginHandler` enters it
there), whether or not it still stands: a context left before its run's end (`Compensation.holdEnd`) keeps its key in
the run, and the commit renames two children of one standing key apart (`Laws.Step.renameScope_siblings`). -/
def RunningChildren (s : State) : Prop :=
  ∀ run ∈ s.slots.compensation.runs, ∀ context ∈ run.running.keys, ∃ segment, context.segments = segment :: run.scope.segments

/-- No retained or pending group is empty: `Compensation.completed` retains a group only around a record
(`Laws.Compensation.Retains`), and `Compensation.beginHandler` hands each begun group the records keyed below it. So a
group's nested run begins with a record pending, and never ends in the advance that begins it, before the run whose
handler began it holds its context. -/
def RecordsFilled (s : State) : Prop :=
  (∀ record ∈ s.slots.compensation.retained.values, Filled record) ∧
    ∀ run ∈ s.slots.compensation.runs, ∀ record ∈ run.pending.values, Filled record

/-- Some run holds the context of every group's nested run, but of those in `opening`, whose groups are beginning: the
run whose handlers begin takes their contexts only once all have begun (`Compensation.advance`). -/
def HeldBut (opening : List ScopeOccurrenceId) (s : State) : Prop :=
  ∀ run ∈ s.slots.compensation.runs, endsGroup run.onEnd = true →
    run.scope ∈ opening ∨ ∃ owner ∈ s.slots.compensation.runs, run.scope ∈ owner.running.keys

/-- Some run holds the context of every group's nested run, so the nested run's end finds the run to go on with
(`Compensation.advance`). It stands apart from `Formed`: the end of a run `Compensation.holdEnd` deferred takes a
context off the run without leaving it, and that no group runs there is what the queue says of the work
(`Kernel.Proofs.Compensation.Roots`' `Fits`), not the slot, so `ReadinessFits` carries it. -/
def GroupsHeld (s : State) : Prop := HeldBut [] s

/-- The lane relation: no record is claimed twice (`ClaimsApart`), every retained record lies in a present scope
occurrence and no finished run is left, the P0 slot invariant, and its inductive strengthening, which the kernel keeps
by construction (root decision D2, 2026-11-15): completion positions apart, runs settled under `precedes`, their readied joins unblocked
(#196 L1) and keyed apart, and the held triggers apart (root
decision on the P5 hook proofs' stop, 2026-11-15). It is a lane premise beside
`WellFormed`, not a clause of it: a feature relation keeps only what the feature's own transitions read, and what is
stated over its lane parameter (`RunsSettled`, `RunsReadied` under `precedes`); a fact a kernel-wide operation reads
lives in `WellFormed`, proved at the State primitives (root decision 2026-12-02), as the runs' standing and resumes
(`Laws.State.RunsStanding`, `Laws.State.ResumesIssued`) do. The lane proves `Formed` kept, as P2
does `WellFormed`: by a committed input, at a start (`CompensationsFormedAtStart`) and in every instance of a population
run (`CompensationsFormedInPopulation`). Without `CompletionsApart` a completion that moves a record outward would make
two claimed records equal; without `RunsSettled` and `RunsKeyed` a run no hook touches could hold a ready handler, and a
second run of one key would be advanced in its place, without `RunsReadied` a readiness unit could find its join
blocked; without `TriggersApart` a
compensation could take a key a run holds, whose advance then finds the old run and loses the new one; without `RecordsKeyed` a readied join's key could name a record of another
completion; without `RecordsFilled` a group's nested run could end before any run holds its context. -/
structure Formed (precedes : Compensable → Compensable → Prop) (s : State) : Prop where
  claims : ClaimsApart s.slots.compensation
  retained : RetainedPresent s
  unfinished : RunsUnfinished s
  completions : CompletionsApart s.slots.compensation
  settled : RunsSettled precedes s
  readied : RunsReadied precedes s
  keyed : RunsKeyed s
  triggers : TriggersApart s
  recordsKeyed : RecordsKeyed s
  children : RunningChildren s
  filled : RecordsFilled s

/-! ## Non-vacuity of the lane relation's strengthening

Each clause `Formed` adds to the P0 slot invariant rejects a small state. A record `A` completed in the root scope
occurrence; a trigger thrown by occurrence 7 of `T`. -/

def subjectA : ElementId := ⟨"A"⟩
def thrower : ElementId := ⟨"T"⟩
def rootScope : ScopeOccurrenceId := .ofSegments []

/-- A key below the root that no history of `holdingState` holds: the root's counter of `T` has issued none. -/
def unissuedScope : ScopeOccurrenceId := rootScope.child thrower 0

/-- The first occurrence of `T` in a scope occurrence. -/
def throwerIn (scope : ScopeOccurrenceId) : OccurrenceId := { scope, element := thrower, ordinal := 0 }

def recordA : Compensable :=
  { subject := subjectA, handler := some ⟨"UndoA"⟩, scope := rootScope, completion := .committed 1
    occurrence := { processInstanceId := .named "I", element := subjectA, activation := 1, role := .element } }
def thrownBy : OccurrenceName := { processInstanceId := .named "p", element := thrower, activation := 1, role := .element }
def pendingRun : CompensationRun :=
  { trigger := thrownBy, scope := rootScope, pending := (∅ : Records Compensable).insert recordA.completion recordA, leave := none,
    onEnd := .resume none }

/- The witnesses read their scopes through the scope map's list view. -/
attribute [local simp] Laws.State.scopes_eq

/-- A state holding `compensation` and queuing `signals`, its root scope occurrence and the counter of `T` at 1. -/
def holdingState (compensation : Compensations) (signals : List Signal) : State :=
  { instanceId := "p", scopeMap := Laws.State.ofScopes [{ id := rootScope, element := none, position := 0 }], nextOrder := 8, batchSignals := signals,
    activations := (∅ : TreeMap ActivationSlot Nat compare).insert ⟨.named "p", thrower, .element⟩ 1,
    slots := { compensation } }

/-- A retained record and a pending one of one completion position break `CompletionsApart`. -/
theorem shared_completion_rejected :
    ¬ CompletionsApart { retained := (∅ : Records Compensable).insert recordA.completion { recordA with subject := thrower },
                         runMap := (∅ : RunMap).put pendingRun } := by
  simp [CompletionsApart, completions, completionsIn, completionsOf, Laws.Compensation.heldCompletions, recordA, pendingRun,
    Laws.State.Keyed.values_eq, Laws.State.Keyed.values_single]

/-- A run whose pending record may start breaks `RunsSettled`. -/
theorem ready_pending_rejected : ¬ RunsSettled (fun _ _ => False) (holdingState { runMap := (∅ : RunMap).put pendingRun } []) := fun settled =>
  settled pendingRun (by simp [holdingState]) recordA ⟨by simp [pendingRun, Laws.State.Keyed.values_eq, Laws.State.Keyed.values_single],
    by simp [pendingRun], fun _ _ none => none⟩

/-- A run with a readied join that a pending record blocks breaks `RunsReadied`. -/
theorem blocked_join_rejected :
    ¬ RunsReadied (fun _ _ => True)
      (holdingState { runMap := (∅ : RunMap).put { pendingRun with readied := (∅ : Records Unit).insert recordA.completion () } } []) :=
  fun readied => by
    obtain ⟨record, found, free⟩ := readied { pendingRun with readied := (∅ : Records Unit).insert recordA.completion () }
      (by simp [holdingState]) recordA.completion (by simp)
    exact free record (List.mem_append_left _ (Laws.State.Keyed.mem_values_iff.mpr ⟨_, found⟩)) trivial

/-- A run in a scope occurrence not yet issued breaks `RunsIssued`. -/
theorem unissued_run_rejected : ¬ RunsIssued (holdingState { runMap := (∅ : RunMap).put { pendingRun with scope := unissuedScope } } []) :=
  fun issued => Laws.State.unissued_of_count (parent := rootScope) (element := thrower) (ordinal := 0)
    (by simp [holdingState]) (by simp [Laws.State.slotCount, holdingState]) (issued _ (Laws.State.mem_put_new _ _))

/-- A queued compensation with a run's trigger breaks `TriggersApart`. -/
theorem shared_trigger_rejected :
    ¬ TriggersApart (holdingState { runMap := (∅ : RunMap).put pendingRun } [.compensate rootScope none thrownBy none none]) := fun apart => by
  have nodup := apart.apart
  simp [heldTriggers, queuedTriggers, Laws.State.allSignals, holdingState, pendingRun, endsGroup, Laws.Step.triggersOf_compensate,
    queuedTrigger] at nodup

/-- `pendingRun` as a group's nested run. -/
def groupRun : CompensationRun := { pendingRun with onEnd := .group }

/-- A group's nested run with a queued compensation's trigger breaks `TriggersApart`, though no run but a group's holds
the trigger. -/
theorem queued_group_trigger_rejected :
    ¬ TriggersApart (holdingState { runMap := (∅ : RunMap).put groupRun } [.compensate rootScope none thrownBy none none]) := fun apart => by
  refine apart.grouped groupRun (by simp [holdingState]) (by simp [groupRun, endsGroup]) ?_
  simp [queuedTriggers, Laws.State.allSignals, holdingState, groupRun, pendingRun, Laws.Step.triggersOf_compensate, queuedTrigger]

/-- A run trigger whose activation its counter has not issued breaks `Laws.State.RunTriggersCounted`. -/
theorem uncounted_trigger_rejected :
    ¬ Laws.State.RunTriggersCounted (holdingState { runMap := (∅ : RunMap).put { pendingRun with trigger := { thrownBy with activation := 2 } } } []) :=
  fun counted => by
    obtain ⟨count, member, named⟩ := counted _ (Laws.State.mem_put_new _ _)
    obtain ⟨instance_, element, role, below⟩ := named
    have found := Laws.State.mem_counts.mp member
    simp only [instance_, element, role, holdingState, Laws.State.triggerKey, thrownBy, Std.ExtTreeMap.getElem?_insert,
      Std.LawfulEqOrd.compare_eq_iff_eq] at found
    simp at found
    simp at below
    omega

/-- So does a group's nested run whose trigger's activation was not issued, though no held trigger names it. -/
theorem uncounted_group_rejected :
    ¬ Laws.State.RunTriggersCounted (holdingState { runMap := (∅ : RunMap).put { groupRun with trigger := { thrownBy with activation := 2 } } } []) :=
  fun counted => by
    obtain ⟨count, member, named⟩ := counted _ (Laws.State.mem_put_new _ _)
    obtain ⟨instance_, element, role, below⟩ := named
    have found := Laws.State.mem_counts.mp member
    simp only [instance_, element, role, holdingState, Laws.State.triggerKey, thrownBy, Std.ExtTreeMap.getElem?_insert,
      Std.LawfulEqOrd.compare_eq_iff_eq] at found
    simp at found
    simp at below
    omega

/-- A queued Cancel raise from a scope occurrence not yet issued breaks `TriggersApart`. -/
theorem unissued_raise_rejected :
    ¬ TriggersApart (holdingState {} [.raise .cancel { element := thrower, scope := unissuedScope, activation := 1, thrower := some (throwerIn unissuedScope) }]) :=
  fun apart => Laws.State.unissued_of_count (parent := rootScope) (element := thrower) (ordinal := 0)
    (by simp [holdingState]) (by simp [Laws.State.slotCount, holdingState])
    (apart.issued { element := thrower, scope := unissuedScope, activation := 1, thrower := some (throwerIn unissuedScope) }
      (by simp [Laws.State.allSignals, holdingState, Laws.Step.triggersOf_raise, Laws.State.isCancel_cancel]))

/-- An unbegun reservation of the first occurrence of `T` in the root scope occurrence, with a Cancel raise queued from
that occurrence. -/
def reservedRaise : State :=
  { holdingState {} [.raise .cancel { element := thrower, scope := rootScope, activation := 1, thrower := some (throwerIn rootScope) }] with
    occurrenceMap := Laws.State.ofOccurrences [{ id := throwerIn rootScope, element := thrower, scope := rootScope, activation := 1, position := 1, begun := false }] }

/-- A queued trigger that names an unbegun reservation breaks `TriggersApart`: beginning the reservation would throw
from a key the trigger already holds. -/
theorem reserved_trigger_rejected : ¬ TriggersApart reservedRaise := fun apart =>
  apart.unreserved _ (Laws.State.mem_ofOccurrences_singleton.mpr rfl) rfl
    { processInstanceId := reservedRaise.instanceOf rootScope, element := thrower, activation := 1, role := .element }
    (List.mem_append_right _ (by
      simp [queuedTriggers, Laws.State.allSignals, reservedRaise, holdingState, Laws.Step.triggersOf_raise, Laws.State.isCancel_cancel,
        queuedTrigger, scopeIds]))
    rfl

/-- A group that keeps no record breaks `RecordsFilled`. -/
theorem empty_group_rejected :
    ¬ RecordsFilled (holdingState { runMap := (∅ : RunMap).put { pendingRun with
        pending := (∅ : Records Compensable).insert recordA.completion { recordA with handler := none } } } []) := fun filled => by
  obtain ⟨child, inside, -⟩ := (filled.2 { pendingRun with
      pending := (∅ : Records Compensable).insert recordA.completion { recordA with handler := none } }
    (by simp [holdingState]) { recordA with handler := none }
    (by simp [Laws.State.Keyed.values_eq, Laws.State.Keyed.values_single])).1 rfl
  simp [recordA, Laws.State.Keyed.empty_values] at inside

/-- A group's nested run whose context no run holds breaks `GroupsHeld`. -/
theorem unheld_group_rejected : ¬ GroupsHeld (holdingState { runMap := (∅ : RunMap).put groupRun } []) := fun held => by
  rcases held groupRun (by simp [holdingState]) (by simp [groupRun, endsGroup]) with opening | ⟨owner, inside, holds⟩
  · cases opening
  · obtain rfl : owner = groupRun := by simpa [holdingState] using inside
    simp [groupRun, pendingRun] at holds

end Kernel.Proofs.Compensation
