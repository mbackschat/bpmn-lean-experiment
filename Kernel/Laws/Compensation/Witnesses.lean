module

public import Kernel.Laws.Compensation.Rules
public import Kernel.Laws.Compensation.Runs
public import Kernel.Laws.State.Key
public import Kernel.Laws.State.Occurrence

/-! # Laws of compensation and Transaction cancellation: the witnesses

The non-vacuity witnesses of `Kernel.Laws.Compensation.Rules`: values that satisfy each law and, where the law could
otherwise hold of everything, values that violate it. They read the rules alone, so they stay outside
`Kernel.Feature.Compensation`'s rebuild cone (guard 15). Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.Compensation

open Kernel

/-! ## Keyed witness maps -/

/-- Witness records under their completion positions, as a run holds them pending and retention holds them. -/
def recordsAt (records : List Compensable) : Records Compensable := Laws.State.Keyed.ofList (·.completion) records

theorem mem_recordsAt {records : List Compensable} (apart : (records.map (·.completion)).Nodup) {record : Compensable} :
    record ∈ (recordsAt records).values ↔ record ∈ records := by
  rw [Laws.State.Keyed.values_eq]
  exact Laws.State.Keyed.mem_ofList apart

/-- One handler running in its context. -/
def runningAt (context : ScopeOccurrenceId) (record : Compensable) : TreeMap ScopeOccurrenceId Compensable compare :=
  (∅ : TreeMap ScopeOccurrenceId Compensable compare).insert context record

theorem mem_runningAt {context : ScopeOccurrenceId} {held record : Compensable} :
    record ∈ (runningAt context held).values ↔ record = held := by
  rw [runningAt, Laws.State.Keyed.values_eq, Laws.State.Keyed.values_single, List.mem_singleton]

@[simp] theorem values_none {κ ν : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ] :
    (∅ : TreeMap κ ν compare).values = [] := by
  rw [Laws.State.Keyed.values_eq, Laws.State.Keyed.values_empty]

/-! ## Non-vacuity

Two records: `A` completed first and a Sequence Flow leads from `A` to `B`, so `B`'s handler runs first. -/

def subjectA : ElementId := ⟨"A"⟩
def subjectB : ElementId := ⟨"B"⟩
def outer : ScopeOccurrenceId := .ofSegments []
/-- The context entered in `outer` for `B`'s handler. -/
def inner : ScopeOccurrenceId := .ofSegments [{ element := ⟨"UndoB"⟩, ordinal := 0 }]

def recordA : Compensable :=
  { subject := subjectA, handler := some ⟨"UndoA"⟩, scope := outer, completion := .committed 1
    occurrence := { processInstanceId := .named "I", element := subjectA, activation := 1, role := .element } }
def recordB : Compensable :=
  { subject := subjectB, handler := some ⟨"UndoB"⟩, scope := outer, completion := .committed 2
    occurrence := { processInstanceId := .named "I", element := subjectB, activation := 1, role := .element } }
def innerRecord : Compensable := { recordB with scope := inner, completion := .committed 4 }

theorem apartOne (record : Compensable) : ([record].map (·.completion)).Nodup := by simp
theorem apartAB : ([recordA, recordB].map (·.completion)).Nodup := by simp [recordA, recordB]
theorem apartABI : ([recordA, recordB, innerRecord].map (·.completion)).Nodup := by simp [recordA, recordB, innerRecord]
theorem apartAI : ([recordA, innerRecord].map (·.completion)).Nodup := by simp [recordA, innerRecord]

def flowAB (sources : List ElementId) (target : ElementId) : Bool := sources.contains subjectA && target == subjectB
def noBoundaries (_ : ElementId) : List ElementId := []
def nothing (_ : ElementId) : List String := []

def precedesAB : Compensable → Compensable → Prop :=
  Precedes flowAB noBoundaries
    (fun record other => Issue.notAfter UnitKey.breadth.val other.completion record.completion = false) nothing nothing fun _ _ => False

def trigger : OccurrenceName := { processInstanceId := .named "p", element := ⟨"Throw"⟩, activation := 1, role := .element }
def both : CompensationRun :=
  { trigger, scope := outer, pending := recordsAt [recordA, recordB], leave := none, onEnd := .resume none }
def afterFirst : CompensationRun := { both with pending := recordsAt [recordA], running := runningAt inner recordB }

theorem mem_both {record : Compensable} : record ∈ both.pending.values ↔ record = recordA ∨ record = recordB := by
  rw [both, mem_recordsAt apartAB]
  simp

theorem mem_afterFirst {record : Compensable} : record ∈ afterFirst.pending.values ↔ record = recordA := by
  rw [afterFirst, mem_recordsAt (apartOne _), List.mem_singleton]

theorem a_precedes_b : precedesAB recordA recordB :=
  .inr ⟨by simp [recordA, recordB], .inr (.inl (by simp [flowAB, recordA, recordB, subjectA, subjectB]))⟩

theorem b_not_precedes_a : ¬ precedesAB recordB recordA := by
  simp [precedesAB, Precedes, recordA, recordB, flowAB, noBoundaries, nothing, subjectA, subjectB]

theorem b_not_precedes_b : ¬ precedesAB recordB recordB := by
  simp [precedesAB, Precedes, recordB, noBoundaries, flowAB]

theorem a_ne_b : recordA ≠ recordB := by
  simp [recordA, recordB, subjectA, subjectB]

theorem b_ready : Ready precedesAB both recordB := by
  refine ⟨mem_both.mpr (.inr rfl), by simp [both], fun other mem => ?_⟩
  rw [List.mem_append, mem_both] at mem
  simp only [both, values_none, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact b_not_precedes_a
  · exact b_not_precedes_b

theorem a_not_ready : ¬ Ready precedesAB both recordA := fun ready =>
  ready.2.2 recordB (List.mem_append_left _ (mem_both.mpr (.inr rfl))) a_precedes_b

/-- The run starts `B`'s handler alone and keeps `A`'s pending. -/
theorem starts_b_first : Advances precedesAB both afterFirst [recordB] := by
  refine ⟨fun record => ?_, fun record => ?_, fun record => ?_, rfl⟩
  · constructor
    · intro mem
      rw [List.mem_singleton] at mem
      exact mem ▸ b_ready
    · intro ready
      rcases mem_both.mp ready.1 with rfl | rfl
      · exact absurd ready a_not_ready
      · exact List.mem_singleton_self _
  · rw [mem_afterFirst]
    constructor
    · rintro rfl
      exact ⟨mem_both.mpr (.inl rfl), a_not_ready⟩
    · rintro ⟨mem, unready⟩
      rcases mem_both.mp mem with rfl | rfl
      · rfl
      · exact absurd b_ready unready
  · simp only [afterFirst, mem_runningAt, both, values_none, List.not_mem_nil, List.mem_singleton, false_or]

/-- Starting both handlers at once, as CIB does (CIB-DEV-0011), is rejected. -/
theorem starts_both_rejected : ¬ Advances precedesAB both { afterFirst with pending := ∅ } [recordA, recordB] :=
  fun law => a_not_ready ((law.1 recordA).1 (by simp))

/-- A trigger in `outer` takes `A` and `B` and leaves the record of `inner`. -/
theorem takes_visible : TakesOut (· = outer) none { retained := recordsAt [recordA, recordB, innerRecord] }
    { retained := recordsAt [innerRecord] } both := by
  refine ⟨fun record => ?_, fun record => ?_⟩
  · rw [mem_both, mem_recordsAt apartABI]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | rfl) <;> simp [recordA, recordB]
    · rintro ⟨mem, scope, _⟩
      rcases mem with rfl | rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
      · simp [innerRecord, recordB, inner, outer] at scope
  · rw [mem_recordsAt apartABI, mem_recordsAt (apartOne _)]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro rfl
      exact ⟨.inr (.inr rfl), by simp [innerRecord, recordB, inner, outer]⟩
    · rintro ⟨mem, unselected⟩
      rcases mem with rfl | rfl | rfl
      · exact absurd ⟨rfl, by simp⟩ unselected
      · exact absurd ⟨rfl, by simp⟩ unselected
      · rfl

/-- Keeping `A` retained after the run took it, so that a second trigger compensates it again, is rejected. -/
theorem keeps_taken_rejected :
    ¬ TakesOut (· = outer) none { retained := recordsAt [recordA, recordB] } { retained := recordsAt [recordA] } both :=
  fun law => law.once (record := recordA) (mem_both.mpr (.inl rfl)) ((mem_recordsAt (apartOne _)).mpr (by simp))

def begun : State := { instanceId := "p", slots := { compensation := { runMap := (∅ : RunMap).put both } } }

/-! A second trigger in `outer` while the first run waits for `B`'s handler and keeps `A`'s pending: `C` completed
after the first trigger. -/

def subjectC : ElementId := ⟨"C"⟩
def recordC : Compensable :=
  { subject := subjectC, handler := some ⟨"UndoC"⟩, scope := outer, completion := .committed 3
    occurrence := { processInstanceId := .named "I", element := subjectC, activation := 1, role := .element } }
def secondTrigger : OccurrenceName := { trigger with activation := 2 }
def second : CompensationRun :=
  { trigger := secondTrigger, scope := outer, pending := recordsAt [recordC], leave := none, onEnd := .resume none }
def undoC : ScopeOccurrenceId := .ofSegments [{ element := ⟨"UndoC"⟩, ordinal := 0 }]
def secondBegun : CompensationRun := { second with pending := ∅, running := runningAt undoC recordC }
def inProgress : Compensations := { retained := recordsAt [recordC], runMap := (∅ : RunMap).put afterFirst }

theorem apartAC : ([recordA, recordC].map (·.completion)).Nodup := by simp [recordA, recordC]

theorem mem_inProgress {record : Compensable} : record ∈ inProgress.retained.values ↔ record = recordC := by
  rw [inProgress, mem_recordsAt (apartOne _), List.mem_singleton]

theorem in_progress_apart : ClaimsApart inProgress := by
  intro run mem record held kept
  simp [inProgress] at mem
  subst mem
  rw [mem_inProgress] at kept
  subst kept
  rcases List.mem_append.mp held with pending | running
  · rw [mem_afterFirst] at pending
    simp [recordA, recordC, subjectA, subjectC] at pending
  · simp only [afterFirst, mem_runningAt] at running
    simp [recordB, recordC, subjectB, subjectC] at running

/-- The second run takes `C` alone, the record still retained. -/
theorem second_takes_remaining : TakesOut (· = outer) none inProgress { retained := ∅ } second := by
  refine ⟨fun record => ?_, fun record => ?_⟩
  · rw [second, mem_recordsAt (apartOne _), mem_inProgress, List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨rfl, rfl, by simp⟩
    · rintro ⟨rfl, _⟩
      rfl
  · rw [mem_inProgress]
    simp only [values_none, List.not_mem_nil, false_iff]
    rintro ⟨rfl, unselected⟩
    exact unselected ⟨rfl, by simp⟩

/-- Taking `A` again, which the first run claimed, is rejected. -/
theorem second_retakes_claimed_rejected :
    ¬ TakesOut (· = outer) none inProgress { retained := ∅ } { second with pending := recordsAt [recordA, recordC] } :=
  fun law => by
    have := ((law.1 recordA).1 ((mem_recordsAt apartAC).mpr (by simp))).1
    rw [mem_inProgress] at this
    simp [recordA, recordC, subjectA, subjectC] at this

/-- `B`'s handler completing in its context `inner` releases the first run alone. -/
theorem undoC_ne_inner : (compare undoC inner == .eq) = false ∧ (compare inner undoC == .eq) = false := by
  have apart : undoC ≠ inner := by simp [undoC, inner]
  exact ⟨beq_false_of_ne fun same => apart (Std.LawfulEqOrd.eq_of_compare same),
    beq_false_of_ne fun same => apart (Std.LawfulEqOrd.eq_of_compare same).symm⟩

theorem releases_first_only :
    ReleasesOwn inner [afterFirst, secondBegun] [{ afterFirst with running := ∅ }, secondBegun] := by
  have own : (runningAt inner recordB).erase inner = ∅ := by
    apply Std.ExtTreeMap.ext_getElem?
    intro k
    rw [runningAt, Std.ExtTreeMap.getElem?_erase, Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getElem?_empty]
    by_cases same : compare inner k = .eq <;> simp [same]
  have other : (runningAt undoC recordC).erase inner = runningAt undoC recordC :=
    Laws.State.Keyed.erase_of_absent (by
      rw [runningAt, Std.ExtTreeMap.contains_insert, Std.ExtTreeMap.contains_empty, Bool.or_false]
      exact undoC_ne_inner.1)
  simp only [ReleasesOwn, List.map_cons, List.map_nil, afterFirst, secondBegun, own, other]

/-- Releasing every run of the scope `outer`, which would end the second run's wait for `C`'s handler too, is rejected. -/
theorem releases_by_scope_rejected :
    ¬ ReleasesOwn inner [afterFirst, secondBegun] [{ afterFirst with running := ∅ }, { secondBegun with running := ∅ }] :=
  fun law => by
    simp only [ReleasesOwn, List.map_cons, List.map_nil, List.cons.injEq] at law
    have same := congrArg CompensationRun.running law.2.1
    change (∅ : TreeMap ScopeOccurrenceId Compensable compare) = secondBegun.running.erase inner at same
    have differ : (compare inner undoC != .eq) = true := by
      rw [bne_iff_ne, ne_eq, ← beq_iff_eq, undoC_ne_inner.2]
      exact Bool.false_ne_true
    have held : (secondBegun.running.erase inner).contains undoC = true := by
      rw [Std.ExtTreeMap.contains_erase, differ, Bool.true_and]
      simp [secondBegun, runningAt, Std.ExtTreeMap.contains_insert]
    rw [← same, Std.ExtTreeMap.contains_empty] at held
    cases held

theorem completed_with_handler_retained : Retains true (some ⟨"UndoA"⟩) false (some recordA) :=
  ⟨rfl, .inl rfl, rfl⟩

/-- Retaining interrupted work is rejected. -/
theorem interrupted_retained_rejected : ¬ Retains false (some ⟨"UndoA"⟩) false (some recordA) := by
  simp [Retains]

/-- Retaining handler-free work outside an implicit group is rejected. -/
theorem handler_free_retained_rejected : ¬ Retains true none false (some { recordA with handler := none }) := by
  simp [Retains]

theorem leave_drops_inner :
    LeaveDrops inner false { retained := recordsAt [recordA, innerRecord] } { retained := recordsAt [recordA] } := by
  intro _ record
  rw [mem_recordsAt apartAI, mem_recordsAt (apartOne _)]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro rfl
    exact ⟨.inl rfl, by simp [recordA, outer, inner]⟩
  · rintro ⟨rfl | rfl, scope⟩
    · rfl
    · exact absurd rfl scope

/-- Keeping the left scope occurrence's record is rejected. -/
theorem leave_keeps_rejected :
    ¬ LeaveDrops inner false { retained := recordsAt [innerRecord] } { retained := recordsAt [innerRecord] } := fun law =>
  law.noneLeft (record := innerRecord) ((mem_recordsAt (apartOne _)).mpr (List.mem_singleton_self _)) rfl

theorem ends_after_last : EndsOnce { both with pending := ∅ } ⟨"Cancel"⟩ [⟨"Cancel"⟩] :=
  ⟨fun _ => rfl, fun pending => by simp [both] at pending⟩

/-- Taking the Cancel boundary while a handler is still pending is rejected. -/
theorem ends_early_rejected : ¬ EndsOnce both ⟨"Cancel"⟩ [⟨"Cancel"⟩] := fun law => by
  have := law.2 (.inl fun empty => by
    have member := mem_both.mpr (.inl rfl)
    rw [empty, values_none] at member
    cases member)
  simp at this

theorem drop_begins_nothing : DropBeginsNothing true (· = outer) begun { begun with slots := {} } := fun _ =>
  ⟨fun run => ⟨fun mem => by simp at mem, fun ⟨mem, notOuter⟩ => by
    simp [begun] at mem
    subst mem
    exact absurd rfl notOuter⟩, rfl, rfl⟩

/-- Beginning a handler's context while dropping the run is rejected. -/
theorem drop_begins_rejected :
    ¬ DropBeginsNothing true (· = outer) begun { begun with slots := {}, scopeMap := Laws.State.ofScopes [{ id := inner, element := none, position := 0 }] } :=
  fun law => by
    have same := (law rfl).2.1
    simp [begun, Laws.State.scopes_eq] at same
    have member := (Laws.State.mem_ofScopes (scopes := [{ id := inner, element := none, position := 0 }]) (by simp)).mpr
      (List.mem_singleton_self _)
    rw [same, Laws.State.scopeList_empty] at member
    cases member

def failedState : State :=
  { instanceId := "p", status := .failed, failure := some { code := "E", message := none, occurrence := trigger } }

theorem failure_fails : FailsInstance .failsInstance false none failedState := fun _ _ =>
  ⟨rfl, rfl, rfl, rfl, rfl, Laws.State.occurrenceList_empty⟩

/-- Under `failsInstance`, a handler failure that leaves the run's tokens is rejected. -/
theorem failure_continues_rejected :
    ¬ FailsInstance .failsInstance false none { failedState with batchTokens := [.flow ⟨"F"⟩ outer none] } := fun law => by
  have := (law rfl rfl).2.2.2.1
  simp [Laws.State.allQueuedTokens, failedState] at this

/-- Under `failsInstance`, searching on from the trigger's scope occurrence is rejected. -/
theorem failure_searches_on_rejected : ¬ FailsInstance .failsInstance false (some outer) failedState := fun law => by
  have := (law rfl rfl).1
  simp at this

/-- A failure a catcher inside the handler took is no case of the law. -/
theorem caught_inside_unconstrained : FailsInstance .failsInstance true none begun := fun _ caught => by simp at caught

theorem propagates_from_record : PropagatesFromHandler .propagatesFromHandler false innerRecord (some inner) begun :=
  fun _ _ => ⟨rfl, Laws.State.running_ne_failed⟩

/-- Under `propagatesFromHandler`, failing the instance in the handler's context is rejected. -/
theorem propagates_fails_rejected :
    ¬ PropagatesFromHandler .propagatesFromHandler false innerRecord (some inner) failedState := fun law =>
  (law rfl rfl).2 rfl

/-- Under `propagatesFromHandler`, searching from the trigger's scope occurrence, the run's, instead of the one holding
the handler's record is rejected. -/
theorem propagates_from_trigger_rejected :
    ¬ PropagatesFromHandler .propagatesFromHandler false innerRecord (some both.scope) begun := fun law => by
  have := (law rfl rfl).1
  simp [both, innerRecord, recordB, inner, outer] at this

end Kernel.Laws.Compensation
