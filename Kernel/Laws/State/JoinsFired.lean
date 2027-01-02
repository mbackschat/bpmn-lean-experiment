module

public import Kernel.Laws.State.ReachKept

/-! # Laws of the kernel state: what the firings of other joins leave a join slot

A round fires every join ready at one rest, each in its turn (`Step.fireJoin`), so a later one's offer reads a state the
earlier ones changed. `JoinsFired` is that change, for any set of join slots: they consumed arrivals of their own, whose
reach entries went with them, and nothing else a parked join's offer reads moved. It is reflexive and transitive, so each
firing proves it alone. Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.State

open Kernel

/-- The join slot of the parked arrival `waiting`: its occurrence's scope occurrence and element, which is the join its
flow leads to (`ParkedTargets`). -/
def joinSlotOf (waiting : Parked) : SlotKey := { scope := waiting.occurrence.scope, element := waiting.occurrence.element }

/-- From `s` to `t` joins at the join slots `fired` fired: of what a parked join's offer reads, only their own arrivals
went, with the reach entries those arrivals held. -/
structure JoinsFired (fired : SlotKey → Prop) (s t : State) : Prop where
  scopes : t.scopeMap = s.scopeMap
  records : t.occurrenceMap = s.occurrenceMap
  variables : t.variables = s.variables
  time : t.logicalTimeMs = s.logicalTimeMs
  resumes : t.slots.compensation.resumes = s.slots.compensation.resumes
  parked : ∀ w ∈ t.slots.parked, w ∈ s.slots.parked
  kept : ∀ w ∈ s.slots.parked, ¬ fired (joinSlotOf w) → w ∈ t.slots.parked
  reach : ∀ scope key, key ∈ t.reachIn.getD scope ∅ → key ∈ s.reachIn.getD scope ∅
  reachKept : ∀ scope key, key ∈ s.reachIn.getD scope ∅ → key ∈ t.reachIn.getD scope ∅ ∨
    ∃ w ∈ s.slots.parked, fired (joinSlotOf w) ∧ w.occurrence.scope = scope ∧ key = .parked w.flow

/-- A change of nothing a parked join's offer reads is one no join fired. -/
theorem JoinsFired.same {fired : SlotKey → Prop} {s t : State} (scopes : t.scopeMap = s.scopeMap)
    (records : t.occurrenceMap = s.occurrenceMap) (variables : t.variables = s.variables)
    (time : t.logicalTimeMs = s.logicalTimeMs) (slots : t.slots = s.slots) (reach : t.reachIn = s.reachIn) :
    JoinsFired fired s t where
  scopes := scopes
  records := records
  variables := variables
  time := time
  resumes := by rw [slots]
  parked _ member := slots ▸ member
  kept _ member _ := slots ▸ member
  reach _ _ member := reach ▸ member
  reachKept _ _ member := .inl (reach ▸ member)

theorem JoinsFired.trans {first second : SlotKey → Prop} {s t u : State} (one : JoinsFired first s t)
    (two : JoinsFired second t u) : JoinsFired (fun slot => first slot ∨ second slot) s u where
  scopes := two.scopes.trans one.scopes
  records := two.records.trans one.records
  variables := two.variables.trans one.variables
  time := two.time.trans one.time
  resumes := two.resumes.trans one.resumes
  parked w member := one.parked w (two.parked w member)
  kept w member apart := two.kept w (one.kept w member fun fired => apart (.inl fired)) fun fired => apart (.inr fired)
  reach scope key member := one.reach scope key (two.reach scope key member)
  reachKept scope key member := by
    rcases one.reachKept scope key member with stays | ⟨w, parked, fired, rest⟩
    · rcases two.reachKept scope key stays with stays | ⟨w, parked, fired, rest⟩
      · exact .inl stays
      · exact .inr ⟨w, one.parked w parked, .inr fired, rest⟩
    · exact .inr ⟨w, parked, .inl fired, rest⟩

/-- What a firing's body leaves of the running micro-step's batch and draft: completions queued behind the batch, and
nothing else, under the same issuer and status. -/
structure QueuesCompletions (s t : State) : Prop where
  status : t.status = s.status
  issuing : t.issuing = s.issuing
  draft : t.draft = s.draft
  writes : t.writes = s.writes
  tokens : t.batchTokens = s.batchTokens
  signals : ∃ completions, t.batchSignals = s.batchSignals ++ completions ∧
    ∀ signal ∈ completions, ∃ id leave writes rule, signal = .complete id leave writes rule

theorem QueuesCompletions.refl (s : State) : QueuesCompletions s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, [], by simp, fun _ inside => by cases inside⟩

/-- No firing changes nothing. -/
theorem JoinsFired.refl (fired : SlotKey → Prop) (s : State) : JoinsFired fired s s := .same rfl rfl rfl rfl rfl rfl

/-- Firings of some slots are firings of any more. -/
theorem JoinsFired.mono {fired more : SlotKey → Prop} {s t : State} (change : JoinsFired fired s t)
    (wider : ∀ slot, fired slot → more slot) : JoinsFired more s t :=
  { change with
    kept := fun w member apart => change.kept w member fun went => apart (wider _ went)
    reachKept := fun scope key member => (change.reachKept scope key member).imp_right fun ⟨w, held, went, rest⟩ =>
      ⟨w, held, wider _ went, rest⟩ }

/-- A key the index holds is one it counts. -/
theorem mem_of_reachCount {index : ReachIndex} {scope : ScopeOccurrenceId} {key : ReachKey}
    (counted : reachCount index scope key ≠ 0) : key ∈ index.getD scope ∅ := by
  by_cases held : key ∈ index.getD scope ∅
  · exact held
  · exact absurd (by unfold reachCount; exact Std.ExtTreeMap.getD_eq_fallback held) counted

/-- Unmarking entries adds no key, and loses only keys of entries it unmarks. -/
theorem mem_reachUnmark {index : ReachIndex} (positive : ReachPositive index)
    (entries : List (ScopeOccurrenceId × ReachKey)) (scope : ScopeOccurrenceId) (key : ReachKey) :
    (key ∈ (reachUnmark index entries).getD scope ∅ → key ∈ index.getD scope ∅) ∧
      (key ∈ index.getD scope ∅ → key ∈ (reachUnmark index entries).getD scope ∅ ∨ (scope, key) ∈ entries) := by
  constructor
  · intro member
    have counted := reachUnmark_positive positive entries scope key member
    rw [reachUnmark_count] at counted
    exact mem_of_reachCount (by omega)
  · intro member
    have counted := positive scope key member
    by_cases listed : (scope, key) ∈ entries
    · exact .inr listed
    · refine .inl (mem_of_reachCount ?_)
      rw [reachUnmark_count, List.count_eq_zero_of_not_mem listed]
      simpa using counted

/-- Taking arrivals of one join slot off their join is a firing of that slot. -/
theorem unpark_fired {s : State} {consumed : List Parked} {slot : SlotKey} (positive : ReachPositive s.reachIn)
    (own : ∀ w ∈ consumed, w ∈ s.slots.parked → joinSlotOf w = slot) : JoinsFired (· = slot) s (s.unpark consumed) := by
  have parked : ∀ w : Parked, w ∈ (s.unpark consumed).slots.parked ↔ w ∈ s.slots.parked ∧ w ∉ consumed := fun w => by
    rw [unpark_eq]
    simp only [FeatureSlots.parked]
    rw [mem_parkedList, mem_parkedList, Std.ExtTreeMap.getElem?_filter']
    cases s.slots.parkedMap[w.occurrence]? with
    | none => simp
    | some flow =>
      simp only [Option.filter]
      split
      · rename_i apart
        constructor
        · intro same; cases same; exact ⟨rfl, by simpa using apart⟩
        · exact fun held => held.1
      · rename_i listed
        simp only [reduceCtorEq, false_iff, not_and, Decidable.not_not]
        intro same
        cases same
        simpa using listed
  have reachIn : (s.unpark consumed).reachIn =
      reachUnmark s.reachIn ((State.unparkedOf s.slots.parkedMap consumed).flatMap Parked.reach) := by rw [unpark_eq]
  refine ⟨by rw [unpark_eq], by rw [unpark_eq], by rw [unpark_eq], by rw [unpark_eq], by rw [unpark_eq],
    fun w member => ((parked w).mp member).1, fun w member apart => (parked w).mpr ⟨member, fun listed => apart (own w listed member)⟩,
    fun scope key member => ?_, fun scope key member => ?_⟩
  · rw [reachIn] at member
    exact (mem_reachUnmark positive _ scope key).1 member
  · rw [reachIn]
    refine ((mem_reachUnmark positive _ scope key).2 member).imp_right fun listed => ?_
    obtain ⟨w, taken, held⟩ := List.mem_flatMap.mp listed
    obtain ⟨here, inside⟩ := mem_unparkedOf.mp taken
    rw [parkedReach_def] at held
    cases List.mem_singleton.mp held
    exact ⟨w, here, own w (by simpa using inside) here, rfl, rfl⟩

end Kernel.Laws.State
