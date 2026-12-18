module

public import Kernel.Laws.Step
public import Kernel.Laws.State
public import Kernel.Laws.State.Reach

/-! # Laws of the step function: scope entries commute

T66's exact-content diamond on the scope map (DC21): two units each entering a scope occurrence, through the real
`Step.microStep` with each one's reach reports emptied once it ran, as `Step.settle` runs them, reach exactly equal
states in either order. Every identity a micro-step issues is its own unit's (`Issue.fresh unit n`, DC12), its position
included (DC25), so the two scope keys differ because the units do: no premise separates the elements or parents,
orders the units, or counts busy work.
-/

@[expose] public section

namespace Kernel.Laws.Step

open Kernel Kernel.Step Kernel.Laws.State

/-- The micro-step of `unit` that enters a scope occurrence of `element` in `parent`, holding no variables. -/
def enterStep (hooks : Hooks) (ctx : Ctx) (unit : UnitKey) (cause : Cause) (element : ElementId)
    (parent : ScopeOccurrenceId) (state : State) : Outcome :=
  microStep hooks ctx unit cause none parent (fun t => .ok (t.enterScope element parent [] none).1) state

/-- The state `enterStep` leaves: the scope occurrence `State.enterScope` enters under `unit`'s issuer, the transition
journalled (`journalDraft`), the empty batch queued (`State.queueBatch`), the issuer reset. -/
def entered (unit : UnitKey) (cause : Cause) (element : ElementId) (parent : ScopeOccurrenceId) (s : State) : State :=
  { (journalDraft unit cause none parent ({ s with issuing := unit, issueNext := 0 }.enterScope element parent [] none).1).queueBatch
      unit with issuing := .ofRoot .seed, issueNext := 0 }

/-- An entering micro-step of a unit that has not run, from a state with no running batch, nothing cancelled and no
write logged, under hooks whose notification of no writes changes nothing, commits `entered`. -/
theorem enterStep_ok {hooks : Hooks} {ctx : Ctx} (quiet : ∀ t, hooks.written ctx [] t = .ok t)
    {unit : UnitKey} (cause : Cause) (element : ElementId) (parent : ScopeOccurrenceId) {s : State}
    (unbatched : Unbatched s) (clean : s.draft.cancelled = []) (unwritten : s.writes = [])
    (fresh : s.transitions.contains unit = false) (unseeded : unit ≠ .ofRoot .seed) (running : s.status = .running) :
    enterStep hooks ctx unit cause element parent s = .ok (entered unit cause element parent s) := by
  obtain ⟨signals, tokens, intents⟩ := unbatched
  refine microStep_of fresh unseeded rfl (absorb_quiet (by rw [enterScope_eq]; simp [signals]))
    ((conclude_quiet (fun t => by rw [enterScope_eq]; simpa [unwritten] using quiet t) (by rw [enterScope_eq]; exact clean)
      (by rw [enterScope_eq]; simp [signals]) (by rw [enterScope_eq]; exact unwritten)
      (by rw [enterScope_eq]; exact running)).trans ?_)
  simp [entered, journalDraft_eq, enterScope_eq, queueBatch_grouped_eq, signals, tokens, intents]

theorem entered_unbatched (unit : UnitKey) (cause : Cause) (element : ElementId) (parent : ScopeOccurrenceId) {s : State}
    (_unbatched : Unbatched s) : Unbatched (entered unit cause element parent s) :=
  queueBatch_unbatched _ unit

theorem entered_cancelled (unit : UnitKey) (cause : Cause) (element : ElementId) (parent : ScopeOccurrenceId) (s : State) :
    (entered unit cause element parent s).draft.cancelled = [] := by
  simp only [entered, queueBatch_grouped_eq, journalDraft_eq]

theorem entered_status (unit : UnitKey) (cause : Cause) (element : ElementId) (parent : ScopeOccurrenceId) (s : State) :
    (entered unit cause element parent s).status = s.status := by
  simp only [entered, queueBatch_grouped_eq, journalDraft_eq, enterScope_eq]

theorem entered_writes (unit : UnitKey) (cause : Cause) (element : ElementId) (parent : ScopeOccurrenceId) (s : State) :
    (entered unit cause element parent s).writes = [] := by
  simp only [entered, queueBatch_grouped_eq, journalDraft_eq]

theorem entered_contains {unit other : UnitKey} (cause : Cause) (element : ElementId) (parent : ScopeOccurrenceId)
    {s : State} (apart : unit ≠ other) :
    (entered unit cause element parent s).transitions.contains other = s.transitions.contains other := by
  simp only [entered, queueBatch_grouped_eq, journalDraft_eq, enterScope_eq]
  rw [Std.ExtTreeMap.contains_insert]
  cases same : compare unit other
  · simp
  · exact absurd (Std.LawfulEqCmp.eq_of_compare same) apart
  · simp

/-- **Scope entries commute.** Two units, each entering a scope occurrence, run in either order through the real
micro-step, each one's reach reports emptied once it ran (`Step.settle`), to exactly equal states, their elements,
parents and causes arbitrary. -/
theorem scope_entries_commute {hooks : Hooks} {ctx : Ctx} (quiet : ∀ t, hooks.written ctx [] t = .ok t)
    {u v : UnitKey} (distinct : u ≠ v) (seedU : u ≠ .ofRoot .seed) (seedV : v ≠ .ofRoot .seed)
    (cause cause' : Cause) (element element' : ElementId) (parent parent' : ScopeOccurrenceId) {s : State}
    (unbatched : Unbatched s) (clean : s.draft = {}) (unwritten : s.writes = []) (newU : s.transitions.contains u = false)
    (newV : s.transitions.contains v = false) (freshU : s.scopeMap[parent.child element (.fresh u 0)]? = none)
    (freshV : s.scopeMap[parent'.child element' (.fresh v 0)]? = none) (running : s.status = .running) :
    (enterStep hooks ctx u cause element parent s).bind (fun t =>
        (enterStep hooks ctx v cause' element' parent' { t with reporting := [] }).map ({ · with reporting := [] })) =
      (enterStep hooks ctx v cause' element' parent' s).bind (fun t =>
        (enterStep hooks ctx u cause element parent { t with reporting := [] }).map ({ · with reporting := [] })) := by
  have cancelled : s.draft.cancelled = [] := by simp [clean]
  rw [enterStep_ok quiet cause element parent unbatched cancelled unwritten newU seedU running,
    enterStep_ok quiet cause' element' parent' unbatched cancelled unwritten newV seedV running]
  simp only [Except.bind]
  rw [enterStep_ok (s := { entered u cause element parent s with reporting := [] }) quiet cause' element' parent'
      (entered_unbatched u cause element parent unbatched) (entered_cancelled ..) (entered_writes ..)
      ((entered_contains cause element parent distinct).trans newV) seedV ((entered_status ..).trans running),
    enterStep_ok (s := { entered v cause' element' parent' s with reporting := [] }) quiet cause element parent
      (entered_unbatched v cause' element' parent' unbatched) (entered_cancelled ..) (entered_writes ..)
      ((entered_contains cause' element' parent' (Ne.symm distinct)).trans newU) seedU ((entered_status ..).trans running)]
  simp only [Except.map]
  have issues : ∀ i j, Issue.fresh u i ≠ Issue.fresh v j := fun _ _ same => distinct (Issue.fresh.inj same).1
  have keys : parent.child element (.fresh u 0) ≠ parent'.child element' (.fresh v 0) := fun same => by
    have segments := ScopeOccurrenceId.child_eq_iff.mp same
    rw [← ScopeOccurrenceId.child_eq_iff.mp (rfl : parent'.child element' (.fresh v 0) = _)] at segments
    exact issues 0 0 (ScopeSegment.mk.inj (List.cons.inj segments).1).2
  have apart : compare (parent.child element (.fresh u 0)) (parent'.child element' (.fresh v 0)) ≠ .eq :=
    fun same => keys (Std.LawfulEqCmp.eq_of_compare same)
  have apart' : compare (parent'.child element' (.fresh v 0)) (parent.child element (.fresh u 0)) ≠ .eq :=
    fun same => keys (Std.LawfulEqCmp.eq_of_compare same).symm
  obtain ⟨signals, tokens, intents⟩ := unbatched
  congr 1
  simp only [entered, journalDraft_eq, enterScope_eq, queueBatch_grouped_eq, Option.getD_none, clean, signals, tokens, intents,
    List.zipIdx_nil, List.foldl_nil, List.isEmpty_nil, ite_true]
  congr 1
  case e_scopeMap | e_variables => exact Keyed.insert_comm_ne _ _ _ keys
  case e_issued => exact Keyed.insert_pairs_comm _ _ _ _ _ (issues 0 0) (issues 0 1) (issues 1 0) (issues 1 1)
  case e_transitions => exact Keyed.insert_comm_ne _ _ _ distinct
  case e_offerRounds =>
    exact offerCounted_comm distinct newU newV rfl rfl rfl rfl rfl (Laws.State.offerCounted_congr rfl rfl) rfl
      (Laws.State.offerCounted_congr rfl rfl)
  case e_busyCount =>
    simp only [Std.ExtTreeMap.getElem?_insert, apart, apart', ite_false, freshU, freshV, Option.toList_none,
      List.filterMap_nil, busyUnmark_nil]
    exact busyMark_swap ..
  case e_idled =>
    simp only [Std.ExtTreeMap.getElem?_insert, apart, apart', ite_false, freshU, freshV, Option.toList_none,
      List.filterMap_nil, idleReport_nil]
    exact idleReport_comm ..
  case e_reachIn =>
    simp only [Std.ExtTreeMap.getElem?_insert, apart, apart', ite_false, freshU, freshV, Option.toList_none,
      List.flatMap_nil, reachUnmark_nil]
    exact reachMark_swap ..
  case e_owners =>
    simp only [ownerIn, Std.ExtTreeMap.getElem?_insert, apart, apart', ite_false, freshU, freshV, Option.bind_none,
      Laws.State.ownersDrop_none, Laws.State.ownersPut_none]
  case e_calledIn | e_leftInstances =>
    simp only [Laws.State.calledAt_def, Std.ExtTreeMap.getElem?_insert, apart, apart', ite_false, freshU, freshV, Option.toList_none,
      List.filterMap_nil, Laws.State.countUnmark_def, Laws.State.leftRecord_def, List.foldl_nil]

end Kernel.Laws.Step
