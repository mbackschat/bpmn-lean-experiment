module

public import Kernel.Laws.State.RemovalKeeps
public import Kernel.Laws.State.Tree
public import Kernel.Laws.State.MultiInstanceRun
public import Kernel.Laws.State.Removal
public import Kernel.Laws.State.Attached
public import Kernel.Laws.State.OwnersKept
public import Kernel.Feature.MultiInstance
public import Kernel.Laws.State.ReachKept
public import Kernel.Laws.State.TokenIndex
public import Kernel.Proofs.Step
import all Kernel.State
import all Kernel.State.Busy
import all Kernel.State.Map
import all Kernel.State.Slots
import all Kernel.State.Items
import all Kernel.State.Occurrence
import all Kernel.State.Reach
import all Kernel.State.Removal
import all Kernel.State.MultiInstanceRun
import all Kernel.Feature.MultiInstance
import all Kernel.State.Tree
import all Kernel.State.Summarized
import all Kernel.Step.Commit

/-! Scratch (K5b gate 2b): the removal laws gate 2's shifted square took as premises (`LeaveBatch`, `LeaveFacts`),
each stated where its owner's laws module would hold it and reading only that owner's bodies (`import all` of the owner,
as the `Kernel.Laws` modules do): `leaveScope_batchSignals` and `leaveScope_runs` are `Kernel.Laws.State.Removal`'s,
`clearRun_keep`, `clearRuns_keep` and `clearRuns_insert` `Kernel.Laws.State.MultiInstanceRun`'s, and `runOf_leaveScope`
and `setRun_leaveScope` `Kernel.Laws.MultiInstance`'s (owner of `runOf?` and `setRun`). Every other module is read
through its public equations. -/

@[expose] public section

namespace K5bInd2.Leave

open Kernel Kernel.Laws.State

variable {le : Issue → Issue → Bool}

/-- **`LeaveBatch`'s law**: leaving a scope occurrence neither reads nor writes the running batch's signals. -/
theorem leaveScope_batchSignals (s : State) (b : List Signal) (scope : ScopeOccurrenceId) :
    ({ s with batchSignals := b } : State).leaveScope le scope = { s.leaveScope le scope with batchSignals := b } := by
  have tree : ({ s with batchSignals := b } : State).subtree le scope = s.subtree le scope :=
    subtree_congr (s := s) (t := { s with batchSignals := b }) rfl le scope
  have keyOf : ({ s with batchSignals := b } : State).keyOf = s.keyOf := funext fun o => by
    rw [keyOf_eq, keyOf_eq]; exact key_congr (instanceOf_congr (s := s) (t := { s with batchSignals := b }) rfl rfl _)
  have items := clearedItems_congr (s := s) (t := { s with batchSignals := b }) rfl rfl scope []
  have inside : ({ s with batchSignals := b } : State).insideHas scope = s.insideHas scope :=
    funext fun x => by rw [insideHas_def, insideHas_def]
  have refs : ({ s with batchSignals := b } : State).refsErase = s.refsErase :=
    refsErase_congr (s := s) (t := { s with batchSignals := b }) rfl rfl rfl
  simp only [inside, refs, State.leaveScope, State.clearInside, State.clearedReach, State.recordCancelled, State.framesOf, scopeOf?_def,
    tree, keyOf, items, calledAt_def, State.calledBelow, insideHas_def, parkedWithin_def, heldWithin_def, scopesBelow_def,
    clearedOccurrences_def, occurrencesAt_def, occurrencesWithin_def, reachReported_def]

/-! ## A body's run across a removal elsewhere (`LeaveFacts.keepA/keepB/storeA/storeB`) -/

/-- `clearRun` keeps a record whose body scope occurrence is not the one cleared. -/
theorem clearRun_keep (owner : ScopeOccurrenceId → Option OccurrenceId) (runs : MultiInstanceMap) (x : ScopeOccurrenceId)
    {o : OccurrenceId} {r : MultiInstanceRecord} (found : runs[o]? = some r) (outside : r.scope ≠ x) :
    (clearRun owner runs x)[o]? = some r := by
  unfold clearRun
  split
  · exact found
  · rename_i body _
    split
    · rename_i hit
      rw [Std.ExtTreeMap.getElem?_erase]
      split
      · rename_i same
        obtain rfl : body = o := Std.LawfulEqCmp.compare_eq_iff_eq.mp same
        rw [found] at hit
        simp only [Option.any_some, beq_iff_eq] at hit
        exact absurd hit outside
      · exact found
    · exact found

/-- `clearRuns` keeps a record whose body scope occurrence it does not clear. -/
theorem clearRuns_keep (owner : ScopeOccurrenceId → Option OccurrenceId) : ∀ (inside : List ScopeOccurrenceId)
    {runs : MultiInstanceMap} {o : OccurrenceId} {r : MultiInstanceRecord}, runs[o]? = some r → r.scope ∉ inside →
    (clearRuns owner runs inside)[o]? = some r
  | [], _, _, _, found, _ => found
  | x :: rest, runs, _, _, found, outside =>
    clearRuns_keep owner rest (runs := clearRun owner runs x)
      (clearRun_keep owner runs x found fun same => outside (same ▸ List.mem_cons_self ..))
      fun member => outside (List.mem_cons_of_mem _ member)

/-- `clearRun` commutes with storing a record whose body scope occurrence is not the one cleared. -/
theorem clearRun_insert (owner : ScopeOccurrenceId → Option OccurrenceId) (runs : MultiInstanceMap) (x : ScopeOccurrenceId)
    (o : OccurrenceId) (v : MultiInstanceRecord) (outside : v.scope ≠ x) :
    clearRun owner (runs.insert o v) x = (clearRun owner runs x).insert o v := by
  unfold clearRun
  split
  · rfl
  · rename_i body _
    by_cases same : body = o
    · subst same
      have miss : (v.scope == x) = false := beq_eq_false_iff_ne.mpr outside
      simp only [Std.ExtTreeMap.getElem?_insert_self, Option.any_some, miss, Bool.false_eq_true, ite_false]
      split
      · apply Std.ExtTreeMap.ext_getElem?; intro k
        simp only [Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getElem?_erase]
        by_cases hk : compare body k = .eq <;> simp [hk]
      · rfl
    · have apart : compare o body ≠ .eq := fun h => same (Std.LawfulEqCmp.compare_eq_iff_eq.mp h).symm
      simp only [Std.ExtTreeMap.getElem?_insert, apart, ite_false]
      split
      · apply Std.ExtTreeMap.ext_getElem?; intro k
        simp only [Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getElem?_erase]
        by_cases hb : compare body k = .eq
        · have ho : compare o k ≠ .eq := fun ho => same ((Std.LawfulEqCmp.compare_eq_iff_eq.mp hb).trans
            (Std.LawfulEqCmp.compare_eq_iff_eq.mp ho).symm)
          simp [hb, ho]
        · simp [hb]
      · rfl

theorem clearRuns_insert (owner : ScopeOccurrenceId → Option OccurrenceId) : ∀ (inside : List ScopeOccurrenceId)
    (runs : MultiInstanceMap) (o : OccurrenceId) (v : MultiInstanceRecord), v.scope ∉ inside →
    clearRuns owner (runs.insert o v) inside = (clearRuns owner runs inside).insert o v
  | [], _, _, _, _ => rfl
  | x :: rest, runs, o, v, outside => by
    show clearRuns owner (clearRun owner (runs.insert o v) x) rest = (clearRuns owner (clearRun owner runs x) rest).insert o v
    rw [clearRun_insert owner runs x o v fun same => outside (same ▸ List.mem_cons_self ..)]
    exact clearRuns_insert owner rest _ o v fun member => outside (List.mem_cons_of_mem _ member)

/-- What leaving a scope occurrence does to the Multi-Instance runs: it clears those inside it. -/
theorem leaveScope_runs (s : State) (scope : ScopeOccurrenceId) :
    (s.leaveScope le scope).slots.multiInstanceMap =
      clearRuns (fun body => (s.scopeOf? body).bind (·.occurrence)) s.slots.multiInstanceMap (s.subtree le scope) := by
  simp only [State.leaveScope, State.clearInside, State.recordCancelled, featureSlotsClear_eq]

/-- **`LeaveFacts.keepA`/`keepB`**: leaving a scope occurrence keeps the run of a body whose scope occurrence lies outside
it. -/
theorem runOf_leaveScope (s : State) (scope : ScopeOccurrenceId) (o : OccurrenceId)
    (outside : ∀ r, s.slots.multiInstanceMap[o]? = some r → r.scope ∉ s.subtree le scope) :
    Feature.MultiInstance.runOf? (s.leaveScope le scope) o = Feature.MultiInstance.runOf? s o := by
  unfold Feature.MultiInstance.runOf?
  rw [leaveScope_runs]
  cases found : s.slots.multiInstanceMap[o]? with
  | some r => rw [clearRuns_keep _ _ found (outside r found)]
  | none =>
    cases kept : (clearRuns (fun body => (s.scopeOf? body).bind (·.occurrence)) s.slots.multiInstanceMap (s.subtree le scope))[o]? with
    | none => rfl
    | some v => rw [clearRuns_sub _ kept] at found; cases found

/-- **`LeaveFacts.storeA`/`storeB`**: storing a body's run commutes with leaving a scope occurrence the body's scope
occurrence lies outside. -/
theorem setRun_leaveScope (t : State) (run : MultiInstanceRun) (scope : ScopeOccurrenceId)
    (outside : run.scope ∉ t.subtree le scope) :
    (Feature.MultiInstance.setRun t run).leaveScope le scope = Feature.MultiInstance.setRun (t.leaveScope le scope) run := by
  have tree : (Feature.MultiInstance.setRun t run).subtree le scope = t.subtree le scope :=
    subtree_congr (s := t) (t := Feature.MultiInstance.setRun t run) rfl le scope
  have keyOf : (Feature.MultiInstance.setRun t run).keyOf = t.keyOf := funext fun o => by
    rw [keyOf_eq, keyOf_eq]; exact key_congr (instanceOf_congr (s := t) (t := Feature.MultiInstance.setRun t run) rfl rfl _)
  have items := clearedItems_congr (s := t) (t := Feature.MultiInstance.setRun t run) rfl rfl scope []
  have inside : (Feature.MultiInstance.setRun t run).insideHas scope = t.insideHas scope :=
    funext fun x => by rw [insideHas_def, insideHas_def]; rfl
  have refs : (Feature.MultiInstance.setRun t run).refsErase = t.refsErase :=
    refsErase_congr (s := t) (t := Feature.MultiInstance.setRun t run) rfl rfl rfl
  have runs := clearRuns_insert (fun body => (t.scopeOf? body).bind (·.occurrence)) (t.subtree le scope)
    t.slots.multiInstanceMap run.occurrence run.asRecord outside
  simp only [Feature.MultiInstance.setRun, State.leaveScope, State.clearInside, State.clearedReach, State.recordCancelled,
    State.framesOf, scopeOf?_def, calledAt_def, State.calledBelow, insideHas_def, parkedWithin_def, heldWithin_def,
    scopesBelow_def, clearedOccurrences_def, occurrencesAt_def, occurrencesWithin_def, reachReported_def,
    featureSlotsClear_eq] at tree keyOf items runs inside refs ⊢
  simp only [tree, keyOf, items, runs, inside, refs]

/-! ## `LeaveFacts.comm`'s first reader frame (calibration sample)

The two removals' commutation reads, in the second removal, the first one's result through every reader of
`State.clearInside` (`subtree`, `clearedOccurrences`, `clearedItems`, `tokensTake`, `scopesBelow`, `parkedWithin`,
`heldWithin`, `calledBelow`, `framesOf`, `keyOf`, the slots' clearing). Each needs a frame: the reader at `sj` is the same
after leaving a scope occurrence apart from `sj`. `subtree_local` is the first, `Kernel.Laws.State.Tree`'s (owner of
`subtree`, `nestedKeys` and `ranks`): it is measured here to price the rest. -/

/-- A position list's step: below `outer`, a key's tail is `outer` itself or still below it. -/
theorem below_tail {outer rest : List ScopeSegment} {seg : ScopeSegment} (hb : State.below outer (seg :: rest) = true) :
    rest = outer ∨ State.below outer rest = true := by
  unfold State.below at hb ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.length_cons] at hb ⊢
  obtain ⟨lt, tail⟩ := hb
  have drop : (seg :: rest).drop (rest.length + 1 - outer.length) = rest.drop (rest.length - outer.length) := by
    rw [show rest.length + 1 - outer.length = (rest.length - outer.length) + 1 by omega]; rfl
  rw [drop] at tail
  rcases Nat.lt_or_ge outer.length rest.length with lt' | ge
  · exact .inr ⟨lt', tail⟩
  · left
    rw [show rest.length - outer.length = 0 by omega] at tail
    simpa using tail

/-- `State.ranks` reads only the scope occurrences between `outer` and its key. -/
theorem ranks_local {s t : State} {outer : List ScopeSegment}
    (same : ∀ x : ScopeOccurrenceId, State.below outer x.segments = true → t.scopeMap[x]? = s.scopeMap[x]?) :
    ∀ inner, (inner = outer ∨ State.below outer inner = true) → t.ranks outer inner = s.ranks outer inner
  | [], _ => rfl
  | seg :: rest, hyp => by
    unfold State.ranks
    by_cases eq : (seg :: rest == outer) = true
    · simp only [eq, ite_true]
    · have hb : State.below outer (seg :: rest) = true := hyp.resolve_left fun h => eq (by simp [h])
      simp only [eq, Bool.false_eq_true, ite_false]
      rw [ranks_local same rest (below_tail hb), scopeOf?_def, scopeOf?_def,
        same (.ofSegments (seg :: rest)) (by rw [ScopeOccurrenceId.ofSegments_segments]; exact hb)]

/-- **`State.subtree` reads only the scope occurrences strictly below its scope**: two states agreeing there give the
same subtree, in the same order. -/
theorem subtree_local {s t : State} {scope : ScopeOccurrenceId}
    (same : ∀ x : ScopeOccurrenceId, State.below scope.segments x.segments = true → t.scopeMap[x]? = s.scopeMap[x]?) :
    t.subtree le scope = s.subtree le scope := by
  have filtered : t.scopeMap.filter (fun k _ => State.below scope.segments k.segments) =
      s.scopeMap.filter (fun k _ => State.below scope.segments k.segments) :=
    Std.ExtTreeMap.ext_getElem? fun k => by
      simp only [Std.ExtTreeMap.getElem?_filter']
      by_cases hk : State.below scope.segments k.segments = true
      · rw [same k hk]
      · cases t.scopeMap[k]? <;> cases s.scopeMap[k]? <;> simp [Option.filter, hk]
  have conv : ∀ (m : ScopeMap), (m.toList.map (·.1)).filter (fun key => State.below scope.segments key.segments) =
      (m.filter fun k _ => State.below scope.segments k.segments).toList.map (·.1) := fun m => by
    rw [Std.ExtTreeMap.toList_filter, List.filter_map]; rfl
  have nested : t.nestedKeys scope = s.nestedKeys scope := by
    rw [nestedKeys_eq_filter, nestedKeys_eq_filter, conv, conv, filtered]
  have ranked : (s.nestedKeys scope).map (fun key => (t.ranks scope.segments key.segments, key)) =
      (s.nestedKeys scope).map (fun key => (s.ranks scope.segments key.segments, key)) :=
    List.map_congr_left fun key member => by
      rw [ranks_local same key.segments (.inr ((mem_nestedKeys s scope key).mp member).2)]
  unfold State.subtree
  dsimp only
  rw [nested, ranked]

/-! ### Two scope occurrences apart, and the scope occurrences' frame and commutation -/

/-- Two scope occurrences apart: neither lies at or below the other (two instances of two bodies, `m12_apart`). -/
def Apart (a b : ScopeOccurrenceId) : Prop := State.atOrBelow a b = false ∧ State.atOrBelow b a = false

theorem below_iff (outer inner : List ScopeSegment) :
    State.below outer inner = true ↔ outer.length < inner.length ∧ inner.drop (inner.length - outer.length) = outer := by
  unfold State.below; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]

/-- Two keys strictly above one key are one, or one lies strictly above the other. -/
theorem below_common {a b x : List ScopeSegment} (ha : State.below a x = true) (hb : State.below b x = true) :
    a = b ∨ State.below a b = true ∨ State.below b a = true := by
  rw [below_iff] at ha hb
  obtain ⟨la, da⟩ := ha
  obtain ⟨lb, db⟩ := hb
  have step : ∀ {u v : List ScopeSegment}, u.length < v.length → v.length < x.length →
      x.drop (x.length - u.length) = u → x.drop (x.length - v.length) = v → State.below u v = true := by
    intro u v luv lvx du dv
    rw [below_iff]
    refine ⟨luv, ?_⟩
    have : v.drop (v.length - u.length) = (x.drop (x.length - v.length)).drop (v.length - u.length) := by rw [dv]
    rw [this, List.drop_drop, show x.length - v.length + (v.length - u.length) = x.length - u.length by omega, du]
  rcases Nat.lt_trichotomy a.length b.length with lt | eq | gt
  · exact .inr (.inl (step lt lb da db))
  · left; rw [← da, ← db, eq]
  · exact .inr (.inr (step gt la db da))

/-- A scope occurrence strictly below `sj` is neither `si` nor below it, when the two are apart. -/
theorem apart_below {si sj x : ScopeOccurrenceId} (apart : Apart si sj)
    (hx : State.below sj.segments x.segments = true) : x ≠ si ∧ State.below si.segments x.segments = false := by
  obtain ⟨ij, ji⟩ := apart
  refine ⟨fun same => ?_, Bool.eq_false_iff.mpr fun hi => ?_⟩
  · subst same; rw [atOrBelow_def, hx, Bool.or_true] at ji; cases ji
  · rcases below_common hi hx with same | below | below
    · have : si = sj := ScopeOccurrenceId.ext same
      subst this; rw [atOrBelow_def] at ij; simp at ij
    · rw [atOrBelow_def, below, Bool.or_true] at ij; cases ij
    · rw [atOrBelow_def, below, Bool.or_true] at ji; cases ji

/-- What leaving does to the scope occurrences: those strictly below it go, then it. -/
theorem leaveScope_scopeMap (s : State) (scope : ScopeOccurrenceId) :
    (s.leaveScope le scope).scopeMap = (s.scopeMap.filter fun key _ => !State.below scope.segments key.segments).erase scope := by
  rw [(leaveScope_eq (le := le) s scope).1]
  obtain ⟨_, made⟩ := clearInside_eq (le := le) s scope []
  rw [made]

/-- **The scope occurrences' frame**: leaving `si` keeps every scope occurrence strictly below `sj`, `si` apart. -/
theorem scopeMap_frame (s : State) {si sj x : ScopeOccurrenceId} (apart : Apart si sj)
    (hx : State.below sj.segments x.segments = true) : (s.leaveScope le si).scopeMap[x]? = s.scopeMap[x]? := by
  obtain ⟨ne, nb⟩ := apart_below apart hx
  have hc : compare si x ≠ .eq := fun h => ne (Std.LawfulEqCmp.compare_eq_iff_eq.mp h).symm
  rw [leaveScope_scopeMap, Std.ExtTreeMap.getElem?_erase, Std.ExtTreeMap.getElem?_filter']
  simp only [hc, ↓reduceIte]
  cases s.scopeMap[x]? <;> simp [Option.filter, nb]

/-- **`subtree` at `sj` is the same after leaving `si`**, the two apart: the first reader frame of the second removal. -/
theorem subtree_after_leave (s : State) {si sj : ScopeOccurrenceId} (apart : Apart si sj) :
    (s.leaveScope le si).subtree le sj = s.subtree le sj :=
  subtree_local fun _ hx => scopeMap_frame s apart hx

/-- **The scope occurrences commute** under two removals, whatever the two (no premise). -/
theorem scopeMap_comm (s : State) (si sj : ScopeOccurrenceId) :
    ((s.leaveScope le si).leaveScope le sj).scopeMap = ((s.leaveScope le sj).leaveScope le si).scopeMap := by
  rw [leaveScope_scopeMap, leaveScope_scopeMap, leaveScope_scopeMap, leaveScope_scopeMap]
  apply Std.ExtTreeMap.ext_getElem?
  intro k
  simp only [Std.ExtTreeMap.getElem?_erase, Std.ExtTreeMap.getElem?_filter']
  by_cases h1 : compare sj k = .eq <;> by_cases h2 : compare si k = .eq <;>
    by_cases h3 : State.below si.segments k.segments = true <;> by_cases h4 : State.below sj.segments k.segments = true <;>
    cases s.scopeMap[k]? <;> simp [h1, h2, h3, h4, Option.filter]

/-! ### A fold field's commutation (calibration sample): the run map -/

/-- `clearRun` reads one entry: the record under `o` goes when its scope occurrence is `x` and `x`'s owner is `o`. -/
theorem clearRun_get (owner : ScopeOccurrenceId → Option OccurrenceId) (runs : MultiInstanceMap) (x : ScopeOccurrenceId)
    (o : OccurrenceId) :
    (clearRun owner runs x)[o]? = (runs[o]?).filter fun r => !(r.scope == x && owner r.scope == some o) := by
  unfold clearRun
  split
  · rename_i none_
    cases h : runs[o]? with
    | none => rfl
    | some r =>
      by_cases hs : r.scope = x
      · simp [Option.filter, hs, none_]
      · simp [Option.filter, hs]
  · rename_i body some_
    split
    · rename_i hit
      rw [Std.ExtTreeMap.getElem?_erase]
      by_cases hb : compare body o = .eq
      · obtain rfl : body = o := Std.LawfulEqCmp.compare_eq_iff_eq.mp hb
        cases h : runs[body]? with
        | none => simp [h] at hit
        | some r =>
          rw [h] at hit
          simp only [Option.any_some, beq_iff_eq] at hit
          simp [Option.filter, hit, some_]
      · have ne : body ≠ o := fun same => hb (Std.LawfulEqCmp.compare_eq_iff_eq.mpr same)
        cases h : runs[o]? with
        | none => simp [hb]
        | some r =>
          by_cases hs : r.scope = x
          · simp [hb, Option.filter, hs, some_, ne]
          · simp [hb, Option.filter, hs]
    · rename_i miss
      cases h : runs[o]? with
      | none => rfl
      | some r =>
        by_cases hs : r.scope = x
        · by_cases ho : body = o
          · subst ho; rw [h] at miss; simp [hs] at miss
          · simp [Option.filter, hs, some_, ho]
        · simp [Option.filter, hs]

/-- `clearRuns` reads one entry: the record under `o` goes when its scope occurrence is one of `inside` and its owner is
`o`. -/
theorem clearRuns_get (owner : ScopeOccurrenceId → Option OccurrenceId) :
    ∀ (inside : List ScopeOccurrenceId) (runs : MultiInstanceMap) (o : OccurrenceId),
    (clearRuns owner runs inside)[o]? = (runs[o]?).filter fun r => !(inside.contains r.scope && owner r.scope == some o)
  | [], runs, o => by cases h : runs[o]? <;> simp [clearRuns, Option.filter, h]
  | x :: rest, runs, o => by
    have step : clearRuns owner runs (x :: rest) = clearRuns owner (clearRun owner runs x) rest := rfl
    rw [step, clearRuns_get owner rest, clearRun_get]
    cases runs[o]? with
    | none => rfl
    | some r =>
      by_cases hx : r.scope = x
      · subst hx
        by_cases ho : owner r.scope = some o <;> simp [Option.filter, ho]
      · by_cases hr : r.scope ∈ rest <;> by_cases ho : owner r.scope = some o <;> simp [Option.filter, hx, hr, ho]

/-- The scope occurrences at or below `sj` are untouched by leaving `si`, the two apart (`scopeMap_frame` and `sj`
itself). -/
theorem scopeMap_frame_atOrBelow (s : State) {si sj x : ScopeOccurrenceId} (apart : Apart si sj)
    (hx : State.atOrBelow sj x = true) : (s.leaveScope le si).scopeMap[x]? = s.scopeMap[x]? := by
  rw [atOrBelow_def] at hx
  rcases Bool.or_eq_true_iff.mp hx with same | below
  · obtain rfl : x = sj := (beq_iff_eq.mp same)
    have hc : compare si x ≠ .eq := fun h => by
      have := (Std.LawfulEqCmp.compare_eq_iff_eq.mp h); subst this
      have := apart.1; rw [atOrBelow_def] at this; simp at this
    have nb : State.below si.segments x.segments = false := Bool.eq_false_iff.mpr fun h => by
      have := apart.1; rw [atOrBelow_def, h, Bool.or_true] at this; cases this
    rw [leaveScope_scopeMap, Std.ExtTreeMap.getElem?_erase, Std.ExtTreeMap.getElem?_filter']
    simp only [hc, ↓reduceIte]
    cases s.scopeMap[x]? <;> simp [Option.filter, nb]
  · exact scopeMap_frame s apart below

/-- **The run map commutes** under two removals apart: the second removal's subtree and owners read the same through
the first (`subtree_after_leave`, `scopeMap_frame_atOrBelow`), and two entry filters commute. -/
theorem runs_comm (s : State) {si sj : ScopeOccurrenceId} (apart : Apart si sj) :
    ((s.leaveScope le si).leaveScope le sj).slots.multiInstanceMap =
      ((s.leaveScope le sj).leaveScope le si).slots.multiInstanceMap := by
  have apart' : Apart sj si := ⟨apart.2, apart.1⟩
  apply Std.ExtTreeMap.ext_getElem?
  intro o
  rw [leaveScope_runs, leaveScope_runs, clearRuns_get, clearRuns_get, leaveScope_runs, leaveScope_runs, clearRuns_get,
    clearRuns_get, subtree_after_leave s apart, subtree_after_leave s apart']
  cases s.slots.multiInstanceMap[o]? with
  | none => rfl
  | some r =>
    -- an owner read through the other removal is the state's own wherever the filter consults it
    have ownerI : r.scope ∈ s.subtree le sj → (s.leaveScope le si).scopeOf? r.scope = s.scopeOf? r.scope :=
      fun member => by rw [scopeOf?_def, scopeOf?_def, scopeMap_frame_atOrBelow s apart (subtree_atOrBelow member)]
    have ownerJ : r.scope ∈ s.subtree le si → (s.leaveScope le sj).scopeOf? r.scope = s.scopeOf? r.scope :=
      fun member => by rw [scopeOf?_def, scopeOf?_def, scopeMap_frame_atOrBelow s apart' (subtree_atOrBelow member)]
    by_cases hi : r.scope ∈ s.subtree le si <;> by_cases hj : r.scope ∈ s.subtree le sj
    · by_cases ho : (s.scopeOf? r.scope).bind (·.occurrence) = some o <;>
        simp [Option.filter, hi, hj, ownerI hj, ownerJ hi, ho]
    · by_cases ho : (s.scopeOf? r.scope).bind (·.occurrence) = some o <;>
        simp [Option.filter, hi, hj, ownerJ hi, ho]
    · by_cases ho : (s.scopeOf? r.scope).bind (·.occurrence) = some o <;>
        simp [Option.filter, hi, hj, ownerI hj, ho]
    · simp [Option.filter, hi, hj]

/-! ## `LeaveFacts.comm` at the micro-step boundary

Each removal runs in its own unit's micro-step, which sets the issuer (`Step.microStep`) and reports what it releases
and leaves idle under it (`parkedReport`, `idleReport`). Gate 2's statement had both removals under one issuer; under one
issuer two removals that both release parked arrivals list them in removal order (`parkedReport` prepends), so the
faithful statement has two issuers. -/

attribute [ext] State

/-- A state without what a micro-step keeps to itself or resets at its conclusion: its draft, its reach reports and its
issuer (`Step.conclude` resets the issuer to the seed's). -/
def stamp (t : State) : State := { t with draft := {}, reporting := [], issuing := .ofRoot .seed }

/-- Leave `scope` as the unit `u`. -/
def leaveAs (t : State) (u : UnitKey) (scope : ScopeOccurrenceId) : State := ({ t with issuing := u } : State).leaveScope le scope

/-- Leave `si` as `ui`, then `sj` as `uj`. -/
def twice (s : State) (ui : UnitKey) (si : ScopeOccurrenceId) (uj : UnitKey) (sj : ScopeOccurrenceId) : State :=
  leaveAs (le := le) (leaveAs (le := le) s ui si) uj sj

/-- **The commutation reduced to its 22 fields**: two removals, each under its own issuer, in either order agree up to
`stamp` once they agree on the 22 fields `clearInside` and `leaveScope` write; every other field agrees definitionally
(the probe `apply State.ext; all_goals (try rfl)` left exactly these 22, check-c3). -/
theorem comm_of_fields (s : State) (ui uj : UnitKey) (si sj : ScopeOccurrenceId)
    (h_scopeMap : (twice (le := le) s ui si uj sj).scopeMap = (twice (le := le) s uj sj ui si).scopeMap)
    (h_occurrenceMap : (twice (le := le) s ui si uj sj).occurrenceMap = (twice (le := le) s uj sj ui si).occurrenceMap)
    (h_batchTokens : (twice (le := le) s ui si uj sj).batchTokens = (twice (le := le) s uj sj ui si).batchTokens)
    (h_queuedTokens : (twice (le := le) s ui si uj sj).queuedTokens = (twice (le := le) s uj sj ui si).queuedTokens)
    (h_variables : (twice (le := le) s ui si uj sj).variables = (twice (le := le) s uj sj ui si).variables)
    (h_openItems : (twice (le := le) s ui si uj sj).openItems = (twice (le := le) s uj sj ui si).openItems)
    (h_itemOrdinals : (twice (le := le) s ui si uj sj).itemOrdinals = (twice (le := le) s uj sj ui si).itemOrdinals)
    (h_scopeOrdinals : (twice (le := le) s ui si uj sj).scopeOrdinals = (twice (le := le) s uj sj ui si).scopeOrdinals)
    (h_occurrenceOrdinals : (twice (le := le) s ui si uj sj).occurrenceOrdinals = (twice (le := le) s uj sj ui si).occurrenceOrdinals)
    (h_slots : (twice (le := le) s ui si uj sj).slots = (twice (le := le) s uj sj ui si).slots)
    (h_interrupted : (twice (le := le) s ui si uj sj).interrupted = (twice (le := le) s uj sj ui si).interrupted)
    (h_endRaised : (twice (le := le) s ui si uj sj).endRaised = (twice (le := le) s uj sj ui si).endRaised)
    (h_busyCount : (twice (le := le) s ui si uj sj).busyCount = (twice (le := le) s uj sj ui si).busyCount)
    (h_idled : (twice (le := le) s ui si uj sj).idled = (twice (le := le) s uj sj ui si).idled)
    (h_tokensIn : (twice (le := le) s ui si uj sj).tokensIn = (twice (le := le) s uj sj ui si).tokensIn)
    (h_owners : (twice (le := le) s ui si uj sj).owners = (twice (le := le) s uj sj ui si).owners)
    (h_attached : (twice (le := le) s ui si uj sj).attached = (twice (le := le) s uj sj ui si).attached)
    (h_elements : (twice (le := le) s ui si uj sj).elements = (twice (le := le) s uj sj ui si).elements)
    (h_reachIn : (twice (le := le) s ui si uj sj).reachIn = (twice (le := le) s uj sj ui si).reachIn)
    (h_calledIn : (twice (le := le) s ui si uj sj).calledIn = (twice (le := le) s uj sj ui si).calledIn)
    (h_leftInstances : (twice (le := le) s ui si uj sj).leftInstances = (twice (le := le) s uj sj ui si).leftInstances)
    (h_refs : (twice (le := le) s ui si uj sj).refs = (twice (le := le) s uj sj ui si).refs) :
    stamp (twice (le := le) s ui si uj sj) = stamp (twice (le := le) s uj sj ui si) := by
  apply State.ext
  all_goals first
    | rfl
    | assumption

/-- The scope occurrences after leaving as `u`: the issuer is not read. -/
theorem leaveAs_scopeMap (t : State) (u : UnitKey) (scope : ScopeOccurrenceId) :
    (leaveAs (le := le) t u scope).scopeMap = (t.scopeMap.filter fun key _ => !State.below scope.segments key.segments).erase scope :=
  leaveScope_scopeMap _ scope

/-- **Field 1 of 22, `scopeMap`**, at the micro-step boundary, with no premise. -/
theorem twice_scopeMap (s : State) (ui uj : UnitKey) (si sj : ScopeOccurrenceId) :
    (twice (le := le) s ui si uj sj).scopeMap = (twice (le := le) s uj sj ui si).scopeMap := by
  unfold twice
  rw [leaveAs_scopeMap, leaveAs_scopeMap, leaveAs_scopeMap, leaveAs_scopeMap]
  apply Std.ExtTreeMap.ext_getElem?
  intro k
  simp only [Std.ExtTreeMap.getElem?_erase, Std.ExtTreeMap.getElem?_filter']
  by_cases h1 : compare sj k = .eq <;> by_cases h2 : compare si k = .eq <;>
    by_cases h3 : State.below si.segments k.segments = true <;> by_cases h4 : State.below sj.segments k.segments = true <;>
    cases s.scopeMap[k]? <;> simp [h1, h2, h3, h4, Option.filter]

/-! ### The content fields, as filters by the subtree (`RangeKeyed`) -/

section Content
variable {s : State} {ui uj : UnitKey} {si sj : ScopeOccurrenceId}

/-- The second removal's subtree, read through the first removal and both issuers, is the state's own. -/
theorem subtree_second (s : State) (ui uj : UnitKey) (apart : Apart si sj) :
    ({ (({ s with issuing := ui } : State).leaveScope le si) with issuing := uj } : State).subtree le sj =
      s.subtree le sj := by
  exact (subtree_congr (s := (({ s with issuing := ui } : State).leaveScope le si))
    (t := ({ (({ s with issuing := ui } : State).leaveScope le si) with issuing := uj } : State)) rfl le sj).trans
    ((subtree_after_leave _ apart).trans (subtree_congr (s := s) (t := ({ s with issuing := ui } : State)) rfl le sj))

theorem subtree_issuing (t : State) (u : UnitKey) (x : ScopeOccurrenceId) :
    ({ t with issuing := u } : State).subtree le x = t.subtree le x :=
  subtree_congr (s := t) (t := ({ t with issuing := u } : State)) rfl le x

theorem ready_issuing {t : State} (ready : RangeKeyed t) (u : UnitKey) : RangeKeyed ({ t with issuing := u } : State) :=
  ⟨ready.1, ready.2, ready.3, ready.4, ready.5, ready.6⟩

theorem ready_second (ready : RangeKeyed s) (ui uj : UnitKey) (si : ScopeOccurrenceId) :
    RangeKeyed ({ (({ s with issuing := ui } : State).leaveScope le si) with issuing := uj } : State) :=
  ready_issuing (leaveScope_rangeKeyed (ready_issuing ready ui) si) uj

theorem leave_occurrenceMap {t : State} (ready : RangeKeyed t) (scope : ScopeOccurrenceId) :
    (t.leaveScope le scope).occurrenceMap = t.occurrenceMap.filter fun _ o => !(t.subtree le scope).contains o.scope := by
  rw [(leaveScope_eq t scope).1]
  obtain ⟨_, made⟩ := clearInside_eq_of (le := le) ready scope []
  rw [made]; simp

theorem leave_openItems {t : State} (ready : RangeKeyed t) (scope : ScopeOccurrenceId) :
    (t.leaveScope le scope).openItems = t.openItems.filter fun _ item => !(t.subtree le scope).contains item.scope := by
  rw [(leaveScope_eq t scope).1]
  obtain ⟨_, made⟩ := clearInside_eq_of (le := le) ready scope []
  rw [made]; simp

theorem leave_batchTokens {t : State} (ready : RangeKeyed t) (scope : ScopeOccurrenceId) :
    (t.leaveScope le scope).batchTokens = t.batchTokens.filter fun token => !(t.subtree le scope).contains token.busyScope := by
  rw [(leaveScope_eq t scope).1]
  obtain ⟨_, made⟩ := clearInside_eq_of (le := le) ready scope []
  rw [made]

theorem leave_variables {t : State} (ready : RangeKeyed t) (scope : ScopeOccurrenceId) :
    (t.leaveScope le scope).variables =
      (t.variables.filter fun x _ => !((t.subtree le scope).filter (· != scope)).contains x).erase scope := by
  rw [(leaveScope_eq t scope).1]
  obtain ⟨_, made⟩ := clearInside_eq_of (le := le) ready scope []
  rw [made]

theorem leave_interrupted {t : State} (ready : RangeKeyed t) (scope : ScopeOccurrenceId) :
    (t.leaveScope le scope).interrupted =
      (t.interrupted.filter fun x _ => !((t.subtree le scope).filter (· != scope)).contains x).erase scope := by
  rw [(leaveScope_eq t scope).1]
  obtain ⟨_, made⟩ := clearInside_eq_of (le := le) ready scope []
  rw [made]

/-- Two map filters commute. -/
theorem filter_comm {κ ν : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ] (m : Std.ExtTreeMap κ ν compare)
    (p q : κ → ν → Bool) : (m.filter p).filter q = (m.filter q).filter p := by
  apply Std.ExtTreeMap.ext_getElem?; intro k
  simp only [Std.ExtTreeMap.getElem?_filter']
  cases h : m[k]? with
  | none => rfl
  | some v => by_cases hp : p k v = true <;> by_cases hq : q k v = true <;> simp [Option.filter, hp, hq]

/-- A scope occurrence lies in one of two apart subtrees at most. -/
theorem subtree_disjoint (s : State) {si sj x : ScopeOccurrenceId} (apart : Apart si sj)
    (hi : x ∈ s.subtree le si) (hj : x ∈ s.subtree le sj) : False := by
  have ai := subtree_atOrBelow hi
  have aj := subtree_atOrBelow hj
  rw [atOrBelow_def] at ai aj
  rcases Bool.or_eq_true_iff.mp ai with ei | bi <;> rcases Bool.or_eq_true_iff.mp aj with ej | bj
  · have := (beq_iff_eq.mp ei).symm.trans (beq_iff_eq.mp ej); subst this
    have := apart.1; rw [atOrBelow_def] at this; simp at this
  · obtain rfl := beq_iff_eq.mp ei
    have := apart.2; rw [atOrBelow_def, bj, Bool.or_true] at this; cases this
  · obtain rfl := beq_iff_eq.mp ej
    have := apart.1; rw [atOrBelow_def, bi, Bool.or_true] at this; cases this
  · rcases below_common bi bj with same | below | below
    · have : si = sj := ScopeOccurrenceId.ext same
      subst this; have := apart.1; rw [atOrBelow_def] at this; simp at this
    · have := apart.1; rw [atOrBelow_def, below, Bool.or_true] at this; cases this
    · have := apart.2; rw [atOrBelow_def, below, Bool.or_true] at this; cases this

theorem twice_occurrenceMap (ready : RangeKeyed s) (apart : Apart si sj) :
    (twice (le := le) s ui si uj sj).occurrenceMap = (twice (le := le) s uj sj ui si).occurrenceMap := by
  have apart' : Apart sj si := ⟨apart.2, apart.1⟩
  unfold twice leaveAs
  rw [leave_occurrenceMap (ready_second ready ui uj si), leave_occurrenceMap (ready_second ready uj ui sj),
    subtree_second s ui uj apart, subtree_second s uj ui apart']
  simp only
  rw [leave_occurrenceMap (ready_issuing ready ui), leave_occurrenceMap (ready_issuing ready uj),
    subtree_issuing s ui si, subtree_issuing s uj sj]
  apply filter_comm

theorem twice_openItems (ready : RangeKeyed s) (apart : Apart si sj) :
    (twice (le := le) s ui si uj sj).openItems = (twice (le := le) s uj sj ui si).openItems := by
  have apart' : Apart sj si := ⟨apart.2, apart.1⟩
  unfold twice leaveAs
  rw [leave_openItems (ready_second ready ui uj si), leave_openItems (ready_second ready uj ui sj),
    subtree_second s ui uj apart, subtree_second s uj ui apart']
  simp only
  rw [leave_openItems (ready_issuing ready ui), leave_openItems (ready_issuing ready uj),
    subtree_issuing s ui si, subtree_issuing s uj sj]
  apply filter_comm

theorem twice_batchTokens (ready : RangeKeyed s) (apart : Apart si sj) :
    (twice (le := le) s ui si uj sj).batchTokens = (twice (le := le) s uj sj ui si).batchTokens := by
  have apart' : Apart sj si := ⟨apart.2, apart.1⟩
  unfold twice leaveAs
  rw [leave_batchTokens (ready_second ready ui uj si), leave_batchTokens (ready_second ready uj ui sj),
    subtree_second s ui uj apart, subtree_second s uj ui apart']
  simp only
  rw [leave_batchTokens (ready_issuing ready ui), leave_batchTokens (ready_issuing ready uj),
    subtree_issuing s ui si, subtree_issuing s uj sj]
  rw [List.filter_filter, List.filter_filter]
  congr 1; funext x; exact Bool.and_comm _ _

/-- Leaving's map cut on a field keyed by scope occurrence: those strictly inside go, then `scope`. -/
theorem cut_comm {ν : Type} (m : Std.ExtTreeMap ScopeOccurrenceId ν compare) (s : State) (apart : Apart si sj) :
    ((m.filter fun x _ => !((s.subtree le si).filter (· != si)).contains x).erase si |>.filter
        fun x _ => !((s.subtree le sj).filter (· != sj)).contains x).erase sj =
      ((m.filter fun x _ => !((s.subtree le sj).filter (· != sj)).contains x).erase sj |>.filter
        fun x _ => !((s.subtree le si).filter (· != si)).contains x).erase si := by
  apply Std.ExtTreeMap.ext_getElem?; intro k
  simp only [Std.ExtTreeMap.getElem?_erase, Std.ExtTreeMap.getElem?_filter']
  have hne : si ≠ sj := fun h => by subst h; have := apart.1; rw [atOrBelow_def] at this; simp at this
  by_cases b : si = k
  · subst b; cases m[si]? <;> simp [Option.filter, Ne.symm hne]
  · by_cases d : sj = k
    · subst d; cases m[sj]? <;> simp [Option.filter, hne]
    · cases m[k]? <;> by_cases a : k ∈ s.subtree le si <;> by_cases c : k ∈ s.subtree le sj <;>
        simp [Option.filter, a, b, c, d, Ne.symm b, Ne.symm d]

theorem twice_variables (ready : RangeKeyed s) (apart : Apart si sj) :
    (twice (le := le) s ui si uj sj).variables = (twice (le := le) s uj sj ui si).variables := by
  have apart' : Apart sj si := ⟨apart.2, apart.1⟩
  unfold twice leaveAs
  rw [leave_variables (ready_second ready ui uj si), leave_variables (ready_second ready uj ui sj),
    subtree_second s ui uj apart, subtree_second s uj ui apart']
  simp only
  rw [leave_variables (ready_issuing ready ui), leave_variables (ready_issuing ready uj),
    subtree_issuing s ui si, subtree_issuing s uj sj]
  exact cut_comm s.variables s apart

theorem twice_interrupted (ready : RangeKeyed s) (apart : Apart si sj) :
    (twice (le := le) s ui si uj sj).interrupted = (twice (le := le) s uj sj ui si).interrupted := by
  have apart' : Apart sj si := ⟨apart.2, apart.1⟩
  unfold twice leaveAs
  rw [leave_interrupted (ready_second ready ui uj si), leave_interrupted (ready_second ready uj ui sj),
    subtree_second s ui uj apart, subtree_second s uj ui apart']
  simp only
  rw [leave_interrupted (ready_issuing ready ui), leave_interrupted (ready_issuing ready uj),
    subtree_issuing s ui si, subtree_issuing s uj sj]
  exact cut_comm s.interrupted s apart

/-- Leaving's cut on a counter map keyed by parent: those of the nested parents go, then `scope`'s. -/
theorem counters_comm (m : Std.ExtTreeMap ScopeSlot Nat compare) (s : State) :
    (((m.filter fun slot _ => !((s.subtree le si).filter (· != si)).contains slot.parent).filter
        fun slot _ => slot.parent != si).filter fun slot _ => !((s.subtree le sj).filter (· != sj)).contains slot.parent).filter
        fun slot _ => slot.parent != sj =
    (((m.filter fun slot _ => !((s.subtree le sj).filter (· != sj)).contains slot.parent).filter
        fun slot _ => slot.parent != sj).filter fun slot _ => !((s.subtree le si).filter (· != si)).contains slot.parent).filter
        fun slot _ => slot.parent != si := by
  apply Std.ExtTreeMap.ext_getElem?; intro k
  simp only [Std.ExtTreeMap.getElem?_filter']
  cases m[k]? with
  | none => rfl
  | some v =>
    by_cases a : ((s.subtree le si).filter (· != si)).contains k.parent = true <;>
    by_cases b : (k.parent != si) = true <;>
    by_cases c : ((s.subtree le sj).filter (· != sj)).contains k.parent = true <;>
    by_cases d : (k.parent != sj) = true <;> simp only [Option.filter, a, b, c, d] <;> simp_all

theorem leave_scopeOrdinals {t : State} (ready : RangeKeyed t) (scope : ScopeOccurrenceId) :
    (t.leaveScope le scope).scopeOrdinals =
      (t.scopeOrdinals.filter fun slot _ => !((t.subtree le scope).filter (· != scope)).contains slot.parent).filter
        fun slot _ => slot.parent != scope := by
  rw [(leaveScope_eq t scope).1]
  obtain ⟨_, made⟩ := clearInside_eq_of (le := le) ready scope []
  rw [made]

theorem leave_occurrenceOrdinals {t : State} (ready : RangeKeyed t) (scope : ScopeOccurrenceId) :
    (t.leaveScope le scope).occurrenceOrdinals =
      (t.occurrenceOrdinals.filter fun slot _ => !((t.subtree le scope).filter (· != scope)).contains slot.parent).filter
        fun slot _ => slot.parent != scope := by
  rw [(leaveScope_eq t scope).1]
  obtain ⟨_, made⟩ := clearInside_eq_of (le := le) ready scope []
  rw [made]

theorem twice_scopeOrdinals (ready : RangeKeyed s) (apart : Apart si sj) :
    (twice (le := le) s ui si uj sj).scopeOrdinals = (twice (le := le) s uj sj ui si).scopeOrdinals := by
  have apart' : Apart sj si := ⟨apart.2, apart.1⟩
  unfold twice leaveAs
  rw [leave_scopeOrdinals (ready_second ready ui uj si), leave_scopeOrdinals (ready_second ready uj ui sj),
    subtree_second s ui uj apart, subtree_second s uj ui apart']
  simp only
  rw [leave_scopeOrdinals (ready_issuing ready ui), leave_scopeOrdinals (ready_issuing ready uj),
    subtree_issuing s ui si, subtree_issuing s uj sj]
  exact counters_comm s.scopeOrdinals s

theorem twice_occurrenceOrdinals (ready : RangeKeyed s) (apart : Apart si sj) :
    (twice (le := le) s ui si uj sj).occurrenceOrdinals = (twice (le := le) s uj sj ui si).occurrenceOrdinals := by
  have apart' : Apart sj si := ⟨apart.2, apart.1⟩
  unfold twice leaveAs
  rw [leave_occurrenceOrdinals (ready_second ready ui uj si), leave_occurrenceOrdinals (ready_second ready uj ui sj),
    subtree_second s ui uj apart, subtree_second s uj ui apart']
  simp only
  rw [leave_occurrenceOrdinals (ready_issuing ready ui), leave_occurrenceOrdinals (ready_issuing ready uj),
    subtree_issuing s ui si, subtree_issuing s uj sj]
  exact counters_comm s.occurrenceOrdinals s

/-! ### The index fields: each the one index its content determines -/

/-- Two set-valued indexes with the same members and no empty set are one. -/
theorem index_unique {α β : Type} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α] [Ord β] [Std.TransOrd β]
    [Std.LawfulEqOrd β] {i1 i2 : Std.ExtTreeMap α (Std.ExtTreeMap β Unit compare) compare}
    (same : ∀ a b, b ∈ i1.getD a ∅ ↔ b ∈ i2.getD a ∅)
    (c1 : ∀ a, a ∈ i1 → ∃ b, b ∈ i1.getD a ∅) (c2 : ∀ a, a ∈ i2 → ∃ b, b ∈ i2.getD a ∅) : i1 = i2 := by
  have sets : ∀ a, i1.getD a ∅ = i2.getD a ∅ := fun a => by
    apply Std.ExtTreeMap.ext_getElem?; intro b
    have h := same a b
    cases e1 : (i1.getD a ∅)[b]? <;> cases e2 : (i2.getD a ∅)[b]?
    · rfl
    · exact absurd (h.mpr (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by simp [e2])))
        (by rw [Std.ExtTreeMap.mem_iff_isSome_getElem?, e1]; simp)
    · exact absurd (h.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by simp [e1])))
        (by rw [Std.ExtTreeMap.mem_iff_isSome_getElem?, e2]; simp)
    · rfl
  apply Std.ExtTreeMap.ext_getElem?; intro a
  by_cases m1 : a ∈ i1 <;> by_cases m2 : a ∈ i2
  · rw [Std.ExtTreeMap.getElem?_eq_some_getD_of_contains (Std.ExtTreeMap.contains_iff_mem.mpr m1),
      Std.ExtTreeMap.getElem?_eq_some_getD_of_contains (Std.ExtTreeMap.contains_iff_mem.mpr m2), sets a]
  · obtain ⟨b, mb⟩ := c1 a m1
    rw [sets a, Std.ExtTreeMap.getD_eq_fallback m2] at mb; simp at mb
  · obtain ⟨b, mb⟩ := c2 a m2
    rw [← sets a, Std.ExtTreeMap.getD_eq_fallback m1] at mb; simp at mb
  · rw [Std.ExtTreeMap.getElem?_eq_none m1, Std.ExtTreeMap.getElem?_eq_none m2]

theorem owners_unique {i1 i2 : OwnerIndex} {m : ScopeMap} (h1 : OwnersIndexedBy i1 m) (h2 : OwnersIndexedBy i2 m) :
    i1 = i2 :=
  index_unique (fun a b => (h1.members a b).trans (h2.members a b).symm) h1.compact h2.compact

theorem items_unique {κ : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ] [DecidableEq κ] {i1 i2 : ItemIndex κ}
    {items : OpenItems} {named : OpenItem → Option κ}
    (h1 : ItemsIndexedBy i1 items named) (h2 : ItemsIndexedBy i2 items named) : i1 = i2 :=
  index_unique (fun a b => (h1.members a b).trans (h2.members a b).symm) h1.compact h2.compact

/-- The four invariants the removals keep, at the micro-step boundary. -/
structure Kept (t : State) : Prop where
  ready : RangeKeyed t
  owners : OwnersIndexed t
  attached : AttachedIndexed t
  elements : ElementsIndexed t

theorem Kept.issuing {t : State} (kept : Kept t) (u : UnitKey) : Kept ({ t with issuing := u } : State) :=
  ⟨ready_issuing kept.ready u, kept.owners, kept.attached, kept.elements⟩

theorem Kept.leave {t : State} (kept : Kept t) (u : UnitKey) (scope : ScopeOccurrenceId) : Kept (leaveAs (le := le) t u scope) :=
  let k := kept.issuing u
  ⟨leaveScope_rangeKeyed k.ready scope, leaveScope_owners k.ready k.owners scope,
    leaveScope_attached k.ready k.attached scope, leaveScope_elements k.ready k.elements scope⟩

theorem Kept.twice {t : State} (kept : Kept t) (ui uj : UnitKey) (si sj : ScopeOccurrenceId) :
    Kept (twice (le := le) t ui si uj sj) := (kept.leave ui si).leave uj sj

theorem twice_owners (kept : Kept s) :
    (twice (le := le) s ui si uj sj).owners = (twice (le := le) s uj sj ui si).owners := by
  have L := (kept.twice (le := le) ui uj si sj).owners
  have R := (kept.twice (le := le) uj ui sj si).owners
  have scopes := twice_scopeMap (le := le) s ui uj si sj
  exact owners_unique L (scopes ▸ R)

theorem twice_attached (kept : Kept s) (apart : Apart si sj) :
    (twice (le := le) s ui si uj sj).attached = (twice (le := le) s uj sj ui si).attached := by
  have L := (kept.twice (le := le) ui uj si sj).attached
  have R := (kept.twice (le := le) uj ui sj si).attached
  have items := twice_openItems (le := le) (ui := ui) (uj := uj) kept.ready apart
  exact items_unique L (items ▸ R)

theorem twice_elements (kept : Kept s) (apart : Apart si sj) :
    (twice (le := le) s ui si uj sj).elements = (twice (le := le) s uj sj ui si).elements := by
  have L := (kept.twice (le := le) ui uj si sj).elements
  have R := (kept.twice (le := le) uj ui sj si).elements
  have items := twice_openItems (le := le) (ui := ui) (uj := uj) kept.ready apart
  exact items_unique L (items ▸ R)

/-! ### Erasures, counts and records: order-free folds -/

/-- Erasing a list of keys: those in the list go. -/
theorem foldl_erase_get {κ ν : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ] [BEq κ] [LawfulBEq κ] :
    ∀ (l : List κ) (m : Std.ExtTreeMap κ ν compare) (k : κ),
    (l.foldl (·.erase ·) m)[k]? = if l.contains k then none else m[k]?
  | [], m, k => by simp
  | x :: rest, m, k => by
    rw [List.foldl_cons, foldl_erase_get rest, Std.ExtTreeMap.getElem?_erase]
    by_cases hx : x = k
    · subst hx; simp
    · have hc : compare x k ≠ .eq := fun h => hx (Std.LawfulEqCmp.compare_eq_iff_eq.mp h)
      simp [hc, Ne.symm hx]

/-- Recording names: those in the list are added. -/
theorem leftRecord_get (left : LeftInstances) : ∀ (names : List InstanceName) (k : InstanceName),
    (leftRecord left names)[k]? = if names.contains k then some () else left[k]?
  | [], k => by simp [leftRecord]
  | x :: rest, k => by
    have step : leftRecord left (x :: rest) = leftRecord (left.insert x ()) rest := rfl
    rw [step, leftRecord_get (left.insert x ()) rest, Std.ExtTreeMap.getElem?_insert]
    by_cases hx : x = k
    · subst hx; simp
    · have hc : compare x k ≠ .eq := fun h => hx (Std.LawfulEqCmp.compare_eq_iff_eq.mp h)
      simp [hc, Ne.symm hx]

/-- Unmarking a list of keys: each key's count drops by its multiplicity, the entry gone at zero. -/
theorem countUnmark_get {κ : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ] [BEq κ] [LawfulBEq κ] :
    ∀ (keys : List κ) (c : Std.ExtTreeMap κ Nat compare) (k : κ),
    (countUnmark c keys)[k]? = if keys.count k = 0 then c[k]? else
      if c.getD k 0 ≤ keys.count k then none else some (c.getD k 0 - keys.count k)
  | [], c, k => by simp [countUnmark]
  | x :: rest, c, k => by
    have step : countUnmark c (x :: rest) = countUnmark
        (if c.getD x 0 ≤ 1 then c.erase x else c.insert x (c.getD x 0 - 1)) rest := rfl
    rw [step, countUnmark_get rest]
    by_cases hx : x = k
    · subst hx
      have hcount : (x :: rest).count x = rest.count x + 1 := by simp
      rw [hcount]
      by_cases small : c.getD x 0 ≤ 1
      · simp only [small, ↓reduceIte, Std.ExtTreeMap.getElem?_erase_self, Std.ExtTreeMap.getD_erase_self]
        by_cases z : rest.count x = 0 <;> simp [z] <;> omega
      · simp only [small, ↓reduceIte, Std.ExtTreeMap.getElem?_insert_self, Std.ExtTreeMap.getD_insert_self]
        by_cases z : rest.count x = 0
        · simp [z]; omega
        · simp only [z, ↓reduceIte, Nat.add_eq_zero_iff]
          by_cases le1 : c.getD x 0 - 1 ≤ rest.count x
          · have : c.getD x 0 ≤ rest.count x + 1 := by omega
            simp [le1, this]
          · have : ¬ c.getD x 0 ≤ rest.count x + 1 := by omega
            simp only [le1, this, ↓reduceIte]; congr 1; omega
    · have hc : compare x k ≠ .eq := fun h => hx (Std.LawfulEqCmp.compare_eq_iff_eq.mp h)
      have hcount : (x :: rest).count k = rest.count k := by simp [hx]
      rw [hcount]
      by_cases small : c.getD x 0 ≤ 1
      · simp only [small, ↓reduceIte, Std.ExtTreeMap.getElem?_erase, hc, Std.ExtTreeMap.getD_erase]
      · simp only [small, ↓reduceIte, Std.ExtTreeMap.getElem?_insert, hc, Std.ExtTreeMap.getD_insert]

/-- Unmarking reads only the keys' multiplicities. -/
theorem countUnmark_count {κ : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ] [BEq κ] [LawfulBEq κ]
    (c : Std.ExtTreeMap κ Nat compare) {a b : List κ} (same : ∀ k, a.count k = b.count k) :
    countUnmark c a = countUnmark c b := by
  apply Std.ExtTreeMap.ext_getElem?; intro k
  rw [countUnmark_get, countUnmark_get, same k]

theorem countUnmark_append {κ : Type} [Ord κ] [Std.TransOrd κ] (c : Std.ExtTreeMap κ Nat compare) (a b : List κ) :
    countUnmark (countUnmark c a) b = countUnmark c (a ++ b) := by
  simp [countUnmark, List.foldl_append]

/-- Two unmarkings in either order. -/
theorem countUnmark_comm {κ : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ] [BEq κ] [LawfulBEq κ]
    (c : Std.ExtTreeMap κ Nat compare) (a b : List κ) :
    countUnmark (countUnmark c a) b = countUnmark (countUnmark c b) a := by
  rw [countUnmark_append, countUnmark_append]
  exact countUnmark_count c fun k => by simp [List.count_append]; omega

/-! ### Frames of the second removal's readers, and the called-instance fields -/

theorem below_self (x : ScopeOccurrenceId) : State.below x.segments x.segments = false := by
  unfold State.below; simp

/-- A key-range read sees only the keys in its range. -/
theorem rangeValues_local {κ ν : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ] {m1 m2 : Std.ExtTreeMap κ ν compare}
    {anchor : κ} {inside : κ → Bool} (interval : Range.Interval anchor inside)
    (same : ∀ k, inside k = true → m1[k]? = m2[k]?) : rangeValues m1 anchor inside = rangeValues m2 anchor inside := by
  rw [Range.rangeValues_eq_filter m1 interval, Range.rangeValues_eq_filter m2 interval]
  have filtered : m1.filter (fun k _ => inside k) = m2.filter (fun k _ => inside k) := by
    apply Std.ExtTreeMap.ext_getElem?; intro k
    simp only [Std.ExtTreeMap.getElem?_filter']
    by_cases hk : inside k = true
    · rw [same k hk]
    · cases m1[k]? <;> cases m2[k]? <;> simp [Option.filter, hk]
  have conv : ∀ m : Std.ExtTreeMap κ ν compare, m.toList.filter (fun p => inside p.1) = (m.filter fun k _ => inside k).toList :=
    fun m => by rw [Std.ExtTreeMap.toList_filter]
  rw [conv, conv, filtered]

/-- The scope occurrence `sj` and those below it, read through the first removal and both issuers. -/
theorem scopeMap_second (s : State) (ui uj : UnitKey) (apart : Apart si sj) {x : ScopeOccurrenceId}
    (hx : State.atOrBelow sj x = true) :
    ({ (({ s with issuing := ui } : State).leaveScope le si) with issuing := uj } : State).scopeMap[x]? = s.scopeMap[x]? :=
  scopeMap_frame_atOrBelow ({ s with issuing := ui } : State) apart hx

theorem calledBelow_second (s : State) (ui uj : UnitKey) (apart : Apart si sj) :
    ({ (({ s with issuing := ui } : State).leaveScope le si) with issuing := uj } : State).calledBelow sj = s.calledBelow sj := by
  unfold State.calledBelow
  rw [scopesBelow_def, scopesBelow_def,
    rangeValues_local (RangeScopes.below_interval sj) fun k hk =>
      scopeMap_second s ui uj apart (by rw [atOrBelow_def, hk, Bool.or_true])]

theorem calledAt_second (s : State) (ui uj : UnitKey) (apart : Apart si sj) :
    ({ (({ s with issuing := ui } : State).leaveScope le si) with issuing := uj } : State).calledAt sj = s.calledAt sj := by
  unfold State.calledAt
  rw [scopeMap_second s ui uj apart (by rw [atOrBelow_def]; simp)]

theorem calledBelow_issuing (t : State) (u : UnitKey) (x : ScopeOccurrenceId) :
    ({ t with issuing := u } : State).calledBelow x = t.calledBelow x := by
  unfold State.calledBelow; rw [scopesBelow_def, scopesBelow_def]

theorem calledAt_issuing (t : State) (u : UnitKey) (x : ScopeOccurrenceId) :
    ({ t with issuing := u } : State).calledAt x = t.calledAt x := by
  unfold State.calledAt; rfl

theorem leave_calledIn {t : State} (ready : RangeKeyed t) (scope : ScopeOccurrenceId) :
    (t.leaveScope le scope).calledIn = countUnmark (countUnmark t.calledIn (t.calledBelow scope)) (t.calledAt scope) := by
  rw [(leaveScope_eq t scope).1]
  obtain ⟨_, made⟩ := clearInside_eq_of (le := le) ready scope []
  rw [made]
  simp [State.calledAt, below_self, Option.filter]
  cases t.scopeMap[scope]? <;> rfl

theorem leave_leftInstances {t : State} (ready : RangeKeyed t) (scope : ScopeOccurrenceId) :
    (t.leaveScope le scope).leftInstances = leftRecord (leftRecord t.leftInstances (t.calledBelow scope)) (t.calledAt scope) := by
  rw [(leaveScope_eq t scope).1]
  obtain ⟨_, made⟩ := clearInside_eq_of (le := le) ready scope []
  rw [made]
  simp [State.calledAt, below_self, Option.filter]
  cases t.scopeMap[scope]? <;> rfl

theorem twice_calledIn (ready : RangeKeyed s) (apart : Apart si sj) :
    (twice (le := le) s ui si uj sj).calledIn = (twice (le := le) s uj sj ui si).calledIn := by
  have apart' : Apart sj si := ⟨apart.2, apart.1⟩
  unfold twice leaveAs
  rw [leave_calledIn (ready_second ready ui uj si), leave_calledIn (ready_second ready uj ui sj),
    calledBelow_second s ui uj apart, calledBelow_second s uj ui apart', calledAt_second s ui uj apart,
    calledAt_second s uj ui apart']
  simp only
  rw [leave_calledIn (ready_issuing ready ui), leave_calledIn (ready_issuing ready uj)]
  simp only [calledBelow_issuing, calledAt_issuing]
  simp only [countUnmark_append]
  exact countUnmark_count _ fun k => by simp [List.count_append]; omega

theorem twice_leftInstances (ready : RangeKeyed s) (apart : Apart si sj) :
    (twice (le := le) s ui si uj sj).leftInstances = (twice (le := le) s uj sj ui si).leftInstances := by
  have apart' : Apart sj si := ⟨apart.2, apart.1⟩
  unfold twice leaveAs
  rw [leave_leftInstances (ready_second ready ui uj si), leave_leftInstances (ready_second ready uj ui sj),
    calledBelow_second s ui uj apart, calledBelow_second s uj ui apart', calledAt_second s ui uj apart,
    calledAt_second s uj ui apart']
  simp only
  rw [leave_leftInstances (ready_issuing ready ui), leave_leftInstances (ready_issuing ready uj)]
  simp only [calledBelow_issuing, calledAt_issuing]
  apply Std.ExtTreeMap.ext_getElem?; intro k
  simp only [leftRecord_get]
  by_cases a : k ∈ s.calledBelow si <;> by_cases b : k ∈ s.calledAt si <;>
    by_cases c : k ∈ s.calledBelow sj <;> by_cases d : k ∈ s.calledAt sj <;> simp [a, b, c, d]

/-! ### The token fields -/

theorem tokensTake_fst : ∀ (T : List ScopeOccurrenceId) (acc : TokenIndex × List UnitKey × List ScopeOccurrenceId),
    (T.foldl tokensTakeOne acc).1 = T.foldl (·.erase ·) acc.1
  | [], _ => rfl
  | x :: rest, acc => tokensTake_fst rest (tokensTakeOne acc x)

theorem getD_foldl_erase (T : List ScopeOccurrenceId) (I : TokenIndex) (y : ScopeOccurrenceId) (out : y ∉ T) :
    (T.foldl (·.erase ·) I).getD y ∅ = I.getD y ∅ := by
  rw [Std.ExtTreeMap.getD_eq_getD_getElem?, Std.ExtTreeMap.getD_eq_getD_getElem?, foldl_erase_get]
  simp [out]

theorem tokensTake_mem : ∀ (T : List ScopeOccurrenceId) (acc : TokenIndex × List UnitKey × List ScopeOccurrenceId)
    (k : UnitKey), k ∈ (T.foldl tokensTakeOne acc).2.1 ↔ k ∈ acc.2.1 ∨ ∃ y ∈ T, k ∈ acc.1.getD y ∅
  | [], acc, k => by simp
  | x :: rest, acc, k => by
    rw [List.foldl_cons, tokensTake_mem rest]
    simp only [tokensTakeOne, List.mem_append, Std.ExtTreeMap.mem_keys, Std.ExtTreeMap.getD_erase, List.mem_cons]
    constructor
    · rintro ((held | old) | ⟨y, member, inner⟩)
      · exact .inr ⟨x, .inl rfl, held⟩
      · exact .inl old
      · by_cases same : compare x y = .eq
        · simp [same] at inner
        · simp only [same, ↓reduceIte] at inner; exact .inr ⟨y, .inr member, inner⟩
    · rintro (old | ⟨y, (rfl | member), inner⟩)
      · exact .inl (.inr old)
      · exact .inl (.inl inner)
      · by_cases same : compare x y = .eq
        · obtain rfl := Std.LawfulEqCmp.compare_eq_iff_eq.mp same; exact .inl (.inl inner)
        · exact .inr ⟨y, member, by simp only [same, ↓reduceIte]; exact inner⟩

theorem leave_tokensIn {t : State} (ready : RangeKeyed t) (scope : ScopeOccurrenceId) :
    (t.leaveScope le scope).tokensIn = (t.subtree le scope).foldl (·.erase ·) t.tokensIn := by
  rw [(leaveScope_eq t scope).1]
  obtain ⟨_, made⟩ := clearInside_eq_of (le := le) ready scope []
  rw [made]
  exact tokensTake_fst _ _

theorem leave_queuedTokens {t : State} (ready : RangeKeyed t) (scope : ScopeOccurrenceId) :
    (t.leaveScope le scope).queuedTokens = (tokensTake t.tokensIn (t.subtree le scope)).2.1.foldl (·.erase ·) t.queuedTokens := by
  rw [(leaveScope_eq t scope).1]
  obtain ⟨_, made⟩ := clearInside_eq_of (le := le) ready scope []
  rw [made]

theorem twice_tokensIn (ready : RangeKeyed s) (apart : Apart si sj) :
    (twice (le := le) s ui si uj sj).tokensIn = (twice (le := le) s uj sj ui si).tokensIn := by
  have apart' : Apart sj si := ⟨apart.2, apart.1⟩
  unfold twice leaveAs
  rw [leave_tokensIn (ready_second ready ui uj si), leave_tokensIn (ready_second ready uj ui sj),
    subtree_second s ui uj apart, subtree_second s uj ui apart']
  simp only
  rw [leave_tokensIn (ready_issuing ready ui), leave_tokensIn (ready_issuing ready uj),
    subtree_issuing s ui si, subtree_issuing s uj sj]
  apply Std.ExtTreeMap.ext_getElem?; intro k
  simp only [foldl_erase_get]
  by_cases a : k ∈ s.subtree le si <;> by_cases b : k ∈ s.subtree le sj <;> simp [a, b]

theorem twice_queuedTokens (ready : RangeKeyed s) (apart : Apart si sj) :
    (twice (le := le) s ui si uj sj).queuedTokens = (twice (le := le) s uj sj ui si).queuedTokens := by
  have apart' : Apart sj si := ⟨apart.2, apart.1⟩
  unfold twice leaveAs
  rw [leave_queuedTokens (ready_second ready ui uj si), leave_queuedTokens (ready_second ready uj ui sj),
    subtree_second s ui uj apart, subtree_second s uj ui apart']
  simp only
  rw [leave_queuedTokens (ready_issuing ready ui), leave_queuedTokens (ready_issuing ready uj),
    leave_tokensIn (ready_issuing ready ui), leave_tokensIn (ready_issuing ready uj),
    subtree_issuing s ui si, subtree_issuing s uj sj]
  simp only
  -- a key goes when a token of it is indexed under either subtree; the first removal erased only its own subtree's
  -- entries, apart from the second's
  have taken : ∀ (A B : List ScopeOccurrenceId), (∀ y, y ∈ A → y ∈ B → False) → ∀ k,
      k ∈ (tokensTake (A.foldl (·.erase ·) s.tokensIn) B).2.1 ↔ ∃ y ∈ B, k ∈ s.tokensIn.getD y ∅ := by
    intro A B disjoint k
    unfold tokensTake
    rw [tokensTake_mem]
    simp only [List.not_mem_nil, false_or]
    constructor
    · rintro ⟨y, member, inner⟩; exact ⟨y, member, by rwa [getD_foldl_erase A _ y fun h => disjoint y h member] at inner⟩
    · rintro ⟨y, member, inner⟩; exact ⟨y, member, by rwa [getD_foldl_erase A _ y fun h => disjoint y h member]⟩
  have takenAll : ∀ (B : List ScopeOccurrenceId) k,
      k ∈ (tokensTake s.tokensIn B).2.1 ↔ ∃ y ∈ B, k ∈ s.tokensIn.getD y ∅ := by
    intro B k; unfold tokensTake; rw [tokensTake_mem]; simp
  apply Std.ExtTreeMap.ext_getElem?; intro k
  simp only [foldl_erase_get, List.contains_iff_mem,
    taken (s.subtree le si) (s.subtree le sj) (fun y hi hj => subtree_disjoint s apart hi hj) k,
    taken (s.subtree le sj) (s.subtree le si) (fun y hj hi => subtree_disjoint s apart hi hj) k, takenAll]
  by_cases a : ∃ y ∈ s.subtree le si, k ∈ s.tokensIn.getD y ∅ <;>
    by_cases b : ∃ y ∈ s.subtree le sj, k ∈ s.tokensIn.getD y ∅ <;> simp only [a, b, ↓reduceIte]

/-! ### The fields keyed by removed occurrence -/

/-- An occurrence of `m` stands in one of `T`'s scope occurrences under the key `id`. -/
def GoneIn (m : OccurrenceMap) (T : List ScopeOccurrenceId) (id : OccurrenceId) : Prop :=
  ∃ o ∈ occurrenceList m, o.scope ∈ T ∧ o.id = id

instance (m : OccurrenceMap) (T : List ScopeOccurrenceId) (id : OccurrenceId) : Decidable (GoneIn m T id) := by
  unfold GoneIn; infer_instance

theorem cleared_any (t : State) (T : List ScopeOccurrenceId) (id : OccurrenceId) (f : Occurrence → Occurrence → Bool) :
    ((T.reverse.flatMap fun current =>
      (t.occurrences.filter fun o => o.scope == current && !([] : List OccurrenceId).contains o.id).mergeSort f).any
        (·.id == id)) = decide (GoneIn t.occurrenceMap T id) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  simp only [List.any_eq_true, List.mem_flatMap, List.mem_reverse, List.mem_mergeSort, List.mem_filter, beq_iff_eq,
    List.contains_nil, Bool.not_false, Bool.and_true, GoneIn]
  constructor
  · rintro ⟨o, ⟨current, member, present, same⟩, rfl⟩; exact ⟨o, present, same ▸ member, rfl⟩
  · rintro ⟨o, present, member, rfl⟩; exact ⟨o, ⟨o.scope, member, present, rfl⟩, rfl⟩

theorem leave_itemOrdinals {t : State} (ready : RangeKeyed t) (scope : ScopeOccurrenceId) :
    (t.leaveScope le scope).itemOrdinals = t.itemOrdinals.filter fun id _ => !decide (GoneIn t.occurrenceMap (t.subtree le scope) id) := by
  rw [(leaveScope_eq t scope).1]
  obtain ⟨_, made⟩ := clearInside_eq_of (le := le) ready scope []
  rw [made]
  simp only
  congr 1; funext id _; rw [cleared_any]

theorem leave_endRaised {t : State} (ready : RangeKeyed t) (scope : ScopeOccurrenceId) :
    (t.leaveScope le scope).endRaised = t.endRaised.filter fun id _ => !decide (GoneIn t.occurrenceMap (t.subtree le scope) id) := by
  rw [(leaveScope_eq t scope).1]
  obtain ⟨_, made⟩ := clearInside_eq_of (le := le) ready scope []
  rw [made]
  simp only [clearedOccurrences_eq ready]
  congr 1; funext id _; rw [cleared_any]

theorem goneIn_second (ready : RangeKeyed s) (ui : UnitKey) (apart : Apart si sj) (id : OccurrenceId) :
    GoneIn (({ s with issuing := ui } : State).leaveScope le si).occurrenceMap (s.subtree le sj) id ↔
      GoneIn s.occurrenceMap (s.subtree le sj) id := by
  unfold GoneIn
  simp only [mem_occurrenceList]
  rw [leave_occurrenceMap (ready_issuing ready ui), subtree_issuing]
  simp only [Std.ExtTreeMap.getElem?_filter']
  constructor
  · rintro ⟨o, ⟨k, found⟩, member, rfl⟩
    cases h : s.occurrenceMap[k]? with
    | none => simp [h] at found
    | some o' =>
      rw [h] at found
      simp only [Option.filter] at found
      split at found
      · cases found; exact ⟨o, ⟨k, h⟩, member, rfl⟩
      · cases found
  · rintro ⟨o, ⟨k, found⟩, member, rfl⟩
    refine ⟨o, ⟨k, ?_⟩, member, rfl⟩
    have out : (s.subtree le si).contains o.scope = false :=
      Bool.eq_false_iff.mpr fun h => subtree_disjoint s apart (List.contains_iff_mem.mp h) member
    simp [found, Option.filter]
    exact fun h => subtree_disjoint s apart h member

theorem twice_itemOrdinals (ready : RangeKeyed s) (apart : Apart si sj) :
    (twice (le := le) s ui si uj sj).itemOrdinals = (twice (le := le) s uj sj ui si).itemOrdinals := by
  have apart' : Apart sj si := ⟨apart.2, apart.1⟩
  unfold twice leaveAs
  rw [leave_itemOrdinals (ready_second ready ui uj si), leave_itemOrdinals (ready_second ready uj ui sj),
    subtree_second s ui uj apart, subtree_second s uj ui apart']
  simp only
  rw [leave_itemOrdinals (ready_issuing ready ui), leave_itemOrdinals (ready_issuing ready uj),
    subtree_issuing s ui si, subtree_issuing s uj sj]
  apply Std.ExtTreeMap.ext_getElem?; intro k
  simp only [Std.ExtTreeMap.getElem?_filter', goneIn_second ready ui apart, goneIn_second ready uj apart']
  cases s.itemOrdinals[k]? with
  | none => rfl
  | some v =>
    by_cases a : GoneIn s.occurrenceMap (s.subtree le si) k <;> by_cases b : GoneIn s.occurrenceMap (s.subtree le sj) k <;>
      simp [Option.filter, a, b]

theorem twice_endRaised (ready : RangeKeyed s) (apart : Apart si sj) :
    (twice (le := le) s ui si uj sj).endRaised = (twice (le := le) s uj sj ui si).endRaised := by
  have apart' : Apart sj si := ⟨apart.2, apart.1⟩
  unfold twice leaveAs
  rw [leave_endRaised (ready_second ready ui uj si), leave_endRaised (ready_second ready uj ui sj),
    subtree_second s ui uj apart, subtree_second s uj ui apart']
  simp only
  rw [leave_endRaised (ready_issuing ready ui), leave_endRaised (ready_issuing ready uj),
    subtree_issuing s ui si, subtree_issuing s uj sj]
  apply Std.ExtTreeMap.ext_getElem?; intro k
  simp only [Std.ExtTreeMap.getElem?_filter', goneIn_second ready ui apart, goneIn_second ready uj apart']
  cases s.endRaised[k]? with
  | none => rfl
  | some v =>
    by_cases a : GoneIn s.occurrenceMap (s.subtree le si) k <;> by_cases b : GoneIn s.occurrenceMap (s.subtree le sj) k <;>
      simp [Option.filter, a, b]

/-! ### The busy positions a removal releases (`busyCount`, `idled`) -/

/-- What clearing `scope` (its subtree `T`) unmarks busy (`clearInside_busyCount`'s list, nothing kept). -/
def Gone (t : State) (T : List ScopeOccurrenceId) (scope : ScopeOccurrenceId) : List ScopeOccurrenceId :=
  (tokensTake t.tokensIn T).2.2 ++ (t.batchTokens.filter (T.contains ·.busyScope)).map (·.busyScope) ++
    ((itemList t.openItems).filter fun item => T.contains item.scope && !([] : List OccurrenceId).contains item.id.occurrence).flatMap
      OpenItem.busy ++
    (t.occurrences.filter fun occurrence => T.contains occurrence.scope && !([] : List OccurrenceId).contains occurrence.id).flatMap
      Occurrence.busy ++
    (t.scopes.filter ((T.filter (· != scope)).contains ·.id)).filterMap (·.parent) ++
    t.slots.keptAlive.filter T.contains

theorem leave_busyCount {t : State} (ready : RangeKeyed t) (scope : ScopeOccurrenceId) :
    (t.leaveScope le scope).busyCount = busyUnmark (busyUnmark t.busyCount (Gone t (t.subtree le scope) scope))
      ((t.scopeMap[scope]?).toList.filterMap (·.parent)) := by
  rw [(leaveScope_eq t scope).1]
  obtain ⟨_, made⟩ := clearInside_eq_of (le := le) ready scope []
  rw [made]
  simp only [Std.ExtTreeMap.getElem?_filter', below_self]
  unfold Gone
  cases t.scopeMap[scope]? <;> rfl

theorem leave_parkedMap {t : State} (ready : RangeKeyed t) (scope : ScopeOccurrenceId) :
    (t.leaveScope le scope).slots.parkedMap =
      t.slots.parkedMap.filter fun occurrence _ => !(t.subtree le scope).contains occurrence.scope := by
  rw [(leaveScope_eq t scope).1]
  obtain ⟨_, made⟩ := clearInside_eq_of (le := le) ready scope []
  rw [made]

theorem leave_heldMap {t : State} (ready : RangeKeyed t) (scope : ScopeOccurrenceId) :
    (t.leaveScope le scope).slots.heldMap = t.slots.heldMap.filter fun _ held => !(t.subtree le scope).contains held.scope := by
  rw [(leaveScope_eq t scope).1]
  obtain ⟨_, made⟩ := clearInside_eq_of (le := le) ready scope []
  rw [made]

/-- A filter of a map's pairs that every pair the later filter keeps passes is no filter there. -/
theorem filter_pairs_disjoint {κ ν β : Type} (l : List (κ × ν)) (g : κ → ν → Bool) (view : κ × ν → β) (h : β → Bool)
    (passes : ∀ p ∈ l, h (view p) = true → g p.1 p.2 = true) :
    ((l.filter fun p => g p.1 p.2).map view).filter h = (l.map view).filter h := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    have ih := ih fun q member => passes q (List.mem_cons_of_mem _ member)
    by_cases hp : h (view p) = true
    · have gp := passes p (List.mem_cons_self ..) hp
      simp [gp, hp, ih]
    · by_cases gp : g p.1 p.2 = true <;> simp [gp, hp, ih]

theorem tokensTake_local : ∀ (T : List ScopeOccurrenceId) (I1 I2 : TokenIndex) (a : List UnitKey) (b : List ScopeOccurrenceId),
    (∀ y ∈ T, I1.getD y ∅ = I2.getD y ∅) → (T.foldl tokensTakeOne (I1, a, b)).2 = (T.foldl tokensTakeOne (I2, a, b)).2
  | [], _, _, _, _, _ => rfl
  | x :: rest, I1, I2, a, b, same => by
    simp only [List.foldl_cons, tokensTakeOne]
    rw [same x (List.mem_cons_self ..)]
    exact tokensTake_local rest _ _ _ _ fun y member => by
      rw [Std.ExtTreeMap.getD_erase, Std.ExtTreeMap.getD_erase, same y (List.mem_cons_of_mem _ member)]

theorem gone_second (ready : RangeKeyed s) (ui uj : UnitKey) (apart : Apart si sj) :
    Gone ({ (({ s with issuing := ui } : State).leaveScope le si) with issuing := uj } : State) (s.subtree le sj) sj =
      Gone s (s.subtree le sj) sj := by
  have out : ∀ x, x ∈ s.subtree le sj → (s.subtree le si).contains x = false := fun x hj =>
    Bool.eq_false_iff.mpr fun hi => subtree_disjoint s apart (List.contains_iff_mem.mp hi) hj
  unfold Gone
  simp only [FeatureSlots.keptAlive, FeatureSlots.parked, FeatureSlots.held, State.scopes, State.occurrences]
  rw [leave_tokensIn (ready_issuing ready ui), leave_batchTokens (ready_issuing ready ui),
    leave_openItems (ready_issuing ready ui), leave_occurrenceMap (ready_issuing ready ui),
    leaveScope_scopeMap ({ s with issuing := ui } : State) si, leave_parkedMap (ready_issuing ready ui),
    leave_heldMap (ready_issuing ready ui), subtree_issuing]
  simp only [tokensTake, List.filter_append, parkedList, heldList, itemList, occurrenceList, scopeList]
  have notI : ∀ x, x ∈ s.subtree le sj → ¬ x ∈ s.subtree le si := fun x hj hi => subtree_disjoint s apart hi hj
  -- the tokens: the first removal erased only its own subtree's entries
  rw [tokensTake_local (s.subtree le sj) _ s.tokensIn [] [] fun y member => getD_foldl_erase _ _ y (notI y member)]
  -- the running batch
  rw [List.filter_filter]
  have batch : (s.batchTokens.filter fun x => (s.subtree le sj).contains x.busyScope &&
      !(s.subtree le si).contains x.busyScope) = s.batchTokens.filter fun x => (s.subtree le sj).contains x.busyScope :=
    List.filter_congr fun x _ => by
      by_cases hj : (s.subtree le sj).contains x.busyScope = true
      · rw [hj, out _ (List.contains_iff_mem.mp hj)]; rfl
      · rw [Bool.eq_false_iff.mpr hj]; rfl
  rw [batch]
  have outJ : ∀ x, (s.subtree le sj).contains x = true → (!(s.subtree le si).contains x) = true := fun x hj => by
    rw [out x (List.contains_iff_mem.mp hj)]; rfl
  have items : ((s.openItems.filter fun _ item => !(s.subtree le si).contains item.scope).toList.map (·.2)).filter
      (fun item => (s.subtree le sj).contains item.scope && ![].contains item.id.occurrence) =
      (s.openItems.toList.map (·.2)).filter
        (fun item => (s.subtree le sj).contains item.scope && ![].contains item.id.occurrence) := by
    rw [Std.ExtTreeMap.toList_filter]
    exact filter_pairs_disjoint _ (fun _ (item : OpenItem) => !(s.subtree le si).contains item.scope) (·.2) _ fun p _ h => by
      simp only [Bool.and_eq_true] at h; exact outJ _ h.1
  have occs : ((s.occurrenceMap.filter fun _ o => !(s.subtree le si).contains o.scope).toList.map (·.2)).filter
      (fun occurrence => (s.subtree le sj).contains occurrence.scope && ![].contains occurrence.id) =
      (s.occurrenceMap.toList.map (·.2)).filter
        (fun occurrence => (s.subtree le sj).contains occurrence.scope && ![].contains occurrence.id) := by
    rw [Std.ExtTreeMap.toList_filter]
    exact filter_pairs_disjoint _ (fun _ (o : Occurrence) => !(s.subtree le si).contains o.scope) (·.2) _ fun p _ h => by
      simp only [Bool.and_eq_true] at h; exact outJ _ h.1
  have erased : (s.scopeMap.filter fun key _ => !State.below si.segments key.segments).erase si =
      s.scopeMap.filter fun key _ => !State.below si.segments key.segments && key != si := by
    apply Std.ExtTreeMap.ext_getElem?; intro k
    simp only [Std.ExtTreeMap.getElem?_erase, Std.ExtTreeMap.getElem?_filter']
    by_cases hk : si = k
    · subst hk; cases s.scopeMap[si]? <;> simp [Option.filter]
    · have hc : compare si k ≠ .eq := fun h => hk (Std.LawfulEqCmp.compare_eq_iff_eq.mp h)
      cases s.scopeMap[k]? <;> simp [hc, Option.filter, Ne.symm hk]
  have scopes : ((s.scopeMap.filter fun key _ => !State.below si.segments key.segments && key != si).toList.map
      (·.2)).filter (fun x => ((s.subtree le sj).filter (· != sj)).contains x.id) =
      (s.scopeMap.toList.map (·.2)).filter (fun x => ((s.subtree le sj).filter (· != sj)).contains x.id) := by
    rw [Std.ExtTreeMap.toList_filter]
    refine filter_pairs_disjoint _ (fun (key : ScopeOccurrenceId) (_ : ScopeOccurrence) => !State.below si.segments key.segments && key != si) (·.2) _
      fun p member h => ?_
    have found : s.scopeMap[p.1]? = some p.2 := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp member
    have keyed : p.2.id = p.1 := ready.scopes p.1 p.2 found
    have inJ : p.1 ∈ s.subtree le sj := by
      have := List.mem_filter.mp (List.contains_iff_mem.mp h); rw [← keyed]; exact this.1
    have notIn := notI p.1 inJ
    rw [mem_subtree_scopes ready.scopes] at notIn
    simp only [not_or, not_exists, not_and] at notIn
    have nb : State.below si.segments p.1.segments = false := Bool.eq_false_iff.mpr fun b =>
      notIn.2 p.2 (mem_scopeList.mpr ⟨p.1, found⟩) keyed b
    simp only [nb, Bool.not_false, Bool.true_and, bne_iff_ne, ne_eq]
    exact notIn.1
  have parked : ((((s.slots.parkedMap.filter fun occurrence _ => !(s.subtree le si).contains occurrence.scope).toList.map
      fun x => ({ occurrence := x.fst, flow := x.snd } : Parked)).map fun x => x.occurrence.scope).filter
        (s.subtree le sj).contains) =
      ((s.slots.parkedMap.toList.map fun x => ({ occurrence := x.fst, flow := x.snd } : Parked)).map
        fun x => x.occurrence.scope).filter (s.subtree le sj).contains := by
    rw [Std.ExtTreeMap.toList_filter, List.map_map, List.map_map]
    exact filter_pairs_disjoint _ (fun (occurrence : OccurrenceId) (_ : FlowId) => !(s.subtree le si).contains occurrence.scope) _ _
      fun p _ h => outJ _ h
  have held : ((((s.slots.heldMap.filter fun _ held => !(s.subtree le si).contains held.scope).toList.map
      fun x => ({ occurrence := x.fst, scope := x.snd.scope } : Held)).map fun x => x.scope).filter
        (s.subtree le sj).contains) =
      ((s.slots.heldMap.toList.map fun x => ({ occurrence := x.fst, scope := x.snd.scope } : Held)).map
        fun x => x.scope).filter (s.subtree le sj).contains := by
    rw [Std.ExtTreeMap.toList_filter, List.map_map, List.map_map]
    exact filter_pairs_disjoint _ (fun _ (held : HeldEntry) => !(s.subtree le si).contains held.scope) _ _ fun p _ h => outJ _ h
  rw [items, occs, erased, scopes, parked, held]

theorem gone_issuing (t : State) (u : UnitKey) (T : List ScopeOccurrenceId) (x : ScopeOccurrenceId) :
    Gone ({ t with issuing := u } : State) T x = Gone t T x := rfl

theorem twice_busyCount (ready : RangeKeyed s) (apart : Apart si sj) :
    (twice (le := le) s ui si uj sj).busyCount = (twice (le := le) s uj sj ui si).busyCount := by
  have apart' : Apart sj si := ⟨apart.2, apart.1⟩
  unfold twice leaveAs
  rw [leave_busyCount (ready_second ready ui uj si), leave_busyCount (ready_second ready uj ui sj),
    subtree_second s ui uj apart, subtree_second s uj ui apart', gone_second ready ui uj apart,
    gone_second ready uj ui apart', scopeMap_second s ui uj apart (by rw [atOrBelow_def]; simp),
    scopeMap_second s uj ui apart' (by rw [atOrBelow_def]; simp)]
  simp only
  rw [leave_busyCount (ready_issuing ready ui), leave_busyCount (ready_issuing ready uj),
    subtree_issuing s ui si, subtree_issuing s uj sj]
  simp only [gone_issuing, busyUnmark, countUnmark_append]
  exact countUnmark_count _ fun k => by simp [List.count_append]; omega

/-- Two unit-valued maps with the same members are one. -/
theorem unitSet_ext {κ : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ] {S T : Std.ExtTreeMap κ Unit compare}
    (same : ∀ x, x ∈ S ↔ x ∈ T) : S = T := by
  apply Std.ExtTreeMap.ext_getElem?; intro x
  have h := same x
  rw [Std.ExtTreeMap.mem_iff_isSome_getElem?, Std.ExtTreeMap.mem_iff_isSome_getElem?] at h
  cases hS : S[x]? <;> cases hT : T[x]? <;> simp_all

theorem insertAll_mem {κ : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ] :
    ∀ (l : List κ) (S : Std.ExtTreeMap κ Unit compare) (x : κ),
    x ∈ l.foldl (fun set scope => set.insert scope ()) S ↔ x ∈ S ∨ x ∈ l
  | [], S, x => by simp
  | y :: rest, S, x => by
    rw [List.foldl_cons, insertAll_mem rest, Std.ExtTreeMap.mem_insert]
    by_cases h : x = y
    · subst h; simp
    · have hc : ¬ compare y x = .eq := fun e => h (Std.LawfulEqCmp.compare_eq_iff_eq.mp e).symm
      simp [hc, h]

theorem idleInsert_get (r : IdleReports) (u : UnitKey) (l : List ScopeOccurrenceId) (w : UnitKey) :
    (idleInsert r u l)[w]? = if u = w ∧ l ≠ [] then some (l.foldl (fun set scope => set.insert scope ()) (r.getD u ∅))
      else r[w]? := by
  unfold idleInsert
  by_cases e : l = []
  · subst e; simp
  · have ne : l.isEmpty = false := by cases l <;> simp_all
    rw [ne]
    simp only [Bool.false_eq_true, ↓reduceIte, Std.ExtTreeMap.getElem?_insert]
    by_cases hw : u = w
    · subst hw; simp [e]
    · have hc : ¬ compare u w = .eq := fun h => hw (Std.LawfulEqCmp.compare_eq_iff_eq.mp h)
      simp [hc, hw]

theorem idleInsert_getD (r : IdleReports) (u : UnitKey) (l : List ScopeOccurrenceId) (w : UnitKey) (x : ScopeOccurrenceId) :
    x ∈ (idleInsert r u l).getD w ∅ ↔ x ∈ r.getD w ∅ ∨ (u = w ∧ x ∈ l) := by
  rw [Std.ExtTreeMap.getD_eq_getD_getElem?, idleInsert_get]
  by_cases hw : u = w
  · subst hw
    by_cases e : l = []
    · subst e; simp [Std.ExtTreeMap.getD_eq_getD_getElem?]
    · simp [e, insertAll_mem, Std.ExtTreeMap.getD_eq_getD_getElem?]
  · simp [hw, Std.ExtTreeMap.getD_eq_getD_getElem?]

theorem idleInsert_getD_ne {r : IdleReports} {u w : UnitKey} (l : List ScopeOccurrenceId) (hw : ¬ u = w) :
    (idleInsert r u l).getD w ∅ = r.getD w ∅ := by
  rw [Std.ExtTreeMap.getD_eq_getD_getElem?, idleInsert_get]
  simp only [hw, false_and, ↓reduceIte]
  exact (Std.ExtTreeMap.getD_eq_getD_getElem? ..).symm

/-- **Two idle reports commute**, under one issuer or two: each adds its scope occurrences to its issuer's set. -/
theorem idleInsert_comm (r : IdleReports) (u v : UnitKey) (a b : List ScopeOccurrenceId) :
    idleInsert (idleInsert r u a) v b = idleInsert (idleInsert r v b) u a := by
  apply Std.ExtTreeMap.ext_getElem?; intro w
  rw [idleInsert_get, idleInsert_get, idleInsert_get, idleInsert_get]
  by_cases hu : u = w <;> by_cases hv : v = w <;> by_cases ea : a = [] <;> by_cases eb : b = [] <;>
    simp only [hu, hv, ea, eb, ne_eq, not_true_eq_false, not_false_eq_true, and_true, and_false, ↓reduceIte]
  all_goals first
    | rfl
    | (congr 1; apply unitSet_ext; intro x; simp only [insertAll_mem, idleInsert_getD]; subst_vars; simp_all
       constructor <;> intro h <;> rcases h with (h | h) | h <;> simp [h])
    | (simp only [idleInsert_getD_ne _ hu])
    | (simp only [idleInsert_getD_ne _ hv])

theorem idleReport_comm (r : IdleReports) (u v : UnitKey) (a b : List ScopeOccurrenceId) :
    idleReport (idleReport r u a) v b = idleReport (idleReport r v b) u a :=
  idleInsert_comm _ _ _ _ _

theorem leave_idled {t : State} (ready : RangeKeyed t) (scope : ScopeOccurrenceId) :
    (t.leaveScope le scope).idled = idleReport (idleReport t.idled t.issuing (Gone t (t.subtree le scope) scope))
      t.issuing ((t.scopeMap[scope]?).toList.filterMap (·.parent)) := by
  rw [(leaveScope_eq t scope).1]
  obtain ⟨_, made⟩ := clearInside_eq_of (le := le) ready scope []
  rw [made]
  simp only [Std.ExtTreeMap.getElem?_filter', below_self]
  unfold Gone
  cases t.scopeMap[scope]? <;> rfl

theorem twice_idled (ready : RangeKeyed s) (apart : Apart si sj) :
    (twice (le := le) s ui si uj sj).idled = (twice (le := le) s uj sj ui si).idled := by
  have apart' : Apart sj si := ⟨apart.2, apart.1⟩
  unfold twice leaveAs
  rw [leave_idled (ready_second ready ui uj si), leave_idled (ready_second ready uj ui sj),
    subtree_second s ui uj apart, subtree_second s uj ui apart', gone_second ready ui uj apart,
    gone_second ready uj ui apart', scopeMap_second s ui uj apart (by rw [atOrBelow_def]; simp),
    scopeMap_second s uj ui apart' (by rw [atOrBelow_def]; simp)]
  simp only
  rw [leave_idled (ready_issuing ready ui), leave_idled (ready_issuing ready uj),
    subtree_issuing s ui si, subtree_issuing s uj sj]
  simp only [gone_issuing]
  generalize s.idled = I
  generalize Gone s (s.subtree le si) si = Gi
  generalize Gone s (s.subtree le sj) sj = Gj
  generalize (s.scopeMap[si]?).toList.filterMap (·.parent) = Pi
  generalize (s.scopeMap[sj]?).toList.filterMap (·.parent) = Pj
  rw [idleReport_comm (idleReport I ui Gi) ui uj Pi Gj, idleReport_comm I ui uj Gi Gj,
    idleReport_comm (idleReport (idleReport I uj Gj) ui Gi) ui uj Pi Pj,
    idleReport_comm (idleReport I uj Gj) ui uj Gi Pj]

/-! ### The reach index unmarks commute (`reachIn`, and the compensation runs' `resumes`) -/

/-- The reach keys `entries` unmark under scope occurrence `x`, in order. -/
def atScope (entries : List (ScopeOccurrenceId × ReachKey)) (x : ScopeOccurrenceId) : List ReachKey :=
  (entries.filter (·.1 == x)).map (·.2)

theorem reachUnmark_get : ∀ (entries : List (ScopeOccurrenceId × ReachKey)) (index : ReachIndex) (x : ScopeOccurrenceId),
    (reachUnmark index entries)[x]? = if atScope entries x = [] then index[x]? else
      if (countUnmark (index.getD x ∅) (atScope entries x)).isEmpty then none
      else some (countUnmark (index.getD x ∅) (atScope entries x))
  | [], index, x => by simp [reachUnmark, atScope]
  | (y, key) :: rest, index, x => by
    have step : reachUnmark index ((y, key) :: rest) = reachUnmark
        (if (if (index.getD y ∅).getD key 0 ≤ 1 then (index.getD y ∅).erase key
            else (index.getD y ∅).insert key ((index.getD y ∅).getD key 0 - 1)).isEmpty then index.erase y
         else index.insert y (if (index.getD y ∅).getD key 0 ≤ 1 then (index.getD y ∅).erase key
            else (index.getD y ∅).insert key ((index.getD y ∅).getD key 0 - 1))) rest := rfl
    rw [step, reachUnmark_get rest]
    generalize hleft : (if (index.getD y ∅).getD key 0 ≤ 1 then (index.getD y ∅).erase key
      else (index.getD y ∅).insert key ((index.getD y ∅).getD key 0 - 1)) = left
    have one : countUnmark (index.getD y ∅) [key] = left := by rw [← hleft]; rfl
    by_cases hx : y = x
    · subst hx
      have cons : atScope ((y, key) :: rest) y = key :: atScope rest y := by simp [atScope]
      rw [cons]
      have getD_after : (if left.isEmpty then index.erase y else index.insert y left).getD y ∅ = left := by
        by_cases e : left.isEmpty
        · simp only [e, ↓reduceIte, Std.ExtTreeMap.getD_erase_self]
          exact (Std.ExtTreeMap.isEmpty_iff.mp e).symm
        · simp only [e, Bool.false_eq_true, ↓reduceIte, Std.ExtTreeMap.getD_insert_self]
      rw [getD_after]
      have unfold1 : countUnmark (index.getD y ∅) (key :: atScope rest y) = countUnmark left (atScope rest y) := by
        rw [← one]; rfl
      rw [unfold1]
      simp only [↓reduceIte, List.cons_ne_nil]
      by_cases r : atScope rest y = []
      · rw [r]
        by_cases e : left.isEmpty
        · simp [e, countUnmark]
        · simp [e, countUnmark]
      · simp only [r, ↓reduceIte]
    · have cons : atScope ((y, key) :: rest) x = atScope rest x := by
        simp [atScope, hx]
      rw [cons]
      have hc : ¬ compare y x = .eq := fun h => hx (Std.LawfulEqCmp.compare_eq_iff_eq.mp h)
      have get_after : (if left.isEmpty then index.erase y else index.insert y left)[x]? = index[x]? := by
        by_cases e : left.isEmpty
        · simp [e, Std.ExtTreeMap.getElem?_erase, hc]
        · simp [e, Std.ExtTreeMap.getElem?_insert, hc]
      have getD_after : (if left.isEmpty then index.erase y else index.insert y left).getD x ∅ = index.getD x ∅ := by
        rw [Std.ExtTreeMap.getD_eq_getD_getElem?, get_after, ← Std.ExtTreeMap.getD_eq_getD_getElem?]
      rw [get_after, getD_after]

theorem reachUnmark_append (index : ReachIndex) (a b : List (ScopeOccurrenceId × ReachKey)) :
    reachUnmark (reachUnmark index a) b = reachUnmark index (a ++ b) := by
  simp [reachUnmark, List.foldl_append]

/-- Two reach unmarkings in either order. -/
theorem reachUnmark_comm (index : ReachIndex) (a b : List (ScopeOccurrenceId × ReachKey)) :
    reachUnmark (reachUnmark index a) b = reachUnmark (reachUnmark index b) a := by
  rw [reachUnmark_append, reachUnmark_append]
  apply Std.ExtTreeMap.ext_getElem?; intro x
  rw [reachUnmark_get, reachUnmark_get]
  have counts : ∀ k, (atScope (a ++ b) x).count k = (atScope (b ++ a) x).count k := fun k => by
    simp only [atScope, List.filter_append, List.map_append, List.count_append]; omega
  have same := countUnmark_count (index.getD x ∅) counts
  have nil : atScope (a ++ b) x = [] ↔ atScope (b ++ a) x = [] := by
    simp only [atScope, List.filter_append, List.map_append, List.append_eq_nil_iff]; exact And.comm
  by_cases e : atScope (a ++ b) x = []
  · simp only [e, nil.mp e, ↓reduceIte]
  · have e' : ¬ atScope (b ++ a) x = [] := fun h => e (nil.mpr h)
    simp only [e, e', ↓reduceIte, same]

/-- What clearing `scope` (its subtree `T`) unmarks from the reach index (`clearedReach_eq`, nothing kept). -/
def Reach (t : State) (T : List ScopeOccurrenceId) (scope : ScopeOccurrenceId) : List (ScopeOccurrenceId × ReachKey) :=
  (tokensTake t.tokensIn T).2.1.flatMap (fun unit => (t.queuedTokens[unit]?).toList.flatMap Token.flowReach) ++
    (t.batchTokens.filter (T.contains ·.busyScope)).flatMap Token.flowReach ++
    ((itemList t.openItems).filter fun item => T.contains item.scope && !([] : List OccurrenceId).contains item.id.occurrence).flatMap
      OpenItem.elementReach ++
    (t.scopes.filter ((T.filter (· != scope)).contains ·.id)).flatMap ScopeOccurrence.elementReach ++
    (t.slots.parked.filter (T.contains ·.occurrence.scope)).flatMap Parked.reach ++
    (t.slots.held.filter (T.contains ·.scope)).flatMap Held.reach

theorem leave_reachIn {t : State} (ready : RangeKeyed t) (scope : ScopeOccurrenceId) :
    (t.leaveScope le scope).reachIn = reachUnmark (reachUnmark t.reachIn (Reach t (t.subtree le scope) scope))
      ((t.scopeMap[scope]?).toList.flatMap ScopeOccurrence.elementReach) := by
  have nested : (t.scopesBelow scope).filter (((t.subtree le scope).filter (· != scope)).contains ·.id) =
      t.scopes.filter (((t.subtree le scope).filter (· != scope)).contains ·.id) :=
    scopesBelow_filter ready.scopes scope fun entry selected => by
      obtain ⟨member, other⟩ := List.mem_filter.mp (List.contains_iff_mem.mp selected)
      rcases (mem_subtree t le scope entry.id).mp member with same | below
      · simp [same] at other
      · exact ((mem_nestedKeys t scope entry.id).mp below).2
  rw [(leaveScope_eq t scope).1]
  obtain ⟨_, made⟩ := clearInside_eq_of (le := le) ready scope []
  rw [made]
  simp only [Std.ExtTreeMap.getElem?_filter', below_self]
  rw [clearedReach_eq ready.held le, nested]
  unfold Reach
  cases t.scopeMap[scope]? <;> rfl

/-- Under the token index, the units queued in two apart subtrees are apart. -/
theorem taken_apart (indexed : TokensIndexedBy s.tokensIn s.queuedTokens) (apart : Apart si sj) (k : UnitKey)
    (inJ : k ∈ (tokensTake s.tokensIn (s.subtree le sj)).2.1) : ¬ k ∈ (tokensTake s.tokensIn (s.subtree le si)).2.1 := by
  intro inI
  unfold tokensTake at inI inJ
  rw [tokensTake_mem] at inI inJ
  simp only [List.not_mem_nil, false_or] at inI inJ
  obtain ⟨yi, memI, hi⟩ := inI
  obtain ⟨yj, memJ, hj⟩ := inJ
  obtain ⟨ti, qi, bi⟩ := (indexed yi k).mp hi
  obtain ⟨tj, qj, bj⟩ := (indexed yj k).mp hj
  rw [qi] at qj; cases qj
  exact subtree_disjoint s apart memI (bi ▸ bj ▸ memJ)

theorem reach_second (ready : RangeKeyed s) (indexed : TokensIndexedBy s.tokensIn s.queuedTokens) (ui uj : UnitKey)
    (apart : Apart si sj) :
    Reach ({ (({ s with issuing := ui } : State).leaveScope le si) with issuing := uj } : State) (s.subtree le sj) sj =
      Reach s (s.subtree le sj) sj := by
  have out : ∀ x, x ∈ s.subtree le sj → (s.subtree le si).contains x = false := fun x hj =>
    Bool.eq_false_iff.mpr fun hi => subtree_disjoint s apart (List.contains_iff_mem.mp hi) hj
  have notI : ∀ x, x ∈ s.subtree le sj → ¬ x ∈ s.subtree le si := fun x hj hi => subtree_disjoint s apart hi hj
  have outJ : ∀ x, (s.subtree le sj).contains x = true → (!(s.subtree le si).contains x) = true := fun x hj => by
    rw [out x (List.contains_iff_mem.mp hj)]; rfl
  unfold Reach
  simp only [FeatureSlots.parked, FeatureSlots.held, State.scopes]
  rw [leave_tokensIn (ready_issuing ready ui), leave_batchTokens (ready_issuing ready ui),
    leave_openItems (ready_issuing ready ui), leave_queuedTokens (ready_issuing ready ui),
    leaveScope_scopeMap ({ s with issuing := ui } : State) si, leave_parkedMap (ready_issuing ready ui),
    leave_heldMap (ready_issuing ready ui), subtree_issuing]
  simp only [parkedList, heldList, itemList, scopeList]
  have taken : (tokensTake (List.foldl (·.erase ·) s.tokensIn (s.subtree le si)) (s.subtree le sj)).2.1 =
      (tokensTake s.tokensIn (s.subtree le sj)).2.1 := by
    unfold tokensTake
    rw [tokensTake_local (s.subtree le sj) _ s.tokensIn [] [] fun y member => getD_foldl_erase _ _ y (notI y member)]
  rw [taken]
  have queued : ((tokensTake s.tokensIn (s.subtree le sj)).2.1.flatMap fun unit =>
      (((tokensTake s.tokensIn (s.subtree le si)).2.1.foldl (·.erase ·) s.queuedTokens)[unit]?).toList.flatMap
        Token.flowReach) =
      (tokensTake s.tokensIn (s.subtree le sj)).2.1.flatMap fun unit =>
        (s.queuedTokens[unit]?).toList.flatMap Token.flowReach := by
    simp only [List.flatMap_def]
    congr 1
    apply List.map_congr_left
    intro k hk
    rw [foldl_erase_get]
    have no := taken_apart indexed apart k hk
    simp [no]
  rw [queued, List.filter_filter]
  have batch : (s.batchTokens.filter fun x => (s.subtree le sj).contains x.busyScope &&
      !(s.subtree le si).contains x.busyScope) = s.batchTokens.filter fun x => (s.subtree le sj).contains x.busyScope :=
    List.filter_congr fun x _ => by
      by_cases hj : (s.subtree le sj).contains x.busyScope = true
      · rw [hj, out _ (List.contains_iff_mem.mp hj)]; rfl
      · rw [Bool.eq_false_iff.mpr hj]; rfl
  rw [batch]
  have items : ((s.openItems.filter fun _ item => !(s.subtree le si).contains item.scope).toList.map (·.2)).filter
      (fun item => (s.subtree le sj).contains item.scope && ![].contains item.id.occurrence) =
      (s.openItems.toList.map (·.2)).filter
        (fun item => (s.subtree le sj).contains item.scope && ![].contains item.id.occurrence) := by
    rw [Std.ExtTreeMap.toList_filter]
    exact filter_pairs_disjoint _ (fun _ (item : OpenItem) => !(s.subtree le si).contains item.scope) (·.2) _ fun p _ h => by
      simp only [Bool.and_eq_true] at h; exact outJ _ h.1
  have erased : (s.scopeMap.filter fun key _ => !State.below si.segments key.segments).erase si =
      s.scopeMap.filter fun key _ => !State.below si.segments key.segments && key != si := by
    apply Std.ExtTreeMap.ext_getElem?; intro k
    simp only [Std.ExtTreeMap.getElem?_erase, Std.ExtTreeMap.getElem?_filter']
    by_cases hk : si = k
    · subst hk; cases s.scopeMap[si]? <;> simp [Option.filter]
    · have hc : compare si k ≠ .eq := fun h => hk (Std.LawfulEqCmp.compare_eq_iff_eq.mp h)
      cases s.scopeMap[k]? <;> simp [hc, Option.filter, Ne.symm hk]
  have scopes : ((s.scopeMap.filter fun key _ => !State.below si.segments key.segments && key != si).toList.map
      (·.2)).filter (fun x => ((s.subtree le sj).filter (· != sj)).contains x.id) =
      (s.scopeMap.toList.map (·.2)).filter (fun x => ((s.subtree le sj).filter (· != sj)).contains x.id) := by
    rw [Std.ExtTreeMap.toList_filter]
    refine filter_pairs_disjoint _ (fun (key : ScopeOccurrenceId) (_ : ScopeOccurrence) => !State.below si.segments key.segments && key != si) (·.2) _
      fun p member h => ?_
    have found : s.scopeMap[p.1]? = some p.2 := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp member
    have keyed : p.2.id = p.1 := ready.scopes p.1 p.2 found
    have inJ : p.1 ∈ s.subtree le sj := by
      have := List.mem_filter.mp (List.contains_iff_mem.mp h); rw [← keyed]; exact this.1
    have notIn := notI p.1 inJ
    rw [mem_subtree_scopes ready.scopes] at notIn
    simp only [not_or, not_exists, not_and] at notIn
    have nb : State.below si.segments p.1.segments = false := Bool.eq_false_iff.mpr fun b =>
      notIn.2 p.2 (mem_scopeList.mpr ⟨p.1, found⟩) keyed b
    simp only [nb, Bool.not_false, Bool.true_and, bne_iff_ne, ne_eq]
    exact notIn.1
  have parked : (((s.slots.parkedMap.filter fun occurrence _ => !(s.subtree le si).contains occurrence.scope).toList.map
      fun x => ({ occurrence := x.fst, flow := x.snd } : Parked)).filter fun x => (s.subtree le sj).contains x.occurrence.scope) =
      ((s.slots.parkedMap.toList.map fun x => ({ occurrence := x.fst, flow := x.snd } : Parked)).filter
        fun x => (s.subtree le sj).contains x.occurrence.scope) := by
    rw [Std.ExtTreeMap.toList_filter]
    exact filter_pairs_disjoint _ (fun (occurrence : OccurrenceId) (_ : FlowId) => !(s.subtree le si).contains occurrence.scope) _ _
      fun p _ h => outJ _ h
  have held : (((s.slots.heldMap.filter fun _ held => !(s.subtree le si).contains held.scope).toList.map
      fun x => ({ occurrence := x.fst, scope := x.snd.scope } : Held)).filter fun x => (s.subtree le sj).contains x.scope) =
      ((s.slots.heldMap.toList.map fun x => ({ occurrence := x.fst, scope := x.snd.scope } : Held)).filter
        fun x => (s.subtree le sj).contains x.scope) := by
    rw [Std.ExtTreeMap.toList_filter]
    exact filter_pairs_disjoint _ (fun _ (held : HeldEntry) => !(s.subtree le si).contains held.scope) _ _ fun p _ h => outJ _ h
  rw [items, erased, scopes, parked, held]

theorem reach_issuing (t : State) (u : UnitKey) (T : List ScopeOccurrenceId) (x : ScopeOccurrenceId) :
    Reach ({ t with issuing := u } : State) T x = Reach t T x := rfl

theorem twice_reachIn (ready : RangeKeyed s) (indexed : TokensIndexedBy s.tokensIn s.queuedTokens) (apart : Apart si sj) :
    (twice (le := le) s ui si uj sj).reachIn = (twice (le := le) s uj sj ui si).reachIn := by
  have apart' : Apart sj si := ⟨apart.2, apart.1⟩
  unfold twice leaveAs
  rw [leave_reachIn (ready_second ready ui uj si), leave_reachIn (ready_second ready uj ui sj),
    subtree_second s ui uj apart, subtree_second s uj ui apart', reach_second ready indexed ui uj apart,
    reach_second ready indexed uj ui apart', scopeMap_second s ui uj apart (by rw [atOrBelow_def]; simp),
    scopeMap_second s uj ui apart' (by rw [atOrBelow_def]; simp)]
  simp only
  rw [leave_reachIn (ready_issuing ready ui), leave_reachIn (ready_issuing ready uj),
    subtree_issuing s ui si, subtree_issuing s uj sj]
  simp only [reach_issuing]
  generalize s.reachIn = I
  generalize Reach s (s.subtree le si) si = Ri
  generalize Reach s (s.subtree le sj) sj = Rj
  generalize (s.scopeMap[si]?).toList.flatMap ScopeOccurrence.elementReach = Pi
  generalize (s.scopeMap[sj]?).toList.flatMap ScopeOccurrence.elementReach = Pj
  rw [reachUnmark_append I Ri Pi, reachUnmark_append I Rj Pj, reachUnmark_append (reachUnmark I (Rj ++ Pj)) Ri Pi,
    reachUnmark_comm I (Ri ++ Pi), ← reachUnmark_append I Rj Pj, reachUnmark_comm (reachUnmark I Rj) (Ri ++ Pi) Pj]

/-! ### The reference index (`refs`): keys read up the scope key, which the other removal leaves -/

theorem atOrBelow_suffix (a b : ScopeOccurrenceId) : State.atOrBelow a b = true ↔ a.segments <:+ b.segments := by
  rw [atOrBelow_def, Bool.or_eq_true, beq_iff_eq, below_iff, List.suffix_iff_eq_drop]
  constructor
  · rintro (same | ⟨_, d⟩)
    · subst same; simp
    · exact d.symm
  · intro d
    by_cases len : a.segments.length < b.segments.length
    · exact .inr ⟨len, d.symm⟩
    · left
      have : b.segments.length - a.segments.length = 0 := by
        have := (List.suffix_iff_eq_drop.mpr d).length_le; omega
      rw [this, List.drop_zero] at d
      exact (ScopeOccurrenceId.ext d).symm

/-- A scope key the other removal's root is not at or above is one that removal leaves (`leaveScope_scopeMap`). -/
theorem scopeMap_kept (t : State) {si k : ScopeOccurrenceId} (out : State.atOrBelow si k = false) :
    (t.leaveScope le si).scopeMap[k]? = t.scopeMap[k]? := by
  rw [atOrBelow_def, Bool.or_eq_false_iff] at out
  have ne : si ≠ k := fun h => by subst h; simp at out
  have hc : compare si k ≠ .eq := fun h => ne (Std.LawfulEqCmp.compare_eq_iff_eq.mp h)
  rw [leaveScope_scopeMap, Std.ExtTreeMap.getElem?_erase, Std.ExtTreeMap.getElem?_filter']
  simp only [hc, ↓reduceIte]
  cases t.scopeMap[k]? <;> simp [Option.filter, out.2]

/-- The keys at or above a key within `sj` are not within `si`, the two apart. -/
theorem above_apart {si sj k x : ScopeOccurrenceId} (apart : Apart si sj) (hk : State.atOrBelow k x = true)
    (hx : State.atOrBelow sj x = true) : State.atOrBelow si k = false := by
  refine Bool.eq_false_iff.mpr fun hi => ?_
  rw [atOrBelow_suffix] at hk hx hi
  have six := hi.trans hk
  rcases Nat.le_total si.segments.length sj.segments.length with le | le
  · have := List.suffix_of_suffix_length_le six hx le
    have h := (atOrBelow_suffix si sj).mpr this; rw [apart.1] at h; cases h
  · have := List.suffix_of_suffix_length_le hx six le
    have h := (atOrBelow_suffix sj si).mpr this; rw [apart.2] at h; cases h

theorem atOrBelow_up {c p x : ScopeOccurrenceId} (up : c.parent? = some p) (hc : State.atOrBelow c x = true) :
    State.atOrBelow p x = true := by
  have pc : State.atOrBelow p c = true := atOrBelow_child up (by rw [atOrBelow_def]; simp)
  rw [atOrBelow_suffix] at pc hc ⊢
  exact pc.trans hc

theorem root_atOrBelow (x : ScopeOccurrenceId) : State.atOrBelow State.root x = true := by
  rw [atOrBelow_suffix]
  have : State.root.segments = [] := by unfold State.root; exact ScopeOccurrenceId.ofSegments_segments []
  rw [this]; exact List.nil_suffix

/-- **An instance root reads only the scope occurrences at or above its scope occurrence.** -/
theorem instanceRoot_frame {t1 t2 : State} {x : ScopeOccurrenceId}
    (same : ∀ k, State.atOrBelow k x = true → t1.scopeOf? k = t2.scopeOf? k) :
    t1.instanceRoot x = t2.instanceRoot x ∧ State.atOrBelow (t1.instanceRoot x) x = true := by
  obtain ⟨go1, start1, zero1, step1⟩ := instanceRoot_go t1
  obtain ⟨go2, start2, zero2, step2⟩ := instanceRoot_go t2
  rw [start1, start2]
  suffices walk : ∀ fuel c, State.atOrBelow c x = true → go1 fuel c = go2 fuel c ∧ State.atOrBelow (go1 fuel c) x = true from
    walk _ x (by rw [atOrBelow_def]; simp)
  intro fuel
  induction fuel with
  | zero => intro c _; rw [zero1, zero2]; exact ⟨rfl, root_atOrBelow x⟩
  | succ fuel ih =>
    intro c hc
    rw [step1, step2]
    have sc := same c hc
    have called : t1.calledRoot c = t2.calledRoot c := by unfold State.calledRoot; rw [sc]
    rw [called]
    split
    · exact ⟨rfl, hc⟩
    · rw [← sc]
      cases found : t1.scopeOf? c with
      | none => exact ⟨rfl, root_atOrBelow x⟩
      | some entry =>
        have idc : entry.id = c := by
          unfold State.scopeOf? at found
          obtain ⟨_, keep⟩ := Option.filter_eq_some_iff.mp found
          exact beq_iff_eq.mp keep
        simp only [Option.bind_some]
        cases up : entry.parent with
        | none => exact ⟨rfl, root_atOrBelow x⟩
        | some p =>
          have pu : c.parent? = some p := by rw [← idc]; exact up
          exact ih p (atOrBelow_up pu hc)

theorem instanceOf_frame {t1 t2 : State} {x : ScopeOccurrenceId} (id : t1.instanceId = t2.instanceId)
    (same : ∀ k, State.atOrBelow k x = true → t1.scopeOf? k = t2.scopeOf? k) : t1.instanceOf x = t2.instanceOf x := by
  obtain ⟨root, above⟩ := instanceRoot_frame same
  unfold State.instanceOf
  rw [root, ← same _ (root ▸ above), id]

/-- The second removal reads every key of an occurrence within its own subtree as the pre-state does. -/
theorem keyOf_second (s : State) (ui : UnitKey) (apart : Apart si sj) {o : Occurrence} (hx : State.atOrBelow sj o.scope = true) :
    (({ s with issuing := ui } : State).leaveScope le si).keyOf o = s.keyOf o := by
  unfold State.keyOf
  congr 1
  refine instanceOf_frame rfl fun k hk => ?_
  unfold State.scopeOf?
  rw [scopeMap_kept _ (above_apart apart hk hx)]

/-- The occurrences clearing the subtree `T` removes, in the order it removes them (`clearedOccurrences_eq`). -/
def ClearedList (t : State) (T : List ScopeOccurrenceId) : List Occurrence :=
  T.reverse.flatMap fun current =>
    (t.occurrences.filter fun o => o.scope == current && !([] : List OccurrenceId).contains o.id).mergeSort
      fun a b => le a.position b.position

theorem leave_refs {t : State} (ready : RangeKeyed t) (scope : ScopeOccurrenceId) :
    (t.leaveScope le scope).refs = (ClearedList (le := le) t (t.subtree le scope)).foldl
      (fun refs o => t.refsErase refs o.id) t.refs := by
  rw [(leaveScope_eq t scope).1]
  obtain ⟨_, made⟩ := clearInside_eq_of (le := le) ready scope []
  rw [made]
  show (t.clearedOccurrences le scope []).foldl (fun refs o => t.refsErase refs o.id) t.refs = _
  rw [clearedOccurrences_eq ready]
  rfl

/-- A key is gone from the index after erasing the keys of `l`'s occurrences exactly when one of them holds it. -/
theorem refsErase_foldl_get (t : State) : ∀ (l : List Occurrence) (r : RefIndex) (k : OccurrenceKey),
    (l.foldl (fun refs o => t.refsErase refs o.id) r)[k]? =
      if (∃ o ∈ l, ∃ o', t.occurrenceMap[o.id]? = some o' ∧ t.keyOf o' = k) then none else r[k]?
  | [], r, k => by simp
  | o :: rest, r, k => by
    rw [List.foldl_cons, refsErase_foldl_get t rest]
    unfold State.refsErase
    cases found : t.occurrenceMap[o.id]? with
    | none =>
      simp only [List.mem_cons, exists_eq_or_imp, found, reduceCtorEq, false_and, exists_false, false_or]
    | some o' =>
      simp only [List.mem_cons, exists_eq_or_imp, found, Option.some.injEq, exists_eq_left']
      rw [Std.ExtTreeMap.getElem?_erase]
      by_cases h : t.keyOf o' = k
      · subst h; simp
      · have hc : ¬ compare (t.keyOf o') k = .eq := fun e => h (Std.LawfulEqCmp.compare_eq_iff_eq.mp e)
        simp [h, hc]

theorem mem_clearedList (t : State) (T : List ScopeOccurrenceId) (o : Occurrence) :
    o ∈ ClearedList (le := le) t T ↔ o ∈ t.occurrences ∧ o.scope ∈ T := by
  unfold ClearedList
  simp only [List.mem_flatMap, List.mem_reverse, List.mem_mergeSort, List.mem_filter, beq_iff_eq,
    List.contains_nil, Bool.not_false, Bool.and_true]
  constructor
  · rintro ⟨current, member, present, same⟩; exact ⟨present, same ▸ member⟩
  · rintro ⟨present, member⟩; exact ⟨o.scope, member, present, rfl⟩

/-- Which keys clearing `T` erases, read through the occurrences' own keys. -/
theorem erased_iff {t : State} (keyed : OccurrencesKeyed t.occurrenceMap) (T : List ScopeOccurrenceId) (k : OccurrenceKey) :
    (∃ o ∈ ClearedList (le := le) t T, ∃ o', t.occurrenceMap[o.id]? = some o' ∧ t.keyOf o' = k) ↔
      ∃ o ∈ occurrenceList t.occurrenceMap, o.scope ∈ T ∧ t.keyOf o = k := by
  simp only [mem_clearedList, State.occurrences]
  constructor
  · rintro ⟨o, ⟨present, member⟩, o', found, key⟩
    have : o' = o := by
      have := (mem_occurrenceList_keyed keyed).mp present; rw [this] at found; exact (Option.some.inj found).symm
    subst this; exact ⟨o', present, member, key⟩
  · rintro ⟨o, present, member, key⟩
    exact ⟨o, ⟨present, member⟩, o, (mem_occurrenceList_keyed keyed).mp present, key⟩

theorem erased_second (ready : RangeKeyed s) (ui : UnitKey) (apart : Apart si sj) (k : OccurrenceKey) :
    (∃ o ∈ occurrenceList (({ s with issuing := ui } : State).leaveScope le si).occurrenceMap, o.scope ∈ s.subtree le sj ∧
      (({ s with issuing := ui } : State).leaveScope le si).keyOf o = k) ↔
      ∃ o ∈ occurrenceList s.occurrenceMap, o.scope ∈ s.subtree le sj ∧ s.keyOf o = k := by
  simp only [mem_occurrenceList]
  rw [leave_occurrenceMap (ready_issuing ready ui), subtree_issuing]
  simp only [Std.ExtTreeMap.getElem?_filter']
  constructor
  · rintro ⟨o, ⟨id, found⟩, member, key⟩
    rw [keyOf_second s ui apart (subtree_atOrBelow member)] at key
    obtain ⟨found, _⟩ := Option.filter_eq_some_iff.mp found
    exact ⟨o, ⟨id, found⟩, member, key⟩
  · rintro ⟨o, ⟨id, found⟩, member, key⟩
    refine ⟨o, ⟨id, Option.filter_eq_some_iff.mpr ⟨found, ?_⟩⟩, member, ?_⟩
    · have : ¬ o.scope ∈ s.subtree le si := fun hi => subtree_disjoint s apart hi member
      simpa using this
    · rw [keyOf_second s ui apart (subtree_atOrBelow member)]; exact key

theorem erased_wrapped (ready : RangeKeyed s) (ui uj : UnitKey) (apart : Apart si sj) (k : OccurrenceKey) :
    (∃ o ∈ occurrenceList ({ (({ s with issuing := ui } : State).leaveScope le si) with issuing := uj } : State).occurrenceMap,
      o.scope ∈ s.subtree le sj ∧
        ({ (({ s with issuing := ui } : State).leaveScope le si) with issuing := uj } : State).keyOf o = k) ↔
      ∃ o ∈ occurrenceList s.occurrenceMap, o.scope ∈ s.subtree le sj ∧ s.keyOf o = k := by
  have h := erased_second (le := le) ready ui apart k
  have key : ∀ o, ({ (({ s with issuing := ui } : State).leaveScope le si) with issuing := uj } : State).keyOf o =
      (({ s with issuing := ui } : State).leaveScope le si).keyOf o := fun o => by
    unfold State.keyOf; congr 1; exact instanceOf_frame rfl fun _ _ => rfl
  simp only [key]
  exact h

theorem keyOf_issuing (t : State) (u : UnitKey) (o : Occurrence) : ({ t with issuing := u } : State).keyOf o = t.keyOf o := by
  unfold State.keyOf; congr 1; exact instanceOf_frame rfl fun _ _ => rfl

theorem cleared_issuing (t : State) (u : UnitKey) (T : List ScopeOccurrenceId) :
    ClearedList (le := le) ({ t with issuing := u } : State) T = ClearedList (le := le) t T := rfl

theorem erased_issuing (u : UnitKey) (T : List ScopeOccurrenceId) (k : OccurrenceKey) :
    (∃ o ∈ occurrenceList ({ s with issuing := u } : State).occurrenceMap, o.scope ∈ T ∧
      ({ s with issuing := u } : State).keyOf o = k) ↔ ∃ o ∈ occurrenceList s.occurrenceMap, o.scope ∈ T ∧ s.keyOf o = k := by
  have key : ∀ o, ({ s with issuing := u } : State).keyOf o = s.keyOf o := fun o => by
    unfold State.keyOf; congr 1; exact instanceOf_frame rfl fun _ _ => rfl
  simp only [key]

theorem twice_refs (ready : RangeKeyed s) (apart : Apart si sj) :
    (twice (le := le) s ui si uj sj).refs = (twice (le := le) s uj sj ui si).refs := by
  have apart' : Apart sj si := ⟨apart.2, apart.1⟩
  unfold twice leaveAs
  apply Std.ExtTreeMap.ext_getElem?; intro k
  rw [leave_refs (ready_second ready ui uj si), leave_refs (ready_second ready uj ui sj),
    refsErase_foldl_get, refsErase_foldl_get]
  simp only [erased_iff (le := le) (ready_second (le := le) ready ui uj si).occurrences,
    erased_iff (le := le) (ready_second (le := le) ready uj ui sj).occurrences,
    subtree_second s ui uj apart, subtree_second s uj ui apart',
    erased_wrapped ready ui uj apart k, erased_wrapped ready uj ui apart' k]
  rw [leave_refs (ready_issuing ready ui), leave_refs (ready_issuing ready uj),
    subtree_issuing s ui si, subtree_issuing s uj sj, refsErase_foldl_get, refsErase_foldl_get]
  simp only [keyOf_issuing, cleared_issuing, erased_iff (le := le) ready.occurrences]
  by_cases a : ∃ o ∈ occurrenceList s.occurrenceMap, o.scope ∈ s.subtree le si ∧ s.keyOf o = k <;>
    by_cases b : ∃ o ∈ occurrenceList s.occurrenceMap, o.scope ∈ s.subtree le sj ∧ s.keyOf o = k <;>
    simp only [a, b, ↓reduceIte]

/-! ### The feature slots (`slots`) -/

theorem leave_instances {t : State} (ready : RangeKeyed t) (scope : ScopeOccurrenceId) :
    (t.leaveScope le scope).slots.instances =
      (t.slots.instances.filter fun root _ => !((t.subtree le scope).filter (· != scope)).contains root).erase scope := by
  rw [(leaveScope_eq t scope).1]
  obtain ⟨_, made⟩ := clearInside_eq_of (le := le) ready scope []
  rw [made]

theorem leave_parkedIndex {t : State} (ready : RangeKeyed t) (scope : ScopeOccurrenceId) :
    (t.leaveScope le scope).slots.parkedIndex = t.slots.parkedIndex.filter fun place _ => !(t.subtree le scope).contains place.scope := by
  rw [(leaveScope_eq t scope).1]
  obtain ⟨_, made⟩ := clearInside_eq_of (le := le) ready scope []
  rw [made]

theorem leave_touchedBodies {t : State} (ready : RangeKeyed t) (scope : ScopeOccurrenceId) :
    (t.leaveScope le scope).slots.touchedBodies = t.slots.touchedBodies := by
  rw [(leaveScope_eq t scope).1]
  obtain ⟨_, made⟩ := clearInside_eq_of (le := le) ready scope []
  rw [made]

theorem leave_parkedBy {t : State} (ready : RangeKeyed t) (scope : ScopeOccurrenceId) :
    (t.leaveScope le scope).slots.parkedBy = parkedReport t.slots.parkedBy t.issuing
      ((parkedList t.slots.parkedMap).filter fun p => (t.subtree le scope).contains p.occurrence.scope) := by
  rw [(leaveScope_eq t scope).1]
  obtain ⟨_, made⟩ := clearInside_eq_of (le := le) ready scope []
  rw [made]
  simp only []
  rw [parkedWithin_eq, List.filter_filter]
  congr 1
  apply List.filter_congr
  intro p _
  by_cases h : (t.subtree le scope).contains p.occurrence.scope = true
  · rw [h, subtree_atOrBelow (List.contains_iff_mem.mp h)]; rfl
  · rw [Bool.eq_false_iff.mpr h, Bool.false_and]

theorem twice_instances (ready : RangeKeyed s) (apart : Apart si sj) :
    (twice (le := le) s ui si uj sj).slots.instances = (twice (le := le) s uj sj ui si).slots.instances := by
  have apart' : Apart sj si := ⟨apart.2, apart.1⟩
  unfold twice leaveAs
  rw [leave_instances (ready_second ready ui uj si), leave_instances (ready_second ready uj ui sj),
    subtree_second s ui uj apart, subtree_second s uj ui apart']
  simp only
  rw [leave_instances (ready_issuing ready ui), leave_instances (ready_issuing ready uj),
    subtree_issuing s ui si, subtree_issuing s uj sj]
  exact cut_comm s.slots.instances s apart

theorem twice_parkedIndex (ready : RangeKeyed s) (apart : Apart si sj) :
    (twice (le := le) s ui si uj sj).slots.parkedIndex = (twice (le := le) s uj sj ui si).slots.parkedIndex := by
  have apart' : Apart sj si := ⟨apart.2, apart.1⟩
  unfold twice leaveAs
  rw [leave_parkedIndex (ready_second ready ui uj si), leave_parkedIndex (ready_second ready uj ui sj),
    subtree_second s ui uj apart, subtree_second s uj ui apart']
  simp only
  rw [leave_parkedIndex (ready_issuing ready ui), leave_parkedIndex (ready_issuing ready uj),
    subtree_issuing s ui si, subtree_issuing s uj sj]
  exact filter_comm _ _ _

theorem twice_parkedMap (ready : RangeKeyed s) (apart : Apart si sj) :
    (twice (le := le) s ui si uj sj).slots.parkedMap = (twice (le := le) s uj sj ui si).slots.parkedMap := by
  have apart' : Apart sj si := ⟨apart.2, apart.1⟩
  unfold twice leaveAs
  rw [leave_parkedMap (ready_second ready ui uj si), leave_parkedMap (ready_second ready uj ui sj),
    subtree_second s ui uj apart, subtree_second s uj ui apart']
  simp only
  rw [leave_parkedMap (ready_issuing ready ui), leave_parkedMap (ready_issuing ready uj),
    subtree_issuing s ui si, subtree_issuing s uj sj]
  exact filter_comm _ _ _

theorem twice_heldMap (ready : RangeKeyed s) (apart : Apart si sj) :
    (twice (le := le) s ui si uj sj).slots.heldMap = (twice (le := le) s uj sj ui si).slots.heldMap := by
  have apart' : Apart sj si := ⟨apart.2, apart.1⟩
  unfold twice leaveAs
  rw [leave_heldMap (ready_second ready ui uj si), leave_heldMap (ready_second ready uj ui sj),
    subtree_second s ui uj apart, subtree_second s uj ui apart']
  simp only
  rw [leave_heldMap (ready_issuing ready ui), leave_heldMap (ready_issuing ready uj),
    subtree_issuing s ui si, subtree_issuing s uj sj]
  exact filter_comm _ _ _

theorem twice_touchedBodies (ready : RangeKeyed s) :
    (twice (le := le) s ui si uj sj).slots.touchedBodies = (twice (le := le) s uj sj ui si).slots.touchedBodies := by
  unfold twice leaveAs
  rw [leave_touchedBodies (ready_second ready ui uj si), leave_touchedBodies (ready_second ready uj ui sj)]
  simp only
  rw [leave_touchedBodies (ready_issuing ready ui), leave_touchedBodies (ready_issuing ready uj)]

/-- Two parked reports under **distinct** issuers commute; under one issuer the later one's arrivals come first, so they
do not (`parkedReport` prepends). -/
theorem parkedReport_comm (r : ParkedReports) {u v : UnitKey} (ne : u ≠ v) (a b : List Parked) :
    parkedReport (parkedReport r u a) v b = parkedReport (parkedReport r v b) u a := by
  unfold parkedReport
  have other : ∀ (x y : UnitKey) (l : List Parked), x ≠ y →
      (if l.isEmpty then r else r.insert x (l ++ r.getD x [])).getD y [] = r.getD y [] := fun x y l xy => by
    split
    · rfl
    · have hc : ¬ compare x y = .eq := fun h => xy (Std.LawfulEqCmp.compare_eq_iff_eq.mp h)
      rw [Std.ExtTreeMap.getD_insert]; simp [hc]
  rw [other u v a ne, other v u b (Ne.symm ne)]
  by_cases ea : a.isEmpty <;> by_cases eb : b.isEmpty <;> simp only [ea, eb, Bool.false_eq_true, ↓reduceIte]
  apply Std.ExtTreeMap.ext_getElem?; intro k
  simp only [Std.ExtTreeMap.getElem?_insert]
  by_cases hu : u = k <;> by_cases hv : v = k
  · exact absurd (hu.trans hv.symm) ne
  · have hc : ¬ compare v k = .eq := fun h => hv (Std.LawfulEqCmp.compare_eq_iff_eq.mp h)
    have hc' : compare u k = .eq := Std.LawfulEqCmp.compare_eq_iff_eq.mpr hu
    simp [hc, hc']
  · have hc : ¬ compare u k = .eq := fun h => hu (Std.LawfulEqCmp.compare_eq_iff_eq.mp h)
    have hc' : compare v k = .eq := Std.LawfulEqCmp.compare_eq_iff_eq.mpr hv
    simp [hc, hc']
  · have hc : ¬ compare u k = .eq := fun h => hu (Std.LawfulEqCmp.compare_eq_iff_eq.mp h)
    have hc' : ¬ compare v k = .eq := fun h => hv (Std.LawfulEqCmp.compare_eq_iff_eq.mp h)
    simp [hc, hc']

theorem parked_second (ready : RangeKeyed s) (ui : UnitKey) (apart : Apart si sj) :
    (parkedList (({ s with issuing := ui } : State).leaveScope le si).slots.parkedMap).filter
        (fun p => (s.subtree le sj).contains p.occurrence.scope) =
      (parkedList s.slots.parkedMap).filter fun p => (s.subtree le sj).contains p.occurrence.scope := by
  rw [leave_parkedMap (ready_issuing ready ui)]
  simp only [parkedList, subtree_issuing]
  rw [Std.ExtTreeMap.toList_filter]
  exact filter_pairs_disjoint _ (fun (occurrence : OccurrenceId) (_ : FlowId) => !(s.subtree le si).contains occurrence.scope)
    (fun x => ({ occurrence := x.fst, flow := x.snd } : Parked)) (fun p => (s.subtree le sj).contains p.occurrence.scope)
    fun p _ h => by
      have : ¬ p.1.scope ∈ s.subtree le si := fun hi => subtree_disjoint s apart hi (List.contains_iff_mem.mp h)
      simpa using this

theorem twice_parkedBy (ready : RangeKeyed s) (apart : Apart si sj) (ne : ui ≠ uj) :
    (twice (le := le) s ui si uj sj).slots.parkedBy = (twice (le := le) s uj sj ui si).slots.parkedBy := by
  have apart' : Apart sj si := ⟨apart.2, apart.1⟩
  unfold twice leaveAs
  rw [leave_parkedBy (ready_second ready ui uj si), leave_parkedBy (ready_second ready uj ui sj),
    subtree_second s ui uj apart, subtree_second s uj ui apart']
  simp only
  rw [parked_second ready ui apart, parked_second ready uj apart']
  rw [leave_parkedBy (ready_issuing ready ui), leave_parkedBy (ready_issuing ready uj),
    subtree_issuing s ui si, subtree_issuing s uj sj]
  exact parkedReport_comm _ ne _ _

theorem runs_congr {t1 t2 : State} (scopes : t1.scopeMap = t2.scopeMap)
    (runs : t1.slots.multiInstanceMap = t2.slots.multiInstanceMap) (x : ScopeOccurrenceId) :
    (t1.leaveScope le x).slots.multiInstanceMap = (t2.leaveScope le x).slots.multiInstanceMap := by
  rw [leaveScope_runs, leaveScope_runs, runs, subtree_congr (s := t2) (t := t1) scopes le x]
  have owner : (fun body => (t1.scopeOf? body).bind (·.occurrence)) = fun body => (t2.scopeOf? body).bind (·.occurrence) :=
    funext fun body => by rw [scopeOf?_def, scopeOf?_def, scopes]
  rw [owner]

theorem twice_multiInstanceMap (apart : Apart si sj) :
    (twice (le := le) s ui si uj sj).slots.multiInstanceMap = (twice (le := le) s uj sj ui si).slots.multiInstanceMap := by
  unfold twice leaveAs
  have scopesI : (({ (({ s with issuing := ui } : State).leaveScope le si) with issuing := uj } : State)).scopeMap =
      (s.leaveScope le si).scopeMap := by rw [leaveScope_scopeMap (s := ({ s with issuing := ui } : State)), leaveScope_scopeMap]
  have scopesJ : (({ (({ s with issuing := uj } : State).leaveScope le sj) with issuing := ui } : State)).scopeMap =
      (s.leaveScope le sj).scopeMap := by rw [leaveScope_scopeMap (s := ({ s with issuing := uj } : State)), leaveScope_scopeMap]
  have runsI : (({ (({ s with issuing := ui } : State).leaveScope le si) with issuing := uj } : State)).slots.multiInstanceMap =
      (s.leaveScope le si).slots.multiInstanceMap :=
    runs_congr (t1 := ({ s with issuing := ui } : State)) (t2 := s) rfl rfl si
  have runsJ : (({ (({ s with issuing := uj } : State).leaveScope le sj) with issuing := ui } : State)).slots.multiInstanceMap =
      (s.leaveScope le sj).slots.multiInstanceMap :=
    runs_congr (t1 := ({ s with issuing := uj } : State)) (t2 := s) rfl rfl sj
  rw [runs_congr scopesI runsI sj, runs_congr scopesJ runsJ si]
  exact runs_comm s apart

/-! ### Compensation runs: two removals of distinct runs commute -/

theorem erase_twice {κ ν : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ] (m : Std.ExtTreeMap κ ν compare) (k : κ) :
    (m.erase k).erase k = m.erase k := by
  apply Std.ExtTreeMap.ext_getElem?; intro x
  simp only [Std.ExtTreeMap.getElem?_erase]
  split <;> rfl

theorem erase_swap {κ ν : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ] (m : Std.ExtTreeMap κ ν compare) (a b : κ) :
    (m.erase a).erase b = (m.erase b).erase a := by
  apply Std.ExtTreeMap.ext_getElem?; intro x
  simp only [Std.ExtTreeMap.getElem?_erase]
  split <;> split <;> rfl

theorem holdersUnmark_get (key : RunKey) : ∀ (contexts : List ScopeOccurrenceId) (h : Holders) (c : ScopeOccurrenceId),
    (holdersUnmark h key contexts)[c]? = if c ∈ contexts then
      (if ((h.getD c ∅).erase key).isEmpty then none else some ((h.getD c ∅).erase key)) else h[c]?
  | [], h, c => by simp [holdersUnmark]
  | x :: rest, h, c => by
    have step : holdersUnmark h key (x :: rest) = holdersUnmark
        (if ((h.getD x ∅).erase key).isEmpty then h.erase x else h.insert x ((h.getD x ∅).erase key)) key rest := rfl
    rw [step, holdersUnmark_get key rest]
    by_cases hx : x = c
    · subst hx
      have getD_after : (if ((h.getD x ∅).erase key).isEmpty then h.erase x else h.insert x ((h.getD x ∅).erase key)).getD x ∅ =
          (h.getD x ∅).erase key := by
        by_cases e : ((h.getD x ∅).erase key).isEmpty
        · simp only [e, ↓reduceIte, Std.ExtTreeMap.getD_erase_self]
          exact (Std.ExtTreeMap.isEmpty_iff.mp e).symm
        · simp only [e, Bool.false_eq_true, ↓reduceIte, Std.ExtTreeMap.getD_insert_self]
      rw [getD_after, erase_twice]
      by_cases e : ((h.getD x ∅).erase key).isEmpty <;> by_cases m : x ∈ rest <;> simp [e, m]
    · have hc : ¬ compare x c = .eq := fun e => hx (Std.LawfulEqCmp.compare_eq_iff_eq.mp e)
      have get_after : (if ((h.getD x ∅).erase key).isEmpty then h.erase x else h.insert x ((h.getD x ∅).erase key))[c]? =
          h[c]? := by
        by_cases e : ((h.getD x ∅).erase key).isEmpty
        · simp [e, Std.ExtTreeMap.getElem?_erase, hc]
        · simp [e, Std.ExtTreeMap.getElem?_insert, hc]
      have getD_after : (if ((h.getD x ∅).erase key).isEmpty then h.erase x else h.insert x ((h.getD x ∅).erase key)).getD c ∅ =
          h.getD c ∅ := by
        rw [Std.ExtTreeMap.getD_eq_getD_getElem?, get_after, ← Std.ExtTreeMap.getD_eq_getD_getElem?]
      rw [get_after, getD_after]
      have mem : c ∈ x :: rest ↔ c ∈ rest := by simp [Ne.symm hx]
      simp only [mem]

/-- Two holder unmarkings of **distinct** runs commute. -/
theorem holdersUnmark_comm (h : Holders) {k1 k2 : RunKey} (L1 L2 : List ScopeOccurrenceId) :
    holdersUnmark (holdersUnmark h k1 L1) k2 L2 = holdersUnmark (holdersUnmark h k2 L2) k1 L1 := by
  apply Std.ExtTreeMap.ext_getElem?; intro c
  have getD1 : ∀ (k : RunKey) (L : List ScopeOccurrenceId) (g : Holders),
      (holdersUnmark g k L).getD c ∅ = if c ∈ L then (g.getD c ∅).erase k else g.getD c ∅ := fun k L g => by
    rw [Std.ExtTreeMap.getD_eq_getD_getElem?, holdersUnmark_get]
    by_cases m : c ∈ L
    · by_cases e : ((g.getD c ∅).erase k).isEmpty
      · simp only [m, e, ↓reduceIte, Option.getD_none]; exact (Std.ExtTreeMap.isEmpty_iff.mp e).symm
      · simp [m, e]
    · simp [m, Std.ExtTreeMap.getD_eq_getD_getElem?]
  have ee : ∀ (S : Std.ExtTreeMap RunKey Unit compare), (S.erase k1).erase k2 = (S.erase k2).erase k1 := fun S => by
    apply Std.ExtTreeMap.ext_getElem?; intro k
    simp only [Std.ExtTreeMap.getElem?_erase]
    split <;> split <;> rfl
  simp only [holdersUnmark_get, getD1]
  by_cases m1 : c ∈ L1 <;> by_cases m2 : c ∈ L2 <;> simp only [m1, m2, ↓reduceIte, ee]

attribute [ext] Compensations

/-- **Two removals of distinct compensation runs commute.** -/
theorem removeRun_comm (c : Compensations) {k1 k2 : RunKey} (ne : k1 ≠ k2) :
    (c.removeRun k1).removeRun k2 = (c.removeRun k2).removeRun k1 := by
  have get21 : (c.runMap.erase k1)[k2]? = c.runMap[k2]? := by
    have hc : ¬ compare k1 k2 = .eq := fun e => ne (Std.LawfulEqCmp.compare_eq_iff_eq.mp e)
    rw [Std.ExtTreeMap.getElem?_erase]; simp [hc]
  have get12 : (c.runMap.erase k2)[k1]? = c.runMap[k1]? := by
    have hc : ¬ compare k2 k1 = .eq := fun e => ne (Std.LawfulEqCmp.compare_eq_iff_eq.mp e).symm
    rw [Std.ExtTreeMap.getElem?_erase]; simp [hc]
  simp only [removeRun_def, get21, get12]
  ext1
  · rfl
  · exact erase_swap _ _ _
  · exact holdersUnmark_comm _ _ _
  · exact reachUnmark_comm _ _ _
  · exact countUnmark_comm _ _ _
  all_goals rfl

/-- The runs of one scope occurrence, removed as its key range reads them (`Compensations.dropScopes`' step). -/
def removeScope (c : Compensations) (x : ScopeOccurrenceId) : Compensations :=
  (rangeKeys c.runMap (RunKey.scopeAnchor x) (·.scope == x)).foldl Compensations.removeRun c

theorem dropScopes_cons (c : Compensations) (x : ScopeOccurrenceId) (rest : List ScopeOccurrenceId) :
    c.dropScopes (x :: rest) = (removeScope c x).dropScopes rest := by
  simp only [Compensations.dropScopes, removeScope, List.foldl_cons]

theorem rangeKeys_filter_out (m : RunMap) (x : ScopeOccurrenceId) (p : RunKey → Bool) (keeps : ∀ k : RunKey, k.scope = x → p k = true) :
    rangeKeys (m.filter fun k _ => p k) (RunKey.scopeAnchor x) (·.scope == x) = rangeKeys m (RunKey.scopeAnchor x) (·.scope == x) := by
  rw [Range.rangeKeys_eq_filter _ (runAt_interval x), Range.rangeKeys_eq_filter _ (runAt_interval x),
    Std.ExtTreeMap.toList_filter]
  induction m.toList with
  | nil => rfl
  | cons e rest ih =>
    by_cases h : e.1.scope = x
    · simp [h, keeps e.1 h, ih]
    · by_cases hp : p e.1 = true <;> simp [h, hp, ih]

theorem erase_eq_filter (m : RunMap) (k : RunKey) : m.erase k = m.filter fun key _ => key != k := by
  apply Std.ExtTreeMap.ext_getElem?; intro x
  simp only [Std.ExtTreeMap.getElem?_erase, Std.ExtTreeMap.getElem?_filter']
  by_cases h : k = x
  · subst h; simp
  · have hc : ¬ compare k x = .eq := fun e => h (Std.LawfulEqCmp.compare_eq_iff_eq.mp e)
    cases m[x]? <;> simp [hc, Option.filter, Ne.symm h]

theorem foldl_removeRun_comm (k : RunKey) : ∀ (L : List RunKey) (c : Compensations), k ∉ L →
    (L.foldl Compensations.removeRun c).removeRun k = L.foldl Compensations.removeRun (c.removeRun k)
  | [], _, _ => rfl
  | x :: rest, c, out => by
    simp only [List.foldl_cons]
    rw [foldl_removeRun_comm k rest _ fun m => out (List.mem_cons_of_mem _ m),
      removeRun_comm c (k1 := x) (k2 := k) fun e => out (by rw [← e]; exact List.mem_cons_self ..)]

theorem mem_rangeKeys_scope {m : RunMap} {x : ScopeOccurrenceId} {k : RunKey}
    (member : k ∈ rangeKeys m (RunKey.scopeAnchor x) (·.scope == x)) : k.scope = x := by
  rw [Range.rangeKeys_eq_filter _ (runAt_interval x)] at member
  exact beq_iff_eq.mp (List.mem_filter.mp member).2

theorem removeRun_removeScope (c : Compensations) {k : RunKey} {x : ScopeOccurrenceId} (ne : k.scope ≠ x) :
    (removeScope c x).removeRun k = removeScope (c.removeRun k) x := by
  unfold removeScope
  rw [foldl_removeRun_comm k _ c fun m => ne (mem_rangeKeys_scope m)]
  congr 1
  rw [removeRun_def]
  simp only []
  rw [erase_eq_filter]
  exact (rangeKeys_filter_out _ x _ fun k' same => by
    have : k' ≠ k := fun e => ne (e ▸ same)
    simpa using this).symm

theorem removeRun_dropScopes (k : RunKey) : ∀ (T : List ScopeOccurrenceId) (c : Compensations), k.scope ∉ T →
    (c.dropScopes T).removeRun k = (c.removeRun k).dropScopes T
  | [], _, _ => rfl
  | x :: rest, c, out => by
    rw [dropScopes_cons, dropScopes_cons, removeRun_dropScopes k rest _ fun m => out (List.mem_cons_of_mem _ m),
      removeRun_removeScope c fun e => out (e ▸ List.mem_cons_self ..)]

theorem foldl_dropScopes (T : List ScopeOccurrenceId) : ∀ (L : List RunKey) (c : Compensations), (∀ k ∈ L, k.scope ∉ T) →
    L.foldl Compensations.removeRun (c.dropScopes T) = (L.foldl Compensations.removeRun c).dropScopes T
  | [], _, _ => rfl
  | k :: rest, c, out => by
    simp only [List.foldl_cons]
    rw [removeRun_dropScopes k T c (out k (List.mem_cons_self ..)),
      foldl_dropScopes T rest _ fun k' m => out k' (List.mem_cons_of_mem _ m)]

theorem removeScope_dropScopes (c : Compensations) {T : List ScopeOccurrenceId} {y : ScopeOccurrenceId} (out : y ∉ T) :
    removeScope (c.dropScopes T) y = (removeScope c y).dropScopes T := by
  unfold removeScope
  rw [dropScopes_runMap, rangeKeys_filter_out _ y _ fun k same => by simp [same, out]]
  exact foldl_dropScopes T _ c fun k m => by rw [mem_rangeKeys_scope m]; exact out

/-- **Removing the runs of two disjoint sets of scope occurrences commutes.** -/
theorem dropScopes_comm (T1 : List ScopeOccurrenceId) : ∀ (T2 : List ScopeOccurrenceId) (c : Compensations),
    (∀ y ∈ T2, y ∉ T1) → (c.dropScopes T1).dropScopes T2 = (c.dropScopes T2).dropScopes T1
  | [], _, _ => rfl
  | y :: rest, c, apart => by
    rw [dropScopes_cons, dropScopes_cons, removeScope_dropScopes c (apart y (List.mem_cons_self ..)),
      dropScopes_comm T1 rest _ fun y' m => apart y' (List.mem_cons_of_mem _ m)]

/-! ### The retained records and their index (`retained`, `retainedIn`) -/

/-- Whether the record `before` keeps at `key` lies in `x`. -/
def Touch (before : Records Compensable) (x : ScopeOccurrenceId) (key : Issue) : Bool := (before[key]?).any (·.scope == x)

theorem any_false_filter {α : Type} {p : α → Bool} {l : List α} (h : l.any p = false) : l.filter p = [] := by
  rw [List.filter_eq_nil_iff]; intro a m pa; have := List.any_eq_false.mp h a m; simp_all

theorem unmarkFold_get (before : Records Compensable) : ∀ (keys : List Issue) (idx : RetainedIndex) (x : ScopeOccurrenceId),
    (keys.foldl (fun index key => (before[key]?).elim index (retainedUnmark index key)) idx)[x]? =
      if keys.any (Touch before x) then
        (if ((keys.filter (Touch before x)).foldl (·.erase ·) (idx.getD x ∅)).isEmpty then none
         else some ((keys.filter (Touch before x)).foldl (·.erase ·) (idx.getD x ∅)))
      else idx[x]?
  | [], idx, x => by simp
  | key :: rest, idx, x => by
    rw [List.foldl_cons]
    cases found : before[key]? with
    | none =>
      have t : Touch before x key = false := by simp [Touch, found]
      simp only [Option.elim_none, List.any_cons, t, Bool.false_or, List.filter_cons, Bool.false_eq_true, ↓reduceIte]
      exact unmarkFold_get before rest idx x
    | some r =>
      simp only [Option.elim_some]
      rw [unmarkFold_get before rest]
      unfold retainedUnmark
      simp only []
      by_cases hx : r.scope = x
      · subst hx
        have t : Touch before r.scope key = true := by simp [Touch, found]
        have getD_after : (if ((idx.getD r.scope ∅).erase key).isEmpty then idx.erase r.scope
            else idx.insert r.scope ((idx.getD r.scope ∅).erase key)).getD r.scope ∅ = (idx.getD r.scope ∅).erase key := by
          by_cases e : ((idx.getD r.scope ∅).erase key).isEmpty
          · simp only [e, ↓reduceIte, Std.ExtTreeMap.getD_erase_self]
            exact (Std.ExtTreeMap.isEmpty_iff.mp e).symm
          · simp only [e, Bool.false_eq_true, ↓reduceIte, Std.ExtTreeMap.getD_insert_self]
        rw [getD_after]
        simp only [List.any_cons, t, Bool.true_or, ↓reduceIte, List.filter_cons, List.foldl_cons]
        by_cases more : rest.any (Touch before r.scope) = true
        · simp only [more, ↓reduceIte]
        · have none_left := any_false_filter (Bool.eq_false_iff.mpr more)
          simp only [Bool.eq_false_iff.mpr more, Bool.false_eq_true, ↓reduceIte, none_left, List.foldl_nil]
          by_cases e : ((idx.getD r.scope ∅).erase key).isEmpty
          · simp [e]
          · simp [e]
      · have t : Touch before x key = false := by simp [Touch, found, hx]
        have hc : ¬ compare r.scope x = .eq := fun e => hx (Std.LawfulEqCmp.compare_eq_iff_eq.mp e)
        have get_after : (if ((idx.getD r.scope ∅).erase key).isEmpty then idx.erase r.scope
            else idx.insert r.scope ((idx.getD r.scope ∅).erase key))[x]? = idx[x]? := by
          by_cases e : ((idx.getD r.scope ∅).erase key).isEmpty
          · simp [e, Std.ExtTreeMap.getElem?_erase, hc]
          · simp [e, Std.ExtTreeMap.getElem?_insert, hc]
        have getD_after : (if ((idx.getD r.scope ∅).erase key).isEmpty then idx.erase r.scope
            else idx.insert r.scope ((idx.getD r.scope ∅).erase key)).getD x ∅ = idx.getD x ∅ := by
          rw [Std.ExtTreeMap.getD_eq_getD_getElem?, get_after, ← Std.ExtTreeMap.getD_eq_getD_getElem?]
        rw [get_after, getD_after]
        simp only [List.any_cons, t, Bool.false_or, List.filter_cons, Bool.false_eq_true, ↓reduceIte]

theorem mem_foldl_erase_unit {κ : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ] :
    ∀ (l : List κ) (S : Std.ExtTreeMap κ Unit compare) (k : κ), k ∈ l.foldl (·.erase ·) S ↔ k ∈ S ∧ k ∉ l
  | [], S, k => by simp
  | x :: rest, S, k => by
    rw [List.foldl_cons, mem_foldl_erase_unit rest, Std.ExtTreeMap.mem_erase]
    have : compare x k ≠ .eq ↔ x ≠ k := ⟨fun h e => h (Std.LawfulEqCmp.compare_eq_iff_eq.mpr e),
      fun h e => h (Std.LawfulEqCmp.compare_eq_iff_eq.mp e)⟩
    rw [this]; simp only [List.mem_cons, not_or]
    constructor
    · rintro ⟨⟨ne, m⟩, out⟩; exact ⟨m, Ne.symm ne, out⟩
    · rintro ⟨m, ne, out⟩; exact ⟨⟨Ne.symm ne, m⟩, out⟩

/-- **Dropping the records retained in `L`** empties exactly the nonempty buckets there, the index coherent. -/
theorem dropRetainedIn_retainedIn {c : Compensations} (indexed : RetainedIndexed c) (L : List ScopeOccurrenceId) :
    (c.dropRetainedIn L).retainedIn = c.retainedIn.filter fun x b => !(L.contains x && !b.isEmpty) := by
  rw [dropRetainedIn_eq]
  simp only [retainedReindex]
  generalize hkeys : L.flatMap (fun scope => (c.retainedIn.getD scope ∅).keys) = keys
  have gone : ∀ key ∈ keys, (keys.foldl (·.erase ·) c.retained)[key]? = none := fun key m => by
    rw [foldl_erase_get]; simp [m]
  have marks : ∀ (l : List Issue) (idx : RetainedIndex), (∀ key ∈ l, key ∈ keys) →
      l.foldl (fun index key => ((keys.foldl (·.erase ·) c.retained)[key]?).elim index (retainedMark index key)) idx = idx := by
    intro l; induction l with
    | nil => intro _ _; rfl
    | cons key rest ih =>
      intro idx inside
      rw [List.foldl_cons, gone key (inside key (List.mem_cons_self ..))]
      exact ih idx fun k m => inside k (List.mem_cons_of_mem _ m)
  rw [marks keys _ fun _ m => m]
  apply Std.ExtTreeMap.ext_getElem?; intro x
  rw [unmarkFold_get, Std.ExtTreeMap.getElem?_filter']
  have touched : keys.any (Touch c.retained x) = true ↔ x ∈ L ∧ (c.retainedIn.getD x ∅).isEmpty = false := by
    rw [List.any_eq_true, ← hkeys]
    simp only [List.mem_flatMap, Std.ExtTreeMap.mem_keys, Touch]
    constructor
    · rintro ⟨key, ⟨y, yL, inY⟩, t⟩
      obtain ⟨r, found, scope⟩ := (indexed y key).mp inY
      simp only [found, Option.any_some, beq_iff_eq] at t
      subst t; subst scope
      refine ⟨yL, Bool.eq_false_iff.mpr fun e => ?_⟩
      rw [Std.ExtTreeMap.isEmpty_iff] at e; rw [e] at inY; simp at inY
    · rintro ⟨xL, ne⟩
      have : ¬ c.retainedIn.getD x ∅ = ∅ := fun e => by rw [e] at ne; simp at ne
      rw [Std.ExtTreeMap.eq_empty_iff_forall_not_mem] at this
      obtain ⟨key, inX⟩ := Classical.not_forall.mp this
      have inX := Classical.not_not.mp inX
      obtain ⟨r, found, scope⟩ := (indexed x key).mp inX
      exact ⟨key, ⟨x, xL, inX⟩, by simp [found, scope]⟩
  by_cases t : keys.any (Touch c.retained x) = true
  · obtain ⟨xL, ne⟩ := touched.mp t
    have empty : ((keys.filter (Touch c.retained x)).foldl (·.erase ·) (c.retainedIn.getD x ∅)).isEmpty = true := by
      rw [Std.ExtTreeMap.isEmpty_iff, Std.ExtTreeMap.eq_empty_iff_forall_not_mem]
      intro key m
      rw [mem_foldl_erase_unit] at m
      obtain ⟨inX, out⟩ := m
      obtain ⟨r, found, scope⟩ := (indexed x key).mp inX
      exact out (List.mem_filter.mpr ⟨by rw [← hkeys]; exact List.mem_flatMap.mpr ⟨x, xL, Std.ExtTreeMap.mem_keys.mpr inX⟩,
        by simp [Touch, found, scope]⟩)
    simp only [t, ↓reduceIte, empty]
    have present : c.retainedIn[x]? = some (c.retainedIn.getD x ∅) := by
      cases h : c.retainedIn[x]? with
      | none => rw [Std.ExtTreeMap.getD_eq_getD_getElem?, h] at ne; simp at ne
      | some b => rw [Std.ExtTreeMap.getD_eq_getD_getElem?, h]; rfl
    rw [present]; simp [Option.filter, xL, ne]
  · have t' := Bool.eq_false_iff.mpr t
    simp only [t', Bool.false_eq_true, ↓reduceIte]
    cases h : c.retainedIn[x]? with
    | none => rfl
    | some b =>
      have bx : c.retainedIn.getD x ∅ = b := by rw [Std.ExtTreeMap.getD_eq_getD_getElem?, h]; rfl
      by_cases xL : x ∈ L
      · by_cases e : b.isEmpty = true
        · simp [Option.filter, e]
        · exact absurd (touched.mpr ⟨xL, by rw [bx]; exact Bool.eq_false_iff.mpr e⟩) t
      · have : L.contains x = false := Bool.eq_false_iff.mpr fun c => xL (List.contains_iff_mem.mp c)
        simp [Option.filter, xL]

theorem self_mem_subtree (t : State) (scope : ScopeOccurrenceId) : scope ∈ t.subtree le scope :=
  (mem_subtree t le scope scope).mpr (.inl rfl)

/-- What a removal leaves of the retained records: those outside `T`. -/
def keptRetained (c : Compensations) (T : List ScopeOccurrenceId) : Records Compensable :=
  c.retained.filter fun _ r => !T.contains r.scope

/-- What a removal leaves of their index: the buckets outside `T`, and the empty ones. -/
def keptRetainedIn (c : Compensations) (T : List ScopeOccurrenceId) : RetainedIndex :=
  c.retainedIn.filter fun x b => !(T.contains x && !b.isEmpty)

set_option linter.unusedSimpArgs false in
theorem indexed_kept {c : Compensations} (indexed : RetainedIndexed c) (T : List ScopeOccurrenceId) :
    RetainedIndexedBy (keptRetainedIn c T) (keptRetained c T) := by
  intro x key
  unfold keptRetainedIn keptRetained
  rw [Std.ExtTreeMap.getD_eq_getD_getElem?, Std.ExtTreeMap.getElem?_filter']
  simp only [Std.ExtTreeMap.getElem?_filter']
  have base := indexed x key
  rw [Std.ExtTreeMap.getD_eq_getD_getElem?] at base
  cases h : c.retainedIn[x]? with
  | none =>
    simp only [h, Option.filter_none, Option.getD_none] at base ⊢
    constructor
    · intro m; simp at m
    · rintro ⟨r, found, scope⟩
      cases f : c.retained[key]? with
      | none => simp [f] at found
      | some r' =>
        simp only [f, Option.filter] at found
        split at found
        · cases found; exact base.mpr ⟨r, f, scope⟩
        · cases found
  | some b =>
    simp only [h, Option.getD_some] at base
    by_cases xT : T.contains x = true
    · by_cases e : b.isEmpty = true
      · have bE : b = ∅ := Std.ExtTreeMap.isEmpty_iff.mp e
        simp only [Option.filter, xT, e, Bool.not_true, Bool.and_false, Bool.not_false, ↓reduceIte, Option.getD_some]
        constructor
        · intro m; rw [bE] at m; simp at m
        · rintro ⟨r, found, scope⟩
          cases f : c.retained[key]? with
          | none => simp [f] at found
          | some r' =>
            simp only [f, Option.filter] at found
            split at found
            · rename_i keep; cases found; subst scope; exact absurd (List.contains_iff_mem.mp xT) (by simpa using keep)
            · cases found
      · simp only [Option.filter, xT, Bool.true_and, Bool.not_not, Bool.eq_false_iff.mpr e, Bool.false_eq_true,
          ↓reduceIte, Option.getD_none]
        constructor
        · intro m; simp at m
        · rintro ⟨r, found, scope⟩
          cases f : c.retained[key]? with
          | none => simp [f] at found
          | some r' =>
            simp only [f, Option.filter] at found
            split at found
            · rename_i keep; cases found; subst scope; exact absurd (List.contains_iff_mem.mp xT) (by simpa using keep)
            · cases found
    · have xF := Bool.eq_false_iff.mpr xT
      simp only [Option.filter, xF, Bool.false_and, Bool.not_false, ↓reduceIte, Option.getD_some]
      rw [base]
      constructor
      · rintro ⟨r, found, scope⟩
        refine ⟨r, ?_, scope⟩
        have : ¬ x ∈ T := fun m => by rw [List.contains_iff_mem.mpr m] at xF; cases xF
        simp [found, scope, this]
      · rintro ⟨r, found, scope⟩
        cases f : c.retained[key]? with
        | none => simp [f] at found
        | some r' =>
          simp only [f, Option.filter] at found
          split at found
          · cases found; first | exact ⟨r, f, scope⟩ | exact ⟨r, rfl, scope⟩
          · cases found

theorem leave_compensation {t : State} (ready : RangeKeyed t) (indexed : RetainedIndexed t.slots.compensation)
    (scope : ScopeOccurrenceId) :
    (t.leaveScope le scope).slots.compensation = { t.slots.compensation.dropScopes (t.subtree le scope) with
      retained := keptRetained t.slots.compensation (t.subtree le scope)
      retainedIn := keptRetainedIn t.slots.compensation (t.subtree le scope) } := by
  rw [(leaveScope_eq t scope).1]
  obtain ⟨_, made⟩ := clearInside_eq_of (le := le) ready scope []
  rw [made]
  simp only []
  generalize hD : ({ t.slots.compensation.dropScopes (t.subtree le scope) with
      retained := (t.slots.compensation.dropRetainedIn ((t.subtree le scope).filter (· != scope))).retained
      retainedIn := (t.slots.compensation.dropRetainedIn ((t.subtree le scope).filter (· != scope))).retainedIn } :
        Compensations) = D
  have indexedD : RetainedIndexed D := by
    rw [← hD]; exact dropRetainedIn_indexed indexed _
  have self := self_mem_subtree (le := le) t scope
  have retained := dropRetainedIn_retained indexedD [scope]
  have retainedIn := dropRetainedIn_retainedIn indexedD [scope]
  rw [dropRetainedIn_eq] at retained retainedIn ⊢
  ext1
  · rw [retained, ← hD]
    simp only []
    rw [dropRetainedIn_retained indexed]
    unfold keptRetained
    apply Std.ExtTreeMap.ext_getElem?; intro k
    simp only [Std.ExtTreeMap.getElem?_filter']
    cases t.slots.compensation.retained[k]? with
    | none => rfl
    | some r =>
      by_cases h : r.scope = scope
      · subst h; simp [Option.filter, self]
      · by_cases m : r.scope ∈ t.subtree le scope <;> simp [Option.filter, h, m]
  · rw [← hD]
  · rw [← hD]
  · rw [← hD]
  · rw [← hD]
  · rw [← hD]
  · rw [← hD]
  · rw [retainedIn, ← hD]
    simp only []
    rw [dropRetainedIn_retainedIn indexed]
    unfold keptRetainedIn
    apply Std.ExtTreeMap.ext_getElem?; intro k
    simp only [Std.ExtTreeMap.getElem?_filter']
    cases t.slots.compensation.retainedIn[k]? with
    | none => rfl
    | some b =>
      by_cases h : k = scope
      · subst h; by_cases e : b.isEmpty = true <;> simp [Option.filter, self, e]
      · by_cases m : k ∈ t.subtree le scope <;> by_cases e : b.isEmpty = true <;> simp [Option.filter, h, m, e]

theorem removeRun_with (c : Compensations) (r : Records Compensable) (ri : RetainedIndex) (k : RunKey) :
    ({ c with retained := r, retainedIn := ri } : Compensations).removeRun k = { c.removeRun k with retained := r, retainedIn := ri } := by
  simp only [removeRun_def]

theorem foldl_removeRun_with (r : Records Compensable) (ri : RetainedIndex) : ∀ (L : List RunKey) (c : Compensations),
    L.foldl Compensations.removeRun ({ c with retained := r, retainedIn := ri } : Compensations) =
      { L.foldl Compensations.removeRun c with retained := r, retainedIn := ri }
  | [], _ => rfl
  | k :: rest, c => by
    simp only [List.foldl_cons]
    rw [removeRun_with, ← foldl_removeRun_with r ri rest (c.removeRun k)]

theorem dropScopes_with (r : Records Compensable) (ri : RetainedIndex) : ∀ (T : List ScopeOccurrenceId) (c : Compensations),
    ({ c with retained := r, retainedIn := ri } : Compensations).dropScopes T = { c.dropScopes T with retained := r, retainedIn := ri }
  | [], _ => rfl
  | x :: rest, c => by
    rw [dropScopes_cons, dropScopes_cons]
    have : removeScope ({ c with retained := r, retainedIn := ri } : Compensations) x =
        { removeScope c x with retained := r, retainedIn := ri } := by
      unfold removeScope; exact foldl_removeRun_with r ri _ c
    rw [this, dropScopes_with r ri rest]

theorem indexed_second (ready : RangeKeyed s) (indexed : RetainedIndexed s.slots.compensation) (ui uj : UnitKey) :
    RetainedIndexed ({ (({ s with issuing := ui } : State).leaveScope le si) with issuing := uj } : State).slots.compensation := by
  simp only []
  rw [leave_compensation (ready_issuing ready ui) indexed]
  exact indexed_kept indexed _

theorem twice_compensation (ready : RangeKeyed s) (indexed : RetainedIndexed s.slots.compensation) (apart : Apart si sj) :
    (twice (le := le) s ui si uj sj).slots.compensation = (twice (le := le) s uj sj ui si).slots.compensation := by
  have apart' : Apart sj si := ⟨apart.2, apart.1⟩
  unfold twice leaveAs
  rw [leave_compensation (ready_second ready ui uj si) (indexed_second ready indexed ui uj),
    leave_compensation (ready_second ready uj ui sj) (indexed_second ready indexed uj ui),
    subtree_second s ui uj apart, subtree_second s uj ui apart']
  simp only
  rw [leave_compensation (ready_issuing ready ui) indexed, leave_compensation (ready_issuing ready uj) indexed,
    subtree_issuing s ui si, subtree_issuing s uj sj]
  have comm := dropScopes_comm (s.subtree le si) (s.subtree le sj) s.slots.compensation
    fun y m mi => subtree_disjoint s apart mi m
  have wi := dropScopes_with (keptRetained s.slots.compensation (s.subtree le si))
    (keptRetainedIn s.slots.compensation (s.subtree le si)) (s.subtree le sj) (s.slots.compensation.dropScopes (s.subtree le si))
  have wj := dropScopes_with (keptRetained s.slots.compensation (s.subtree le sj))
    (keptRetainedIn s.slots.compensation (s.subtree le sj)) (s.subtree le si) (s.slots.compensation.dropScopes (s.subtree le sj))
  rw [wi, wj]
  ext1
  all_goals simp only [keptRetained, keptRetainedIn]
  all_goals first
    | rw [comm]
    | exact filter_comm _ _ _
    | rfl

attribute [ext] FeatureSlots

theorem twice_slots (ready : RangeKeyed s) (retained : RetainedIndexed s.slots.compensation) (apart : Apart si sj)
    (ne : ui ≠ uj) : (twice (le := le) s ui si uj sj).slots = (twice (le := le) s uj sj ui si).slots := by
  ext1
  · exact twice_parkedMap ready apart
  · exact twice_parkedIndex ready apart
  · exact twice_parkedBy ready apart ne
  · exact twice_heldMap ready apart
  · exact twice_multiInstanceMap apart
  · exact twice_touchedBodies ready
  · exact twice_compensation ready retained apart
  · exact twice_instances ready apart

/-- **`LeaveFacts.comm` at the micro-step boundary**: two units leaving two apart scope occurrences leave one state up to
what a micro-step keeps to itself (`stamp`), in either order, under the State invariants `RangeKeyed`, the owner, item
and element indexes (`Kept`), the token index and the retained-record index, the issuers distinct. -/
theorem leave_comm (kept : Kept s) (tokens : TokensIndexedBy s.tokensIn s.queuedTokens)
    (retained : RetainedIndexed s.slots.compensation) (apart : Apart si sj) (ne : ui ≠ uj) :
    stamp (twice (le := le) s ui si uj sj) = stamp (twice (le := le) s uj sj ui si) :=
  comm_of_fields s ui uj si sj (twice_scopeMap s ui uj si sj) (twice_occurrenceMap kept.ready apart)
    (twice_batchTokens kept.ready apart) (twice_queuedTokens kept.ready apart) (twice_variables kept.ready apart)
    (twice_openItems kept.ready apart) (twice_itemOrdinals kept.ready apart) (twice_scopeOrdinals kept.ready apart)
    (twice_occurrenceOrdinals kept.ready apart) (twice_slots kept.ready retained apart ne)
    (twice_interrupted kept.ready apart) (twice_endRaised kept.ready apart) (twice_busyCount kept.ready apart)
    (twice_idled kept.ready apart) (twice_tokensIn kept.ready apart) (twice_owners kept) (twice_attached kept apart)
    (twice_elements kept apart) (twice_reachIn kept.ready tokens apart) (twice_calledIn kept.ready apart)
    (twice_leftInstances kept.ready apart) (twice_refs kept.ready apart)

/-- The premises of `leave_comm` are the well-formedness invariant's (`WellFormed`), which the kernel keeps through every
step (`Kernel.Proofs.State.populationKeepsWellFormed`). -/
theorem leave_comm_of_wellFormed {program : Program} (formed : WellFormed program s) (apart : Apart si sj) (ne : ui ≠ uj) :
    stamp (twice (le := le) s ui si uj sj) = stamp (twice (le := le) s uj sj ui si) :=
  leave_comm ⟨formed.rangeKeyed, formed.owners, formed.attached, formed.elements⟩ formed.tokensIn
    formed.retainedIn apart ne

/-! ### The wrapper's journal: two distinct fresh units' records commute (a measured sample of the wrapper) -/

/-- What `journalDraft` does to a state, given the unit's transition record. -/
def journal (t : State) (u : UnitKey) (record : Transition) : State :=
  { t with transitions := t.transitions.insert u record, offerRounds := t.offerCounted u, draft := {}, writes := [] }

theorem journalDraft_eq (u : UnitKey) (cause : Cause) (element : Option ElementId) (owner : ScopeOccurrenceId) (t : State) :
    Step.journalDraft u cause element owner t = journal t u (t.draft.transition cause element owner) := by
  unfold Step.journalDraft journal; rfl

/-- **Two distinct units journalled in either order** leave one state, neither having run before. -/
theorem journal_comm (t : State) {u1 u2 : UnitKey} (ne : u1 ≠ u2) (fresh1 : t.transitions.contains u1 = false)
    (fresh2 : t.transitions.contains u2 = false) (r1 r2 : Transition) :
    journal (journal t u1 r1) u2 r2 = journal (journal t u2 r2) u1 r1 := by
  have hc : ¬ compare u1 u2 = .eq := fun e => ne (Std.LawfulEqCmp.compare_eq_iff_eq.mp e)
  have hc' : ¬ compare u2 u1 = .eq := fun e => ne (Std.LawfulEqCmp.compare_eq_iff_eq.mp e).symm
  have still2 : (t.transitions.insert u1 r1).contains u2 = false := by
    rw [Std.ExtTreeMap.contains_insert]; simp [hc, fresh2]
  have still1 : (t.transitions.insert u2 r2).contains u1 = false := by
    rw [Std.ExtTreeMap.contains_insert]; simp [hc', fresh1]
  unfold journal State.offerCounted
  simp only [still1, still2, fresh1, fresh2, Bool.false_eq_true, ↓reduceIte]
  congr 1
  · apply Std.ExtTreeMap.ext_getElem?; intro k
    simp only [Std.ExtTreeMap.getElem?_insert]
    by_cases h1 : u1 = k <;> by_cases h2 : u2 = k
    · exact absurd (h1.trans h2.symm) ne
    · have a : compare u1 k = .eq := Std.LawfulEqCmp.compare_eq_iff_eq.mpr h1
      have b : ¬ compare u2 k = .eq := fun e => h2 (Std.LawfulEqCmp.compare_eq_iff_eq.mp e)
      simp [a, b]
    · have a : ¬ compare u1 k = .eq := fun e => h1 (Std.LawfulEqCmp.compare_eq_iff_eq.mp e)
      have b : compare u2 k = .eq := Std.LawfulEqCmp.compare_eq_iff_eq.mpr h2
      simp [a, b]
    · have a : ¬ compare u1 k = .eq := fun e => h1 (Std.LawfulEqCmp.compare_eq_iff_eq.mp e)
      have b : ¬ compare u2 k = .eq := fun e => h2 (Std.LawfulEqCmp.compare_eq_iff_eq.mp e)
      simp [a, b]
  · cases b1 : u1.offerBase? <;> cases b2 : u2.offerBase? <;> simp only []
    rename_i x y
    apply Std.ExtTreeMap.ext_getElem?; intro k
    simp only [Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getD_insert]
    by_cases hx : x = k <;> by_cases hy : y = k
    · subst hx; subst hy; simp
    · have a : compare x k = .eq := Std.LawfulEqCmp.compare_eq_iff_eq.mpr hx
      have b : ¬ compare y k = .eq := fun e => hy (Std.LawfulEqCmp.compare_eq_iff_eq.mp e)
      have c : ¬ compare y x = .eq := fun e => hy (hx ▸ Std.LawfulEqCmp.compare_eq_iff_eq.mp e)
      simp [a, b, c]
    · have a : ¬ compare x k = .eq := fun e => hx (Std.LawfulEqCmp.compare_eq_iff_eq.mp e)
      have b : compare y k = .eq := Std.LawfulEqCmp.compare_eq_iff_eq.mpr hy
      have c : ¬ compare x y = .eq := fun e => hx (hy ▸ Std.LawfulEqCmp.compare_eq_iff_eq.mp e)
      simp [a, b, c]
    · have a : ¬ compare x k = .eq := fun e => hx (Std.LawfulEqCmp.compare_eq_iff_eq.mp e)
      have b : ¬ compare y k = .eq := fun e => hy (Std.LawfulEqCmp.compare_eq_iff_eq.mp e)
      simp [a, b]

end Content

/-! ## Gate 2's premises in its own form (`ShiftedSquare.lean`), discharged -/

/-- A state with `g` appended to the running batch's signals (gate 2's `withFinish`). -/
def withFinish (t : State) (g : Signal) : State := { t with batchSignals := t.batchSignals ++ [g] }

/-- **Gate 2's `LeaveBatch`**, proved: `(withFinish t g).leaveScope le scope = withFinish (t.leaveScope le scope) g`. -/
theorem leaveBatch (t : State) (g : Signal) (scope : ScopeOccurrenceId) :
    (withFinish t g).leaveScope le scope = withFinish (t.leaveScope le scope) g := by
  have kept : (t.leaveScope le scope).batchSignals = t.batchSignals := by
    have := leaveScope_batchSignals (le := le) t t.batchSignals scope
    exact (congrArg State.batchSignals this).symm
  unfold withFinish
  rw [leaveScope_batchSignals, kept]

/-- A scope occurrence lies at or below a strictly longer one only if it is it, which it is not. -/
theorem not_atOrBelow_shorter {scope x : ScopeOccurrenceId} (shorter : x.segments.length < scope.segments.length) :
    State.atOrBelow scope x = false := by
  rw [atOrBelow_def]
  have ne : (x == scope) = false := beq_eq_false_iff_ne.mpr fun same => by rw [same] at shorter; omega
  have nb : State.below scope.segments x.segments = false := Bool.eq_false_iff.mpr fun b => by
    have := below_length b; omega
  rw [ne, nb]; rfl

/-- A scope occurrence shorter than `scope` lies outside its subtree. -/
theorem not_mem_subtree_shorter (s : State) {scope x : ScopeOccurrenceId}
    (shorter : x.segments.length < scope.segments.length) : x ∉ s.subtree le scope := fun member => by
  have := subtree_atOrBelow member
  rw [not_atOrBelow_shorter shorter] at this; cases this

/-- The run a state holds under `o`, read back: its record's body scope occurrence is the run's. -/
theorem record_of_runOf {s : State} {o : OccurrenceId} {run : MultiInstanceRun}
    (held : Feature.MultiInstance.runOf? s o = some run) :
    ∀ r, s.slots.multiInstanceMap[o]? = some r → r.scope = run.scope := fun r found => by
  unfold Feature.MultiInstance.runOf? at held
  rw [found] at held
  cases held; rfl

/-! ### C9: on m12-two's pair

m12-two's bodies `A` and `B` are entered in one parent scope occurrence `p`, their body scope occurrences `p.child A iA` and
`p.child B iB`; an instance scope occurrence is a child of its body's (`m12_idle` in `ShiftedSquare.lean`): `A`'s
last member leaves `(p.child A iA).child A kA`, `B`'s member `(p.child B iB).child B kB`. The premises of
`runOf_leaveScope` and `setRun_leaveScope` are discharged on these shapes, the state's holding the two runs being the
only premise left (gate 2's `heldA`/`heldB`). -/

section M12
variable (p : ScopeOccurrenceId) (iA iB kA kB : Issue)

def instA : ScopeOccurrenceId := (p.child ⟨"A"⟩ iA).child ⟨"A"⟩ kA
def instB : ScopeOccurrenceId := (p.child ⟨"B"⟩ iB).child ⟨"B"⟩ kB

/-- **`keepB` on m12-two**: leaving `A`'s instance keeps `B`'s run, whatever the state holding it. -/
theorem m12_keepB (s : State) (oB : OccurrenceId) (runB : MultiInstanceRun) (scopeB : runB.scope = p.child ⟨"B"⟩ iB)
    (heldB : Feature.MultiInstance.runOf? s oB = some runB) :
    Feature.MultiInstance.runOf? (s.leaveScope le (instA p iA kA)) oB = Feature.MultiInstance.runOf? s oB :=
  runOf_leaveScope s _ oB fun r found => by
    rw [record_of_runOf heldB r found, scopeB]
    exact not_mem_subtree_shorter s (by simp [instA])

/-- **`keepA` on m12-two**: leaving `B`'s instance keeps `A`'s run. -/
theorem m12_keepA (s : State) (oA : OccurrenceId) (runA : MultiInstanceRun) (scopeA : runA.scope = p.child ⟨"A"⟩ iA)
    (heldA : Feature.MultiInstance.runOf? s oA = some runA) :
    Feature.MultiInstance.runOf? (s.leaveScope le (instB p iB kB)) oA = Feature.MultiInstance.runOf? s oA :=
  runOf_leaveScope s _ oA fun r found => by
    rw [record_of_runOf heldA r found, scopeA]
    exact not_mem_subtree_shorter s (by simp [instB])

/-- **`storeA` on m12-two**: storing `A`'s counted run commutes with leaving `B`'s instance, at any state. -/
theorem m12_storeA (t : State) (runA : MultiInstanceRun) (scopeA : runA.scope = p.child ⟨"A"⟩ iA) :
    (Feature.MultiInstance.setRun t runA).leaveScope le (instB p iB kB) =
      Feature.MultiInstance.setRun (t.leaveScope le (instB p iB kB)) runA :=
  setRun_leaveScope t runA _ (by rw [scopeA]; exact not_mem_subtree_shorter t (by simp [instB]))

/-- **`storeB` on m12-two**: storing `B`'s counted run commutes with leaving `A`'s instance, at any state. -/
theorem m12_storeB (t : State) (runB : MultiInstanceRun) (scopeB : runB.scope = p.child ⟨"B"⟩ iB) :
    (Feature.MultiInstance.setRun t runB).leaveScope le (instA p iA kA) =
      Feature.MultiInstance.setRun (t.leaveScope le (instA p iA kA)) runB :=
  setRun_leaveScope t runB _ (by rw [scopeB]; exact not_mem_subtree_shorter t (by simp [instA]))

/-- m12-two's two instance scope occurrences are apart: equal length, different innermost segment. -/
theorem m12_apart : Apart (instA p iA kA) (instB p iB kB) := by
  have heads : ∀ {a b : ScopeOccurrenceId}, a.segments.length = b.segments.length → a ≠ b → State.atOrBelow a b = false :=
    fun {a b} len ne => by
      rw [atOrBelow_def, beq_eq_false_iff_ne.mpr (Ne.symm ne)]
      have : State.below a.segments b.segments = false := Bool.eq_false_iff.mpr fun h => by
        have := below_length h; omega
      rw [this]; rfl
  have ne : instA p iA kA ≠ instB p iB kB := fun same => by
    have := congrArg (fun x : ScopeOccurrenceId => x.segments.head?.map (·.element)) same
    simp [instA, instB] at this
  exact ⟨heads (by simp [instA, instB]) ne, heads (by simp [instA, instB]) (Ne.symm ne)⟩

/-- **C9 of the first frame**: after A's last instance leaves, B's instance subtree is unchanged, at any state. -/
theorem m12_subtree_frame (s : State) :
    (s.leaveScope le (instA p iA kA)).subtree le (instB p iB kB) = s.subtree le (instB p iB kB) :=
  subtree_after_leave s (m12_apart p iA iB kA kB)

/-- **C9 of the run map's commutation**: leaving m12-two's two instances in either order leaves the same run map. -/
theorem m12_runs_comm (s : State) :
    ((s.leaveScope le (instA p iA kA)).leaveScope le (instB p iB kB)).slots.multiInstanceMap =
      ((s.leaveScope le (instB p iB kB)).leaveScope le (instA p iA kA)).slots.multiInstanceMap :=
  runs_comm s (m12_apart p iA iB kA kB)

/-- **C9 application of `LeaveFacts.comm` on m12-two**: at any state the registered closure reaches from a well-formed
state at rest, two distinct units leaving `A`'s and `B`'s instance leave one state in either order, up to what a
micro-step keeps to itself. Its premises are discharged: well-formedness by `reaches_wellFormed`, apartness by
`m12_apart`; the issuers' distinctness is the square's (two distinct units). -/
theorem m12_comm {ctx : Ctx} {d d' : Option UnitKey} {log log' : Step.RunLog} {state s : State}
    (reach : Proofs.Concurrency.Reaches Registry.hooks ctx d log state d' log' s)
    (holds : WellFormed ctx.program state) (between : Laws.Step.Between state) {ui uj : UnitKey} (ne : ui ≠ uj) :
    stamp (twice (le := le) s ui (instA p iA kA) uj (instB p iB kB)) =
      stamp (twice (le := le) s uj (instB p iB kB) ui (instA p iA kA)) :=
  leave_comm_of_wellFormed (Proofs.Step.reaches_wellFormed reach holds between).1 (m12_apart p iA iB kA kB) ne

end M12

end K5bInd2.Leave
