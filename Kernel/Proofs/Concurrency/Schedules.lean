module

public import Kernel.Proofs.Concurrency.Metered
public import Kernel.Laws.Step.Waiting
public import Kernel.Laws.Step.Indexed
public import Kernel.Laws.MultiInstance.Rules

/-! # Proofs: the schedule that contains both compared ones (P6)
-/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Schedules

open Kernel Kernel.Step Kernel.Laws.Step Kernel.Laws.State Kernel.Proofs.Concurrency

/-- A group root's key (DC30): a body's finish or a compensation run's readiness, fresh (its last step) or committed (a
parentless root). The kernel's order runs one as the global breadth minimum wherever it stands (B8). -/
def groupRoot (k : UnitKey) : Bool :=
  match k.path with
  | .finish _ _ :: _ | .ready _ _ :: _ => true
  | _ :: _ => false
  | [] => match k.root with
    | .finish _ _ _ | .ready _ _ _ => true
    | _ => false

/-- The global breadth minimum when it is a group root: the kernel's interruption of a draining batch (B8). -/
def rootFirst (s : State) : List Step.Enabled :=
  match Step.firstBreadth s.queuedSignals with
  | some (u, sig) => if groupRoot u then [.signal u sig (Step.batchOf u)] else []
  | none => []

/-! ## The relation -/

/-- **The corrected offer (fixed variant)**: `enabledUnits` under the draining batch, plus a group root that is the
global breadth minimum. -/
def enabledFixed (s : State) (d : Option UnitKey) (idle : List ScopeOccurrence) : List Enabled :=
  enabledUnits s d idle ++ rootFirst s

/-- **The corrected draining**: a group root is singleton work, after which no batch drains (M15); any other signal
drains its batch, as `ClosureUnit.draining`. -/
def drainsFixed (key : UnitKey) : Option UnitKey := if groupRoot key then none else some (batchOf key)

/-! ## The invariant that makes the kernel's pick an offered one -/

/-- **`Whole`**: while `B` drains, every queued member of `B` precedes, in breadth order, every queued signal outside
`B` that is not a group root. -/
def Whole (s : State) (d : Option UnitKey) : Prop :=
  ∀ b x sb sx, s.queuedSignals[b]? = some sb → s.queuedSignals[x]? = some sx → d = some (batchOf b) →
    batchOf x ≠ batchOf b → groupRoot x = false → UnitKey.breadth.val b x = .lt

/-- Every queued key is a signal unit or a group root (`Keyed`). -/
def Keyed (s : State) : Prop :=
  ∀ k sig, s.queuedSignals[k]? = some sig → groupRoot k = true ∨ ∃ (p : UnitKey) (i : Nat), k = p.signalUnit i

/-! ## Contiguity of batches in breadth order -/

theorem compare_append_of_ne {α : Type} [Ord α] [Std.LawfulEqOrd α] :
    ∀ (l₁ l₂ m₁ m₂ : List α), l₁.length = l₂.length → l₁ ≠ l₂ → compare (l₁ ++ m₁) (l₂ ++ m₂) = compare l₁ l₂
  | [], [], _, _, _, apart => absurd rfl apart
  | [], _ :: _, _, _, same, _ => by simp at same
  | _ :: _, [], _, _, same, _ => by simp at same
  | x :: xs, y :: ys, m₁, m₂, same, apart => by
    simp only [List.cons_append, List.compare_cons_cons]
    by_cases heads : compare x y = .eq
    · have xy : x = y := by
        exact Std.LawfulEqOrd.eq_of_compare heads
      subst xy
      have : xs ≠ ys := fun e => apart (e ▸ rfl)
      rw [compare_append_of_ne xs ys m₁ m₂ (by simpa using same) this]
    · cases h : compare x y <;> simp_all [Ordering.then]

/-- **Contiguity**: a member of the batch below `P` that precedes a key outside that batch makes every member precede
it. Siblings share their path but the last step, so where a sibling and an outsider of one depth and root first differ
lies in the shared part. -/
theorem sibling_before {P x : UnitKey} {sa sb : UnitStep} (outside : ∀ step, x ≠ P.push step)
    (first : UnitKey.breadth.val (P.push sa) x = .lt) : UnitKey.breadth.val (P.push sb) x = .lt := by
  rw [UnitKey.breadth_eq] at first ⊢
  simp only [compareLex, compareOn, List.length_cons, List.reverse_cons] at first ⊢
  by_cases depth : P.path.length + 1 = x.path.length
  · by_cases roots : P.root = x.root
    · -- one depth and root: the reversed paths first differ inside `P`'s part
      have lenRev : P.path.reverse.length = (x.path.reverse.dropLast).length := by
        simp [List.length_reverse]; omega
      obtain ⟨sx, rest, split⟩ : ∃ sx rest, x.path = sx :: rest := by
        cases hx : x.path with
        | nil => rw [hx] at depth; simp at depth
        | cons sx rest => exact ⟨sx, rest, rfl⟩
      have restLen : rest.length = P.path.length := by rw [split] at depth; simp at depth; omega
      have apart : P.path.reverse ≠ rest.reverse := by
        intro same
        apply outside sx
        have paths : rest = P.path := List.reverse_inj.mp same.symm
        exact UnitKey.ext roots.symm (by rw [split, paths])
      have xRev : x.path.reverse = rest.reverse ++ [sx] := by rw [split]; simp
      rw [xRev] at first ⊢
      rw [compare_append_of_ne _ _ _ _ (by simp [restLen]) apart] at first ⊢
      have dEq : compare (P.path.length + 1) x.path.length = .eq := by rw [depth]; exact Std.ReflCmp.compare_self
      have rEq : compare P.root x.root = .eq := by rw [roots]; exact Std.ReflCmp.compare_self
      simp only [dEq, rEq, Ordering.eq_then] at first ⊢
      exact first
    · have dEq : compare (P.path.length + 1) x.path.length = .eq := by rw [depth]; exact Std.ReflCmp.compare_self
      simp only [dEq, Ordering.eq_then] at first ⊢
      cases hr : compare P.root x.root <;> simp_all [Ordering.then]
  · cases hd : compare (P.path.length + 1) x.path.length
    · simp [Ordering.then, hd] at first ⊢
    · exact absurd (Std.LawfulEqOrd.eq_of_compare hd) depth
    · simp [Ordering.then, hd] at first

/-! ## The kernel's pick is offered -/

/-- The global breadth minimum is its batch's head. -/
theorem first_head {s : State} {u : UnitKey} {sig : Signal} (next : firstBreadth s.queuedSignals = some (u, sig)) :
    (u, sig) ∈ headsOf s := by
  have spec := headsOf_spec s
  have uIn : (u, sig) ∈ s.queuedSignals.toList :=
    Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr (firstBreadth_mem next)
  obtain ⟨p, pIn, batch⟩ := spec.covers _ uIn
  have queuedP : s.queuedSignals[p.1]? = some p.2 :=
    Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp (spec.within p pIn)
  by_cases same : p.1 = u
  · have : p.2 = sig := by
      have := firstBreadth_mem next
      rw [← same, queuedP] at this
      exact Option.some.inj this
    have : p = (u, sig) := Prod.ext same this
    exact this ▸ pIn
  · exact absurd (firstBreadth_least next queuedP same) (spec.least p pIn _ uIn batch.symm)

/-- **`Picks.signal` for the corrected relation**: under `Whole`, the kernel's pick (`firstBreadth`) is offered. -/
theorem picks_fixed {s : State} {d : Option UnitKey} {idle : List ScopeOccurrence} {u : UnitKey} {sig : Signal}
    (whole : Whole s d) (next : firstBreadth s.queuedSignals = some (u, sig)) :
    Enabled.signal u sig (batchOf u) ∈ enabledFixed s d idle := by
  unfold enabledFixed
  rw [List.mem_append]
  cases g : groupRoot u
  · left
    have spec := headsOf_spec s
    have head := first_head next
    have listed : Enabled.signal u sig (batchOf u) ∈ signalsOf (headsOf s) := mem_signalsOf.mpr ⟨_, head, rfl⟩
    rw [enabledUnits_eq]
    unfold enabledTail
    split
    · rename_i nx found
      obtain ⟨B, dB, found⟩ := Option.bind_eq_some_iff.mp found
      have nxIn := List.mem_of_find?_eq_some found
      have nxBatch := List.find?_some found
      obtain ⟨p, pIn, rfl⟩ := mem_signalsOf.mp nxIn
      simp only [batch?_signal, beq_iff_eq, Option.some.injEq] at nxBatch
      have queuedP : s.queuedSignals[p.1]? = some p.2 :=
        Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp (spec.within p pIn)
      have uQueued := firstBreadth_mem next
      have sameBatch : batchOf u = batchOf p.1 := by
        apply Classical.byContradiction
        intro apart
        have before := whole p.1 u p.2 sig queuedP uQueued (by rw [dB, nxBatch]) apart g
        by_cases pu : p.1 = u
        · exact apart (pu ▸ rfl)
        · exact breadth_asymm before (firstBreadth_least next queuedP pu)
      have pu : p.1 = u := by
        apply Classical.byContradiction
        intro pu
        have uIn : (u, sig) ∈ s.queuedSignals.toList := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr uQueued
        exact spec.least p pIn _ uIn sameBatch (firstBreadth_least next queuedP pu)
      have ps : p.2 = sig := by rw [pu] at queuedP; rw [queuedP] at uQueued; exact Option.some.inj uQueued
      obtain ⟨p1, p2⟩ := p
      simp only at pu ps
      subst pu ps
      exact List.mem_singleton_self _
    · have nonempty : (signalsOf (headsOf s)).isEmpty = false := by
        cases h : signalsOf (headsOf s) with
        | nil => rw [h] at listed; cases listed
        | cons _ _ => rfl
      simp only [nonempty, Bool.not_false, ↓reduceIte]
      exact listed
  · right
    unfold rootFirst
    rw [next]
    simp [g]

/-! ## `Whole` holds wherever the corrected relation's draining batch is the kernel's -/

theorem not_grouped_push {p : UnitKey} {i : Nat} : groupRoot (p.signalUnit i) = false := by
  simp [groupRoot]

/-- **`Whole` after a signal unit**: once the kernel runs the global breadth minimum `g`, an ungrouped signal, its batch
precedes every ungrouped signal outside it, whatever drained before. Needs only that every key the unit leaves queued
was queued before, is one of `g`'s own signals or a group root (the queue frame, `Frame.lean`), and `Keyed` after it:
a parentless member is a root at depth zero, before every ungrouped key. -/
theorem whole_step {s t : State} {g : UnitKey} {sg : Signal} (keyed : Keyed s)
    (next : firstBreadth s.queuedSignals = some (g, sg)) (ungrouped : groupRoot g = false)
    (frame : ∀ k sig, t.queuedSignals[k]? = some sig →
      (∃ sig', s.queuedSignals[k]? = some sig') ∨ (∃ i, k = g.signalUnit i) ∨ groupRoot k = true)
    (keyedT : Keyed t) : Whole t (drainsFixed g) := by
  intro b x sb sx bq xq dB outside xUngrouped
  simp only [drainsFixed, ungrouped, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at dB
  -- `g` is one of its issuer's signals
  obtain ⟨P, ig, rfl⟩ : ∃ (P : UnitKey) (ig : Nat), g = P.signalUnit ig := by
    rcases keyed g sg (firstBreadth_mem next) with grp | found
    · rw [ungrouped] at grp; cases grp
    · exact found
  rw [batchOf_signalUnit] at dB
  rw [← dB] at outside
  -- a parentless `b` is a root at depth zero, before every ungrouped key, each some unit's signal (`Keyed`)
  have rootFirst' : b.path = [] → UnitKey.breadth.val b x = .lt := by
    intro empty
    apply breadth_shallower
    rcases keyedT x sx xq with grp | ⟨p, i, rfl⟩
    · rw [xUngrouped] at grp; cases grp
    · rw [empty]; simp
  by_cases bp : b.path = []
  · exact rootFirst' bp
  -- otherwise `b` is one of `P`'s steps
  obtain ⟨sb', rfl⟩ : ∃ sb', b = P.push sb' := by
    rcases batchOf_cases b with ⟨empty, _⟩ | ⟨step, same⟩
    · exact absurd empty bp
    · exact ⟨step, dB ▸ same⟩
  have xOutside : ∀ step, x ≠ P.push step := by
    intro step same
    apply outside
    rw [same, batchOf_push]
  rcases frame x sx xq with ⟨sx', xs⟩ | ⟨i, rfl⟩ | grp
  · -- an old signal, not `g` (which is in the batch): `g` precedes it, so every sibling of `g` does
    have xg : x ≠ P.signalUnit ig := xOutside (.signal ig)
    exact sibling_before xOutside (firstBreadth_least next xs xg)
  · -- one of `g`'s own signals: deeper than every sibling of `g`
    apply breadth_shallower
    simp [UnitKey.signalUnit, UnitKey.push]
  · rw [xUngrouped] at grp; cases grp

/-- `Keyed` after any unit whose new keys are its own signals or group roots. -/
theorem keyed_step {s t : State} {unit : UnitKey} (keyed : Keyed s)
    (frame : ∀ k sig, t.queuedSignals[k]? = some sig →
      (∃ sig', s.queuedSignals[k]? = some sig') ∨ (∃ i, k = unit.signalUnit i) ∨ groupRoot k = true) : Keyed t := by
  intro k sig q
  rcases frame k sig q with ⟨sig', old⟩ | ⟨i, rfl⟩ | grp
  · exact keyed k sig' old
  · exact .inr ⟨unit, i, rfl⟩
  · exact .inl grp

/-! ## M16: the stronger waiting-completion invariant -/

/-! ## The corrected relation holds the arbitrary-choice domain -/

/-- What `enabledUnits` offers while a batch drains it offers with none draining. -/
theorem enabled_none {s : State} {d : Option UnitKey} {idle : List ScopeOccurrence} {e : Enabled}
    (member : e ∈ enabledUnits s d idle) : e ∈ enabledUnits s none idle := by
  rw [enabledUnits_eq] at member ⊢
  unfold enabledTail at member ⊢
  simp only [Option.bind_none] at ⊢
  split at member
  · rename_i nx found
    rw [List.mem_singleton] at member
    subst member
    obtain ⟨B, -, found⟩ := Option.bind_eq_some_iff.mp found
    have listed := List.mem_of_find?_eq_some found
    have nonempty : (signalsOf (headsOf s)).isEmpty = false := by
      cases h : signalsOf (headsOf s) with
      | nil => rw [h] at listed; cases listed
      | cons _ _ => rfl
    simp only [nonempty, Bool.not_false, ↓reduceIte]
    exact listed
  · exact member

/-- **`choose` runs are runs of the corrected relation**: every unit `enabledUnits` offers under `ClosureUnit.draining`'s
batch is offered by `enabledFixed` under `drainsFixed`'s, which differs only after a group root, where it drains none. -/
theorem choose_fixed {s : State} {key : UnitKey} {idle : List ScopeOccurrence} {e : Enabled}
    (member : e ∈ enabledUnits s (some (batchOf key)) idle) : e ∈ enabledFixed s (drainsFixed key) idle := by
  unfold enabledFixed drainsFixed
  apply List.mem_append_left
  split
  · exact enabled_none member
  · exact member

/-! ## The signal-queue frame, from the existing `Framing` contract

Every key a unit leaves queued was queued before, is one of the unit's own signals, or is a group root: hooks add no
queued key (`Laws.State.QueuedFrom`, part of `Framed`), and `Step.conclude` keys its batch under the unit
(`State.queueBatch`) or a group root (`GroupsRoots`). No new hook obligation. -/

section Frame

variable {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} {base : Program → State → Prop}

theorem finishUnit_grouped {scope : ScopeOccurrenceId} {element : ElementId} {ordinal : Nat} {key : UnitKey}
    (found : UnitKey.finishUnit? scope element ordinal = some key) : groupRoot key = true := by
  rcases finishUnit_shape found with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> simp [groupRoot]

theorem readyUnit_grouped {scope : ScopeOccurrenceId} {trigger : Option OccurrenceId} {ordinal : Nat} {key : UnitKey}
    (found : UnitKey.readyUnit? scope trigger ordinal = some key) : groupRoot key = true := by
  rcases readyUnit_shape found with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [groupRoot]

/-- **The signal-queue frame of a conclusion**: every signal queued after it was queued when the unit's body began, is
one of the unit's own signals, or is a group root. -/
theorem conclude_signals (framing : Framing hooks hookWrites base) {ctx : Ctx} {unit : UnitKey} {cause : Cause}
    {element : Option ElementId} {owner : ScopeOccurrenceId} {state mid after : State}
    (framedMid : Framed base { state with issuing := unit, issueNext := 0 } ctx.program mid)
    (unrun : state.transitions.contains unit = false)
    (concluded : conclude hooks ctx unit cause element owner mid = .ok after) :
    ∀ key ∈ after.queuedSignals, key ∈ state.queuedSignals ∨ (∃ i, key = unit.signalUnit i) ∨ groupRoot key = true := by
  obtain ⟨folded, written, groupedKeys, ⟨fold, writing, ⟨roots, -⟩, rfl⟩⟩ := conclude_ok concluded
  obtain ⟨based', ⟨transitions, _⟩, queuedMid, -⟩ := notified_keeps (P := Framed base _ ctx.program)
    (fun _ _ _ kept ran => (framing.contract _).cancelled _ _ _ _ kept ran)
    (fun _ _ _ kept ran => ((framing.contract _).processListen _ _ _ _ _ kept ran).1) framedMid fold
  have fresh : folded.transitions.contains unit = false := by rw [transitions]; exact unrun
  let transition : Transition := folded.draft.transition cause element owner
  have journalledBase := framing.phases.journal _ folded unit transition based' (Laws.State.getElem?_of_contains fresh)
    (Laws.State.transition_started ..) (Laws.State.transition_ended ..)
  obtain ⟨_, -, queuedWritten, -⟩ := framing.written journalledBase writing
  intro key inside
  change key ∈ (written.queueBatch unit groupedKeys).queuedSignals at inside
  rw [Laws.State.queueBatch_grouped_eq] at inside
  rcases (Laws.State.mem_foldl_insert_key (batchKey unit groupedKeys) _ _ _).mp inside with old | ⟨entry, -, same⟩
  · exact .inl (queuedMid.keys.2.1 key (queuedWritten.keys.2.1 key old))
  · cases found : groupedKeys entry.2 with
    | none =>
      rw [batchKey_none found] at same
      exact .inr (.inl ⟨_, same⟩)
    | some root =>
      rw [batchKey_some found] at same
      subst same
      rcases roots _ _ found with ⟨-, _, _, _, rooted⟩ | ⟨_, _, _, -, _, -, rooted⟩
      · exact .inr (.inr (finishUnit_grouped rooted))
      · exact .inr (.inr (readyUnit_grouped rooted))

/-- **The signal-queue frame of a micro-step** whose body keeps every invariant its hooks and phases keep. -/
theorem microStep_signals {inv : Program → State → Prop} (contract : HookContract hooks hookWrites inv)
    (phases : ClosurePhases inv) (pipeline : PipelineKeeps hooks inv) (framing : Framing hooks hookWrites base)
    (based : ∀ program s, inv program s → base program s)
    {ctx : Ctx} {unit : UnitKey} {cause : Cause} {element : Option ElementId} {owner : ScopeOccurrenceId}
    {body : State → Outcome} {state after : State} (holds : inv ctx.program state) (between : Between state)
    (byBody : ∀ {pick : Pick} (keep : Program → State → Prop), HookContract hooks hookWrites keep → BodyPhases keep pick →
      keep ctx.program { state with issuing := unit, issueNext := 0 } →
      ∀ next, body { state with issuing := unit, issueNext := 0 } = .ok next → keep ctx.program next)
    (ran : microStep hooks ctx unit cause element owner body state = .ok after) :
    ∀ key ∈ after.queuedSignals, key ∈ state.queuedSignals ∨ (∃ i, key = unit.signalUnit i) ∨ groupRoot key = true := by
  obtain ⟨unrun, unseeded, -⟩ := microStep_ok ran
  have entered := phases.enterUnit _ _ _ holds unrun unseeded between
  have framed : Framed base { state with issuing := unit, issueNext := 0 } ctx.program
      { state with issuing := unit, issueNext := 0 } :=
    ⟨framing.phases.enterUnit _ _ _ (based _ _ holds) unrun unseeded between, ⟨rfl, rfl⟩,
      .refl _, .refl _, .refl _⟩
  obtain ⟨mid, ⟨_, framedMid⟩, concluded⟩ := microStep_concludes phases.toBodyPhases pipeline (framing.body _)
    (framing.pipeline _) (fun next ran => ⟨byBody _ contract phases.toBodyPhases entered next ran,
      byBody _ (framing.contract _) (framing.body _) framed next ran⟩) ran
  exact conclude_signals framing framedMid unrun concluded

/-- No compensation run's readiness is queued under any key. -/
def Unready (s : State) : Prop :=
  ∀ (key : UnitKey) scope trigger ordinal, s.queuedSignals[key]? ≠ some (.compensationReady scope trigger ordinal)

/-- **A conclusion that leaves no compensation run queues no readiness**: the hooks change no queued signal
(`Laws.State.QueuedFrom`), and a readiness in the batch is keyed only where its run stands (`conclude_ready`), which the
batch's move into the queue does not change. -/
theorem conclude_unready (framing : Framing hooks hookWrites base) {ctx : Ctx} {unit : UnitKey} {cause : Cause}
    {element : Option ElementId} {owner : ScopeOccurrenceId} {state mid after : State}
    (framedMid : Framed base { state with issuing := unit, issueNext := 0 } ctx.program mid)
    (unrun : state.transitions.contains unit = false)
    (concluded : conclude hooks ctx unit cause element owner mid = .ok after) (unready : Unready state)
    (free : ∀ key, after.slots.compensation.runMap.get? key = none) : Unready after := by
  obtain ⟨folded, written, groupedKeys, ⟨fold, writing, stands, rfl⟩⟩ := conclude_ready concluded
  obtain ⟨based', ⟨transitions, _⟩, queuedMid, -⟩ := notified_keeps (P := Framed base _ ctx.program)
    (fun _ _ _ kept ran => (framing.contract _).cancelled _ _ _ _ kept ran)
    (fun _ _ _ kept ran => ((framing.contract _).processListen _ _ _ _ _ kept ran).1) framedMid fold
  have fresh : folded.transitions.contains unit = false := by rw [transitions]; exact unrun
  let transition : Transition := folded.draft.transition cause element owner
  have journalledBase := framing.phases.journal _ folded unit transition based' (Laws.State.getElem?_of_contains fresh)
    (Laws.State.transition_started ..) (Laws.State.transition_ended ..)
  obtain ⟨_, -, queuedWritten, -⟩ := framing.written journalledBase writing
  intro key scope trigger ordinal found
  have inside := (Laws.State.allSignals_queueBatch written unit groupedKeys).subset (Laws.State.mem_allSignals_of found)
  rcases List.mem_append.mp inside with kept | batched
  · obtain ⟨old, queued⟩ := Laws.State.mem_values.mp kept
    exact unready old scope trigger ordinal (queuedMid.2.1 old _ (queuedWritten.2.1 old _ queued))
  · obtain ⟨record, stood⟩ := stands scope trigger ordinal batched
    have gone := free { scope, trigger }
    rw [show ({ written.queueBatch unit groupedKeys with issuing := .ofRoot .seed, issueNext := 0 } : State).slots =
      written.slots by rw [Laws.State.queueBatch_grouped_eq], stood] at gone
    cases gone

/-- **The signal-queue frame of every unit the kernel's own order runs** (`Laws.Step.ClosureStep`: a signal, a token, an
idle check, a join firing or the instance's completion), as `closureStep_queued` gives the token queue's. -/
theorem closureStep_signals {inv : Program → State → Prop} (contract : HookContract hooks hookWrites inv)
    (phases : ClosurePhases inv) (facts : StateFacts) (pipeline : PipelineKeeps hooks inv)
    (framing : Framing hooks hookWrites base) (based : ∀ program s, inv program s → base program s) {ctx : Ctx}
    {log : RunLog} {unit : UnitKey} {state after : State} (holds : inv ctx.program state) (between : Between state)
    (step : ClosureStep hooks ctx log unit state after) :
    ∀ key ∈ after.queuedSignals, key ∈ state.queuedSignals ∨ (∃ i, key = unit.signalUnit i) ∨ groupRoot key = true := by
  obtain ⟨unrun, unseeded⟩ := closureStep_fresh step
  have framed : Framed base { state with issuing := unit, issueNext := 0 } ctx.program
      { state with issuing := unit, issueNext := 0 } :=
    ⟨framing.phases.enterUnit _ _ _ (based _ _ holds) unrun unseeded between, ⟨rfl, rfl⟩,
      .refl _, .refl _, .refl _⟩
  obtain ⟨mid, _, _, ⟨_, ⟨_, framedMid⟩, concluded⟩⟩ := closureStep_concludes contract phases.toBodyPhases pipeline
    (framing.contract _) (framing.body _) (framing.pipeline _) facts
    (phases.enterUnit _ _ _ holds unrun unseeded between) framed step
  exact conclude_signals (ctx := settleCtx ctx log state) framing framedMid unrun concluded

/-- **`Keyed` and `Whole` along the kernel's own order**: after a unit `Laws.Step.ClosureStep` runs, every queued key is
a signal unit or a group root, and where the unit was the global minimum, an ungrouped signal, its batch is whole. With
`picks_fixed`, the kernel's next pick is offered by `enabledFixed` under `drainsFixed`: `PicksAlong`'s signal field. -/
theorem kernel_step_whole {inv : Program → State → Prop} (contract : HookContract hooks hookWrites inv)
    (phases : ClosurePhases inv) (facts : StateFacts) (pipeline : PipelineKeeps hooks inv)
    (framing : Framing hooks hookWrites base) (based : ∀ program s, inv program s → base program s) {ctx : Ctx}
    {log : RunLog} {unit : UnitKey} {state after : State} (holds : inv ctx.program state) (between : Between state)
    (keyed : Keyed state) (step : ClosureStep hooks ctx log unit state after) :
    Keyed after ∧ ∀ next, firstBreadth state.queuedSignals = some (unit, next) → Whole after (drainsFixed unit) := by
  have frame := closureStep_signals contract phases facts pipeline framing based holds between step
  have frame' : ∀ k sig, after.queuedSignals[k]? = some sig →
      (∃ sig', state.queuedSignals[k]? = some sig') ∨ (∃ i, k = unit.signalUnit i) ∨ groupRoot k = true := by
    intro k sig found
    rcases frame k (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl)) with old | own | grp
    · obtain ⟨sig', h⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp old)
      exact .inl ⟨sig', h⟩
    · exact .inr (.inl own)
    · exact .inr (.inr grp)
  have keyedAfter := keyed_step keyed frame'
  refine ⟨keyedAfter, fun next first => ?_⟩
  cases g : groupRoot unit
  · exact whole_step keyed first g frame' keyedAfter
  · intro b x sb sx _ _ dB
    simp [drainsFixed, g] at dB

end Frame

end Kernel.Proofs.Concurrency.Schedules
