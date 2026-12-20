import Kernel.Laws.Step.Waiting

/-! Scratch (K5b relation spike): the corrected closure relation that admits the kernel's default picks (B8, M14-M16),
the invariant that makes the kernel's pick an offered one (`Whole`), and the stronger waiting-completion invariant of
M16 (`Before`), with the hardest scheduling lemmas proved. -/

namespace K5bRel

open Kernel Kernel.Step Kernel.Laws.Step Kernel.Laws.State

/-! ## The relation -/

/-- A group root's key (DC30): a body's finish or a compensation run's readiness, fresh (last step) or committed
(a parentless root). -/
def grouped (k : UnitKey) : Bool :=
  match k.path with
  | .finish _ _ :: _ | .ready _ _ :: _ => true
  | _ :: _ => false
  | [] => match k.root with
    | .finish _ _ _ | .ready _ _ _ => true
    | _ => false

/-- The global breadth minimum when it is a group root: the kernel's interruption of a draining batch. -/
def rootFirst (s : State) : List Enabled :=
  match firstBreadth s.queuedSignals with
  | some (u, sig) => if grouped u then [.signal u sig (batchOf u)] else []
  | none => []

/-- **The corrected offer (fixed variant)**: `enabledUnits` under the draining batch, plus a group root that is the
global breadth minimum. -/
def enabledFixed (s : State) (d : Option UnitKey) (idle : List ScopeOccurrence) : List Enabled :=
  enabledUnits s d idle ++ rootFirst s

/-- **The corrected draining**: a group root is singleton work, after which no batch drains (M15); any other signal
drains its batch, as `ClosureUnit.draining`. -/
def drainsFixed (key : UnitKey) : Option UnitKey := if grouped key then none else some (batchOf key)

/-- **The union variant** (smallest relation holding both `choose` and the kernel): `enabledUnits` under the batch
`ClosureUnit.draining` leaves, plus the global breadth minimum when it is a group root or a group root ran last. -/
def enabledUnion (s : State) (d : Option UnitKey) (afterRoot : Bool) (idle : List ScopeOccurrence) : List Enabled :=
  enabledUnits s d idle ++
    match firstBreadth s.queuedSignals with
    | some (u, sig) => if grouped u || afterRoot then [.signal u sig (batchOf u)] else []
    | none => []

/-! ## The invariant that makes the kernel's pick an offered one -/

/-- **`Whole`**: while `B` drains, every queued member of `B` precedes, in breadth order, every queued signal outside
`B` that is not a group root. -/
def Whole (s : State) (d : Option UnitKey) : Prop :=
  ∀ b x sb sx, s.queuedSignals[b]? = some sb → s.queuedSignals[x]? = some sx → d = some (batchOf b) →
    batchOf x ≠ batchOf b → grouped x = false → UnitKey.breadth.val b x = .lt

/-- Every queued key is a signal unit or a group root (`Keyed`). -/
def Keyed (s : State) : Prop :=
  ∀ k sig, s.queuedSignals[k]? = some sig → grouped k = true ∨ ∃ (p : UnitKey) (i : Nat), k = p.signalUnit i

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
  cases g : grouped u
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
      simp only [Enabled.batch?, beq_iff_eq, Option.some.injEq] at nxBatch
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

theorem breadth_shallower {a x : UnitKey} (shallower : a.path.length < x.path.length) : UnitKey.breadth.val a x = .lt := by
  rw [UnitKey.breadth_eq]
  have : compare a.path.length x.path.length = .lt := Nat.compare_eq_lt.mpr shallower
  simp [compareLex, compareOn, this, Ordering.then]

theorem not_grouped_push {p : UnitKey} {i : Nat} : grouped (p.signalUnit i) = false := by
  simp [grouped]

theorem eq_push_of_parent {b P : UnitKey} {st : UnitStep} (up : b.parent? = some (P, st)) : b = P.push st := by
  unfold UnitKey.parent? at up
  split at up
  · cases up
  · rename_i st' rest same
    simp only [Option.some.injEq, Prod.mk.injEq] at up
    obtain ⟨hP, rfl⟩ := up
    subst hP
    refine UnitKey.ext ?_ ?_
    · rfl
    · simpa using same

/-- **`Whole` after a signal unit**: once the kernel runs the global breadth minimum `g`, an ungrouped signal, its batch
precedes every ungrouped signal outside it, whatever drained before. Needs only that every key the unit leaves queued
was queued before, is one of `g`'s own signals or a group root (the queue frame, `Frame.lean`), and `Keyed` after it:
a parentless member is a root at depth zero, before every ungrouped key. -/
theorem whole_step {s t : State} {g : UnitKey} {sg : Signal} (keyed : Keyed s)
    (next : firstBreadth s.queuedSignals = some (g, sg)) (ungrouped : grouped g = false)
    (frame : ∀ k sig, t.queuedSignals[k]? = some sig →
      (k ≠ g ∧ ∃ sig', s.queuedSignals[k]? = some sig') ∨ (∃ i, k = g.signalUnit i) ∨ grouped k = true)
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
    unfold batchOf at dB
    split at dB
    · rename_i parent step up
      exact ⟨step, dB ▸ eq_push_of_parent up⟩
    · rename_i none_
      unfold UnitKey.parent? at none_
      split at none_
      · rename_i same; exact absurd same bp
      · cases none_
  have xOutside : ∀ step, x ≠ P.push step := by
    intro step same
    apply outside
    rw [same]
    unfold batchOf
    rw [UnitKey.parent?_push]
  rcases frame x sx xq with ⟨xg, sx', xs⟩ | ⟨i, rfl⟩ | grp
  · -- an old signal: `g` precedes it, so every sibling of `g` does
    exact sibling_before xOutside (firstBreadth_least next xs xg)
  · -- one of `g`'s own signals: deeper than every sibling of `g`
    apply breadth_shallower
    simp [UnitKey.signalUnit, UnitKey.push]
  · rw [xUngrouped] at grp; cases grp

/-- `Keyed` after any unit whose new keys are its own signals or group roots. -/
theorem keyed_step {s t : State} {unit : UnitKey} (keyed : Keyed s)
    (frame : ∀ k sig, t.queuedSignals[k]? = some sig →
      (∃ sig', s.queuedSignals[k]? = some sig') ∨ (∃ i, k = unit.signalUnit i) ∨ grouped k = true) : Keyed t := by
  intro k sig q
  rcases frame k sig q with ⟨sig', old⟩ | ⟨i, rfl⟩ | grp
  · exact keyed k sig' old
  · exact .inr ⟨unit, i, rfl⟩
  · exact .inl grp

/-! ## M16: the stronger waiting-completion invariant -/

/-- **`Before`** (M16, the reviewer-agreed invariant): every queued signal before the completion at `k` in breadth order
is a `write` keyed below the root of `k`'s batch, in that batch, and no group root. -/
def Before (s : State) (k : UnitKey) : Prop :=
  ∀ k' sig, s.queuedSignals[k']? = some sig → k' ≠ k → UnitKey.breadth.val k' k = .lt →
    batchOf k' = batchOf k ∧ k' ≠ batchOf k ∧ grouped k' = false ∧ ∃ scope writes rule, sig = .write scope writes rule

/-- `Pending` supplemented: the item, `Shape` (which `enabled_write` reads for `choose`) and `Before` (which the kernel's
pick reads). -/
def PendingPlus (waits : Work → Bool) (program : Program) (s : State) (d : Option UnitKey) : Prop :=
  ∀ k o, CompletionAt s k o → WaitingTask waits program s o → HoldsItem s o ∧ Shape s d k ∧ Before s k

/-- (C) from `Before` alone: two queued completions in `Before` share their key, the earlier being no `write`. -/
theorem before_unique {s : State} {k k' : UnitKey} {o o' : OccurrenceId} (queued : CompletionAt s k o)
    (queued' : CompletionAt s k' o') (before : Before s k) (before' : Before s k') : k = k' := by
  apply Classical.byContradiction
  intro apart
  obtain ⟨_, _, _, found⟩ := queued
  obtain ⟨_, _, _, found'⟩ := queued'
  rcases UnitKey.breadth_total apart with lt | lt
  · obtain ⟨_, _, _, _, _, _, isWrite⟩ := before' k _ found apart lt
    cases isWrite
  · obtain ⟨_, _, _, _, _, _, isWrite⟩ := before k' _ found' (Ne.symm apart) lt
    cases isWrite

/-- **`enabled_write`'s production counterpart**: while a completion waits at `k` in `Before`, the kernel's pick
(`firstBreadth`) under another key is a `write` of `k`'s batch, keyed below its root. -/
theorem prod_write {s : State} {k g : UnitKey} {o : OccurrenceId} {sg : Signal} (queued : CompletionAt s k o)
    (before : Before s k) (next : firstBreadth s.queuedSignals = some (g, sg)) (other : g ≠ k) :
    (∃ scope writes rule, sg = .write scope writes rule) ∧ batchOf g = batchOf k ∧ g ≠ batchOf k ∧ grouped g = false := by
  obtain ⟨_, _, _, found⟩ := queued
  obtain ⟨batch, below, ungrouped, isWrite⟩ :=
    before g sg (firstBreadth_mem next) other (firstBreadth_least next found (Ne.symm other))
  exact ⟨isWrite, batch, below, ungrouped⟩

/-- **The corrected relation's offers while a completion waits**: an offered unit under another key is a `write` of
`k`'s batch; `enabled_write` covers `enabledUnits`, and `Before` rules out the group root. -/
theorem fixed_write {hooks : Hooks} {ctx : Ctx} {s after : State} {d : Option UnitKey} {idle : List ScopeOccurrence}
    {e : Enabled} {key k : UnitKey} {o : OccurrenceId} (queued : CompletionAt s k o) (shape : Shape s d k)
    (before : Before s k) (enabled : e ∈ enabledFixed s d idle)
    (ran : runEnabled hooks ctx e s = .ok (key, after)) (other : k ≠ key) :
    (∃ scope writes writer, e = .signal key (.write scope writes writer) (batchOf key)) ∧ batchOf key = batchOf k ∧
      key ≠ batchOf k := by
  unfold enabledFixed at enabled
  rcases List.mem_append.mp enabled with listed | root
  · exact enabled_write queued shape listed ran other
  · unfold rootFirst at root
    cases next : firstBreadth s.queuedSignals with
    | none => rw [next] at root; cases root
    | some pair =>
      obtain ⟨u, sig⟩ := pair
      rw [next] at root
      cases g : grouped u
      · simp [g] at root
      · simp only [g, ↓reduceIte, List.mem_singleton] at root
        subst root
        obtain ⟨keyEq, -⟩ := runEnabled_signal ran
        subst keyEq
        obtain ⟨-, -, -, ungrouped⟩ := prod_write queued before next (Ne.symm other)
        rw [g] at ungrouped
        cases ungrouped

/-- A key's batch is no deeper than the key, and strictly shallower when the key has a parent. -/
theorem batch_depth (k : UnitKey) : (batchOf k).path.length ≤ k.path.length ∧
    (batchOf k ≠ k → (batchOf k).path.length + 1 = k.path.length) := by
  unfold batchOf
  split
  · rename_i P st up
    rw [eq_push_of_parent up]
    simp
  · exact ⟨Nat.le_refl _, fun h => absurd rfl h⟩

/-- **A `write` keeps `Before`**: what it queues is keyed below it, deeper than the completion, and the rest was queued. -/
theorem before_write {s after : State} {k g : UnitKey} (before : Before s k) (leaves : WriteLeaves g s after)
    (batch : batchOf g = batchOf k) (below : g ≠ batchOf k) : Before after k := by
  intro k' sig found apart lt
  rcases leaves.found k' sig found with ⟨_, old⟩ | ⟨keyed, _⟩
  · exact before k' sig old apart lt
  · exfalso
    -- `g` has a parent (its batch is not itself), so `k'` is one of `g`'s steps: deeper than `k`
    have gParent : batchOf g ≠ g := fun same => below (batch ▸ same.symm)
    have gDepth := (batch_depth g).2 gParent
    have k'Parent : batchOf k' ≠ k' := by
      intro same
      rw [same] at keyed
      subst keyed
      exact gParent same
    have k'Depth := (batch_depth k').2 k'Parent
    rw [keyed] at k'Depth
    have kDepth : k.path.length ≤ (batchOf k).path.length + 1 := by
      by_cases kp : batchOf k = k
      · rw [kp]; omega
      · have := (batch_depth k).2 kp; omega
    rw [← batch] at kDepth
    exact breadth_asymm lt (breadth_shallower (by omega))

/-- **`Before` where the closure starts** (the input's micro-step, no batch draining): `Shape` under `none` puts every
other queued signal in `k`'s batch, after it or a `write` below the batch's root before it; the input's batch keys its
writes as its own signals (`GroupsRoots`: group roots key completions and readinesses only), so none is a group root. -/
theorem before_of_shape_start {s : State} {k : UnitKey} (shape : Shape s none k)
    (writesUngrouped : ∀ k' scope writes rule, s.queuedSignals[k']? = some (.write scope writes rule) → grouped k' = false) :
    Before s k := by
  intro k' sig found apart lt
  rcases shape k' sig found apart with ⟨same, later | ⟨_, below, scope, writes, rule, rfl⟩⟩ | ⟨_, dk⟩
  · exact absurd lt (breadth_asymm later)
  · exact ⟨same, below, writesUngrouped k' scope writes rule found, scope, writes, rule, rfl⟩
  · cases dk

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

end K5bRel

#print axioms K5bRel.picks_fixed
#print axioms K5bRel.whole_step
#print axioms K5bRel.fixed_write
#print axioms K5bRel.before_write
#print axioms K5bRel.before_unique
