module

public import Due
public import Kernel.Laws.Flow.Walk

/-! # Spike (K5b, third step): an Escalation thrower's leave stands alone

A throw Event queues its raise alone. The raise's unit `u` queues the catcher (`u.signalUnit 0`) and then the thrower's leave
(`u.signalUnit 1`), unless the catcher interrupts. A token runs only where no signal is queued, so all that is queued then hangs below `u`.
Under `due` the catcher runs first, since it is earlier in their batch, and everything the catcher queues waits for the batch to end. So the
leave is never beside another unit, and no exchange that involves it is owed. This speaks of the keys in one queue, not of every state. -/

@[expose] public section

namespace K5bDue

open Kernel Kernel.Step Kernel.Laws.Step Kernel.Laws.State Kernel.Proofs.Concurrency.Schedules K5bStrands

variable {s t : State} {u v : UnitKey}

/-- All queued signals hang strictly below `u`, and none is a group root: no loop's finish waits to cut in. -/
structure Strand (u : UnitKey) (s : State) : Prop where
  below : ∀ (k : UnitKey) sig, s.queuedSignals[k]? = some sig → Below u k ∧ u ≠ k
  plain : ∀ (k : UnitKey) sig, s.queuedSignals[k]? = some sig → groupRoot k = false

/-- What hangs strictly below `u` was queued by `u` or by a unit below it. -/
theorem below_batch {k : UnitKey} (below : Below u k) (other : u ≠ k) : Below u (batchOf k) := by
  rcases batchOf_cases k with ⟨-, same⟩ | ⟨step, same⟩
  · rw [same]; exact below
  · rw [same] at below
    exact below.of_push.resolve_left fun self => other (self.trans same.symm)

/-- **A token or an idle check is due only where no signal is queued.** -/
theorem due_silent {e : Enabled} (due : Due s e) (signalless : ∀ k sig b, e ≠ .signal k sig b) (k : UnitKey) : s.queuedSignals[k]? = none := by
  cases queued : s.queuedSignals[k]? with
  | none => rfl
  | some sig =>
    obtain ⟨p, _, same⟩ := (enabled_heads (d := none) (idle := idleChecks s) queued).1 _ due.1
    exact absurd same (signalless _ _ _)

/-- **Beside a queued signal of `u`'s own batch only an earlier one of that batch is due**, where all that is queued hangs below `u`. -/
theorem due_batch (strand : Strand u s) {i : Nat} {own : Signal} (queued : s.queuedSignals[u.signalUnit i]? = some own) {e : Enabled} (due : Due s e) :
    ∃ k sig, e = .signal k sig u ∧ s.queuedSignals[k]? = some sig ∧ batchOf k = u ∧ (k = u.signalUnit i ∨ UnitKey.breadth.val k (u.signalUnit i) = .lt) := by
  obtain ⟨⟨k, sig⟩, inside, rfl⟩ := (enabled_heads (d := none) (idle := idleChecks s) queued).1 _ due.1
  have found : s.queuedSignals[k]? = some sig := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp ((headsOf_spec s).within _ inside)
  obtain ⟨below, other⟩ := strand.below k sig found
  have batch : batchOf k = u := Classical.byContradiction fun apart =>
    due.2 k sig _ rfl _ own queued (strand.plain _ _ queued)
      ⟨by rw [batchOf_signalUnit]; exact below_batch below other, by rw [batchOf_signalUnit]; exact fun same => apart same.symm⟩
  refine ⟨k, sig, by rw [batch], found, batch, ?_⟩
  by_cases same : k = u.signalUnit i
  · exact .inl same
  · exact .inr ((UnitKey.breadth_total same).resolve_right
      ((headsOf_spec s).least _ inside _ (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr queued) (by rw [batchOf_signalUnit]; exact batch.symm)))

/-- What a unit leaves where it was the only signal queued hangs below it. -/
theorem strand_first (sole : ∀ (k : UnitKey) sig, s.queuedSignals[k]? = some sig → k = u) (leaves : Leaves s t u)
    (plain : ∀ (k : UnitKey) sig, t.queuedSignals[k]? = some sig → groupRoot k = false) : Strand u t where
  below k sig queued := by
    rcases leaves k sig queued with ⟨other, _, old⟩ | ⟨i, rfl⟩ | grouped
    · exact absurd (sole k _ old) other
    · exact ⟨.push _ _, ne_push u _⟩
    · rw [plain k sig queued] at grouped; cases grouped
  plain := plain

/-- A unit below `u` keeps the strand. -/
theorem Strand.next (strand : Strand u s) {a : UnitKey} (below : Below u a) (leaves : Leaves s t a)
    (plain : ∀ (k : UnitKey) sig, t.queuedSignals[k]? = some sig → groupRoot k = false) : Strand u t where
  below k sig queued := by
    rcases leaves k sig queued with ⟨_, _, old⟩ | ⟨i, rfl⟩ | grouped
    · exact strand.below k _ old
    · refine ⟨below.trans (.push _ _), fun same => ?_⟩
      have := below.2.length_le
      have := congrArg (·.path.length) same
      simp [UnitKey.signalUnit, UnitKey.push] at this
      omega
    · rw [plain k sig queued] at grouped; cases grouped
  plain := plain

/-- **An Escalation thrower's leave stands alone.** The raise `u` was the only signal queued, and its unit left the catcher and the leave. Then
nothing but the catcher is due, and once the catcher has run, nothing but the leave. -/
theorem leave_alone {r : State} {caught leave : Signal}
    (sole : ∀ (k : UnitKey) sig, r.queuedSignals[k]? = some sig → k = u) (raised : Leaves r s u)
    (plain : ∀ (k : UnitKey) sig, s.queuedSignals[k]? = some sig → groupRoot k = false)
    (catcher : s.queuedSignals[u.signalUnit 0]? = some caught)
    (ran : Leaves s t (u.signalUnit 0)) (plain' : ∀ (k : UnitKey) sig, t.queuedSignals[k]? = some sig → groupRoot k = false)
    (waits : t.queuedSignals[u.signalUnit 1]? = some leave) :
    (∀ e, Due s e → e = .signal (u.signalUnit 0) caught u) ∧ ∀ e, Due t e → e = .signal (u.signalUnit 1) leave u := by
  have strand := strand_first sole raised plain
  have own : ∀ {k : UnitKey} {sig}, s.queuedSignals[k]? = some sig → batchOf k = u → ∃ i, k = u.signalUnit i := fun {k _} queued batch => by
    rcases raised k _ queued with ⟨other, _, old⟩ | made | grouped
    · exact absurd (sole k _ old) other
    · exact made
    · rw [plain k _ queued] at grouped; cases grouped
  have earlier : ∀ {i j : Nat}, UnitKey.breadth.val (u.signalUnit i) (u.signalUnit j) = .lt → i < j := fun {i j} lt => by
    have order := (UnitKey.breadth_siblings u (.signal i) (.signal j)).symm.trans lt
    rw [UnitKey.compare_signal] at order
    exact Nat.compare_eq_lt.mp order
  constructor
  · intro e due
    obtain ⟨k, sig, rfl, queued, batch, first⟩ := due_batch strand catcher due
    obtain ⟨i, rfl⟩ := own queued batch
    have zero : i = 0 := by
      rcases first with same | lt
      · exact Classical.byContradiction fun other => by
          have := congrArg (·.path) same; simp at this; exact other this
      · exact absurd (earlier lt) (Nat.not_lt_zero _)
    subst zero
    rw [catcher] at queued; cases queued; rfl
  · intro e due
    obtain ⟨k, sig, rfl, queued, batch, first⟩ := due_batch (strand.next (.push _ _) ran plain') waits due
    rcases first with rfl | lt
    · rw [waits] at queued; cases queued; rfl
    · rcases ran k sig queued with ⟨other, _, old⟩ | ⟨i, rfl⟩ | grouped
      · obtain ⟨i, rfl⟩ := own old batch
        have := earlier lt
        have zero : i = 0 := by omega
        subst zero; exact absurd rfl other
      · rw [batchOf_signalUnit] at batch; exact absurd batch.symm (ne_push u _)
      · rw [plain' k sig queued] at grouped; cases grouped

/-! ## Beside another strand

The leave still changes places with units of a strand that parted before the thrower began. That strand is apart from the one that entered
the thrower, whose account exposes the thrower although it is an Event, since it *begins* it. -/

/-- **What a unit begins, it exposes**, an Event too. -/
theorem entered_exposed {program : Program} {unit : Laws.Flow.WorkUnit} {thrower : Element} (enters : Laws.Flow.Shared program unit (.enters thrower)) :
    (unit.account program).exposed thrower.header.id := .inl ⟨thrower, rfl, .inl enters⟩

/-- No region of work that admission keeps apart from the unit that began the thrower removes the thrower. -/
theorem thrower_kept {program : Program} {unit : Laws.Flow.WorkUnit} {other : Laws.Flow.Account} {thrower : Element}
    (enters : Laws.Flow.Shared program unit (.enters thrower)) (apart : ¬ Laws.Flow.Interferes program other (unit.account program))
    {region : Laws.Flow.Region} (withdraws : other.withdraws region) : ¬ Laws.Flow.MayRemove program region thrower.header.id :=
  fun removes => apart (.inl ⟨region, _, withdraws, entered_exposed enters, removes⟩)

end K5bDue
