import Kernel.Proofs.Concurrency.EqualComposed

/-! # Spike (K5b rootless calibration): bursts a group root may preempt

The closure relation offers a queued group root that is the global breadth minimum beside a draining batch and drains no batch
after it (`rootFirst`, `ClosureUnit.draining`). So the two orders of a root and a batch head end in one state under two drainings:
after the head the batch still drains, after the root nothing does, and the one offers less than the other. `Duel'` asks of two
bursts that are over only that one offer contain the other, either way, and that both offer something or neither; a complete
schedule then passes between them, by its first unit where the target offers more (`widened`) and by any unit the target
offers where it offers less, which the induction runs (`narrowed`). `completes_any'` is `completes_any` with that one
step changed. -/

namespace K5bRootless.Preempt

open Kernel.Proofs.Concurrency.Equal.Confluent

variable {σ α δ : Type} {S : System σ α δ}

/-- **Two bursts that may start in `s`, by `x` and by `y`, commute**, where once both are over one offer contains the other. -/
structure Duel' (S : System σ α δ) (d : δ) (s : σ) (x y : α) (mixed : σ → Prop) (mine theirs : σ → α → Prop) (rested rested' : σ → Prop) : Prop where
  start : mixed s
  first : mine s x
  second : theirs s y
  one : Side S d s mixed mine theirs rested rested'
  other : Side S d s mixed theirs mine rested' rested
  meets : ∀ {us a vs b m}, us ≠ [] → vs ≠ [] → Goes S d s us a → Goes S d s vs b → Burst S mine s us a → Burst S theirs s vs b → rested a → rested' b →
    Burst S mine b us m → Burst S theirs a vs m →
    ((∀ u, S.enabled (after S (after S d us) vs) u m → S.enabled (after S (after S d vs) us) u m) ∨
      (∀ u, S.enabled (after S (after S d vs) us) u m → S.enabled (after S (after S d us) vs) u m)) ∧
    ((∃ u, S.enabled (after S (after S d us) vs) u m) ↔ (∃ u, S.enabled (after S (after S d vs) us) u m))

/-- A complete schedule holds where more is offered: its first unit is offered there too. -/
theorem widened {d d' : δ} {s e : σ} {n : Nat} (wide : ∀ u, S.enabled d u s → S.enabled d' u s)
    (nonempty : (∃ u, S.enabled d' u s) → ∃ u, S.enabled d u s) (complete : Completes S d s n e) : Completes S d' s n e := by
  cases complete with
  | done none_ => exact .done fun u enabled => by obtain ⟨u', enabled'⟩ := nonempty ⟨u, enabled⟩; exact none_ u' enabled'
  | step enabled ran rest => exact .step (wide _ enabled) ran rest

/-- A complete schedule holds where less is offered, given that every unit offered where more is starts one as long. -/
theorem narrowed {d d' : δ} {s e : σ} {n : Nat} (narrow : ∀ u, S.enabled d' u s → S.enabled d u s)
    (nonempty : (∃ u, S.enabled d u s) → ∃ u, S.enabled d' u s)
    (any : ∀ {y}, S.enabled d y s → ∃ k t, n = k + 1 ∧ S.run y s = some t ∧ Completes S (S.drains y) t k e) (complete : Completes S d s n e) :
    Completes S d' s n e := by
  cases complete with
  | done none_ => exact .done fun u enabled => none_ u (narrow u enabled)
  | step enabled _ _ =>
    obtain ⟨u, enabled'⟩ := nonempty ⟨_, enabled⟩
    obtain ⟨k, t, same, ran, rest⟩ := any (narrow u enabled')
    exact same ▸ .step enabled' ran rest

/-- **One complete schedule decides every other.** Where bursts that may start together commute, each unit enabled beside a complete
schedule runs, and what it leaves has a complete schedule one unit shorter with the same end. -/
theorem completes_any' {good : δ → σ → Prop} (keeps : ∀ {d u s m}, good d s → S.enabled d u s → S.run u s = some m → good (S.drains u) m)
    (duels : ∀ {d s x y}, good d s → S.enabled d x s → S.enabled d y s → x ≠ y →
      ∃ mixed mine theirs rested rested', Duel' S d s x y mixed mine theirs rested rested') :
    ∀ (n : Nat) {d : δ} {s e : σ}, good d s → Completes S d s n e → ∀ {y}, S.enabled d y s →
      ∃ k t, n = k + 1 ∧ S.run y s = some t ∧ Completes S (S.drains y) t k e := by
  have along : ∀ {d s us t}, good d s → Goes S d s us t → good (after S d us) t := by
    intro d s us t at_ goes
    induction goes with
    | nil => exact at_
    | snoc _ enabled ran ih => rw [after_snoc]; exact keeps ih enabled ran
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro d s e at_ complete y enabledY
    cases complete with
    | done none_ => exact absurd enabledY (none_ y)
    | @step _ x _ m n' _ enabledX ranX rest =>
    by_cases same : x = y
    · subst same; exact ⟨n', m, rfl, ranX, rest⟩
    obtain ⟨mixed, mine, theirs, rested, rested', duel⟩ := duels at_ enabledX enabledY same
    -- The burst of `x`, read off the complete schedule.
    have burst : ∀ (k : Nat) {us a}, us ≠ [] → Own S mine rested d s us a → Completes S (after S d us) a k e →
        ∃ xs a' k', xs ≠ [] ∧ Own S mine rested d s xs a' ∧ rested a' ∧ Completes S (after S d xs) a' k' e ∧ xs.length + k' = us.length + k := by
      intro k
      induction k with
      | zero =>
        intro us a some_ own complete
        by_cases over : rested a
        · exact ⟨us, a, 0, some_, own, over, complete, rfl⟩
        · obtain ⟨⟨u, enabled⟩, _⟩ := duel.one.holds some_ own.goes own.burst over
          cases complete with
          | done none_ => exact absurd enabled (none_ u)
      | succ k ihk =>
        intro us a some_ own complete
        by_cases over : rested a
        · exact ⟨us, a, k + 1, some_, own, over, complete, rfl⟩
        · cases complete with
          | @step _ u _ m _ _ enabled ran rest =>
            obtain ⟨xs, a', k', facts⟩ := ihk (us := us ++ [u]) (by simp)
              (own.snoc (.inr over) enabled ((duel.one.holds some_ own.goes own.burst over).2 u enabled) ran) (by rw [after_snoc]; exact rest)
            exact ⟨xs, a', k', facts.1, facts.2.1, facts.2.2.1, facts.2.2.2.1, by have := facts.2.2.2.2; simp at this; omega⟩
    obtain ⟨xs, a, k, someX, ownX, over, completeA, length⟩ := burst n' (us := [x]) (by simp)
      (.snoc (us := []) .nil (.inl rfl) enabledX duel.first ranX) (by simpa [after] using rest)
    have length : xs.length + k = n' + 1 := by simp at length; omega
    have positive : 0 < xs.length := List.length_pos_iff.mpr someX
    have goodA := along at_ ownX.goes
    -- The other burst, grown beside the complete schedule until it is over.
    have grown : ∀ (j : Nat) {ys b v}, ys ≠ [] → Own S theirs rested' d s ys b → Burst S mine b xs v → Goes S (after S d xs) a ys v → Burst S theirs a ys v →
        Completes S (after S (after S d xs) ys) v j e → j < n' + 1 → Completes S (after S d ys) b (xs.length + j) e := by
      intro j
      induction j using Nat.strongRecOn with
      | ind j ihj =>
        intro ys b v someY ownY acrossX goesA acrossY complete less
        have mixedB := duel.other.mixes ownY.burst duel.start
        by_cases ended : rested' b
        · -- The other burst is over, so the first may follow it.
          obtain ⟨v', goes, along', _⟩ := duel.other.follows duel.start duel.one.keeps someY ownY ended ownX
          obtain rfl : v = v' := Option.some.inj (acrossX.ends.symm.trans along'.ends)
          refine goes.completes ?_
          obtain ⟨sub, nonempty⟩ := duel.meets someX someY ownX.goes ownY.goes ownX.burst ownY.burst over ended acrossX acrossY
          rcases sub with wide | narrow
          · exact widened wide nonempty.mpr complete
          · exact narrowed narrow nonempty.mp (fun enabled => ih j (by omega) (along goodA goesA) complete enabled) complete
        · obtain ⟨⟨z, enabledZ⟩, only⟩ := duel.other.holds someY ownY.goes ownY.burst ended
          have ownZ := only z enabledZ
          have enabledZ' := duel.one.lifts someX (.inr ended) ownX.goes ownX.burst over ownY.goes ownY.burst acrossX acrossY ownZ enabledZ
          obtain ⟨j', v', rfl, ranZ', complete'⟩ := ih j (by omega) (along goodA goesA) complete enabledZ'
          obtain ⟨stands, fails, strip⟩ := duel.one.strips acrossX mixedB ownZ
          cases ranZ : S.run z b with
          | none => rw [fails ranZ] at ranZ'; cases ranZ'
          | some b' =>
            obtain ⟨v'', ranV, acrossX'⟩ := strip b' ranZ
            rw [ranZ'] at ranV; cases ranV
            have next := ihj j' (by omega) (ys := ys ++ [z]) (by simp) (ownY.snoc (.inr ended) enabledZ ownZ ranZ) acrossX'
              (goesA.snoc enabledZ' ranZ') (acrossY.snoc stands ranZ') (by rw [after_snoc]; exact complete') (by omega)
            rw [after_snoc] at next
            exact .step enabledZ ranZ next
    have enabledY' := duel.one.lifts someX (.inl rfl) ownX.goes ownX.burst over .nil .nil ownX.burst .nil duel.second enabledY
    obtain ⟨k', v, rfl, ranY', complete'⟩ := ih k (by omega) goodA completeA enabledY'
    obtain ⟨stands, fails, strip⟩ := duel.one.strips ownX.burst duel.start duel.second
    cases ranY : S.run y s with
    | none => rw [fails ranY] at ranY'; cases ranY'
    | some t =>
      obtain ⟨v', ranV, acrossX⟩ := strip t ranY
      rw [ranY'] at ranV; cases ranV
      have next := grown k' (ys := [y]) (by simp) (.snoc (us := []) .nil (.inl rfl) enabledY duel.second ranY) acrossX
        (.snoc (us := []) .nil enabledY' ranY') (.snoc (us := []) .nil stands ranY') (by simpa [after] using complete') (by omega)
      exact ⟨xs.length + k', t, by omega, rfl, by simpa [after] using next⟩

/-- **Two complete schedules from one state end in one state**, after as many units, and none fails. -/
theorem completes_one' {good : δ → σ → Prop} (keeps : ∀ {d u s m}, good d s → S.enabled d u s → S.run u s = some m → good (S.drains u) m)
    (duels : ∀ {d s x y}, good d s → S.enabled d x s → S.enabled d y s → x ≠ y →
      ∃ mixed mine theirs rested rested', Duel' S d s x y mixed mine theirs rested rested') :
    ∀ {n : Nat} {d : δ} {s e : σ}, good d s → Completes S d s n e →
      (∀ {us t}, Goes S d s us t → (∀ u, S.enabled (after S d us) u t → S.run u t ≠ none) ∧ ((∀ u, ¬ S.enabled (after S d us) u t) → t = e)) := by
  intro n d s e at_ complete us t goes
  suffices ∃ k, Completes S (after S d us) t k e ∧ good (after S d us) t by
    obtain ⟨k, rest, at'⟩ := this
    refine ⟨fun u enabled failed => ?_, fun none_ => ?_⟩
    · obtain ⟨_, _, _, ran, _⟩ := completes_any' keeps duels k at' rest enabled
      rw [failed] at ran; cases ran
    · cases rest with
      | done => rfl
      | step enabled => exact absurd enabled (none_ _)
  induction goes with
  | nil => exact ⟨n, complete, at_⟩
  | snoc _ enabled ran ih =>
    obtain ⟨k, rest, at'⟩ := ih
    obtain ⟨k', t', _, ran', rest'⟩ := completes_any' keeps duels k at' rest enabled
    rw [ran] at ran'; cases ran'
    exact ⟨k', by rw [after_snoc]; exact ⟨rest', keeps at' enabled ran⟩⟩

end K5bRootless.Preempt

/-! # Spike (K5b rootless calibration): a group root against the head of a draining batch

The corrected relation offers a queued group root `r`, the global breadth minimum, beside the head `h` of the batch that drains
(`rootFirst`); a compensation run's readiness does so beside the rest of a batch of handler begins (probe `c-deep`). Each is a
burst of one unit, over once its signal is off the queue. After `h` the batch still drains; after `r` nothing does, so the two
orders end in one state offering one set within the other (`Duel'.meets`). What the two units owe of themselves is taken as
premises: the square they make either way (`cell`, `cell'`, what `kinds_commute` gives from two `Owed` records), that each run takes its own signal off
the queue, and that each leaves the other offered (`heads`, `rooted`). -/

namespace K5bRootless.RootHead

open Kernel Kernel.Step Kernel.Proofs.Concurrency Kernel.Proofs.Concurrency.Equal K5bRootless.Preempt
open Kernel.Proofs.Concurrency.Equal.Confluent (Goes Burst Side after)

/-- One unit's burst: the signal unit itself, while its signal stands queued. -/
def Lone (k : UnitKey) (sig : Signal) (m : State) (u : Act) : Prop := u = .unit (.signal k sig (batchOf k)) ∧ m.queuedSignals[k]? = some sig

/-- The one unit has run: its signal is off the queue. -/
def Gone (k : UnitKey) (m : State) : Prop := m.queuedSignals[k]? = none

theorem enabled_widen {s : State} {d : Option UnitKey} {idle : List ScopeOccurrence} {e : Enabled}
    (member : e ∈ enabledUnits s d idle) : e ∈ enabledUnits s none idle := by
  by_cases signalled : ∃ (k : UnitKey) (signal : Signal), s.queuedSignals[k]? = some signal
  · obtain ⟨_, _, queued⟩ := signalled
    obtain ⟨key, signal, rfl, head, _⟩ := (mem_enabled_signal queued).mp member
    exact (mem_enabled_signal queued).mpr ⟨key, signal, rfl, head, fun _ same => by cases same⟩
  · have quiet : ∀ k : UnitKey, s.queuedSignals[k]? = none := fun k => by
      cases queued : s.queuedSignals[k]? with
      | none => rfl
      | some signal => exact absurd ⟨k, signal, queued⟩ signalled
    exact (mem_enabled_rest quiet).mpr ((mem_enabled_rest quiet).mp member)

theorem enabled_nil {s : State} {d : Option UnitKey} {idle : List ScopeOccurrence} :
    enabledUnits s d idle = [] ↔ enabledUnits s none idle = [] := by
  constructor
  · intro empty
    by_cases signalled : ∃ (k : UnitKey) (signal : Signal), s.queuedSignals[k]? = some signal
    · obtain ⟨_, _, queued⟩ := signalled
      exact absurd empty (Laws.Step.enabled_heads (d := d) (idle := idle) queued).2.1
    · have quiet : ∀ k : UnitKey, s.queuedSignals[k]? = none := fun k => by
        cases queued : s.queuedSignals[k]? with
        | none => rfl
        | some signal => exact absurd ⟨k, signal, queued⟩ signalled
      exact List.eq_nil_iff_forall_not_mem.mpr fun e member =>
        List.eq_nil_iff_forall_not_mem.mp empty e ((mem_enabled_rest quiet).mpr ((mem_enabled_rest quiet).mp member))
  · intro empty
    exact List.eq_nil_iff_forall_not_mem.mpr fun e member => List.eq_nil_iff_forall_not_mem.mp empty e (enabled_widen member)

/-- What drains offers, nothing draining offers too. -/
theorem act_widen {ctx : Ctx} {d : Option UnitKey} {act : Act} {s : State} (enabled : actEnabled Registry.hooks ctx d act s) :
    actEnabled Registry.hooks ctx none act s := by
  obtain ⟨running, enabled⟩ := enabled
  refine ⟨running, ?_⟩
  cases act with
  | unit work =>
    rcases List.mem_append.mp enabled with listed | rooted
    · exact List.mem_append_left _ (enabled_widen listed)
    · exact List.mem_append_right _ rooted
  | round => exact ⟨enabled_nil.mp enabled.1, enabled.2⟩
  | finish => exact ⟨enabled_nil.mp enabled.1, enabled.2⟩

/-- Where nothing draining offers something, a draining batch offers something too. -/
theorem act_some {ctx : Ctx} {d : Option UnitKey} {s : State} (some_ : ∃ u, actEnabled Registry.hooks ctx none u s) :
    ∃ u, actEnabled Registry.hooks ctx d u s := by
  obtain ⟨act, running, enabled⟩ := some_
  cases act with
  | unit work =>
    by_cases empty : enabledUnits s d (idleChecks s) = []
    · rcases List.mem_append.mp enabled with listed | rooted
      · exact absurd (enabled_nil.mp empty) (List.ne_nil_of_mem listed)
      · exact ⟨.unit work, running, List.mem_append_right _ rooted⟩
    · obtain ⟨work', member⟩ := List.exists_mem_of_ne_nil _ empty
      exact ⟨.unit work', running, List.mem_append_left _ member⟩
  | round => exact ⟨.round, running, enabled_nil.mpr enabled.1, enabled.2⟩
  | finish => exact ⟨.finish, running, enabled_nil.mpr enabled.1, enabled.2⟩

theorem lone_gone {ctx : Ctx} {k : UnitKey} {sig : Signal} (erases : ∀ {m a}, actRun Registry.hooks ctx (.unit (.signal k sig (batchOf k))) m = some a → Gone k a)
    {b a : State} {us : List Act} (burst : Burst (reg ctx) (Lone k sig) b us a) (some_ : us ≠ []) : Gone k a := by
  cases burst with
  | nil => exact absurd rfl some_
  | snoc _ own ran => obtain ⟨rfl, -⟩ := own; exact erases ran

theorem lone_one {ctx : Ctx} {k : UnitKey} {sig : Signal} (erases : ∀ {m a}, actRun Registry.hooks ctx (.unit (.signal k sig (batchOf k))) m = some a → Gone k a)
    {b a : State} {us : List Act} (burst : Burst (reg ctx) (Lone k sig) b us a) (some_ : us ≠ []) :
    us = [.unit (.signal k sig (batchOf k))] ∧ actRun Registry.hooks ctx (.unit (.signal k sig (batchOf k))) b = some a := by
  cases burst with
  | nil => exact absurd rfl some_
  | @snoc us m u _ before own ran =>
    obtain ⟨rfl, queued⟩ := own
    cases before with
    | nil => exact ⟨rfl, ran⟩
    | snoc _ own' ran' => obtain ⟨rfl, -⟩ := own'; rw [erases ran'] at queued; cases queued

/-- One side of the root–head duel: each burst is its own unit, and once it ran the other stands offered. -/
theorem lone_side {ctx : Ctx} {d : Option UnitKey} {s : State} {k k' : UnitKey} {sig sig' : Signal}
    (cell : ∀ {m u v a}, Lone k sig m u → Lone k' sig' m v → actRun Registry.hooks ctx u m = some a → Lone k' sig' a v ∧
      (actRun Registry.hooks ctx v m = none → actRun Registry.hooks ctx v a = none) ∧
      ∀ b, actRun Registry.hooks ctx v m = some b → Lone k sig b u ∧ ∃ c, actRun Registry.hooks ctx v a = some c ∧ actRun Registry.hooks ctx u b = some c)
    (erases : ∀ {m a}, actRun Registry.hooks ctx (.unit (.signal k sig (batchOf k))) m = some a → Gone k a)
    (erases' : ∀ {m a}, actRun Registry.hooks ctx (.unit (.signal k' sig' (batchOf k'))) m = some a → Gone k' a)
    (offered : ∀ {a}, actRun Registry.hooks ctx (.unit (.signal k sig (batchOf k))) s = some a →
      actEnabled Registry.hooks ctx d (.unit (.signal k' sig' (batchOf k'))) s →
      actEnabled Registry.hooks ctx (Act.drains (.unit (.signal k sig (batchOf k)))) (.unit (.signal k' sig' (batchOf k'))) a) :
    Side (reg ctx) d s (fun _ => True) (Lone k sig) (Lone k' sig') (Gone k) (Gone k') where
  keeps := fun _ _ _ => trivial
  cell := fun _ mine theirs ran => cell mine theirs ran
  holds := fun some_ _ burst over => absurd (lone_gone erases burst some_) over
  lifts := by
    intro us a vs b m v some_ open_ goes burst _ goes' burst' across along theirs enabled
    -- The other burst is its one unit, so it has not run yet.
    have none_ : vs = [] := by
      rcases open_ with same | open_
      · exact same
      · cases vs with
        | nil => rfl
        | cons => exact absurd (lone_gone erases' burst' (by simp)) open_
    subst none_
    obtain rfl := burst'.still
    obtain ⟨rfl, ran⟩ := lone_one erases burst some_
    obtain ⟨-, ran'⟩ := lone_one erases across some_
    obtain rfl := along.still
    rw [ran] at ran'; cases ran'
    obtain ⟨rfl, -⟩ := theirs
    exact offered ran enabled

/-- **A group root against the head of a draining batch**: the two one-unit bursts commute, and once both ran, what the head's
order offers (its batch still draining) lies within what the root's order offers (nothing draining). -/
theorem root_head_duel {ctx : Ctx} {d : Option UnitKey} {s : State} {r h : UnitKey} {sigR sigH : Signal}
    (queuedR : s.queuedSignals[r]? = some sigR) (queuedH : s.queuedSignals[h]? = some sigH)
    (root : Laws.Step.groupRoot r = true) (unrooted : Laws.Step.groupRoot h = false)
    (cell : ∀ {m u v a}, Lone r sigR m u → Lone h sigH m v → actRun Registry.hooks ctx u m = some a → Lone h sigH a v ∧
      (actRun Registry.hooks ctx v m = none → actRun Registry.hooks ctx v a = none) ∧
      ∀ b, actRun Registry.hooks ctx v m = some b → Lone r sigR b u ∧ ∃ c, actRun Registry.hooks ctx v a = some c ∧ actRun Registry.hooks ctx u b = some c)
    (cell' : ∀ {m u v a}, Lone h sigH m u → Lone r sigR m v → actRun Registry.hooks ctx u m = some a → Lone r sigR a v ∧
      (actRun Registry.hooks ctx v m = none → actRun Registry.hooks ctx v a = none) ∧
      ∀ b, actRun Registry.hooks ctx v m = some b → Lone h sigH b u ∧ ∃ c, actRun Registry.hooks ctx v a = some c ∧ actRun Registry.hooks ctx u b = some c)
    (erasesR : ∀ {m a}, actRun Registry.hooks ctx (.unit (.signal r sigR (batchOf r))) m = some a → Gone r a)
    (erasesH : ∀ {m a}, actRun Registry.hooks ctx (.unit (.signal h sigH (batchOf h))) m = some a → Gone h a)
    (heads : ∀ {a}, actRun Registry.hooks ctx (.unit (.signal r sigR (batchOf r))) s = some a →
      actEnabled Registry.hooks ctx d (.unit (.signal h sigH (batchOf h))) s → actEnabled Registry.hooks ctx none (.unit (.signal h sigH (batchOf h))) a)
    (rooted : ∀ {a}, actRun Registry.hooks ctx (.unit (.signal h sigH (batchOf h))) s = some a →
      actEnabled Registry.hooks ctx d (.unit (.signal r sigR (batchOf r))) s →
      actEnabled Registry.hooks ctx (some (batchOf h)) (.unit (.signal r sigR (batchOf r))) a) :
    Duel' (reg ctx) d s (.unit (.signal r sigR (batchOf r))) (.unit (.signal h sigH (batchOf h))) (fun _ => True)
      (Lone r sigR) (Lone h sigH) (Gone r) (Gone h) := by
  have drainsR : Act.drains (.unit (.signal r sigR (batchOf r))) = none := by
    simp only [Act.drains, ClosureUnit.draining, root, ite_true]
  have drainsH : Act.drains (.unit (.signal h sigH (batchOf h))) = some (batchOf h) := drains_unrooted unrooted
  refine ⟨trivial, ⟨rfl, queuedR⟩, ⟨rfl, queuedH⟩, lone_side cell erasesR erasesH fun ran enabled => drainsR ▸ heads ran enabled,
    lone_side cell' erasesH erasesR fun ran enabled => drainsH ▸ rooted ran enabled, ?_⟩
  intro us a vs b m some_ some' goes goes' burst burst' _ _ across along
  obtain ⟨rfl, -⟩ := lone_one erasesR burst some_
  obtain ⟨rfl, -⟩ := lone_one erasesH burst' some'
  simp only [Confluent.after, List.foldl, drainsR, drainsH]
  exact ⟨.inl fun u enabled => act_widen enabled, ⟨fun ⟨u, enabled⟩ => ⟨u, act_widen enabled⟩, act_some⟩⟩

end K5bRootless.RootHead

#print axioms K5bRootless.RootHead.root_head_duel
#print axioms K5bRootless.Preempt.completes_any'
#print axioms K5bRootless.Preempt.completes_one'
