module

public import Kernel.Proofs.Concurrency

/-! # Proofs: `Step.settle`'s commit is a run of the closure relation

What a closure commits is, field by field and reach reports included, the outcome of a complete run of the closure
relation (`settle_runs`), where the relation admits each of `settle`'s picks (`Picks`). The joins of a round `settle`
fires one a step are the relation's one unit (`settle_round`). `Picks` speaks only of which units are enabled, so
`settle_runs` holds the relation to `settle`'s states: it has no proof when the two empty the reach reports at different
points, whether the closure waits, the instance completes by its own unit, or another unit ends it. What `SettleRuns`'s
committing half needs beyond it is an invariant of the registered hooks under which `Picks` holds. Nothing executable
imports this module.
-/

@[expose] public section

namespace Kernel.Proofs.Concurrency

open Kernel

/-- The closure relation admits `Step.settle`'s pick in `s` while the signal batch `d` drains: the signal `settle` runs
is offered, enabled under its batch or none, or as the global minimum where it is a group root (`rootFirst`); a scope occurrence is known by its identifier; a join that fires runs under
a unit key no queued signal has; and the instance's completion stops it. -/
structure Picks (hooks : Hooks) (ctx : Ctx) (d : Option UnitKey) (s : State) : Prop where
  signal : ∀ unit next, Step.firstBreadth s.queuedSignals = some (unit, next) →
    .signal unit next (Step.batchOf unit) ∈ Step.enabledUnits s d (Step.idleChecks s) ++ rootFirst s
  scopes : Laws.State.ScopesKeyed s.scopeMap
  joins : ∀ slot key after, Step.fireJoin hooks ctx slot s = .ok (key, after) → s.queuedSignals[key]? = none
  completes : ∀ after, Step.microStep hooks ctx (.ofRoot (.idle [])) (.idle State.root) none State.root
    (fun state => .ok (Step.endInstance ctx.positionLe .completed none state)) s = .ok after → after.status ≠ .running

/-- The signal batch the closure relation drains after `Step.settle` ran `key` in `s`: a queued signal's unless it is a
group root, none after any other unit (`ClosureUnit.draining`). -/
def drains (s : State) (key : UnitKey) : Option UnitKey :=
  if (s.queuedSignals[key]?).isSome then (if Laws.Step.groupRoot key then none else some (Step.batchOf key)) else none

/-- A state that queues no signal names none. -/
theorem unsignalled_key {s : State} (unsignalled : Step.firstBreadth s.queuedSignals = none) (key : UnitKey) :
    s.queuedSignals[key]? = none := by
  rw [Std.ExtTreeMap.toList_eq_nil_iff.mp (Laws.Step.firstBreadth_eq_none.mp unsignalled)]
  simp

/-- A state that queues no signal offers no group root. -/
theorem rootFirst_unsignalled {s : State} (unsignalled : Step.firstBreadth s.queuedSignals = none) : rootFirst s = [] := by
  unfold rootFirst; rw [unsignalled]

/-- An enabled unit a closure unit names, and no other enabled unit does, runs as `Step.runEnabled` runs it. -/
theorem fire_of_enabled {hooks : Hooks} {ctx : Ctx} {d : Option UnitKey} {unit : ClosureUnit} {s left : State}
    {key : UnitKey} {e : Step.Enabled} (layer : unit ≠ .round ∧ unit ≠ .finish)
    (member : e ∈ Step.enabledUnits s d (Step.idleChecks s) ++ rootFirst s) (named : unit.names e = true)
    (sole : ∀ e' ∈ Step.enabledUnits s d (Step.idleChecks s) ++ rootFirst s, unit.names e' = true → e' = e)
    (ran : Step.runEnabled hooks ctx e s = .ok (key, left)) :
    fire hooks ctx d unit s = some (.ok ([key], { left with reporting := [] })) := by
  have found : (Step.enabledUnits s d (Step.idleChecks s) ++ rootFirst s).find? unit.names = some e := by
    cases got : (Step.enabledUnits s d (Step.idleChecks s) ++ rootFirst s).find? unit.names with
    | none => exact absurd named (List.find?_eq_none.mp got e member)
    | some e' => rw [sole e' (List.mem_of_find?_eq_some got) (List.find?_some got)]
  cases unit with
  | round => simp at layer
  | finish => simp at layer
  | signal | token | idle => simp only [fire, found, Option.map_some, ran, Except.map]

/-- With no signal queued, the enabled units are every queued token and every idle check. -/
theorem enabled_unsignalled {s : State} {d : Option UnitKey} {idle : List ScopeOccurrence}
    (unsignalled : Step.firstBreadth s.queuedSignals = none) :
    Step.enabledUnits s d idle = s.queuedTokens.toList.map (fun (unit, token) => .token unit token) ++ idle.map .idle := by
  have none_ : Laws.Step.signalsOf (Laws.Step.headsOf s) = [] := List.eq_nil_iff_forall_not_mem.mpr fun e member => by
    obtain ⟨p, inside, _⟩ := Laws.Step.mem_signalsOf.mp member
    have := (Laws.Step.headsOf_spec s).within _ inside
    rw [Laws.Step.firstBreadth_eq_none.mp unsignalled] at this
    cases this
  rw [Laws.Step.enabledUnits_eq, none_]
  cases d <;> simp [Laws.Step.enabledTail]

/-- Where `Step.settle` finds nothing to run but a parked join or the completion, no unit of the first layer is
enabled. -/
theorem enabled_rested {ctx : Ctx} {s : State} {d : Option UnitKey} {log : Step.RunLog}
    (ordered : ctx.program.options.branchSchedule = .orderInvariant)
    (unsignalled : Step.firstBreadth s.queuedSignals = none) (untokened : Step.nextToken ctx log s = none)
    (unidle : Step.idleScope? ctx s = none) : Step.enabledUnits s d (Step.idleChecks s) = [] := by
  rw [Laws.Step.nextToken_orderInvariant ordered] at untokened
  rw [Laws.Step.idleScope?_eq, Laws.Step.leastPosition_eq, List.head?_eq_none_iff, ← List.length_eq_zero_iff,
    List.length_mergeSort, List.length_eq_zero_iff, ← Laws.Step.idleChecks_eq] at unidle
  rw [enabled_unsignalled unsignalled, Laws.Step.earliest_eq_none.mp untokened, unidle, List.map_nil, List.map_nil,
    List.append_nil]

/-- The signal, token or idle check `Step.settle` picks, where the relation admits its picks, is a unit of the relation,
which drains the batch `drains` names and leaves the unit's state with its reach reports emptied. -/
theorem fire_of_picked {hooks : Hooks} {ctx : Ctx} (ordered : ctx.program.options.branchSchedule = .orderInvariant)
    (fixed : ∀ log s, Step.settleCtx ctx log s = ctx) {log : Step.RunLog} {d : Option UnitKey} {enabled : Step.Enabled}
    {key : UnitKey} {s left : State} (picks : Picks hooks ctx d s) (picked : Laws.Step.Picked ctx log s enabled)
    (ran : Step.runEnabled hooks ctx enabled s = .ok (key, left)) :
    ∃ unit, unit.draining = drains s key ∧ fire hooks ctx d unit s = some (.ok ([key], { left with reporting := [] })) := by
  cases enabled with
  | signal other next batch =>
    obtain ⟨batched, first⟩ := picked
    subst batched
    obtain ⟨own, _⟩ := Laws.Step.runEnabled_signal ran
    subst own
    refine ⟨.signal key, by simp [ClosureUnit.draining, drains, Laws.Step.firstBreadth_mem first],
      fire_of_enabled ⟨by simp, by simp⟩ (picks.signal _ _ first) (by simp [ClosureUnit.names])
      (fun e' member named => ?_) ran⟩
    cases e' with
    | token | idle => cases named
    | signal other sig batch =>
      have queued : s.queuedSignals[other]? = some sig := mem_offered member
      have same : key = other := by simpa [ClosureUnit.names] using named
      subst same
      rw [Laws.Step.firstBreadth_mem first] at queued
      cases Option.some.inj queued
      rcases List.mem_append.mp member with listed | root
      · obtain ⟨p, _, head⟩ := (Laws.Step.enabled_heads (Laws.Step.firstBreadth_mem first)).1 _ listed
        simp only [Step.Enabled.signal.injEq] at head
        obtain ⟨atHead, -, batched⟩ := head
        rw [batched, ← atHead]
      · obtain ⟨u, sig', same, -⟩ := mem_rootFirst root
        simp only [Step.Enabled.signal.injEq] at same
        obtain ⟨atRoot, -, batched⟩ := same
        rw [batched, ← atRoot]
  | token other token =>
    obtain ⟨unsignalled, next⟩ := picked
    obtain ⟨own, _⟩ := Laws.Step.runEnabled_token ran
    subst own
    rw [Laws.Step.nextToken_orderInvariant ordered] at next
    have queued := Laws.Step.earliest_mem next
    refine ⟨.token key, by simp [ClosureUnit.draining, drains, unsignalled_key unsignalled],
      fire_of_enabled (e := .token key token) ⟨by simp, by simp⟩ ?_ (by simp [ClosureUnit.names])
      (fun e' member named => ?_) ran⟩
    · rw [enabled_unsignalled unsignalled, rootFirst_unsignalled unsignalled, List.append_nil]
      exact List.mem_append_left _ (List.mem_map.mpr ⟨(key, token), Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr queued, by simp⟩)
    · have inside := mem_offered member
      cases e' with
      | signal | idle => cases named
      | token other =>
        have same : key = other := by simpa [ClosureUnit.names] using named
        subst same
        rw [Option.some.inj (queued.symm.trans inside.1)]
  | idle scope =>
    obtain ⟨unsignalled, _, idle⟩ := picked
    rw [fixed] at idle
    have checked : scope ∈ Step.idleChecks s := by
      rw [Laws.Step.idleScope?_eq, ← Laws.Step.idleChecks_eq] at idle
      exact Laws.Step.leastPosition_mem idle
    refine ⟨.idle scope.id, by simp [ClosureUnit.draining, drains, unsignalled_key unsignalled],
      fire_of_enabled (e := .idle scope) ⟨by simp, by simp⟩ ?_ (by simp [ClosureUnit.names])
      (fun e' member named => ?_) ran⟩
    · rw [enabled_unsignalled unsignalled, rootFirst_unsignalled unsignalled, List.append_nil]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨scope, checked, by simp⟩)
    · have inside := mem_offered member
      cases e' with
      | signal | token => cases named
      | idle other =>
        have standing : ∀ {x}, x ∈ Step.idleChecks s → x ∈ s.scopes := fun member => by
          rw [Laws.Step.idleChecks_eq] at member; exact (List.mem_filter.mp member).1
        have same : scope.id = other.id := by simpa [ClosureUnit.names] using named
        have found := Laws.State.scopeOf?_of_mem picks.scopes (standing inside)
        rw [← same, Laws.State.scopeOf?_of_mem picks.scopes (standing checked)] at found
        rw [Option.some.inj found]

/-- **The joins of a round `Step.settle` fires one a step are one round of the relation**: what it commits from a state
with the joins `round` still to fire is the state the round leaves (`fireRound`) where the instance stops running there,
or else what it commits from there with none to fire; and an invariant each firing keeps holds there. -/
theorem settle_round {hooks : Hooks} {ctx : Ctx} (fixed : ∀ log s, Step.settleCtx ctx log s = ctx)
    {inv : Step.RunLog → State → Prop}
    (kept : ∀ log slot key s left, inv log s → s.status = .running → Step.fireJoin hooks ctx slot s = .ok (key, left) →
      inv (log.record key) { left with reporting := [] }) {out : State × Step.RunLog} :
    ∀ {round : List SlotKey} {fuel work : Nat} {log : Step.RunLog} {state : State}, state.reporting = [] → inv log state →
      Step.settle hooks ctx fuel work log round state = .ok out →
      ∃ keys mid, fireRound hooks ctx round state = .ok (keys, mid) ∧
        (mid.status ≠ .running ∧ out = (mid, recorded log keys) ∨
          mid.reporting = [] ∧ inv (recorded log keys) mid ∧ ∃ fuel' work', fuel' ≤ fuel ∧
            Step.settle hooks ctx fuel' work' (recorded log keys) [] mid = .ok out)
  | [], fuel, work, log, state, emptied, holds, ran =>
    ⟨[], state, by simp [fireRound], .inr ⟨emptied, holds, fuel, work, Nat.le_refl _, ran⟩⟩
  | slot :: round, fuel, work, log, state, emptied, holds, ran => by
    have same : state = { state with reporting := [] } := by rw [← emptied]
    rcases Laws.Step.settle_entry same ran with ⟨stays, stopped | ⟨none_, _⟩⟩ | ⟨key, after, stepped, ⟨_, _, none_, _⟩ |
      ⟨fuel', work', later, next⟩⟩
    · exact ⟨[], state, by simp [fireRound, stopped], .inl ⟨stopped, stays⟩⟩
    · cases none_
    · cases none_
    · obtain ⟨more, again, ⟨slot', waiting, fired⟩ | ⟨none_, _⟩⟩ := next
      · subst more
        have running : state.status = .running := by cases stepped <;> assumption
        rcases waiting with waiting | ⟨none_, _⟩
        · cases waiting
          rw [fixed] at fired
          rw [← Laws.Step.settle_unreport] at again
          obtain ⟨keys, mid, left, rest⟩ := settle_round fixed kept (by simp) (kept _ _ _ _ _ holds running fired) again
          refine ⟨key :: keys, mid, ?_, rest.imp id (And.imp_right (And.imp_right
            (Exists.imp fun _ => Exists.imp fun _ => And.imp_left Nat.le_succ_of_le)))⟩
          simp only [fireRound, Laws.State.isRunning_iff.mpr running, Bool.not_true, Bool.false_eq_true, ite_false, fired, left, bind, Except.bind,
            pure, Except.pure]
        · cases none_
      · cases none_

/-- What the closure of an input commits under `orderInvariant` is the outcome of a complete run of the closure relation,
where the relation admits each of `Step.settle`'s picks: `SettleRuns`'s committing half, from an invariant of the batch
draining, the run log and the state that holds where the closure begins, that every unit `settle` runs and emptying the
reach reports keep, and under which `Picks` holds of a running state. -/
theorem settle_runs {hooks : Hooks} {program : Program} {input : Input} {ctx : Ctx}
    (context : ctx = Laws.Step.inputCtx hooks program none input)
    (invariant : program.options.branchSchedule = .orderInvariant)
    (inv : Option UnitKey → Step.RunLog → State → Prop)
    (kept : ∀ d log key s left, inv d log s → Laws.Step.ClosureStep hooks ctx log key s left →
      inv (drains s key) (log.record key) left)
    (cleared : ∀ d log s, inv d log s → inv d log { s with reporting := [] })
    (picks : ∀ d log s, inv d log s → s.status = .running → Picks hooks ctx d s)
    {fuel work : Nat} {log : Step.RunLog} {start : State} {out : State × Step.RunLog} (begins : inv none log start)
    (ran : Step.settle hooks ctx fuel work log [] start = .ok out) : Runs hooks ctx log start (.ok out) := by
  have fixed : ∀ log s, Step.settleCtx ctx log s = ctx := fun _ _ => context ▸ Laws.Step.settleCtx_orderInvariant invariant
  have ordered : ctx.program.options.branchSchedule = .orderInvariant := by
    rw [context, Laws.Step.inputCtx_program, invariant]
  clear context
  -- A join of a round drains no batch, so the round is one unit draining none.
  have fires : ∀ d log slot key s left, inv d log s → s.status = .running → Step.fireJoin hooks ctx slot s = .ok (key, left) →
      inv none (log.record key) { left with reporting := [] } := fun d log slot key s left holds running fired => by
    have stepped := kept d log key s left holds (Laws.Step.closureStep_join running (by rw [fixed]; exact fired))
    rw [drains, (picks _ _ _ holds running).joins _ _ _ fired] at stepped
    exact cleared _ _ _ stepped
  suffices walk : ∀ fuel work d log entered, inv d log entered → Step.settle hooks ctx fuel work log [] entered = .ok out →
      ∃ d', Reaches hooks ctx d log { entered with reporting := [] } d' out.2 out.1 ∧ Complete hooks ctx out.1 by
    obtain ⟨_, reached, complete⟩ := walk _ _ _ _ _ begins ran
    exact .done reached complete
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro work d log entered holds ran
    have holds := cleared _ _ _ holds
    generalize emptied : ({ entered with reporting := [] } : State) = state at holds ⊢
    rcases Laws.Step.settle_entry emptied.symm ran with ⟨stays, stopped | ⟨_, quiet, busy⟩⟩ | ⟨key, left, stepped, after⟩
    · subst stays; exact ⟨d, .refl _ _ _, .inl stopped⟩
    · subst stays
      refine ⟨d, .refl _ _ _, (Classical.em (state.status = .running)).elim (fun running => .inr fun unit => ?_) .inl⟩
      obtain ⟨unsignalled, untokened, unidle, refused⟩ := quiet
      rw [fixed] at unidle refused
      have rested := enabled_rested (d := none) ordered unsignalled untokened unidle
      have unqueued : state.queuedSignals.isEmpty = true := by
        simpa [Std.ExtTreeMap.toList_eq_nil_iff] using Laws.Step.firstBreadth_eq_none.mp unsignalled
      rw [unqueued, Bool.and_true] at busy
      cases unit with
      | round => simp [fire, refused]
      | finish => simp [fire, busy]
      | signal | token | idle => simp [fire, rested, rootFirst_unsignalled unsignalled]
    · have running : state.status = .running := by cases stepped <;> assumption
      have admitted := picks _ _ _ holds running
      rcases after with ⟨completion, stays, _, finished⟩ | ⟨_, _, later, next⟩
      · obtain ⟨quiet, root, _, ended⟩ := finished
        subst completion stays
        obtain ⟨unsignalled, untokened, unidle, refused⟩ := quiet
        rw [fixed] at ended unidle refused
        have fired : fire hooks ctx d .finish state = some (.ok ([.ofRoot (.idle [])], left)) := by
          dsimp only [fire]
          rw [enabled_rested ordered unsignalled untokened unidle, rootFirst_unsignalled unsignalled, List.append_nil]
          simp only [List.isEmpty_nil, root, Bool.and_self, ↓reduceIte, refused, ended, Except.map]
        exact ⟨none, .step running fired (.refl _ _ _), .inl (admitted.completes _ ended)⟩
      · obtain ⟨more, again, picked⟩ := next
        subst more
        rcases picked with ⟨slot, waiting, joined⟩ | ⟨_, own, enabled, first⟩
        · rw [fixed] at joined
          rcases waiting with waiting | ⟨_, rested⟩
          · cases waiting
          obtain ⟨unsignalled, untokened, unidle, ready⟩ := rested
          rw [fixed] at unidle ready
          rw [← Laws.Step.settle_unreport] at again
          obtain ⟨keys, mid, later, rest⟩ :=
            settle_round (inv := inv none) fixed (fun log slot key s left => fires none log slot key s left) (by simp)
              (fires _ _ _ _ _ _ holds running joined) again
          have fired : fire hooks ctx d .round state = some (.ok (key :: keys, mid)) := by
            dsimp only [fire]
            rw [enabled_rested ordered unsignalled untokened unidle, rootFirst_unsignalled unsignalled, List.append_nil, ready]
            simp only [List.isEmpty_nil, ↓reduceIte, fireRound, Laws.State.isRunning_iff.mpr running, Bool.not_true, Bool.false_eq_true, joined,
              later, bind, Except.bind, pure, Except.pure]
          rcases rest with ⟨stopped, left_⟩ | ⟨clean, held, fuel', later⟩
          · subst left_
            exact ⟨none, .step running fired (.refl _ _ _), .inl stopped⟩
          · obtain ⟨work', less, rest⟩ := later
            obtain ⟨d', reached, complete⟩ := ih fuel' (Nat.lt_succ_of_le less) _ _ _ _ held rest
            rw [show ({ mid with reporting := [] } : State) = mid by rw [← clean]] at reached
            exact ⟨d', .step running fired reached, complete⟩
        · obtain ⟨first, unitRan⟩ := first
          subst own
          rw [fixed] at unitRan
          obtain ⟨unit, drained, fired⟩ := fire_of_picked ordered fixed admitted first unitRan
          obtain ⟨d', reached, complete⟩ := ih _ (Nat.lt_succ_self _) _ _ _ _ (kept _ _ _ _ _ holds stepped) again
          exact ⟨d', .step running fired (drained ▸ reached), complete⟩

end Kernel.Proofs.Concurrency
