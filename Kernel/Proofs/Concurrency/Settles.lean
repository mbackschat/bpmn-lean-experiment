module

public import Kernel.Proofs.Concurrency

/-! # Proofs: `Step.settle`'s commit is a run of the closure relation

What a closure commits is, field by field and reach reports included, the outcome of a complete run of the closure
relation (`settle_runs`), where the relation admits each of `settle`'s picks (`Picks`). `Picks` speaks only of which
units are enabled, so `settle_runs` holds the relation to `settle`'s states: it has no proof when the two empty the
reach reports at different points, whether the closure waits, the instance completes by its own unit, or another unit
ends it. What `SettleRuns`'s committing half needs beyond it is an invariant of the registered hooks under which `Picks`
holds. Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Proofs.Concurrency

open Kernel

/-- The closure relation admits `Step.settle`'s pick in `s` while the signal batch `d` drains: the signal `settle` runs
is enabled, so its batch drains or none does; a scope occurrence is known by its identifier; a parked join fires when
its arrival is offered among all that are parked exactly when `Step.reoffer?` finds one, with the same result; and the
instance's completion stops it. -/
structure Picks (hooks : Hooks) (ctx : Ctx) (d : Option UnitKey) (s : State) : Prop where
  signal : ∀ unit next, Step.firstBreadth s.queuedSignals = some (unit, next) →
    .signal unit next (Step.batchOf unit) ∈ Step.enabledUnits s d (Step.idleChecks ctx s)
  scopes : Laws.State.ScopesKeyed s.scopeMap
  offered : ∀ found, Step.reoffer? hooks ctx s = .ok (some found) →
    ∃ waiting ∈ s.slots.parked, Step.offerParked hooks ctx s waiting s.slots.parked = .ok (some found)
  refused : Step.reoffer? hooks ctx s = .ok none →
    ∀ waiting ∈ s.slots.parked, Step.offerParked hooks ctx s waiting s.slots.parked = .ok none
  completes : ∀ after, Step.microStep hooks ctx (.ofRoot (.idle [])) (.idle State.root) none State.root
    (fun state => .ok (Step.endInstance ctx.positionLe .completed none state)) s = .ok after → after.status ≠ .running

/-- The signal batch the closure relation drains after `Step.settle`'s pick `key` in `s`: a signal's, none after any other
unit (`ClosureUnit.draining`). -/
def drains (s : State) (key : UnitKey) : Option UnitKey :=
  if (Step.firstBreadth s.queuedSignals).isSome then some (Step.batchOf key) else none

/-- An enabled unit a closure unit names, and no other enabled unit does, runs as `Step.runEnabled` runs it. -/
theorem fire_of_enabled {hooks : Hooks} {ctx : Ctx} {d : Option UnitKey} {unit : ClosureUnit} {s left : State}
    {key : UnitKey} {e : Step.Enabled} (layer : (∀ index, unit ≠ .offer index) ∧ unit ≠ .finish)
    (member : e ∈ Step.enabledUnits s d (Step.idleChecks ctx s)) (named : unit.names e = true)
    (sole : ∀ e' ∈ Step.enabledUnits s d (Step.idleChecks ctx s), unit.names e' = true → e' = e)
    (ran : Step.runEnabled hooks ctx e s = .ok (key, left)) :
    fire hooks ctx d unit s = some (.ok (key, { left with reporting := [] })) := by
  have found : (Step.enabledUnits s d (Step.idleChecks ctx s)).find? unit.names = some e := by
    cases got : (Step.enabledUnits s d (Step.idleChecks ctx s)).find? unit.names with
    | none => exact absurd named (List.find?_eq_none.mp got e member)
    | some e' => rw [sole e' (List.mem_of_find?_eq_some got) (List.find?_some got)]
  cases unit with
  | offer index => simp at layer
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
    (unidle : Step.idleScope? ctx s = none) : Step.enabledUnits s d (Step.idleChecks ctx s) = [] := by
  rw [Laws.Step.nextToken_orderInvariant ordered] at untokened
  rw [Laws.Step.idleScope?_eq, Laws.Step.leastPosition_eq, List.head?_eq_none_iff, ← List.length_eq_zero_iff,
    List.length_mergeSort, List.length_eq_zero_iff, ← Laws.Step.idleChecks_eq] at unidle
  rw [enabled_unsignalled unsignalled, Laws.Step.earliest_eq_none.mp untokened, unidle, List.map_nil, List.map_nil,
    List.append_nil]

/-- A unit `Step.settle` runs before it finds the closure quiescent, where the relation admits its picks, is a unit of
the relation, which drains the batch `drains` names and leaves the unit's state with its reach reports emptied. -/
theorem fire_of_closureStep {hooks : Hooks} {ctx : Ctx} (ordered : ctx.program.options.branchSchedule = .orderInvariant)
    (fixed : ∀ log s, Step.settleCtx ctx log s = ctx) {log : Step.RunLog} {d : Option UnitKey} {key : UnitKey}
    {s left : State} (picks : Picks hooks ctx d s) (stepped : Laws.Step.ClosureStep hooks ctx log key s left)
    (unrested : ¬ Laws.Step.Quiescent hooks ctx log s) :
    ∃ unit, unit.draining = drains s key ∧ fire hooks ctx d unit s = some (.ok (key, { left with reporting := [] })) := by
  cases stepped with
  | signal _ first ran =>
    rw [fixed] at ran
    refine ⟨.signal key, by simp [ClosureUnit.draining, drains, first],
      fire_of_enabled ⟨by simp, by simp⟩ (picks.signal _ _ first) (by simp [ClosureUnit.names])
      (fun e' member named => ?_) (Laws.Step.runEnabled_ran.1 ran)⟩
    obtain ⟨p, _, head⟩ := (Laws.Step.enabled_heads (Laws.Step.firstBreadth_mem first)).1 e' member
    subst head
    have same : key = p.1 := by simpa [ClosureUnit.names] using named
    subst same
    have queued : s.queuedSignals[p.1]? = some p.2 := Laws.Step.mem_enabledUnits member
    rw [Laws.Step.firstBreadth_mem first] at queued
    rw [Option.some.inj queued]
  | @token _ _ _ token _ unsignalled next ran =>
    rw [fixed] at ran
    rw [Laws.Step.nextToken_orderInvariant ordered] at next
    have queued := Laws.Step.earliest_mem next
    refine ⟨.token key, by simp [ClosureUnit.draining, drains, unsignalled],
      fire_of_enabled (e := .token key token) ⟨by simp, by simp⟩ ?_ (by simp [ClosureUnit.names])
      (fun e' member named => ?_) (Laws.Step.runEnabled_ran.2.1 ran)⟩
    · rw [enabled_unsignalled unsignalled]
      exact List.mem_append_left _ (List.mem_map.mpr ⟨(key, token), Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr queued, by simp⟩)
    · have inside := Laws.Step.mem_enabledUnits member
      cases e' with
      | signal | idle => cases named
      | token other =>
        have same : key = other := by simpa [ClosureUnit.names] using named
        subst same
        rw [Option.some.inj (queued.symm.trans inside.1)]
  | @idle _ _ scope _ _ unsignalled _ idle keyed ran =>
    rw [fixed] at ran idle
    have checked : scope ∈ Step.idleChecks ctx s := by
      rw [Laws.Step.idleScope?_eq, ← Laws.Step.idleChecks_eq] at idle
      exact Laws.Step.leastPosition_mem idle
    refine ⟨.idle scope.id, by simp [ClosureUnit.draining, drains, unsignalled],
      fire_of_enabled (e := .idle scope) ⟨by simp, by simp⟩ ?_ (by simp [ClosureUnit.names])
      (fun e' member named => ?_) (Laws.Step.runEnabled_ran.2.2 keyed ran)⟩
    · rw [enabled_unsignalled unsignalled]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨scope, checked, by simp⟩)
    · have inside := Laws.Step.mem_enabledUnits member
      cases e' with
      | signal | token => cases named
      | idle other =>
        have standing : ∀ {x}, x ∈ Step.idleChecks ctx s → x ∈ s.scopes := fun member => by
          rw [Laws.Step.idleChecks_eq] at member; exact (List.mem_filter.mp member).1
        have same : scope.id = other.id := by simpa [ClosureUnit.names] using named
        have found := Laws.State.scopeOf?_of_mem picks.scopes (standing inside)
        rw [← same, Laws.State.scopeOf?_of_mem picks.scopes (standing checked)] at found
        rw [Option.some.inj found]
  | reoffer _ unsignalled untokened unidle offered keyed ran =>
    rw [fixed] at ran unidle offered
    obtain ⟨waiting, parked, fired⟩ := picks.offered _ offered
    obtain ⟨index, inside⟩ := List.mem_iff_getElem?.mp parked
    refine ⟨.offer index, by simp [ClosureUnit.draining, drains, unsignalled], ?_⟩
    dsimp only [fire]
    rw [enabled_rested ordered unsignalled untokened unidle, inside]
    simp only [List.isEmpty_nil, ↓reduceIte, Option.bind_some, fired, keyed, ran, Except.map]
  | finish _ unsignalled untokened unidle refused => exact absurd ⟨unsignalled, untokened, unidle, refused⟩ unrested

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
    (ran : Step.settle hooks ctx fuel work log start = .ok out) : Runs hooks ctx log start (.ok out) := by
  have fixed : ∀ log s, Step.settleCtx ctx log s = ctx := fun _ _ => context ▸ Laws.Step.settleCtx_orderInvariant invariant
  have ordered : ctx.program.options.branchSchedule = .orderInvariant := by
    rw [context, Laws.Step.inputCtx_program, invariant]
  clear context
  suffices walk : ∀ fuel work d log entered, inv d log entered → Step.settle hooks ctx fuel work log entered = .ok out →
      ∃ d', Reaches hooks ctx d log { entered with reporting := [] } d' out.2 out.1 ∧ Complete hooks ctx out.1 by
    obtain ⟨_, reached, complete⟩ := walk _ _ _ _ _ begins ran
    exact .done reached complete
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro work d log entered holds ran
    have holds := cleared _ _ _ holds
    generalize emptied : ({ entered with reporting := [] } : State) = state at holds ⊢
    rcases Laws.Step.settle_entry emptied.symm ran with ⟨stays, stopped | ⟨quiet, busy⟩⟩ | ⟨key, left, stepped, after⟩
    · subst stays; exact ⟨d, .refl _ _ _, .inl stopped⟩
    · subst stays
      refine ⟨d, .refl _ _ _, (Decidable.em (state.status = .running)).elim (fun running => .inr fun unit => ?_) .inl⟩
      obtain ⟨unsignalled, untokened, unidle, refused⟩ := quiet
      rw [fixed] at unidle refused
      have rested := enabled_rested (d := none) ordered unsignalled untokened unidle
      have unqueued : state.queuedSignals.isEmpty = true := by
        simpa [Std.ExtTreeMap.toList_eq_nil_iff] using Laws.Step.firstBreadth_eq_none.mp unsignalled
      rw [unqueued, Bool.and_true] at busy
      cases unit with
      | offer index =>
        dsimp only [fire]
        rw [rested]
        cases inside : state.slots.parked[index]? with
        | none => simp
        | some waiting =>
          simp only [List.isEmpty_nil, ↓reduceIte, Option.bind_some,
            (picks _ _ _ holds running).refused refused waiting (List.mem_of_getElem? inside)]
      | finish => simp [fire, busy]
      | signal | token | idle => simp [fire, rested]
    · have running : state.status = .running := by cases stepped <;> assumption
      have admitted := picks _ _ _ holds running
      rcases after with ⟨completion, stays, quiet, ⟨root, _, ended⟩⟩ | ⟨unrested, _, _, ⟨more, again⟩⟩
      · subst completion stays
        obtain ⟨unsignalled, untokened, unidle, refused⟩ := quiet
        rw [fixed] at ended unidle refused
        have fired : fire hooks ctx d .finish state = some (.ok (.ofRoot (.idle []), left)) := by
          dsimp only [fire]
          rw [enabled_rested ordered unsignalled untokened unidle]
          simp only [List.isEmpty_nil, root, Bool.and_self, ↓reduceIte, refused, ended, Except.map]
        exact ⟨none, .step running fired (.refl _ _ _), .inl (admitted.completes _ ended)⟩
      · subst more
        obtain ⟨unit, drained, fired⟩ := fire_of_closureStep ordered fixed admitted stepped unrested
        obtain ⟨d', reached, complete⟩ := ih _ (Nat.lt_succ_self _) _ _ _ _ (kept _ _ _ _ _ holds stepped) again
        exact ⟨d', .step running fired (drained ▸ reached), complete⟩

end Kernel.Proofs.Concurrency
