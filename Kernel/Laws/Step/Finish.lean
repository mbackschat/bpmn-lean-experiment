module

public import Kernel.Step.Finish
import all Kernel.Step.Finish

/-! # Laws of the step function: the finish of a Multi-Instance body

What `Kernel.Step.Finish` does, read from its bodies: only a completion's work is keyed under a finish root
(`finishKey_completion`) and only a compensation run's readiness under a readiness root (`readyKey_ready`,
`groupKeys_grouped`), and neither key reads a unit, so the finish and the readiness work run under one key whichever
completion queued them (`finishKey_unit`, `groupKey_unit`, DC30). This is the one module that sees `Kernel.Step.Finish`'s bodies; `Kernel.Laws.Step`
re-exports it.
-/

public section

namespace Kernel.Laws.Step

open Kernel Kernel.Step

/-- Only a completion's work runs under a finish root. -/
theorem finishKey_completion {ctx : Ctx} {state : State} {work : SignalWork} {key : UnitKey}
    (keyed : finishKey? ctx state work = .ok (some key)) : work.completion = true := by
  unfold finishKey? at keyed
  cases found : finishOf? ctx state work with
  | none => rw [found] at keyed; cases keyed
  | some run =>
    unfold finishOf? at found
    split at found
    · cases found
    · split at found
      · assumption
      · cases found

/-- **DC30**: a body's finish key reads no unit, so the unit that queued the finish does not decide the unit it runs
as: the running unit and its issue count are the only state the micro-step that queued it changes beyond the closure's
content. -/
theorem finishKey_unit (ctx : Ctx) (state : State) (work : SignalWork) (unit : UnitKey) (next : Nat) :
    finishKey? ctx { state with issuing := unit, issueNext := next } work = finishKey? ctx state work := by
  unfold finishKey? finishOf? finishOrdinal
  rfl

/-- Only a compensation run's readiness work runs under a readiness root. -/
theorem readyKey_ready {state : State} {work : SignalWork} {key : UnitKey}
    (keyed : readyKey? state work = .ok (some key)) : work.ready.isSome = true := by
  unfold readyKey? at keyed
  cases found : work.ready with
  | none => rw [found] at keyed; cases keyed
  | some _ => rfl

/-- Only a completion or a compensation run's readiness runs under a group root. -/
theorem groupKey_grouped {ctx : Ctx} {state : State} {work : SignalWork} {key : UnitKey}
    (keyed : groupKey? ctx state work = .ok (some key)) : work.completion = true ∨ work.ready.isSome = true := by
  unfold groupKey? at keyed
  cases finished : finishKey? ctx state work with
  | error _ => rw [finished] at keyed; cases keyed
  | ok found =>
    rw [finished] at keyed
    cases found with
    | some _ => exact .inl (finishKey_completion finished)
    | none => exact .inr (readyKey_ready keyed)

/-- **DC30**: a compensation run's readiness key reads neither a unit nor what the closure queued or ran, only the run
and the work's own ordinal in it, so neither the handler whose completion released the work nor the order the closure
completed the run's handlers in decides the unit it runs as. -/
theorem readyKey_unit (state : State) (work : SignalWork) (unit : UnitKey) (next : Nat)
    (queued : TreeMap UnitKey Signal compare) (ran : TreeMap UnitKey Transition compare) :
    readyKey? { state with issuing := unit, issueNext := next, queuedSignals := queued, transitions := ran } work =
      readyKey? state work := by
  unfold readyKey?
  rfl

/-- **DC30**: a group root reads no unit: neither a body's finish (`finishKey_unit`) nor a compensation run's readiness
(`readyKey_unit`) is keyed by the unit that queued it. -/
theorem groupKey_unit (ctx : Ctx) (state : State) (work : SignalWork) (unit : UnitKey) (next : Nat) :
    groupKey? ctx { state with issuing := unit, issueNext := next } work = groupKey? ctx state work := by
  unfold groupKey?
  rw [finishKey_unit, ← readyKey_unit state work unit next state.queuedSignals state.transitions]

/-- A group root is a completion's finish root, or the readiness root its run's anchor gives a readiness work's
ordinal, the run being one `readyKey?` found (DC30, #196 L2). -/
theorem groupKey_keyed {ctx : Ctx} {state : State} {work : SignalWork} {key : UnitKey}
    (keyed : groupKey? ctx state work = .ok (some key)) :
    (work.completion = true ∧ ∃ scope element ordinal, UnitKey.finishUnit? scope element ordinal = some key) ∨
      ∃ scope trigger ordinal, work.ready = some (scope, trigger, ordinal) ∧ ∃ record,
        state.slots.compensation.runMap.get? { scope, trigger } = some record ∧
          UnitKey.readyUnit? scope (record.toRun { scope, trigger }).anchor? ordinal = some key := by
  unfold groupKey? at keyed
  cases finished : finishKey? ctx state work with
  | error _ => rw [finished] at keyed; cases keyed
  | ok found =>
    rw [finished] at keyed
    cases found with
    | some root =>
      cases keyed
      refine .inl ⟨finishKey_completion finished, ?_⟩
      unfold finishKey? at finished
      split at finished
      · cases finished
      · split at finished
        · cases finished; exact ⟨_, _, _, ‹_›⟩
        · cases finished
    | none =>
      unfold readyKey? at keyed
      cases ready : work.ready with
      | none => rw [ready] at keyed; cases keyed
      | some entry =>
        obtain ⟨scope, trigger, ordinal⟩ := entry
        rw [ready] at keyed
        dsimp only at keyed
        split at keyed
        · cases keyed
        · rename_i record found
          split at keyed
          · cases keyed; exact .inr ⟨scope, trigger, ordinal, rfl, record, found, ‹_›⟩
          · cases keyed

/-- A group root is a body's finish root or a compensation run's readiness root (`UnitKey.finishUnit?`,
`UnitKey.readyUnit?`), so no unit's signal step (`Laws.State.finishUnit_apart`, K0.14). -/
theorem groupKey_rooted {ctx : Ctx} {state : State} {work : SignalWork} {key : UnitKey}
    (keyed : groupKey? ctx state work = .ok (some key)) :
    (∃ scope element ordinal, UnitKey.finishUnit? scope element ordinal = some key) ∨
      ∃ scope trigger ordinal, UnitKey.readyUnit? scope trigger ordinal = some key :=
  (groupKey_keyed keyed).imp (·.2) fun ⟨_, _, _, rest⟩ => let ⟨_, _, _, readied⟩ := rest; ⟨_, _, _, readied⟩

/-- An empty batch's group roots are fresh. -/
theorem groupsFresh_nil (state : State) : groupsFresh state [] = true := by
  unfold groupsFresh
  rfl

/-- A signal that takes no group root leaves the rest of its batch's roots to decide freshness. -/
theorem groupsFresh_none (state : State) (rest : List (Option UnitKey)) :
    groupsFresh state (none :: rest) = groupsFresh state rest := by
  simp only [groupsFresh]

/-- Two group roots of one batch that share a key are not fresh, so `Step.conclude` fails the micro-step rather than let
`State.queueBatch` overwrite the first signal with the second (`Laws.Step.conclude_collision`). -/
theorem groupsFresh_repeat {state : State} {key : UnitKey} {rest : List (Option UnitKey)} (again : some key ∈ rest) :
    groupsFresh state (some key :: rest) = false := by
  simp [groupsFresh, again]

/-- What each work's group key says holds of a list of works' group keys, a batch's in `Step.conclude`, at the index
of the work that took it. -/
theorem groupKeys_each {α : Type} {ctx : Ctx} {state : State} {work : α → SignalWork}
    {holds : SignalWork → UnitKey → Prop} (each : ∀ work key, groupKey? ctx state work = .ok (some key) → holds work key) :
    ∀ {items : List α} {groups : List (Option UnitKey)},
      items.mapM (fun item => groupKey? ctx state (work item)) = .ok groups →
      ∀ (index : Nat) (key : UnitKey), groups[index]?.join = some key →
        ∃ item, items[index]? = some item ∧ holds (work item) key
  | [], groups, ran, index, key, found => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at ran
    subst ran
    simp at found
  | item :: rest, groups, ran, index, key, found => by
    simp only [List.mapM_cons, bind, Except.bind, pure, Except.pure] at ran
    split at ran
    · cases ran
    · rename_i first keyedFirst
      split at ran
      · cases ran
      · rename_i others keyedRest
        cases ran
        cases index with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.join_some] at found
          subst found
          exact ⟨item, rfl, each _ _ keyedFirst⟩
        | succ index =>
          simp only [List.getElem?_cons_succ] at found ⊢
          exact groupKeys_each each keyedRest index key found

/-- The group keys of a list of works, a batch's in `Step.conclude`, key completions and readinesses only. -/
theorem groupKeys_grouped {α : Type} {ctx : Ctx} {state : State} {work : α → SignalWork} {items : List α}
    {groups : List (Option UnitKey)} (ran : items.mapM (fun item => groupKey? ctx state (work item)) = .ok groups)
    (index : Nat) (key : UnitKey) (found : groups[index]?.join = some key) :
    ∃ item, items[index]? = some item ∧ ((work item).completion = true ∨ (work item).ready.isSome = true) :=
  groupKeys_each (fun _ _ => groupKey_grouped) ran index key found

/-- The group roots `groupsFresh` admits: none is queued, and no two share a key (K0.14). -/
theorem groupsFresh_spec {state : State} :
    ∀ {groups : List (Option UnitKey)}, groupsFresh state groups = true →
      (∀ (index : Nat) (root : UnitKey), groups[index]?.join = some root → state.queuedSignals.contains root = false) ∧
        ∀ (i j : Nat) (root : UnitKey), groups[i]?.join = some root → groups[j]?.join = some root → i = j
  | [], _ => ⟨fun _ _ found => by simp at found, fun _ _ _ found => by simp at found⟩
  | none :: rest, fresh => by
    obtain ⟨unqueued, apart⟩ := groupsFresh_spec (groups := rest) (by simpa only [groupsFresh] using fresh)
    refine ⟨fun index root found => ?_, fun i j root foundI foundJ => ?_⟩
    · cases index with
      | zero => simp at found
      | succ index => exact unqueued index root (by simpa using found)
    · cases i with
      | zero => simp at foundI
      | succ i =>
        cases j with
        | zero => simp at foundJ
        | succ j => exact congrArg (· + 1) (apart i j root (by simpa using foundI) (by simpa using foundJ))
  | some key :: rest, fresh => by
    simp only [groupsFresh, Bool.and_eq_true, Bool.not_eq_true'] at fresh
    obtain ⟨⟨outside, unqueuedKey⟩, restFresh⟩ := fresh
    obtain ⟨unqueued, apart⟩ := groupsFresh_spec restFresh
    have absent : ∀ j : Nat, rest[j]?.join ≠ some key := fun j found => by
      cases listed : rest[j]? with
      | none => simp [listed] at found
      | some entry =>
        simp only [listed, Option.join_some] at found
        subst found
        have inside : rest.contains (some key) = true := List.contains_iff_mem.mpr (List.mem_of_getElem? listed)
        rw [outside] at inside
        cases inside
    refine ⟨fun index root found => ?_, fun i j root foundI foundJ => ?_⟩
    · cases index with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.join_some, Option.some.injEq] at found
        exact found ▸ unqueuedKey
      | succ index => exact unqueued index root (by simpa using found)
    · cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.join_some, Option.some.injEq] at foundI
        subst foundI
        cases j with
        | zero => rfl
        | succ j => exact absurd (by simpa using foundJ) (absent j)
      | succ i =>
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.join_some, Option.some.injEq] at foundJ
          subst foundJ
          exact absurd (by simpa using foundI) (absent i)
        | succ j => exact congrArg (· + 1) (apart i j root (by simpa using foundI) (by simpa using foundJ))

/-- The group keys of a list of works, a batch's in `Step.conclude`, are finish or readiness roots. -/
theorem groupKeys_rooted {α : Type} {ctx : Ctx} {state : State} {work : α → SignalWork} {items : List α}
    {groups : List (Option UnitKey)} (ran : items.mapM (fun item => groupKey? ctx state (work item)) = .ok groups)
    (index : Nat) (key : UnitKey) (found : groups[index]?.join = some key) :
    (∃ scope element ordinal, UnitKey.finishUnit? scope element ordinal = some key) ∨
      ∃ scope trigger ordinal, UnitKey.readyUnit? scope trigger ordinal = some key :=
  let ⟨_, _, rooted⟩ := groupKeys_each (fun _ _ => groupKey_rooted) ran index key found
  rooted

end Kernel.Laws.Step
