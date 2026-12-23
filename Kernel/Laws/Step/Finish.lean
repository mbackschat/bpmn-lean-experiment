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

/-- Under `orderInvariant` a micro-step whose unit's last step, or whose root, is an offer is an offered join firing. -/
theorem offerFiring_offer {ctx : Ctx} {state : State} (invariant : ctx.program.options.branchSchedule = .orderInvariant)
    (offer : (∃ parent index round, state.issuing.parent? = some (parent, .offer index round)) ∨
      ∃ name round, state.issuing.parent? = none ∧ state.issuing.root = .offer name round) : offerFiring ctx state = true := by
  unfold offerFiring
  simp only [invariant]
  rcases offer with ⟨parent, index, ⟨round, made⟩⟩ | ⟨name, round, ⟨alone, root⟩⟩
  · rw [made]
  · rw [alone, root]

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

/-- A work that finishes a body is, under `orderInvariant`, a completion acting on one occurrence a Multi-Instance
record keys. -/
theorem finishOf_isSome {ctx : Ctx} {state : State} {work : SignalWork}
    (finishes : (finishOf? ctx state work).isSome = true) :
    ctx.program.options.branchSchedule = .orderInvariant ∧ work.completion = true ∧
      ∃ body, work.acts = [body] ∧ (state.slots.multiInstanceMap[body]?).isSome = true := by
  unfold finishOf? at finishes
  split at finishes
  · cases finishes
  · rename_i schedule
    split at finishes
    · rename_i completes acts
      exact ⟨schedule, completes, _, acts, by simpa using finishes⟩
    · cases finishes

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

/-- A work that completes nothing and readies a run has a key only where the run stands (`ready-run-missing`). -/
theorem groupKey_run {ctx : Ctx} {state : State} {work : SignalWork} {scope : ScopeOccurrenceId}
    {trigger : OccurrenceName} {ordinal : Nat} {key : Option UnitKey} (quiet : work.completion = false)
    (readies : work.ready = some (scope, trigger, ordinal)) (keyed : groupKey? ctx state work = .ok key) :
    ∃ record, state.slots.compensation.runMap.get? { scope, trigger } = some record := by
  have unfinished : finishOf? ctx state work = none := by
    unfold finishOf?; split <;> simp [quiet]
  cases found : state.slots.compensation.runMap.get? { scope, trigger } with
  | some record => exact ⟨record, rfl⟩
  | none =>
    simp only [Std.ExtTreeMap.get?_eq_getElem?] at found
    simp [groupKey?, finishKey?, unfinished, readyKey?, readies, found, bind, Except.bind] at keyed

/-- A work that completes nothing and readies a run is keyed under the run's readiness root at its ordinal: the converse
of `groupKey_keyed`'s readiness half. -/
theorem groupKey_ready {ctx : Ctx} {state : State} {work : SignalWork} {scope : ScopeOccurrenceId}
    {trigger : OccurrenceName} {ordinal : Nat} {record : RunRecord} {key : UnitKey}
    (quiet : work.completion = false) (readies : work.ready = some (scope, trigger, ordinal))
    (found : state.slots.compensation.runMap.get? { scope, trigger } = some record)
    (rooted : UnitKey.readyUnit? scope (record.toRun { scope, trigger }).anchor? ordinal = some key) :
    groupKey? ctx state work = .ok (some key) := by
  have unfinished : finishOf? ctx state work = none := by
    unfold finishOf?; split <;> simp [quiet]
  simp only [Std.ExtTreeMap.get?_eq_getElem?] at found
  simp [groupKey?, finishKey?, unfinished, readyKey?, readies, found, rooted, bind, Except.bind]

/-- A group root is a body's finish root or a compensation run's readiness root (`UnitKey.finishUnit?`,
`UnitKey.readyUnit?`), so no unit's signal step (`Laws.State.finishUnit_apart`, K0.14). -/
theorem groupKey_rooted {ctx : Ctx} {state : State} {work : SignalWork} {key : UnitKey}
    (keyed : groupKey? ctx state work = .ok (some key)) :
    (∃ scope element ordinal, UnitKey.finishUnit? scope element ordinal = some key) ∨
      ∃ scope trigger ordinal, UnitKey.readyUnit? scope trigger ordinal = some key :=
  (groupKey_keyed keyed).imp (·.2) fun ⟨_, _, _, rest⟩ => let ⟨_, _, _, readied⟩ := rest; ⟨_, _, _, readied⟩

/-- `freeOrdinal`'s search: every ordinal it passes is taken, and it stops at a free one unless its fuel runs out. -/
private theorem least_spec (taken : Nat → Bool) : ∀ (fuel ordinal : Nat),
    (∀ p, ordinal ≤ p → p < freeOrdinal.least taken fuel ordinal → taken p = true) ∧
      (taken (freeOrdinal.least taken fuel ordinal) = false ∨ freeOrdinal.least taken fuel ordinal = ordinal + fuel)
  | 0, ordinal => by
    simp only [freeOrdinal.least]
    exact ⟨fun p low high => absurd high (Nat.not_lt.mpr low), .inr rfl⟩
  | fuel + 1, ordinal => by
    simp only [freeOrdinal.least]
    split
    · rename_i here
      obtain ⟨below, stop⟩ := least_spec taken fuel (ordinal + 1)
      refine ⟨fun p low high => ?_, stop.imp_right fun same => by omega⟩
      rcases Nat.eq_or_lt_of_le low with rfl | later
      · exact here
      · exact below p later high
    · rename_i free
      exact ⟨fun p low high => absurd high (Nat.not_lt.mpr low), .inl (by simpa using free)⟩

/-- **A free ordinal's root is queued nowhere and ran nowhere** when the roots `key` numbers are apart: every ordinal
the search passes has its root queued or run, and more such roots than the queue and the closure's transitions hold do
not exist, so the search stops at a free ordinal before its fuel runs out (#196 L2, the finish half's queue). -/
theorem freeOrdinal_free {state : State} {key : Nat → Option UnitKey}
    (apart : ∀ i j k, key i = some k → key j = some k → i = j) :
    ((key (freeOrdinal state key)).any fun k => state.queuedSignals.contains k || state.transitions.contains k) = false := by
  unfold freeOrdinal
  generalize sized : state.queuedSignals.size + state.transitions.size = fuel
  obtain ⟨below, stop⟩ := least_spec (fun ordinal => (key ordinal).any fun k =>
    state.queuedSignals.contains k || state.transitions.contains k) fuel 0
  rcases stop with free | ran
  · exact free
  rw [ran, Nat.zero_add] at below ⊢
  refine Bool.eq_false_iff.mpr fun last => ?_
  have held : ∀ p ∈ List.range (fuel + 1), ∃ k, key p = some k ∧
      k ∈ state.queuedSignals.keys ++ state.transitions.keys := fun p inside => by
    have taken : ((key p).any fun k => state.queuedSignals.contains k || state.transitions.contains k) = true := by
      rcases Nat.lt_or_ge p fuel with early | late
      · exact below p (Nat.zero_le _) early
      · rw [show p = fuel by have := List.mem_range.mp inside; omega]
        exact last
    obtain ⟨k, found, contained⟩ := (Option.any_eq_true _ _).mp taken
    refine ⟨k, found, ?_⟩
    rcases Bool.or_eq_true_iff.mp contained with queued | ran
    · exact List.mem_append_left _ (Std.ExtTreeMap.mem_keys.mpr (Std.ExtTreeMap.mem_iff_contains.mpr queued))
    · exact List.mem_append_right _ (Std.ExtTreeMap.mem_keys.mpr (Std.ExtTreeMap.mem_iff_contains.mpr ran))
  have distinct : ((List.range (fuel + 1)).map key).Nodup :=
    List.pairwise_map.mpr (List.nodup_range.imp_of_mem fun first second differ same => by
      obtain ⟨k, found, -⟩ := held _ first
      exact differ (apart _ _ k found (same ▸ found)))
  have within : (List.range (fuel + 1)).map key ⊆ (state.queuedSignals.keys ++ state.transitions.keys).map some :=
    fun entry inside => by
      obtain ⟨p, member, rfl⟩ := List.mem_map.mp inside
      obtain ⟨k, found, listed⟩ := held p member
      exact List.mem_map.mpr ⟨k, listed, found.symm⟩
  have bound := distinct.length_le_of_subset within
  simp only [List.length_map, List.length_range, List.length_append, Std.ExtTreeMap.length_keys] at bound
  omega

/-- **A body's finish root is queued nowhere** (#196 L2, the finish half's queue): its ordinal is the least whose root
is neither queued nor run (`finishOrdinal`), and finish roots of one body differ in their ordinal. Two finishes of one
body in one batch still take one root; admission's `multiInstance.concurrentInstances` refusal is what keeps them out.
The ordinals' apartness is `Laws.State.finishUnit_ordinal`, which this module, below `Kernel.Laws.State.Issue`'s
importers, takes as an argument. -/
theorem finishKey_free {ctx : Ctx} {state : State} {work : SignalWork} {key : UnitKey}
    (apart : ∀ {scope : ScopeOccurrenceId} {element : ElementId} {i j : Nat} {root : UnitKey},
      UnitKey.finishUnit? scope element i = some root → UnitKey.finishUnit? scope element j = some root → i = j)
    (keyed : finishKey? ctx state work = .ok (some key)) : state.queuedSignals.contains key = false := by
  unfold finishKey? at keyed
  split at keyed
  · cases keyed
  · rename_i run _
    split at keyed
    · rename_i rooted
      cases keyed
      have free := freeOrdinal_free (state := state) (key := UnitKey.finishUnit? run.scope run.element)
        fun _ _ _ one two => apart one two
      unfold finishOrdinal at rooted
      rw [rooted] at free
      simp only [Option.any_some, Bool.or_eq_false_iff] at free
      exact free.1
    · cases keyed

/-- A group root is the work's finish root, or, when the work finishes no body, its readiness root. -/
theorem groupKey_split {ctx : Ctx} {state : State} {work : SignalWork} {key : UnitKey}
    (keyed : groupKey? ctx state work = .ok (some key)) :
    finishKey? ctx state work = .ok (some key) ∨
      (finishKey? ctx state work = .ok none ∧ readyKey? state work = .ok (some key)) := by
  unfold groupKey? at keyed
  cases finished : finishKey? ctx state work with
  | error _ => rw [finished] at keyed; cases keyed
  | ok found =>
    rw [finished] at keyed
    cases found with
    | some root => cases keyed; exact .inl rfl
    | none => exact .inr ⟨rfl, keyed⟩

/-- A readiness key is a readiness root. -/
theorem readyKey_rooted {state : State} {work : SignalWork} {key : UnitKey}
    (keyed : readyKey? state work = .ok (some key)) :
    ∃ scope trigger ordinal, UnitKey.readyUnit? scope trigger ordinal = some key := by
  unfold readyKey? at keyed
  split at keyed
  · cases keyed
  · split at keyed
    · cases keyed
    · split at keyed
      · cases keyed; exact ⟨_, _, _, ‹_›⟩
      · cases keyed

/-- A work with a finish key finishes a body. -/
theorem finishKey_finishes {ctx : Ctx} {state : State} {work : SignalWork} {key : UnitKey}
    (keyed : finishKey? ctx state work = .ok (some key)) : (finishOf? ctx state work).isSome = true := by
  unfold finishKey? at keyed
  split at keyed
  · cases keyed
  · rename_i found
    rw [found]
    rfl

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

/-- Each item's group key stands at its index: the converse of `groupKeys_each`. -/
theorem groupKeys_at {α : Type} {ctx : Ctx} {state : State} {work : α → SignalWork} :
    ∀ {items : List α} {groups : List (Option UnitKey)},
      items.mapM (fun item => groupKey? ctx state (work item)) = .ok groups →
      ∀ (index : Nat) (item : α), items[index]? = some item →
        ∃ key, groupKey? ctx state (work item) = .ok key ∧ groups[index]? = some key
  | [], _, _, _, _, found => by simp at found
  | item :: rest, groups, ran, index, other, found => by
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
          simp only [List.getElem?_cons_zero, Option.some.injEq] at found
          subst found
          exact ⟨first, keyedFirst, rfl⟩
        | succ index =>
          simp only [List.getElem?_cons_succ] at found ⊢
          exact groupKeys_at keyedRest index other found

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

/-- Group roots none of which is queued and no two of which share a key are fresh: `groupsFresh_spec` read backwards. -/
theorem groupsFresh_of {state : State} : ∀ {groups : List (Option UnitKey)},
    (∀ (index : Nat) (root : UnitKey), groups[index]?.join = some root → state.queuedSignals.contains root = false) →
    (∀ (i j : Nat) (root : UnitKey), groups[i]?.join = some root → groups[j]?.join = some root → i = j) →
    groupsFresh state groups = true
  | [], _, _ => groupsFresh_nil state
  | none :: rest, unqueued, apart => by
    rw [groupsFresh_none]
    exact groupsFresh_of (fun index root found => unqueued (index + 1) root (by simpa using found))
      fun i j root first second => Nat.succ.inj (apart (i + 1) (j + 1) root (by simpa using first) (by simpa using second))
  | some key :: rest, unqueued, apart => by
    simp only [groupsFresh, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨⟨?_, unqueued 0 key (by simp)⟩, groupsFresh_of (fun index root found => unqueued (index + 1) root
      (by simpa using found)) fun i j root first second =>
        Nat.succ.inj (apart (i + 1) (j + 1) root (by simpa using first) (by simpa using second))⟩
    refine Bool.eq_false_iff.mpr fun inside => ?_
    obtain ⟨j, listed⟩ := List.getElem?_of_mem (List.contains_iff_mem.mp inside)
    have same := apart 0 (j + 1) key (by simp) (by simp [listed])
    cases same

/-- The group keys of a list of works, a batch's in `Step.conclude`, are finish or readiness roots. -/
theorem groupKeys_rooted {α : Type} {ctx : Ctx} {state : State} {work : α → SignalWork} {items : List α}
    {groups : List (Option UnitKey)} (ran : items.mapM (fun item => groupKey? ctx state (work item)) = .ok groups)
    (index : Nat) (key : UnitKey) (found : groups[index]?.join = some key) :
    (∃ scope element ordinal, UnitKey.finishUnit? scope element ordinal = some key) ∨
      ∃ scope trigger ordinal, UnitKey.readyUnit? scope trigger ordinal = some key :=
  let ⟨_, _, rooted⟩ := groupKeys_each (fun _ _ => groupKey_rooted) ran index key found
  rooted

end Kernel.Laws.Step
