module

public import Kernel.State.Summarized
import all Kernel.State.Summarized
import Kernel.Laws.State
public import Kernel.Laws.State.Parked
public import Kernel.Laws.State.Rounds
public import Kernel.Laws.State.Items

/-! # Laws of the kernel state: the owner primitives of the summarized fields

What each primitive of `Kernel.State.Summarized` writes: its one field, as the update the feature made before the
primitive owned it, so every law stated over that update reads the primitive through these equations. The one module that
sees `Kernel.State.Summarized`'s bodies. Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.State

open Kernel

theorem offerCounted_def (state : State) (unit : UnitKey) : state.offerCounted unit = match unit.offerBase? with
    | some base =>
      if state.transitions.contains unit then state.offerRounds
      else state.offerRounds.insert base (state.offerRounds.getD base 0 + 1)
    | none => state.offerRounds := by
  unfold State.offerCounted; cases unit.offerBase? <;> rfl

/-- The offer index once a unit journals reads only the transitions and the offer index. -/
theorem offerCounted_congr {s t : State} {unit : UnitKey} (transitions : t.transitions = s.transitions)
    (rounds : t.offerRounds = s.offerRounds) : t.offerCounted unit = s.offerCounted unit := by
  simp only [offerCounted_def, transitions, rounds]

theorem takeToken_eq (state : State) (unit : UnitKey) :
    state.takeToken unit = { state with
      queuedTokens := state.queuedTokens.erase unit
      busyCount := busyUnmark state.busyCount ((state.queuedTokens[unit]?).toList.map (·.busyScope))
      idled := idleReport state.idled unit ((state.queuedTokens[unit]?).toList.map (·.busyScope))
      tokensIn := tokensReplaced state.tokensIn ((state.queuedTokens[unit]?).map (·.busyScope)) unit
      reachIn := reachUnmark state.reachIn ((state.queuedTokens[unit]?).toList.flatMap Token.flowReach), reporting := state.reachReported (((state.queuedTokens[unit]?).toList.flatMap Token.flowReach).map (·.1)) } := by
  simp only [State.takeToken]

theorem tokensOf_eq (state : State) (scope : ScopeOccurrenceId) : state.tokensOf scope =
    (state.tokensIn.getD scope ∅).keys.filterMap (state.queuedTokens[·]?) ++ state.batchTokens.filter (·.busyScope == scope) := by
  simp only [State.tokensOf]

/-- Taking a token off the queue commutes with setting the issuer. -/
theorem takeToken_issuing (state : State) (unit issuing : UnitKey) (next : Nat) :
    { state.takeToken unit with issuing, issueNext := next } = { state with issuing, issueNext := next }.takeToken unit := by
  simp only [State.takeToken, reachReported_def]

theorem rekindItem_eq (state : State) (id : ItemKey) (kind : OpenKind) :
    state.rekindItem id kind = { state with
      openItems := state.openItems.modify id fun item => { item with kind }
      reachIn := reachUnmark (reachMark state.reachIn ((state.openItems[id]?).toList.flatMap fun item => OpenItem.elementReach { item with kind }))
        ((state.openItems[id]?).toList.flatMap OpenItem.elementReach)
      reporting := state.reachReported ((((state.openItems[id]?).toList.flatMap fun item => OpenItem.elementReach { item with kind }) ++
        (state.openItems[id]?).toList.flatMap OpenItem.elementReach).map (·.1)) } := by
  unfold State.rekindItem; rfl

/-- **Rekinding the item under `id` is rekinding every item naming `id`** wherever every item sits under its own
identifier (`KeyedBy`). -/
theorem rekindItem_map {state : State} (keyed : KeyedBy state.openItems) (id : ItemKey) (kind : OpenKind) :
    state.rekindItem id kind =
      { state with
      openItems := state.openItems.map fun _ item => if item.id == id then { item with kind } else item
      reachIn := reachUnmark (reachMark state.reachIn ((state.openItems[id]?).toList.flatMap fun item => OpenItem.elementReach { item with kind }))
        ((state.openItems[id]?).toList.flatMap OpenItem.elementReach)
      reporting := state.reachReported ((((state.openItems[id]?).toList.flatMap fun item => OpenItem.elementReach { item with kind }) ++
        (state.openItems[id]?).toList.flatMap OpenItem.elementReach).map (·.1)) } := by
  rw [rekindItem_eq]
  congr 1
  refine Std.ExtTreeMap.ext_getElem? fun x => ?_
  rw [Std.ExtTreeMap.getElem?_modify, Std.ExtTreeMap.getElem?_map]
  cases found : state.openItems[x]? with
  | none =>
    split
    · rename_i same
      rw [Std.LawfulEqCmp.eq_of_compare same, found]; rfl
    · rfl
  | some item =>
    have named := keyed x item found
    split
    · rename_i same
      have equal := Std.LawfulEqCmp.eq_of_compare same
      subst equal
      simp [found, named]
    · rename_i differ
      have other : (item.id == id) = false := by
        rw [named]
        cases h : (x == id)
        · rfl
        · exact absurd (by rw [beq_iff_eq.mp h]; exact Std.ReflCmp.compare_self) differ
      simp only [Option.map_some, other, Bool.false_eq_true, ↓reduceIte]

theorem park_eq (state : State) (waiting : Parked) :
    state.park waiting = { state with
      slots := { state.slots with
        parkedMap := state.slots.parkedMap.insert waiting.occurrence waiting.flow
        parkedIndex := ((state.slots.parkedMap[waiting.occurrence]?).elim state.slots.parkedIndex fun flow =>
          state.slots.parkedIndex.erase (Parked.placeAt 0 { occurrence := waiting.occurrence, flow })).insert (waiting.placeAt 0) ()
        parkedBy := parkedReport state.slots.parkedBy state.issuing
          (waiting :: (state.slots.parkedMap[waiting.occurrence]?).toList.map fun flow => { occurrence := waiting.occurrence, flow }) }
      busyCount := busyUnmark (busyMark state.busyCount [waiting.occurrence.scope])
        ((state.slots.parkedMap[waiting.occurrence]?).toList.map fun _ => waiting.occurrence.scope)
      idled := idleReport state.idled state.issuing
        ((state.slots.parkedMap[waiting.occurrence]?).toList.map fun _ => waiting.occurrence.scope)
      reachIn := reachUnmark (reachMark state.reachIn waiting.reach)
        ((state.slots.parkedMap[waiting.occurrence]?).toList.flatMap fun flow => Parked.reach { occurrence := waiting.occurrence, flow }), reporting := state.reachReported ((waiting.reach ++ (state.slots.parkedMap[waiting.occurrence]?).toList.flatMap fun flow => Parked.reach { occurrence := waiting.occurrence, flow }).map (·.1)) } := by
  unfold State.park; rfl

/-- A list without duplicates read off `eraseDups`. -/
theorem nodup_eraseDups {α : Type} [BEq α] [LawfulBEq α] : ∀ (l : List α), l.eraseDups.Nodup
  | [] => by simp
  | a :: rest => by
    rw [List.eraseDups_cons, List.nodup_cons]
    have : (rest.filter fun b => !b == a).length < rest.length + 1 :=
      Nat.lt_succ_of_le (List.length_filter_le _ _)
    refine ⟨fun inside => ?_, nodup_eraseDups _⟩
    have := (List.mem_filter.mp (List.mem_eraseDups.mp inside)).2
    simp at this
termination_by l => l.length

/-- What `unpark` takes off: the arrivals of `consumed` the map holds. -/
theorem mem_unparkedOf {m : ParkedMap} {consumed : List Parked} {w : Parked} :
    w ∈ State.unparkedOf m consumed ↔ w ∈ parkedList m ∧ consumed.contains w = true := by
  simp only [State.unparkedOf, List.mem_eraseDups, List.mem_filter, beq_iff_eq, mem_parkedList, List.contains_iff_mem]
  exact ⟨fun ⟨a, b⟩ => ⟨b, a⟩, fun ⟨a, b⟩ => ⟨b, a⟩⟩

/-- What `unpark` takes off is, up to order, the arrivals the old filter took off. -/
theorem unparkedOf_perm (m : ParkedMap) (consumed : List Parked) :
    (State.unparkedOf m consumed).Perm ((parkedList m).filter (consumed.contains ·)) := by
  refine (List.perm_ext_iff_of_nodup (nodup_eraseDups _) ((parkedList_nodup m).filter _)).mpr fun w => ?_
  exact mem_unparkedOf.trans List.mem_filter.symm

/-- Erasing the keys of what `unpark` takes off is the filter it replaced. -/
theorem unparked_erase (m : ParkedMap) (consumed : List Parked) :
    (State.unparkedOf m consumed).foldl (fun parked waiting => parked.erase waiting.occurrence) m =
      m.filter fun occurrence flow => !consumed.contains { occurrence, flow } := by
  have erased := Range.foldl_erase_eq_filter ((State.unparkedOf m consumed).map (·.occurrence)) m
  rw [List.foldl_map] at erased
  rw [erased]
  refine Std.ExtTreeMap.ext_getElem? fun k => ?_
  simp only [Std.ExtTreeMap.getElem?_filter']
  cases found : m[k]? with
  | none => rfl
  | some flow =>
    simp only [Option.filter]
    congr 1
    have listed : (⟨k, flow⟩ : Parked) ∈ parkedList m := mem_parkedList.mpr found
    have keyed : (((State.unparkedOf m consumed).map (·.occurrence)).contains k) = consumed.contains ⟨k, flow⟩ := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.contains_iff_mem, List.mem_map]
      constructor
      · rintro ⟨w, inside, rfl⟩
        obtain ⟨wListed, wConsumed⟩ := mem_unparkedOf.mp inside
        have := (mem_parkedList.mp wListed).symm.trans found
        cases w; cases this
        simpa using wConsumed
      · intro inside
        exact ⟨⟨k, flow⟩, mem_unparkedOf.mpr ⟨listed, by simpa using inside⟩, rfl⟩
    rw [keyed]

/-- **Multiplicity of the parked arrivals** (K0.14): parking an occurrence that is not parked adds one arrival; the one
caller parks only then (`Feature.Flow`'s `contains` test). -/
theorem park_size (state : State) (waiting : Parked) (unparked : state.slots.parkedMap.contains waiting.occurrence = false) :
    (state.park waiting).slots.parkedMap.size = state.slots.parkedMap.size + 1 := by
  rw [park_eq, Std.ExtTreeMap.size_insert, unparked]
  simp only [Bool.false_eq_true, ↓reduceIte]

theorem unpark_eq (state : State) (consumed : List Parked) :
    state.unpark consumed =
      { state with
        slots := { state.slots with
          parkedMap := state.slots.parkedMap.filter fun occurrence flow => !consumed.contains { occurrence, flow }
          parkedIndex := (State.unparkedOf state.slots.parkedMap consumed).foldl (fun index waiting => index.erase (waiting.placeAt 0))
            state.slots.parkedIndex
          parkedBy := parkedReport state.slots.parkedBy state.issuing (State.unparkedOf state.slots.parkedMap consumed) }
        busyCount := busyUnmark state.busyCount ((State.unparkedOf state.slots.parkedMap consumed).map (·.occurrence.scope))
        idled := idleReport state.idled state.issuing ((State.unparkedOf state.slots.parkedMap consumed).map (·.occurrence.scope))
        reachIn := reachUnmark state.reachIn ((State.unparkedOf state.slots.parkedMap consumed).flatMap Parked.reach), reporting := state.reachReported (((State.unparkedOf state.slots.parkedMap consumed).flatMap Parked.reach).map (·.1)) } := by
  unfold State.unpark
  dsimp only
  rw [unparked_erase]

/-- Keeping a held occurrence's start values rewrites its held entry and nothing else. -/
theorem holdWrites_eq (state : State) (id : OccurrenceId) (writes : List (String × Value)) :
    state.holdWrites id writes =
      { state with slots := { state.slots with
          heldMap := state.slots.heldMap.modify id fun entry => { entry with writes } } } := by
  unfold State.holdWrites; rfl

theorem putHeld_eq (state : State) (occurrence : Occurrence) :
    state.putHeld occurrence =
      { state with
        slots := { state.slots with heldMap := state.slots.heldMap.insert occurrence.id { scope := occurrence.scope } }
        busyCount := busyUnmark (busyMark state.busyCount [occurrence.scope]) ((state.slots.heldMap[occurrence.id]?).map (·.scope)).toList
        idled := idleReport state.idled state.issuing ((state.slots.heldMap[occurrence.id]?).map (·.scope)).toList
        reachIn := reachUnmark (reachMark state.reachIn (Held.reach { occurrence := occurrence.id, scope := occurrence.scope }))
          ((state.slots.heldMap[occurrence.id]?).toList.flatMap fun entry => Held.reach { occurrence := occurrence.id, scope := entry.scope }), reporting := state.reachReported ((Held.reach { occurrence := occurrence.id, scope := occurrence.scope } ++ (state.slots.heldMap[occurrence.id]?).toList.flatMap fun entry => Held.reach { occurrence := occurrence.id, scope := entry.scope }).map (·.1)) } := by
  unfold State.putHeld; rfl

theorem retain_eq (state : State) (taken : List Issue) (added : List Compensable) :
    state.retain taken added = { state with slots := { state.slots with compensation := { state.slots.compensation with
      retained := (state.slots.compensation.retained.without taken).adding (·.completion) id added
      retainedIn := retainedReindex state.slots.compensation.retainedIn state.slots.compensation.retained
        ((state.slots.compensation.retained.without taken).adding (·.completion) id added) (taken ++ added.map (·.completion))
      touchedRetained := (state.slots.compensation.touchedRetained.without taken).adding (·.completion) (fun _ => ()) added } } } := by
  unfold State.retain; rfl

theorem storeRun_eq (state : State) (run : CompensationRun) :
    state.storeRun run = { state with slots := { state.slots with compensation := state.slots.compensation.putRun run }
                                      reporting := state.reachReported (state.slots.compensation.putReach run) } := by
  unfold State.storeRun; rfl

theorem startRun_eq (state : State) (run : CompensationRun) :
    state.startRun run =
      { state with slots := { state.slots with
          compensation := { state.slots.compensation.putRun run with
            retained := state.slots.compensation.retained.without run.pending.keys
            retainedIn := retainedReindex state.slots.compensation.retainedIn state.slots.compensation.retained
              (state.slots.compensation.retained.without run.pending.keys) run.pending.keys
            touchedRetained := state.slots.compensation.touchedRetained.without run.pending.keys } }
                   reporting := state.reachReported (state.slots.compensation.putReach run) } := by
  unfold State.startRun; rfl

theorem eraseRun_eq (state : State) (key : RunKey) :
    state.eraseRun key = { state with slots := { state.slots with compensation := state.slots.compensation.removeRun key }
                                      reporting := state.reachReported (state.slots.compensation.removeReach key) } := by
  unfold State.eraseRun; rfl

theorem unholdRun_eq (state : State) (key : RunKey) (context : ScopeOccurrenceId) :
    state.unholdRun key context =
      { state with slots := { state.slots with compensation := state.slots.compensation.unholdContext key context } } := by
  unfold State.unholdRun; rfl

theorem dropRuns_eq (state : State) (inside : List ScopeOccurrenceId) :
    state.dropRuns inside = { state with slots := { state.slots with compensation := state.slots.compensation.dropScopes inside }
                                         reporting := state.reachReported (state.slots.compensation.dropReach inside) } := by
  unfold State.dropRuns; rfl

/-- **Multiplicity of the held occurrences** (K5a): holding an occurrence that is not held adds one held entry. Its
callers, the arrivals of an Activity and of a Multi-Instance body, hold the occurrence `Step.begin` has just begun,
which no held entry names (`Laws.Step.begin_unheld`). -/
theorem putHeld_size (state : State) (occurrence : Occurrence)
    (unheld : state.slots.heldMap.contains occurrence.id = false) :
    (state.putHeld occurrence).slots.heldMap.size = state.slots.heldMap.size + 1 := by
  rw [putHeld_eq, Std.ExtTreeMap.size_insert, unheld]
  simp only [Bool.false_eq_true, ↓reduceIte]

/-- A run is under its key once put; a key no run has gains one run. -/
theorem putRun_size (compensation : Compensations) (run : CompensationRun)
    (unkeyed : compensation.runMap.contains run.key = false) :
    (compensation.putRun run).runMap.size = compensation.runMap.size + 1 := by
  rw [putRun_def]
  dsimp only
  rw [RunMap.put_eq, Std.ExtTreeMap.size_insert, unkeyed]
  simp only [Bool.false_eq_true, ↓reduceIte]

/-- **Multiplicity of the compensation runs** (K5a): a new run under a key no run has adds one run. Its caller,
`Hooks.compensate`, starts it under the `(scope, trigger)` of a compensation taken off the queue, which no run has
(`Proofs.Compensation.compensationsFresh`). -/
theorem startRun_size (state : State) (run : CompensationRun)
    (unkeyed : state.slots.compensation.runMap.contains run.key = false) :
    (state.startRun run).slots.compensation.runMap.size = state.slots.compensation.runMap.size + 1 := by
  rw [startRun_eq]
  exact putRun_size _ run unkeyed

/-- A run stored under a key no run has adds one run: a group's nested run, under the context its handler's begin has
just entered (`Proofs.Compensation.entered_fresh`). -/
theorem storeRun_size (state : State) (run : CompensationRun)
    (unkeyed : state.slots.compensation.runMap.contains run.key = false) :
    (state.storeRun run).slots.compensation.runMap.size = state.slots.compensation.runMap.size + 1 := by
  rw [storeRun_eq]
  exact putRun_size _ run unkeyed

/-! ## The offer index's one writer (`Kernel.Laws.State.Rounds`) -/

/-- The one writer keeps the offer index counted: a transition journalled under `unit` adds one offer under its round-0
unit when it is new (`State.offerCounted`). -/
theorem RoundsCounted.journal {s t : State} {unit : UnitKey} {transition : Transition} (counted : RoundsCounted s)
    (transitions : t.transitions = s.transitions.insert unit transition) (index : t.offerRounds = s.offerCounted unit) :
    RoundsCounted t := fun base => by
  rw [index, transitions, size_filter_insert, ← counted base]
  unfold State.offerCounted
  cases offered : unit.offerBase? with
  | none => simp
  | some unitBase =>
    cases present : s.transitions.contains unit with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ite_false, Bool.not_false, Bool.true_and, beq_iff_eq, Option.some.injEq]
      rw [Std.ExtTreeMap.getD_insert]
      by_cases same : unitBase = base
      · subst same; simp
      · have other : compare unitBase base ≠ .eq := fun eq => same (Std.LawfulEqOrd.eq_of_compare eq)
        simp [other, same]

/-- Two units journalled in either order count their offers alike: each new to the transitions the other left, the
counts under their round-0 units commute (`Laws.Step.scope_entries_commute`). -/
theorem offerCounted_comm {s a b x y : State} {u v : UnitKey} {tu tv : Transition} (distinct : u ≠ v)
    (newU : s.transitions.contains u = false) (newV : s.transitions.contains v = false)
    (xt : x.transitions = s.transitions) (xr : x.offerRounds = s.offerRounds) (yt : y.transitions = s.transitions)
    (yr : y.offerRounds = s.offerRounds) (at_ : a.transitions = s.transitions.insert u tu)
    (ar : a.offerRounds = x.offerCounted u) (bt : b.transitions = s.transitions.insert v tv)
    (br : b.offerRounds = y.offerCounted v) :
    a.offerCounted v = b.offerCounted u := by
  have otherV : (s.transitions.insert u tu).contains v = false := by
    rw [Std.ExtTreeMap.contains_insert]; simp [newV, distinct]
  have otherU : (s.transitions.insert v tv).contains u = false := by
    rw [Std.ExtTreeMap.contains_insert]; simp [newU, Ne.symm distinct]
  unfold State.offerCounted
  rw [at_, ar, bt, br, otherV, otherU]
  unfold State.offerCounted
  rw [xt, xr, yt, yr, newU, newV]
  cases offeredU : u.offerBase? <;> cases offeredV : v.offerBase? <;> simp only [Bool.false_eq_true, ite_false]
  rename_i bu bv
  apply Std.ExtTreeMap.ext_getElem?
  intro key
  simp only [Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getD_insert]
  by_cases su : compare bu key = .eq <;> by_cases sv : compare bv key = .eq
  · obtain rfl := Std.LawfulEqOrd.eq_of_compare su
    obtain rfl := Std.LawfulEqOrd.eq_of_compare sv
    simp only [Std.ReflCmp.compare_self, ite_true]
  · obtain rfl := Std.LawfulEqOrd.eq_of_compare su
    simp [sv]
  · obtain rfl := Std.LawfulEqOrd.eq_of_compare sv
    simp [su]
  · simp [su, sv]

end Kernel.Laws.State
