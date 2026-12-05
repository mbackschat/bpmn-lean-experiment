module

public import Kernel.Laws.Step.Keeps
public import Kernel.Laws.State.Occurrence
import all Kernel.Step.Idle

/-! # Laws of the step function: the idle index (DC21, DC29)

`Step.IdleRanked.seek` reads off the idle index the idle scope occurrence other than the root whose place is least
among those its reader accepts, from an index that holds the place of every such scope occurrence and possibly places
of scope occurrences gone, busy or moved (`seek_spec`); that place order is the order `Step.leastPosition` picks in
under `Ctx.positionLe` once every fresh position's unit ran (`first_least`). Nothing executable imports this module.
-/

public section

namespace Kernel.Laws.Step

open Kernel Kernel.Step Kernel.Laws.State

instance : Std.LawfulEqCmp idleOrder where
  eq_of_compare {a b} same := by
    simp only [idleOrder, compareLex_eq_eq] at same
    obtain ⟨rank, tag, unit, ⟨number, scope⟩⟩ := same
    have units := Laws.State.breadth_tied unit
    cases a; cases b
    simp only [compareOn] at rank tag number scope units
    rw [Std.LawfulEqOrd.eq_of_compare rank, Std.LawfulEqOrd.eq_of_compare tag, units, Std.LawfulEqOrd.eq_of_compare number,
      Std.LawfulEqOrd.eq_of_compare scope]

theorem mem_foldl_insertPlace : ∀ (places : List IdlePlace) (set : TreeMap IdlePlace Unit idleOrder) (x : IdlePlace),
    x ∈ places.foldl (fun set place => set.insert place ()) set ↔ x ∈ set ∨ x ∈ places
  | [], _, _ => by simp
  | y :: rest, set, x => by
    rw [List.foldl_cons, mem_foldl_insertPlace rest, Std.ExtTreeMap.mem_insert, List.mem_cons]
    constructor
    · rintro ((same | old) | later)
      · exact .inr (.inl (Std.LawfulEqCmp.eq_of_compare same).symm)
      · exact .inl old
      · exact .inr (.inr later)
    · rintro (old | rfl | later)
      · exact .inl (.inr old)
      · exact .inl (.inl Std.ReflCmp.compare_self)
      · exact .inr later

/-- The idle scope occurrences other than the root of `state`, by their places under `schedule` and `log`, are in
`places`. -/
@[expose] def IdleCovered (schedule : BranchSchedule) (log : RunLog) (state : State) (places : TreeMap IdlePlace Unit idleOrder) :
    Prop :=
  ∀ entry ∈ state.scopes, entry.id ≠ State.root → state.idle entry.id = true → idlePlace schedule log entry ∈ places

/-- `IdleCovered` reads of the state only the scope occurrences and the busy index. -/
theorem IdleCovered.of_same {schedule : BranchSchedule} {log : RunLog} {s t : State} {places : TreeMap IdlePlace Unit idleOrder}
    (covered : IdleCovered schedule log s places) (scopes : t.scopeMap = s.scopeMap) (count : t.busyCount = s.busyCount) :
    IdleCovered schedule log t places := fun entry member root idle =>
  covered entry (by simpa only [State.scopes, scopes] using member) root (by rwa [Laws.State.idle_congr count] at idle)

/-- The scope occurrence an index place names, when it is one `state` holds idle at that place. -/
private theorem placed_entry {schedule : BranchSchedule} {log : RunLog} {state : State} (keyed : ScopesKeyed state.scopeMap)
    {entry : ScopeOccurrence} (member : entry ∈ state.scopes) :
    state.scopeMap[(idlePlace schedule log entry).scope]? = some entry :=
  (mem_scopeList_keyed keyed).mp member

/-- What `IdleRanked.seek` reads: the idle scope occurrence other than the root, at its place, whose place is least
among those `accept` takes, or none when `accept` takes none; and an index that still covers every one. -/
theorem seek_spec (schedule : BranchSchedule) (log : RunLog) (state : State) (accept : ScopeOccurrence → Bool)
    (keyed : ScopesKeyed state.scopeMap) :
    ∀ (fuel : Nat) (places : TreeMap IdlePlace Unit idleOrder) (skipped : List IdlePlace), places.size ≤ fuel →
      (∀ entry ∈ state.scopes, entry.id ≠ State.root → state.idle entry.id = true →
        idlePlace schedule log entry ∈ places ∨ idlePlace schedule log entry ∈ skipped ∧ accept entry = false) →
      (∀ entry, (IdleRanked.seek schedule log state accept fuel places skipped).1 = some entry →
        entry ∈ state.scopes ∧ entry.id ≠ State.root ∧ state.idle entry.id = true ∧ accept entry = true ∧
          ∀ other ∈ state.scopes, other.id ≠ State.root → state.idle other.id = true → accept other = true →
            idleOrder (idlePlace schedule log entry) (idlePlace schedule log other) ≠ .gt) ∧
      ((IdleRanked.seek schedule log state accept fuel places skipped).1 = none →
        ∀ other ∈ state.scopes, other.id ≠ State.root → state.idle other.id = true → accept other = false) ∧
      IdleCovered schedule log state (IdleRanked.seek schedule log state accept fuel places skipped).2 := by
  have restore : ∀ (places : TreeMap IdlePlace Unit idleOrder) (skipped : List IdlePlace),
      (∀ entry ∈ state.scopes, entry.id ≠ State.root → state.idle entry.id = true →
        idlePlace schedule log entry ∈ places ∨ idlePlace schedule log entry ∈ skipped ∧ accept entry = false) →
      IdleCovered schedule log state (skipped.foldl (fun places place => places.insert place ()) places) :=
    fun places skipped covered entry member root idle => (mem_foldl_insertPlace _ _ _).mpr
      ((covered entry member root idle).imp_right (·.1))
  have emptied : ∀ (places : TreeMap IdlePlace Unit idleOrder) (skipped : List IdlePlace), places = ∅ →
      (∀ entry ∈ state.scopes, entry.id ≠ State.root → state.idle entry.id = true →
        idlePlace schedule log entry ∈ places ∨ idlePlace schedule log entry ∈ skipped ∧ accept entry = false) →
      ∀ other ∈ state.scopes, other.id ≠ State.root → state.idle other.id = true → accept other = false :=
    fun places skipped empty covered other member root idle => by
      rcases covered other member root idle with inside | ⟨_, refused⟩
      · rw [empty] at inside; simp at inside
      · exact refused
  intro fuel
  induction fuel with
  | zero =>
    intro places skipped size covered
    have empty : places = ∅ := Std.ExtTreeMap.eq_empty_iff_size_eq_zero.mpr (by omega)
    exact ⟨fun _ none => (by simp [IdleRanked.seek] at none), fun _ => emptied places skipped empty covered,
      restore places skipped covered⟩
  | succ fuel ih =>
    intro places skipped size covered
    unfold IdleRanked.seek
    split
    · next empty =>
      have empty := Std.ExtTreeMap.minKey?_eq_none_iff.mp empty
      exact ⟨fun _ none => (by simp at none), fun _ => emptied places skipped empty covered, restore places skipped covered⟩
    · next place chosen =>
      obtain ⟨member, least⟩ := Std.ExtTreeMap.minKey?_eq_some_iff_mem_and_forall.mp chosen
      have fewer : (places.erase place).size ≤ fuel := by
        simp only [Std.ExtTreeMap.size_erase, Std.ExtTreeMap.mem_iff_contains.mp member, ↓reduceIte]
        omega
      -- a place other than `place` of an idle scope occurrence stays in the index once `place` is erased
      have away : ∀ entry, idlePlace schedule log entry ≠ place → idlePlace schedule log entry ∈ places →
          idlePlace schedule log entry ∈ places.erase place := fun entry ne inside =>
        Std.ExtTreeMap.mem_erase.mpr ⟨fun same => ne (Std.LawfulEqCmp.eq_of_compare same).symm, inside⟩
      have valid : ∀ entry ∈ state.scopes, entry.id ≠ State.root → state.idle entry.id = true →
          idlePlace schedule log entry = place →
            state.scopeMap[place.scope]? = some entry ∧ (entry.id != State.root && state.idle entry.id &&
              idleOrder place (idlePlace schedule log entry) == .eq) = true := fun entry inside root idle same => by
        refine ⟨same ▸ placed_entry keyed inside, ?_⟩
        rw [← same]
        simp [root, idle, Std.ReflCmp.compare_self]
      split
      · next entry found =>
        have entryMember : entry ∈ state.scopes := mem_scopeList.mpr ⟨_, found⟩
        split
        · next held =>
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at held
          obtain ⟨⟨root, idle⟩, at_⟩ := held
          have placeEq : place = idlePlace schedule log entry := Std.LawfulEqCmp.eq_of_compare at_
          split
          · next accepted =>
            refine ⟨fun found' same => ?_, fun none => (by simp at none), restore places skipped covered⟩
            obtain rfl := Option.some.inj same
            refine ⟨entryMember, root, idle, accepted, fun other inside root' idle' accepted' => ?_⟩
            rcases covered other inside root' idle' with present | ⟨_, refused⟩
            · have := least _ present
              rw [placeEq] at this
              intro gt
              rw [gt] at this
              cases this
            · rw [accepted'] at refused; cases refused
          · next refused =>
            refine ih (places.erase place) (place :: skipped) fewer fun other inside root' idle' => ?_
            rcases covered other inside root' idle' with present | ⟨later, refused'⟩
            · by_cases same : idlePlace schedule log other = place
              · have entryEq : other = entry := by
                  have := (valid other inside root' idle' same).1
                  rw [found] at this
                  exact (Option.some.inj this).symm
                subst entryEq
                exact .inr ⟨same ▸ List.mem_cons_self .., by simpa using refused⟩
              · exact .inl (away other same present)
            · exact .inr ⟨List.mem_cons_of_mem _ later, refused'⟩
        · next invalid =>
          refine ih (places.erase place) skipped fewer fun other inside root' idle' => ?_
          rcases covered other inside root' idle' with present | refusedLater
          · by_cases same : idlePlace schedule log other = place
            · obtain ⟨at_, holds⟩ := valid other inside root' idle' same
              rw [found] at at_
              obtain rfl := Option.some.inj at_
              exact absurd holds invalid
            · exact .inl (away other same present)
          · exact .inr refusedLater
      · next gone =>
        refine ih (places.erase place) skipped fewer fun other inside root' idle' => ?_
        rcases covered other inside root' idle' with present | refusedLater
        · by_cases same : idlePlace schedule log other = place
          · have := (valid other inside root' idle' same).1
            rw [gone] at this
            cases this
          · exact .inl (away other same present)
        · exact .inr refusedLater

/-- `IdleRanked.pick` from an index that covers the idle scope occurrences: `seek_spec` from no skipped place. -/
theorem pick_spec {schedule : BranchSchedule} {idle : IdleRanked} {log : RunLog} {state : State}
    {accept : ScopeOccurrence → Bool} (keyed : ScopesKeyed state.scopeMap)
    (covered : IdleCovered schedule log state idle.places) :
    (∀ entry, (idle.pick schedule log state accept).1 = some entry →
        entry ∈ state.scopes ∧ entry.id ≠ State.root ∧ state.idle entry.id = true ∧ accept entry = true ∧
          ∀ other ∈ state.scopes, other.id ≠ State.root → state.idle other.id = true → accept other = true →
            idleOrder (idlePlace schedule log entry) (idlePlace schedule log other) ≠ .gt) ∧
      ((idle.pick schedule log state accept).1 = none →
        ∀ other ∈ state.scopes, other.id ≠ State.root → state.idle other.id = true → accept other = false) ∧
      IdleCovered schedule log state (idle.pick schedule log state accept).2.places :=
  seek_spec schedule log state accept keyed _ idle.places [] (Nat.le_refl _)
    fun entry member root idle => .inl (covered entry member root idle)

/-- The place order agrees with `Ctx.positionLe` under the closure's order of units (`issuerOrder`) for scope
occurrences whose fresh positions' units the log recorded, its positions breaking ties by key: under
`declarationDepthFirst` two recorded units of one rank, their run position, are one. -/
theorem place_le {schedule : BranchSchedule} {log : RunLog}
    (distinct : ∀ u ∈ log.positions, ∀ v ∈ log.positions, log.runPosition u = log.runPosition v → u = v)
    {h o : ScopeOccurrence} (loggedH : ∀ u i, h.position = .fresh u i → u ∈ log.positions)
    (loggedO : ∀ u i, o.position = .fresh u i → u ∈ log.positions)
    (le : Issue.notAfter (issuerOrder schedule log) h.position o.position = true)
    (tie : h.position = o.position → (compare h.id o.id).isLE = true) :
    idleOrder (idlePlace schedule log h) (idlePlace schedule log o) ≠ .gt := by
  rw [issueRank_notAfter] at le
  obtain ⟨hid, _, hpos⟩ := h
  obtain ⟨oid, _, opos⟩ := o
  simp only at loggedH loggedO le tie ⊢
  simp only [idleOrder, idlePlace, compareLex, compareOn]
  -- the last two components decide once rank, tag and unit tie
  have last : ∀ (i j : Nat), i ≤ j → (Issue.fresh (.ofRoot .seed) i = .fresh (.ofRoot .seed) j → True) →
      (i = j → (compare hid oid).isLE = true) → ((compare i j).then (compare hid oid)) ≠ .gt := by
    intro i j le' _ same
    rcases Nat.lt_or_eq_of_le le' with lt | rfl
    · simp [Nat.compare_eq_lt.mpr lt, Ordering.then]
    · have := same rfl
      revert this
      cases compare hid oid <;> simp [Std.ReflCmp.compare_self, Ordering.then]
  cases hpos with
  | committed a =>
    cases opos with
    | committed b =>
      simp only [Laws.Step.issueRank_committed, Laws.Step.issueRank_fresh_declarationDepthFirst, Laws.Step.issueRank_fresh_orderInvariant, idleTie, Std.ReflCmp.compare_self, Ordering.then, Nat.lt_irrefl, decide_false,
        Bool.false_or, beq_self_eq_true, Bool.true_and, notAfter_committed, decide_eq_true_eq] at le ⊢
      exact last a b le (fun _ => trivial) fun same => tie (same ▸ rfl)
    | fresh v j =>
      cases schedule <;> simp [Laws.Step.issueRank_committed, Laws.Step.issueRank_fresh_declarationDepthFirst, Laws.Step.issueRank_fresh_orderInvariant, idleTie, Std.ReflCmp.compare_self, Ordering.then,
        Nat.compare_eq_gt]
  | fresh u i =>
    cases opos with
    | committed b =>
      cases schedule <;> simp [Laws.Step.issueRank_committed, Laws.Step.issueRank_fresh_declarationDepthFirst, Laws.Step.issueRank_fresh_orderInvariant, notAfter_fresh_committed] at le
    | fresh v j =>
      have units : issueRank schedule log (.fresh u i) = issueRank schedule log (.fresh v j) →
          Issue.notAfter (tieOrder schedule) (.fresh u i) (.fresh v j) = true →
            UnitKey.breadth.val u v = .lt ∨ u = v ∧ i ≤ j := fun ranks tied => by
        cases schedule with
        | orderInvariant =>
          simp only [Laws.Step.tieOrder_declarationDepthFirst, Laws.Step.tieOrder_orderInvariant] at tied; rw [notAfter_fresh] at tied
          revert tied
          cases breadthUV : UnitKey.breadth.val u v
          · exact fun _ => .inl rfl
          · exact fun le' => .inr ⟨Laws.State.breadth_tied breadthUV, by simpa using le'⟩
          · simp
        | declarationDepthFirst =>
          simp only [Laws.Step.issueRank_committed, Laws.Step.issueRank_fresh_declarationDepthFirst, Laws.Step.issueRank_fresh_orderInvariant, orderKey_fst] at ranks
          obtain rfl := distinct u (loggedH u i rfl) v (loggedO v j rfl) (by simpa using ranks)
          simp only [Laws.Step.tieOrder_declarationDepthFirst, Laws.Step.tieOrder_orderInvariant, notAfter_fresh, Std.ReflCmp.compare_self] at tied
          exact .inr ⟨rfl, by simpa using tied⟩
      rcases Nat.lt_or_ge (issueRank schedule log (.fresh u i)) (issueRank schedule log (.fresh v j)) with lt | ge
      · simp [Nat.compare_eq_lt.mpr lt, Ordering.then]
      · have notLt : ¬ issueRank schedule log (.fresh u i) < issueRank schedule log (.fresh v j) := by omega
        simp only [notLt, decide_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at le
        obtain ⟨ranks, tied⟩ := le
        simp only [ranks, idleTie, Std.ReflCmp.compare_self, Ordering.then]
        rcases units ranks tied with lt | ⟨rfl, le'⟩
        · simp [lt]
        · simp only [Std.ReflCmp.compare_self]
          exact last i j le' (fun _ => trivial) fun same => tie (same ▸ rfl)

/-- The scope occurrences in key order. -/
theorem scopes_ordered {m : ScopeMap} (keyed : ScopesKeyed m) :
    (scopeList m).Pairwise fun a b => compare a.id b.id = .lt := by
  rw [scopeList_eq]
  simp only [Keyed.values, List.pairwise_map]
  refine (Std.ExtTreeMap.ordered_keys_toList (t := m)).imp_of_mem fun {a b} first second lt => ?_
  rw [keyed a.1 a.2 (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp first),
    keyed b.1 b.2 (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp second)]
  exact lt

/-- Two distinct members of a list stand in it in one order or the other. -/
theorem pair_sublist_of_mem {α : Type} : ∀ {l : List α} {a b : α}, a ∈ l → b ∈ l → a ≠ b →
    List.Sublist [a, b] l ∨ List.Sublist [b, a] l
  | [], _, _, first, _, _ => by simp at first
  | x :: xs, a, b, first, second, ne => by
    rcases List.mem_cons.mp first with rfl | first' <;> rcases List.mem_cons.mp second with rfl | second'
    · exact absurd rfl ne
    · exact .inl (.cons_cons _ (List.singleton_sublist.mpr second'))
    · exact .inr (.cons_cons _ (List.singleton_sublist.mpr first'))
    · exact (pair_sublist_of_mem first' second' ne).imp (.cons _) (.cons _)

/-- What the idle index reads is what `Step.idleScope?` reads, for a reader ordered by the closure's order of units
(`unitCtx`), from an index that covers the idle scope occurrences once every fresh position's unit ran; and the index it
leaves still covers them. -/
theorem idleIndexed_spec {hooks : Hooks} {ctx : Ctx} {log : RunLog} {idle : IdleRanked} {state : State}
    (keyed : ScopesKeyed state.scopeMap)
    (covered : IdleCovered ctx.program.options.branchSchedule log state idle.places)
    (logged : ∀ entry ∈ state.scopes, ∀ u i, entry.position = .fresh u i → u ∈ log.positions)
    (distinct : ∀ u ∈ log.positions, ∀ v ∈ log.positions, log.runPosition u = log.runPosition v → u = v)
    (ordered : ctx.issuerOrder = issuerOrder ctx.program.options.branchSchedule log) :
    (idleIndexed hooks ctx log idle state).1 = idleScope? hooks ctx state ∧
      IdleCovered ctx.program.options.branchSchedule log state (idleIndexed hooks ctx log idle state).2.places := by
  rw [idleIndexed_eq, idleScope?_eq]
  obtain ⟨some_, none_, kept⟩ := pick_spec (accept := fun entry =>
    !activityLocal ctx state entry && !signalsHold hooks ctx state entry.id) keyed covered
  refine ⟨?_, kept⟩
  have candidate : ∀ entry, entry ∈ state.scopes.filter (fun scope => scope.id != State.root && state.idle scope.id &&
      !activityLocal ctx state scope && !signalsHold hooks ctx state scope.id) ↔
        entry ∈ state.scopes ∧ entry.id ≠ State.root ∧ state.idle entry.id = true ∧
          (!activityLocal ctx state entry && !signalsHold hooks ctx state entry.id) = true := fun entry => by
    simp only [List.mem_filter, Bool.and_eq_true, bne_iff_ne, ne_eq]
    constructor
    · rintro ⟨member, ⟨⟨root, idle⟩, local_⟩, held⟩
      exact ⟨member, root, idle, local_, held⟩
    · rintro ⟨member, root, idle, ⟨local_, held⟩⟩
      exact ⟨member, ⟨⟨root, idle⟩, local_⟩, held⟩
  generalize chosen : state.scopes.filter (fun scope => scope.id != State.root && state.idle scope.id &&
    !activityLocal ctx state scope && !signalsHold hooks ctx state scope.id) = C at candidate
  have orderedC : C.Pairwise fun a b => compare a.id b.id = .lt :=
    chosen ▸ (scopes_ordered keyed).sublist List.filter_sublist
  cases found : (idle.pick ctx.program.options.branchSchedule log state fun entry =>
      !activityLocal ctx state entry && !signalsHold hooks ctx state entry.id).1 with
  | none =>
    have refused := none_ found
    have empty : C = [] := List.eq_nil_iff_forall_not_mem.mpr fun entry member => by
      obtain ⟨inside, root, idle, held⟩ := (candidate entry).mp member
      rw [refused entry inside root idle] at held
      cases held
    rw [empty, leastPosition_eq, List.mergeSort_nil]
    rfl
  | some e =>
    obtain ⟨member, root, idleE, ⟨held, least⟩⟩ := some_ e found
    have eC : e ∈ C := (candidate e).mpr ⟨member, root, idleE, held⟩
    let le' := fun a b : ScopeOccurrence => ctx.positionLe a.position b.position
    have positionLe : ∀ a b : ScopeOccurrence, le' a b =
        Issue.notAfter (issuerOrder ctx.program.options.branchSchedule log) a.position b.position := fun a b => by
      simp only [le', Laws.Hooks.positionLe_eq, ordered]
    have trans : ∀ a b c : ScopeOccurrence, le' a b → le' b c → le' a c := fun a b c one two => by
      rw [positionLe] at one two ⊢
      exact notAfter_trans one two
    have total : ∀ a b : ScopeOccurrence, (le' a b || le' b a) = true := fun a b => by
      rw [positionLe, positionLe, Bool.or_eq_true]
      exact notAfter_total _ _
    rw [leastPosition_eq]
    have permuted := List.mergeSort_perm C le'
    cases sorted : C.mergeSort le' with
    | nil => rw [sorted] at permuted; exact absurd (permuted.mem_iff.mpr eC) (by simp)
    | cons h rest =>
      show some e = some h
      have pairwise : (h :: rest).Pairwise fun a b => le' a b = true := sorted ▸ List.pairwise_mergeSort trans total C
      have nodup : (h :: rest).Nodup := sorted ▸ (permuted.nodup_iff.mpr (orderedC.imp fun {a b} lt same => by
        subst same; simp [Std.ReflCmp.compare_self] at lt))
      have hC : h ∈ C := permuted.mem_iff.mp (sorted ▸ List.mem_cons_self ..)
      obtain ⟨hMember, hRoot, hIdle, hHeld⟩ := (candidate h).mp hC
      have first : ∀ o ∈ C, le' h o = true := fun o inside => by
        have : o ∈ h :: rest := sorted ▸ permuted.mem_iff.mpr inside
        rcases List.mem_cons.mp this with rfl | later
        · rw [positionLe]; exact notAfter_refl _
        · exact List.rel_of_pairwise_cons pairwise later
      have tie : h.position = e.position → (compare h.id e.id).isLE = true := fun same => by
        by_cases apart : h = e
        · subst apart; simp [Std.ReflCmp.compare_self]
        · rcases pair_sublist_of_mem hC eC apart with before | after
          · have := (List.pairwise_pair.mp (orderedC.sublist before))
            simp [this]
          · have back : le' e h = true := by rw [positionLe, same]; exact notAfter_refl _
            have kept := List.pair_sublist_mergeSort trans total back after
            rw [sorted] at kept
            cases kept with
            | cons _ inner =>
              exact absurd (inner.subset (List.mem_cons_of_mem _ (List.mem_singleton_self h))) (List.nodup_cons.mp nodup).1
            | cons_cons _ _ => exact absurd rfl apart
      have he := place_le distinct (logged h hMember) (logged e member) (by rw [← positionLe]; exact first e eC) tie
      have eh := least h hMember hRoot hIdle hHeld
      have same : idleOrder (idlePlace ctx.program.options.branchSchedule log h)
          (idlePlace ctx.program.options.branchSchedule log e) = .eq := by
        rw [Std.OrientedCmp.eq_swap (cmp := idleOrder)] at eh
        revert he eh
        cases idleOrder (idlePlace ctx.program.options.branchSchedule log h)
          (idlePlace ctx.program.options.branchSchedule log e) <;> simp [Ordering.swap]
      have ids : h.id = e.id := congrArg IdlePlace.scope (Std.LawfulEqCmp.eq_of_compare same)
      rw [keyed.eq_of_id member hMember ids.symm]

/-- Whether a scope occurrence other than the root is an idle index's: the reader of `IdleRanked.idleScope?`'s first
existence check. -/
theorem idleIndexed_isSome {hooks : Hooks} {ctx : Ctx} {log : RunLog} {idle : IdleRanked} {state : State}
    (keyed : ScopesKeyed state.scopeMap)
    (covered : IdleCovered ctx.program.options.branchSchedule log state idle.places) :
    (idleIndexed hooks ctx log idle state).1.isSome = (idleScope? hooks ctx state).isSome ∧
      IdleCovered ctx.program.options.branchSchedule log state (idleIndexed hooks ctx log idle state).2.places := by
  rw [idleIndexed_eq, idleScope?_eq, leastPosition_eq]
  obtain ⟨some_, none_, kept⟩ := pick_spec (accept := fun entry =>
    !activityLocal ctx state entry && !signalsHold hooks ctx state entry.id) keyed covered
  refine ⟨?_, kept⟩
  cases found : (idle.pick ctx.program.options.branchSchedule log state fun entry =>
      !activityLocal ctx state entry && !signalsHold hooks ctx state entry.id).1 with
  | none =>
    have refused := none_ found
    have empty : (state.scopes.filter fun scope => scope.id != State.root && state.idle scope.id &&
        !activityLocal ctx state scope && !signalsHold hooks ctx state scope.id) = [] :=
      List.filter_eq_nil_iff.mpr fun entry member held => by
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at held
        obtain ⟨⟨⟨root, idle⟩, local_⟩, signals⟩ := held
        have := refused entry member root idle
        rw [local_, signals] at this
        cases this
    rw [empty, List.mergeSort_nil]
    rfl
  | some e =>
    obtain ⟨member, root, idleE, ⟨held, -⟩⟩ := some_ e found
    have inside : e ∈ state.scopes.filter fun scope => scope.id != State.root && state.idle scope.id &&
        !activityLocal ctx state scope && !signalsHold hooks ctx state scope.id := by
      simp only [Bool.and_eq_true] at held
      simp [member, root, idleE, held.1, held.2]
    have nonempty := (List.mergeSort_perm _ (fun a b : ScopeOccurrence => ctx.positionLe a.position b.position)).mem_iff.mpr
      inside
    cases sorted : (state.scopes.filter fun scope => scope.id != State.root && state.idle scope.id &&
        !activityLocal ctx state scope && !signalsHold hooks ctx state scope.id).mergeSort
        (fun a b => ctx.positionLe a.position b.position) with
    | nil => rw [sorted] at nonempty; cases nonempty
    | cons => rfl

/-- `IdleRanked.addPlace` keeps every place and adds the place of the scope occurrence it names, when `state` holds it idle
and it is not the root. -/
theorem addPlace_mem {schedule : BranchSchedule} {log : RunLog} {state : State} {places : TreeMap IdlePlace Unit idleOrder}
    {scope : ScopeOccurrenceId} {place : IdlePlace} (inside : place ∈ places) :
    place ∈ IdleRanked.addPlace schedule log state places scope := by
  unfold IdleRanked.addPlace
  split
  · split
    · exact Std.ExtTreeMap.mem_insert.mpr (.inr inside)
    · exact inside
  · exact inside

theorem addPlace_entry {schedule : BranchSchedule} {log : RunLog} {state : State} {places : TreeMap IdlePlace Unit idleOrder}
    {entry : ScopeOccurrence} (found : state.scopeMap[entry.id]? = some entry) (root : entry.id ≠ State.root)
    (idle : state.idle entry.id = true) :
    idlePlace schedule log entry ∈ IdleRanked.addPlace schedule log state places entry.id := by
  unfold IdleRanked.addPlace
  rw [found]
  have keep : (entry.id != State.root && state.idle entry.id) = true := by simp [root, idle]
  simp only [keep, ↓reduceIte]
  exact Std.ExtTreeMap.mem_insert.mpr (.inl (Std.ReflCmp.compare_self (cmp := idleOrder)))

private theorem foldl_addPlace {schedule : BranchSchedule} {log : RunLog} {state : State} :
    ∀ (scopes : List ScopeOccurrenceId) (places : TreeMap IdlePlace Unit idleOrder),
      (∀ place ∈ places, place ∈ scopes.foldl (IdleRanked.addPlace schedule log state) places) ∧
        ∀ entry : ScopeOccurrence, entry.id ∈ scopes → state.scopeMap[entry.id]? = some entry → entry.id ≠ State.root →
          state.idle entry.id = true → idlePlace schedule log entry ∈ scopes.foldl (IdleRanked.addPlace schedule log state) places
  | [], _ => ⟨fun _ inside => inside, fun _ none => by simp at none⟩
  | x :: rest, places => by
    obtain ⟨keeps, adds⟩ := foldl_addPlace rest (IdleRanked.addPlace schedule log state places x)
    refine ⟨fun place inside => keeps place (addPlace_mem inside), fun entry member found root idle => ?_⟩
    rcases List.mem_cons.mp member with same | later
    · exact keeps _ (same ▸ addPlace_entry found root idle)
    · exact adds entry later found root idle

/-- The index once a unit ran keeps every place and adds the place of every scope occurrence reported under the unit
that `after` holds idle. -/
theorem reported_spec (schedule : BranchSchedule) (idle : IdleRanked) (log : RunLog) (unit : UnitKey) (after : State) :
    (∀ place ∈ idle.places, place ∈ (idle.reported schedule log unit after).places) ∧
      ∀ entry : ScopeOccurrence, entry.id ∈ after.idled.getD unit ∅ → after.scopeMap[entry.id]? = some entry →
        entry.id ≠ State.root → after.idle entry.id = true →
          idlePlace schedule log entry ∈ (idle.reported schedule log unit after).places := by
  simp only [IdleRanked.reported]
  rw [Std.ExtTreeMap.foldl_eq_foldl_keys (f := IdleRanked.addPlace schedule log after)]
  obtain ⟨keeps, adds⟩ := foldl_addPlace (schedule := schedule) (log := log) (state := after) (after.idled.getD unit ∅).keys
    idle.places
  exact ⟨keeps, fun entry reported => adds entry (Std.ExtTreeMap.mem_keys.mpr reported)⟩

/-- A scope occurrence reported under a unit is among every one reported. -/
theorem mem_idleReportedScopes {reports : IdleReports} {unit : UnitKey} {x : ScopeOccurrenceId}
    (reported : x ∈ reports.getD unit ∅) : x ∈ idleReportedScopes reports := by
  obtain ⟨bucket, found⟩ : ∃ bucket, reports[unit]? = some bucket := by
    cases present : reports[unit]? with
    | none => rw [Std.ExtTreeMap.getD_eq_getD_getElem?, present] at reported; simp at reported
    | some bucket => exact ⟨bucket, rfl⟩
  rw [Std.ExtTreeMap.getD_eq_getD_getElem?, found] at reported
  rw [Laws.State.idleReportedScopes_def]
  exact List.mem_flatMap.mpr ⟨(unit, bucket), Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr found,
    Std.ExtTreeMap.mem_keys.mpr reported⟩

/-- The index a closure starts from covers its state when the state reports every idle scope occurrence. -/
theorem seeded_covers (schedule : BranchSchedule) (log : RunLog) (state : State) (keyed : ScopesKeyed state.scopeMap)
    (tracked : IdleTracked state) : IdleCovered schedule log state (IdleRanked.seeded schedule log state).places := by
  intro entry member root idle
  obtain ⟨_, reported⟩ := tracked entry member root idle
  exact (foldl_addPlace _ ∅).2 entry (mem_idleReportedScopes reported) ((mem_scopeList_keyed keyed).mp member) root idle

/-- A place keeps its rank once the log records a unit other than its fresh position's, which the log recorded. -/
theorem idlePlace_record {schedule : BranchSchedule} {log : RunLog} {unit : UnitKey} {entry : ScopeOccurrence}
    (unlogged : unit ∉ log.positions) (logged : ∀ u i, entry.position = .fresh u i → u ∈ log.positions) :
    idlePlace schedule (log.record unit) entry = idlePlace schedule log entry := by
  simp only [idlePlace]
  congr 1
  cases position : entry.position with
  | committed => simp [Laws.Step.issueRank_committed, Laws.Step.issueRank_fresh_declarationDepthFirst, Laws.Step.issueRank_fresh_orderInvariant]
  | fresh u i =>
    have inside := logged u i position
    have apart : u ≠ unit := fun same => unlogged (same ▸ inside)
    cases schedule <;> simp only [Laws.Step.issueRank_committed, Laws.Step.issueRank_fresh_declarationDepthFirst, Laws.Step.issueRank_fresh_orderInvariant, orderKey_fst, runPosition_record log unit u (.inr inside), apart,
      ↓reduceIte]

end Kernel.Laws.Step
