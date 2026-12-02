module

public import Kernel.Laws.Step.Settled

/-! # Laws of the step function: a commit leaves a rested state (`Rested`)

A closure that settles with the instance running refused every join slot (`Quiescent`, `reoffer_refused`), and the
commit moves nothing a join slot's offer reads at a scope occurrence outside the offer seed it leaves (`Step.commitSeed`):
the arrivals parked there are committed and kept, their records keep their incoming flows, and the reach and resume
entries there are the settled state's, renamed apart from every other (`compact_reachCount`, `compact_resumes_at`). So every join slot of the
committed state outside its seed is refused under every context of the program (`orderJournal_rested`), which
`Step.settleFrom`'s offer queue takes (`rested_seeded`). Nothing executable imports this module.
-/

public section

namespace Kernel.Laws.Step

open Kernel Kernel.Step Kernel.Laws.State

/-! ## Reading a refused closure end -/

/-- A first-found fold that finds nothing refused every item. -/
theorem firstOf_none {α β ε : Type} {f : α → Except ε (Option β)} :
    ∀ {l : List α}, firstOf f l = .ok none → ∀ x ∈ l, f x = .ok none
  | [], _, _, member => absurd member List.not_mem_nil
  | y :: rest, found, x, member => by
    by_cases fy : f y = .ok none
    · rw [firstOf_cons_none _ fy] at found
      rcases List.mem_cons.mp member with rfl | inside
      · exact fy
      · exact firstOf_none found x inside
    · rw [firstOf_cons_found _ fy] at found
      exact absurd found fy

/-- A closure end that offers no parked join refused every join slot. -/
theorem reoffer_refused {hooks : Hooks} {ctx : Ctx} {state : State} (refused : reoffer? hooks ctx state = .ok none) :
    ∀ slot ∈ joinSlots state, slotTry hooks ctx state slot = .ok none := by
  intro slot inside
  rw [reoffer?_def, offerSlots_def, firstOf_filterMap] at refused
  exact firstOf_none refused slot (mem_offerKeys.mpr inside)

/-! ## Counting renamed entries -/

/-- Counting `a` among entries mapped by `g` counts it among the entries when `g` takes an entry to `a` exactly when it
is `a`. -/
theorem count_map_fix {α : Type} [BEq α] [LawfulBEq α] {g : α → α} {a : α} :
    ∀ {l : List α}, (∀ e ∈ l, g e = a ↔ e = a) → (l.map g).count a = l.count a
  | [], _ => rfl
  | e :: rest, fix => by
    rw [List.map_cons, List.count_cons, List.count_cons, count_map_fix fun e' member => fix e' (.tail _ member)]
    have same := fix e (.head _)
    by_cases here : e = a
    · subst here; simp [same.mpr rfl]
    · have there : g e ≠ a := fun eq => here (same.mp eq)
      simp [here, there]

/-- Two reach indexes that count their positions alike at `x` hold one entry there. -/
theorem ReachCounts.getD_eq {i j : ReachIndex} {e f : List (ScopeOccurrenceId × ReachKey)} (ci : ReachCounts i e)
    (cj : ReachCounts j f) {x : ScopeOccurrenceId} (same : ∀ k, e.count (x, k) = f.count (x, k)) :
    i.getD x ∅ = j.getD x ∅ := by
  apply Std.ExtTreeMap.ext_getElem?
  intro k
  have counts : reachCount i x k = reachCount j x k := by rw [ci.count, cj.count, same]
  unfold reachCount at counts
  have members : k ∈ i.getD x ∅ ↔ k ∈ j.getD x ∅ := by
    rw [ci.mem_iff, cj.mem_iff, ← List.count_pos_iff, ← List.count_pos_iff, same]
  by_cases held : k ∈ i.getD x ∅
  · rw [Std.ExtTreeMap.getElem?_eq_some_getD_of_contains (Std.ExtTreeMap.contains_iff_mem.mpr held) (fallback := 0),
      Std.ExtTreeMap.getElem?_eq_some_getD_of_contains (Std.ExtTreeMap.contains_iff_mem.mpr (members.mp held))
        (fallback := 0), counts]
  · rw [Std.ExtTreeMap.getElem?_eq_none held, Std.ExtTreeMap.getElem?_eq_none (fun h => held (members.mpr h))]

/-! ## Renamed maps as renamed lists -/

/-- A map injective on a duplicate-free list keeps it duplicate-free. -/
theorem nodup_map_on {α β : Type} {f : α → β} {l : List α} (inj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b)
    (nodup : l.Nodup) : (l.map f).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_map]
  exact nodup.imp_of_mem fun am bm apart same => apart (inj _ am _ bm same)

section Maps

open Kernel.Laws.State.Keyed

variable {κ ν : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ] {key : ν → κ}

/-- A map lists no entry twice. -/
theorem toList_nodup {β : Type} (m : TreeMap κ β compare) : m.toList.Nodup :=
  Std.ExtTreeMap.distinct_keys_toList.imp fun apart same => apart (by rw [same]; exact Std.ReflCmp.compare_self)

/-- A re-keyed map's values are the old values mapped, up to order, when no two old values map onto one key. -/
theorem perm_refold {f : ν → ν} {m : TreeMap κ ν compare} (keyed : KeyedOn key m)
    (apart : ∀ a ∈ values m, ∀ b ∈ values m, key (f a) = key (f b) → a = b) :
    (values (refold key f m)).Perm ((values m).map f) := by
  have nodupOld : (values m).Nodup := List.Pairwise.of_map key (fun _ _ ne same => ne (congrArg key same)) (values_nodup keyed)
  have nodupNew : (values (refold key f m)).Nodup :=
    List.Pairwise.of_map key (fun _ _ ne same => ne (congrArg key same)) (values_nodup (keyedOn_refold f m))
  refine (List.perm_ext_iff_of_nodup nodupNew
    (nodup_map_on (fun a am b bm same => apart a am b bm (by rw [same])) nodupOld)).mpr fun v => ?_
  constructor
  · intro member
    obtain ⟨old, inside, rfl⟩ := mem_refold_of member
    exact List.mem_map_of_mem inside
  · intro member
    obtain ⟨old, inside, rfl⟩ := List.mem_map.mp member
    exact mem_refold apart inside

/-- A map re-keyed by `f` with its values mapped by `g` lists the old entries mapped, up to order, when `f` maps no two
old keys onto one. -/
theorem perm_rekey {β : Type} {f : κ → κ} {g : β → β} {m : TreeMap κ β compare}
    (apart : ∀ a b a' b', m[a]? = some a' → m[b]? = some b' → f a = f b → a = b) :
    (m.foldl (fun (acc : TreeMap κ β compare) k v => acc.insert (f k) (g v)) ∅).toList.Perm
      (m.toList.map fun entry => (f entry.1, g entry.2)) := by
  refine (List.perm_ext_iff_of_nodup (toList_nodup _) (nodup_map_on (fun a am b bm same => ?_) (toList_nodup m))).mpr
    fun p => ?_
  · have af := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp am
    have bf := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp bm
    have keys := apart _ _ _ _ af bf (congrArg Prod.fst same)
    rw [keys, bf] at af
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    simp only at keys af
    rw [keys, Option.some.inj af]
  · rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, List.mem_map]
    constructor
    · intro found
      obtain ⟨k, v, old, renamed⟩ := rekey_getElem? found
      exact ⟨(k, v), Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr old, by rw [renamed.1, renamed.2]⟩
    · rintro ⟨⟨k, v⟩, inside, rfl⟩
      exact rekey_getElem?_of apart (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp inside)

end Maps

/-- Renaming the entries of a family's list renames their positions: when the list `l'` is `l` renamed by `h` up to order,
and `h` renames each item's positions' scope occurrences by `r`, which takes none of them onto `x` but those at `x`,
the family counts each position at `x` alike. -/
theorem count_renamed {α : Type} {l l' : List α} {h : α → α} {reach : α → List (ScopeOccurrenceId × ReachKey)}
    {r : Issue → Issue} (perm : l'.Perm (l.map h))
    (renamed : ∀ a ∈ l, reach (h a) = (reach a).map fun e => (renameScope r e.1, e.2)) {x : ScopeOccurrenceId}
    (fix : ∀ a ∈ l, ∀ e ∈ reach a, renameScope r e.1 = x ↔ e.1 = x) (k : ReachKey) :
    (l'.flatMap reach).count (x, k) = (l.flatMap reach).count (x, k) := by
  have mapped : (l.map h).flatMap reach = (l.flatMap reach).map fun e => (renameScope r e.1, e.2) := by
    clear perm fix
    induction l with
    | nil => rfl
    | cons a rest ih =>
      simp only [List.map_cons, List.flatMap_cons, List.map_append]
      rw [renamed a (.head _), ih fun b member => renamed b (.tail _ member)]
  rw [(perm.flatMap_right reach).count_eq, mapped]
  refine count_map_fix fun e member => ?_
  obtain ⟨a, inside, entry⟩ := List.mem_flatMap.mp member
  obtain ⟨y, key⟩ := e
  have same := fix a inside (y, key) entry
  simp only [Prod.mk.injEq] at same ⊢
  constructor
  · rintro ⟨named, rfl⟩; exact ⟨same.mp named, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨same.mpr rfl, rfl⟩

/-! ## What a commit keeps at a scope occurrence outside its seed -/

section Compacted

variable {schedule : BranchSchedule} {start : State} {log : RunLog} {u t : State}

/-- The commit's offer seed is the ordered state's, renamed. -/
theorem compact_offerSeed (ran : compact schedule start log u = .ok t) :
    t.offerSeed = u.offerSeed.map (renameScope (commitRenaming schedule start log u)) := by
  rcases compact_cases ran with ⟨empty, rfl⟩ | ⟨_, rfl⟩
  · rw [List.map_congr_left fun y _ =>
      renameScope_id (commitRenaming_empty (schedule := schedule) (start := start) (log := log) empty) y, List.map_id']
  · have frame := advance_frame (commitRenaming schedule start log u) (assign schedule start log u).2
      (renameState (commitRenaming schedule start log u) (commitPositioning schedule start log u)
        (commitRekey schedule start log u) u)
    unfold compacted
    rw [frame, renameState_eq]

/-- The commit's parked map is the ordered state's re-keyed by the renaming. -/
theorem compact_parkedMap (ran : compact schedule start log u = .ok t) :
    t.slots.parkedMap = u.slots.parkedMap.foldl (fun renamed occurrence flow =>
      renamed.insert (renameId (commitRenaming schedule start log u) occurrence) flow) ∅ := by
  rw [compact_slots ran, renameSlots_eq]

/-- The commit's held map is the ordered state's re-keyed by the renaming. -/
theorem compact_heldMap (ran : compact schedule start log u = .ok t) :
    t.slots.heldMap = u.slots.heldMap.foldl (fun renamed occurrence scope =>
      renamed.insert (renameId (commitRenaming schedule start log u) occurrence)
        (renameScope (commitRenaming schedule start log u) scope)) ∅ := by
  rw [compact_slots ran, renameSlots_eq]

/-- At a scope occurrence `x` the renaming fixes, onto which it moves no touched arrival, the commit keeps the parked
map: each arrival parked there is kept (`parked_kept`), and no other one is renamed there. -/
theorem compact_parked_at (ran : compact schedule start log u = .ok t) (counted : CountersFrom start u) (owned : Owned u)
    (rooted : Rooted u) (settled : SlotsSettled u) {x : ScopeOccurrenceId}
    (fixed : renameScope (commitRenaming schedule start log u) x = x)
    (untouched : ∀ o f, u.slots.parkedMap[o]? = some f → renameScope (commitRenaming schedule start log u) o.scope = x →
      o ∉ touchedArrivals u.slots.parkedMap u.issued) :
    ∀ id : OccurrenceId, id.scope = x → u.slots.parkedMap[id]? = t.slots.parkedMap[id]? := by
  intro id scope
  have back : ∀ f, t.slots.parkedMap[id]? = some f → u.slots.parkedMap[id]? = some f := by
    intro f renamed
    rw [compact_parkedMap ran] at renamed
    obtain ⟨o, f', old, renamedAs⟩ := Keyed.rekey_getElem? (g := fun flow => flow) renamed
    obtain ⟨named, same⟩ := renamedAs
    subst same
    have oScope : renameScope (commitRenaming schedule start log u) o.scope = x := by
      rw [← scope, ← named, renameId_eq]
    have kept := parked_kept (schedule := schedule) (start := start) (log := log) settled o f' old
      (untouched o f' old oScope)
    rw [kept] at named
    rw [← named]
    exact old
  cases found : u.slots.parkedMap[id]? with
  | some f =>
    have kept := parked_kept (schedule := schedule) (start := start) (log := log) settled id f found
      (untouched id f found (by rw [scope, fixed]))
    have moved := Keyed.rekey_getElem?_of (g := fun flow => flow) (parked_apart (schedule := schedule) (start := start) (log := log) counted owned rooted settled) found
    rw [kept] at moved
    rw [compact_parkedMap ran]
    exact moved.symm
  | none =>
    cases tf : t.slots.parkedMap[id]? with
    | none => rfl
    | some f => rw [back f tf] at found; cases found

/-- Two items of one occurrence whose ordinals a commit renames alike have one ordinal: a committed one stays below its
counter, at or above which the renaming takes a fresh one, and two fresh ones of one occurrence take different ordinals
(`assign_apart`), as for occurrence keys (`renameId_inj`). -/
theorem itemOrdinal_apart (counted : CountersFrom start u) {a b : ItemKey} (occurrence : a.occurrence = b.occurrence)
    (presentA : ∃ o ∈ u.occurrences, o.id = a.occurrence) (presentB : ∃ o ∈ u.occurrences, o.id = b.occurrence)
    (ai : ItemIssued u a) (bi : ItemIssued u b)
    (same : commitRenaming schedule start log u a.ordinal = commitRenaming schedule start log u b.ordinal) :
    a.ordinal = b.ordinal := by
  have mixed : ∀ (c d : ItemKey) {k : Nat} {unit : UnitKey} {i : Nat}, c.occurrence = d.occurrence →
      (∃ o ∈ u.occurrences, o.id = c.occurrence) → ItemIssued u c → ItemIssued u d → c.ordinal = .committed k →
      d.ordinal = .fresh unit i →
      commitRenaming schedule start log u c.ordinal = commitRenaming schedule start log u d.ordinal → False := by
    intro c d k unit i occ present ci di ck df renamed
    obtain ⟨m, _, parts⟩ := assign_took (schedule := schedule) (start := start) (log := log) (di.2.2 unit i df)
      (fun _ held => nomatch held)
    obtain ⟨got, _, low, _⟩ := parts
    have notFresh := ci.1 k ck
    have base : u.itemOrdinals.getD c.occurrence 0 ≤ slotBase start (.item d.occurrence) := by
      simpa [slotBase_eq, ← occ, notFresh] using counted.items c.occurrence
    have lt := ci.2.1 present k ck
    rw [ck, df, commitRenaming_committed] at renamed
    have km : k = m := Issue.committed.inj (by simpa [commitRenaming, renameBy_fresh, got] using renamed)
    have low := Nat.le_trans base low
    rw [← km] at low
    exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt low lt)
  cases ha : a.ordinal with
  | committed k =>
    cases hb : b.ordinal with
    | committed k' => rw [ha, hb] at same; simpa using same
    | fresh unit i => exact (mixed a b occurrence presentA ai bi ha hb same).elim
  | fresh unit i =>
    cases hb : b.ordinal with
    | committed k' => exact (mixed b a occurrence.symm presentB bi ai hb ha same.symm).elim
    | fresh unit' i' =>
      have one := ai.2.2 unit i ha
      have two := bi.2.2 unit' i' hb
      rw [← occurrence] at two
      obtain ⟨n, _, got, _⟩ := assign_took (schedule := schedule) (start := start) (log := log) one
        (fun _ held => nomatch held)
      obtain ⟨n', _, got', _⟩ := assign_took (schedule := schedule) (start := start) (log := log) two
        (fun _ held => nomatch held)
      rw [ha, hb] at same
      have equal : n = n' := by simpa [commitRenaming, renameBy_fresh, got, got'] using same
      have issues := assign_apart (schedule := schedule) (start := start) (log := log) one two
        (fun _ held => nomatch held) (by rw [got, got', equal])
      rw [issues]

/-- A commit renames no two items of the settled state onto one key. -/
theorem items_renamed_apart (counted : CountersFrom start u) (issued : IssuedBelow u) (owned : Owned u)
    (rooted : Rooted u) (keys : ∀ occurrence ∈ u.occurrences, occurrence.id.scope = occurrence.scope)
    (keyed : KeyedBy u.openItems) :
    ∀ a ∈ Keyed.values u.openItems, ∀ b ∈ Keyed.values u.openItems,
      (renamedItem (commitRenaming schedule start log u) a).id = (renamedItem (commitRenaming schedule start log u) b).id →
        a = b := by
  intro a am b bm same
  have am' : a ∈ itemList u.openItems := by rw [itemList_values]; exact am
  have bm' : b ∈ itemList u.openItems := by rw [itemList_values]; exact bm
  simp only [renameItemKey_eq] at same
  have occ : a.id.occurrence = b.id.occurrence :=
    items_apart counted issued owned rooted keys am' bm' (by simpa using congrArg ItemKey.occurrence same)
  have role : a.id.role = b.id.role := by simpa using congrArg ItemKey.role same
  have present : ∀ c ∈ itemList u.openItems, ∃ o ∈ u.occurrences, o.id = c.id.occurrence := fun c cm =>
    let ⟨o, oin, named, _⟩ := owned.itemOccurrences c cm; ⟨o, oin, named⟩
  have ordinal := itemOrdinal_apart (schedule := schedule) (log := log) counted occ (present a am') (present b bm')
    (issued.items a am') (issued.items b bm') (by simpa using congrArg ItemKey.ordinal same)
  have ids : a.id = b.id := by
    cases ka : a.id
    cases kb : b.id
    rw [ka, kb] at occ role ordinal
    simp only at occ role ordinal
    rw [occ, role, ordinal]
  exact Keyed.KeyedOn.eq_of_key keyed am bm ids

/-- At a standing scope occurrence `x` the renaming fixes, onto which it moves no held occurrence, a commit keeps the
positions counted there: the queues are empty, each other family of the committed state is the ordered state's renamed
(`count_renamed`), and the renaming keeps the standing scope occurrences apart (`standing_apart`). -/
theorem compact_reachCount (ran : compact schedule start log u = .ok t) (counted : CountersFrom start u)
    (issued : IssuedBelow u) (owned : Owned u) (rooted : Rooted u)
    (keys : ∀ occurrence ∈ u.occurrences, occurrence.id.scope = occurrence.scope) (itemsKeyed : KeyedBy u.openItems)
    (scopesKeyed : ScopesKeyed u.scopeMap) (settled : SlotsSettled u) {x : ScopeOccurrenceId}
    (standing : x ∈ standingKeys u)
    (fixed : renameScope (commitRenaming schedule start log u) x = x)
    (heldOut : ∀ h ∈ u.slots.held, renameScope (commitRenaming schedule start log u) h.scope ≠ x) (k : ReachKey) :
    t.reachEntries.count (x, k) = u.reachEntries.count (x, k) := by
  have tokens := (compact_queues ran).2
  have heldT : ((heldList t.slots.heldMap).flatMap Held.reach).count (x, k) = 0 := by
    refine List.count_eq_zero.mpr fun member => ?_
    obtain ⟨h, hIn, entry⟩ := List.mem_flatMap.mp member
    have hIn' : h ∈ t.slots.held := hIn
    rw [compact_slots ran] at hIn'
    obtain ⟨old, oldIn, rfl⟩ := renameSlots_held_of hIn'
    simp only [Held.reach, List.mem_singleton, Prod.mk.injEq] at entry
    exact heldOut old oldIn entry.1.symm
  have heldU : ((heldList u.slots.heldMap).flatMap Held.reach).count (x, k) = 0 := by
    refine List.count_eq_zero.mpr fun member => ?_
    obtain ⟨h, hIn, entry⟩ := List.mem_flatMap.mp member
    simp only [Held.reach, List.mem_singleton, Prod.mk.injEq] at entry
    exact heldOut h hIn (by rw [← entry.1, fixed])
  rcases compact_cases ran with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · rfl
  have fixes : Fixes (commitRenaming schedule start log u) := renameBy_fixes _
  have fixStanding : ∀ y ∈ standingKeys u, renameScope (commitRenaming schedule start log u) y = x ↔ y = x :=
    fun y ym => ⟨fun same => standing_apart (schedule := schedule) (log := log) counted rooted issued y ym x standing
      (same.trans fixed.symm), fun named => named ▸ fixed⟩
  have frame := advance_frame (commitRenaming schedule start log u) (assign schedule start log u).2
    (renameState (commitRenaming schedule start log u) (commitPositioning schedule start log u)
      (commitRekey schedule start log u) u)
  have items : ((itemList (compacted schedule start log u).openItems).flatMap OpenItem.elementReach).count (x, k) =
      ((itemList u.openItems).flatMap OpenItem.elementReach).count (x, k) := by
    have opened : (compacted schedule start log u).openItems =
        Keyed.refold OpenItem.id (renamedItem (commitRenaming schedule start log u)) u.openItems := by
      unfold compacted
      rw [frame]
      exact renameState_openItems _ (commitPositioning schedule start log u) (commitRekey schedule start log u) u
    rw [opened, itemList_values, itemList_values]
    refine count_renamed (r := commitRenaming schedule start log u) (perm_refold itemsKeyed (items_renamed_apart counted issued owned rooted keys itemsKeyed))
      (fun a _ => ?_) (fun a am e member => ?_) k
    · simp only [OpenItem.elementReach]
      split <;> simp
    · simp only [OpenItem.elementReach] at member
      split at member
      · cases member
      · rw [List.mem_singleton] at member
        rw [member]
        exact fixStanding a.scope (owned.itemScopes a (by rw [itemList_values]; exact am))
  have scopes : ((scopeList (compacted schedule start log u).scopeMap).flatMap ScopeOccurrence.elementReach).count (x, k) =
      ((scopeList u.scopeMap).flatMap ScopeOccurrence.elementReach).count (x, k) := by
    have entered : (compacted schedule start log u).scopeMap =
        Keyed.refold ScopeOccurrence.id (renamedScope (commitRenaming schedule start log u)) u.scopeMap := by
      unfold compacted
      rw [frame]
      exact renameState_scopes _ (commitPositioning schedule start log u) (commitRekey schedule start log u) u
    have mem : ∀ a ∈ Keyed.values u.scopeMap, a ∈ u.scopes := fun a am => by rw [scopes_eq, scopeList_eq]; exact am
    rw [entered, scopeList_eq, scopeList_eq]
    refine count_renamed (r := commitRenaming schedule start log u) (perm_refold scopesKeyed fun a am b bm same => ?_) (fun a am => ?_)
      (fun a am e member => ?_) k
    · have ids := standing_apart (schedule := schedule) (log := log) counted rooted issued a.id
        (List.mem_map_of_mem (mem a am)) b.id (List.mem_map_of_mem (mem b bm)) same
      exact Keyed.KeyedOn.eq_of_key scopesKeyed am bm ids
    · have parent := renamed_parent fixes (ScopeIssued.layered (s := u) (issued.scopes a (mem a am)))
      simp only [ScopeOccurrence.elementReach, ScopeOccurrence.parent_eq] at parent ⊢
      rw [parent]
      cases a.id.parent? <;> cases a.element <;> simp
    · simp only [ScopeOccurrence.elementReach, ScopeOccurrence.parent_eq] at member
      cases parentIs : a.id.parent? with
      | none => simp [parentIs] at member
      | some p =>
        cases el : a.element with
        | none => simp [parentIs, el] at member
        | some element =>
          simp only [parentIs, el, List.mem_singleton] at member
          rw [member]
          obtain ⟨segment, segments⟩ := ScopeOccurrenceId.parent?_eq_some.mp parentIs
          have up := rooted_parents rooted segment p.segments (by
            rw [← segments, ScopeOccurrenceId.ofSegments_eta]; exact List.mem_map_of_mem (mem a am))
          rw [ScopeOccurrenceId.ofSegments_eta] at up
          exact fixStanding p up
  have parked : ((parkedList (compacted schedule start log u).slots.parkedMap).flatMap Parked.reach).count (x, k) =
      ((parkedList u.slots.parkedMap).flatMap Parked.reach).count (x, k) := by
    rw [compact_parkedMap ran]
    have perm := (perm_rekey (g := fun flow => flow)
      (parked_apart (schedule := schedule) (start := start) (log := log) counted owned rooted settled)).map
        (fun (entry : OccurrenceId × FlowId) => ({ occurrence := entry.1, flow := entry.2 } : Parked))
    rw [List.map_map] at perm
    refine count_renamed (r := commitRenaming schedule start log u) (h := renamedParked (commitRenaming schedule start log u)) (by
      unfold parkedList
      rw [List.map_map]
      exact perm) (fun a _ => ?_) (fun a am e member => ?_) k
    · simp [Parked.reach, renameId_eq]
    · simp only [Parked.reach, List.mem_singleton] at member
      rw [member]
      exact fixStanding a.occurrence.scope (owned.parkedScopes a am)
  rw [reachEntries_count, reachEntries_count, tokens, items, scopes, parked, heldT, heldU]

/-- A suspended occurrence moved to another scope occurrence holds its positions there. -/
theorem suspendedReach_rescoped (waiting : Suspended) (scope : ScopeOccurrenceId) :
    Suspended.reach { waiting with scope } = (Suspended.reach waiting).map fun entry => (scope, entry.2) := by
  unfold Suspended.reach
  cases waiting.leave <;> simp [List.map_map]

/-- At a scope occurrence `x` the renaming fixes, onto which it moves no position a compensation run's resume holds, a
commit holds no resume position there, nor did the ordered state. -/
theorem compact_resumes_at (ran : compact schedule start log u = .ok t) (countedT : ResumesCounted t.slots.compensation)
    (countedU : ResumesCounted u.slots.compensation) {x : ScopeOccurrenceId}
    (fixed : renameScope (commitRenaming schedule start log u) x = x)
    (resumesOut : ∀ e ∈ resumeEntries u.slots.compensation.runMap,
      renameScope (commitRenaming schedule start log u) e.1 ≠ x) :
    t.slots.compensation.resumes.getD x ∅ = u.slots.compensation.resumes.getD x ∅ := by
  refine ReachCounts.getD_eq countedT countedU fun k => ?_
  rw [List.count_eq_zero.mpr fun member => resumesOut _ member fixed]
  refine List.count_eq_zero.mpr fun member => ?_
  rw [← resumes_reach] at member
  obtain ⟨waiting, waitingIn, entry⟩ := List.mem_flatMap.mp member
  obtain ⟨run, runIn, found⟩ := List.mem_filterMap.mp waitingIn
  obtain ⟨old, oldIn, rfl⟩ := compact_runs_of ran runIn
  cases resumed : old.resume with
  | none => simp [resumed] at found
  | some resume =>
    simp only [resumed, Option.map_some, Option.bind_some, suspended_renamed] at found
    cases held : resume.suspended? with
    | none => rw [held] at found; cases found
    | some was =>
      rw [held, Option.map_some, Option.some.injEq] at found
      rw [← found, suspendedReach_rescoped] at entry
      obtain ⟨e, eIn, named⟩ := List.mem_map.mp entry
      have position : (was.scope, e.2) ∈ resumeEntries u.slots.compensation.runMap := by
        rw [← resumes_reach]
        refine List.mem_flatMap.mpr ⟨was, List.mem_filterMap.mpr ⟨old, oldIn, by rw [resumed]; exact held⟩, ?_⟩
        have atScope : e.1 = was.scope := by
          unfold Suspended.reach at eIn
          cases leaves : was.leave <;> simp [leaves] at eIn <;> (try obtain ⟨_, _, rfl⟩ := eIn) <;> (try rw [eIn]) <;> rfl
        rw [← atScope]
        exact eIn
      exact resumesOut _ position (congrArg Prod.fst named)

end Compacted

/-- Two states that park alike at `x` index alike there, when each index covers its map. -/
theorem index_agree {s t : State} (covers : Laws.State.Covers s.slots.parkedIndex s.slots.parkedMap)
    (coversT : Laws.State.Covers t.slots.parkedIndex t.slots.parkedMap) {x : ScopeOccurrenceId}
    (parked : ∀ id : OccurrenceId, id.scope = x → s.slots.parkedMap[id]? = t.slots.parkedMap[id]?) :
    ∀ p : ParkedPlace, p.scope = x →
      ((s.slots.parkedIndex[p]?).isSome = true ↔ (t.slots.parkedIndex[p]?).isSome = true) := by
  intro p scope
  rw [covers p, coversT p]
  constructor
  · rintro ⟨w, member, rfl⟩
    exact ⟨w, mem_parkedList.mpr (by rw [← parked _ scope]; exact mem_parkedList.mp member), rfl⟩
  · rintro ⟨w, member, rfl⟩
    exact ⟨w, mem_parkedList.mpr (by rw [parked _ scope]; exact mem_parkedList.mp member), rfl⟩

/-- Two settle records hold no place at `x` when neither state parks a fresh arrival there. -/
theorem runs_agree {ctx ctx' : Ctx} (program : ctx'.program = ctx.program) {log log' : RunLog} {s t : State}
    {x : ScopeOccurrenceId}
    (committedS : ∀ w ∈ s.slots.parked, w.occurrence.scope = x → w.occurrence.ordinal.isFresh = false)
    (committedT : ∀ w ∈ t.slots.parked, w.occurrence.scope = x → w.occurrence.ordinal.isFresh = false) :
    ∀ p : ParkedPlace, p.scope = x →
      (((settleCtx ctx log s).parkedRuns[p]?).isSome = true ↔ ((settleCtx ctx' log' t).parkedRuns[p]?).isSome = true) := by
  intro p scope
  show ((scheduledRuns ctx.program.options.branchSchedule (runsOf log s))[p]?).isSome = true ↔
    ((scheduledRuns ctx'.program.options.branchSchedule (runsOf log' t))[p]?).isSome = true
  rw [program]
  cases ctx.program.options.branchSchedule with
  | orderInvariant => exact Iff.rfl
  | declarationDepthFirst =>
    simp only [scheduledRuns]
    rw [mem_runsOf, mem_runsOf]
    constructor
    · rintro ⟨w, member, fresh, rfl⟩
      rw [committedS w member scope] at fresh; cases fresh
    · rintro ⟨w, member, fresh, rfl⟩
      rw [committedT w member scope] at fresh; cases fresh

/-- The order positions of committed issues read no run log. -/
theorem positionLe_committed {ctx ctx' : Ctx} {a b : Issue} (ca : a.isFresh = false) (cb : b.isFresh = false) :
    ctx'.positionLe a b = ctx.positionLe a b := by
  cases a with
  | fresh _ _ => simp at ca
  | committed m =>
    cases b with
    | fresh _ _ => simp at cb
    | committed n => rfl

/-! ## A commit leaves a rested state -/

/-- A quiescent closure end queues no token: with no signal queued, the idle check it passed reads no context but the
program, so the token schedule saw none idle either. -/
theorem quiescent_unqueued {hooks : Hooks} {ctx : Ctx} {log : RunLog} {s : State} (quiet : Quiescent hooks ctx log s) :
    s.queuedTokens.toList = [] := by
  have empty : s.queuedSignals = ∅ := Std.ExtTreeMap.toList_eq_nil_iff.mp (firstBreadth_eq_none.mp quiet.1)
  have idle : idleScope? hooks ctx s = none := idleScope?_unsignalled (ctx := settleCtx ctx log s) empty rfl quiet.2.2.1
  have next := quiet.2.1
  rw [nextToken_eq] at next
  split at next
  · exact earliest_eq_none.mp next
  · simp only [idle, Option.isSome_none, Bool.false_eq_true, ite_false] at next
    exact latest_eq_none.mp next

/-- A closure that settles running, without the instance's completion, settled quiescent. -/
theorem settle_quiet {hooks : Hooks} {ctx : Ctx} {fuel work : Nat} {log : RunLog} {state : State}
    {after : State × RunLog} (ran : settle hooks ctx fuel work log state = .ok after)
    (journalled : ∀ unit ∈ after.2.positions, unit ∈ after.1.transitions) :
    after.1.status = .running → after.1.transitions.contains (.ofRoot (.idle [])) = false →
      Quiescent hooks ctx after.2 after.1 := by
  intro running unfinished
  rcases settle_ok_settled ran with stopped | ⟨quiet, -⟩ | ⟨_, _, completing⟩
  · exact absurd running stopped
  · exact quiet
  · have finished := journalled _ (by rw [completing.2.2.2.2]; exact mem_record.mpr (.inl rfl))
    rw [Std.ExtTreeMap.mem_iff_contains, unfinished] at finished
    cases finished

/-- A start's first closure begins seeded: the fresh instance parks nothing, so it has no join slot to refuse. -/
theorem initial_seeded {hooks : Hooks} {ctx : Ctx} {payload : StartInput} {initial : State}
    (clocked : advanceClock payload.atMs
      (((State.initial payload.instanceId payload.variables payload.businessKey).signal (.armScope State.root)).queueBatch
        (.ofRoot .seed)) = .ok initial) :
    Seeded hooks ctx initial := by
  have fresh : initial.slots.parkedIndex = ∅ ∧ initial.batchSignals = [] ∧ initial.transitions = ∅ := by
    rcases advanceClock_ok clocked with rfl | ⟨_, rfl⟩ <;>
      simp [Laws.State.queueBatch_grouped_eq, Laws.State.signal_eq, Laws.State.initial_eq]
  refine ⟨fresh.2.2, fresh.2.1, ⟨fun slot inside _ _ => ?_, fun slot p dirty => by simp at dirty⟩⟩
  have tagged : Tagged initial.slots.parkedIndex := by
    rw [fresh.1]
    exact tagged_of_covers (parked := ∅) fun place => by simp [parkedList]
  obtain ⟨q, member, -⟩ := (mem_joinScopes tagged).mp (mem_joinSlots.mp inside).1
  rw [fresh.1] at member
  simp at member

/-- What a settled closure's end gives the commit's rest (`orderJournal_rested`): under a context of the program, a
closure that ends running without the instance's completion ended quiescent. -/
abbrev EndsQuiet (hooks : Hooks) (program : Program) (settled : State × RunLog) : Prop :=
  ∃ ctx : Ctx, ctx.program = program ∧ (settled.1.status = .running →
    settled.1.transitions.contains (.ofRoot (.idle [])) = false → Quiescent hooks ctx settled.2 settled.1)

/-- **A commit leaves a rested state** (`Rested`): a closure that settled running and quiescent refused every join
slot (`reoffer_refused`), and at a scope occurrence outside the seed the commit leaves (`Step.commitSeed`) it moves
nothing that refusal read (`slotTry_transport`): the arrivals parked there are committed and kept, the records keep
their incoming flows, and the reach and resume entries are the settled state's (`compact_reachCount`,
`compact_resumes_at`). A closure that ran the instance's completion seeds every parked arrival's scope occurrence. -/
theorem orderJournal_rested {hooks : Hooks} (stable : OfferStable hooks) {program : Program} {ctx : Ctx}
    (same : ctx.program = program) {start settled : State} {log : RunLog} {after : State}
    (formed : WellFormed program settled) (counted : CountersFrom start settled)
    (batches : settled.batchSignals = [] ∧ settled.batchTokens = [] ∧ settled.batchIntents = [])
    (keys : ∀ occurrence ∈ settled.occurrences, occurrence.id.scope = occurrence.scope)
    (quiet : settled.status = .running → settled.transitions.contains (.ofRoot (.idle [])) = false →
      Quiescent hooks ctx log settled)
    (made : orderJournal program.options.branchSchedule start (.ok (settled, log)) = .ok after) :
    Rested hooks program after := by
  have ran := orderJournal_of made
  have formedT := compact_wellFormed formed counted batches keys ran
  have kept := compact_kept ran
  refine ⟨by rw [kept.batchSignals]; exact batches.1, fun running ctx' same' slot inside unseeded => ?_⟩
  have facts := ordered_facts log formed counted batches
  have quietBefore : allSignals (ordered log settled) = [] ∧ allQueuedTokens (ordered log settled) = [] :=
    ⟨facts.quietSignals, facts.quietTokens⟩
  have settledU : SlotsSettled (ordered log settled) :=
    formed.settled.transport ⟨fun _ member => member, fun _ member => member, fun _ member => member, id⟩
      (.of_same rfl rfl rfl (.of_eq rfl)) (.of_same rfl rfl (.of_eq rfl)) (fun _ member _ => .inl member)
      (fun _ queued => absurd queued (quiet_queued quietBefore))
      (fun _ member => by rw [quietBefore.1] at member; cases member) (fun _ member => .inl member)
  have taggedS := tagged_of_covers formed.parkedIndexed
  have taggedT := tagged_of_covers formedT.parkedIndexed
  -- the arrival the slot was offered parks at its scope occurrence, renamed from one the closure settled with
  obtain ⟨p, pIn, pScope⟩ := (mem_joinScopes taggedT).mp (mem_joinSlots.mp inside).1
  obtain ⟨w, wIn, rfl⟩ := (formedT.parkedIndexed p).mp pIn
  obtain ⟨old, oldIn, rfl⟩ := compact_parked_of ran wIn
  have oldScope : renameScope (commitRenaming program.options.branchSchedule start log (ordered log settled))
      old.occurrence.scope = slot.scope := by
    rw [← pScope]
    show _ = (renameId _ old.occurrence).scope
    rw [renameId_eq]
  have seedOut : ∀ y ∈ commitSeed settled,
      renameScope (commitRenaming program.options.branchSchedule start log (ordered log settled)) y ≠ slot.scope :=
    fun y member named => unseeded (by
      rw [compact_offerSeed ran]
      exact List.mem_map.mpr ⟨y, member, named⟩)
  have nonempty : settled.slots.parkedMap.isEmpty = false := by
    cases empty : settled.slots.parkedMap.isEmpty with
    | false => rfl
    | true =>
      have contains := contains_of_parked oldIn
      rw [Std.ExtTreeMap.isEmpty_iff.mp empty] at contains
      simp at contains
  cases ended : settled.transitions.contains (.ofRoot (.idle [])) with
  | true =>
    refine absurd oldScope (seedOut _ ?_)
    unfold commitSeed
    simp only [nonempty, ended, Bool.false_eq_true, ite_false, ite_true]
    exact List.mem_map_of_mem oldIn
  | false =>
  have seeded : ∀ y, (y ∈ (touchedArrivals settled.slots.parkedMap settled.issued).map (·.scope) ∨
      y ∈ settled.slots.held.map (·.scope) ∨ y ∈ (resumeEntries settled.slots.compensation.runMap).map (·.1)) →
      y ∈ commitSeed settled := fun y member => by
    unfold commitSeed
    simp only [nonempty, ended, Bool.false_eq_true, ite_false, List.mem_append]
    rcases member with touched | held | resumed
    · exact .inl (.inl touched)
    · exact .inl (.inr held)
    · exact .inr resumed
  have untouched : ∀ o f, (ordered log settled).slots.parkedMap[o]? = some f →
      renameScope (commitRenaming program.options.branchSchedule start log (ordered log settled)) o.scope = slot.scope →
      o ∉ touchedArrivals (ordered log settled).slots.parkedMap (ordered log settled).issued :=
    fun o _ _ named touched => seedOut o.scope (seeded _ (.inl (List.mem_map_of_mem touched))) named
  have keptOld := parked_kept (schedule := program.options.branchSchedule) (start := start) (log := log) settledU
    old.occurrence old.flow (mem_parkedList.mp oldIn) (untouched _ _ (mem_parkedList.mp oldIn) oldScope)
  have keptScope : renameScope (commitRenaming program.options.branchSchedule start log (ordered log settled))
      old.occurrence.scope = old.occurrence.scope := by
    have := congrArg OccurrenceId.scope keptOld
    rwa [renameId_eq] at this
  have xIs : slot.scope = old.occurrence.scope := oldScope.symm.trans keptScope
  have fixed : renameScope (commitRenaming program.options.branchSchedule start log (ordered log settled)) slot.scope =
      slot.scope := by
    rw [xIs]; exact keptScope
  have standing : slot.scope ∈ standingKeys (ordered log settled) := by
    rw [xIs]; exact facts.owned.parkedScopes old oldIn
  have parkedAgree := compact_parked_at ran facts.counted facts.owned facts.rooted settledU fixed untouched
  have committedS : ∀ v ∈ settled.slots.parked, v.occurrence.scope = slot.scope → v.occurrence.ordinal.isFresh = false := by
    intro v vIn vScope
    cases fresh : v.occurrence.ordinal with
    | committed n => simp
    | fresh unit index =>
      obtain ⟨-, -, -, tabled⟩ := (formed.settled.parked v vIn).1
      exact absurd (mem_touchedArrivals (mem_parkedList.mp vIn) fresh (tabled unit index fresh))
        (untouched _ _ (mem_parkedList.mp vIn) (by rw [vScope, fixed]))
  have committedT : ∀ v ∈ after.slots.parked, v.occurrence.scope = slot.scope →
      v.occurrence.ordinal.isFresh = false := fun v vIn vScope =>
    committedS v (mem_parkedList.mpr (by rw [parkedAgree _ vScope]; exact mem_parkedList.mp vIn)) vScope
  have running' : settled.status = .running := by rw [← running, kept.status]
  have quiescent := quiet running' ended
  have tokens := quiescent_unqueued quiescent
  have agree : PickAgree (settleCtx ctx log settled) (settleCtx ctx' {} after) settled after slot.scope :=
    ⟨by show ctx'.program = ctx.program; rw [same', same], taggedS, taggedT,
      index_agree formed.parkedIndexed formedT.parkedIndexed parkedAgree,
      runs_agree (by show ctx'.program = ctx.program; rw [same', same]) committedS committedT, parkedAgree,
      fun a aIn b bIn aScope bScope => positionLe_committed (committedS a aIn aScope) (committedS b bIn bScope)⟩
  have records : ∀ id o, id.scope = slot.scope → settled.slots.parkedMap.contains id = true →
      settled.occurrence? id = some o → ∃ o', after.occurrence? id = some o' ∧ o'.incoming = o.incoming ∧
        o'.scope = o.scope := by
    intro id o idScope contains found
    obtain ⟨oIn, named⟩ := occurrence?_some found
    obtain ⟨f, parked⟩ := Option.isSome_iff_exists.mp
      (by rw [← Std.ExtTreeMap.contains_eq_isSome_getElem?]; exact contains : (settled.slots.parkedMap[id]?).isSome = true)
    have keptId := parked_kept (schedule := program.options.branchSchedule) (start := start) (log := log) settledU id f
      parked (untouched id f parked (by rw [idScope, fixed]))
    have mem := compact_occurrenceRecord_mem ran
      (occurrences_apart facts.counted facts.issued facts.owned facts.rooted keys formed.distinct.occurrencesKeyed) oIn
    have idEq : (renamedOccurrence (commitRenaming program.options.branchSchedule start log (ordered log settled))
        (commitPositioning program.options.branchSchedule start log (ordered log settled))
        (commitRekey program.options.branchSchedule start log (ordered log settled)) o).id = id := by
      show renameId _ o.id = id
      rw [named, keptId]
    have foundT := occurrence?_of_mem formedT.distinct.occurrencesKeyed mem
    rw [idEq] at foundT
    refine ⟨_, foundT, rfl, ?_⟩
    show renameScope _ o.scope = o.scope
    rw [← keys o oIn, named, idScope, fixed]
  have uEntries : (ordered log settled).reachEntries = settled.reachEntries :=
    reachEntries_congr (by simp [allQueuedTokens, tokens]) rfl rfl rfl rfl
  have offer : Laws.State.OfferAgree settled after slot.scope slot.scope :=
    ⟨ReachCounts.getD_eq formed.reach formedT.reach fun k => by
      rw [compact_reachCount ran facts.counted facts.issued facts.owned facts.rooted keys formed.distinct.items
        formed.distinct.scopesKeyed settledU standing fixed
        (fun h hIn named => seedOut h.scope (seeded _ (.inr (.inl (List.mem_map_of_mem hIn)))) named) k, uEntries],
      (compact_resumes_at ran formedT.resumes formed.resumes fixed
        (fun e eIn named => seedOut e.1 (seeded _ (.inr (.inr (List.mem_map_of_mem eIn)))) named)).symm⟩
  have slotIn : slot ∈ joinSlots settled := by
    rw [mem_joinSlots_iff taggedS, ← scopeSlots_congr taggedS taggedT agree.index]
    exact (mem_joinSlots_iff taggedT).mp inside
  exact slotTry_transport stable agree batches.1 (by rw [kept.batchSignals]; exact batches.1) keys records offer
    (reoffer_refused quiescent.2.2.2 slot slotIn)

end Kernel.Laws.Step
