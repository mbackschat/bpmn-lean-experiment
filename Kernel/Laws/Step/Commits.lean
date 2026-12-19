module

public import Kernel.Laws.Step.Settled

/-! # Laws of the step function: what the commit takes of the closure's start

`Step.step` keeps `inv` through the commit (`step_keeps`, `running_keeps`): the closure keeps `inv` between micro-steps
(`Kernel.Laws.Step.Keeps`), and beside it a property relative to the state the closure began from (`StartKeeps`), which
`Phases.runOrder` takes, and the commit leaves a committed, rested state (`orderJournal_committed`,
`orderJournal_rested`). It reads no body itself. Nothing executable imports this module.
-/

public section

/-! ## Laws of the step function: a commit leaves a rested state (`Rested`)

A closure that settles with the instance running refused every join slot (`Quiescent`, `readyJoins_none`), and the
commit moves nothing a join slot's offer reads at a scope occurrence outside the offer seed it leaves (`Step.commitSeed`):
the arrivals parked there are committed and kept, their records keep their incoming flows, and the reach and resume
entries there are the settled state's, renamed apart from every other (`compact_reachCount`, `compact_resumes_at`). So every join slot of the
committed state outside its seed is refused under every context of the program (`orderJournal_rested`), which
`Step.settleFrom`'s offer queue takes (`rested_seeded`).
-/

namespace Kernel.Laws.Step

open Kernel Kernel.Step Kernel.Laws.State

/-! ## Reading a refused closure end -/

/-- A rest whose round is empty refused every join slot. -/
theorem readyJoins_none {hooks : Hooks} {ctx : Ctx} {state : State} (none : readyJoins hooks ctx state = .ok []) :
    ∀ slot ∈ joinSlots state, offerSlot hooks ctx state slot = .ok .none := by
  intro slot inside
  rw [readyJoins_def] at none
  exact roundOf_none none slot (mem_offerKeys.mpr inside)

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
theorem compact_offerSeed (ran : compactSpec schedule start log u = .ok t) :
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
theorem compact_parkedMap (ran : compactSpec schedule start log u = .ok t) :
    t.slots.parkedMap = u.slots.parkedMap.foldl (fun renamed occurrence flow =>
      renamed.insert (renameId (commitRenaming schedule start log u) occurrence) flow) ∅ := by
  rw [compact_slots ran, renameSlots_eq]

/-- The commit's held map is the ordered state's re-keyed by the renaming. -/
theorem compact_heldMap (ran : compactSpec schedule start log u = .ok t) :
    t.slots.heldMap = u.slots.heldMap.foldl (fun renamed occurrence entry =>
      renamed.insert (renameId (commitRenaming schedule start log u) occurrence)
        { entry with scope := renameScope (commitRenaming schedule start log u) entry.scope }) ∅ := by
  rw [compact_slots ran, renameSlots_eq]

/-- At a scope occurrence `x` the renaming fixes, onto which it moves no touched arrival, the commit keeps the parked
map: each arrival parked there is kept (`parked_kept`), and no other one is renamed there. -/
theorem compact_parked_at (ran : compactSpec schedule start log u = .ok t) (counted : CountersFrom start u) (owned : Owned u)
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

/-- At a standing scope occurrence `x` the renaming fixes, onto which it moves no held occurrence, a commit keeps the
positions counted there: the queues are empty, each other family of the committed state is the ordered state's renamed
(`count_renamed`), and the renaming keeps the standing scope occurrences apart (`standing_apart`). -/
theorem compact_reachCount (ran : compactSpec schedule start log u = .ok t) (counted : CountersFrom start u)
    (issued : IssuedBelow u) (owned : Owned u) (rooted : Rooted u)
    (keys : ∀ occurrence ∈ u.occurrences, occurrence.id.scope = occurrence.scope) (itemsKeyed : KeyedBy u.openItems)
    (scopesKeyed : ScopesKeyed u.scopeMap) (settled : SlotsSettled u) (covered : RenameCovered u) {x : ScopeOccurrenceId}
    (standing : x ∈ standingKeys u)
    (fixed : renameScope (commitRenaming schedule start log u) x = x) (k : ReachKey) :
    t.reachEntries.count (x, k) = u.reachEntries.count (x, k) := by
  have tokens := (compact_queues ran).2
  have heldMap := compact_heldMap ran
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
    · simp only [Laws.State.openItem_elementReach_def, renamedItem_reachKey, renamedItem, Laws.State.mapHost_passive,
        Laws.State.openItem_passive_def]
      split <;> simp
    · simp only [Laws.State.openItem_elementReach_def] at member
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
      simp only [Laws.State.scopeOccurrence_elementReach_def, ScopeOccurrence.parent_eq] at parent ⊢
      rw [parent]
      cases a.id.parent? <;> cases a.element <;> simp
    · simp only [Laws.State.scopeOccurrence_elementReach_def, ScopeOccurrence.parent_eq] at member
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
  have held : ((heldList (compacted schedule start log u).slots.heldMap).flatMap Held.reach).count (x, k) =
      ((heldList u.slots.heldMap).flatMap Held.reach).count (x, k) := by
    rw [heldMap]
    have apart := (covers_held (schedule := schedule) (start := start) (log := log) counted rooted covered).apart
    have perm := (perm_rekey (g := fun (v : HeldEntry) => { v with scope := renameScope (commitRenaming schedule start log u) v.scope })
      fun a b a' b' af bf same => apart a a' b b' af bf same).map
        (fun (entry : OccurrenceId × HeldEntry) => ({ occurrence := entry.1, scope := entry.2.scope } : Held))
    rw [List.map_map] at perm
    refine count_renamed (r := commitRenaming schedule start log u) (h := renamedHeld (commitRenaming schedule start log u)) (by
      rw [heldList_toList, heldList_toList, List.map_map]
      exact perm) (fun a _ => ?_) (fun a am e member => ?_) k
    · simp [Laws.State.heldReach_def, renameId_eq]
    · simp only [Laws.State.heldReach_def, List.mem_singleton] at member
      rw [member]
      obtain ⟨v, found, scopeOf⟩ := heldEntry_of am
      obtain ⟨same, standing, -⟩ := covered.held a.occurrence v found
      exact fixStanding a.scope (scopeOf ▸ same ▸ standing)
  have parked : ((parkedList (compacted schedule start log u).slots.parkedMap).flatMap Parked.reach).count (x, k) =
      ((parkedList u.slots.parkedMap).flatMap Parked.reach).count (x, k) := by
    rw [compact_parkedMap ran]
    have perm := (perm_rekey (g := fun flow => flow)
      (parked_apart (schedule := schedule) (start := start) (log := log) counted owned rooted settled)).map
        (fun (entry : OccurrenceId × FlowId) => ({ occurrence := entry.1, flow := entry.2 } : Parked))
    rw [List.map_map] at perm
    refine count_renamed (r := commitRenaming schedule start log u) (h := renamedParked (commitRenaming schedule start log u)) (by
      simp only [Laws.State.parkedList_def]
      rw [List.map_map]
      exact perm) (fun a _ => ?_) (fun a am e member => ?_) k
    · simp [Laws.State.parkedReach_def, renameId_eq]
    · simp only [Laws.State.parkedReach_def, List.mem_singleton] at member
      rw [member]
      exact fixStanding a.occurrence.scope (owned.parkedScopes a am)
  rw [reachEntries_count, reachEntries_count, tokens, items, scopes, parked, held]

/-- A suspended occurrence moved to another scope occurrence holds its positions there. -/
theorem suspendedReach_rescoped (waiting : Suspended) (scope : ScopeOccurrenceId) :
    Suspended.reach { waiting with scope } = (Suspended.reach waiting).map fun entry => (scope, entry.2) := by
  simp only [Laws.State.suspendedReach_def]
  cases waiting.leave <;> simp [List.map_map]

/-- A suspended occurrence holds its positions in its own scope occurrence. -/
theorem suspendedReach_scope {waiting : Suspended} {e : ScopeOccurrenceId × ReachKey} (member : e ∈ waiting.reach) :
    e.1 = waiting.scope := by
  simp only [Laws.State.suspendedReach_def] at member
  cases leaves : waiting.leave <;> simp [leaves] at member <;> (try obtain ⟨_, _, rfl⟩ := member) <;> (try rw [member]) <;> rfl

/-- At a standing scope occurrence `x` the renaming fixes, a commit keeps the positions the compensation runs' resumes
hold there: the runs rename apart (`runs_renamed_apart`), and each resume lies in an issued scope occurrence
(`ResumesIssued`), which the renaming moves onto `x` only from `x` (`renameScope_apart`). -/
theorem compact_resumes_at (ran : compactSpec schedule start log u = .ok t) (countedT : ResumesCounted t.slots.compensation)
    (countedU : ResumesCounted u.slots.compensation) (counted : CountersFrom start u) (keyed : ActivationsKeyed u)
    (issued : IssuedBelow u) (rooted : Rooted u) (covered : RenameCovered u) {x : ScopeOccurrenceId}
    (standing : x ∈ standingKeys u) (fixed : renameScope (commitRenaming schedule start log u) x = x)
    (moved : CompensationMoved (commitRenaming schedule start log u) u.slots.compensation) :
    t.slots.compensation.resumes.getD x ∅ = u.slots.compensation.resumes.getD x ∅ := by
  refine ReachCounts.getD_eq countedT countedU fun k => ?_
  rw [← resumes_reach, ← resumes_reach]
  have perm := (compact_runs_perm ran moved (runs_renamed_apart counted keyed issued rooted covered)).filterMap
    (·.resume.bind Resume.suspended?)
  rw [List.filterMap_map] at perm
  refine count_renamed (r := commitRenaming schedule start log u)
    (h := fun waiting => { waiting with scope := renameScope (commitRenaming schedule start log u) waiting.scope })
    (perm.trans (.of_eq ?_)) (fun waiting _ => ?_) (fun waiting held e member => ?_) k
  · rw [List.map_filterMap]
    congr 1
    funext run
    simp only [Function.comp_apply, renamedRun_resume]
    cases resumed : run.resume <;> simp [suspended_renamed]
  · rw [suspendedReach_rescoped]
    exact List.map_congr_left fun e member => by rw [suspendedReach_scope member]
  · rw [suspendedReach_scope member]
    obtain ⟨run, runIn, found⟩ := List.mem_filterMap.mp held
    exact ⟨fun same => renameScope_apart counted rooted ((covered.resumesIssued run runIn).1 waiting found) standing
      (same.trans fixed.symm), fun named => named ▸ fixed⟩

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
    exact ⟨w, mem_parkedList.mpr (by rw [← parked _ (by simpa only [Laws.State.ofArrival_scope] using scope)]; exact mem_parkedList.mp member), rfl⟩
  · rintro ⟨w, member, rfl⟩
    exact ⟨w, mem_parkedList.mpr (by rw [parked _ (by simpa only [Laws.State.ofArrival_scope] using scope)]; exact mem_parkedList.mp member), rfl⟩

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
  | orderInvariant => simp only [Laws.Step.scheduledRuns_orderInvariant]
  | declarationDepthFirst =>
    simp only [Laws.Step.scheduledRuns_declarationDepthFirst]
    rw [mem_runsOf, mem_runsOf]
    constructor
    · rintro ⟨w, member, fresh, rfl⟩
      rw [committedS w member (by simpa only [Laws.State.ofArrival_scope] using scope)] at fresh; cases fresh
    · rintro ⟨w, member, fresh, rfl⟩
      rw [committedT w member (by simpa only [Laws.State.ofArrival_scope] using scope)] at fresh; cases fresh

/-- The order positions of committed issues read no run log. -/
theorem positionLe_committed {ctx ctx' : Ctx} {a b : Issue} (ca : a.isFresh = false) (cb : b.isFresh = false) :
    ctx'.positionLe a b = ctx.positionLe a b := by
  cases a with
  | fresh _ _ => simp at ca
  | committed m =>
    cases b with
    | fresh _ _ => simp at cb
    | committed n => simp only [Laws.Hooks.positionLe_eq, Laws.State.notAfter_committed]

/-! ## A commit leaves a rested state -/

/-- A quiescent closure end queues no token: with no signal queued, the idle check it passed reads no context but the
program, so the token schedule saw none idle either. -/
theorem quiescent_unqueued {hooks : Hooks} {ctx : Ctx} {log : RunLog} {s : State} (quiet : Quiescent hooks ctx log s) :
    s.queuedTokens.toList = [] := by
  have empty : s.queuedSignals = ∅ := Std.ExtTreeMap.toList_eq_nil_iff.mp (firstBreadth_eq_none.mp quiet.1)
  have idle : idleScope? ctx s = none := idleScope?_none (ctx := settleCtx ctx log s) quiet.2.2.1
  have next := quiet.2.1
  rw [nextToken_eq] at next
  split at next
  · exact earliest_eq_none.mp next
  · simp only [idle, Option.isSome_none, Bool.false_eq_true, ite_false] at next
    exact latest_eq_none.mp next

/-- A closure that settles running, without the instance's completion, settled quiescent. -/
theorem settle_quiet {hooks : Hooks} {ctx : Ctx} {fuel work : Nat} {log : RunLog} {round : List SlotKey} {state : State}
    {after : State × RunLog} (ran : settle hooks ctx fuel work log round state = .ok after)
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
theorem initial_seeded {hooks : Hooks} {ctx : Ctx} {payload : StartInput} {variables : List (String × Value)} {initial : State}
    (clocked : advanceClock payload.atMs
      ((State.initial payload.instanceId variables payload.businessKey).queueBatch
        (.ofRoot .seed)) = .ok initial) :
    Seeded hooks ctx initial := by
  have fresh : initial.slots.parkedIndex = ∅ ∧ initial.batchSignals = [] ∧ initial.transitions = ∅ := by
    rcases advanceClock_ok clocked with rfl | ⟨_, rfl⟩ <;>
      simp [Laws.State.queueBatch_grouped_eq, Laws.State.initial_eq]
  refine ⟨fresh.2.2, fresh.2.1, ⟨fun slot inside _ _ => ?_, fun slot p dirty => by simp at dirty⟩⟩
  have tagged : Tagged initial.slots.parkedIndex := by
    rw [fresh.1]
    exact tagged_of_covers (parked := ∅) fun place => by simp [Laws.State.parkedList_def]
  obtain ⟨q, member, -⟩ := (mem_joinScopes tagged).mp (mem_joinSlots.mp inside).1
  rw [fresh.1] at member
  simp at member

/-- What a settled closure's end gives the commit's rest (`orderJournal_rested`): under a context of the program, a
closure that ends running without the instance's completion ended quiescent. -/
abbrev EndsQuiet (hooks : Hooks) (program : Program) (settled : State × RunLog) : Prop :=
  ∃ ctx : Ctx, ctx.program = program ∧ (settled.1.status = .running →
    settled.1.transitions.contains (.ofRoot (.idle [])) = false → Quiescent hooks ctx settled.2 settled.1)

/-- **A commit leaves a rested state** (`Rested`): a closure that settled running and quiescent refused every join
slot (`readyJoins_none`), and at a scope occurrence outside the seed the commit leaves (`Step.commitSeed`) it moves
nothing that refusal read (`offerSlot_transport`): the arrivals parked there are committed and kept, the records keep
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
  have ran := orderJournal_spec formed counted batches made
  have formedT := compact_wellFormed formed counted batches keys ran
  have kept := compact_kept ran
  refine ⟨by rw [kept.batchSignals]; exact batches.1, by rw [kept.batchTokens]; exact batches.2.1,
    fun running ctx' same' slot inside unseeded => ?_⟩
  have facts := ordered_facts log formed counted batches
  have quietBefore : allSignals (ordered log settled) = [] ∧ allQueuedTokens (ordered log settled) = [] :=
    ⟨facts.quietSignals, facts.quietTokens⟩
  have settledU : SlotsSettled (ordered log settled) :=
    formed.settled.transport ⟨fun _ member => member, fun _ member => member, fun _ member => member, id, fun _ _ found => found⟩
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
    rw [← pScope, Laws.State.ofArrival_scope]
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
    simp only [Laws.Step.commitSeed_def]
    simp only [nonempty, ended, Bool.false_eq_true, ite_false, ite_true]
    exact List.mem_map_of_mem oldIn
  | false =>
  have seeded : ∀ y, y ∈ (touchedArrivals settled.slots.parkedMap settled.issued).map (·.scope) →
      y ∈ commitSeed settled := fun y member => by
    simp only [Laws.Step.commitSeed_def]
    simp only [nonempty, ended, Bool.false_eq_true, ite_false]
    exact member
  have untouched : ∀ o f, (ordered log settled).slots.parkedMap[o]? = some f →
      renameScope (commitRenaming program.options.branchSchedule start log (ordered log settled)) o.scope = slot.scope →
      o ∉ touchedArrivals (ordered log settled).slots.parkedMap (ordered log settled).issued :=
    fun o _ _ named touched => seedOut o.scope (seeded _ (List.mem_map_of_mem touched)) named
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
  have coveredU := ordered_covered formed.issued formed.settled formed.covered formed.triggers formed.activations
    quietBefore
  have offer : Laws.State.OfferAgree settled after slot.scope slot.scope :=
    ⟨ReachCounts.getD_eq formed.reach formedT.reach fun k => by
      rw [compact_reachCount ran facts.counted facts.issued facts.owned facts.rooted keys formed.distinct.items
        formed.distinct.scopesKeyed settledU coveredU standing fixed k, uEntries],
      (compact_resumes_at ran formedT.resumes formed.resumes facts.counted (ordered_activations formed.activations)
        facts.issued facts.rooted coveredU standing fixed (compensation_moved facts.counted
          (ordered_activations formed.activations) facts.issued facts.rooted coveredU settledU)).symm⟩
  have slotIn : slot ∈ joinSlots settled := by
    rw [mem_joinSlots_iff taggedS, ← scopeSlots_congr taggedS taggedT agree.index]
    exact (mem_joinSlots_iff taggedT).mp inside
  exact offerSlot_transport stable agree batches.1 (by rw [kept.batchSignals]; exact batches.1) keys records offer
    (readyJoins_none quiescent.2.2.2 slot slotIn)

end Kernel.Laws.Step

namespace Kernel.Laws.Step

variable {schedule : BranchSchedule}

open Kernel Kernel.Step

section Walk

variable {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} {inv : Program → State → Prop} {base : Program → State → Prop}

/-! ## What the commit takes of the closure's start

`Phases.runOrder` compacts a settled closure against the counters of the state the closure began from, so it takes
what the closure keeps relative to that start (`CountersFrom`, DC12), with no running batch and every occurrence under
its own scope occurrence's key. A property relative to the start is carried by its own hook contract and phases, one
for every start (`StartKeeps`), through the same walk as `inv`. -/

/-- What the hooks and `Step`'s phases keep of a property `aux start` relative to the state `start` a closure began
from, for every start. -/
structure StartKeeps (hooks : Hooks) (hookWrites : Laws.Step.PipelineWrites) (aux : State → Program → State → Prop) : Prop where
  contract : ∀ start, HookContract hooks hookWrites (aux start)
  phases : ∀ start, ClosurePhases (aux start)
  pipeline : ∀ start, PipelineKeeps hooks (aux start)

/-- The ordered state reports every idle scope occurrence the settled one does, and every one the queued tokens it drops
kept busy (`Step.idleSeed`): one idle once they are unmarked was idle before or among them (`busyUnmark_idle`). -/
theorem ordered_tracked {log : RunLog} {state : State} (keyed : Laws.State.ScopesKeyed state.scopeMap)
    (tracked : Laws.State.IdleTracked state) : Laws.State.IdleTracked (ordered log state) := by
  intro entry member framed root idle
  have unmarked : (busyUnmark state.busyCount
      ((state.allTokens.take state.queuedTokens.size).map (·.busyScope))).getD entry.id 0 = 0 := by
    simpa [Laws.State.idle_def] using idle
  have candidate : entry.id ∈ idleCandidates state := by
    rw [Laws.Step.idleCandidates_def]
    refine List.mem_filter.mpr ⟨?_, by rw [(Laws.State.mem_scopeList_keyed keyed).mp member]; simp [framed]⟩
    rcases Laws.State.busyUnmark_idle (marked := []) (by rw [Laws.State.busyMark_nil]; exact unmarked) with before | dropped
    · obtain ⟨unit, reported⟩ := tracked entry member framed root (by simpa [Laws.State.idle_def] using before)
      exact List.mem_append_left _ (mem_idleReportedScopes reported)
    · exact List.mem_append_right _ dropped
  dsimp only [ordered]
  rw [Laws.State.idleSeed_def]
  refine ⟨.ofRoot .seed, Laws.State.mem_idleReport.mpr (.inr ⟨rfl, List.mem_filter.mpr ⟨candidate, ?_⟩, root⟩)⟩
  simpa using unmarked

/-- A commit keeps every idle scope occurrence reported: a closure that issued nothing commits its state as it is, and
a renaming moves the reports of the scope occurrences it touches (`Laws.State.renameState_tracked`). -/
theorem compact_tracked {start : State} {log : RunLog} {s t : State} (ran : compactSpec schedule start log s = .ok t)
    (covers : CommitCovers schedule start log s) (issued : Laws.State.IssuedBelow s) (rooted : Laws.State.Rooted s)
    (keyed : Laws.State.ScopesKeyed s.scopeMap) (counted : Laws.State.BusyCounted s)
    (seeded : ∀ unit y, y ∈ s.idled.getD unit ∅ → unit = .ofRoot .seed) (tokens : Laws.State.allQueuedTokens s = [])
    (tracked : Laws.State.IdleTracked s) : Laws.State.IdleTracked t := by
  rcases compact_cases ran with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact tracked
  have same := advance_frame (commitRenaming schedule start log s) (assign schedule start log s).2
    (renameState (commitRenaming schedule start log s) (commitPositioning schedule start log s) (commitRekey schedule start log s) s)
  have kept := Laws.State.renameState_tracked covers keyed counted seeded tokens
    (fun _ v found => renamed_parent (renameBy_fixes _)
      (ScopeIssued.layered (issued.scopes v (Laws.State.mem_scopeList.mpr ⟨_, found⟩))))
    (renameScope_root rooted (renameBy_fixes _)) tracked
  unfold compacted
  rw [same]
  exact kept.of_same rfl rfl rfl

/-- A fresh instance holds no readiness to group: what the start's batch gives
`State.queueBatch`. -/
theorem groupsQueued_initial (instanceId : String) (variables : List (String × Value)) (businessKey : Option String) :
    GroupsQueued (State.initial instanceId variables businessKey) fun _ => none :=
  groupsQueued_none fun index _ _ _ => by
    rw [Laws.State.initial_eq]
    rcases index with _ | _ <;> simp

/-- A commit leaves a committed state: no transition (`orderJournal_closed`, DC4), an empty issue table (DC12), from
a settled closure whose occurrences do, every occurrence under its own scope occurrence's key (`orderJournal_keyed`,
DC26), from one that reports every idle scope occurrence, a state that does (`ordered_tracked`, `compact_tracked`), and
no queued signal (`orderJournal_closed`). -/
theorem orderJournal_committed {program : Program} {start settled : State} {log : RunLog} {after : State}
    (ran : orderJournal schedule start (.ok (settled, log)) = .ok after) (formed : Laws.State.WellFormed program settled)
    (counted : Laws.State.CountersFrom start settled) (batches : Unbatched settled)
    (keyed : ∀ occurrence ∈ settled.occurrences, occurrence.id.scope = occurrence.scope)
    (tracked : Laws.State.IdleTracked settled) (issuer : settled.issuing = .ofRoot .seed) : Laws.State.Committed after := by
  have spec := orderJournal_spec formed counted batches ran
  have facts := ordered_facts log formed counted batches
  have seeded : ∀ unit y, y ∈ (ordered log settled).idled.getD unit ∅ → unit = .ofRoot .seed := fun unit y member => by
    dsimp only [ordered] at member
    rw [Laws.State.idleSeed_def] at member
    rcases Laws.State.mem_idleReport.mp member with held | ⟨rfl, -⟩
    · simp at held
    · rfl
  refine ⟨(orderJournal_closed ran).2.2.1, compact_issued spec, ?_, ?_,
    compact_tracked spec (ordered_covers formed counted batches) facts.issued facts.rooted formed.distinct.scopesKeyed
      (Laws.State.unqueueAll_busy formed.busy rfl rfl rfl rfl rfl rfl rfl) seeded facts.quietTokens
      (ordered_tracked formed.distinct.scopesKeyed tracked), (orderJournal_closed ran).2.1, ?_, ?_⟩
  · exact orderJournal_keyed ran formed counted batches keyed
  · exact (orderJournal_closed ran).1
  · rcases compact_cases spec with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact issuer
    · rfl
  · rcases compact_cases spec with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · rfl
    · simp only [advanceCounters_transients, Laws.State.renameState_transients]

/-- `Step.step` on a running instance settles with no running batch in a state that keeps `inv` and `aux start` of the
state `start` its closure began from, which the commit orders against, when every state that keeps `inv` keeps `aux`
relative to itself, and the input's start of a committed before-state keeps `inv`. -/
theorem running_relative {aux : State → Program → State → Prop} (contract : HookContract hooks hookWrites inv)
    (phases : ClosurePhases inv) (pipeline : PipelineKeeps hooks inv) (relative : StartKeeps hooks hookWrites aux)
    (facts : StateFacts) (framing : Framing hooks hookWrites base) (based : ∀ program s, inv program s → base program s)
    (auxBased : ∀ start program s, aux start program s → base program s)
    (entry : ∀ program s, inv program s → (∀ occurrence ∈ s.occurrences, occurrence.id.scope = occurrence.scope) →
      aux s program s)
    (queued : ∀ (state : State) unit grouped, Unbatched (state.queueBatch unit grouped)) {program : Program} {before : State}
    {input : Input} {after : State} (committed : Laws.State.Committed before) (rested : Rested hooks program before)
    (holds : inv program { before with journal := [], intents := [], transitions := ∅, offerRounds := ∅, outboxes := ∅, draft := {}, writes := [], completionBase := before.nextOrder })
    (ran : step hooks program (some before) input = .ok after) :
    ∃ (start : State) (settled : State × RunLog), (inv program settled.1 ∧ aux start program settled.1 ∧
      Unbatched settled.1 ∧ Laws.State.IdleTracked settled.1 ∧ settled.1.issuing = .ofRoot .seed ∧
        EndsQuiet hooks program settled) ∧
        orderJournal program.options.branchSchedule start (.ok settled) = .ok after := by
  rcases step_ok ran with ⟨_, _, fresh, _⟩ | ⟨_, _, runs, ran⟩
  · simp at fresh
  · obtain ⟨state, start, moved, rest⟩ := onRunning_ok ran
    obtain ⟨settled, present, running, rest⟩ := rest
    obtain ⟨clocked, stepped, settling, made⟩ := rest
    obtain rfl := Option.some.inj present
    have entered : inv (inputCtx hooks program (some before) input).program
        { before with journal := [], intents := [], transitions := ∅, offerRounds := ∅, outboxes := ∅, draft := {}, writes := [], completionBase := before.nextOrder } := by
      rw [inputCtx_program]
      exact holds
    have started := advanceClock_keeps phases.toBodyPhases entered clocked
    have between := advanceClock_between (reset_between committed) clocked
    have keys : ∀ occurrence ∈ start.occurrences, occurrence.id.scope = occurrence.scope := by
      rcases advanceClock_ok clocked with rfl | ⟨_, rfl⟩ <;> exact committed.keyed
    have first := reset_inputStart committed rested clocked
    have seeded := rested_seeded (before := before) framing.offers (inputCtx_program (hooks := hooks) (before := some before) (input := input))
      (tagged_of_covers (framing.formed _ _ (based _ _ holds)).parkedIndexed) committed.keyed running rested clocked
    rw [settleFrom_settle contract phases facts pipeline framing based started between (reset_unqueued committed clocked)
      seeded (fun _ keeps keepPhases kept _ transitioned => transition_keeps keeps keepPhases runs kept first transitioned)
      stepped] at settling
    have tracked := first_tracked contract phases facts pipeline framing based started between
      (reset_unqueued committed clocked).2.2
      (fun _ keeps keepPhases kept _ transitioned => transition_keeps keeps keepPhases runs kept first transitioned) stepped settling
    have held := input_carries contract phases facts pipeline framing based runs started between first stepped settling
    have done := input_carries (relative.contract start) (relative.phases start) facts (relative.pipeline start) framing
      (auxBased start) runs (entry _ _ started keys) between first stepped settling
    have quiet := settle_quiet settling (first_journalled contract phases facts pipeline framing based started between
      (fun _ keeps keepPhases kept _ transitioned => transition_keeps keeps keepPhases runs kept first transitioned) stepped settling)
    rw [inputCtx_program] at held done made
    exact ⟨start, settled, ⟨held.1, done.1, settle_unbatched queued (microStep_unbatched queued stepped) settling, tracked,
      held.2.seeded, _, inputCtx_program, quiet⟩, made⟩

/-- `Step.step` on a running instance keeps `inv` of the program it runs for hooks that keep their contract, and leaves
a committed, rested state, when the input's start of a committed, rested before-state keeps `inv`. An invariant
relative to the before-state may hold there though not of the before-state itself. -/
theorem running_keeps {aux : State → Program → State → Prop} (contract : HookContract hooks hookWrites inv) (phases : Phases inv)
    (facts : StateFacts) (pipeline : PipelineKeeps hooks inv) (relative : StartKeeps hooks hookWrites aux)
    (framing : Framing hooks hookWrites base) (based : ∀ program s, inv program s → base program s)
    (auxBased : ∀ start program s, aux start program s → base program s)
    (entry : ∀ program s, inv program s → (∀ occurrence ∈ s.occurrences, occurrence.id.scope = occurrence.scope) →
      aux s program s)
    (counted : ∀ start program s, aux start program s → Laws.State.CountersFrom start s)
    (keyed : ∀ start program s, aux start program s → Unbatched s →
      ∀ occurrence ∈ s.occurrences, occurrence.id.scope = occurrence.scope)
    (queued : ∀ (state : State) unit grouped, Unbatched (state.queueBatch unit grouped)) {program : Program} {before : State}
    {input : Input} {after : State} (committed : Laws.State.Committed before) (rested : Rested hooks program before)
    (holds : inv program { before with journal := [], intents := [], transitions := ∅, offerRounds := ∅, outboxes := ∅, draft := {}, writes := [], completionBase := before.nextOrder })
    (ran : step hooks program (some before) input = .ok after) :
    inv program after ∧ Laws.State.Committed after ∧ Rested hooks program after := by
  obtain ⟨start, settled, ⟨kept, related, unbatched, tracked, issuer, _, same, quiet⟩, made⟩ := running_relative contract
    phases.toClosurePhases pipeline relative facts framing based auxBased entry queued committed rested holds ran
  exact ⟨phases.runOrder _ _ _ settled.2 kept (counted _ _ _ related) unbatched (keyed _ _ _ related unbatched) _ made,
    orderJournal_committed made (framing.formed _ _ (based _ _ kept)) (counted _ _ _ related) unbatched
      (keyed _ _ _ related unbatched) tracked issuer, orderJournal_rested framing.offers same (framing.formed _ _ (based _ _ kept)) (counted _ _ _ related)
        unbatched (keyed _ _ _ related unbatched) quiet made⟩

/-- A start's first micro-step begins its chosen start event in the process root (`StartRan`), a body every hook
contract and body phases keep, from the fresh instance. -/
theorem start_body (facts : StateFacts) {program : Program} {payload : StartInput} {after : State}
    (ran : StartRan hooks program payload after) :
    ∃ (start moved : State) (settled : State × RunLog), advanceClock payload.atMs
        ((State.initial payload.instanceId (startVariables program payload) payload.businessKey).queueBatch
          (.ofRoot .seed)) = .ok start ∧
      ∃ (element : Option ElementId) (body : State → Outcome),
      (∀ {pick : Pick} (keep : Program → State → Prop), HookContract hooks hookWrites keep → BodyPhases keep pick →
        keep (inputCtx hooks program none (.start payload)).program { start with issuing := .ofRoot .input, issueNext := 0 } →
        ∀ next, body { start with issuing := .ofRoot .input, issueNext := 0 } = .ok next →
          keep (inputCtx hooks program none (.start payload)).program next) ∧
      microStep hooks (inputCtx hooks program none (.start payload)) (.ofRoot .input) (.input .start) element State.root body
        start = .ok moved ∧
      settleFrom hooks (inputCtx hooks program none (.start payload))
        (closureBound (inputCtx hooks program none (.start payload))) (closureWorkBound (inputCtx hooks program none (.start payload)))
        (.ofRoot .input) start moved = .ok settled ∧ orderJournal (inputCtx hooks program none (.start payload)).program.options.branchSchedule start (.ok settled) = .ok after := by
  obtain ⟨element, start, moved, rest⟩ := ran.ran
  obtain ⟨settled, clocked, stepped, rest⟩ := rest
  obtain ⟨settling, made, fired, rest⟩ := rest
  obtain ⟨admittedFired, picked⟩ := rest
  rw [admittedStartsFired_eq] at admittedFired
  have firedRoot : hooks.startsFired (inputCtx hooks program none (.start payload)) payload = .ok fired := by
    cases admitting : admitValues (inputCtx hooks program none (.start payload)).program.options.bounds
        (payload.variables.map (·.2)) <;> cases formed : startForm payload <;>
      simp_all [SeqRight.seqRight, Except.bind]
  refine ⟨start, moved, settled, clocked, some element, _, fun _ keeps keepPhases kept _ begun => ?_, stepped, settling, made⟩
  exact beginRoot_keeps keeps keepPhases facts kept begun

/-- A start settles with no running batch in a state that keeps `inv` and `aux start` of the state `start` its closure
began from, which the commit orders against, when every state that keeps `inv` keeps `aux` relative to itself, from the
fresh instance, when it keeps `inv`, is `Between`
micro-steps and holds every occurrence under its own scope occurrence's key. -/
theorem start_relative {aux : State → Program → State → Prop} (contract : HookContract hooks hookWrites inv)
    (phases : ClosurePhases inv) (pipeline : PipelineKeeps hooks inv) (relative : StartKeeps hooks hookWrites aux)
    (facts : StateFacts) (framing : Framing hooks hookWrites base) (based : ∀ program s, inv program s → base program s)
    (auxBased : ∀ start program s, aux start program s → base program s)
    (entry : ∀ program s, inv program s → (∀ occurrence ∈ s.occurrences, occurrence.id.scope = occurrence.scope) →
      aux s program s)
    (queued : ∀ (state : State) unit grouped, Unbatched (state.queueBatch unit grouped)) {program : Program}
    (initial : ∀ instanceId variables businessKey,
      inv program ((State.initial instanceId variables businessKey).queueBatch (.ofRoot .seed)))
    (fresh : ∀ instanceId variables businessKey,
      Between ((State.initial instanceId variables businessKey).queueBatch (.ofRoot .seed)) ∧
        ∀ occurrence ∈ ((State.initial instanceId variables businessKey).queueBatch
          (.ofRoot .seed)).occurrences, occurrence.id.scope = occurrence.scope)
    {input : Input} {after : State} (ran : step hooks program none input = .ok after) :
    ∃ (start : State) (settled : State × RunLog), (inv program settled.1 ∧ aux start program settled.1 ∧
      Unbatched settled.1 ∧ Laws.State.IdleTracked settled.1 ∧ settled.1.issuing = .ofRoot .seed ∧
        EndsQuiet hooks program settled) ∧
        orderJournal program.options.branchSchedule start (.ok settled) = .ok after := by
  rcases step_ok ran with ⟨payload, rfl, _, ran⟩ | ⟨_, _, _, ran⟩
  · obtain ⟨start, moved, settled, rest⟩ := start_body facts ran
    obtain ⟨clocked, _, _, rest⟩ := rest
    obtain ⟨byBody, stepped, settling, made⟩ := rest
    have queuedHolds : inv (inputCtx hooks program none (.start payload)).program
        ((State.initial payload.instanceId (startVariables program payload) payload.businessKey).queueBatch (.ofRoot .seed)) := by
      rw [inputCtx_program]
      exact initial _ _ _
    have started := advanceClock_keeps phases.toBodyPhases queuedHolds clocked
    have between := advanceClock_between (fresh _ _ _).1 clocked
    have keys : ∀ occurrence ∈ start.occurrences, occurrence.id.scope = occurrence.scope := by
      rcases advanceClock_ok clocked with rfl | ⟨_, rfl⟩ <;> exact (fresh _ _ _).2
    rw [settleFrom_settle contract phases facts pipeline framing based started between (initial_unqueued clocked)
      (initial_seeded clocked) byBody stepped] at settling
    have tracked := first_tracked contract phases facts pipeline framing based started between
      (initial_unqueued clocked).2.2 byBody stepped settling
    have movedHolds := microStep_carries contract phases pipeline framing based started between byBody stepped
    have held := settle_carries contract phases facts pipeline framing based _ _ _ _ _ _ movedHolds.1 movedHolds.2 settling
    have movedAux := microStep_carries (relative.contract start) (relative.phases start) (relative.pipeline start)
      framing (auxBased start) (entry _ _ started keys) between byBody stepped
    have done := settle_carries (relative.contract start) (relative.phases start) facts (relative.pipeline start) framing
      (auxBased start) _ _ _ _ _ _ movedAux.1 movedAux.2 settling
    have quiet := settle_quiet settling
      (first_journalled contract phases facts pipeline framing based started between byBody stepped settling)
    rw [inputCtx_program] at held done made
    exact ⟨start, settled, ⟨held.1, done.1, settle_unbatched queued (microStep_unbatched queued stepped) settling, tracked,
      held.2.seeded, _, inputCtx_program, quiet⟩, made⟩
  · obtain ⟨_, _, rest⟩ := onRunning_ok ran
    obtain ⟨_, _, present, _⟩ := rest
    simp at present

/-- `Step.step` keeps `inv` of the program it runs for hooks that keep their contract and leaves a committed state, from
a committed before-state that keeps it, or, for a start, when a fresh instance with its root's Event Sub-Process starts
queued for arming keeps it; the input's start of a committed state keeps it (`reset`). -/
theorem step_keeps {aux : State → Program → State → Prop} (contract : HookContract hooks hookWrites inv) (phases : Phases inv)
    (facts : StateFacts) (pipeline : PipelineKeeps hooks inv) (relative : StartKeeps hooks hookWrites aux)
    (framing : Framing hooks hookWrites base) (based : ∀ program s, inv program s → base program s)
    (auxBased : ∀ start program s, aux start program s → base program s)
    (entry : ∀ program s, inv program s → (∀ occurrence ∈ s.occurrences, occurrence.id.scope = occurrence.scope) →
      aux s program s)
    (counted : ∀ start program s, aux start program s → Laws.State.CountersFrom start s)
    (keyed : ∀ start program s, aux start program s → Unbatched s →
      ∀ occurrence ∈ s.occurrences, occurrence.id.scope = occurrence.scope)
    (queued : ∀ (state : State) unit grouped, Unbatched (state.queueBatch unit grouped))
    (reset : ∀ program state, inv program state → Laws.State.Committed state →
      inv program { state with journal := [], intents := [], transitions := ∅, offerRounds := ∅, outboxes := ∅, draft := {}, writes := [], completionBase := state.nextOrder })
    {program : Program}
    (initial : ∀ instanceId variables businessKey,
      inv program (State.initial instanceId variables businessKey))
    (fresh : ∀ instanceId variables businessKey,
      Between ((State.initial instanceId variables businessKey).queueBatch (.ofRoot .seed)) ∧
        ∀ occurrence ∈ ((State.initial instanceId variables businessKey).queueBatch
          (.ofRoot .seed)).occurrences, occurrence.id.scope = occurrence.scope)
    {before : Option State} {input : Input} {after : State}
    (held : ∀ state, before = some state → inv program state ∧ Laws.State.Committed state ∧ Rested hooks program state)
    (ran : step hooks program before input = .ok after) :
    inv program after ∧ Laws.State.Committed after ∧ Rested hooks program after := by
  cases before with
  | some state =>
    exact running_keeps contract phases facts pipeline relative framing based auxBased entry counted keyed queued
      (held state rfl).2.1 (held state rfl).2.2 (reset _ _ (held state rfl).1 (held state rfl).2.1) ran
  | none =>
    obtain ⟨start, settled, ⟨kept, related, unbatched, tracked, issuer, _, same, quiet⟩, made⟩ := start_relative contract
      phases.toClosurePhases pipeline relative facts framing based auxBased entry queued
      (fun _ _ _ => phases.queueBatch _ _ _ _ (groupsRoots_none _) (groupsQueued_initial _ _ _) (Laws.State.Journalled.seed _) (initial _ _ _)) fresh ran
    exact ⟨phases.runOrder _ _ _ settled.2 kept (counted _ _ _ related) unbatched (keyed _ _ _ related unbatched) _ made,
      orderJournal_committed made (framing.formed _ _ (based _ _ kept)) (counted _ _ _ related) unbatched
        (keyed _ _ _ related unbatched) tracked issuer, orderJournal_rested framing.offers same (framing.formed _ _ (based _ _ kept)) (counted _ _ _ related)
          unbatched (keyed _ _ _ related unbatched) quiet made⟩

end Walk

end Kernel.Laws.Step
