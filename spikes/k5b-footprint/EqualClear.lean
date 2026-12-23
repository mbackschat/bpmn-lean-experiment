module

public import EqualInside
import all Kernel.State
import all Kernel.State.Tree
import all Kernel.State.Map
import all Kernel.State.Busy
import all Kernel.State.Slots
import all Kernel.State.Removal
import all Kernel.State.MultiInstanceRun

/-! # Spike: what clearing writes, and that it is local -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal

open Kernel Kernel.Laws.State
open Kernel.State (atOrBelow below)

variable {le : Issue → Issue → Bool}

/-! ## The gathered indexes, entry by entry -/

theorem itemsDrop_other {κ : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ] {index : ItemIndex κ} {item : ItemKey} {named : Option κ} {k : κ}
    (apart : named ≠ some k) : (itemsDrop index item named)[k]? = index[k]? := by
  cases named with
  | none => rfl
  | some k' =>
    have : k' ≠ k := fun same => apart (same ▸ rfl)
    simp only [itemsDrop]
    split <;> simp [Std.ExtTreeMap.getElem?_erase, Std.ExtTreeMap.getElem?_insert, this]

theorem itemsDrop_congr {κ : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ] {index index' : ItemIndex κ} {item : ItemKey} {named : Option κ} {k : κ}
    (same : index'[k]? = index[k]?) : (itemsDrop index' item named)[k]? = (itemsDrop index item named)[k]? := by
  by_cases apart : named = some k
  · subst apart
    simp only [itemsDrop, Std.ExtTreeMap.getD_eq_getD_getElem?, same]
    split <;> simp
  · rw [itemsDrop_other apart, itemsDrop_other apart, same]

theorem ownersDrop_other {index : OwnerIndex} {scope : ScopeOccurrenceId} {named : Option OccurrenceId} {k : OccurrenceId}
    (apart : named ≠ some k) : (ownersDrop index scope named)[k]? = index[k]? := by
  cases named with
  | none => rfl
  | some k' =>
    have : k' ≠ k := fun same => apart (same ▸ rfl)
    simp only [ownersDrop]
    split <;> simp [Std.ExtTreeMap.getElem?_erase, Std.ExtTreeMap.getElem?_insert, this]

theorem ownersDrop_congr {index index' : OwnerIndex} {scope : ScopeOccurrenceId} {named : Option OccurrenceId} {k : OccurrenceId}
    (same : index'[k]? = index[k]?) : (ownersDrop index' scope named)[k]? = (ownersDrop index scope named)[k]? := by
  by_cases apart : named = some k
  · subst apart
    simp only [ownersDrop, Std.ExtTreeMap.getD_eq_getD_getElem?, same]
    split <;> simp
  · rw [ownersDrop_other apart, ownersDrop_other apart, same]

theorem clearRun_other {owner : ScopeOccurrenceId → Option OccurrenceId} {m : MultiInstanceMap} {x : ScopeOccurrenceId} {k : OccurrenceId}
    (apart : owner x ≠ some k) : (clearRun owner m x)[k]? = m[k]? := by
  unfold clearRun
  cases named : owner x with
  | none => rfl
  | some body =>
    have : body ≠ k := fun h => apart (named.trans (congrArg some h))
    dsimp only
    split <;> simp [Std.ExtTreeMap.getElem?_erase, this]

/-- Clearing scope occurrences none of which a run's body is leaves the run. -/
theorem clearRuns_outside {owner : ScopeOccurrenceId → Option OccurrenceId} {k : OccurrenceId} : ∀ (xs : List ScopeOccurrenceId) {m : MultiInstanceMap},
    (∀ v, m[k]? = some v → v.scope ∉ xs) → (xs.foldl (clearRun owner) m)[k]? = m[k]?
  | [], _, _ => rfl
  | x :: xs, m, apart => by
    have step : (clearRun owner m x)[k]? = m[k]? := by
      by_cases named : owner x = some k
      · unfold clearRun
        rw [named]
        dsimp only
        split
        · rename_i hit
          obtain ⟨v, found, same⟩ := (Option.any_eq_true _ _).mp hit
          exact absurd (eq_of_beq same ▸ List.mem_cons_self) (apart v found)
        · rfl
      · exact clearRun_other named
    exact (clearRuns_outside xs fun v found inside => apart v (step ▸ found) (.tail _ inside)).trans step

/-- Clearing scope occurrences ends a run or leaves it. -/
theorem clearRuns_shrinks {owner : ScopeOccurrenceId → Option OccurrenceId} {k : OccurrenceId} : ∀ (xs : List ScopeOccurrenceId) (m : MultiInstanceMap),
    (xs.foldl (clearRun owner) m)[k]? = none ∨ (xs.foldl (clearRun owner) m)[k]? = m[k]?
  | [], _ => .inr rfl
  | x :: xs, m => by
    have step : (clearRun owner m x)[k]? = none ∨ (clearRun owner m x)[k]? = m[k]? := by
      by_cases named : owner x = some k
      · unfold clearRun
        rw [named]
        dsimp only
        split
        · exact .inl (by simp)
        · exact .inr rfl
      · exact .inr (clearRun_other named)
    rcases clearRuns_shrinks xs (clearRun owner m x) with none_ | same
    · exact .inl none_
    · exact step.imp same.trans same.trans

theorem clearRuns_kept {owner : ScopeOccurrenceId → Option OccurrenceId} {k : OccurrenceId} (xs : List ScopeOccurrenceId) (m : MultiInstanceMap) :
    (clearRuns owner m xs)[k]? = none ∨ (clearRuns owner m xs)[k]? = m[k]? := by
  unfold clearRuns
  exact clearRuns_shrinks xs m

theorem clearRun_congr {owner : ScopeOccurrenceId → Option OccurrenceId} {m m' : MultiInstanceMap} {x : ScopeOccurrenceId} {k : OccurrenceId}
    (same : m'[k]? = m[k]?) : (clearRun owner m' x)[k]? = (clearRun owner m x)[k]? := by
  by_cases apart : owner x = some k
  · unfold clearRun
    rw [apart]
    dsimp only
    rw [same]
    split
    · simp
    · exact same
  · rw [clearRun_other apart, clearRun_other apart, same]

/-- A fold each of whose steps moves one entry, read at one entry. -/
theorem fold_entry {κ β α : Type} [Ord κ] [Std.TransOrd κ] {f : TreeMap κ β compare → α → TreeMap κ β compare} {k : κ} {touches : α → Prop}
    (congr : ∀ m m' a, m'[k]? = m[k]? → (f m' a)[k]? = (f m a)[k]?) (other : ∀ m a, ¬ touches a → (f m a)[k]? = m[k]?) :
    ∀ (xs : List α) (m m' : TreeMap κ β compare), (m'[k]? = m[k]? → (xs.foldl f m')[k]? = (xs.foldl f m)[k]?) ∧
      ((∀ a ∈ xs, ¬ touches a) → (xs.foldl f m)[k]? = m[k]?)
  | [], _, _ => ⟨id, fun _ => rfl⟩
  | a :: xs, m, m' => ⟨fun same => (fold_entry congr other xs _ _).1 (congr m m' a same), fun apart =>
      ((fold_entry congr other xs _ m).2 fun b inside => apart b (.tail _ inside)).trans (other m a (apart a (.head _)))⟩

/-! ## What it writes -/

/-- The cells clearing `base` writes at `s`: the entries that stand within it, the entries of the indexes that name one, the
scans one enters, and the reports. -/
inductive Clears (base : ScopeOccurrenceId) (s : State) : Cell → Prop where
  | running : Clears base s .running
  | idled : Clears base s (.idled s.issuing)
  | reported : Clears base s (.parkedBy s.issuing)
  | run {key : RunKey} {record} : atOrBelow base key.scope = true → s.slots.compensation.runMap[key]? = some record → Clears base s (.run key)
  | retained {issue : Issue} {record : Compensable} : below base.segments record.scope.segments = true → s.slots.compensation.retained[issue]? = some record →
      Clears base s (.retained issue)
  | scope {x : ScopeOccurrenceId} {entry} : below base.segments x.segments = true → s.scopeMap[x]? = some entry → Clears base s (.scope x)
  | scopeOrdinal {slot : ScopeSlot} {entry} : below base.segments slot.parent.segments = true → s.scopeMap[slot.parent]? = some entry → Clears base s (.scopeOrdinal slot)
  | occurrenceOrdinal {slot : ScopeSlot} {entry} : below base.segments slot.parent.segments = true → s.scopeMap[slot.parent]? = some entry → Clears base s (.occurrenceOrdinal slot)
  | binding {x : ScopeOccurrenceId} {entry} (name) : below base.segments x.segments = true → s.scopeMap[x]? = some entry → Clears base s (.binding x name)
  | bound {x : ScopeOccurrenceId} {entry} : below base.segments x.segments = true → s.scopeMap[x]? = some entry → Clears base s (.bound x)
  | calls {x : ScopeOccurrenceId} {entry} : below base.segments x.segments = true → s.scopeMap[x]? = some entry → Clears base s (.calls x)
  | owners {x : ScopeOccurrenceId} {entry : ScopeOccurrence} {owner} : below base.segments x.segments = true → s.scopeMap[x]? = some entry → entry.occurrence = some owner → Clears base s (.owners owner)
  | left {x : ScopeOccurrenceId} {entry : ScopeOccurrence} {name} : below base.segments x.segments = true → s.scopeMap[x]? = some entry → entry.calledInstance = some name → Clears base s (.left name)
  | body {owner : OccurrenceId} {run : MultiInstanceRecord} : atOrBelow base run.scope = true → s.slots.multiInstanceMap[owner]? = some run → Clears base s (.body owner)
  | seat {owner : OccurrenceId} {run : MultiInstanceRecord} {x : ScopeOccurrenceId} {index} : atOrBelow base run.scope = true → s.slots.multiInstanceMap[owner]? = some run →
      (run.asRun owner).activeIndex x = some index → Clears base s (.seat owner x)
  | record {id : OccurrenceId} {occurrence} : atOrBelow base id.scope = true → s.occurrenceMap[id]? = some occurrence → Clears base s (.record id)
  | itemOrdinal {id : OccurrenceId} {occurrence} : atOrBelow base id.scope = true → s.occurrenceMap[id]? = some occurrence → Clears base s (.itemOrdinal id)
  | ref {id : OccurrenceId} {occurrence} : atOrBelow base id.scope = true → s.occurrenceMap[id]? = some occurrence → Clears base s (.ref (key s occurrence))
  | item {key : ItemKey} {item} : atOrBelow base key.occurrence.scope = true → s.openItems[key]? = some item → Clears base s (.item key)
  | itemsWhere {key : ItemKey} {item} {p} : atOrBelow base key.occurrence.scope = true → s.openItems[key]? = some item → p item = true → Clears base s (.itemsWhere p)
  | attached {key : ItemKey} {item : OpenItem} {host} : atOrBelow base key.occurrence.scope = true → s.openItems[key]? = some item → item.attachedTo = some host → Clears base s (.attached host)
  | token {unit} {token : Token} : atOrBelow base token.busyScope = true → s.queuedTokens[unit]? = some token → Clears base s (.token unit)
  | parked {id : OccurrenceId} {flow} : atOrBelow base id.scope = true → s.slots.parkedMap[id]? = some flow → Clears base s (.parked id)
  | held {id : OccurrenceId} {scope} : atOrBelow base id.scope = true → s.slots.heldMap[id]? = some scope → Clears base s (.held id)
  | heldWhere {id : OccurrenceId} {scope} {p} : atOrBelow base id.scope = true → s.slots.heldMap[id]? = some scope → p id scope = true → Clears base s (.heldWhere p)
  /-- A nested scope occurrence's interruption mark, which goes with it. -/
  | interrupted {x : ScopeOccurrenceId} {entry} : below base.segments x.segments = true → s.scopeMap[x]? = some entry → Clears base s (.interrupted x)
  /-- A removed occurrence's end-listener mark, which decides whether its cancellation is told and goes with it. -/
  | endRaised {id : OccurrenceId} {occurrence} : atOrBelow base id.scope = true → s.occurrenceMap[id]? = some occurrence → Clears base s (.endRaised id)
  /-- A run inside in the holder index at a context it holds, which loses it. -/
  | holder {context : ScopeOccurrenceId} {key : RunKey} : key ∈ s.slots.compensation.holders.getD context ∅ → atOrBelow base key.scope = true →
      Clears base s (.holder context key)

/-- What it reads besides: the scope occurrences at and above it, which name what it journals. -/
inductive ClearReads (base : ScopeOccurrenceId) (s : State) : Cell → Prop where
  | cleared {c} : Clears base s c → ¬ c.Scan → ClearReads base s c
  | above {x} : Above base x → ClearReads base s (.scope x)
  | instanceId : ClearReads base s .instanceId

/-- What a state a clearing runs in holds: its maps keyed, its token index coherent, and within `base` what `s` holds. -/
structure Clearable (base : ScopeOccurrenceId) (s t : State) : Prop where
  ready : RangeKeyed t
  tokens : TokensIndexed t
  records : RetainedIndexed t.slots.compensation
  standing : t.scopeMap[base]?.isSome = true
  same : SameInside base s t
  holders : HoldersIndexed t.slots.compensation

/-! ## It is local -/

theorem filter_same {κ ν : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ] {m m' : TreeMap κ ν compare} {p p' : κ → ν → Bool} {k : κ}
    (same : m'[k]? = m[k]?) (picks : ∀ v, m[k]? = some v → p' k v = p k v) : (m'.filter p')[k]? = (m.filter p)[k]? := by
  rw [Std.ExtTreeMap.getElem?_filter', Std.ExtTreeMap.getElem?_filter', same]
  cases found : m[k]? with
  | none => rfl
  | some v => simp [Option.filter, picks v found]

theorem filter_kept {κ ν : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ] {m : TreeMap κ ν compare} {p : κ → ν → Bool} {k : κ}
    (picks : ∀ v, m[k]? = some v → p k v = true) : (m.filter p)[k]? = m[k]? := by
  rw [Std.ExtTreeMap.getElem?_filter']
  cases found : m[k]? with
  | none => rfl
  | some v => simp [Option.filter, picks v found]

theorem subtree_has {s : State} {base x : ScopeOccurrenceId} :
    ((s.subtree le base).filter (· != base)).contains x = true ↔ below base.segments x.segments = true ∧ (s.scopeMap[x]?).isSome = true := by
  rw [contains_filter_ne, Bool.and_eq_true, List.contains_iff_mem, mem_subtree, mem_nestedKeys, bne_iff_ne]
  constructor
  · rintro ⟨apart, same | ⟨stands, inside⟩⟩
    · exact absurd same apart
    · exact ⟨inside, stands⟩
  · rintro ⟨inside, stands⟩
    refine ⟨fun same => ?_, .inr ⟨stands, inside⟩⟩
    subst same
    exact absurd ((RangeScopes.below_iff _ _).mp inside).2 (Nat.lt_irrefl _)

theorem mem_rangeValues {κ ν : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ] {m : TreeMap κ ν compare} {anchor : κ} {p : κ → Bool}
    (interval : Range.Interval anchor p) {v : ν} (inside : v ∈ rangeValues m anchor p) : ∃ k, p k = true ∧ m[k]? = some v := by
  rw [Range.rangeValues_eq_filter _ interval] at inside
  obtain ⟨e, found, rfl⟩ := List.mem_map.mp inside
  obtain ⟨listed, picked⟩ := List.mem_filter.mp found
  exact ⟨e.1, picked, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp listed⟩

/-- A frame agrees where its bindings and its presence do. -/
theorem frame_seen {s s' : State} {x : ScopeOccurrenceId} (bindings : ∀ name, (Cell.binding x name).Agree s s')
    (bound : (Cell.bound x).Agree s s') : s'.variables.getD x ∅ = s.variables.getD x ∅ := by
  simp only [Cell.Agree] at bindings bound
  simp only [Std.ExtTreeMap.getD_eq_getD_getElem?]
  cases found : s.variables[x]? with
  | none =>
    cases found' : s'.variables[x]? with
    | none => rfl
    | some _ => rw [found, found'] at bound; cases bound
  | some frame =>
    cases found' : s'.variables[x]? with
    | none => rw [found, found'] at bound; cases bound
    | some frame' =>
      exact Std.ExtTreeMap.ext_getElem? fun name => by simpa [found, found'] using bindings name

theorem framesOf_congr {s s' : State} {ids : List ScopeOccurrenceId} (scopes : ∀ x ∈ ids, s'.scopeMap[x]? = s.scopeMap[x]?)
    (frames : ∀ x ∈ ids, s'.variables.getD x ∅ = s.variables.getD x ∅) : s'.framesOf ids = s.framesOf ids := by
  unfold State.framesOf
  induction ids with
  | nil => rfl
  | cons x rest ih =>
    have tail := ih (fun y inside => scopes y (.tail _ inside)) (fun y inside => frames y (.tail _ inside))
    rw [List.filterMap_cons, List.filterMap_cons, tail]
    simp only [State.scopeOf?, scopes x (.head _), frames x (.head _)]

/-- Dropping the runs in `inside` drops them from each context's holder bucket. -/
theorem dropScopes_holders {c : Compensations} (indexed : HoldersIndexed c) (inside : List ScopeOccurrenceId) (context : ScopeOccurrenceId) :
    (c.dropScopes inside).holders.getD context ∅ = (c.holders.getD context ∅).filter fun key _ => !inside.contains key.scope := by
  apply Std.ExtTreeMap.ext_mem_unit
  intro key
  rw [dropScopes_indexed indexed inside context key, Std.ExtTreeMap.mem_filter, dropScopes_getElem?]
  constructor
  · rintro ⟨record, found, member⟩
    split at found
    · cases found
    · exact ⟨(indexed context key).mpr ⟨record, found, member⟩, by simp_all [Std.ExtTreeMap.getKey_eq]⟩
  · rintro ⟨member, picked⟩
    obtain ⟨record, found, held⟩ := (indexed context key).mp member
    refine ⟨record, ?_, held⟩
    have out : inside.contains key.scope = false := by simpa [Std.ExtTreeMap.getKey_eq] using picked
    simp only [out, Bool.false_eq_true, ite_false, found]

/-- The journal facts clearing adds. -/
theorem clearInside_draft (s : State) (base : ScopeOccurrenceId) (keep : List OccurrenceId) :
    (s.clearInside le base keep).draft = { s.draft with
      ended := s.draft.ended ++ ((s.clearedOccurrences le base keep).filter (·.begun)).map fun occurrence => (key s occurrence, Terminal.cancelled)
      cancelled := s.draft.cancelled ++ ((s.clearedOccurrences le base keep).filter (·.begun)).filter
        fun occurrence => !s.endRaised.contains occurrence.id
      frames := s.draft.frames ++ s.framesOf ((s.subtree le base).filter (· != base)) } := by
  simp only [State.clearInside, State.recordCancelled, keyOf_eq]

theorem idleReport_members {reports reports' : IdleReports} {issuer : UnitKey} {scopes scopes' : List ScopeOccurrenceId}
    (same : reports'[issuer]? = reports[issuer]?) (members : ∀ x, x ∈ scopes' ↔ x ∈ scopes) :
    (idleReport reports' issuer scopes')[issuer]? = (idleReport reports issuer scopes)[issuer]? := by
  have kept : ∀ x, x ∈ scopes'.filter (· != ScopeOccurrenceId.ofSegments []) ↔ x ∈ scopes.filter (· != ScopeOccurrenceId.ofSegments []) := fun x => by
    simp only [List.mem_filter, members x]
  simp only [idleReport_def, idleInsert]
  generalize scopes'.filter (· != ScopeOccurrenceId.ofSegments []) = b at kept ⊢
  generalize scopes.filter (· != ScopeOccurrenceId.ofSegments []) = a at kept ⊢
  have put : ∀ (xs : List ScopeOccurrenceId) (set : TreeMap ScopeOccurrenceId Unit compare) (x : ScopeOccurrenceId),
      x ∈ xs.foldl (fun set scope => set.insert scope ()) set ↔ x ∈ xs ∨ x ∈ set := by
    intro xs
    induction xs with
    | nil => simp
    | cons y ys ih => intro set x; rw [List.foldl_cons, ih, Std.ExtTreeMap.mem_insert, List.mem_cons]; simp only [Std.LawfulEqCmp.compare_eq_iff_eq, eq_comm (a := y), or_left_comm, or_assoc]
  have empty : b.isEmpty = a.isEmpty := by
    cases a with
    | nil => cases b with
      | nil => rfl
      | cons y ys => exact absurd ((kept y).mp (.head _)) (by simp)
    | cons x xs => cases b with
      | nil => exact absurd ((kept x).mpr (.head _)) (by simp)
      | cons => rfl
  have sets : b.foldl (fun set scope => set.insert scope ()) (reports'.getD issuer ∅) = a.foldl (fun set scope => set.insert scope ()) (reports.getD issuer ∅) :=
    Std.ExtTreeMap.ext_mem_unit fun x => by rw [put, put, kept, Std.ExtTreeMap.getD_eq_getD_getElem?, Std.ExtTreeMap.getD_eq_getD_getElem?, same]
  rw [empty, sets]
  split
  · exact same
  · simp

theorem cut_cell {κ ν : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ] {m m' : TreeMap κ ν compare} {p p' : κ → ν → Bool} {k : κ} {W : Prop}
    (picks : ∀ v, p' k v = p k v) (reach : ∀ v, m[k]? = some v ∨ m'[k]? = some v → p k v = false → W) (agreed : W → m'[k]? = m[k]?) :
    (W ∧ (m'.filter p')[k]? = (m.filter p)[k]?) ∨ ((m.filter p)[k]? = m[k]? ∧ (m'.filter p')[k]? = m'[k]?) := by
  by_cases hit : ∃ v, (m[k]? = some v ∨ m'[k]? = some v) ∧ p k v = false
  · obtain ⟨v, found, cut⟩ := hit
    have w := reach v found cut
    exact .inl ⟨w, filter_same (agreed w) fun v _ => picks v⟩
  · have kept : ∀ v, m[k]? = some v ∨ m'[k]? = some v → p k v = true := fun v found => by
      cases picked : p k v with
      | true => rfl
      | false => exact absurd ⟨v, found, picked⟩ hit
    exact .inr ⟨filter_kept fun v found => kept v (.inl found), filter_kept fun v found => (picks v).trans (kept v (.inr found))⟩

theorem filter_comm {κ ν : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ] (m : TreeMap κ ν compare) (p q : κ → ν → Bool) :
    (m.filter p).filter q = (m.filter q).filter p := Std.ExtTreeMap.ext_getElem? fun k => by
  simp only [Std.ExtTreeMap.getElem?_filter']
  cases m[k]? with
  | none => rfl
  | some v => cases h : p k v <;> cases h' : q k v <;> simp [Option.filter, h, h']

theorem filter_whole {κ ν : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ] {m : TreeMap κ ν compare} {p q : κ → ν → Bool}
    (picks : ∀ k v, m[k]? = some v → q k v = true → p k v = true) : (m.filter p).filter q = m.filter q := Std.ExtTreeMap.ext_getElem? fun k => by
  simp only [Std.ExtTreeMap.getElem?_filter']
  cases found : m[k]? with
  | none => rfl
  | some v => cases h' : q k v <;> cases h : p k v <;> simp [Option.filter, h, h'] <;> exact absurd (picks k v found h') (by simp [h])

theorem foldl_same {α β : Type} {f g : β → α → β} : ∀ {xs : List α} {b : β}, (∀ a ∈ xs, ∀ b, f b a = g b a) → xs.foldl f b = xs.foldl g b
  | [], _, _ => rfl
  | a :: xs, b, same => by rw [List.foldl_cons, List.foldl_cons, same a (.head _)]; exact foldl_same fun x inside => same x (.tail _ inside)

section Local

variable {base : ScopeOccurrenceId} {s s' : State} {keep : List OccurrenceId}

theorem scopesBelow_found {entry : ScopeOccurrence} (inside : entry ∈ s.scopesBelow base) :
    ∃ x : ScopeOccurrenceId, below base.segments x.segments = true ∧ s.scopeMap[x]? = some entry := by
  rw [scopesBelow_def] at inside; exact mem_rangeValues (RangeScopes.below_interval base) inside

theorem clearedItems_found (ready : RangeKeyed s) {item : OpenItem} (inside : item ∈ s.clearedItems base keep) :
    atOrBelow base item.id.occurrence.scope = true ∧ s.openItems[item.id]? = some item := by
  rw [clearedItems_def, List.mem_filter, itemsWithin_def] at inside
  obtain ⟨key, within, found⟩ := mem_rangeValues (itemWithin_interval base) inside.1
  obtain rfl := ready.items key item found
  exact ⟨within, found⟩

theorem clearedOccurrences_found (ready : RangeKeyed s) {occurrence : Occurrence} (inside : occurrence ∈ s.clearedOccurrences le base keep) :
    atOrBelow base occurrence.id.scope = true ∧ s.occurrenceMap[occurrence.id]? = some occurrence := by
  obtain ⟨stands, within, _⟩ := (mem_clearedOccurrences_iff ready base keep occurrence).mp inside
  exact ⟨ready.occurrenceScopes occurrence stands ▸ subtree_atOrBelow within, by simpa [State.occurrence?] using occurrence?_of_mem ready.occurrences stands⟩

theorem key_within {occurrence : Occurrence} (within : atOrBelow base occurrence.scope = true) (same : SameInside base s s')
    (agree : ∀ c, ClearReads base s c → c.Agree s s') : key s' occurrence = key s occurrence := by
  have place := instanceOf_seen (base := occurrence.scope) (s := s) (s' := s') (fun c seen => by
    cases seen with
    | @scope x above =>
      rcases List.suffix_or_suffix_of_suffix above (atOrBelow_suffix.mp within) with upper | inner
      · exact agree _ (.above upper)
      · exact same.scopes x (atOrBelow_suffix.mpr inner)) (agree _ .instanceId)
  simp only [key, place]

/-- **Clearing a scope occurrence is local**: it reads what stands within it, what names that, and its own reports. -/
theorem clear_local (at_ : Clearable base s s) :
    LocalAt (Clearable base s) (fun t => .ok (t.clearInside le base keep, ())) ⟨ClearReads base s, Clears base s⟩ s := by
  refine LocalAt.step (w := fun t : State => (t.clearInside le base keep, ())) (fun _ cleared keyed => .cleared cleared keyed) fun s' at' agree => ⟨rfl, fun c => ?_⟩
  have same := at'.same
  have run := agree _ (.cleared .running (fun h => h))
  simp only [Cell.Agree, runningOf, Prod.mk.injEq] at run
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := run
  have keys : ∀ o ∈ s.clearedOccurrences le base keep, key s' o = key s o := fun o inside => by
    obtain ⟨stands, within, _⟩ := (mem_clearedOccurrences_iff at_.ready base keep o).mp inside
    exact key_within (subtree_atOrBelow within) same agree
  have nested' : ∀ x, ((s.subtree le base).filter (· != base)).contains x = true →
      ∃ entry, below base.segments x.segments = true ∧ s.scopeMap[x]? = some entry := fun x has => by
    obtain ⟨inside, stands⟩ := subtree_has.mp has
    obtain ⟨entry, found⟩ := Option.isSome_iff_exists.mp stands
    exact ⟨entry, inside, found⟩
  have drafts := clearInside_draft (le := le) s base keep
  have drafts' := clearInside_draft (le := le) s' base keep
  have frames' : s'.framesOf ((s'.subtree le base).filter (· != base)) = s.framesOf ((s.subtree le base).filter (· != base)) := by
    rw [same.subtree (le := le)]
    refine framesOf_congr (fun x inside => ?_) fun x inside => ?_
    · obtain ⟨entry, below_, _⟩ := nested' x (List.contains_iff_mem.mpr inside)
      exact same.scopes x (atOrBelow_below below_)
    · obtain ⟨entry, below_, stands⟩ := nested' x (List.contains_iff_mem.mpr inside)
      exact frame_seen (fun name => agree _ (.cleared (.binding name below_ stands) (fun h => h)))
        (agree _ (.cleared (.bound below_ stands) (fun h => h)))
  have marks : ∀ o ∈ (s.clearedOccurrences le base keep).filter (·.begun), s'.endRaised.contains o.id = s.endRaised.contains o.id :=
    fun o inside => by
      obtain ⟨within, stands⟩ := clearedOccurrences_found at_.ready (List.mem_filter.mp inside).1
      have := agree _ (.cleared (.endRaised within stands) (fun h => h))
      simp only [Cell.Agree] at this
      simp only [Std.ExtTreeMap.contains_eq_isSome_getElem?, this]
  rw [same.clearedOccurrences, r7, List.map_congr_left (g := fun occurrence => (key s occurrence, Terminal.cancelled)) (fun o inside => by
    rw [keys o (List.mem_filter.mp inside).1]), List.filter_congr (p := fun o : Occurrence => !s'.endRaised.contains o.id) (q := fun o : Occurrence => !s.endRaised.contains o.id)
      (fun o inside => by rw [marks o inside]), frames', ← drafts] at drafts'
  clear drafts
  obtain ⟨draft, made⟩ := clearInside_eq (le := le) s base keep
  obtain ⟨draft', made'⟩ := clearInside_eq (le := le) s' base keep
  dsimp only
  rw [made, made'] at drafts' ⊢
  dsimp only at drafts'
  subst drafts'
  clear made made'
  rw [same.subtree (le := le), same.clearedOccurrences (le := le), same.clearedItems, same.scopesBelow, same.parkedWithin, same.calledBelow]
  have nested : ∀ x, ((s.subtree le base).filter (· != base)).contains x = true →
      ∃ entry, below base.segments x.segments = true ∧ s.scopeMap[x]? = some entry := fun x has => by
    obtain ⟨inside, stands⟩ := subtree_has.mp has
    obtain ⟨entry, found⟩ := Option.isSome_iff_exists.mp stands
    exact ⟨entry, inside, found⟩
  have cutItem : ∀ key : ItemKey, (s.clearedItems base keep).any (·.id == key) = true →
      ∃ item, atOrBelow base key.occurrence.scope = true ∧ s.openItems[key]? = some item ∧ item ∈ s.clearedItems base keep := fun key has => by
    obtain ⟨item, inside, named⟩ := List.any_eq_true.mp has
    obtain rfl : item.id = key := by simpa using named
    exact ⟨item, (clearedItems_found at_.ready inside).1, (clearedItems_found at_.ready inside).2, inside⟩
  have cutRecord : ∀ id : OccurrenceId, (s.clearedOccurrences le base keep).any (·.id == id) = true →
      ∃ o, atOrBelow base id.scope = true ∧ s.occurrenceMap[id]? = some o := fun id has => by
    obtain ⟨o, inside, named⟩ := List.any_eq_true.mp has
    obtain rfl : o.id = id := by simpa using named
    exact ⟨o, clearedOccurrences_found at_.ready inside⟩
  cases c
  case running => exact .inl ⟨.running, fun _ => by simp [Cell.Agree, runningOf, r1, r2, r3, r4, r5, r6]⟩
  case scope x =>
    refine (cut_cell (W := Clears base s (.scope x)) (fun _ => rfl) (fun v found cut => ?_) fun w => agree _ (.cleared w (fun h => h))).imp (fun h => ⟨h.1, fun _ => h.2⟩) fun h => h
    have inside : below base.segments x.segments = true := by simpa using cut
    exact .scope inside (found.elim id fun h => (same.scopes x (atOrBelow_below inside)).symm.trans h)
  case record id =>
    refine (cut_cell (W := Clears base s (.record id)) (fun _ => rfl) (fun v found cut => ?_) fun w => agree _ (.cleared w (fun h => h))).imp (fun h => ⟨h.1, fun _ => h.2⟩) fun h => h
    obtain ⟨o, within, stands⟩ := cutRecord id (by simpa using cut)
    exact .record within stands
  case itemOrdinal id =>
    refine (cut_cell (W := Clears base s (.itemOrdinal id)) (fun _ => rfl) (fun v found cut => ?_) fun w => agree _ (.cleared w (fun h => h))).imp (fun h => ⟨h.1, fun _ => h.2⟩) fun h => h
    obtain ⟨o, within, stands⟩ := cutRecord id (by simpa using cut)
    exact .itemOrdinal within stands
  case item key =>
    refine (cut_cell (W := Clears base s (.item key)) (fun _ => rfl) (fun v found cut => ?_) fun w => agree _ (.cleared w (fun h => h))).imp (fun h => ⟨h.1, fun _ => h.2⟩) fun h => h
    obtain ⟨item, within, stands, _⟩ := cutItem key (by simpa using cut)
    exact .item within stands
  case scopeOrdinal slot =>
    refine (cut_cell (W := Clears base s (.scopeOrdinal slot)) (fun _ => rfl) (fun v found cut => ?_) fun w => agree _ (.cleared w (fun h => h))).imp (fun h => ⟨h.1, fun _ => h.2⟩) fun h => h
    obtain ⟨entry, inside, stands⟩ := nested slot.parent (by simpa using cut)
    exact .scopeOrdinal inside stands
  case occurrenceOrdinal slot =>
    refine (cut_cell (W := Clears base s (.occurrenceOrdinal slot)) (fun _ => rfl) (fun v found cut => ?_) fun w => agree _ (.cleared w (fun h => h))).imp (fun h => ⟨h.1, fun _ => h.2⟩) fun h => h
    obtain ⟨entry, inside, stands⟩ := nested slot.parent (by simpa using cut)
    exact .occurrenceOrdinal inside stands
  case calls x =>
    refine (cut_cell (W := Clears base s (.calls x)) (fun _ => rfl) (fun v found cut => ?_) fun w => agree _ (.cleared w (fun h => h))).imp (fun h => ⟨h.1, fun _ => h.2⟩) fun h => h
    obtain ⟨entry, inside, stands⟩ := nested x (by simpa using cut)
    exact .calls inside stands
  case parked id =>
    refine (cut_cell (W := Clears base s (.parked id)) (fun _ => rfl) (fun v found cut => ?_) fun w => agree _ (.cleared w (fun h => h))).imp (fun h => ⟨h.1, fun _ => h.2⟩) fun h => h
    have within : atOrBelow base id.scope = true := subtree_atOrBelow (s := s) (le := le) (by simpa using cut)
    exact .parked within (found.elim (fun h => h) fun h => (same.parked id within).symm.trans h)
  case held id =>
    refine (cut_cell (W := Clears base s (.held id)) (fun _ => rfl) (fun v found cut => ?_) fun w => agree _ (.cleared w (fun h => h))).imp (fun h => ⟨h.1, fun _ => h.2⟩) fun h => h
    have within : atOrBelow base id.scope = true := subtree_atOrBelow (s := s) (le := le) (by simpa using cut)
    exact .held within (found.elim (fun h => h) fun h => (same.held id within).symm.trans h)
  case token unit =>
    have erased := TokensIndexedBy.erase_taken at_.tokens (s.subtree le base)
    have erased' := TokensIndexedBy.erase_taken at'.tokens (s.subtree le base)
    simp only [Cell.Agree]
    rw [erased, erased']
    refine (cut_cell (W := Clears base s (.token unit)) (fun _ => rfl) (fun v found cut => ?_) fun w => agree _ (.cleared w (fun h => h))).imp (fun h => ⟨h.1, fun _ => h.2⟩) fun h => h
    have within : atOrBelow base v.busyScope = true := subtree_atOrBelow (s := s) (le := le) (by simpa using cut)
    exact .token within (found.elim (fun h => h) (same.tokens unit v within).mp)
  case holder context key =>
    simp only [Cell.Agree]
    have after : ∀ c : Compensations, HoldersIndexed c → ((c.dropScopes (s.subtree le base)).holders.getD context ∅).contains key =
        ((c.holders.getD context ∅).contains key && !(s.subtree le base).contains key.scope) := fun c indexed => by
      rw [dropScopes_holders indexed]
      cases member : (c.holders.getD context ∅).contains key with
      | false =>
        simp only [Bool.false_and]
        cases kept : ((c.holders.getD context ∅).filter fun key _ => !(s.subtree le base).contains key.scope).contains key with
        | false => rfl
        | true =>
          obtain ⟨h, _⟩ := Std.ExtTreeMap.mem_filter.mp (Std.ExtTreeMap.mem_iff_contains.mpr kept)
          rw [Std.ExtTreeMap.mem_iff_contains.mp h] at member; cases member
      | true =>
        simp only [Bool.true_and]
        cases kept : ((c.holders.getD context ∅).filter fun key _ => !(s.subtree le base).contains key.scope).contains key with
        | true =>
          obtain ⟨h, picked⟩ := Std.ExtTreeMap.mem_filter.mp (Std.ExtTreeMap.mem_iff_contains.mpr kept)
          simpa [Std.ExtTreeMap.getKey_eq] using picked.symm
        | false =>
          cases inside : (s.subtree le base).contains key.scope with
          | true => rfl
          | false =>
            have : key ∈ (c.holders.getD context ∅).filter fun key _ => !(s.subtree le base).contains key.scope :=
              Std.ExtTreeMap.mem_filter.mpr ⟨Std.ExtTreeMap.mem_iff_contains.mpr member, by
                simp only [Std.ExtTreeMap.getKey_eq, inside, Bool.not_false]⟩
            rw [Std.ExtTreeMap.mem_iff_contains.mp this] at kept; cases kept
    rw [after _ at_.holders, after _ at'.holders]
    cases inside : (s.subtree le base).contains key.scope with
    | false => exact .inr ⟨by simp, by simp⟩
    | true =>
      have within := subtree_atOrBelow (List.contains_iff_mem.mp inside)
      cases member : (s.slots.compensation.holders.getD context ∅).contains key with
      | true =>
        exact .inl ⟨.holder (Std.ExtTreeMap.mem_iff_contains.mpr member) within, fun _ => by simp⟩
      | false =>
        have member' : (s'.slots.compensation.holders.getD context ∅).contains key = false := by
          cases held : (s'.slots.compensation.holders.getD context ∅).contains key with
          | false => rfl
          | true =>
            obtain ⟨record, found, running⟩ := (at'.holders context key).mp (Std.ExtTreeMap.mem_iff_contains.mpr held)
            rw [same.runs key within] at found
            rw [Std.ExtTreeMap.mem_iff_contains.mp ((at_.holders context key).mpr ⟨record, found, running⟩)] at member
            cases member
        exact .inr ⟨by simp [member], by simp [member']⟩
  case interrupted x =>
    simp only [Cell.Agree, Std.ExtTreeMap.getElem?_filter']
    by_cases has : ((s.subtree le base).filter (· != base)).contains x = true
    · obtain ⟨entry, inside, stands⟩ := nested x has
      rw [has]
      exact .inl ⟨.interrupted inside stands, fun _ => by cases s.interrupted[x]? <;> cases s'.interrupted[x]? <;> rfl⟩
    · rw [Bool.not_eq_true] at has
      rw [has]
      exact .inr ⟨by cases s.interrupted[x]? <;> rfl, by cases s'.interrupted[x]? <;> rfl⟩
  case endRaised id =>
    refine (cut_cell (W := Clears base s (.endRaised id)) (fun _ => rfl) (fun v found cut => ?_) fun w => agree _ (.cleared w (fun h => h))).imp (fun h => ⟨h.1, fun _ => h.2⟩) fun h => h
    obtain ⟨o, within, stands⟩ := cutRecord id (by simpa using cut)
    exact .endRaised within stands
  case binding x name =>
    simp only [Cell.Agree, Std.ExtTreeMap.getElem?_filter']
    by_cases has : ((s.subtree le base).filter (· != base)).contains x = true
    · obtain ⟨entry, inside, stands⟩ := nested x has
      rw [has]
      exact .inl ⟨.binding name inside stands, fun _ => by cases s.variables[x]? <;> cases s'.variables[x]? <;> rfl⟩
    · rw [Bool.not_eq_true] at has
      rw [has]
      exact .inr ⟨by cases s.variables[x]? <;> rfl, by cases s'.variables[x]? <;> rfl⟩
  case bound x =>
    simp only [Cell.Agree, Std.ExtTreeMap.getElem?_filter']
    by_cases has : ((s.subtree le base).filter (· != base)).contains x = true
    · obtain ⟨entry, inside, stands⟩ := nested x has
      rw [has]
      exact .inl ⟨.bound inside stands, fun _ => by cases s.variables[x]? <;> cases s'.variables[x]? <;> rfl⟩
    · rw [Bool.not_eq_true] at has
      rw [has]
      exact .inr ⟨by cases s.variables[x]? <;> rfl, by cases s'.variables[x]? <;> rfl⟩
  case itemsWhere p =>
    simp only [Cell.Agree]
    by_cases hit : ∃ item ∈ s.clearedItems base keep, p item = true
    · obtain ⟨item, inside, picked⟩ := hit
      obtain ⟨within, stands⟩ := clearedItems_found at_.ready inside
      exact .inl ⟨.itemsWhere within stands picked, fun scan => by rw [filter_comm s'.openItems, filter_comm s.openItems, scan trivial]⟩
    · have kept : ∀ (t : State), SameInside base s t → ∀ (k : ItemKey) (v : OpenItem), t.openItems[k]? = some v → p v = true →
          (!(s.clearedItems base keep).any (·.id == k)) = true := fun t same k v found picked => by
        cases cut : (s.clearedItems base keep).any (·.id == k) with
        | false => rfl
        | true =>
          obtain ⟨item, within, stands, inside⟩ := cutItem k cut
          rw [same.items k within, stands] at found
          exact absurd ⟨item, inside, (Option.some.inj found) ▸ picked⟩ hit
      exact .inr ⟨filter_whole fun k v found picked => kept s (.refl _ _) k v found picked, filter_whole fun k v found picked => kept s' same k v found picked⟩
  case heldWhere p =>
    simp only [Cell.Agree]
    by_cases hit : ∃ (id : OccurrenceId) (v : HeldEntry), s.slots.heldMap[id]? = some v ∧ (s.subtree le base).contains id.scope = true ∧ p id v = true
    · obtain ⟨id, v, stands, inside, picked⟩ := hit
      exact .inl ⟨.heldWhere (subtree_atOrBelow (List.contains_iff_mem.mp inside)) stands picked, fun scan => by
        rw [filter_comm s'.slots.heldMap, filter_comm s.slots.heldMap, scan trivial]⟩
    · have kept : ∀ (t : State), SameInside base s t → ∀ (k : OccurrenceId) (v : HeldEntry), t.slots.heldMap[k]? = some v → p k v = true →
          (!(s.subtree le base).contains k.scope) = true := fun t same k v found picked => by
        cases cut : (s.subtree le base).contains k.scope with
        | false => rfl
        | true => exact absurd ⟨k, v, (same.held k (subtree_atOrBelow (List.contains_iff_mem.mp cut))).symm.trans found, cut, picked⟩ hit
      exact .inr ⟨filter_whole fun k v found picked => kept s (.refl _ _) k v found picked, filter_whole fun k v found picked => kept s' same k v found picked⟩
  case owners owner =>
    have entry_ := fold_entry (k := owner) (f := fun (index : OwnerIndex) (entry : ScopeOccurrence) => ownersDrop index entry.id entry.occurrence)
      (touches := fun entry => entry.occurrence = some owner) (fun _ _ _ same => ownersDrop_congr same) (fun _ _ apart => ownersDrop_other apart) (s.scopesBelow base)
    by_cases hit : ∃ entry ∈ s.scopesBelow base, entry.occurrence = some owner
    · obtain ⟨entry, inside, named⟩ := hit
      obtain ⟨x, within, stands⟩ := scopesBelow_found inside
      have w : Clears base s (.owners owner) := .owners within stands named
      exact .inl ⟨w, fun _ => (entry_ s.owners s'.owners).1 (agree _ (.cleared w (fun h => h)))⟩
    · have apart : ∀ entry ∈ s.scopesBelow base, ¬ entry.occurrence = some owner := fun entry inside named => hit ⟨entry, inside, named⟩
      exact .inr ⟨(entry_ s.owners s.owners).2 apart, (entry_ s'.owners s'.owners).2 apart⟩
  case attached host =>
    have entry_ := fold_entry (k := host) (f := fun (index : ItemIndex OccurrenceId) (item : OpenItem) => itemsDrop index item.id item.attachedTo)
      (touches := fun item => item.attachedTo = some host) (fun _ _ _ same => itemsDrop_congr same) (fun _ _ apart => itemsDrop_other apart) (s.clearedItems base keep)
    by_cases hit : ∃ item ∈ s.clearedItems base keep, item.attachedTo = some host
    · obtain ⟨item, inside, named⟩ := hit
      obtain ⟨within, stands⟩ := clearedItems_found at_.ready inside
      have w : Clears base s (.attached host) := .attached within stands named
      exact .inl ⟨w, fun _ => (entry_ s.attached s'.attached).1 (agree _ (.cleared w (fun h => h)))⟩
    · have apart : ∀ item ∈ s.clearedItems base keep, ¬ item.attachedTo = some host := fun item inside named => hit ⟨item, inside, named⟩
      exact .inr ⟨(entry_ s.attached s.attached).2 apart, (entry_ s'.attached s'.attached).2 apart⟩
  case ref ref =>
    have erases : ∀ (t : State), RangeKeyed t → SameInside base s t → (∀ o ∈ s.clearedOccurrences le base keep, key t o = key s o) → ∀ refs : RefIndex,
        (s.clearedOccurrences le base keep).foldl (fun refs occurrence => t.refsErase refs occurrence.id) refs =
          (s.clearedOccurrences le base keep).foldl (fun refs occurrence => refs.erase (key s occurrence)) refs := fun t _ same keys refs =>
      foldl_same fun o inside b => by
        obtain ⟨within, stands⟩ := clearedOccurrences_found at_.ready inside
        simp only [State.refsErase, (same.records o.id within).trans stands, keyOf_eq, keys o inside]
    simp only [Cell.Agree]
    rw [erases s at_.ready (.refl _ _) (fun _ _ => rfl), erases s' at'.ready same keys]
    have entry_ := fold_entry (k := ref) (f := fun (refs : RefIndex) (o : Occurrence) => refs.erase (key s o)) (touches := fun o => key s o = ref)
      (fun m m' o same => by simp only [Std.ExtTreeMap.getElem?_erase, same]) (fun m o apart => by simp [Std.ExtTreeMap.getElem?_erase, apart])
      (s.clearedOccurrences le base keep)
    by_cases hit : ∃ o ∈ s.clearedOccurrences le base keep, key s o = ref
    · obtain ⟨o, inside, rfl⟩ := hit
      obtain ⟨within, stands⟩ := clearedOccurrences_found at_.ready inside
      have w : Clears base s (.ref (key s o)) := .ref within stands
      exact .inl ⟨w, fun _ => (entry_ s.refs s'.refs).1 (agree _ (.cleared w (fun h => h)))⟩
    · have apart : ∀ o ∈ s.clearedOccurrences le base keep, ¬ key s o = ref := fun o inside named => hit ⟨o, inside, named⟩
      exact .inr ⟨(entry_ s.refs s.refs).2 apart, (entry_ s'.refs s'.refs).2 apart⟩
  case left name =>
    have entry_ := fold_entry (k := name) (f := fun (left : LeftInstances) (name : InstanceName) => left.insert name ()) (touches := fun a => a = name)
      (fun m m' a same => by simp only [Std.ExtTreeMap.getElem?_insert, same]) (fun m a apart => by simp [Std.ExtTreeMap.getElem?_insert, apart]) (s.calledBelow base)
    by_cases hit : name ∈ s.calledBelow base
    · obtain ⟨entry, inside, named⟩ := List.mem_filterMap.mp hit
      obtain ⟨x, within, stands⟩ := scopesBelow_found inside
      have w : Clears base s (.left name) := .left within stands named
      exact .inl ⟨w, fun _ => (entry_ s.leftInstances s'.leftInstances).1 (agree _ (.cleared w (fun h => h)))⟩
    · have apart : ∀ a ∈ s.calledBelow base, ¬ a = name := fun a inside named => hit (named ▸ inside)
      exact .inr ⟨(entry_ s.leftInstances s.leftInstances).2 apart, (entry_ s'.leftInstances s'.leftInstances).2 apart⟩
  case seat owner at_ =>
    have runs : (s.subtree le base).foldl (clearRun fun body => (s'.scopeOf? body).bind (·.occurrence)) s'.slots.multiInstanceMap =
        (s.subtree le base).foldl (clearRun fun body => (s.scopeOf? body).bind (·.occurrence)) s'.slots.multiInstanceMap :=
      foldl_same fun x inside b => by simp only [clearRun, State.scopeOf?, same.scopes x (subtree_atOrBelow inside)]
    simp only [Cell.Agree, seatIn, clearRuns]
    rw [runs]
    have entry_ := fold_entry (k := owner) (f := clearRun fun body => (s.scopeOf? body).bind (·.occurrence))
      (touches := fun x => (s.scopeOf? x).bind (·.occurrence) = some owner)
      (fun _ _ _ same => clearRun_congr same) (fun _ _ apart => clearRun_other apart) (s.subtree le base)
    by_cases hit : ∃ v, s.slots.multiInstanceMap[owner]? = some v ∧ atOrBelow base v.scope = true
    · obtain ⟨v, found, inside⟩ := hit
      have w : Clears base s (.body owner) := .body inside found
      cases seated : (v.asRun owner).activeIndex at_ with
      | some index => exact .inl ⟨.seat inside found seated, fun _ => by rw [(entry_ s.slots.multiInstanceMap s'.slots.multiInstanceMap).1 (agree _ (.cleared w (fun h => h)))]⟩
      | none =>
        have found' := (same.bodies _ _ inside).mpr found
        have empty : ∀ (own : ScopeOccurrenceId → Option OccurrenceId) (m : MultiInstanceMap), m[owner]? = some v →
            (((s.subtree le base).foldl (clearRun own) m)[owner]?).bind (fun run => (run.asRun owner).activeIndex at_) =
              (m[owner]?).bind fun run => (run.asRun owner).activeIndex at_ := fun own m holds => by
          rcases clearRuns_shrinks (owner := own) (k := owner) (s.subtree le base) m with none_ | kept
          · rw [none_, holds]; exact seated.symm
          · rw [kept]
        exact .inr ⟨empty _ _ found, empty _ _ found'⟩
    · exact .inr ⟨by rw [clearRuns_outside _ fun v found inside => hit ⟨v, found, subtree_atOrBelow inside⟩],
        by rw [clearRuns_outside _ fun v found inside => hit ⟨v, (same.bodies _ _ (subtree_atOrBelow inside)).mp found, subtree_atOrBelow inside⟩]⟩
  case body owner =>
    have runs : (s.subtree le base).foldl (clearRun fun body => (s'.scopeOf? body).bind (·.occurrence)) s'.slots.multiInstanceMap =
        (s.subtree le base).foldl (clearRun fun body => (s.scopeOf? body).bind (·.occurrence)) s'.slots.multiInstanceMap :=
      foldl_same fun x inside b => by simp only [clearRun, State.scopeOf?, same.scopes x (subtree_atOrBelow inside)]
    simp only [Cell.Agree, clearRuns]
    rw [runs]
    have entry_ := fold_entry (k := owner) (f := clearRun fun body => (s.scopeOf? body).bind (·.occurrence))
      (touches := fun x => (s.scopeOf? x).bind (·.occurrence) = some owner)
      (fun _ _ _ same => clearRun_congr same) (fun _ _ apart => clearRun_other apart) (s.subtree le base)
    by_cases hit : ∃ v, s.slots.multiInstanceMap[owner]? = some v ∧ atOrBelow base v.scope = true
    · obtain ⟨v, found, inside⟩ := hit
      have w : Clears base s (.body owner) := .body inside found
      exact .inl ⟨w, fun _ => (entry_ s.slots.multiInstanceMap s'.slots.multiInstanceMap).1 (agree _ (.cleared w (fun h => h)))⟩
    · exact .inr ⟨clearRuns_outside _ fun v found inside => hit ⟨v, found, subtree_atOrBelow inside⟩,
        clearRuns_outside _ fun v found inside => hit ⟨v, (same.bodies _ _ (subtree_atOrBelow inside)).mp found, subtree_atOrBelow inside⟩⟩
  case run key =>
    simp only [Cell.Agree, dropScopes_runMap]
    refine (cut_cell (W := Clears base s (.run key)) (fun _ => rfl) (fun v found cut => ?_) fun w => agree _ (.cleared w (fun h => h))).imp (fun h => ⟨h.1, fun _ => h.2⟩) fun h => h
    have within : atOrBelow base key.scope = true := subtree_atOrBelow (s := s) (le := le) (by simpa using cut)
    exact .run within (found.elim (fun h => h) fun h => (same.runs key within).symm.trans h)
  case retained issue =>
    simp only [Cell.Agree, dropRetainedIn_retained at_.records, dropRetainedIn_retained at'.records]
    refine (cut_cell (W := Clears base s (.retained issue)) (fun _ => rfl) (fun v found cut => ?_) fun w => agree _ (.cleared w (fun h => h))).imp (fun h => ⟨h.1, fun _ => h.2⟩) fun h => h
    obtain ⟨_, inside, _⟩ := nested v.scope (by simpa using cut)
    exact .retained inside (found.elim (fun h => h) (same.retained issue v (atOrBelow_below inside)).mp)
  case parkedBy unit =>
    by_cases own : s.issuing = unit
    · subst own
      refine .inl ⟨.reported, fun _ => ?_⟩
      have report := agree _ (.cleared .reported (fun h => h))
      simp only [Cell.Agree] at report ⊢
      rw [r1]
      unfold parkedReport
      split
      · exact report
      · simp [Std.ExtTreeMap.getD_eq_getD_getElem?, report]
    · have other : ∀ (reports : ParkedReports) (arrivals : List Parked), (parkedReport reports s.issuing arrivals)[unit]? = reports[unit]? := fun reports arrivals => by
        unfold parkedReport
        split <;> simp [Std.ExtTreeMap.getElem?_insert, own]
      exact .inr ⟨other _ _, by simp only [Cell.Agree]; rw [r1]; exact other _ _⟩
  case idled unit =>
    by_cases own : s.issuing = unit
    · subst own
      refine .inl ⟨.idled, fun _ => ?_⟩
      simp only [Cell.Agree]
      rw [r1]
      refine idleReport_members (agree _ (.cleared .idled (fun h => h))) fun x => ?_
      have index : x ∈ s.subtree le base → s'.tokensIn.getD x ∅ = s.tokensIn.getD x ∅ := fun inside => Std.ExtTreeMap.ext_mem_unit fun u => by
        rw [at'.tokens x u, at_.tokens x u]
        constructor
        · rintro ⟨token, found, busy⟩
          exact ⟨token, (same.tokens u token (busy ▸ subtree_atOrBelow inside)).mp found, busy⟩
        · rintro ⟨token, found, busy⟩
          exact ⟨token, (same.tokens u token (busy ▸ subtree_atOrBelow inside)).mpr found, busy⟩
      have taken : x ∈ (tokensTake s'.tokensIn (s.subtree le base)).2.2 ↔ x ∈ (tokensTake s.tokensIn (s.subtree le base)).2.2 := by
        rw [← List.count_pos_iff, ← List.count_pos_iff, tokensTake_count, tokensTake_count]
        by_cases inside : x ∈ s.subtree le base
        · simp only [inside, ite_true, index inside]
        · simp only [inside, ite_false]
      simp only [List.mem_append, taken, r3, same.occurrencesWithin, same.heldWithin]
    · exact .inr ⟨idleReport_other _ _ own, by simp only [Cell.Agree]; rw [r1]; exact idleReport_other _ _ own⟩
  case touchedRun key => exact .inr ⟨by simp [Cell.Agree], by simp [Cell.Agree]⟩
  case touchedRecord issue => exact .inr ⟨by simp [Cell.Agree], by simp [Cell.Agree]⟩
  all_goals exact .inr ⟨rfl, rfl⟩

end Local

end Kernel.Proofs.Concurrency.Equal
