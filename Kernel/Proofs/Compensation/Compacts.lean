module

public import Kernel.Proofs.Compensation.Relation
public import Kernel.Laws.Step.CompactedKeys

/-! # Compensation's relation across compaction at commit (DC12)

Compensation's `Formed` across `Step.orderJournal`'s compaction (`Proofs.Frame.StepAlongside.runOrder`).

A commit renames every retained, pending and running record (its scope occurrence, key and completion position), every
run's scope occurrence and its running handlers' contexts, and keeps every trigger and record kind; it leaves nothing
queued, so every clause over queued compensations and raises holds of nothing. Two premises are the lane's, not the
commit's (`orderJournal_formed`): the relations before and after order renamed records alike (`blind`), and the
renaming keeps a run's handler contexts apart (`contexts`). Two runs of one trigger are an outer run and a group's nested
run, which stands in its context, and the renaming is injective only against a standing key
(`Laws.Step.renameScope_apart`); that a group's nested run stands is `WellFormed`'s (`Laws.State.GroupsStanding`).
-/

@[expose] public section

namespace Kernel.Proofs.Compensation

open Kernel Kernel.Step Kernel.Laws.State Kernel.Laws.Step
open Kernel.Laws.Compensation (ClaimsApart Ready claimed Filled)

/-- A list's members each with a permuted image give a permuted image of the whole list. -/
theorem flatMap_perm_of {α β : Type} {f g : α → List β} :
    ∀ {l : List α}, (∀ a ∈ l, (f a).Perm (g a)) → (l.flatMap f).Perm (l.flatMap g)
  | [], _ => .refl _
  | a :: rest, each => by
    rw [List.flatMap_cons, List.flatMap_cons]
    exact (each a List.mem_cons_self).append (flatMap_perm_of fun x inside => each x (List.mem_cons_of_mem _ inside))

theorem sublist_flatMap_of_mem {α β : Type} {f : α → List β} : ∀ {l : List α} {a : α}, a ∈ l → (f a).Sublist (l.flatMap f)
  | b :: l, a, member => by
    rw [List.flatMap_cons]
    rcases List.mem_cons.mp member with rfl | member
    · exact List.sublist_append_left _ _
    · exact (sublist_flatMap_of_mem member).trans (List.sublist_append_right _ _)

theorem mem_of_getElem? {κ ν : Type} [Ord κ] [Std.TransOrd κ] {m : TreeMap κ ν compare} {k : κ} {v : ν}
    (found : m[k]? = some v) : k ∈ m :=
  Std.ExtTreeMap.isSome_getElem?_iff_mem.mp (by rw [found]; rfl)

theorem getElem?_of_mem {κ ν : Type} [Ord κ] [Std.TransOrd κ] {m : TreeMap κ ν compare} {k : κ} (inside : k ∈ m) :
    ∃ v, m[k]? = some v :=
  Option.isSome_iff_exists.mp (Std.ExtTreeMap.isSome_getElem?_iff_mem.mpr inside)

/-- Mapping a list without duplicates by a function injective on its members leaves none. -/
theorem nodup_map_on {α β : Type} {f : α → β} {l : List α} (nodup : l.Nodup)
    (inj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) : (l.map f).Nodup :=
  List.pairwise_map.mpr (nodup.imp_of_mem fun aIn bIn differ same => differ (inj _ aIn _ bIn same))

/-- A map moved by keys renamed apart holds its values, each moved, up to order. -/
theorem values_rekey_perm {κ ν : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ] {key : κ → κ} {f : ν → ν}
    {m : TreeMap κ ν compare} (apart : ∀ a b, a ∈ m → b ∈ m → key a = key b → a = b) :
    (m.foldl (fun (acc : TreeMap κ ν compare) k v => acc.insert (key k) (f v)) ∅).values.Perm (m.values.map f) := by
  rw [← Keyed.moveAll_def (fun k v => (key k, f v)), Keyed.values_eq, Keyed.values_eq]
  refine ((Keyed.toList_moveAll_perm fun k v k' v' found found' same =>
    apart k k' (mem_of_getElem? found) (mem_of_getElem? found') same).map Prod.snd).trans (.of_eq ?_)
  simp [Keyed.values, List.map_map, Function.comp_def]

theorem completionsIn_perm {first second : List Compensable} (perm : first.Perm second) :
    (completionsIn first).Perm (completionsIn second) :=
  perm.flatMap_right _

section Renamed

variable {r : Issue → Issue}

/-- A record renamed by a renaming that keeps its kept records' positions apart holds its positions renamed. -/
theorem completionsOf_rename {record : Compensable}
    (apart : ∀ a b, a ∈ record.children → b ∈ record.children → r a = r b → a = b) :
    (completionsOf (renameCompensable r record)).Perm ((completionsOf record).map r) := by
  simp only [completionsOf, Laws.Compensation.heldCompletions, renameCompensable_eq, List.map_cons, renameRecords_eq]
  refine .cons _ (((values_rekey_perm (f := renameChild r) apart).map (·.completion)).trans (.of_eq ?_))
  simp [List.map_map, Function.comp_def, renameChild_eq]

theorem completionsIn_rename {records : List Compensable}
    (apart : ∀ record ∈ records, ∀ a b, a ∈ record.children → b ∈ record.children → r a = r b → a = b) :
    (completionsIn (records.map (renameCompensable r))).Perm ((completionsIn records).map r) := by
  simp only [completionsIn, List.flatMap_map, List.map_flatMap]
  exact flatMap_perm_of fun record inside => completionsOf_rename (apart record inside)

/-- A record renamed by a renaming that keeps its kept records' positions apart keeps a record in every group. -/
theorem filled_rename {record : Compensable}
    (apart : ∀ a b, a ∈ record.children → b ∈ record.children → r a = r b → a = b) (filled : Filled record) :
    Filled (renameCompensable r record) := by
  have values : ∀ child, child ∈ (renameCompensable r record).children.values ↔
      ∃ old ∈ record.children.values, renameChild r old = child := fun child => by
    rw [renameCompensable_eq, renameRecords_eq, (values_rekey_perm (f := renameChild r) apart).mem_iff, List.mem_map]
  refine ⟨fun group => ?_, fun child inside group => ?_⟩
  · obtain ⟨child, inside, direct⟩ := filled.1 (by rwa [renameCompensable_eq] at group)
    exact ⟨_, (values _).mpr ⟨child, inside, rfl⟩, by simp [renameChild_eq, direct]⟩
  · obtain ⟨old, member, rfl⟩ := (values child).mp inside
    obtain ⟨inner, kept, keyed⟩ := filled.2 old member (by rwa [renameChild_eq] at group)
    exact ⟨_, (values _).mpr ⟨inner, kept, rfl⟩, by simp [renameChild_eq, keyed]⟩

/-- A commit's renaming keeps whether a run ends as a group's nested run. -/
theorem endsGroup_rename (onEnd : RunEnd) : endsGroup (renameRunEnd r onEnd) = endsGroup onEnd := by
  cases onEnd <;> simp [endsGroup]

/-- A renamed run runs the contexts it ran, renamed, whichever of them the renaming would merge. -/
theorem renamedRun_runs {run : CompensationRun} {context : ScopeOccurrenceId} (active : context ∈ run.running.keys) :
    renameScope r context ∈ (renamedRun r run).running.keys := by
  have step : ∀ (entries : List (ScopeOccurrenceId × Compensable)) (held : TreeMap ScopeOccurrenceId Compensable compare),
      (renameScope r context ∈ held ∨ context ∈ entries.map (·.1)) →
      renameScope r context ∈ entries.foldl (fun held entry =>
        held.insert (renameScope r entry.1) (renameCompensable r entry.2)) held := by
    intro entries
    induction entries with
    | nil => exact fun _ which => which.elim id fun none => by cases none
    | cons entry rest ih =>
      intro held which
      refine ih _ ?_
      rcases which with old | inside
      · exact .inl (Std.ExtTreeMap.mem_insert.mpr (.inr old))
      · rcases List.mem_cons.mp inside with rfl | later
        · exact .inl Std.ExtTreeMap.mem_insert_self
        · exact .inr later
  rw [Std.ExtTreeMap.mem_keys]
  simp only [Std.ExtTreeMap.foldl_eq_foldl_toList]
  exact step _ _ (.inr (by rwa [Std.ExtTreeMap.map_fst_toList_eq_keys]))

end Renamed

/-- A record's completion position is among those its slot holds: a retained record's in the retained part, a claimed
one's in its run's. -/
theorem completion_retained {compensation : Compensations} {record : Compensable}
    (member : record ∈ compensation.retained.values) : record.completion ∈ completionsIn compensation.retained.values :=
  List.mem_flatMap.mpr ⟨record, member, by simp [completionsOf, Laws.Compensation.heldCompletions]⟩

theorem completion_claimed {compensation : Compensations} {run : CompensationRun} (runIn : run ∈ compensation.runs)
    {record : Compensable} (member : record ∈ claimed run) :
    record.completion ∈ compensation.runs.flatMap fun run =>
      completionsIn run.pending.values ++ run.running.values.map (·.completion) := by
  refine List.mem_flatMap.mpr ⟨run, runIn, ?_⟩
  rcases List.mem_append.mp member with pending | running
  · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨record, pending, by simp [completionsOf, Laws.Compensation.heldCompletions]⟩)
  · exact List.mem_append_right _ (List.mem_map_of_mem running)

/-- Every position a record holds, its own and its kept records', is tabled where the record is. -/
theorem completionsOf_tabled {s : State} {record : Compensable} (tabled : RecordTabled s record) :
    ∀ completion ∈ completionsOf record, PositionTabled s completion := by
  intro completion member
  simp only [completionsOf, Laws.Compensation.heldCompletions, List.mem_cons, List.mem_map] at member
  rcases member with rfl | ⟨child, inside, rfl⟩
  · exact tabled.2.2.1
  · obtain ⟨k, found⟩ := Keyed.mem_values_iff.mp inside
    exact (tabled.2.2.2 k child found).2.2.1

/-- Every position a compensation slot holds is tabled where its records are. -/
theorem completions_tabled {s : State} {compensation : Compensations} (tabled : RecordsTabled s compensation) :
    ∀ completion ∈ completions compensation, PositionTabled s completion := by
  intro completion member
  rcases List.mem_append.mp member with retained | ran
  · obtain ⟨record, inside, held⟩ := List.mem_flatMap.mp retained
    obtain ⟨k, found⟩ := Keyed.mem_values_iff.mp inside
    exact completionsOf_tabled (tabled.retained k record found).2 _ held
  · obtain ⟨run, runIn, inner⟩ := List.mem_flatMap.mp ran
    rcases List.mem_append.mp inner with pending | running
    · obtain ⟨record, inside, held⟩ := List.mem_flatMap.mp pending
      obtain ⟨k, found⟩ := Keyed.mem_values_iff.mp inside
      exact completionsOf_tabled (tabled.pending run runIn k record found).2 _ held
    · obtain ⟨record, inside, rfl⟩ := List.mem_map.mp running
      obtain ⟨context, found⟩ := Keyed.mem_values_iff.mp inside
      exact (tabled.running run runIn context record found).2.2.1

section Formed

variable {schedule : BranchSchedule} {program : Program} {start state : State} {log : RunLog} {after : State}

/-- **`Formed` across the commit** (`formed_stepAlongside`'s `runOrder`, every field), from `precedes` before it to
`precedes'` after it. The commit renames every record (`renameCompensable`): its scope occurrence, its key and its
completion position, its kept records' with it. Two premises are the lane's, not the commit's. `blind` says the two
relations order two records a run claims as they order the records renamed: `Laws.Compensation.Precedes` reads subjects,
closures and, under `declarationDepthFirst`, completion positions through an order of positions, which the commit
keeps between the closure's order (`issuerOrder`) and any order on committed positions
(`Laws.Step.CompactionKeepsPositionOrder`). `contexts` says the renaming keeps every run's handler contexts apart: the
commit re-keys `CompensationRun.running` by them, and `Laws.Step.renameScope_apart` keeps an issued key apart only from
a standing one. Positions held are tabled (`Laws.State.RecordsTabled`), which the renaming keeps apart
(`Laws.Step.position_apart`); `Laws.State.RunsStanding` keeps two runs of one trigger apart across the renaming. -/
theorem orderJournal_formed {precedes precedes' : Compensable → Compensable → Prop} (formed : WellFormed program state)
    (counted : CountersFrom start state)
    (batches : state.batchSignals = [] ∧ state.batchTokens = [] ∧ state.batchIntents = [])
    (blind : ∀ run ∈ state.slots.compensation.runs, ∀ record ∈ claimed run, ∀ other ∈ claimed run,
      precedes record other ↔
        precedes' (renameCompensable (commitRenaming schedule start log (ordered log state)) record)
          (renameCompensable (commitRenaming schedule start log (ordered log state)) other))
    (held : Formed precedes state)
    (made : orderJournal schedule start (.ok (state, log)) = .ok after) : Formed precedes' after := by
  have ran := orderJournal_spec formed counted batches made
  have moved := ordered_moved (schedule := schedule) (log := log) formed counted batches
  have facts := ordered_facts log formed counted batches
  have counted' := facts.counted
  have issued := facts.issued
  have owned := facts.owned
  have rooted := facts.rooted
  have quietSignals := facts.quietSignals
  have quietTokens := facts.quietTokens
  have quiet := (compact_quiet ran ⟨quietSignals, quietTokens⟩).1
  have ungrouped := held.triggers.apart.sublist (List.sublist_append_left _ _)
  -- The renaming keeps a run's handler contexts apart: each is an issued child of the run's standing scope occurrence
  -- (`RunningChildren`), standing or left (`Laws.Step.renameScope_siblings`).
  have contexts : ∀ run ∈ state.slots.compensation.runs, ∀ a b, a ∈ run.running → b ∈ run.running →
      renameScope (commitRenaming schedule start log (ordered log state)) a =
        renameScope (commitRenaming schedule start log (ordered log state)) b → a = b := by
    intro run runIn a b aIn bIn renamed
    have aKey : a ∈ run.running.keys := Std.ExtTreeMap.mem_keys.mpr aIn
    have bKey : b ∈ run.running.keys := Std.ExtTreeMap.mem_keys.mpr bIn
    obtain ⟨c, aChild⟩ := held.children run runIn a aKey
    obtain ⟨c', bChild⟩ := held.children run runIn b bKey
    exact renameScope_siblings counted' (formed.settled.runsPlaced run runIn a aKey).1
      (formed.settled.runsPlaced run runIn b bKey).1 aChild bChild (formed.covered.runsStanding run runIn) renamed
  have tabled : RecordsTabled state state.slots.compensation := formed.covered.records
  -- The renaming keeps every held position apart: each is tabled.
  have inj : ∀ {a b : Issue}, PositionTabled state a → PositionTabled state b →
      commitRenaming schedule start log (ordered log state) a = commitRenaming schedule start log (ordered log state) b →
      a = b := fun tabledA tabledB same => position_apart counted' tabledA tabledB same
  have childrenApart : ∀ record, RecordTabled state record → ∀ a b, a ∈ record.children → b ∈ record.children →
      commitRenaming schedule start log (ordered log state) a = commitRenaming schedule start log (ordered log state) b →
      a = b := fun record recordTabled a b aIn bIn same => by
    obtain ⟨x, xFound⟩ := getElem?_of_mem aIn
    obtain ⟨y, yFound⟩ := getElem?_of_mem bIn
    exact inj (recordTabled.2.2.2 a x xFound).1 (recordTabled.2.2.2 b y yFound).1 same
  have retainedTabled : ∀ record ∈ state.slots.compensation.retained.values, RecordTabled state record :=
    fun record inside => by
      obtain ⟨k, found⟩ := Keyed.mem_values_iff.mp inside
      exact (tabled.retained k record found).2
  have pendingTabled : ∀ run ∈ state.slots.compensation.runs, ∀ record ∈ run.pending.values, RecordTabled state record :=
    fun run runIn record inside => by
      obtain ⟨k, found⟩ := Keyed.mem_values_iff.mp inside
      exact (tabled.pending run runIn k record found).2
  -- The renaming keeps the runs' keys apart: their triggers are counted keys, which it keeps apart
  -- (`Laws.Step.renameKey_apart`), a group's nested run stands, and no two other runs share a trigger.
  have triggersApart : ∀ a ∈ state.slots.compensation.runs, ∀ b ∈ state.slots.compensation.runs,
      renameName (commitRenaming schedule start log (ordered log state)) a.trigger =
        renameName (commitRenaming schedule start log (ordered log state)) b.trigger → a.trigger = b.trigger := by
    intro a aIn b bIn same
    have triggerCounted := fun x (xIn : x ∈ state.slots.compensation.runs) =>
      formed.covered.runTriggers x xIn
    have keys : renameKey (commitRenaming schedule start log (ordered log state)) (triggerKey a.trigger) =
        renameKey (commitRenaming schedule start log (ordered log state)) (triggerKey b.trigger) := by
      have := congrArg triggerKey same
      simpa [renameKey_eq, renameName_eq, triggerKey] using this
    have kept := renameKey_apart (schedule := schedule) (log := log) (u := state) (s := ordered log state) counted
      formed.activations rfl
      (fun issue slot inside => NameTabled.grow (s := state) (t := ordered log state) (fun _ _ found => found)
        (formed.issued.slots issue slot inside)) (triggerCounted a aIn) (triggerCounted b bIn) keys
    exact triggerKey_inj kept
  have runsPerm := compact_runs_perm ran moved (runs_renamed_apart counted' (ordered_activations formed.activations) issued rooted
    (ordered_covered formed.issued formed.settled formed.covered formed.triggers formed.activations
      ⟨quietSignals, quietTokens⟩))
  -- The positions held after the commit are those held before it, renamed.
  have same : (completions after.slots.compensation).Perm
      ((completions state.slots.compensation).map (commitRenaming schedule start log (ordered log state))) := by
    unfold completions
    rw [List.map_append, List.map_flatMap]
    refine List.Perm.append ?_ (((runsPerm.flatMap_right _).trans (.of_eq (by rw [List.flatMap_map]))).trans
      (flatMap_perm_of fun run runIn => ?_))
    · rw [compact_retained ran moved, Keyed.moveAll_def]
      refine (completionsIn_perm (values_rekey_perm (key := commitRenaming schedule start log (ordered log state))
        (f := renameCompensable (commitRenaming schedule start log (ordered log state))) fun a b aIn bIn same => ?_)).trans
        (completionsIn_rename fun record inside => childrenApart record (retainedTabled record inside))
      obtain ⟨x, xFound⟩ := getElem?_of_mem aIn
      obtain ⟨y, yFound⟩ := getElem?_of_mem bIn
      exact inj (tabled.retained a x xFound).1 (tabled.retained b y yFound).1 same
    · simp only [List.map_append, renameRecords_eq]
      refine List.Perm.append ((completionsIn_perm (values_rekey_perm fun a b aIn bIn same => ?_)).trans
        (completionsIn_rename fun record inside => childrenApart record (pendingTabled run runIn record inside))) ?_
      · obtain ⟨x, xFound⟩ := getElem?_of_mem aIn
        obtain ⟨y, yFound⟩ := getElem?_of_mem bIn
        exact inj (tabled.pending run runIn a x xFound).1 (tabled.pending run runIn b y yFound).1 same
      · refine (((values_rekey_perm (contexts run runIn)).map (·.completion))).trans (.of_eq ?_)
        simp [List.map_map, Function.comp_def, renameCompensable_eq]
  have apartAfter : CompletionsApart after.slots.compensation :=
    same.nodup_iff.mpr (nodup_map_on held.completions fun a aIn b bIn named =>
      inj (completions_tabled tabled a aIn) (completions_tabled tabled b bIn) named)
  -- A record a renamed run claims is one its run claimed, renamed, and every record its run claimed stays claimed.
  have claimedOf : ∀ run ∈ state.slots.compensation.runs, ∀ record ∈ claimed
      (renamedRun (commitRenaming schedule start log (ordered log state)) run),
      ∃ x ∈ claimed run, renameCompensable (commitRenaming schedule start log (ordered log state)) x = record := by
    intro run runIn record inside
    rcases List.mem_append.mp inside with pending | running
    · obtain ⟨k, found⟩ := Keyed.mem_values_iff.mp pending
      obtain ⟨old, x, xFound, more⟩ := renamedRun_pending found
      obtain ⟨-, renamed⟩ := more
      exact ⟨x, List.mem_append_left _ (Keyed.mem_values_iff.mpr ⟨old, xFound⟩), renamed⟩
    · obtain ⟨k, found⟩ := Keyed.mem_values_iff.mp running
      obtain ⟨old, x, xFound, more⟩ := renamedRun_running found
      obtain ⟨-, renamed⟩ := more
      exact ⟨x, List.mem_append_right _ (Keyed.mem_values_iff.mpr ⟨old, xFound⟩), renamed⟩
  have claimedTo : ∀ run ∈ state.slots.compensation.runs, ∀ x ∈ claimed run,
      renameCompensable (commitRenaming schedule start log (ordered log state)) x ∈
        claimed (renamedRun (commitRenaming schedule start log (ordered log state)) run) := by
    intro run runIn x inside
    simp only [claimed, renameRecords_eq] at inside ⊢
    rcases List.mem_append.mp inside with pending | running
    · exact List.mem_append_left _ ((values_rekey_perm fun a b aIn bIn same => by
        obtain ⟨u, uFound⟩ := getElem?_of_mem aIn
        obtain ⟨v, vFound⟩ := getElem?_of_mem bIn
        exact inj (tabled.pending run runIn a u uFound).1 (tabled.pending run runIn b v vFound).1 same).mem_iff.mpr
          (List.mem_map_of_mem pending))
    · exact List.mem_append_right _ ((values_rekey_perm (contexts run runIn)).mem_iff.mpr (List.mem_map_of_mem running))
  have queued : queuedTriggers after = [] := by simp [queuedTriggers, quiet, Laws.Step.triggersOf_nil]
  have runTriggers : (after.slots.compensation.runs.map (·.trigger)).Perm
      (state.slots.compensation.runs.map fun run => renameName (commitRenaming schedule start log (ordered log state)) run.trigger) :=
    (runsPerm.map _).trans (.of_eq (by simp [List.map_map, Function.comp_def]))
  -- A trigger's key renames as the trigger does.
  have triggerRenamed : ∀ trigger : OccurrenceName,
      triggerKey (renameName (commitRenaming schedule start log (ordered log state)) trigger) =
        renameKey (commitRenaming schedule start log (ordered log state)) (triggerKey trigger) := fun trigger => by
    simp [renameKey_eq, renameName_eq, triggerKey]
  have slotsNamed : ∀ (issue : Issue) (slot : ActivationSlot), (ordered log state).issued[issue]? = some (.activation slot) →
      NameTabled (ordered log state) slot.processInstance := fun issue slot inside =>
    NameTabled.grow (s := state) (t := ordered log state) (fun _ _ found => found) (formed.issued.slots issue slot inside)
  refine ⟨?claims, ?retained, ?unfinished, apartAfter, ?settled, ?readied, ?keyed, ?triggers, ?recordsKeyed, ?children, ?filled⟩
  case filled =>
    refine ⟨fun record member => ?_, fun run' member record inside => ?_⟩
    · obtain ⟨k, found⟩ := Keyed.mem_values_iff.mp member
      obtain ⟨old, y, yFound, more⟩ := compact_retained_of ran moved found
      obtain ⟨-, rfl⟩ := more
      have yIn := Keyed.mem_values_iff.mpr ⟨old, yFound⟩
      exact filled_rename (childrenApart y (retainedTabled y yIn)) (held.filled.1 y yIn)
    · obtain ⟨run, runIn, rfl⟩ := compact_runs_of ran moved member
      obtain ⟨k, found⟩ := Keyed.mem_values_iff.mp inside
      obtain ⟨old, y, yFound, more⟩ := renamedRun_pending found
      obtain ⟨-, rfl⟩ := more
      have yIn := Keyed.mem_values_iff.mpr ⟨old, yFound⟩
      exact filled_rename (childrenApart y (pendingTabled run runIn y yIn)) (held.filled.2 run runIn y yIn)
  case children =>
    -- A renamed context is a child of its run's renamed scope occurrence: the renaming maps a key's segments one by one.
    intro run' member context running
    obtain ⟨run, runIn, rfl⟩ := compact_runs_of ran moved member
    obtain ⟨old, oldKey, rfl⟩ := renamedRun_running_keys running
    obtain ⟨c, child⟩ := held.children run runIn old oldKey
    obtain ⟨H, history, oldHeld⟩ := (formed.settled.runsPlaced run runIn old oldKey).1
    have scopeHeld := history.standing_key (formed.covered.runsStanding run runIn)
    refine ⟨renameSegment (commitRenaming schedule start log (ordered log state)) c, ?_⟩
    dsimp only [renamedRun]
    rw [renameScope_eq (renameBy_fixes _) (history.layered _ oldHeld),
      renameScope_eq (renameBy_fixes _) (history.layered _ scopeHeld), ScopeOccurrenceId.ofSegments_segments,
      ScopeOccurrenceId.ofSegments_segments, child, List.map_cons]
  case recordsKeyed =>
    -- A renamed record's completion and its key rename alike.
    refine ⟨fun k record found => ?_, fun run' member k record found => ?_⟩
    · obtain ⟨old, y, yFound, more⟩ := compact_retained_of ran moved found
      obtain ⟨renamedKey, rfl⟩ := more
      rw [renameCompensable_eq]
      exact (congrArg _ (held.recordsKeyed.1 old y yFound)).trans renamedKey
    · obtain ⟨run, runIn, rfl⟩ := compact_runs_of ran moved member
      obtain ⟨old, y, yFound, more⟩ := renamedRun_pending found
      obtain ⟨renamedKey, rfl⟩ := more
      rw [renameCompensable_eq]
      exact (congrArg _ (held.recordsKeyed.2 run runIn old y yFound)).trans renamedKey
  case claims =>
    intro run' member record' inside retained
    obtain ⟨run, runIn, rfl⟩ := compact_runs_of ran moved member
    obtain ⟨k, found⟩ := Keyed.mem_values_iff.mp retained
    obtain ⟨old, y, yFound, more⟩ := compact_retained_of ran moved found
    obtain ⟨-, rfl⟩ := more
    obtain ⟨x, xIn, renamed⟩ := claimedOf run runIn _ inside
    have yIn : y ∈ state.slots.compensation.retained.values := Keyed.mem_values_iff.mpr ⟨old, yFound⟩
    have completion : x.completion = y.completion := by
      have named := congrArg (·.completion) renamed
      simp only [renameCompensable_eq] at named
      rcases List.mem_append.mp xIn with pending | running
      · exact inj (pendingTabled run runIn x pending).2.2.1 (retainedTabled y yIn).2.2.1 named
      · obtain ⟨context, xFound⟩ := Keyed.mem_values_iff.mp running
        exact inj (tabled.running run runIn context x xFound).2.2.1 (retainedTabled y yIn).2.2.1 named
    exact (List.nodup_append.mp held.completions).2.2 _ (completion_retained yIn) _ (completion_claimed runIn xIn)
      completion.symm
  case retained =>
    intro record' member
    obtain ⟨k, found⟩ := Keyed.mem_values_iff.mp member
    obtain ⟨old, y, yFound, more⟩ := compact_retained_of ran moved found
    obtain ⟨-, rfl⟩ := more
    rw [renameCompensable_eq, scopeIds, ← standingKeys, compact_scopes ran]
    exact List.mem_map_of_mem (held.retained y (Keyed.mem_values_iff.mpr ⟨old, yFound⟩))
  case unfinished =>
    intro run' member
    obtain ⟨run, runIn, rfl⟩ := compact_runs_of ran moved member
    rcases held.unfinished run runIn with pending | running
    · refine .inl fun empty => pending (Std.ExtTreeMap.ext_getElem? fun k => ?_)
      rw [Std.ExtTreeMap.getElem?_empty]
      cases found : run.pending[k]? with
      | none => rfl
      | some v =>
        have kept := renameRecords_mem (r := commitRenaming schedule start log (ordered log state))
          (f := renameCompensable (commitRenaming schedule start log (ordered log state))) (records := run.pending)
          (k := commitRenaming schedule start log (ordered log state) k)
        exact absurd (Keyed.rekey_getElem?_of (f := commitRenaming schedule start log (ordered log state))
          (g := renameCompensable (commitRenaming schedule start log (ordered log state))) (fun a b a' b' aFound bFound same =>
            inj (tabled.pending run runIn a a' aFound).1 (tabled.pending run runIn b b' bFound).1 same) found)
          (by have := empty; simp only [renameRecords_eq] at this; rw [this]; simp)
    · refine .inr fun empty => running (Std.ExtTreeMap.ext_getElem? fun k => ?_)
      rw [Std.ExtTreeMap.getElem?_empty]
      cases found : run.running[k]? with
      | none => rfl
      | some v =>
        exact absurd (Keyed.rekey_getElem?_of (f := renameScope (commitRenaming schedule start log (ordered log state)))
          (g := renameCompensable (commitRenaming schedule start log (ordered log state))) (fun a b a' b' aFound bFound same =>
            contexts run runIn a b (mem_of_getElem? aFound) (mem_of_getElem? bFound) same) found)
          (by have := empty; dsimp only at this; rw [this]; simp)
  case settled =>
    rintro run' member record' ⟨pending, unreadied, ready⟩
    obtain ⟨run, runIn, rfl⟩ := compact_runs_of ran moved member
    obtain ⟨x, xIn, rfl⟩ := claimedOf run runIn record' (List.mem_append_left _ pending)
    have xPending : x ∈ run.pending.values := by
      rcases List.mem_append.mp xIn with inside | running
      · exact inside
      · -- A running record renamed is no pending one: their positions are held apart.
        exfalso
        obtain ⟨k, found⟩ := Keyed.mem_values_iff.mp pending
        obtain ⟨old, y, yFound, more⟩ := renamedRun_pending found
        obtain ⟨-, renamed⟩ := more
        obtain ⟨context, xFound⟩ := Keyed.mem_values_iff.mp running
        have yIn : y ∈ run.pending.values := Keyed.mem_values_iff.mpr ⟨old, yFound⟩
        have named := congrArg (·.completion) renamed
        simp only [renameCompensable_eq] at named
        have completion := inj (pendingTabled run runIn y yIn).2.2.1 (tabled.running run runIn context x xFound).2.2.1 named
        have nodup := held.completions
        unfold CompletionsApart completions at nodup
        have split := List.nodup_append.mp (nodup.sublist ((sublist_flatMap_of_mem
          (f := fun run => completionsIn run.pending.values ++ run.running.values.map (·.completion)) runIn).trans
          (List.sublist_append_right _ _)))
        exact split.2.2 _ (List.mem_flatMap.mpr ⟨y, yIn, by simp [completionsOf, Laws.Compensation.heldCompletions]⟩) _
          (List.mem_map_of_mem running) completion
    refine held.settled run runIn x ⟨xPending, ?_, fun other otherIn precede =>
      ready (renameCompensable (commitRenaming schedule start log (ordered log state)) other) (claimedTo run runIn other otherIn)
        ((blind run runIn x xIn other otherIn).mp precede)⟩
    cases readied : run.readied.contains x.completion with
    | false => rfl
    | true =>
      obtain ⟨v, found⟩ := getElem?_of_mem (Std.ExtTreeMap.contains_iff_mem.mp readied)
      have kept := Keyed.rekey_getElem?_of (f := commitRenaming schedule start log (ordered log state)) (g := id)
        (fun a b _ _ aFound bFound same => inj (tabled.readied run runIn a (mem_of_getElem? aFound))
          (tabled.readied run runIn b (mem_of_getElem? bFound)) same) found
      have marked : (renamedRun (commitRenaming schedule start log (ordered log state)) run).readied.contains
          (renameCompensable (commitRenaming schedule start log (ordered log state)) x).completion = true := by
        have renamed : (renamedRun (commitRenaming schedule start log (ordered log state)) run).readied[
            commitRenaming schedule start log (ordered log state) x.completion]? = some v := by
          dsimp only; rw [renameRecords_eq]; exact kept
        rw [renameCompensable_eq]
        exact Std.ExtTreeMap.contains_iff_mem.mpr (mem_of_getElem? renamed)
      rw [marked] at unreadied
      cases unreadied
  case readied =>
    intro run' member completion readiedIn
    obtain ⟨run, runIn, rfl⟩ := compact_runs_of ran moved member
    obtain ⟨mark, markFound⟩ := getElem?_of_mem readiedIn
    obtain ⟨old, kept, oldFound, more⟩ := renameRecords_of markFound
    obtain ⟨named, -⟩ := more
    obtain ⟨x, xFound, free⟩ := held.readied run runIn old (mem_of_getElem? oldFound)
    have xIn : x ∈ claimed run := List.mem_append_left _ (Keyed.mem_values_iff.mpr ⟨old, xFound⟩)
    refine ⟨renameCompensable (commitRenaming schedule start log (ordered log state)) x, ?_, fun other otherIn precede => ?_⟩
    · rw [← named]
      simp only [renameRecords_eq]
      exact Keyed.rekey_getElem?_of (fun a b a' b' aFound bFound same =>
        inj (tabled.pending run runIn a a' aFound).1 (tabled.pending run runIn b b' bFound).1 same) xFound
    · obtain ⟨y, yIn, rfl⟩ := claimedOf run runIn other otherIn
      exact free y yIn ((blind run runIn x xIn y yIn).mpr precede)
  case keyed => exact runsKeyed _
  case triggers =>
    refine ⟨?apart, ?grouped, ?counted, ?raised, ?unreserved⟩
    case apart =>
      unfold heldTriggers
      rw [queued, List.append_nil]
      have kept : ((after.slots.compensation.runs.filter (!endsGroup ·.onEnd)).map (·.trigger)).Perm
          ((state.slots.compensation.runs.filter (!endsGroup ·.onEnd)).map
            fun run => renameName (commitRenaming schedule start log (ordered log state)) run.trigger) :=
        ((runsPerm.filter _).map _).trans (.of_eq (by
          simp [List.filter_map, Function.comp_def, endsGroup_rename, List.map_map]))
      refine kept.nodup_iff.mpr ?_
      have renamed : (((state.slots.compensation.runs.filter (!endsGroup ·.onEnd)).map (·.trigger)).map
          (renameName (commitRenaming schedule start log (ordered log state)))).Nodup :=
        List.pairwise_map.mpr (ungrouped.imp_of_mem fun {x y} xIn yIn differ same => differ (by
          obtain ⟨a, aIn, rfl⟩ := List.mem_map.mp xIn
          obtain ⟨b, bIn, rfl⟩ := List.mem_map.mp yIn
          exact triggersApart a (List.mem_filter.mp aIn).1 b (List.mem_filter.mp bIn).1 same))
      simpa [List.map_map, Function.comp_def] using renamed
    case grouped => intro _ _ _; rw [queued]; exact List.not_mem_nil
    case counted => intro _ member; rw [queued] at member; cases member
    case raised => intro origin member; rw [quiet, Laws.Step.triggersOf_nil] at member; cases member
    case unreserved =>
      intro occurrence member unbegun trigger inside
      rw [queued, List.append_nil] at inside
      replace inside := runTriggers.mem_iff.mp inside
      obtain ⟨run, runIn, rfl⟩ := List.mem_map.mp inside
      obtain ⟨old, oldIn, keyed, begun⟩ :=
        compact_key ran counted' formed rfl rfl issued owned rooted formed.distinct.scopes member
      rw [keyed, key_congr (instanceOf_congr (s := state) (t := ordered log state) rfl rfl _), triggerRenamed]
      -- The commit keeps counted keys apart, so a trigger apart from a key stays apart from it.
      intro same
      exact held.triggers.unreserved old oldIn (begun ▸ unbegun) run.trigger
        (List.mem_append_left _ (List.mem_map_of_mem runIn))
        (renameKey_apart (schedule := schedule) (log := log) (u := state) (s := ordered log state) counted
          formed.activations rfl slotsNamed
          (formed.covered.runTriggers run runIn)
          (formed.occurrencesCounted old oldIn) same)

/-- A commit keeps every group's context held: it renames the runs and the contexts they hold alike. -/
theorem orderJournal_groupsHeld (formed : WellFormed program state) (counted : CountersFrom start state)
    (batches : state.batchSignals = [] ∧ state.batchTokens = [] ∧ state.batchIntents = []) (held : GroupsHeld state)
    (made : orderJournal schedule start (.ok (state, log)) = .ok after) : GroupsHeld after := by
  have facts := ordered_facts log formed counted batches
  have runsPerm := compact_runs_perm (orderJournal_spec formed counted batches made)
    (ordered_moved (schedule := schedule) (log := log) formed counted batches)
    (runs_renamed_apart facts.counted (ordered_activations formed.activations) facts.issued facts.rooted
      (ordered_covered formed.issued formed.settled formed.covered formed.triggers formed.activations
        ⟨facts.quietSignals, facts.quietTokens⟩))
  intro next inside grouped
  obtain ⟨run, member, rfl⟩ := List.mem_map.mp (runsPerm.mem_iff.mp inside)
  rw [endsGroup_rename] at grouped
  rcases held run member grouped with opened | ⟨owner, ownerIn, running⟩
  · cases opened
  · exact .inr ⟨_, runsPerm.mem_iff.mpr (List.mem_map_of_mem ownerIn), renamedRun_runs running⟩

end Formed

end Kernel.Proofs.Compensation
