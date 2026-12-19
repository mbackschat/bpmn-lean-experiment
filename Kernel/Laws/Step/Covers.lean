module

public import Kernel.Laws.Step.Compacted
import Kernel.Laws.State.Claim

/-! # Laws of the step function: the commit's touched keys cover the state it renames (DC12, DC21)

The commit renames only the entries it finds from the issue table and the closure's marks (`State.renameTouched`),
which is the whole renaming (`State.renameState`) wherever those keys cover the ordered state (`Laws.State.RenameCovers`,
`Laws.State.renameTouched_eq`). They do in every state the commit orders: an entry under a committed key holds no fresh
issue the renaming moves (`Laws.State.RenameCovered`), so the renaming fixes it, every fresh key is tabled
(`IssuedBelow`), and the renaming keeps every family's keys apart (`Compacted`). `covers_of` states it.
-/

@[expose] public section

namespace Kernel.Laws.Step

open Kernel Kernel.Step Kernel.Laws.State Kernel.Laws.State.Keyed

variable {schedule : BranchSchedule}

section Covers

variable {start : State} {log : RunLog} {u : State}

/-! ## Keys apart -/

/-- The commit's renaming moves no parked arrival but a touched one (`State.touchedArrivals`): a committed
key's scope occurrence is committed throughout, so the renaming keeps it (`renameScope_committed`), and a fresh key is
touched, its issue tabled under its own scope occurrence and element (`OrdinalIssued`, `mem_touchedArrivals`). -/
theorem parked_kept (settled : SlotsSettled u) (o : OccurrenceId) (f : FlowId) (found : u.slots.parkedMap[o]? = some f)
    (untouched : o ∉ touchedArrivals u.slots.parkedMap u.issued) : renameId (commitRenaming schedule start log u) o = o := by
  obtain ⟨⟨H, history, held⟩, owner, -, tabled⟩ := (settled.parked { occurrence := o, flow := f } (mem_parkedList.mpr found)).1
  cases ho : o.ordinal with
  | committed n =>
    have scope := (renameScope_committed (schedule := schedule) (start := start) (log := log) history held (owner n ho)).1
    rw [renameId_eq]
    obtain ⟨sc, el, ord⟩ := o
    simp only at ho scope ⊢
    rw [scope, ho, commitRenaming_committed]
  | fresh unit index => exact absurd (mem_touchedArrivals found ho (tabled unit index ho)) untouched

/-- The commit's renaming keeps the parked arrivals' keys apart: each was issued, and its scope occurrence stands
(`Owned.parkedScopes`), so `renameId_apart` applies. -/
theorem parked_apart (counted : CountersFrom start u) (owned : Owned u) (rooted : Rooted u) (settled : SlotsSettled u)
    (a b : OccurrenceId) (fa fb : FlowId) (af : u.slots.parkedMap[a]? = some fa) (bf : u.slots.parkedMap[b]? = some fb)
    (same : renameId (commitRenaming schedule start log u) a = renameId (commitRenaming schedule start log u) b) : a = b := by
  obtain ⟨⟨H, history, held⟩, ai⟩ := (settled.parked { occurrence := a, flow := fa } (mem_parkedList.mpr af)).1
  obtain ⟨-, bi⟩ := (settled.parked { occurrence := b, flow := fb } (mem_parkedList.mpr bf)).1
  exact renameId_apart history counted (rooted_parents rooted) held ai bi
    (owned.parkedScopes { occurrence := b, flow := fb } (mem_parkedList.mpr bf)) same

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


/-! ## What the renaming fixes -/

/-- A key with no fresh segment is fixed by any renaming that fixes committed issues. -/
theorem renameScope_settled {r : Issue → Issue} (fixes : Fixes r) {x : ScopeOccurrenceId}
    (all : ∀ c ∈ x.segments, c.ordinal.isFresh = false) : renameScope r x = x := by
  rw [renameScope_eq fixes (layered_of_committed all), map_committed fixes all, ScopeOccurrenceId.ofSegments_eta]

theorem rename_committed {r : Issue → Issue} (fixes : Fixes r) {issue : Issue} (committed : issue.isFresh = false) :
    r issue = issue := by
  cases issue with
  | committed n => exact fixes n
  | fresh => simp at committed

/-- An issued occurrence key with a committed ordinal is fixed by the commit's renaming, and its scope occurrence too. -/
theorem renameId_issued {x : OccurrenceId} (issued : OccurrenceIssued u x) (committed : x.ordinal.isFresh = false) :
    renameScope (commitRenaming schedule start log u) x.scope = x.scope ∧
      renameId (commitRenaming schedule start log u) x = x := by
  obtain ⟨⟨H, history, held⟩, ordinal⟩ := issued
  cases hx : x.ordinal with
  | fresh => rw [hx] at committed; simp at committed
  | committed n =>
    have scope := (renameScope_committed (schedule := schedule) (start := start) (log := log) history held
      (ordinal.1 n hx)).1
    refine ⟨scope, ?_⟩
    rw [renameId_eq]
    obtain ⟨sc, el, ord⟩ := x
    simp only at hx scope ⊢
    rw [scope, hx, commitRenaming_committed]

/-- An issued scope occurrence key with a committed head is fixed by the commit's renaming. -/
theorem issued_fixed {x : ScopeOccurrenceId} (issued : ScopeIssued u x) (committed : x.fresh = false) :
    renameScope (commitRenaming schedule start log u) x = x := by
  obtain ⟨H, history, held⟩ := issued
  exact (renameScope_committed (schedule := schedule) (start := start) (log := log) history held committed).1

/-- A standing scope occurrence key with a committed head is fixed by the commit's renaming. -/
theorem standing_fixed (issued : IssuedBelow u) {x : ScopeOccurrenceId} (standing : x ∈ standingKeys u)
    (committed : x.fresh = false) : renameScope (commitRenaming schedule start log u) x = x := by
  obtain ⟨entry, member, rfl⟩ := List.mem_map.mp standing
  obtain ⟨H, history, held⟩ := issued.scopes entry member
  exact (renameScope_committed (schedule := schedule) (start := start) (log := log) history held committed).1

/-- An issued scope occurrence key with a fresh head is touched: its issue is tabled under its parent and element. -/
theorem issued_listed {x : ScopeOccurrenceId} (issued : ScopeIssued u x) (fresh : x.fresh = true) :
    x ∈ touchedScopes u.issued := by
  obtain ⟨H, history, held⟩ := issued
  have eta := ScopeOccurrenceId.ofSegments_eta x
  cases hx : x.segments with
  | nil => rw [← eta, hx, fresh_nil] at fresh; cases fresh
  | cons segment rest =>
    cases ho : segment.ordinal with
    | committed n => rw [← eta, hx, fresh_cons, ho] at fresh; simp at fresh
    | fresh unit index =>
      refine mem_touchedScopes hx ho (history.tabled segment rest unit index ?_ ho)
      rw [← hx, ScopeOccurrenceId.ofSegments_eta]; exact held

/-- A standing scope occurrence key with a fresh head is touched. -/
theorem standing_listed (issued : IssuedBelow u) {x : ScopeOccurrenceId} (standing : x ∈ standingKeys u)
    (fresh : x.fresh = true) : x ∈ touchedScopes u.issued := by
  obtain ⟨entry, member, rfl⟩ := List.mem_map.mp standing
  exact issued_listed (issued.scopes entry member) fresh

/-- Under an empty issue table the compensation holds no fresh issue: every key it holds was issued or tabled
(`RecordsTabled`, `RunsStanding`, `ResumesIssued`, `RunTriggersCounted`, `SlotsSettled`), and an empty table tables
none, so any marks satisfy `TouchedCommitted`. -/
theorem committed_of_empty (empty : u.issued.isEmpty = true) (keyed : ActivationsKeyed u) (issued : IssuedBelow u)
    (settled : SlotsSettled u) (records : RecordsTabled u u.slots.compensation) (standing : RunsStanding u)
    (resumes : ResumesIssued u) (triggers : RunTriggersCounted u) :
    (∀ run ∈ u.slots.compensation.runs, RunCommitted run) ∧
      ∀ (k : Issue) (record : Compensable), u.slots.compensation.retained[k]? = some record →
        k.isFresh = false ∧ RecordCommitted record := by
  have table : u.issued = ∅ := Std.ExtTreeMap.isEmpty_iff.mp empty
  have scope : ∀ {x}, ScopeIssued u x → x.fresh = false := fun {x} xi => by
    cases fresh : x.fresh
    · rfl
    · have listed := issued_listed xi fresh
      rw [touchedScopes_empty empty] at listed
      cases listed
  have ordinal : ∀ {x : OccurrenceId}, OccurrenceIssued u x → x.ordinal.isFresh = false := fun {x} xi => by
    cases same : x.ordinal with
    | committed n => exact isFresh_committed n
    | fresh unit index => have held := xi.2.2.2 unit index same; simp [table] at held
  have key : ∀ {k}, KeyTabled u k → KeyCommitted k := fun {k} tabled => by
    refine ⟨?_, NameTabled.resolved_of_empty table tabled.2⟩
    cases same : k.activation with
    | committed n => exact isFresh_committed n
    | fresh unit index => obtain ⟨_, held⟩ := tabled.1 unit index same; simp [table] at held
  have position : ∀ {k}, PositionTabled u k → k.isFresh = false := fun {k} tabled => by
    cases k with
    | committed n => exact isFresh_committed n
    | fresh unit index => simp [PositionTabled, table] at tabled
  have child : ∀ {c}, ChildTabled u c → ChildCommitted c := fun tabled =>
    ⟨key tabled.1, position tabled.2.1, fun k inside => position (tabled.2.2 k inside)⟩
  have record : ∀ {r}, RecordTabled u r → RecordCommitted r := fun tabled =>
    ⟨scope tabled.1, key tabled.2.1, position tabled.2.2.1, fun k c found =>
      ⟨position (tabled.2.2.2 k c found).1, child (tabled.2.2.2 k c found).2⟩⟩
  refine ⟨fun run member => ⟨?_, ?_, fun k r found =>
      ⟨position (records.pending run member k r found).1, record (records.pending run member k r found).2⟩,
    fun held inside found => ⟨scope (settled.runsPlaced run member held
      (Std.ExtTreeMap.mem_keys.mpr (Std.ExtTreeMap.mem_iff_contains.mpr
        (Std.ExtTreeMap.contains_eq_isSome_getElem?.trans (by rw [found]; rfl))))).1,
      record (records.running run member held inside found)⟩,
    fun k inside => position (records.joins run member k inside),
    fun k inside => position (records.readied run member k inside),
    fun id leave => ordinal (records.leaves run member id leave),
    fun id leave resume => ordinal (settled.resumed run member id leave resume).1,
    fun element at_ leave resume => scope ((resumes run member).1 { element, scope := at_, leave }
      (by rw [resume, Option.bind_some, Laws.State.suspended?_occur])),
    fun code message decided resume => scope ((resumes run member).2 code message decided resume)⟩,
    fun k r found => ⟨position (records.retained k r found).1, record (records.retained k r found).2⟩⟩
  · obtain ⟨entry, present, named⟩ := List.mem_map.mp (standing run member)
    exact scope (named ▸ issued.scopes entry present)
  · have counted := triggers run member
    unfold Counted at counted
    cases same : (triggerKey run.trigger).activation with
    | committed n =>
      rw [same] at counted
      obtain ⟨count, inside, name, -⟩ := counted
      exact ⟨by rw [same]; exact isFresh_committed n, name ▸ keyed.resolved count inside⟩
    | fresh unit index => rw [same] at counted; simp [table] at counted

/-- The parent of a standing scope occurrence stands. -/
theorem parent_standing (rooted : Rooted u) {entry : ScopeOccurrence} (member : entry ∈ u.scopes)
    {parent : ScopeOccurrenceId} (link : entry.parent = some parent) : parent ∈ standingKeys u := by
  rw [ScopeOccurrence.parent_eq] at link
  obtain ⟨segment, same⟩ := ScopeOccurrenceId.parent?_eq_some.mp link
  have up := rooted_parents rooted segment parent.segments
    (by rw [← same, ScopeOccurrenceId.ofSegments_eta]; exact List.mem_map_of_mem member)
  rwa [ScopeOccurrenceId.ofSegments_eta] at up

/-- A record's body key's scope occurrence stands: the record's own stands below it (`RenameCovered.bodies`). -/
theorem body_standing (rooted : Rooted u) (covered : RenameCovered u) {k : OccurrenceId} {v : MultiInstanceRecord}
    (found : u.slots.multiInstanceMap[k]? = some v) : k.scope ∈ standingKeys u := by
  obtain ⟨standing, link⟩ := covered.bodies k v found
  obtain ⟨entry, member, named⟩ := List.mem_map.mp standing
  exact parent_standing rooted member (link entry member named).1

/-- A record's running scope occurrence was issued (`SlotsSettled.placed`), through its coherent instances. -/
theorem active_issued (settled : SlotsSettled u) {k : OccurrenceId} {v : MultiInstanceRecord}
    (found : u.slots.multiInstanceMap[k]? = some v) {x : ScopeOccurrenceId} (kept : x ∈ v.active) : ScopeIssued u x := by
  have run : v.asRun k ∈ u.slots.multiInstances := by
    rw [multiInstances_eq, mem_multiInstanceList]; simpa only [run_occurrence, record_run] using found
  have coherent := settled.coherent _ run
  obtain ⟨i, held⟩ := coherent.compact x (by simpa only [asRun_active] using kept)
  have slot := (coherent.running x i).mpr held
  rw [← coherent.getElem?] at slot
  exact (settled.placed _ run x (List.mem_of_getElem? slot)).1

/-- An occurrence key of fresh ordinal is touched: its issue is tabled under its scope occurrence and element. -/
theorem ordinal_listed {x : OccurrenceId} (issued : OrdinalIssued u x) (fresh : x.ordinal.isFresh = true) :
    x ∈ freshOccurrences u.issued := by
  cases hx : x.ordinal with
  | committed n => rw [hx] at fresh; simp at fresh
  | fresh unit index =>
    have listed := mem_freshOccurrences (issued.2.2 unit index hx)
    rw [← hx] at listed
    exact listed

/-- A continuation that holds no fresh issue is kept by the commit's re-keying. -/
theorem rekey_settled {continuation : Continuation} (settled : ContinuationSettled continuation) :
    commitRekey schedule start log u continuation = continuation := by
  have fixes : Fixes (commitRenaming schedule start log u) := renameBy_fixes _
  cases continuation with
  | flow => simp only [commitRekey, Continuation.rekey_flow]
  | multiInstance body =>
    obtain ⟨ordinal, scope⟩ := settled.body body rfl
    simp only [commitRekey, Continuation.rekey_multiInstance]
    rw [renameId_eq, renameScope_settled fixes scope, rename_committed fixes ordinal]
  | compensation run =>
    simp only [commitRekey, Continuation.rekey_compensation]
    rw [renameScope_settled fixes (settled.run run rfl)]

/-! ## The touched keys cover the state -/

/-- The scope occurrences: one under a committed key holds a committed position, a committed owner and a resolved
called instance (`RenameCovered.scopes`), so the renaming fixes it; one under a fresh key is tabled. -/
theorem covers_scopes (counted : CountersFrom start u) (issued : IssuedBelow u) (owned : Owned u) (rooted : Rooted u)
    (distinct : Distinct u) (covered : RenameCovered u) :
    TouchedCovers (fun _ v => ((renameScopeOccurrence (commitRenaming schedule start log u) v).id,
      renameScopeOccurrence (commitRenaming schedule start log u) v)) ScopeOccurrenceId.fresh (touchedScopes u.issued)
      u.scopeMap := by
  have fixes : Fixes (commitRenaming schedule start log u) := renameBy_fixes _
  refine ⟨fun k v found committed => ?_, fun k v found fresh => ?_, touchedScopes_nodup _, fun k v k' v' found found' same => ?_⟩
  · have inside : v ∈ u.scopes := mem_scopeList.mpr ⟨k, found⟩
    have named : v.id = k := distinct.scopesKeyed k v found
    subst named
    obtain ⟨position, owner, called⟩ := covered.scopes v inside committed
    have idFix := standing_fixed (schedule := schedule) (start := start) (log := log) issued (List.mem_map_of_mem inside) committed
    have ownerFix : v.occurrence.map (renameId (commitRenaming schedule start log u)) = v.occurrence := by
      cases h : v.occurrence with
      | none => rfl
      | some o =>
        obtain ⟨occurrence, present, same, -⟩ := owned.scopeOwners v inside o h
        have fixed := (renameId_issued (schedule := schedule) (start := start) (log := log) (same ▸ issued.occurrences occurrence present)
          (owner o h)).2
        simp only [Option.map_some, fixed]
    have calledFix : v.calledInstance.map (·.rename (commitRenaming schedule start log u)) = v.calledInstance := by
      cases h : v.calledInstance with
      | none => rfl
      | some name => simp only [Option.map_some, rename_resolved _ (called name h)]
    have same : renameScopeOccurrence (commitRenaming schedule start log u) v = v := by
      rw [renameScopeOccurrence_eq]
      show { v with id := _, position := _, occurrence := _, calledInstance := _ } = v
      rw [idFix, rename_committed fixes position, ownerFix, calledFix]
    rw [same]
  · have inside : v ∈ u.scopes := mem_scopeList.mpr ⟨k, found⟩
    have named : v.id = k := distinct.scopesKeyed k v found
    subst named
    exact standing_listed issued (List.mem_map_of_mem inside) fresh
  · have inside : v ∈ u.scopes := mem_scopeList.mpr ⟨k, found⟩
    have inside' : v' ∈ u.scopes := mem_scopeList.mpr ⟨k', found'⟩
    rw [← distinct.scopesKeyed k v found, ← distinct.scopesKeyed k' v' found']
    simp only [renameScopeOccurrence_id] at same
    exact standing_apart counted rooted issued _ (List.mem_map_of_mem inside) _ (List.mem_map_of_mem inside') same

/-- The variable sets: each sits under a standing scope occurrence's key (`Owned.variableScopes`). -/
theorem covers_variables (counted : CountersFrom start u) (issued : IssuedBelow u) (owned : Owned u) (rooted : Rooted u) :
    TouchedCovers (fun k v => (renameScope (commitRenaming schedule start log u) k, v)) ScopeOccurrenceId.fresh
      (touchedScopes u.issued) u.variables := by
  have standing : ∀ (k : ScopeOccurrenceId) v, u.variables[k]? = some v → k ∈ standingKeys u := fun k v found =>
    owned.variableScopes k (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl))
  refine ⟨fun k v found committed => ?_, fun k v found fresh => standing_listed issued (standing k v found) fresh,
    touchedScopes_nodup _, fun k v k' v' found found' same =>
      standing_apart counted rooted issued _ (standing k v found) _ (standing k' v' found') same⟩
  rw [standing_fixed (schedule := schedule) (start := start) (log := log) issued (standing k v found) committed]

/-- The instance slots: each sits under a standing scope occurrence's key (`InstancesStand`). -/
theorem covers_instances (counted : CountersFrom start u) (issued : IssuedBelow u) (rooted : Rooted u)
    (stand : InstancesStand u) :
    TouchedCovers (fun k v => (renameScope (commitRenaming schedule start log u) k, v)) ScopeOccurrenceId.fresh
      (touchedScopes u.issued) u.slots.instances :=
  ⟨fun k v found committed => by
      rw [standing_fixed (schedule := schedule) (start := start) (log := log) issued (stand k v found) committed],
    fun k v found fresh => standing_listed issued (stand k v found) fresh, touchedScopes_nodup _,
    fun k v k' v' found found' same => standing_apart counted rooted issued _ (stand k v found) _ (stand k' v' found') same⟩

/-- The occurrences: one under a committed key holds a committed position and activation and a continuation of
committed identities (`RenameCovered.occurrences`), and its scope occurrence is its key's (`Owned.occurrenceKeys`). -/
theorem covers_occurrences (counted : CountersFrom start u) (issued : IssuedBelow u) (owned : Owned u) (rooted : Rooted u)
    (distinct : Distinct u) (covered : RenameCovered u) :
    TouchedCovers (fun _ v => ((renameOccurrence (commitRenaming schedule start log u) (commitPositioning schedule start log u)
      (commitRekey schedule start log u) v).id, renameOccurrence (commitRenaming schedule start log u)
      (commitPositioning schedule start log u) (commitRekey schedule start log u) v)) (fun id => id.ordinal.isFresh)
      (freshOccurrences u.issued) u.occurrenceMap := by
  have fixes : Fixes (commitRenaming schedule start log u) := renameBy_fixes _
  have positions : Fixes (commitPositioning schedule start log u) := renameBy_fixes _
  have inside : ∀ {k : OccurrenceId} {v}, u.occurrenceMap[k]? = some v → v ∈ u.occurrences := fun found =>
    mem_occurrenceList.mpr ⟨_, found⟩
  refine ⟨fun k v found committed => ?_, fun k v found fresh => ?_, freshOccurrences_nodup _,
    fun k v k' v' found found' same => ?_⟩
  · have named : v.id = k := distinct.occurrencesKeyed k v found
    subst named
    obtain ⟨position, activation, continuation⟩ := covered.occurrences v (inside found) committed
    obtain ⟨scopeFix, idFix⟩ := renameId_issued (schedule := schedule) (start := start) (log := log) (issued.occurrences v (inside found)) committed
    rw [owned.occurrenceKeys v (inside found)] at scopeFix
    have releasedFix : (v.released.map fun source =>
        { source with activation := commitRenaming schedule start log u source.activation }) = v.released := by
      cases held : v.released with
      | none => rfl
      | some source =>
        show some { source with activation := _ } = some source
        rw [rename_committed fixes ((covered.released v (inside found) source held).1 committed)]
    have same : renameOccurrence (commitRenaming schedule start log u) (commitPositioning schedule start log u)
        (commitRekey schedule start log u) v = v := by
      rw [renameOccurrence_eq]
      show { v with id := _, scope := _, position := _, continuation := _, activation := _, released := _ } = v
      rw [idFix, scopeFix, rename_committed positions position, rekey_settled continuation,
        rename_committed fixes activation, releasedFix]
    rw [same]
  · have named : v.id = k := distinct.occurrencesKeyed k v found
    subst named
    exact ordinal_listed (issued.occurrences v (inside found)).2 fresh
  · rw [← distinct.occurrencesKeyed k v found, ← distinct.occurrencesKeyed k' v' found']
    simp only [renameOccurrence_eq] at same
    obtain ⟨⟨H, history, held⟩, ordinal⟩ := issued.occurrences v (inside found)
    exact renameId_apart history counted (rooted_parents rooted) held ordinal (issued.occurrences v' (inside found')).2
      ((owned.occurrenceKeys v' (inside found')).symm ▸ owned.occurrenceScopes v' (inside found')) same

/-- The open items: one under a committed key is of a committed occurrence (`ItemIssued`) and holds a committed position
and host (`RenameCovered.items`), and its scope occurrence is its occurrence's (`Owned.itemOccurrences`). -/
theorem covers_items (counted : CountersFrom start u) (issued : IssuedBelow u) (owned : Owned u) (rooted : Rooted u)
    (distinct : Distinct u) (covered : RenameCovered u) :
    TouchedCovers (fun _ v => ((renameOpenItem (commitRenaming schedule start log u) v).id,
      renameOpenItem (commitRenaming schedule start log u) v)) (fun key => key.ordinal.isFresh) (touchedItems u.issued)
      u.openItems := by
  have fixes : Fixes (commitRenaming schedule start log u) := renameBy_fixes _
  have inside : ∀ {k : ItemKey} {v}, u.openItems[k]? = some v → v ∈ itemList u.openItems := fun found =>
    mem_itemList.mpr ⟨_, found⟩
  refine ⟨fun k v found committed => ?_, fun k v found fresh => ?_, touchedItems_nodup _,
    fun k v k' v' found found' same => ?_⟩
  · have named : v.id = k := distinct.items k v found
    subst named
    obtain ⟨position, host⟩ := covered.items v (inside found) committed
    obtain ⟨occurrence, present, owner, ⟨-, scope⟩⟩ := owned.itemOccurrences v (inside found)
    have occurrenceFresh : v.id.occurrence.fresh = false := by
      cases ho : v.id.ordinal with
      | committed n => exact (issued.items v (inside found)).1 n ho
      | fresh => rw [ho] at committed; simp at committed
    have ordinal : v.id.occurrence.ordinal.isFresh = false := by
      rw [OccurrenceId.fresh_eq, Bool.or_eq_false_iff] at occurrenceFresh; exact occurrenceFresh.1
    obtain ⟨scopeFix, idFix⟩ := renameId_issued (schedule := schedule) (start := start) (log := log)
      (owner ▸ issued.occurrences occurrence present) ordinal
    have itemScope : v.scope = v.id.occurrence.scope := by
      rw [← scope, ← owner, owned.occurrenceKeys occurrence present]
    have hostFix : v.site.mapHost (renameId (commitRenaming schedule start log u)) = v.site := by
      have fix : ∀ o, v.attachedTo = some o → renameId (commitRenaming schedule start log u) o = o := fun o h => by
        obtain ⟨attached, there, same, ⟨-, -⟩⟩ := owned.attachments v (inside found) o h
        exact (renameId_issued (schedule := schedule) (start := start) (log := log)
          (same ▸ issued.occurrences attached there) (host o h)).2
      rw [Laws.State.openItem_attachedTo_def] at fix
      exact Laws.State.mapHost_fixed fix
    have same : renameOpenItem (commitRenaming schedule start log u) v = v := by
      rw [renameOpenItem_eq, renameItemKey_eq, idFix, rename_committed fixes committed, rename_committed fixes position,
        itemScope, scopeFix, hostFix, ← itemScope]
    rw [same]
  · have named : v.id = k := distinct.items k v found
    subst named
    cases ho : v.id.ordinal with
    | committed n => rw [ho] at fresh; simp at fresh
    | fresh unit index => exact mem_touchedItems ho ((issued.items v (inside found)).2.2 unit index ho)
  · rw [← distinct.items k v found, ← distinct.items k' v' found']
    refine congrArg OpenItem.id (items_renamed_apart (schedule := schedule) (log := log) counted issued owned rooted
      owned.occurrenceKeys distinct.items v (mem_values.mpr ⟨k, found⟩) v' (mem_values.mpr ⟨k', found'⟩) ?_)
    simpa only [renameOpenItem_eq] using same

/-- The parked arrivals: the commit finds those under its touched arrivals, and moves no other (`parked_kept`). -/
theorem covers_parked (counted : CountersFrom start u) (owned : Owned u) (rooted : Rooted u) (settled : SlotsSettled u) :
    MovedAt (fun k f => (renameId (commitRenaming schedule start log u) k, f)) (touchedFoundOf u).parked u.slots.parkedMap := by
  obtain ⟨parked, arrivals⟩ := touchedFoundOf_parked u
  rw [parked]
  refine ⟨⟨fun k => k ∈ (touchedFoundOf u).arrivals, ⟨fun e => mem_foundEntries, foundEntries_nodup ?_⟩,
    fun k f found out => ?_⟩, fun k f k' f' found found' same => parked_apart counted owned rooted settled k k' f f' found found' same⟩
  · rw [arrivals]; split
    · exact List.nodup_nil
    · exact touchedArrivals_nodup _ _
  · have nonempty : u.slots.parkedMap.isEmpty = false := by
      cases h : u.slots.parkedMap.isEmpty
      · rfl
      · rw [Std.ExtTreeMap.isEmpty_iff.mp h] at found; simp at found
    rw [arrivals, nonempty] at out
    simp only [Bool.false_eq_true, ↓reduceIte] at out
    rw [parked_kept settled k f found out]

/-- The held occurrences: each stands under an issued key in its own scope occurrence (`RenameCovered.held`). -/
theorem covers_held (counted : CountersFrom start u) (rooted : Rooted u) (covered : RenameCovered u) :
    TouchedCovers (fun k v => (renameId (commitRenaming schedule start log u) k,
      { v with scope := renameScope (commitRenaming schedule start log u) v.scope })) (fun id => id.ordinal.isFresh)
      (freshOccurrences u.issued) u.slots.heldMap := by
  refine ⟨fun k v found committed => ?_, fun k v found fresh => ordinal_listed (covered.held k v found).2.2.2 fresh,
    freshOccurrences_nodup _, fun k v k' v' found found' same => ?_⟩
  · obtain ⟨keyedAt, -, kIssued⟩ := covered.held k v found
    obtain ⟨scopeFix, idFix⟩ := renameId_issued (schedule := schedule) (start := start) (log := log) kIssued committed
    rw [idFix, keyedAt, scopeFix, ← keyedAt]
  · obtain ⟨-, -, ⟨H, history, held⟩, ordinal⟩ := covered.held k v found
    obtain ⟨-, standing, -, ordinal'⟩ := covered.held k' v' found'
    exact renameId_apart history counted (rooted_parents rooted) held ordinal ordinal' standing same

/-! ## The Multi-Instance records -/

/-- An index is its getD sets and its keys. -/
theorem active_ext {a b : ActiveIndex} (keys : ∀ y, y ∈ a ↔ y ∈ b)
    (sets : ∀ y item, item ∈ a.getD y ∅ ↔ item ∈ b.getD y ∅) : a = b := by
  apply Std.ExtTreeMap.ext_getElem?
  intro y
  by_cases kept : y ∈ a
  · rw [Std.ExtTreeMap.getElem?_eq_some_getD (fallback := ∅) kept,
      Std.ExtTreeMap.getElem?_eq_some_getD (fallback := ∅) ((keys y).mp kept),
      Std.ExtTreeMap.ext_mem_unit fun item => sets y item]
  · rw [Std.ExtTreeMap.getElem?_eq_none kept, Std.ExtTreeMap.getElem?_eq_none fun inside => kept ((keys y).mpr inside)]

theorem mem_mergeFold {f : ScopeOccurrenceId → ScopeOccurrenceId} {y : ScopeOccurrenceId} {item : Nat} :
    ∀ (entries : List (ScopeOccurrenceId × TreeMap Nat Unit compare)) (acc : ActiveIndex),
      (item ∈ (entries.foldl (fun active entry => activeMerge active (f entry.1) entry.2) acc).getD y ∅ ↔
        item ∈ acc.getD y ∅ ∨ ∃ entry ∈ entries, f entry.1 = y ∧ item ∈ entry.2) ∧
      (y ∈ entries.foldl (fun active entry => activeMerge active (f entry.1) entry.2) acc ↔
        y ∈ acc ∨ ∃ entry ∈ entries, f entry.1 = y)
  | [], acc => by simp
  | entry :: rest, acc => by
    obtain ⟨sets, keys⟩ := mem_mergeFold rest (activeMerge acc (f entry.1) entry.2)
    simp only [List.foldl_cons]
    rw [sets, keys, mem_activeMerge]
    have inserted : y ∈ activeMerge acc (f entry.1) entry.2 ↔ f entry.1 = y ∨ y ∈ acc := by
      rw [Laws.State.activeMerge_def, Std.ExtTreeMap.mem_insert, Std.LawfulEqCmp.compare_eq_iff_eq]
    rw [inserted]
    simp only [List.mem_cons, exists_eq_or_imp]
    constructor
    · constructor
      · rintro ((h | h) | h)
        · exact .inr (.inl h)
        · exact .inl h
        · exact .inr (.inr h)
      · rintro (h | h | h)
        · exact .inl (.inr h)
        · exact .inl (.inl h)
        · exact .inr h
    · constructor
      · rintro ((h | h) | h)
        · exact .inr (.inl h)
        · exact .inl h
        · exact .inr (.inr h)
      · rintro (h | h | h)
        · exact .inl (.inr h)
        · exact .inl (.inl h)
        · exact .inr h

open Classical in
/-- **An active index moved at its found entries is the index renamed whole** (`State.renameRecordAt`,
`activeRenamed`), when the renaming fixes every key the found ones leave out. -/
theorem activeMoved_eq {f : ScopeOccurrenceId → ScopeOccurrenceId} {index : ActiveIndex}
    {moved : List (ScopeOccurrenceId × TreeMap Nat Unit compare)} {T : ScopeOccurrenceId → Prop} (on : FoundOn T moved index)
    (fixes : ∀ x ∈ index, ¬ T x → f x = x) :
    moved.foldl (fun active entry => activeMerge active (f entry.1) entry.2)
      (moved.foldl (fun active entry => active.erase entry.1) index) = activeRenamed f index := by
  have entryOf : ∀ {e}, e ∈ moved → T e.1 ∧ index[e.1]? = some e.2 := fun inside => (on.mem _).mp inside
  have movedKey : ∀ y, (∃ e ∈ moved, e.1 = y) ↔ T y ∧ y ∈ index := by
    intro y
    constructor
    · rintro ⟨e, inside, rfl⟩
      exact ⟨(entryOf inside).1, Std.ExtTreeMap.isSome_getElem?_iff_mem.mp (by rw [(entryOf inside).2]; rfl)⟩
    · rintro ⟨t, inside⟩
      exact ⟨(y, index.getD y ∅), (on.mem _).mpr ⟨t, Std.ExtTreeMap.getElem?_eq_some_getD inside⟩, rfl⟩
  have erasedAt : ∀ y, (moved.foldl (fun active entry => active.erase entry.1) index)[y]? =
      if T y ∧ y ∈ index then none else index[y]? := by
    intro y
    rw [eraseFound_getElem?]
    by_cases hit : ∃ e ∈ moved, e.1 = y
    · rw [ite_eq_left hit, ite_eq_left ((movedKey y).mp hit)]
    · rw [ite_eq_right hit, ite_eq_right fun h => hit ((movedKey y).mpr h)]
  have erasedMem : ∀ y, y ∈ moved.foldl (fun active entry => active.erase entry.1) index ↔ ¬ T y ∧ y ∈ index := by
    intro y
    rw [← Std.ExtTreeMap.isSome_getElem?_iff_mem, erasedAt]
    by_cases t : T y
    · by_cases kept : y ∈ index
      · rw [ite_eq_left ⟨t, kept⟩]; simp [t]
      · rw [ite_eq_right fun h => kept h.2, Std.ExtTreeMap.isSome_getElem?_iff_mem]; simp [kept]
    · rw [ite_eq_right fun h => t h.1, Std.ExtTreeMap.isSome_getElem?_iff_mem]; simp [t]
  have erasedGet : ∀ y, (moved.foldl (fun active entry => active.erase entry.1) index).getD y ∅ =
      if T y ∧ y ∈ index then ∅ else index.getD y ∅ := by
    intro y
    rw [Std.ExtTreeMap.getD_eq_getD_getElem?, erasedAt, Std.ExtTreeMap.getD_eq_getD_getElem?]
    split <;> rfl
  apply active_ext
  · intro y
    rw [(mem_mergeFold (item := 0) moved _).2, erasedMem, mem_keys_activeRenamed]
    constructor
    · rintro (⟨t, kept⟩ | ⟨e, inside, rfl⟩)
      · exact ⟨y, kept, fixes y kept t⟩
      · exact ⟨e.1, Std.ExtTreeMap.isSome_getElem?_iff_mem.mp (by rw [(entryOf inside).2]; rfl), rfl⟩
    · rintro ⟨old, kept, rfl⟩
      by_cases t : T old
      · exact .inr ⟨(old, index.getD old ∅), (on.mem _).mpr ⟨t, Std.ExtTreeMap.getElem?_eq_some_getD kept⟩, rfl⟩
      · rw [fixes old kept t]; exact .inl ⟨t, kept⟩
  · intro y item
    rw [(mem_mergeFold (y := y) (item := item) moved _).1, erasedGet, mem_activeRenamed]
    constructor
    · rintro (held | ⟨e, inside, rfl, held⟩)
      · by_cases out : T y ∧ y ∈ index
        · rw [ite_eq_left out] at held; simp at held
        · rw [ite_eq_right out] at held
          have kept := mem_of_mem_activeGetD held
          exact ⟨y, fixes y kept fun t => out ⟨t, kept⟩, held⟩
      · refine ⟨e.1, rfl, ?_⟩
        rw [Std.ExtTreeMap.getD_eq_getD_getElem?, (entryOf inside).2]; exact held
    · rintro ⟨old, rfl, held⟩
      have kept := mem_of_mem_activeGetD held
      by_cases t : T old
      · exact .inr ⟨(old, index.getD old ∅), (on.mem _).mpr ⟨t, Std.ExtTreeMap.getElem?_eq_some_getD kept⟩, rfl, held⟩
      · rw [fixes old kept t]
        refine .inl ?_
        rw [ite_eq_right fun h => t h.1]; exact held

/-- Modifying a map at the keys of a list, each once, modifies it once at each of them. -/
theorem modifyFold_getElem? {β : Type} (g : β → β) (i : Nat) :
    ∀ (L : List (Nat × Unit)) (its : TreeMap Nat β compare), L.Pairwise (fun a b => a.1 ≠ b.1) →
      (L.foldl (fun its p => its.modify p.1 g) its)[i]? = if i ∈ L.map (·.1) then its[i]?.map g else its[i]?
  | [], its, _ => by simp
  | p :: rest, its, distinct => by
    rw [List.pairwise_cons] at distinct
    rw [List.foldl_cons, modifyFold_getElem? g i rest _ distinct.2, Std.ExtTreeMap.getElem?_modify]
    by_cases same : p.1 = i
    · subst same
      have out : p.1 ∉ rest.map (·.1) := fun inside => by
        obtain ⟨q, member, same⟩ := List.mem_map.mp inside
        exact distinct.1 q member same.symm
      simp only [Std.ReflCmp.compare_self, ↓reduceIte, out, List.map_cons, List.mem_cons, true_or]
    · have ne : compare p.1 i ≠ .eq := fun h => same (Std.LawfulEqCmp.eq_of_compare h)
      have ne' : i ≠ p.1 := fun h => same h.symm
      simp only [ne, ↓reduceIte, List.map_cons, List.mem_cons, ne', false_or]

open Classical in
/-- Modifying a map at the item sets of a list, pairwise apart, modifies it once at each item of any of them. -/
theorem modifyFolds_getElem? {κ β : Type} (g : β → β) (i : Nat) :
    ∀ (M : List (κ × TreeMap Nat Unit compare)) (its : TreeMap Nat β compare),
      M.Pairwise (fun a b => ∀ j, j ∈ a.2 → j ∉ b.2) →
      (M.foldl (fun its e => e.2.foldl (fun its item _ => its.modify item g) its) its)[i]? =
        if ∃ e ∈ M, i ∈ e.2 then its[i]?.map g else its[i]?
  | [], its, _ => by simp
  | e :: rest, its, apart => by
    rw [List.pairwise_cons] at apart
    rw [List.foldl_cons, modifyFolds_getElem? g i rest _ apart.2]
    have inner : (e.2.foldl (fun its item _ => its.modify item g) its)[i]? = if i ∈ e.2 then its[i]?.map g else its[i]? := by
      rw [Std.ExtTreeMap.foldl_eq_foldl_toList]
      have distinct : e.2.toList.Pairwise (fun a b => a.1 ≠ b.1) :=
        Std.ExtTreeMap.distinct_keys_toList.imp fun h same => h (by rw [same]; exact Std.ReflCmp.compare_self)
      have keys : i ∈ e.2.toList.map (·.1) ↔ i ∈ e.2 := by
        rw [← Std.ExtTreeMap.mem_keys, ← Std.ExtTreeMap.map_fst_toList_eq_keys]
      rw [modifyFold_getElem? g i _ its distinct]
      simp only [keys]
    rw [inner]
    by_cases here : i ∈ e.2
    · have later : ¬ ∃ e' ∈ rest, i ∈ e'.2 := fun ⟨e', member, there⟩ => apart.1 e' member i here there
      rw [ite_eq_right later, ite_eq_left here, ite_eq_left ⟨e, List.mem_cons_self, here⟩]
    · rw [ite_eq_right here]
      by_cases later : ∃ e' ∈ rest, i ∈ e'.2
      · obtain ⟨e', member, there⟩ := later
        rw [ite_eq_left ⟨e', member, there⟩, ite_eq_left ⟨e', List.mem_cons_of_mem _ member, there⟩]
      · have none : ¬ ∃ e' ∈ e :: rest, i ∈ e'.2 := fun ⟨e', member, there⟩ => by
          rcases List.mem_cons.mp member with rfl | member
          · exact here there
          · exact later ⟨e', member, there⟩
        rw [ite_eq_right later, ite_eq_right none]

/-- **A coherent record's instances moved at its found running-scope entries are its instances renamed whole**
(`State.renameRecordAt`), when the renaming fixes every running scope occurrence the found ones leave out. -/
theorem iterationsMoved_eq {r : Issue → Issue} {v : MultiInstanceRecord} {k : OccurrenceId} (coherent : Coherent (v.asRun k))
    {moved : List (ScopeOccurrenceId × TreeMap Nat Unit compare)} {T : ScopeOccurrenceId → Prop} (on : FoundOn T moved v.active)
    (fixes : ∀ x ∈ v.active, ¬ T x → renameScope r x = x) :
    moved.foldl (fun iterations entry => entry.2.foldl (fun iterations item _ => iterations.modify item (renameIteration r))
      iterations) v.iterations = v.iterations.map fun _ => renameIteration r := by
  have running : ∀ x i, v.iterations[i]? = some (.active x) ↔ i ∈ v.active.getD x ∅ := by
    simpa only [asRun_iterations, asRun_active] using coherent.running
  have runs : ∀ {e}, e ∈ moved → ∀ j, j ∈ e.2 → v.iterations[j]? = some (.active e.1) := fun inside j held => by
    rw [running, Std.ExtTreeMap.getD_eq_getD_getElem?, ((on.mem _).mp inside).2]; exact held
  have apart : moved.Pairwise (fun a b => ∀ j, j ∈ a.2 → j ∉ b.2) :=
    on.nodup.imp_of_mem fun {a b} am bm ne j ja jb => ne <| by
      have same : a.1 = b.1 := by
        have := (runs am j ja).symm.trans (runs bm j jb)
        simpa only [Option.some.injEq, Iteration.active.injEq] using this
      have av := ((on.mem a).mp am).2
      rw [same, ((on.mem b).mp bm).2] at av
      exact Prod.ext same (Option.some.inj av).symm
  apply Std.ExtTreeMap.ext_getElem?
  intro i
  rw [modifyFolds_getElem? _ i moved _ apart, Std.ExtTreeMap.getElem?_map]
  cases found : v.iterations[i]? with
  | none => simp
  | some slot =>
    cases runs_ : slot.runningIn? with
    | some x =>
      obtain rfl := runningIn?_eq.mp runs_
      have held := (running x i).mp found
      have kept := mem_of_mem_activeGetD held
      by_cases t : T x
      · rw [ite_eq_left ⟨(x, v.active.getD x ∅), (on.mem _).mpr ⟨t, Std.ExtTreeMap.getElem?_eq_some_getD kept⟩, held⟩]
      · have none : ¬ ∃ e ∈ moved, i ∈ e.2 := fun ⟨e, member, there⟩ => by
          have := (runs member i there).symm.trans found
          simp only [Option.some.injEq, Iteration.active.injEq] at this
          exact t (this ▸ ((on.mem e).mp member).1)
        rw [ite_eq_right none]
        simp only [Option.map_some, renameIteration_active, fixes x kept t]
    | none => split <;> simp [renameIteration_idle runs_]

/-- The record a body keeps, renamed at the scope occurrences the closure issued. -/
theorem covers_records (settled : SlotsSettled u) :
    ∀ (k : OccurrenceId) v, u.slots.multiInstanceMap[k]? = some v →
      renameRecordAt (commitRenaming schedule start log u) (touchedScopes u.issued) v =
        renamedRecord (commitRenaming schedule start log u) v := by
  intro k v found
  have listed : ∀ x items, v.active[x]? = some items → x.fresh = true → x ∈ touchedScopes u.issued :=
    fun x _ there fresh =>
      issued_listed (active_issued settled found (Std.ExtTreeMap.isSome_getElem?_iff_mem.mp (by rw [there]; rfl))) fresh
  obtain ⟨T, on, outside⟩ := touchedFound_on (touchedScopes u.issued).length listed (touchedScopes_nodup _)
  have run : v.asRun k ∈ u.slots.multiInstances := by
    rw [multiInstances_eq, mem_multiInstanceList]; simpa only [run_occurrence, record_run] using found
  have coherent := settled.coherent _ run
  have fixes : ∀ x ∈ v.active, ¬ T x → renameScope (commitRenaming schedule start log u) x = x := by
    intro x kept out
    obtain ⟨items, there⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.isSome_getElem?_iff_mem.mpr kept)
    exact issued_fixed (active_issued settled found kept) (outside x items there out)
  rw [renameRecordAt_eq, iterationsMoved_eq coherent on fixes, activeMoved_eq on fixes]

/-- The Multi-Instance bodies: one the closure neither issued nor marked holds only committed scope occurrences
(`RenameCovered.touched`), each issued (`Placed`), so the renaming fixes its record; the rest are listed. -/
theorem covers_bodies (counted : CountersFrom start u) (issued : IssuedBelow u) (rooted : Rooted u)
    (settled : SlotsSettled u) (covered : RenameCovered u) :
    TouchedCovers (fun k v => (renameId (commitRenaming schedule start log u) k, renamedRecord (commitRenaming schedule start log u) v))
      (fun body => body.ordinal.isFresh || u.slots.touchedBodies.contains body) (bodyKeys u) u.slots.multiInstanceMap := by
  have run : ∀ {k : OccurrenceId} {v : MultiInstanceRecord}, u.slots.multiInstanceMap[k]? = some v →
      v.asRun k ∈ u.slots.multiInstances := fun found => by
    rw [multiInstances_eq, mem_multiInstanceList]; simpa only [run_occurrence, record_run] using found
  have bodyIssued : ∀ {k : OccurrenceId} {v : MultiInstanceRecord}, u.slots.multiInstanceMap[k]? = some v → OccurrenceIssued u k := fun found => by
    simpa only [run_occurrence] using (settled.bodies _ (run found)).1
  refine ⟨fun k v found moves => ?_, fun k v found moves => ?_, ?_, fun k v k' v' found found' same => ?_⟩
  · simp only [Bool.or_eq_false_iff] at moves
    obtain ⟨committed, unmarked⟩ := moves
    obtain ⟨-, idFix⟩ := renameId_issued (schedule := schedule) (start := start) (log := log) (bodyIssued found) committed
    obtain ⟨scopeFresh, activeFresh⟩ := covered.touched k v found committed unmarked
    have coherent := settled.coherent _ (run found)
    have fixes : ∀ x ∈ v.active, ¬ False → renameScope (commitRenaming schedule start log u) x = x := by
      intro x kept _
      obtain ⟨i, held⟩ := coherent.compact x (by simpa only [asRun_active] using kept)
      have slot := (coherent.running x i).mpr held
      rw [← coherent.getElem?] at slot
      exact issued_fixed ((settled.placed _ (run found) x (List.mem_of_getElem? slot)).1) (activeFresh x kept)
    have none : FoundOn (fun _ => False) ([] : List (ScopeOccurrenceId × TreeMap Nat Unit compare)) v.active :=
      ⟨fun e => by simp, List.nodup_nil⟩
    have iterations : v.iterations.map (fun _ => renameIteration (commitRenaming schedule start log u)) = v.iterations :=
      (iterationsMoved_eq coherent none fixes).symm
    have active : v.active.foldl (fun renamed scope items =>
        activeMerge renamed (renameScope (commitRenaming schedule start log u) scope) items) ∅ = v.active :=
      (activeMoved_eq none fixes).symm
    have scope := standing_fixed (schedule := schedule) (start := start) (log := log) issued
      (covered.bodies k v found).1 scopeFresh
    rw [idFix]
    show (k, { v with scope := _, iterations := _, active := _ }) = (k, v)
    rw [scope, iterations, active]
  · simp only [Bool.or_eq_true] at moves
    cases inBodies : u.slots.touchedBodies.contains k
    · simp only [inBodies, Bool.false_eq_true, or_false] at moves
      refine List.mem_append_right _ (List.mem_filter.mpr ⟨ordinal_listed (bodyIssued found).2 moves, ?_⟩)
      simp only [inBodies, Bool.not_false]
    · exact List.mem_append_left _ (Std.ExtTreeMap.mem_keys.mpr (Std.ExtTreeMap.contains_iff_mem.mp inBodies))
  · refine List.nodup_append.mpr ⟨Std.ExtTreeMap.nodup_keys, (freshOccurrences_nodup _).filter _, fun a am b bm same => ?_⟩
    subst same
    have unmarked := (List.mem_filter.mp bm).2
    rw [Std.ExtTreeMap.contains_iff_mem.mpr (Std.ExtTreeMap.mem_keys.mp am)] at unmarked
    cases unmarked
  · obtain ⟨⟨H, history, held⟩, ordinal⟩ := bodyIssued found
    exact renameId_apart history counted (rooted_parents rooted) held ordinal (bodyIssued found').2
      (body_standing rooted covered found') same

/-- **The touched keys cover every state the commit orders.** -/
theorem covers_of (counted : CountersFrom start u) (issued : IssuedBelow u) (owned : Owned u) (rooted : Rooted u)
    (distinct : Distinct u) (settled : SlotsSettled u) (covered : RenameCovered u) : CommitCovers schedule start log u :=
  ⟨covers_scopes counted issued owned rooted distinct covered, covers_variables counted issued owned rooted,
    covers_occurrences counted issued owned rooted distinct covered, covers_items counted issued owned rooted distinct covered,
    covers_parked counted owned rooted settled, covers_held counted rooted covered,
    covers_bodies counted issued rooted settled covered, covers_records settled⟩

/-- A run's thrower is live, where the trigger index counts the runs. -/
theorem instanceLive_of_run {state : State} (counted : TriggersCounted state.slots.compensation) {run : CompensationRun}
    (member : run ∈ state.slots.compensation.runs) : instanceLive state run.trigger.processInstanceId = true := by
  have present : run.key ∈ state.slots.compensation.runMap.keys :=
    Std.ExtTreeMap.mem_keys.mpr (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [mem_runList.mp member]; rfl))
  have positive : 0 < (state.slots.compensation.runMap.keys.map (·.trigger.processInstanceId)).count
      run.trigger.processInstanceId :=
    List.count_pos_iff.mpr (List.mem_map.mpr ⟨run.key, present, by rw [key_trigger]⟩)
  simp only [Laws.Step.instanceLive_def, Bool.or_eq_true, bne_iff_ne, ne_eq, counted run.trigger.processInstanceId]
  exact .inr (by omega)

/-- The ordered state keeps every counter of a process instance the settled state still names (`pruneLeft_live`). -/
theorem ordered_counts_live {log : RunLog} {state : State} {count : ActivationCount} (member : count ∈ state.counts)
    (live : instanceLive state count.processInstance = true) : count ∈ (ordered log state).counts :=
  mem_counts.mpr (by show (pruneLeft state)[_]? = _; rw [pruneLeft_live live]; exact mem_counts.mp member)

/-- The commit's ordering keeps every run's trigger counted: it keeps the counters of every process instance a run
throws in (`Step.instanceLive`, `pruneLeft_live`) and the issue table. -/
theorem ordered_runTriggers {log : RunLog} {state : State} (triggers : TriggersCounted state.slots.compensation)
    (counted : RunTriggersCounted state) : RunTriggersCounted (ordered log state) := by
  intro run member
  have before := counted run member
  cases activation : (triggerKey run.trigger).activation with
  | committed n =>
    simp only [Counted, activation] at before ⊢
    obtain ⟨count, kept, rest⟩ := before
    refine ⟨count, ordered_counts_live kept ?_, rest⟩
    rw [rest.1]
    exact instanceLive_of_run triggers member
  | fresh unit index => simp only [Counted, activation] at before ⊢; exact before

/-! ## The ordered state -/

/-- The commit's ordering keeps every clause: it keeps every family the clauses read and the issue table, queues
nothing, and keeps the marks unless the closure issued nothing, when no record holds a fresh issue. -/
theorem ordered_covered {state : State} (issued : IssuedBelow state) (settled : SlotsSettled state)
    (covered : RenameCovered state) (triggers : TriggersCounted state.slots.compensation) (keyed : ActivationsKeyed state)
    (quiet : allSignals (ordered log state) = [] ∧ allQueuedTokens (ordered log state) = []) :
    RenameCovered (ordered log state) := by
  have grows : ScopeGrows state (ordered log state) := .of_same rfl rfl (.of_eq rfl)
  have issuedGrows : OccurrenceGrows state (ordered log state) := .of_same rfl rfl rfl (.of_eq rfl)
  have committed : TouchedCommitted (ordered log state).slots.compensation := by
    cases empty : state.issued.isEmpty
    · refine ⟨fun run member unmarked => covered.committed.1 run member ?_, fun k record found unmarked =>
        covered.committed.2 k record found ?_⟩
      · simpa [empty] using unmarked
      · simpa [empty] using unmarked
    · have all := committed_of_empty empty keyed issued settled covered.records covered.runsStanding
        covered.resumesIssued covered.runTriggers
      exact ⟨fun run member _ => all.1 run member, fun k record found _ => all.2 k record found⟩
  refine ⟨covered.scopes, covered.occurrences, fun o member => (covered.continuations o member).grow grows issuedGrows,
    covered.activations, covered.released, covered.itemPositions, covered.items,
    fun k v found => let ⟨same, standing, held⟩ := covered.held k v found; ⟨same, standing, issuedGrows _ held⟩,
    covered.bodies, fun k v found committed unmarked => ?_, fun _ queued => absurd queued (quiet_queued quiet),
    covered.runsStanding, covered.resumesIssued.grow grows fun _ member => member,
    ordered_runTriggers triggers covered.runTriggers,
    covered.records.keep (.of_eq rfl) grows issuedGrows (fun _ member => member) (fun _ _ found => found), committed⟩
  change (if state.issued.isEmpty then ∅ else state.slots.touchedBodies).contains k = false at unmarked
  cases empty : state.issued.isEmpty
  · rw [empty] at unmarked
    exact covered.touched k v found committed unmarked
  · have none : ∀ x, x ∈ standingKeys state → x.fresh = false := fun x standing => by
      cases fresh : x.fresh
      · rfl
      · have listed := standing_listed issued standing fresh
        rw [touchedScopes_empty empty] at listed
        cases listed
    refine ⟨none _ (covered.bodies k v found).1, fun x kept => ?_⟩
    cases fresh : x.fresh
    · rfl
    · have listed := issued_listed (active_issued settled found kept) fresh
      rw [touchedScopes_empty empty] at listed
      cases listed

/-- **The touched keys cover the state the commit orders** from a well-formed settled closure. -/
theorem ordered_covers {program : Program} {start state : State} (formed : WellFormed program state)
    (counted : CountersFrom start state)
    (batches : state.batchSignals = [] ∧ state.batchTokens = [] ∧ state.batchIntents = []) :
    CommitCovers schedule start log (ordered log state) := by
  have facts := ordered_facts log formed counted batches
  have quiet : allSignals (ordered log state) = [] ∧ allQueuedTokens (ordered log state) = [] :=
    ⟨facts.quietSignals, facts.quietTokens⟩
  have keyed : ∀ occurrence, key (ordered log state) occurrence = key state occurrence := fun _ =>
    key_congr (instanceOf_congr (s := state) (t := ordered log state) rfl rfl _)
  have distinct : Distinct (ordered log state) :=
    ⟨formed.distinct.1, formed.distinct.2, formed.distinct.3, by rw [funext keyed]; exact formed.distinct.4⟩
  have grows : ScopeGrows state (ordered log state) := .of_same rfl rfl (.of_eq rfl)
  have issuedGrows : OccurrenceGrows state (ordered log state) := .of_same rfl rfl rfl (.of_eq rfl)
  have noSignal : ∀ signal ∈ allSignals (ordered log state), signal ∈ allSignals state := fun _ member => by
    rw [quiet.1] at member; cases member
  have settled : SlotsSettled (ordered log state) :=
    formed.settled.transport ⟨fun _ member => member, fun _ member => member, fun _ member => member, id, fun _ _ found => found⟩
      issuedGrows grows
      (fun _ member _ => .inl member) (fun _ queued => absurd queued (quiet_queued quiet)) noSignal (fun _ member => .inl member)
  exact covers_of facts.counted facts.issued facts.owned facts.rooted distinct settled
    (ordered_covered formed.issued formed.settled formed.covered formed.triggers formed.activations quiet)

/-- **A commit is the specified one** (`compactSpec`) for a well-formed settled closure. -/
theorem orderJournal_spec {program : Program} {start state : State} {after : State} (formed : WellFormed program state)
    (counted : CountersFrom start state)
    (batches : state.batchSignals = [] ∧ state.batchTokens = [] ∧ state.batchIntents = [])
    (made : orderJournal schedule start (.ok (state, log)) = .ok after) :
    compactSpec schedule start log (ordered log state) = .ok after :=
  orderJournal_of (ordered_covers formed counted batches) made

/-! ## The committed state -/

/-- **The touched keys cover the state a commit leaves**: the ordered state as it is when the closure issued nothing,
and otherwise a state whose issue table is empty, so every key it issued holds committed segments and ordinals, and every
position and activation the commit renamed from a tabled issue is committed (`renamed_issue`). -/
theorem compact_covered {t : State} (ran : compactSpec schedule start log u = .ok t) (counted : CountersFrom start u)
    (issued : IssuedBelow u) (rooted : Rooted u) (covered : RenameCovered u) (issuedAfter : IssuedBelow t)
    (owned : Owned t) (settled : SlotsSettled t) (quiet : allSignals t = [] ∧ allQueuedTokens t = [])
    (triggered : RunTriggersCounted t) (keyed : ActivationsKeyed t)
    (moved : CompensationMoved (commitRenaming schedule start log u) u.slots.compensation) :
    RenameCovered t := by
  rcases compact_cases ran with ⟨_, rfl⟩ | ⟨_, -⟩
  · exact covered
  have empty := compact_issued ran
  have none : ∀ (issue : Issue) (slot : ClaimSlot), t.issued[issue]? = some slot → False := fun _ _ held => by
    rw [empty] at held; simp at held
  have committedOf : ∀ issue : Issue, (∀ unit index, issue = .fresh unit index → False) → issue.isFresh = false :=
    fun issue fresh => by
      cases issue with
      | committed n => exact isFresh_committed n
      | fresh unit index => exact (fresh unit index rfl).elim
  have ordinal : ∀ x, OccurrenceIssued t x → x.ordinal.isFresh = false := fun x xi =>
    committedOf _ fun unit index fresh => none _ _ (xi.2.2.2 unit index fresh)
  have renamed : ∀ issue : Issue, (∀ unit index, issue = .fresh unit index → ∃ slot, u.issued[Issue.fresh unit index]? = some slot) →
      (commitRenaming schedule start log u issue).isFresh = false := fun _ tabled => by
    obtain ⟨n, got⟩ := renamed_issue (schedule := schedule) (start := start) (log := log) tabled
    rw [got]; exact isFresh_committed n
  have activation : ∀ found ∈ t.occurrences, found.activation.isFresh = false := fun found inside => by
    obtain ⟨old, held, rfl⟩ := compact_occurrence_eq ran inside
    exact renamed _ fun unit index same => let ⟨_, tabled⟩ := covered.activations old held unit index same; ⟨_, tabled⟩
  have itemPosition : ∀ item ∈ itemList t.openItems, item.position.isFresh = false := fun item inside => by
    obtain ⟨old, held, rfl⟩ := compact_item ran inside
    exact renamed _ fun unit index same => ⟨_, covered.itemPositions old held unit index same⟩
  have continued : ∀ found ∈ t.occurrences, ContinuationIssued t found.continuation := fun found inside => by
    obtain ⟨old, held, rfl⟩ := compact_occurrence_eq ran inside
    have was := covered.continuations old held
    cases same : old.continuation with
    | flow => rw [Continuation.rekey_flow]; exact .flow
    | multiInstance body =>
      rw [Continuation.rekey_multiInstance]
      exact .multiInstance (compact_occurrenceIssued ran counted (rooted_parents rooted) (was.body body same))
    | compensation run =>
      rw [Continuation.rekey_compensation]
      exact .compensation (compact_scopeIssued ran counted rooted (was.run run same))
  have scopeFresh : ∀ x, ScopeIssued t x → x.fresh = false := fun x xi => by
    cases fresh : x.fresh
    · rfl
    · have listed := issued_listed xi fresh
      rw [touchedScopes_empty (Std.ExtTreeMap.isEmpty_iff.mpr empty)] at listed
      cases listed
  have bodies : ∀ (k : OccurrenceId) v, t.slots.multiInstanceMap[k]? = some v → v.scope ∈ standingKeys t ∧
      ∀ entry ∈ t.scopes, entry.id = v.scope → entry.parent = some k.scope ∧ entry.occurrence = some k :=
      fun k v found => by
    have run : v.asRun k ∈ t.slots.multiInstances := by
      rw [multiInstances_eq, mem_multiInstanceList]; simpa only [run_occurrence, record_run] using found
    obtain ⟨old, held, same⟩ := compact_bodies ran run
    have scope : v.scope = renameScope (commitRenaming schedule start log u) old.scope := by
      have moved := congrArg MultiInstanceRun.scope same
      rw [run_eq] at moved
      exact moved.symm
    have key : k = renameId (commitRenaming schedule start log u) old.occurrence := by
      have moved := congrArg MultiInstanceRun.occurrence same
      rw [run_occurrence] at moved
      exact moved.symm
    obtain ⟨standing, link⟩ := covered.bodies old.occurrence old.asRecord (mem_multiInstanceList.mp held)
    have recorded : old.asRecord.scope = old.scope := by
      have moved := congrArg MultiInstanceRun.scope (run_record old)
      rw [run_eq] at moved
      exact moved
    rw [recorded] at standing link
    obtain ⟨entry, member, named⟩ := List.mem_map.mp standing
    have xi : ScopeIssued u old.scope := named ▸ issued.scopes entry member
    rw [scope, key]
    refine ⟨compact_scopes ran |>.mpr (List.mem_map_of_mem standing), fun body bodyIn bodyNamed =>
      ⟨by rw [renameId_eq]; exact (compact_parented ran counted rooted xi fun e m n => (link e m n).1).2 body bodyIn bodyNamed, ?_⟩⟩
    obtain ⟨was, wasIn, mapped⟩ := compact_scope_of ran bodyIn
    rw [mapped.id] at bodyNamed
    have apart := renameScope_apart counted rooted xi (List.mem_map_of_mem wasIn) bodyNamed.symm
    rw [mapped.occurrence, (link was wasIn apart.symm).2, Option.map_some]
  have standing : RunsStanding t := fun run' member => by
    obtain ⟨run, runIn, rfl⟩ := compact_runs_of ran moved member
    rw [scopeIds, ← standingKeys, compact_scopes ran]
    exact List.mem_map_of_mem (covered.runsStanding run runIn)
  have resumes : ResumesIssued t := fun run' member => by
    obtain ⟨run, runIn, rfl⟩ := compact_runs_of ran moved member
    refine ⟨fun waiting held => ?_, fun code message decided raised => ?_⟩
    · rw [renamedRun_resume] at held
      cases resumed : run.resume with
      | none => simp [resumed] at held
      | some resume =>
        simp only [resumed, Option.map_some, Option.bind_some, suspended_renamed] at held
        obtain ⟨was, wasHeld, rfl⟩ := Option.map_eq_some_iff.mp held
        exact compact_scopeIssued ran counted rooted
          ((covered.resumesIssued run runIn).1 was (by rw [resumed, Option.bind_some]; exact wasHeld))
    · rw [renamedRun_resume] at raised
      obtain ⟨resume, resumed, renamed⟩ := Option.map_eq_some_iff.mp raised
      obtain ⟨old, rfl, -, renamedScope⟩ := Laws.State.renameResume_raises.mp renamed
      rw [← renamedScope]
      exact compact_scopeIssued ran counted rooted ((covered.resumesIssued run runIn).2 code message old resumed)
  have numbered : ∀ activation slot, u.issued[activation]? = some (.activation slot) →
      (commitRenaming schedule start log u activation).isFresh = false :=
    fun activation _ held => renamed activation fun _ _ same => ⟨_, same ▸ held⟩
  have renamedKey : ∀ {k : OccurrenceKey}, KeyTabled u k → KeyTabled t (renameKey (commitRenaming schedule start log u) k) :=
    fun {k} tabled => by
      refine ⟨fun unit index fresh => ?_, by
        rw [renameKey_eq]; exact NameTabled.rename (fun n => commitRenaming_committed start log u n) numbered tabled.2⟩
      have committed := renamed k.activation fun unit index same => let ⟨_, held⟩ := tabled.1 unit index same; ⟨_, held⟩
      simp only [renameKey_eq] at fresh
      rw [fresh, isFresh_fresh] at committed
      cases committed
  have renamedPosition : ∀ {k : Issue}, PositionTabled u k →
      PositionTabled t (commitRenaming schedule start log u k) := compact_positionTabled ran
  have renamedRecord : ∀ {record : Compensable}, RecordTabled u record →
      RecordTabled t (renameCompensable (commitRenaming schedule start log u) record) := fun tabled => by
    rw [renameCompensable_eq]
    refine ⟨compact_scopeIssued ran counted rooted tabled.1, renamedKey tabled.2.1, renamedPosition tabled.2.2.1,
      fun k child found => ?_⟩
    obtain ⟨old, kept, was, more⟩ := renameRecords_of found
    obtain ⟨rfl, rfl⟩ := more
    obtain ⟨position, childTabled⟩ := tabled.2.2.2 old kept was
    rw [renameChild_eq]
    refine ⟨renamedPosition position, renamedKey childTabled.1, renamedPosition childTabled.2.1, fun entry inside => ?_⟩
    obtain ⟨original, member, rfl⟩ := List.mem_map.mp inside
    exact renamedPosition (childTabled.2.2 original member)
  have records : RecordsTabled t t.slots.compensation := ⟨fun k record found => by
      obtain ⟨old, kept, was, more⟩ := compact_retained_of ran moved found
      obtain ⟨rfl, rfl⟩ := more
      exact ⟨renamedPosition (covered.records.retained old kept was).1,
        renamedRecord (covered.records.retained old kept was).2⟩,
    fun run member k record found => by
      obtain ⟨old, was, rfl⟩ := compact_runs_of ran moved member
      obtain ⟨position, kept, held, more⟩ := renamedRun_pending found
      obtain ⟨rfl, rfl⟩ := more
      exact ⟨renamedPosition (covered.records.pending old was position kept held).1,
        renamedRecord (covered.records.pending old was position kept held).2⟩,
    fun run member context record found => by
      obtain ⟨old, was, rfl⟩ := compact_runs_of ran moved member
      obtain ⟨held, kept, runs, more⟩ := renamedRun_running found
      obtain ⟨-, rfl⟩ := more
      exact renamedRecord (covered.records.running old was held kept runs),
    fun run member k inside => by
      obtain ⟨old, was, rfl⟩ := compact_runs_of ran moved member
      obtain ⟨position, joined, rfl⟩ := renameRecords_mem inside
      exact renamedPosition (covered.records.joins old was position joined),
    fun run member k inside => by
      obtain ⟨old, was, rfl⟩ := compact_runs_of ran moved member
      obtain ⟨position, marked, rfl⟩ := renameRecords_mem inside
      exact renamedPosition (covered.records.readied old was position marked),
    fun run member id leave => by
      obtain ⟨old, was, rfl⟩ := compact_runs_of ran moved member
      obtain ⟨left, held, rfl⟩ := Option.map_eq_some_iff.mp leave
      exact compact_occurrenceIssued ran counted (rooted_parents rooted) (covered.records.leaves old was left held)⟩
  have all := committed_of_empty (Std.ExtTreeMap.isEmpty_iff.mpr empty) keyed issuedAfter settled records standing resumes
    triggered
  refine ⟨fun entry inside _ => ⟨committedOf _ fun unit index fresh => none _ _ (issuedAfter.positions entry inside unit index fresh),
      fun owner held => ?_, fun name called => NameTabled.resolved_of_empty empty (issuedAfter.names entry inside name called)⟩,
    fun found inside _ => ⟨committedOf _ fun unit index fresh =>
        let ⟨_, tabled⟩ := issuedAfter.occurrencePositions found inside unit index fresh; none _ _ tabled,
      activation found inside, continuation_committed empty (continued found inside)⟩,
    continued, fun found inside unit index fresh => ?_, fun found inside source named => ?_, fun item inside unit index fresh => ?_,
    fun item inside _ => ⟨itemPosition item inside, fun host attached => ?_⟩, fun k v found => ?_, bodies,
    fun k v found _ _ => ⟨scopeFresh _ ?_, fun x kept => scopeFresh x (active_issued settled found kept)⟩,
    fun _ queued => absurd queued (quiet_queued quiet), standing, resumes, triggered, records,
    ⟨fun run member _ => all.1 run member, fun k record found _ => all.2 k record found⟩⟩
  · obtain ⟨occurrence, present, same, -⟩ := owned.scopeOwners entry inside owner held
    exact ordinal _ (same ▸ issuedAfter.occurrences occurrence present)
  · have committed := activation found inside
    rw [fresh, isFresh_fresh] at committed; cases committed
  · obtain ⟨old, held, rfl⟩ := compact_occurrence_eq ran inside
    obtain ⟨was, wasHeld, rfl⟩ := Option.map_eq_some_iff.mp named
    have committed : (commitRenaming schedule start log u was.activation).isFresh = false :=
      renamed _ fun unit index same => let ⟨_, tabled⟩ := (covered.released old held was wasHeld).2 unit index same; ⟨_, tabled⟩
    refine ⟨fun _ => committed, fun unit index fresh => ?_⟩
    rw [show commitRenaming schedule start log u was.activation = .fresh unit index from fresh, isFresh_fresh] at committed
    cases committed
  · have committed := itemPosition item inside
    rw [fresh, isFresh_fresh] at committed; cases committed
  · obtain ⟨occurrence, present, same, -⟩ := owned.attachments item inside host attached
    exact ordinal _ (same ▸ issuedAfter.occurrences occurrence present)
  · have member : { occurrence := k, scope := v.scope } ∈ t.slots.held := by rw [held_eq, mem_heldList, found]; rfl
    rw [compact_slots ran] at member
    obtain ⟨old, held, same⟩ := renameSlots_held_of member
    simp only [Held.mk.injEq] at same
    obtain ⟨rfl, sameScope⟩ := same
    obtain ⟨w, foundOld, wScope⟩ := Option.map_eq_some_iff.mp (mem_heldList.mp held)
    obtain ⟨scope, standing, xi⟩ := covered.held old.occurrence w foundOld
    refine ⟨by rw [sameScope, ← wScope, scope, renameId_eq], ?_, compact_occurrenceIssued ran counted (rooted_parents rooted) xi⟩
    rw [renameId_eq]
    exact compact_scopes ran |>.mpr (List.mem_map_of_mem standing)
  · obtain ⟨standing, -⟩ := bodies k v found
    obtain ⟨entry, member, named⟩ := List.mem_map.mp standing
    exact named ▸ issuedAfter.scopes entry member

/-- **Multiplicity across the commit** (K0.14): where the closure's touched entries cover the state it renames
(`CommitCovers`, which `ordered_covers` gives the commit), the commit moves each entry of a keyed map to a key no other
entry moves to (`TouchedCovers.apart`, `MovedAt.apart`), so it keeps every map's number of entries. -/
theorem compact_sizes {t : State} (ran : compactSpec schedule start log u = .ok t) (covers : CommitCovers schedule start log u) :
    t.scopeMap.size = u.scopeMap.size ∧ t.variables.size = u.variables.size ∧ t.occurrenceMap.size = u.occurrenceMap.size ∧
      t.openItems.size = u.openItems.size ∧ t.slots.parkedMap.size = u.slots.parkedMap.size ∧
      t.slots.heldMap.size = u.slots.heldMap.size ∧ t.slots.multiInstanceMap.size = u.slots.multiInstanceMap.size := by
  rcases compact_cases ran with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have frame := advance_frame (commitRenaming schedule start log u) (assign schedule start log u).2 (renameState (commitRenaming schedule start log u) (commitPositioning schedule start log u) (commitRekey schedule start log u) u)
  unfold compacted
  rw [frame]
  dsimp only
  rw [renameState_scopes, renameState_variables, renameState_occurrences, renameState_openItems, renameState_slots,
    renameSlots_eq]
  -- Each `size_moved` elaborates without the goal as its expected type (`(e :)`): unifying the goal's fold first leaves
  -- `move` to higher-order unification, which cost about 25 G instructions here (2026-12-06, paired measurement).
  exact ⟨size_refold (by simpa only [renameScopeOccurrence_eq] using covers.scopes.apart),
    (size_moved _ covers.variables.apart :),
    size_refold (by simpa only [renameOccurrence_eq] using covers.occurrences.apart),
    by simpa only [renameOpenItem_eq] using size_moved _ covers.items.apart, (size_moved _ covers.parked.apart :),
    (size_moved _ covers.held.apart :), (size_moved _ covers.bodies.apart :)⟩

/-- **Multiplicity of the compensation runs across the commit** (K0.14): a commit that renames no two runs onto one key
keeps their number (`compact_runs_perm`). -/
theorem compact_runs_size {t : State} (ran : compactSpec schedule start log u = .ok t)
    (moved : CompensationMoved (commitRenaming schedule start log u) u.slots.compensation)
    (apart : ∀ a ∈ u.slots.compensation.runs, ∀ b ∈ u.slots.compensation.runs,
      renameScope (commitRenaming schedule start log u) a.scope = renameScope (commitRenaming schedule start log u) b.scope →
        renameName (commitRenaming schedule start log u) a.trigger = renameName (commitRenaming schedule start log u) b.trigger →
        a.scope = b.scope ∧ a.trigger = b.trigger) :
    t.slots.compensation.runMap.size = u.slots.compensation.runMap.size := by
  have counted := (compact_runs_perm ran moved apart).length_eq
  rwa [List.length_map, runs_eq, runs_eq, length_runList, length_runList] at counted

end Covers

end Kernel.Laws.Step
