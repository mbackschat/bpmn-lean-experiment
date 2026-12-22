module

public import Kernel.Laws.Step.Compacted
public import Kernel.Laws.Step.Activations
public import Kernel.Laws.State
public import Kernel.Laws.Step.Covers
public import Kernel.Laws.Step.RenamedIndexes

/-! # Laws of the step function: occurrence keys and `WellFormed` across the commit (DC12)

The clauses of `Laws.State.WellFormed` that read an occurrence's public key (`Laws.State.key`), whose process instance
`Laws.State.instanceOf_eq` evaluates: a commit renames every scope occurrence with its parent link and keeps every
called instance's identifier, so each standing scope occurrence keeps its process instance (`compact_instanceOf`), and
each occurrence its key. With the clauses of `Kernel.Laws.Step.Compacted`, `WellFormed` holds of every committed closure
(`orderJournal_wellFormed`), which `Kernel.Proofs.Step` gives as `Phases.runOrder`, from the renaming's index laws
(`Kernel.Laws.Step.RenamedIndexes`). Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.Step

variable {schedule : BranchSchedule}

open Kernel Kernel.Step Kernel.Laws.State

/-- A name a standing scope occurrence calls is live, where the called-instance index counts the scope occurrences. -/
theorem instanceLive_of_called {state : State} (indexed : CalledIndexed state) {entry : ScopeOccurrence}
    (member : entry ∈ state.scopes) {name : InstanceName} (called : entry.calledInstance = some name) :
    instanceLive state name = true := by
  have counted : 0 < (state.scopes.flatMap (·.calledInstance.toList)).count name :=
    List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨entry, member, by simp [called]⟩)
  simp only [Laws.Step.instanceLive_def, Bool.or_eq_true, bne_iff_ne, ne_eq, indexed name]
  exact .inl (.inr (by omega))

section Keys

variable {start : State} {log : RunLog} {s t : State}

/-- A process instance reading of the settled state, renamed, is one of the committed state. -/
theorem compact_instanceIn (ran : compactSpec schedule start log s = .ok t) (counted : CountersFrom start s)
    (issued : IssuedBelow s) (rooted : Rooted s) (distinct : (scopeIds s).Nodup) {x : ScopeOccurrenceId} {name : InstanceName} {chain : List ScopeOccurrence} (reading : InstanceIn s x name chain) :
    InstanceIn t (renameScope (commitRenaming schedule start log s) x) (name.rename (commitRenaming schedule start log s))
      (chain.map (renamedScope (commitRenaming schedule start log s))) := by
  obtain ⟨H, history⟩ := historic_of issued rooted
  have fixes : Fixes (commitRenaming schedule start log s) := renameBy_fixes _
  have held : ∀ entry ∈ s.scopes, renamedScope (commitRenaming schedule start log s) entry ∈ t.scopes := fun entry member =>
    compact_scopeRecord_mem ran distinct (standing_apart counted rooted issued) member
  have layered : ∀ entry ∈ s.scopes, Layered entry.id.segments := fun entry member =>
    history.layered _ (history.standing entry member)
  induction reading with
  | called entry name member called => exact .called _ _ (held entry member) (by simp [called])
  | up entry parent name chain member uncalled link _ ih =>
    refine .up _ (renameScope _ parent) _ _ (held entry member) (by simp [uncalled]) ?_ ih
    change (renameScope _ entry.id).parent? = _
    rw [renamed_parent fixes (layered entry member), show entry.id.parent? = some parent from link]
    rfl
  | root entry member uncalled orphan =>
    rw [rename_named, ← (compact_kept ran).instanceId]
    refine .root _ (held entry member) (by simp [uncalled]) ?_
    change (renameScope _ entry.id).parent? = none
    rw [renamed_parent fixes (layered entry member), show entry.id.parent? = none from orphan]
    rfl

/-- **A standing scope occurrence keeps its process instance across the commit, resolved** (KD5). `u` is any well-formed
state with the settled state's scope occurrences and instance, through which `Laws.State.instanceIn_exists` reads it. -/
theorem compact_instanceOf {program : Program} {u : State} (ran : compactSpec schedule start log s = .ok t)
    (counted : CountersFrom start s) (formed : WellFormed program u) (scopeMap : s.scopeMap = u.scopeMap)
    (named : s.instanceId = u.instanceId) (issued : IssuedBelow s) (rooted : Rooted s) (distinct : (scopeIds s).Nodup)
    {x : ScopeOccurrenceId} (present : x ∈ scopeIds s) :
    t.instanceOf (renameScope (commitRenaming schedule start log s) x) = (s.instanceOf x).rename (commitRenaming schedule start log s) := by
  have scopes : s.scopes = u.scopes := scopes_congr scopeMap
  have keyedS : ScopesKeyed s.scopeMap := scopeMap ▸ formed.distinct.scopesKeyed
  obtain ⟨name, chain, reading, rest⟩ := instanceIn_exists formed (by rw [scopeIds, ← scopes]; exact present)
  have nodup := rest.1
  have reading : InstanceIn s x name chain :=
    reading.transport (fun entry inside => by rw [scopes]; exact reading.mem entry inside) named
  have renamedNodup : ((chain.map (renamedScope (commitRenaming schedule start log s))).map (·.id)).Nodup := by
    rw [List.map_map]
    unfold List.Nodup at nodup ⊢
    rw [List.pairwise_map] at nodup ⊢
    refine nodup.imp_of_mem fun {a b} am bm apart same => apart ?_
    exact renameScope_apart counted rooted ((historic_of issued rooted).issued (reading.mem a am))
      (List.mem_map_of_mem (reading.mem b bm)) same
  have rootedAfter := compact_rooted ran issued rooted
  rw [instanceOf_eq keyedS (fun entry member orphan => (rooted.2.1 entry member).mp orphan) reading nodup]
  exact instanceOf_eq
    (compact_scopesKeyed ran keyedS)
    (fun entry member orphan => (rootedAfter.2.1 entry member).mp orphan) (compact_instanceIn ran counted issued rooted distinct reading)
    renamedNodup

/-- An occurrence keeps its public key across the commit. -/
theorem compact_key {program : Program} {u : State} (ran : compactSpec schedule start log s = .ok t) (counted : CountersFrom start s)
    (formed : WellFormed program u) (scopeMap : s.scopeMap = u.scopeMap) (named : s.instanceId = u.instanceId)
    (issued : IssuedBelow s) (owned : Owned s) (rooted : Rooted s) (distinct : (scopeIds s).Nodup)
    {occurrence : Occurrence} (member : occurrence ∈ t.occurrences) :
    ∃ old ∈ s.occurrences, key t occurrence = renameKey (commitRenaming schedule start log s) (key s old) ∧
      occurrence.begun = old.begun := by
  obtain ⟨old, inside, mapped⟩ := compact_occurrence_of ran member
  have scope := mapped.scope
  have element := mapped.element
  have begun := mapped.begun
  have role := mapped.role
  have activation := mapped.activation
  refine ⟨old, inside, ?_, begun⟩
  simp only [key, scope, element, role, activation, renameKey_eq,
    compact_instanceOf ran counted formed scopeMap named issued rooted distinct (owned.occurrenceScopes old inside)]

/-- The ordered state's counters are some of the settled state's (`pruneLeft_sub`). -/
theorem ordered_counts {log : RunLog} {state : State} {count : ActivationCount} (member : count ∈ (ordered log state).counts) :
    count ∈ state.counts :=
  mem_counts.mpr (pruneLeft_sub (mem_counts.mp member))

/-- A commit keeps the called-instance index counted: an empty closure's state as it is, a renamed one shifted at the
entries the closure touched, or recounted (`Laws.State.renameState_called`). -/
theorem compact_called {start : State} {log : RunLog} {s t : State} (ran : compactSpec schedule start log s = .ok t)
    (covers : CommitCovers schedule start log s) (indexed : CalledIndexed s) : CalledIndexed t := by
  rcases compact_cases ran with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact indexed
  have same := advance_frame (commitRenaming schedule start log s) (assign schedule start log s).2
    (renameState (commitRenaming schedule start log s) (commitPositioning schedule start log s) (commitRekey schedule start log s) s)
  unfold compacted
  rw [same]
  exact (renameState_called covers indexed).frame rfl rfl

/-- A standing scope occurrence's process instance is live (`Step.instanceLive`): the process instance, or the one its
instance root calls, so the commit keeps the counters it activates under (DC24). -/
theorem instanceLive_of_instanceOf {state : State} (indexed : CalledIndexed state) (scope : ScopeOccurrenceId)
    {name : InstanceName} (named : name = state.instanceOf scope) : instanceLive state name = true := by
  rw [instanceOf_root] at named
  have self : name = .named state.instanceId → instanceLive state name = true := fun same => by simp [Laws.Step.instanceLive_def, same]
  cases found : state.scopeOf? (state.instanceRoot scope) with
  | none => simp only [found, Option.bind_none, Option.getD_none] at named; exact self named
  | some y =>
    cases called : y.calledInstance with
    | none => simp only [found, called, Option.bind_some, Option.getD_none] at named; exact self named
    | some q =>
      simp only [found, called, Option.bind_some, Option.getD_some] at named
      exact named ▸ instanceLive_of_called indexed (Laws.State.scopeOf?_some found).1 called

/-- A scope occurrence's process instance is live. -/
theorem instanceLive_instanceOf {state : State} (indexed : CalledIndexed state) (scope : ScopeOccurrenceId) :
    instanceLive state (state.instanceOf scope) = true :=
  instanceLive_of_instanceOf indexed scope rfl

/-- The slot a key counts under. -/
abbrev slotOf (key : OccurrenceKey) : ActivationSlot :=
  { processInstance := key.processInstanceId, element := key.element, role := key.role }

/-- A slot counted at least `n`, `n` positive, holds an entry of at least `n`. -/
theorem counted_of_count {u : State} {slot : ActivationSlot} {n : Nat} (positive : 0 < n) (below : n ≤ u.activationCount slot) :
    ∃ count ∈ u.counts, count.processInstance = slot.processInstance ∧ count.element = slot.element ∧
      count.role = slot.role ∧ n ≤ count.count := by
  simp only [Laws.State.activationCount_def, Std.ExtTreeMap.getD_eq_getD_getElem?] at below
  cases found : u.activations[slot]? with
  | none => simp only [found, Option.getD_none] at below; omega
  | some c =>
    simp only [found, Option.getD_some] at below
    exact ⟨⟨slot.processInstance, slot.element, slot.role, c⟩, mem_counts.mpr found, rfl, rfl, rfl, below⟩

/-- The slot a key counts under once the commit resolves its process instance's name. -/
abbrev resolvedSlotOf (r : Issue → Issue) (key : OccurrenceKey) : ActivationSlot :=
  { processInstance := key.processInstanceId.rename r, element := key.element, role := key.role }

/-- A counted key's activation, as the commit renames it: a committed one, under a resolved name, stays at or below
`start`'s counter, a pending one takes an ordinal above the counter of its slot under the resolved name
(`assign_tookActivation`). `u` holds the counters, `s` the same issue table. -/
theorem renamed_cases {u : State} (counters : CountersFrom start u) (keyed : ActivationsKeyed u) (table : u.issued = s.issued)
    (slots : ∀ (issue : Issue) (slot : ActivationSlot), s.issued[issue]? = some (.activation slot) →
      NameTabled s slot.processInstance)
    {key : OccurrenceKey} (counted : Counted u key) :
    (∃ n, key.activation = .committed n ∧ key.processInstanceId.unresolved = false ∧
        n ≤ start.activationCount (slotOf key)) ∨
      (∃ unit index n, key.activation = .fresh unit index ∧
        s.issued[Issue.fresh unit index]? = some (.activation (slotOf key)) ∧
        (assign schedule start log s).1[Issue.fresh unit index]? = some n ∧
        start.activationCount (resolvedSlotOf (commitRenaming schedule start log s) key) < n) := by
  unfold Counted at counted
  split at counted
  · rename_i n activation
    obtain ⟨count, member, named, more⟩ := counted
    obtain ⟨elemented, roled, below⟩ := more
    refine .inl ⟨n, activation, named ▸ keyed.resolved count member, Nat.le_trans below (Nat.le_trans ?_ (counters.activations _))⟩
    have := le_activationCount member
    rw [named, elemented, roled] at this
    exact this
  · rename_i unit index activation
    rw [table] at counted
    obtain ⟨n, m, took, more⟩ := assign_tookActivation (schedule := schedule) (start := start) (log := log) slots counted
    obtain ⟨-, base, -⟩ := more
    refine .inr ⟨unit, index, n, activation, counted, took, ?_⟩
    simp only [slotBase_eq] at base
    simp only [resolvedSlotOf]
    omega

/-- The commit resolves every name a tabled activation's slot holds. -/
theorem tabled_resolved (slots : ∀ (issue : Issue) (slot : ActivationSlot), s.issued[issue]? = some (.activation slot) →
      NameTabled s slot.processInstance)
    {issue : Issue} {slot : ActivationSlot} (held : s.issued[issue]? = some (.activation slot)) :
    (slot.processInstance.rename (commitRenaming schedule start log s)).unresolved = false :=
  (slots issue slot held).rename_resolved (fun n => commitRenaming_committed start log s n) fun activation claimed tabled => by
    obtain ⟨n, renamed⟩ := renamed_issue (schedule := schedule) (start := start) (log := log) (s := s)
      (issue := activation) fun unit index same => ⟨_, same ▸ tabled⟩
    rw [renamed]; exact isFresh_committed n

/-- **The commit's renaming keeps counted keys apart** (KD5), with no premise on the names: two keys it renames alike
share their element, role and resolved name; a committed activation, under a resolved name, stays at or below the
counter of that name's slot, a pending one takes an ordinal above it, and two pending ones of one resolved slot take
different ordinals (`assign_apartActivation`), so they are one issue, of one slot. -/
theorem renameKey_apart {u : State} (counters : CountersFrom start u) (keyed : ActivationsKeyed u) (table : u.issued = s.issued)
    (slots : ∀ (issue : Issue) (slot : ActivationSlot), s.issued[issue]? = some (.activation slot) →
      NameTabled s slot.processInstance)
    {a b : OccurrenceKey} (countedA : Counted u a) (countedB : Counted u b)
    (same : renameKey (commitRenaming schedule start log s) a = renameKey (commitRenaming schedule start log s) b) : a = b := by
  rw [renameKey_eq, renameKey_eq] at same
  have pi : a.processInstanceId.rename (commitRenaming schedule start log s) =
      b.processInstanceId.rename (commitRenaming schedule start log s) := by
    simpa using congrArg OccurrenceKey.processInstanceId same
  have el : a.element = b.element := by simpa using congrArg OccurrenceKey.element same
  have ro : a.role = b.role := by simpa using congrArg OccurrenceKey.role same
  have act : commitRenaming schedule start log s a.activation = commitRenaming schedule start log s b.activation := by
    simpa using congrArg OccurrenceKey.activation same
  have resolvedSame : resolvedSlotOf (commitRenaming schedule start log s) a =
      resolvedSlotOf (commitRenaming schedule start log s) b := by simp only [resolvedSlotOf, pi, el, ro]
  suffices parts : a.processInstanceId = b.processInstanceId ∧ a.activation = b.activation by
    cases a; cases b
    simp only [OccurrenceKey.mk.injEq]
    exact ⟨parts.1, el, parts.2, ro⟩
  simp only [commitRenaming] at act
  rcases renamed_cases (schedule := schedule) (log := log) counters keyed table slots countedA with
    ⟨n, ha, ra, la⟩ | ⟨ua, ia, n, ⟨ha, tabledA, tookA, aboveA⟩⟩ <;>
  rcases renamed_cases (schedule := schedule) (log := log) counters keyed table slots countedB with
    ⟨m, hb, rb, lb⟩ | ⟨ub, ib, m, ⟨hb, tabledB, tookB, aboveB⟩⟩
  · rw [rename_resolved _ ra, rename_resolved _ rb] at pi
    rw [ha, hb] at act ⊢
    exact ⟨pi, by simpa [renameBy_committed] using act⟩
  · rw [ha, hb, renameBy_committed, renameBy_fresh, tookB] at act
    simp only [Option.map_some, Option.getD_some, Issue.committed.injEq] at act
    have home : slotOf a = resolvedSlotOf (commitRenaming schedule start log s) a := by
      simp only [slotOf, resolvedSlotOf, rename_resolved _ ra]
    rw [home, resolvedSame] at la
    omega
  · rw [ha, hb, renameBy_committed, renameBy_fresh, tookA] at act
    simp only [Option.map_some, Option.getD_some, Issue.committed.injEq] at act
    have home : slotOf b = resolvedSlotOf (commitRenaming schedule start log s) b := by
      simp only [slotOf, resolvedSlotOf, rename_resolved _ rb]
    rw [home, ← resolvedSame] at lb
    omega
  · rw [ha, hb, renameBy_fresh, renameBy_fresh, tookA, tookB] at act
    simp only [Option.map_some, Option.getD_some, Issue.committed.injEq] at act
    have issues := assign_apartActivation (schedule := schedule) (start := start) (log := log) slots tabledA tabledB
      (by dsimp only; simp only [resolvedSlotOf] at resolvedSame; rw [resolvedSame])
      (by rw [tookA, tookB, act])
    rw [issues, tabledB] at tabledA
    have slotSame := (ClaimSlot.activation.inj (Option.some.inj tabledA)).symm
    exact ⟨by simpa [slotOf] using congrArg ActivationSlot.processInstance slotSame, by rw [ha, hb, issues]⟩

/-- Only a key itself renames onto a committed key under a resolved name at or below `start`'s counter, with no premise
on the counters of the state `u` that counts the renamed key: a committed activation stays under its resolved name, a
pending one takes an ordinal above `start`'s counter (`assign_tookActivation`). -/
theorem renameKey_onto_committed {u : State} (keyed : ActivationsKeyed u) (table : u.issued = s.issued)
    (slots : ∀ (issue : Issue) (slot : ActivationSlot), s.issued[issue]? = some (.activation slot) →
      NameTabled s slot.processInstance)
    {key target : OccurrenceKey} {m : Nat} (counted : Counted u key) (committed : target.activation = .committed m)
    (resolved : target.processInstanceId.unresolved = false) (below : m ≤ start.activationCount (slotOf target))
    (same : renameKey (commitRenaming schedule start log s) key = target) : key = target := by
  unfold Counted at counted
  split at counted
  · rename_i n activation
    obtain ⟨count, member, named, more⟩ := counted
    obtain ⟨-, -, -⟩ := more
    have fixed : renameKey (commitRenaming schedule start log s) key = key := by
      rw [renameKey_eq, rename_resolved _ (named ▸ keyed.resolved count member), activation]
      simp only [commitRenaming, renameBy_committed]
      rw [← activation]
    rw [← same, fixed]
  · rename_i unit index activation
    rw [table] at counted
    obtain ⟨n, _, took, more⟩ := assign_tookActivation (schedule := schedule) (start := start) (log := log) slots counted
    obtain ⟨-, base, -⟩ := more
    simp only [slotBase_eq] at base
    subst same
    simp only [renameKey_eq, activation, commitRenaming, renameBy_fresh, took, Option.map_some, Option.getD_some,
      Issue.committed.injEq] at committed
    simp only [slotOf, renameKey_eq] at below base
    omega

/-- **A counted key stays counted, renamed, across the commit** where its process instance stays live (K12g): a
committed activation under the raised counter, whose name is resolved (`ActivationsKeyed.resolved`), a pending one
under the slot's last ordinal and its name resolved (`advance_activation`). -/
theorem compact_counted (ran : compactSpec schedule start log s = .ok t) (keyed : ActivationsKeyed s)
    (slots : ∀ (issue : Issue) (slot : ActivationSlot), s.issued[issue]? = some (.activation slot) →
      NameTabled s slot.processInstance) {k : OccurrenceKey}
    (live : instanceLive t (renameKey (commitRenaming schedule start log s) k).processInstanceId = true)
    (held : Counted s k) : Counted t (renameKey (commitRenaming schedule start log s) k) := by
  rcases compact_cases ran with ⟨empty, rfl⟩ | ⟨_, rfl⟩
  · have fixed : renameKey (commitRenaming schedule start log t) k = k := by
      simp [renameKey_eq, commitRenaming_empty (schedule := schedule) (start := start) (log := log) empty, rename_id (commitRenaming_empty (schedule := schedule) (start := start) (log := log) empty)]
    rw [fixed]; exact held
  have raised : ∀ slot, s.activationCount slot ≤ (compacted schedule start log s).activationCount slot := fun slot => by
    have up := (advance_raised (commitRenaming schedule start log s) (assign schedule start log s).2
      (renameState (commitRenaming schedule start log s) (commitPositioning schedule start log s) (commitRekey schedule start log s) s)).activations slot
    have keep : (renameState (commitRenaming schedule start log s) (commitPositioning schedule start log s)
        (commitRekey schedule start log s) s).activationCount slot = s.activationCount slot := by
      simp only [renameState_activations, Laws.State.activationCount_def]
    rw [keep] at up
    rw [compacted_activationCount]
    exact up
  have liveRenamed : instanceLive (renameState (commitRenaming schedule start log s) (commitPositioning schedule start log s)
      (commitRekey schedule start log s) s) (k.processInstanceId.rename (commitRenaming schedule start log s)) = true := by
    rw [← live]
    unfold compacted
    rw [advance_frame]
    simp only [Laws.Step.instanceLive_def, renameKey_eq]
  rw [renameKey_eq]
  unfold Counted at held
  split at held
  · rename_i n activation
    obtain ⟨count, member, named, more⟩ := held
    obtain ⟨elemented, roled, below⟩ := more
    have fixed : k.processInstanceId.rename (commitRenaming schedule start log s) = k.processInstanceId :=
      rename_resolved _ (named ▸ keyed.resolved count member)
    have up := Nat.le_trans (le_activationCount member) (raised _)
    obtain ⟨c, inside, cn, more⟩ := counted_of_count (keyed.positive count member) up
    obtain ⟨ce, cr, cc⟩ := more
    simp only [Counted, activation, renameBy_committed, commitRenaming, fixed]
    exact ⟨c, inside, by rw [cn, named], by rw [ce, elemented], by rw [cr, roled], Nat.le_trans below cc⟩
  · rename_i unit index activation
    obtain ⟨n, m, took, more⟩ := assign_tookActivation (schedule := schedule) (start := start) (log := log) slots held
    obtain ⟨next, base, high⟩ := more
    simp only [slotBase_eq] at base
    have twice : (k.processInstanceId.rename (commitRenaming schedule start log s)).rename (commitRenaming schedule start log s) =
        k.processInstanceId.rename (commitRenaming schedule start log s) :=
      rename_resolved _ (tabled_resolved (schedule := schedule) (start := start) (log := log) slots held)
    have reach := advance_activation (r := commitRenaming schedule start log s) next (by rw [twice]; exact liveRenamed)
    simp only [twice] at reach
    rw [← compacted_activationCount] at reach
    obtain ⟨c, inside, cn, more⟩ := counted_of_count (n := n) (u := compacted schedule start log s) (by omega)
      (Nat.le_trans (by omega) reach)
    obtain ⟨ce, cr, cc⟩ := more
    simp only [Counted, activation, renameBy_fresh, commitRenaming, took, Option.map_some, Option.getD_some]
    exact ⟨c, inside, cn, ce, cr, cc⟩

/-! ## The clauses over occurrence keys -/

/-- An occurrence renamed across the commit publishes its key renamed. -/
theorem compact_key_renamed {program : Program} {u : State} (ran : compactSpec schedule start log s = .ok t)
    (counted : CountersFrom start s) (formed : WellFormed program u) (scopeMap : s.scopeMap = u.scopeMap)
    (named : s.instanceId = u.instanceId) (issued : IssuedBelow s) (owned : Owned s) (rooted : Rooted s)
    (distinct : (scopeIds s).Nodup) : ∀ old ∈ s.occurrences,
      key t (renamedOccurrence (commitRenaming schedule start log s) (commitPositioning schedule start log s) (commitRekey schedule start log s) old) =
        renameKey (commitRenaming schedule start log s) (key s old) :=
  fun old inside => by
    simp only [key, renameKey_eq,
      compact_instanceOf ran counted formed scopeMap named issued rooted distinct (owned.occurrenceScopes old inside)]

/-- **An occurrence the commit does not move keeps its key**: its activation is committed (`RenameCovered`) and counted
under a resolved name (`ActivationsKeyed.resolved`), which the renaming fixes. -/
theorem compact_keyFixed {program : Program} {u : State} (ran : compactSpec schedule start log s = .ok t)
    (counted : CountersFrom start s) (formed : WellFormed program u) (scopeMap : s.scopeMap = u.scopeMap)
    (named : s.instanceId = u.instanceId) (issued : IssuedBelow s) (owned : Owned s) (rooted : Rooted s)
    (distinct : Distinct s) (keyed : ActivationsKeyed s) (occurrences : OccurrencesCounted s) (covered : RenameCovered s)
    (covers : CommitCovers schedule start log s) :
    ∀ (k : OccurrenceId) o, s.occurrenceMap[k]? = some o → k.ordinal.isFresh = false → key t o = key s o := by
  intro k o at_ stable
  have member : o ∈ s.occurrences := mem_occurrenceList.mpr ⟨k, at_⟩
  have sameId : o.id = k := distinct.occurrencesKeyed k o at_
  have stays := congrArg Prod.snd (covers.occurrences.fixes k o at_ stable)
  simp only at stays
  have committed := (covered.occurrences o member (sameId ▸ stable)).2.1
  have held := occurrences o member
  unfold Counted at held
  split at held
  · rename_i n activation
    obtain ⟨count, inside, same, -⟩ := held
    calc key t o = key t (renamedOccurrence (commitRenaming schedule start log s) (commitPositioning schedule start log s)
          (commitRekey schedule start log s) o) := by rw [← renameOccurrence_eq, stays]
      _ = renameKey (commitRenaming schedule start log s) (key s o) :=
          compact_key_renamed ran counted formed scopeMap named issued owned rooted distinct.scopes o member
      _ = key s o := by
          rw [renameKey_eq, rename_resolved _ (same ▸ keyed.resolved count inside), activation]
          simp only [commitRenaming, renameBy_committed]
          rw [← activation]
  · rename_i unit index activation
    simp only [key] at activation
    simp [activation] at committed

/-- **`Distinct.keys` across the commit.** -/
theorem compact_keysDistinct {program : Program} {u : State} (ran : compactSpec schedule start log s = .ok t)
    (counted : CountersFrom start s) (formed : WellFormed program u) (scopeMap : s.scopeMap = u.scopeMap)
    (named : s.instanceId = u.instanceId) (issued : IssuedBelow s) (owned : Owned s) (rooted : Rooted s)
    (distinct : Distinct s) (keyed : ActivationsKeyed s) (occurrences : OccurrencesCounted s) :
    (t.occurrences.map (key t)).Nodup := by
  have renamed := compact_key_renamed ran counted formed scopeMap named issued owned rooted distinct.scopes
  have nodup : t.occurrences.Nodup :=
    Keyed.nodup_of_map (key := Occurrence.id) (occurrenceList_nodup (compact_occurrencesKeyed ran distinct.occurrencesKeyed))
  unfold List.Nodup
  rw [List.pairwise_map]
  refine nodup.imp_of_mem fun {x y} xin yin differ same => differ ?_
  obtain ⟨ox, oxIn, rfl⟩ := compact_occurrenceRecord_of ran xin
  obtain ⟨oy, oyIn, rfl⟩ := compact_occurrenceRecord_of ran yin
  rw [renamed ox oxIn, renamed oy oyIn] at same
  have kept := renameKey_apart (schedule := schedule) (log := log) counted keyed rfl issued.slots (occurrences ox oxIn)
    (occurrences oy oyIn) same
  rw [nodup_map_eq distinct.keys oxIn oyIn kept]

/-- **`OccurrencesCounted` across the commit** (`occurrencesCounted`). -/
theorem compact_occurrencesCounted {program : Program} {u : State} (ran : compactSpec schedule start log s = .ok t)
    (counted : CountersFrom start s) (formed : WellFormed program u) (scopeMap : s.scopeMap = u.scopeMap)
    (named : s.instanceId = u.instanceId) (issued : IssuedBelow s) (owned : Owned s) (rooted : Rooted s)
    (distinct : (scopeIds s).Nodup) (keyed : ActivationsKeyed s) (occurrences : OccurrencesCounted s)
    (covers : CommitCovers schedule start log s) (called : CalledIndexed s) : OccurrencesCounted t := by
  intro occurrence member
  obtain ⟨old, inside, same, -⟩ := compact_key ran counted formed scopeMap named issued owned rooted distinct member
  rw [same]
  exact compact_counted ran keyed issued.slots
    (by rw [← same]; exact instanceLive_instanceOf (compact_called ran covers called) occurrence.scope)
    (occurrences old inside)

/-- **`ReservationsUnstarted` across the commit** (`reservations`). -/
theorem compact_reservations (ran : compactSpec schedule start log s = .ok t) (none : starts s = []) :
    ReservationsUnstarted t := by
  intro occurrence member unbegun fact started
  have recorded : fact.occurrence ∈ (starts s).map (·.occurrence) := by
    rw [← compact_starts ran]; exact List.mem_map_of_mem (f := StartedFact.occurrence) started
  rw [none] at recorded; cases recorded

/-- The commit renames no two compensation runs onto one key: their scope occurrences stand (`RunsStanding`) and their
triggers are counted (`RunTriggersCounted`), which the renaming keeps apart (`renameScope_apart`, `renameKey_apart`). -/
theorem runs_renamed_apart (counted : CountersFrom start s) (keyed : ActivationsKeyed s) (issued : IssuedBelow s)
    (rooted : Rooted s) (covered : RenameCovered s) :
    ∀ a ∈ s.slots.compensation.runs, ∀ b ∈ s.slots.compensation.runs,
      renameScope (commitRenaming schedule start log s) a.scope = renameScope (commitRenaming schedule start log s) b.scope →
      renameName (commitRenaming schedule start log s) a.trigger = renameName (commitRenaming schedule start log s) b.trigger →
      a.scope = b.scope ∧ a.trigger = b.trigger := by
  intro a aIn b bIn scopes triggers
  obtain ⟨entry, present, named⟩ := List.mem_map.mp (covered.runsStanding a aIn)
  refine ⟨renameScope_apart counted rooted (named ▸ issued.scopes entry present) (covered.runsStanding b bIn) scopes,
    triggerKey_inj (renameKey_apart (schedule := schedule) (log := log) (u := s) counted keyed rfl issued.slots
      (covered.runTriggers a aIn) (covered.runTriggers b bIn) (by
        simpa [renameKey_eq, renameName_eq, triggerKey] using congrArg triggerKey triggers))⟩

/-- **The commit's renaming keeps tabled positions apart** (DC13): a committed one stays below the closure's counter,
which is at or below the counter the commit numbers fresh ones from (`CountersFrom.positions`), and two fresh ones take
different ordinals (`assign_apart`). -/
theorem position_apart (counters : CountersFrom start s) {a b : Issue} (tabledA : PositionTabled s a)
    (tabledB : PositionTabled s b)
    (same : commitRenaming schedule start log s a = commitRenaming schedule start log s b) : a = b := by
  have low : ∀ {n unit index}, n < s.nextOrder → s.issued[Issue.fresh unit index]? = some .position →
      commitRenaming schedule start log s (.committed n) ≠ commitRenaming schedule start log s (.fresh unit index) :=
    fun {n unit index} below tabled hit => by
      obtain ⟨m, -, renamed, above⟩ := position_renamed (schedule := schedule) (log := log) tabled
      rw [renamed, commitRenaming_committed, Issue.committed.injEq] at hit
      exact absurd (hit ▸ Nat.lt_of_lt_of_le below counters.positions) (Nat.not_lt.mpr above)
  match a, b, tabledA, tabledB with
  | .committed n, .committed m, _, _ => simpa using same
  | .committed n, .fresh unit index, below, tabled => exact absurd same (low below tabled)
  | .fresh unit index, .committed n, tabled, below => exact absurd same.symm (low below tabled)
  | .fresh unit index, .fresh unit' index', one, two =>
    obtain ⟨n, found, renamed, -⟩ := position_renamed (schedule := schedule) (log := log) one
    obtain ⟨n', found', renamed', -⟩ := position_renamed (schedule := schedule) (log := log) two
    rw [renamed, renamed', Issue.committed.injEq] at same
    exact assign_apart one two (fun _ held => nomatch held) (by rw [found, found', same])

/-- **The commit moves the compensation as it would move every run and record** (`CompensationMoved`): what the closure
did not mark holds no fresh issue (`TouchedCommitted`) and was issued (`RecordsTabled`, `RunsStanding`, `ResumesIssued`,
`SlotsSettled`), so the renaming fixes it; the marks list the rest, and the renaming keeps the run keys apart. -/
theorem compensation_moved (counted : CountersFrom start s) (keyed : ActivationsKeyed s) (issued : IssuedBelow s)
    (rooted : Rooted s) (covered : RenameCovered s) (settled : SlotsSettled s) :
    CompensationMoved (commitRenaming schedule start log s) s.slots.compensation := by
  have fixes : Fixes (commitRenaming schedule start log s) := fun n => commitRenaming_committed start log s n
  have scope : ∀ {x}, ScopeIssued s x → x.fresh = false → renameScope (commitRenaming schedule start log s) x = x :=
    fun xi committed => issued_fixed (schedule := schedule) (start := start) (log := log) xi committed
  have key : ∀ {k : OccurrenceKey}, KeyCommitted k → renameKey (commitRenaming schedule start log s) k = k :=
    fun {k} committed => by
      rw [renameKey_eq, rename_committed fixes committed.1, rename_resolved _ committed.2]
  have position : ∀ {k : Issue}, k.isFresh = false → commitRenaming schedule start log s k = k := fun {k} committed => by
    cases k with
    | committed n => exact fixes n
    | fresh unit index => rw [isFresh_fresh] at committed; cases committed
  have record : ∀ {r : Compensable}, RecordTabled s r → RecordCommitted r →
      renameCompensable (commitRenaming schedule start log s) r = r := fun {r} tabled committed => by
    have children : renameRecords (commitRenaming schedule start log s) (renameChild (commitRenaming schedule start log s))
        r.children = r.children := renameRecords_fixed fun k child found => by
      obtain ⟨keyC, childC⟩ := committed.2.2.2 k child found
      have group : child.group.map (commitRenaming schedule start log s) = child.group := by
        conv => rhs; rw [← List.map_id child.group]
        exact List.map_congr_left fun entry inside => position (childC.2.2 entry inside)
      refine ⟨position keyC, ?_⟩
      rw [renameChild_eq, key childC.1, position childC.2.1, group]
    rw [renameCompensable_eq, scope tabled.1 committed.1, key committed.2.1, position committed.2.2.1, children]
  have runFixed : ∀ run ∈ s.slots.compensation.runs, RunCommitted run →
      renamedRun (commitRenaming schedule start log s) run = run := fun run member committed => by
    obtain ⟨scopeC, triggerC, pendingC, rest⟩ := committed
    obtain ⟨runningC, joinsC, readiedC, further⟩ := rest
    obtain ⟨leaveC, completeC, occurC, raiseC⟩ := further
    have placed := settled.runsPlaced run member
    obtain ⟨entry, present, named⟩ := List.mem_map.mp (covered.runsStanding run member)
    have scopeEq := scope (named ▸ issued.scopes entry present) scopeC
    have triggerEq : renameName (commitRenaming schedule start log s) run.trigger = run.trigger := by
      have moved : triggerKey (renameName (commitRenaming schedule start log s) run.trigger) =
          renameKey (commitRenaming schedule start log s) (triggerKey run.trigger) := by
        simp [renameKey_eq, renameName_eq, triggerKey]
      exact triggerKey_inj (moved.trans (key triggerC))
    have pendingEq : renameRecords (commitRenaming schedule start log s) (renameCompensable (commitRenaming schedule start log s))
        run.pending = run.pending := renameRecords_fixed fun k r found =>
      ⟨position (pendingC k r found).1, record (covered.records.pending run member k r found).2 (pendingC k r found).2⟩
    have runningEq : run.running.foldl (fun renamed context record =>
        renamed.insert (renameScope (commitRenaming schedule start log s) context)
          (renameCompensable (commitRenaming schedule start log s) record)) ∅ = run.running := by
      rw [← Keyed.moveAll_def (fun context record => (renameScope (commitRenaming schedule start log s) context,
        renameCompensable (commitRenaming schedule start log s) record))]
      refine Keyed.moveAll_self fun context r found => ?_
      obtain ⟨contextC, recordC⟩ := runningC context r found
      have issuedContext := (placed context (Std.ExtTreeMap.mem_keys.mpr (Std.ExtTreeMap.mem_iff_contains.mpr
        (Std.ExtTreeMap.contains_eq_isSome_getElem?.trans (by rw [found]; rfl))))).1
      rw [scope issuedContext contextC, record (covered.records.running run member context r found) recordC]
    have marksEq : ∀ {α : Type} (marks : Records α), (∀ k, k ∈ marks → k.isFresh = false) →
        renameRecords (commitRenaming schedule start log s) id marks = marks := fun marks committedMarks =>
      renameRecords_fixed fun k _ found => ⟨position (committedMarks k
        (Std.ExtTreeMap.isSome_getElem?_iff_mem.mp (by rw [found]; rfl))), rfl⟩
    have leaveEq : run.leave.map (renameId (commitRenaming schedule start log s)) = run.leave := by
      cases left : run.leave with
      | none => rfl
      | some id =>
        simp only [Option.map_some, (renameId_issued (schedule := schedule) (start := start) (log := log)
          (covered.records.leaves run member id left) (leaveC id left)).2]
    have resumeEq : run.resume.map (renameResume (commitRenaming schedule start log s)) = run.resume := by
      cases resumed : run.resume with
      | none => rfl
      | some resume =>
        exact congrArg some (renameResume_fixed
          (fun id exit completes => (renameId_issued (schedule := schedule) (start := start) (log := log)
            (settled.resumed run member id exit (completes ▸ resumed)).1 (completeC id exit (completes ▸ resumed))).2)
          (fun element at_ exit occurs => scope ((covered.resumesIssued run member).1 ⟨element, at_, exit⟩
            (by rw [resumed, occurs, Option.bind_some, Laws.State.suspended?_occur])) (occurC element at_ exit (occurs ▸ resumed)))
          fun code message decided raises => scope ((covered.resumesIssued run member).2 code message decided
            (raises ▸ resumed)) (raiseC code message decided (raises ▸ resumed)))
    have endEq : renameRunEnd (commitRenaming schedule start log s) run.onEnd = run.onEnd := by
      cases ended : run.onEnd with
      | group => exact renameRunEnd_group _
      | resume waiting =>
        simp only [CompensationRun.resume, ended, RunEnd.resume?] at resumeEq
        rw [renameRunEnd_resume, resumeEq]
    simp only [renamedRun, scopeEq, triggerEq, pendingEq, runningEq, leaveEq, endEq, marksEq _ joinsC,
      marksEq _ readiedC]
  have entry : ∀ {k : RunKey} {v : RunRecord}, s.slots.compensation.runMap[k]? = some v →
      v.toRun k ∈ s.slots.compensation.runs := fun found => by
    rw [runs_eq]; exact mem_runList.mpr (by simpa only [key_toRun, toRecord_toRun] using found)
  refine ⟨⟨fun k v found unmarked => ?_, fun k _ _ marked => Std.ExtTreeMap.mem_keys.mpr
      (Std.ExtTreeMap.contains_iff_mem.mp marked), Std.ExtTreeMap.nodup_keys, fun k v k' v' found found' same => ?_⟩,
    ⟨fun k r found unmarked => by
        obtain ⟨keyC, recordC⟩ := covered.committed.2 k r found unmarked
        rw [retainedMove, position keyC, record (covered.records.retained k r found).2 recordC],
      fun k _ _ marked => Std.ExtTreeMap.mem_keys.mpr (Std.ExtTreeMap.contains_iff_mem.mp marked),
      Std.ExtTreeMap.nodup_keys,
      fun k v k' v' found found' same => position_apart counted (covered.records.retained k v found).1
        (covered.records.retained k' v' found').1 same⟩⟩
  · have fixed := runFixed _ (entry found) (covered.committed.1 _ (entry found) (by rwa [key_toRun]))
    rw [runMove_toRun, fixed, key_toRun, toRecord_toRun]
  · rw [runMove_toRun, runMove_toRun] at same
    obtain ⟨scopes, triggers⟩ := runs_renamed_apart (schedule := schedule) (log := log) counted keyed issued rooted covered
      _ (entry found) _ (entry found') (by simpa only [renamedRun, key_mk, scope_toRun] using congrArg RunKey.scope same)
      (by simpa only [renamedRun, key_mk, trigger_toRun] using congrArg RunKey.trigger same)
    rw [← key_toRun v k, ← key_toRun v' k', key_mk, key_mk, scopes, triggers]

/-- **`RunTriggersCounted` across the commit**: the commit keeps the counters of every instance a run throws in
(`Step.instanceLive`), so a run's renamed trigger stays counted. -/
theorem compact_runTriggers (ran : compactSpec schedule start log s = .ok t) (keyed : ActivationsKeyed s)
    (issued : IssuedBelow s) (triggers : TriggersCounted s.slots.compensation) (counted : RunTriggersCounted s)
    (moved : CompensationMoved (commitRenaming schedule start log s) s.slots.compensation) :
    RunTriggersCounted t := by
  intro run member
  have live := instanceLive_of_run (compact_triggers ran triggers) member
  obtain ⟨old, oldIn, rfl⟩ := compact_runs_of ran moved member
  have renamed : triggerKey (renamedRun (commitRenaming schedule start log s) old).trigger =
      renameKey (commitRenaming schedule start log s) (triggerKey old.trigger) := by
    simp [renameKey_eq, renameName_eq, triggerKey]
  rw [renamed]
  exact compact_counted ran keyed issued.slots (by rw [← renamed]; exact live) (counted old oldIn)

/-- The instance slot at a standing scope occurrence's renamed key after a commit is the one at its key before: the
renaming moves each slot with its root (`InstancesStand`) and keeps standing keys apart (`standing_apart`). -/
theorem compact_instanceAt (ran : compactSpec schedule start log s = .ok t) (counted : CountersFrom start s)
    (issued : IssuedBelow s) (rooted : Rooted s) (stand : InstancesStand s) {x : ScopeOccurrenceId}
    (standing : x ∈ standingKeys s) :
    t.slots.instances[renameScope (commitRenaming schedule start log s) x]? = s.slots.instances[x]? := by
  rcases compact_instances ran with ⟨same, rfl⟩ | moved
  · rw [renameScope_id same]
  have covers := covers_instances (schedule := schedule) (start := start) (log := log) counted issued rooted stand
  rw [moved, renameInstances_eq, covers.movedAt.moveFound_eq rfl]
  cases found : s.slots.instances[x]? with
  | some v => exact (Keyed.moveAll_getElem? covers.apart _ v).mpr ⟨(x, v), found, rfl⟩
  | none =>
    cases there : (moveAll (fun k v => (renameScope (commitRenaming schedule start log s) k, v))
        s.slots.instances)[renameScope (commitRenaming schedule start log s) x]? with
    | none => rfl
    | some v =>
      obtain ⟨e, held, named⟩ := (Keyed.moveAll_getElem? covers.apart _ v).mp there
      have same := standing_apart counted rooted issued _ (stand _ _ held) _ standing (congrArg Prod.fst named)
      rw [same, found] at held
      cases held

/-- An instance slot a commit leaves is keyed by a standing scope occurrence: the renaming moves each with its root. -/
theorem compact_instancesStand (ran : compactSpec schedule start log s = .ok t) (counted : CountersFrom start s)
    (issued : IssuedBelow s) (rooted : Rooted s) (stand : InstancesStand s) : InstancesStand t := by
  intro k v found
  rcases compact_instances ran with ⟨_, rfl⟩ | moved
  · exact stand k v found
  have covers := covers_instances (schedule := schedule) (start := start) (log := log) counted issued rooted stand
  rw [moved, renameInstances_eq, covers.movedAt.moveFound_eq rfl] at found
  obtain ⟨e, held, named⟩ := Keyed.moveAll_getElem?_of found
  have same : renameScope (commitRenaming schedule start log s) e.1 = k := congrArg Prod.fst named
  rw [← same]
  exact (compact_scopes ran).mpr (List.mem_map_of_mem (stand e.1 e.2 held))

/-- What a renamed scope occurrence declares is what it declared: renaming keeps its element, whether it is a called
root, and its instance slot. -/
theorem childrenOf_renamed {s t : State} {program : Program} {x y : ScopeOccurrenceId} {old entry : ScopeOccurrence}
    (was : s.scopeOf? x = some old) (now : t.scopeOf? y = some entry) (element : entry.element = old.element)
    (called : entry.calledInstance.isSome = old.calledInstance.isSome)
    (slot : t.slots.instances[y]? = s.slots.instances[x]?) : declaredAt program t y = declaredAt program s x := by
  rw [← childrenOf_declaredAt, ← childrenOf_declaredAt, childrenOf_eq, childrenOf_eq, was, now, slot]
  simp only [Option.bind_some, element]
  cases a : entry.calledInstance <;> cases b : old.calledInstance <;> simp only [a, b, Option.isSome_none,
    Option.isSome_some, Bool.false_eq_true, Bool.true_eq_false] at called ⊢ <;>
    cases s.slots.instances[x]?.bind (·.definition) <;> rfl

/-- **`StartsPlaced` across the commit**: an item's scope occurrence and the instance slot there move together under
the renaming (`compact_instanceAt`). -/
theorem compact_startsPlaced {program : Program} (ran : compactSpec schedule start log s = .ok t)
    (counted : CountersFrom start s) (issued : IssuedBelow s) (owned : Owned s) (rooted : Rooted s) (distinct : Distinct s)
    (stand : InstancesStand s) (placed : StartsPlaced program s) : StartsPlaced program t := by
  intro item member site
  obtain ⟨old, inside, rfl⟩ := compact_item ran member
  have oldSite : old.site = .start := (Laws.State.mapHost_eq_start _ _).mp site
  obtain ⟨entry, entryIn, named⟩ := List.mem_map.mp (owned.itemScopes old inside)
  have kept := compact_scopeRecord_mem ran (scopeList_nodup distinct.scopesKeyed) (standing_apart counted rooted issued) entryIn
  have children : declaredAt program t (renameScope (commitRenaming schedule start log s) entry.id) =
      declaredAt program s entry.id :=
    childrenOf_renamed (scopeOf?_of_mem distinct.scopesKeyed entryIn)
      (scopeOf?_of_mem (compact_scopesKeyed ran distinct.scopesKeyed) kept) rfl (by simp only [Option.isSome_map])
      (compact_instanceAt ran counted issued rooted stand (List.mem_map_of_mem entryIn))
  simp only
  rw [← named, children, named]
  exact placed old inside oldSite

end Keys

/-! ## `WellFormed` across the commit -/

/-- The ordered state keeps one counter per process instance, element and role: its counters are some of the settled
state's. -/
theorem ordered_activations {log : RunLog} {state : State} (keyed : ActivationsKeyed state) :
    ActivationsKeyed (ordered log state) :=
  ⟨fun count member => keyed.positive count (ordered_counts member),
    fun count member => keyed.resolved count (ordered_counts member)⟩

/-- Every occurrence's activation stays counted in the ordered state: its counter names the process instance its scope
occurrence stands in, which the commit keeps (`instanceLive_of_instanceOf`). -/
theorem ordered_counted {log : RunLog} {state : State} (counted : OccurrencesCounted state) (indexed : CalledIndexed state) :
    ∀ occurrence ∈ state.occurrences, Counted (ordered log state) (key state occurrence) := by
  intro occurrence member
  have held := counted occurrence member
  cases activation : occurrence.activation with
  | committed n =>
    simp only [Counted, key, activation] at held ⊢
    obtain ⟨count, held, rest⟩ := held
    exact ⟨count, ordered_counts_live held (instanceLive_of_instanceOf indexed occurrence.scope rest.1), rest⟩
  | fresh unit index => simp only [Counted, key, activation] at held ⊢; exact held

/-- A commit keeps the index counted: an empty closure's state as it is, a renamed one shifted at the entries the
closure touched, or recounted (`Laws.State.renameState_busy`). -/
theorem compact_busy {start : State} {log : RunLog} {s t : State} (ran : compactSpec schedule start log s = .ok t)
    (covers : CommitCovers schedule start log s) (counted : BusyCounted s) : BusyCounted t := by
  rcases compact_cases ran with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact counted
  have same := advance_frame (commitRenaming schedule start log s) (assign schedule start log s).2
    (renameState (commitRenaming schedule start log s) (commitPositioning schedule start log s) (commitRekey schedule start log s) s)
  unfold compacted
  rw [same]
  exact (renameState_busy covers counted).frame rfl (busyScopes_congr rfl rfl rfl rfl rfl)

theorem compact_busyCompact {start : State} {log : RunLog} {s t : State} (ran : compactSpec schedule start log s = .ok t)
    (compact : BusyCompact s) : BusyCompact t := by
  rcases compact_cases ran with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact compact
  have same := advance_frame (commitRenaming schedule start log s) (assign schedule start log s).2
    (renameState (commitRenaming schedule start log s) (commitPositioning schedule start log s) (commitRekey schedule start log s) s)
  unfold compacted
  rw [same]
  exact renameState_busyCompact compact

theorem compact_indexes {start : State} {log : RunLog} {s t : State} (ran : compactSpec schedule start log s = .ok t)
    (compact : IndexesCompact s) : IndexesCompact t := by
  rcases compact_cases ran with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact compact
  have same := advance_frame (commitRenaming schedule start log s) (assign schedule start log s).2
    (renameState (commitRenaming schedule start log s) (commitPositioning schedule start log s) (commitRekey schedule start log s) s)
  unfold compacted
  rw [same]
  exact ⟨by rw [renameState_eq]; exact compact.tokensIn, renameState_calledCompact compact.calledIn,
    by rw [renameState_eq]; exact compact.offerRounds⟩

/-- A commit keeps the reach index counted: an empty closure's state as it is, a renamed one shifted or recounted
(`Laws.State.renameState_reach`). -/
theorem compact_reachCounted {start : State} {log : RunLog} {s t : State} (ran : compactSpec schedule start log s = .ok t)
    (covers : CommitCovers schedule start log s) (counted : ReachCounted s) : ReachCounted t := by
  rcases compact_cases ran with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact counted
  have same := advance_frame (commitRenaming schedule start log s) (assign schedule start log s).2
    (renameState (commitRenaming schedule start log s) (commitPositioning schedule start log s) (commitRekey schedule start log s) s)
  unfold compacted
  rw [same]
  exact (renameState_reach covers counted).kept rfl rfl rfl rfl rfl rfl

/-- Compaction moves no token and leaves the token index alone. -/
theorem compact_tokensIn {start : State} {log : RunLog} {s t : State} (ran : compactSpec schedule start log s = .ok t)
    (indexed : TokensIndexed s) : TokensIndexed t := by
  rcases compact_cases ran with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact indexed
  have frame := advance_frame (commitRenaming schedule start log s) (assign schedule start log s).2 (renameState (commitRenaming schedule start log s) (commitPositioning schedule start log s) (commitRekey schedule start log s) s)
  unfold compacted
  rw [frame, renameState_eq]
  exact indexed

/-- A commit keeps the owner index coherent: an empty closure's state as it is, a renamed one with the index moved at
the entries the closure touched, or rebuilt (`Laws.State.renameState_owners`). -/
theorem compact_owners {start : State} {log : RunLog} {s t : State} (ran : compactSpec schedule start log s = .ok t)
    (covers : CommitCovers schedule start log s) (keyed : ScopesKeyed s.scopeMap) (indexed : OwnersIndexed s) :
    OwnersIndexed t := by
  rcases compact_cases ran with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact indexed
  have frame := advance_frame (commitRenaming schedule start log s) (assign schedule start log s).2 (renameState (commitRenaming schedule start log s) (commitPositioning schedule start log s) (commitRekey schedule start log s) s)
  unfold compacted
  rw [frame]
  exact renameState_owners covers keyed indexed

/-- A commit keeps the attachment index coherent: an empty closure's state as it is, a renamed one with the index
moved at the entries the closure touched, or rebuilt (`Laws.State.renameState_attached`). -/
theorem compact_attached {start : State} {log : RunLog} {s t : State} (ran : compactSpec schedule start log s = .ok t)
    (covers : CommitCovers schedule start log s) (keyed : KeyedBy s.openItems) (indexed : AttachedIndexed s) :
    AttachedIndexed t := by
  rcases compact_cases ran with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact indexed
  have frame := advance_frame (commitRenaming schedule start log s) (assign schedule start log s).2 (renameState (commitRenaming schedule start log s) (commitPositioning schedule start log s) (commitRekey schedule start log s) s)
  unfold compacted
  rw [frame]
  exact renameState_attached covers keyed indexed

/-- A commit keeps the element index coherent, as it keeps the attachment index (`compact_attached`). -/
theorem compact_elements {start : State} {log : RunLog} {s t : State} (ran : compactSpec schedule start log s = .ok t)
    (covers : CommitCovers schedule start log s) (keyed : KeyedBy s.openItems) (indexed : ElementsIndexed s) :
    ElementsIndexed t := by
  rcases compact_cases ran with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact indexed
  have frame := advance_frame (commitRenaming schedule start log s) (assign schedule start log s).2 (renameState (commitRenaming schedule start log s) (commitPositioning schedule start log s) (commitRekey schedule start log s) s)
  unfold compacted
  rw [frame]
  exact renameState_elements covers keyed indexed

/-- A commit keeps the reference index coherent wherever the renamed state's keys are apart and the occurrences it does
not move keep their keys (`compact_keyFixed`). -/
theorem compact_refs {start : State} {log : RunLog} {s t : State} (ran : compactSpec schedule start log s = .ok t)
    (covers : CommitCovers schedule start log s) (indexed : RefsIndexed s) (apart : KeysApart (key s) s.occurrenceMap)
    (after : Distinct t) (fixed : ∀ (k : OccurrenceId) o, s.occurrenceMap[k]? = some o → k.ordinal.isFresh = false → key t o = key s o) :
    RefsIndexed t := by
  rcases compact_cases ran with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact indexed
  have frame := advance_frame (commitRenaming schedule start log s) (assign schedule start log s).2
    (renameState (commitRenaming schedule start log s) (commitPositioning schedule start log s) (commitRekey schedule start log s) s)
  have keys : key (compacted schedule start log s) =
      key (renameState (commitRenaming schedule start log s) (commitPositioning schedule start log s) (commitRekey schedule start log s) s) := by
    rw [key_in, key_in]; unfold compacted; rw [frame]
  have occurrences : (compacted schedule start log s).occurrenceMap =
      (renameState (commitRenaming schedule start log s) (commitPositioning schedule start log s) (commitRekey schedule start log s) s).occurrenceMap := by
    unfold compacted; rw [frame]
  have refs : (compacted schedule start log s).refs =
      (renameState (commitRenaming schedule start log s) (commitPositioning schedule start log s) (commitRekey schedule start log s) s).refs := by
    unfold compacted; rw [frame]
  have keyedAfter := after.occurrencesKeyed
  have apartAfter := after.apart
  rw [keys, occurrences] at apartAfter
  rw [occurrences] at keyedAfter
  rw [keys] at fixed
  exact (renameState_refs covers indexed apart keyedAfter apartAfter fixed).frame refs occurrences fun o _ => congrFun keys o

/-- **The commit of a well-formed settled closure moves its compensation** as it would move every run and record
(`compensation_moved` over the ordered state). -/
theorem ordered_moved {program : Program} {start state : State} {log : RunLog} (formed : WellFormed program state)
    (counted : CountersFrom start state) (batches : state.batchSignals = [] ∧ state.batchTokens = [] ∧ state.batchIntents = []) :
    CompensationMoved (commitRenaming schedule start log (ordered log state)) (ordered log state).slots.compensation := by
  have facts := ordered_facts log formed counted batches
  have quiet : allSignals (ordered log state) = [] ∧ allQueuedTokens (ordered log state) = [] :=
    ⟨facts.quietSignals, facts.quietTokens⟩
  have settled : SlotsSettled (ordered log state) :=
    formed.settled.transport ⟨fun _ member => member, fun _ member => member, fun _ member => member, id, fun _ _ found => found⟩
      (.of_same rfl rfl rfl (.of_eq rfl)) (.of_same rfl rfl (.of_eq rfl)) (fun _ member _ => .inl member)
      (fun _ queued => absurd queued (quiet_queued quiet)) (fun _ member => by rw [quiet.1] at member; cases member)
      (fun _ member => .inl member)
  exact compensation_moved facts.counted (ordered_activations formed.activations) facts.issued facts.rooted
    (ordered_covered formed.issued formed.settled formed.covered formed.triggers formed.activations quiet) settled

/-- A compensation's completing resume names an Event's occurrence through the commit: nothing is queued, and a run is
an old one renamed, its resume's occurrence renamed within its element (`renameId_element`). -/
theorem compact_resumesEvent {program : Program} {start s t : State} {log : RunLog} (ran : compactSpec schedule start log s = .ok t)
    (moved : CompensationMoved (commitRenaming schedule start log s) s.slots.compensation)
    (quiet : allSignals t = []) (resumes : ResumesEvent program s) : ResumesEvent program t := by
  refine ⟨fun run member occurrence leave resumed => ?_, fun _ queued => by rw [quiet] at queued; cases queued⟩
  obtain ⟨old, oldIn, rfl⟩ := compact_runs_of ran moved member
  rw [renamedRun_resume] at resumed
  obtain ⟨was, held, renamed⟩ := Option.map_eq_some_iff.mp resumed
  cases was with
  | complete before leave' =>
    rw [renameResume_complete] at renamed
    cases renamed
    rw [renameId_element]
    exact resumes.runs old oldIn before _ held
  | occur => rw [renameResume_occur] at renamed; cases renamed
  | raise => rw [renameResume_raise] at renamed; cases renamed

/-- An Error exit's level keeps its owner through the commit: nothing is queued, a run is an old one renamed, and an
entry standing under its renamed key is the old level's entry renamed (`renameScope_apart`), its owner renamed. -/
theorem compact_exits {start s t : State} {log : RunLog} (ran : compactSpec schedule start log s = .ok t) (counted : CountersFrom start s) (rooted : Rooted s)
    (moved : CompensationMoved (commitRenaming schedule start log s) s.slots.compensation)
    (quiet : allSignals t = []) (exits : ExitsOwned s) : ExitsOwned t := by
  refine ⟨fun run member code message decided resumed => ?_, fun _ _ _ _ _ _ _ queued => by rw [quiet] at queued; cases queued⟩
  obtain ⟨old, oldIn, rfl⟩ := compact_runs_of ran moved member
  rw [renamedRun_resume] at resumed
  obtain ⟨was, held, renamed⟩ := Option.map_eq_some_iff.mp resumed
  obtain ⟨decidedOld, rfl, -, -⟩ := renameResume_raises.mp renamed
  have level := exits.runs old oldIn code message decidedOld held
  refine ⟨compact_scopeIssued ran counted rooted level.1, fun entry inside named => ?_⟩
  obtain ⟨prior, priorIn, rfl⟩ := compact_scope_eq ran inside
  have same := renameScope_apart counted rooted level.1 (List.mem_map_of_mem (f := ScopeOccurrence.id) priorIn) named.symm
  simp only [Option.isSome_map]
  exact level.2 prior priorIn same.symm

/-- **`WellFormed` across the commit** (`Phases.runOrder`'s compaction, DC12): a settled closure's state, ordered and
compacted onto the counters of the state the closure started from, is well-formed when the settled state is, its
counters are at most the start's (`CountersFrom`), its batches are empty, and its occurrences' keys lead with the scope
occurrences they stand in (DC26). The ordered state is not itself `WellFormed`: its transitions are emptied while its
issue table still names their units (`IssuerFresh.ran`), so each clause is carried from the settled state directly. -/
theorem compact_wellFormed {program : Program} {start state : State} {log : RunLog} {t : State}
    (formed : WellFormed program state) (counted : CountersFrom start state)
    (batches : state.batchSignals = [] ∧ state.batchTokens = [] ∧ state.batchIntents = [])
    (keys : ∀ occurrence ∈ state.occurrences, occurrence.id.scope = occurrence.scope)
    (ran : compactSpec schedule start log (ordered log state) = .ok t) : WellFormed program t := by
  have none : starts (ordered log state) = [] := by simp [starts]
  have once : StartedOnce (ordered log state) := by simp [StartedOnce, none]
  have facts := ordered_facts log formed counted batches
  have covers : CommitCovers schedule start log (ordered log state) := ordered_covers formed counted batches
  have moved : CompensationMoved (commitRenaming schedule start log (ordered log state)) (ordered log state).slots.compensation :=
    ordered_moved formed counted batches
  have counted := facts.counted
  have issued := facts.issued
  have owned := facts.owned
  have rooted := facts.rooted
  have quietSignals := facts.quietSignals
  have quietTokens := facts.quietTokens
  have quietBefore : allSignals (ordered log state) = [] ∧ allQueuedTokens (ordered log state) = [] :=
    ⟨quietSignals, quietTokens⟩
  have quiet := compact_quiet ran quietBefore
  -- A clause structure over the settled state is not one over the ordered state, so each is rebuilt from its fields.
  have keyed : ∀ occurrence, key (ordered log state) occurrence = key state occurrence := fun _ =>
    key_congr (instanceOf_congr (s := state) (t := ordered log state) rfl rfl _)
  have distinct : Distinct (ordered log state) :=
    ⟨formed.distinct.1, formed.distinct.2, formed.distinct.3, by rw [funext keyed]; exact formed.distinct.4⟩
  have grows : ScopeGrows state (ordered log state) := .of_same rfl rfl (.of_eq rfl)
  have issuedGrows : OccurrenceGrows state (ordered log state) := .of_same rfl rfl rfl (.of_eq rfl)
  have noSignal : ∀ signal ∈ allSignals (ordered log state), signal ∈ allSignals state := fun _ member => by
    rw [quietBefore.1] at member; cases member
  have claimed : ReservationsClaimed (ordered log state) :=
    formed.claimed.shrink (fun _ member => member) (fun _ member => member) formed.owned.occurrenceScopes
      (fun _ member => member) (fun _ _ => instanceOf_congr (s := state) (t := ordered log state) rfl rfl _) issuedGrows grows
      (by rw [quietBefore.1]; exact .of_sublist (List.nil_sublist _))
      (by rw [quietBefore.2]; exact .of_sublist (List.nil_sublist _))
  have settled : SlotsSettled (ordered log state) :=
    formed.settled.transport ⟨fun _ member => member, fun _ member => member, fun _ member => member, id, fun _ _ found => found⟩
      issuedGrows grows (fun _ member _ => .inl member)
      (fun _ queued => absurd queued (quiet_queued quietBefore)) noSignal (fun _ member => .inl member)
  have typed : Typed program (ordered log state) :=
    formed.typed.shrink (fun _ member => member) (fun _ member _ => member) noSignal
  have parents := rooted_parents rooted
  have historic := historic_of issued rooted
  have issuedAfter := compacts_issued ran counted issued
    (fun item member => let ⟨occurrence, present, same, _⟩ := owned.itemOccurrences item member; ⟨occurrence, present, same⟩)
    parents
  have ownedAfter := compact_owned ran (occurrences_apart counted issued owned rooted keys distinct.occurrencesKeyed) owned quiet.2
  have coveredBefore := ordered_covered formed.issued formed.settled formed.covered formed.triggers formed.activations
    quietBefore
  have settledAfter := compact_slotsSettled ran counted issued owned rooted keys quiet settled moved
  have orderedCounted : OccurrencesCounted (ordered log state) :=
    fun occurrence member => by rw [keyed]; exact ordered_counted formed.occurrencesCounted formed.called occurrence member
  have distinctAfter : Distinct t := ⟨compact_occurrencesKeyed ran distinct.occurrencesKeyed,
      compact_keyed ran distinct.items, compact_scopesKeyed ran distinct.scopesKeyed,
      compact_keysDistinct ran counted formed rfl rfl issued owned rooted distinct (ordered_activations formed.activations)
        orderedCounted⟩
  have placedAfter := compact_startsPlaced ran counted issued owned rooted distinct (formed.instancesStand.congr rfl rfl)
    (formed.startsPlaced.congr rfl rfl fun _ member => member)
  have exitsAfter := compact_exits ran counted rooted moved quiet.1
    (formed.exits.shrink grows (fun _ member => member) noSignal fun _ member => member)
  have resumesAfter := compact_resumesEvent ran moved quiet.1 (formed.resumesEvent.shrink noSignal fun _ member => member)
  exact {
    issued := issuedAfter, distinct := distinctAfter
    startedOnce := compact_startedOnce ran once
    activations := compact_activations ran (ordered_activations formed.activations) issued
    reservations := compact_reservations ran none
    owned := ownedAfter
    rooted := compact_rooted ran issued rooted
    failure := compact_failure ran formed.failure
    queue := quiet_queueSound quiet.1
    counted := compact_startsCounted ran none
    occurrencesCounted := compact_occurrencesCounted ran counted formed rfl rfl issued owned rooted distinct.scopes
      (ordered_activations formed.activations)
      (fun occurrence member => by rw [keyed]; exact ordered_counted formed.occurrencesCounted formed.called occurrence member)
      covers formed.called
    ownedBelow := compact_ownedBelow ran counted issued owned rooted keys formed.ownedBelow
    claimed := compact_claimed ran counted issued owned rooted keys quiet claimed
    settled := settledAfter
    attachedReserved := compact_attachedReserved ran counted issued owned rooted keys formed.attachedReserved
    typed := compact_typed ran counted issued owned rooted keys quiet.1 typed
    worked := compact_worked ran counted issued owned rooted keys formed.worked
    roles := compact_eventRoles ran formed.roles, raises := quiet_raisesSound quiet.1
    bodyRoles := compact_bodyRoles ran formed.bodyRoles
    itemRoles := compact_itemRoles' ran counted issued owned rooted keys formed.itemRoles
    sited := compact_sited ran counted issued owned rooted keys formed.sited
    innerStarted := fun _ queued => absurd queued (quiet_queued quiet)
    stagedItems := compact_stagedItems ran counted issued owned rooted keys formed.stagedItems
    startsPlaced := placedAfter, instancesStand := compact_instancesStand ran counted issued rooted (formed.instancesStand.congr rfl rfl)
    exits := exitsAfter, resumesEvent := resumesAfter, issuer := compact_issuerFresh ran
    busy := compact_busy ran covers (unqueueAll_busy formed.busy rfl rfl rfl rfl rfl rfl rfl)
    busyCompact := compact_busyCompact ran (unqueueAll_busyCompact formed.busyCompact rfl)
    indexes := compact_indexes ran ⟨fun _ _ => by simp, formed.indexes.calledIn, fun _ => by simp⟩
    tokensIn := compact_tokensIn ran fun _ _ => by simp
    owners := compact_owners ran covers distinct.scopesKeyed formed.owners
    attached := compact_attached ran covers distinct.items formed.attached
    elements := compact_elements ran covers distinct.items formed.elements
    holders := compact_holders ran formed.holders, registryCompact := compact_registry ran ⟨formed.registryCompact.holders, formed.registryCompact.resumes, formed.registryCompact.triggers, formed.registryCompact.retainedIn⟩, retainedIn := compact_retainedIn ran formed.retainedIn
    resumes := compact_resumes ran formed.resumes
    reach := compact_reachCounted ran covers (unqueueAll_reach formed.reach rfl rfl rfl rfl rfl rfl)
    called := compact_called ran covers formed.called
    refs := compact_refs ran covers (by unfold RefsIndexed; rw [funext keyed]; exact formed.refs) distinct.apart distinctAfter
      (compact_keyFixed ran counted formed rfl rfl issued owned rooted distinct (ordered_activations formed.activations)
        orderedCounted coveredBefore covers)
    triggers := compact_triggers ran formed.triggers
    parkedTargets := compact_parkedTargets ran formed.parkedTargets
    parkedArrived := compact_parkedArrived ran counted issued owned rooted keys settled formed.parkedArrived
    parkedIndexed := compact_parkedIndexed ran formed.parkedIndexed (parked_kept settled)
      (parked_apart counted owned rooted settled)
    rounds := compact_rounds ran (.empty rfl rfl)
    queues := compact_queuesKeyed ran (.empty rfl rfl rfl)
    covered := compact_covered ran counted issued rooted coveredBefore issuedAfter ownedAfter
      settledAfter quiet (compact_runTriggers ran (ordered_activations formed.activations) issued formed.triggers
        (ordered_runTriggers formed.triggers formed.covered.runTriggers) moved)
      (compact_activations ran (ordered_activations formed.activations) issued) moved }

/-- **`WellFormed` across `Step.orderJournal`**, in the form `Phases.runOrder` takes it. -/
theorem orderJournal_wellFormed {program : Program} {start state : State} {log : RunLog} {after : State}
    (formed : WellFormed program state) (counted : CountersFrom start state)
    (batches : state.batchSignals = [] ∧ state.batchTokens = [] ∧ state.batchIntents = [])
    (keys : ∀ occurrence ∈ state.occurrences, occurrence.id.scope = occurrence.scope)
    (made : orderJournal schedule start (.ok (state, log)) = .ok after) : WellFormed program after :=
  compact_wellFormed formed counted batches keys (orderJournal_spec formed counted batches made)

/-- **A committed input's journal starts each occurrence key once**: it holds the closure's start facts in run order,
which `StartedOnce` keeps distinct, while the counters of the instances the closure left no longer bound them (DC24). -/
theorem orderJournal_journalOnce {program : Program} {start state : State} {log : RunLog} {after : State}
    (formed : WellFormed program state) (counters : CountersFrom start state)
    (made : orderJournal schedule start (.ok (state, log)) = .ok after) :
    ((after.journal.flatMap (·.started)).map (·.occurrence)).Nodup := by
  obtain ⟨_, ran, -, ⟨-, -, -, journal⟩⟩ := compact_frame_spec (orderJournal_compact made)
  rw [journal, compact_journalStarts ran]
  have once := formed.startedOnce
  simp only [StartedOnce, starts, List.map_append] at once
  have base := (((byRun_perm log state.transitions).flatMap_right (·.started)).map (·.occurrence)).nodup_iff.mpr
    (List.nodup_append.mp once).1
  have counted : ∀ x ∈ ((byRun log state.transitions).flatMap (·.started)).map (·.occurrence), Counted state x := by
    intro x inside
    obtain ⟨fact, factIn, rfl⟩ := List.mem_map.mp inside
    exact formed.counted fact (List.mem_append_left _
      (((byRun_perm log state.transitions).flatMap_right (·.started)).mem_iff.mp factIn))
  rw [show (fun fact : StartedFact => renameKey (commitRenaming schedule start log (ordered log state)) fact.occurrence) =
      renameKey (commitRenaming schedule start log (ordered log state)) ∘ (·.occurrence) from rfl, ← List.map_map]
  unfold List.Nodup
  rw [List.pairwise_map]
  exact base.imp_of_mem fun {x y} xIn yIn apart same =>
    apart (renameKey_apart (schedule := schedule) (log := log) (u := state) (s := ordered log state) counters formed.activations rfl
      (fun issue slot held => NameTabled.grow (s := state) (t := ordered log state) (fun _ _ kept => kept)
        (formed.issued.slots issue slot held)) (counted x xIn) (counted y yIn) same)

end Kernel.Laws.Step
