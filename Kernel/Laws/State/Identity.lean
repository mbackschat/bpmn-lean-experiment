module

public import Kernel.State.Tree
public import Kernel.Laws.State.Items
public import Kernel.Laws.State.Occurrence

/-! # Laws of the kernel state: identity

The invariant's identity clauses (`Kernel.Laws.State.Invariant`), stated over the state's fields alone: the key an
occurrence publishes and the start facts, which instance names the issue table resolves (`NameTabled`), that every
identity was issued below the counters (`IssuedBelow`) and the issuer stays fresh (`IssuerFresh`), and that occurrences
and scope occurrences are distinct and start once. Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.State

variable {program : Program}

open Kernel

/-- The scope identifiers of `s`. -/
def scopeIds (s : State) : List ScopeOccurrenceId := s.scopes.map (·.id)

/-- The occurrence identifiers of `s`. -/
def occurrenceIds (s : State) : List OccurrenceId := s.occurrences.map (·.id)

/-! ## Identity -/

/-- The key an occurrence publishes: the process instance of its scope occurrence, its element, activation and role,
which `State.keyOf` computes (`Laws.State.keyOf_eq`) and the journal records. -/
def key (s : State) (occurrence : Occurrence) : OccurrenceKey :=
  { processInstanceId := s.instanceOf occurrence.scope, element := occurrence.element,
    activation := occurrence.activation, role := occurrence.role }

/-- The start facts of the closure in progress: its transitions, keyed by unit (DC4), and the draft. A committed input's
journal is not among them: the commit drops the counters of the instances the closure left (DC24, `Step.orderJournal`),
so counters no longer bound the journal's facts, which stay distinct as the closure's were
(`Laws.Step.orderJournal_journalOnce`), and the next input empties the journal before it activates anything. -/
def starts (s : State) : List StartedFact :=
  (s.transitions.toList.map (·.2)).flatMap (·.started) ++ s.draft.started

/-- Every pending activation a process instance's name carries is in the issue table as an activation of the caller's
instance, so the commit numbers it, before every activation in the instance it names (`Step.activationOrder`), and the
name it resolves to carries none (KD5). A tabled `called` name holds a pending activation, as every one `calledBy`
builds does, since `InstanceName.rename` keeps a `called` name without one: so a tabled name without a pending
activation is `named` (`NameTabled.named_of_resolved`). -/
def NameTabled (s : State) : InstanceName → Prop
  | .named _ => True
  | .called caller _ activation =>
    (activation.isFresh || caller.unresolved) = true ∧
    (activation.isFresh = true →
      ∃ slot : ActivationSlot, s.issued[activation]? = some (.activation slot) ∧ slot.processInstance = caller) ∧
    NameTabled s caller

theorem NameTabled.grow {s t : State} (table : TableGrows s t) : ∀ {name : InstanceName}, NameTabled s name →
    NameTabled t name
  | .named _, _ => trivial
  | .called _ _ _, ⟨pendingName, pending, caller⟩ =>
    ⟨pendingName, fun fresh => let ⟨slot, held, named⟩ := pending fresh; ⟨slot, table _ _ held, named⟩,
      NameTabled.grow table caller⟩

/-- A tabled name without a pending activation is its instance's identifier. -/
theorem NameTabled.named_of_resolved {s : State} : ∀ {name : InstanceName}, NameTabled s name → name.unresolved = false →
    ∃ id, name = .named id
  | .named id, _, _ => ⟨id, rfl⟩
  | .called _ _ _, ⟨pendingName, _, _⟩, resolved => by
    rw [unresolved_called, pendingName] at resolved
    cases resolved

/-- The witness that tabling constrains a name's shape: a `called` name over committed parts is tabled in no state,
since `calledBy` names that instance by its identifier. -/
theorem not_nameTabled_called_committed (s : State) (id : String) (call : ElementId) (n : Nat) :
    ¬ NameTabled s (.called (.named id) call (.committed n)) := fun ⟨pendingName, _, _⟩ => by
  simp at pendingName

/-- A called name over a tabled caller and a tabled activation is tabled. -/
theorem calledBy_tabled {s : State} {caller : InstanceName} {call : ElementId} {activation : Issue}
    (tabled : NameTabled s caller)
    (pending : activation.isFresh = true →
      ∃ slot : ActivationSlot, s.issued[activation]? = some (.activation slot) ∧ slot.processInstance = caller) :
    NameTabled s (caller.calledBy call activation) := by
  rcases calledBy_cases caller call activation with ⟨_, _, _, ⟨_, named⟩⟩ | pendingName
  · rw [named]; exact trivial
  · rw [pendingName]
    refine ⟨?_, pending, tabled⟩
    cases fresh : activation.isFresh
    · cases resolved : caller.unresolved
      · obtain ⟨id, rfl⟩ := tabled.named_of_resolved resolved
        cases activation with
        | committed n => rw [calledBy_committed] at pendingName; cases pendingName
        | fresh => simp at fresh
      · rfl
    · rfl

/-- A renaming that keeps committed issues and numbers every tabled activation resolves a tabled name to its
instance's identifier (KD5). -/
theorem NameTabled.rename_eq_named {s : State} {r : Issue → Issue} (committed : ∀ n, r (.committed n) = .committed n)
    (numbered : ∀ activation slot, s.issued[activation]? = some (.activation slot) → (r activation).isFresh = false) :
    ∀ {name : InstanceName}, NameTabled s name → ∃ id, name.rename r = .named id
  | .named id, _ => ⟨id, rename_named r id⟩
  | .called caller call activation, ⟨pendingName, pending, tabled⟩ => by
    obtain ⟨id, named⟩ := NameTabled.rename_eq_named committed numbered tabled
    have number : ∃ n, r activation = .committed n := by
      cases activation with
      | committed n => exact ⟨n, committed n⟩
      | fresh unit index =>
        obtain ⟨slot, held, -⟩ := pending (isFresh_fresh _ _)
        have resolved := numbered _ _ held
        cases moved : r (.fresh unit index) with
        | committed n => exact ⟨n, rfl⟩
        | fresh => rw [moved, isFresh_fresh] at resolved; cases resolved
    obtain ⟨n, number⟩ := number
    rw [rename_called]
    simp only [pendingName, ↓reduceIte]
    rw [named, number, calledBy_committed]
    exact ⟨_, rfl⟩

/-- Such a renaming resolves a tabled name (KD5). -/
theorem NameTabled.rename_resolved {s : State} {r : Issue → Issue} (committed : ∀ n, r (.committed n) = .committed n)
    (numbered : ∀ activation slot, s.issued[activation]? = some (.activation slot) → (r activation).isFresh = false)
    {name : InstanceName} (tabled : NameTabled s name) : (name.rename r).unresolved = false := by
  obtain ⟨id, named⟩ := tabled.rename_eq_named committed numbered
  rw [named, unresolved_named]

/-- Such a renaming's resolution of a tabled name is tabled in any state, so a commit's empty table holds it. -/
theorem NameTabled.rename {s t : State} {r : Issue → Issue} (committed : ∀ n, r (.committed n) = .committed n)
    (numbered : ∀ activation slot, s.issued[activation]? = some (.activation slot) → (r activation).isFresh = false)
    {name : InstanceName} (tabled : NameTabled s name) : NameTabled t (name.rename r) := by
  obtain ⟨id, named⟩ := tabled.rename_eq_named committed numbered
  rw [named]
  exact trivial

/-- Under an empty issue table a tabled name is resolved: a committed state's names carry no pending activation. -/
theorem NameTabled.resolved_of_empty {s : State} (empty : s.issued = ∅) :
    ∀ {name : InstanceName}, NameTabled s name → name.unresolved = false
  | .named _, _ => unresolved_named _
  | .called _ _ activation, ⟨_, pending, tabled⟩ => by
    rw [unresolved_called, NameTabled.resolved_of_empty empty tabled, Bool.or_false]
    cases fresh : activation.isFresh
    · rfl
    · obtain ⟨_, held, -⟩ := pending fresh
      simp [empty] at held

/-- An insertion's activation entries are the old table's or the inserted one. -/
theorem activation_of_insert {m : Std.ExtTreeMap Issue ClaimSlot compare} {k b : Issue} {v : ClaimSlot}
    {slot : ActivationSlot} (held : (m.insert k v)[b]? = some (.activation slot)) :
    m[b]? = some (.activation slot) ∨ v = .activation slot := by
  rw [Std.ExtTreeMap.getElem?_insert] at held
  split at held
  · exact .inr (Option.some.inj held)
  · exact .inl held

/-- An issue of another kind than an activation adds no activation entry. -/
theorem slots_of_insert {s t : State} {k issue : Issue} {v : ClaimSlot} {slot : ActivationSlot}
    (other : ∀ activation, v ≠ .activation activation) (shape : t.issued = s.issued.insert k v)
    (held : t.issued[issue]? = some (.activation slot)) : s.issued[issue]? = some (.activation slot) := by
  rw [shape] at held
  exact (activation_of_insert held).resolve_right (other slot)

/-- An occurrence's issue and then its activation's add that one activation entry. -/
theorem slots_of_activate {s t : State} {k k' issue : Issue} {occurrence : ScopeSlot} {activation slot : ActivationSlot}
    (shape : t.issued = (s.issued.insert k (.occurrence occurrence)).insert k' (.activation activation))
    (held : t.issued[issue]? = some (.activation slot)) : s.issued[issue]? = some (.activation slot) ∨ slot = activation := by
  rw [shape] at held
  rcases activation_of_insert held with held | same
  · rcases activation_of_insert held with held | bad
    · exact .inl held
    · cases bad
  · cases same; exact .inr rfl

/-- Every identifier the state holds was issued (`OccurrenceIssued`, `ScopeIssued`), so a counter names only fresh
identities: an occurrence's identity is never reused ([scopes, SRE-FRESH-01](../../../docs/kernel/semantics/SCOPES-SEMANTICS-SPEC.md#concurrent-activations-and-re-entry)). -/
structure IssuedBelow (s : State) : Prop where
  occurrences : ∀ occurrence ∈ s.occurrences, OccurrenceIssued s occurrence.id
  /-- An item's key was issued (`ItemIssued`): an item of a present occurrence has a committed ordinal below that
  occurrence's counter (KD1), a fresh one is in the issue table (DC12); a removed occurrence's counter goes with it, and
  its identity never recurs (`occurrences`). -/
  items : ∀ item ∈ itemList s.openItems, ItemIssued s item.id
  scopes : ∀ scope ∈ s.scopes, ScopeIssued s scope.id
  /-- A fresh order position of a scope occurrence is in the issue table (DC25), so the commit numbers it and a committed
  state holds committed positions only. -/
  positions : ∀ scope ∈ s.scopes, ∀ unit index, scope.position = .fresh unit index →
    s.issued[Issue.fresh unit index]? = some .position
  /-- A fresh order position of an occurrence is an occurrence identity's issue in the issue table (DC25), so the commit
  numbers it (`Step.positionsOf`), as `positions` says of a scope occurrence's. -/
  occurrencePositions : ∀ occurrence ∈ s.occurrences, ∀ unit index, occurrence.position = .fresh unit index →
    ∃ slot, s.issued[Issue.fresh unit index]? = some (.occurrence slot)
  /-- A called instance's pending name is tabled (`NameTabled`), so a committed state's names are resolved. -/
  names : ∀ scope ∈ s.scopes, ∀ name, scope.calledInstance = some name → NameTabled s name
  /-- An activation's slot names a tabled process instance, so the commit counts it under a resolved name. -/
  slots : ∀ (issue : Issue) (slot : ActivationSlot), s.issued[issue]? = some (.activation slot) → NameTabled s slot.processInstance

/-- `IssuedBelow`'s name clause carries to a state whose scope occurrences are some of `s`'s and whose issue table holds
`s`'s. -/
theorem IssuedBelow.namesKept {s t : State} (issued : IssuedBelow s) (scopes : ∀ scope ∈ t.scopes, scope ∈ s.scopes)
    (table : TableGrows s t) : ∀ scope ∈ t.scopes, ∀ name, scope.calledInstance = some name → NameTabled t name :=
  fun scope member name called => (issued.names scope (scopes scope member) name called).grow table

/-- `IssuedBelow`'s slot clause carries to a state whose issue table grows only by activations of tabled names. -/
theorem IssuedBelow.slotsGrow {s t : State} (issued : IssuedBelow s) (table : TableGrows s t)
    (added : ∀ (issue : Issue) (slot : ActivationSlot), t.issued[issue]? = some (.activation slot) →
      s.issued[issue]? = some (.activation slot) ∨ NameTabled t slot.processInstance) :
    ∀ (issue : Issue) (slot : ActivationSlot), t.issued[issue]? = some (.activation slot) → NameTabled t slot.processInstance :=
  fun issue slot held => (added issue slot held).elim (fun old => (issued.slots issue slot old).grow table) id

/-- `IssuedBelow`'s slot clause carries to a state with the same issue table. -/
theorem IssuedBelow.slotsKept {s t : State} (issued : IssuedBelow s) (same : t.issued = s.issued) :
    ∀ (issue : Issue) (slot : ActivationSlot), t.issued[issue]? = some (.activation slot) → NameTabled t slot.processInstance :=
  issued.slotsGrow (.of_eq same) fun _ _ held => .inl (same ▸ held)

/-- `IssuedBelow`'s position clause carries to a state whose scope occurrences are some of `s`'s and whose issue table
holds `s`'s. -/
theorem IssuedBelow.positionsKept {s t : State} (issued : IssuedBelow s) (scopes : ∀ scope ∈ t.scopes, scope ∈ s.scopes)
    (table : TableGrows s t) : ∀ scope ∈ t.scopes, ∀ unit index, scope.position = .fresh unit index →
      t.issued[Issue.fresh unit index]? = some .position :=
  fun scope member unit index fresh => table _ _ (issued.positions scope (scopes scope member) unit index fresh)

/-- `IssuedBelow`'s occurrence position clause carries to a state whose occurrences are some of `s`'s and whose issue
table holds `s`'s. -/
theorem IssuedBelow.occurrencePositionsKept {s t : State} (issued : IssuedBelow s)
    (occurrences : ∀ occurrence ∈ t.occurrences, occurrence ∈ s.occurrences) (table : TableGrows s t) :
    ∀ occurrence ∈ t.occurrences, ∀ unit index, occurrence.position = .fresh unit index →
      ∃ slot, t.issued[Issue.fresh unit index]? = some (.occurrence slot) :=
  fun occurrence member unit index fresh =>
    let ⟨slot, tabled⟩ := issued.occurrencePositions occurrence (occurrences occurrence member) unit index fresh
    ⟨slot, table _ _ tabled⟩

/-- The issue table and the issuer (DC12, `IssuerFresh`): the table holds fresh issues only, none of the running
unit's at or above its next index, so the next issue (`State.issue`) is not in the table, and only the issues of a
unit that ran or is running, so a unit that has not run yet, once it becomes the issuer and restarts at index 0, finds
none of its own in the table (`ran`). -/
structure IssuerFresh (s : State) : Prop where
  fresh : ∀ (issue : Issue) (slot : ClaimSlot), s.issued[issue]? = some slot → ∃ unit index, issue = Issue.fresh unit index
  below : ∀ (index : Nat) (slot : ClaimSlot), s.issued[Issue.fresh s.issuing index]? = some slot → index < s.issueNext
  ran : ∀ (unit : UnitKey) (index : Nat) (slot : ClaimSlot), s.issued[Issue.fresh unit index]? = some slot →
    s.transitions.contains unit = true ∨ unit = s.issuing

/-- A state with the issue table and the issuer of one that keeps `IssuerFresh`, and every transition key of it, keeps
`IssuerFresh`. -/
theorem IssuerFresh.grow {s t : State} (fresh : IssuerFresh s) (issued : t.issued = s.issued)
    (issuing : t.issuing = s.issuing) (issueNext : t.issueNext = s.issueNext)
    (ran : ∀ unit, s.transitions.contains unit = true → t.transitions.contains unit = true) : IssuerFresh t :=
  ⟨fun issue slot held => fresh.fresh issue slot (issued ▸ held),
    fun index slot held => issueNext ▸ fresh.below index slot (by rw [← issuing, ← issued]; exact held),
    fun unit index slot held => (fresh.ran unit index slot (issued ▸ held)).imp (ran unit) (·.trans issuing.symm)⟩

/-- A state with the issue table, the issuer and the transitions of one that keeps `IssuerFresh` keeps it. -/
theorem IssuerFresh.same {s t : State} (fresh : IssuerFresh s) (issued : t.issued = s.issued)
    (issuing : t.issuing = s.issuing) (issueNext : t.issueNext = s.issueNext) (transitions : t.transitions = s.transitions) :
    IssuerFresh t :=
  fresh.grow issued issuing issueNext fun _ => (transitions ▸ ·)

/-- A closure's starting counters bound the ones it settles with (DC12): inside a closure a counter changes only when it
is pruned with its owner (`State.clearInside`, `State.leaveScope`, `State.removeOccurrence`), so every counter of `s`
is at most `start`'s. The premise of each law that compares a renamed fresh issue, which `Step.compact start` numbers from
`start`'s counter, with a committed key below a counter of `s`. -/
structure CountersFrom (start s : State) : Prop where
  scopes : ∀ slot, s.scopeOrdinals.getD slot 0 ≤ start.scopeOrdinals.getD slot 0
  occurrences : ∀ slot, s.occurrenceOrdinals.getD slot 0 ≤ start.occurrenceOrdinals.getD slot 0
  items : ∀ occurrence, s.itemOrdinals.getD occurrence 0 ≤ start.itemOrdinals.getD occurrence 0
  /-- The issued positions' counter, which nothing inside a closure writes (DC13: positions are issued,
  `State.issuePosition`). -/
  positions : s.nextOrder ≤ start.nextOrder
  /-- The activation counters, which nothing inside a closure writes (K12g: activations are issued, `State.activate`);
  the commit's prune only lowers them. -/
  activations : ∀ slot, s.activationCount slot ≤ start.activationCount slot

theorem CountersFrom.refl (s : State) : CountersFrom s s :=
  ⟨fun _ => Nat.le_refl _, fun _ => Nat.le_refl _, fun _ => Nat.le_refl _, Nat.le_refl _, fun _ => Nat.le_refl _⟩

/-- No two occurrences, open items or scope occurrences share an identifier, and no two occurrences a key: each
activation numbers one occurrence. -/
structure Distinct (s : State) : Prop where
  /-- Every occurrence sits under its own key, so no two share one (`Distinct.occurrences`). -/
  occurrencesKeyed : OccurrencesKeyed s.occurrenceMap
  items : KeyedBy s.openItems
  /-- Every scope occurrence sits under its own key, so no two share one (`Distinct.scopes`). -/
  scopesKeyed : ScopesKeyed s.scopeMap
  keys : (s.occurrences.map (key s)).Nodup

theorem Distinct.scopes {s : State} (distinct : Distinct s) : (scopeIds s).Nodup := by
  rw [scopeIds, scopes_eq]; exact scopeList_nodup distinct.scopesKeyed

theorem Distinct.occurrences {s : State} (distinct : Distinct s) : (occurrenceIds s).Nodup := by
  rw [occurrenceIds, occurrences_eq]; exact occurrenceList_nodup distinct.occurrencesKeyed

/-- Within one closure no occurrence key starts twice: re-entry and repetition give a new activation, never a reused one,
and the input's journal keeps the closure's facts (`Laws.Step.orderJournal_journalOnce`) ([scopes, SRE-FRESH-01](../../../docs/kernel/semantics/SCOPES-SEMANTICS-SPEC.md#concurrent-activations-and-re-entry)). -/
def StartedOnce (s : State) : Prop :=
  ((starts s).map (·.occurrence)).Nodup

/-- An unbegun reservation keeps no start fact: a subscription's flow node runs only when its trigger arrives
([scopes, Event Sub-Processes](../../../docs/kernel/semantics/SCOPES-SEMANTICS-SPEC.md#event-sub-processes)). The
journal records an occurrence by its key (`State.keyOf`), so a fact names a reservation exactly when it carries the
reservation's key. -/
def ReservationsUnstarted (s : State) : Prop :=
  ∀ occurrence ∈ s.occurrences, occurrence.begun = false → ∀ fact ∈ starts s, fact.occurrence ≠ key s occurrence

end Kernel.Laws.State
