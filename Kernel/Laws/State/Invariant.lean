module

public import Kernel.State.Tree
public import Kernel.Laws.State.Items
public import Kernel.Laws.State.Retained
public import Kernel.Laws.State.History
public import Kernel.Laws.State.Iterations
public import Kernel.Laws.State.TokenIndex
public import Kernel.Laws.State.Occurrence
public import Kernel.Laws.State.Refs
public import Kernel.Laws.State.ItemIndex
public import Kernel.Laws.State.Reach
public import Kernel.Laws.State.ActivationCounts
public import Kernel.Laws.State.Rounds
public import Kernel.Laws.IL.Sites

/-! # Laws of the kernel state: the invariant

The invariant every reachable `State` keeps, stated over the state's fields and independent of the operations that
produce them: occurrence identity, ownership, the scope tree and the work a closure has queued. The invariant is relative
to the program the instance runs (`WellFormed program s`), since which kind of item an element opens only the program
says (`Typed`), which elements are Events, whose occurrences number on the element's or its job counter
(`EventRoles`) and whose standing thrower a raise reads (`Raisable`), and which declare a Multi-Instance envelope, the only ones a body numbers under (`BodyRoles`); every
other clause reads the state's fields alone. No instance migrates between programs: `Population`
runs each under its deployment's. The transitions it permits are `Kernel.Laws.State.Transitions`'. Nothing executable
imports this module; the proof wave proves `Step` preserves `WellFormed`
([kernel architecture](../../../docs/kernel/ARCHITECTURE-SPEC.md#lean-assurance-lane)).

Besides the state's fields a law names only `Token.busyScope`, a total projection of one work-stack entry whose result
the `State` contract documents, since matching `Token` is `Step`'s
([module table](../../../docs/kernel/ARCHITECTURE-SPEC.md#modules-and-build-shape)).

Besides the laws, it holds what follows from them over the fields alone: that a well-formed state's scope occurrences
form a tree (`Depth`). The frames through which a change of the fields keeps `WellFormed` are
`Kernel.Laws.State.Frames`', `Kernel.Laws.State.Clear`'s and `Kernel.Laws.State.Begins`'s. Each law is followed by
its non-vacuity witness: a small state that satisfies it and, where the law could otherwise hold of everything, one that
violates it. Nothing here reads a `State` operation's body, so this module sees none; the lemmas about the operations
are `Kernel.Laws.State`'s, and the witnesses that read `State.root`'s value or the program, the sample instance's
well-formedness among them, `Kernel.Laws.State.Sample`'s.
-/

@[expose] public section

namespace Kernel.Laws.State

variable {program : Program}

open Kernel

/-! ## The scope tree -/

/-- `Within s inner outer`: the scope occurrence `inner` is `outer` or lies below it by parent links of `s`. A
called instance's root counts as inside its caller, since removing the caller region removes the called subtree
([scopes, PC-SCOPE-06](../../../docs/kernel/semantics/SCOPES-SEMANTICS-SPEC.md#pc-scope-06-exceptional-call-return-and-propagated-cancellation)). -/
inductive Within (s : State) : ScopeOccurrenceId → ScopeOccurrenceId → Prop where
  | refl (scope : ScopeOccurrenceId) : Within s scope scope
  | parent (child : ScopeOccurrence) (parent outer : ScopeOccurrenceId) :
      child ∈ s.scopes → child.parent = some parent → Within s parent outer → Within s child.id outer

/-- A scope occurrence without a parent link contains only itself. -/
theorem Within.parentless {s : State} {inner outer : ScopeOccurrenceId}
    (orphan : ∀ scope ∈ s.scopes, scope.id = inner → scope.parent = none) (within : Within s inner outer) :
    inner = outer := by
  cases within with
  | refl => rfl
  | parent child parent _ member link _ => simp [orphan child member rfl] at link

/-- `inner` lies strictly below `outer`. -/
def StrictlyWithin (s : State) (inner outer : ScopeOccurrenceId) : Prop :=
  Within s inner outer ∧ inner ≠ outer

/-- The scope identifiers of `s`. -/
def scopeIds (s : State) : List ScopeOccurrenceId := s.scopes.map (·.id)

/-- The occurrence identifiers of `s`. -/
def occurrenceIds (s : State) : List OccurrenceId := s.occurrences.map (·.id)

/-- `Within` reads only the scope occurrences. -/
theorem Within.congr {s t : State} (scopes : t.scopes = s.scopes) {inner outer : ScopeOccurrenceId}
    (within : Within s inner outer) : Within t inner outer := by
  induction within with
  | refl scope => exact .refl scope
  | parent child parent outer member link _ ih => exact .parent child parent outer (scopes ▸ member) link ih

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

/-! ## Ownership -/

/-- Every reference resolves inside the state: each occurrence, open item, variable set and work-stack entry belongs to
a present scope occurrence; each open item waits for a present occurrence of its own element in its own scope
occurrence, which makes the item's public identity that occurrence's (`State.openItem` and `State.openSubscription`
give the item its occurrence's scope); a subscription hangs on a present begun occurrence and lies in its scope
occurrence, as every arming opens it in its host's scope; a scope occurrence's owning occurrence is present and begun,
since only a begun occurrence enters a scope; every occurrence and parked arrival is keyed in a present scope occurrence. -/
structure Owned (s : State) : Prop where
  occurrenceScopes : ∀ occurrence ∈ s.occurrences, occurrence.scope ∈ scopeIds s
  itemScopes : ∀ item ∈ itemList s.openItems, item.scope ∈ scopeIds s
  itemOccurrences : ∀ item ∈ itemList s.openItems, ∃ occurrence ∈ s.occurrences,
    occurrence.id = item.id.occurrence ∧ occurrence.element = item.element ∧ occurrence.scope = item.scope
  attachments : ∀ item ∈ itemList s.openItems, ∀ host, item.attachedTo = some host → ∃ occurrence ∈ s.occurrences,
    occurrence.id = host ∧ occurrence.begun = true ∧ occurrence.scope = item.scope
  scopeOwners : ∀ scope ∈ s.scopes, ∀ owner, scope.occurrence = some owner → ∃ occurrence ∈ s.occurrences,
    occurrence.id = owner ∧ occurrence.begun = true
  variableScopes : ∀ scope ∈ s.variables, scope ∈ scopeIds s
  tokenScopes : ∀ token ∈ allQueuedTokens s, token.busyScope ∈ scopeIds s
  /-- Every occurrence is keyed in the scope occurrence it stands in (DC26's occurrence clause): a reservation in the one
  it is made in, a begun occurrence in the one it begins in, a reservation begun elsewhere re-keyed there. -/
  occurrenceKeys : ∀ occurrence ∈ s.occurrences, occurrence.id.scope = occurrence.scope
  /-- Every occurrence is keyed under its own element: a key is issued for the element it numbers
  (`State.issueOccurrence`), and a begun reservation, re-keyed or not, keeps its element. So the element a join parks
  an arrival at, its key's, is the one its hook ran (`ParkedTargets`). -/
  occurrenceElements : ∀ occurrence ∈ s.occurrences, occurrence.id.element = occurrence.element
  /-- Every parked arrival's scope occurrence, its key's, stands (DC14): a scope occurrence's removal takes the arrivals
  parked in it, so a parked map is cut by its scope's key range. -/
  parkedScopes : ∀ waiting ∈ s.slots.parked, waiting.occurrence.scope ∈ scopeIds s

/-- The scope occurrences form one tree rooted at `State.root`: it is present, it is the only one without a parent, and
every one reaches it, so no parent chain cycles. The root is named, not merely unique, because `State.initial` is the
only constructor of a parentless scope occurrence and gives it `State.root`; every later one is entered below a parent,
so an operation that falls back to `State.root` addresses a present scope occurrence. -/
def Rooted (s : State) : Prop :=
  State.root ∈ scopeIds s ∧ (∀ scope ∈ s.scopes, scope.parent = none ↔ scope.id = State.root) ∧
    ∀ scope ∈ s.scopes, Within s scope.id State.root

/-- A failure is recorded exactly when the instance failed. -/
def FailureRecorded (s : State) : Prop :=
  s.failure.isSome = true ↔ s.status = .failed

/-! ## Queued work and counters -/

/-- Where a compensation resumes was issued: the scope occurrence of the occurrence its resume holds suspended
(`Resume.suspended?`), a Compensation throw's or a caught Cancel's boundary's, so the commit renames it apart from every
standing key (`Laws.Step.renameScope_apart`). -/
def ResumeIssued (s : State) (resume : Option Resume) : Prop :=
  ∀ waiting, resume.bind Resume.suspended? = some waiting → ScopeIssued s waiting.scope

/-- A resume issued before a change that grows the scope histories stays issued. -/
theorem ResumeIssued.grow {s t : State} {resume : Option Resume} (issued : ResumeIssued s resume) (grows : ScopeGrows s t) :
    ResumeIssued t resume :=
  fun waiting held => grows.issued (issued waiting held)

/-- The key of the occurrence a compensation trigger names, which numbers under its element's own counter. -/
def triggerKey (trigger : OccurrenceName) : OccurrenceKey :=
  { processInstanceId := trigger.processInstanceId, element := trigger.element, activation := trigger.activation
    role := trigger.role }

/-- Two triggers with one key are one. -/
theorem triggerKey_inj {one two : OccurrenceName} (same : triggerKey one = triggerKey two) : one = two := by
  cases one; cases two
  simp only [triggerKey, OccurrenceKey.mk.injEq] at same
  simp only [OccurrenceName.mk.injEq]
  exact ⟨same.1, same.2.1, same.2.2.1, same.2.2.2⟩

/-- The occurrence a compensation run leaves once it ends was issued. -/
def LeaveIssued (s : State) (leave : Option OccurrenceId) : Prop :=
  ∀ id, leave = some id → OccurrenceIssued s id

/-- A queued compensation resumes where an issued scope occurrence holds it, its trigger was counted and the occurrence
it leaves was issued, which the run it starts keeps (`ResumesIssued`, `RunTriggersCounted`, `RecordsTabled`). -/
def CompensationQueued (s : State) (trigger : OccurrenceName) (leave : Option OccurrenceId) (resume : Option Resume) :
    Prop :=
  ResumeIssued s resume ∧ Counted s (triggerKey trigger) ∧ LeaveIssued s leave

theorem CompensationQueued.keep {s t : State} {trigger : OccurrenceName} {leave : Option OccurrenceId}
    {resume : Option Resume} (queued : CompensationQueued s trigger leave resume) (grows : ScopeGrows s t)
    (counts : ∀ k, Counted s k → Counted t k) (issued : OccurrenceGrows s t) : CompensationQueued t trigger leave resume :=
  ⟨queued.1.grow grows, counts _ queued.2.1, fun id left => issued id (queued.2.2 id left)⟩

/-- The key of the occurrence a raise's origin names in `s`. -/
def throwerKey (s : State) (origin : Origin) : OccurrenceKey :=
  { processInstanceId := s.instanceOf origin.scope, element := origin.element, activation := origin.activation
    role := .element }

/-- A queued Cancel raise's scope occurrence was issued and, while it stands, its thrower's key is counted: the
trigger of the compensation a catch of it queues (`RollsBack`), which a queued raise does not otherwise bound once its
thrower has left. -/
def CancelCounted (s : State) (raised : Raised) (origin : Origin) : Prop :=
  raised.isCancel = true → ScopeIssued s origin.scope ∧ (origin.scope ∈ scopeIds s → Counted s (throwerKey s origin))

theorem CancelCounted.keep {s t : State} {raised : Raised} {origin : Origin} (counted : CancelCounted s raised origin)
    (grows : ScopeGrows s t) (counts : ∀ k, Counted s k → Counted t k)
    (kept : ∀ x, ScopeIssued s x → x ∈ scopeIds t → x ∈ scopeIds s ∧ t.instanceOf x = s.instanceOf x) :
    CancelCounted t raised origin := fun cancel =>
  let ⟨issued, standing⟩ := counted cancel
  ⟨grows.issued issued, fun stands => by
    obtain ⟨was, same⟩ := kept _ issued stands
    unfold throwerKey; rw [same]; exact counts _ (standing was)⟩

/-- Every arming queued names an occurrence and a scope occurrence that were issued, so one that `Step.stale` lets run
finds them standing, and its host, while it stands, is begun and runs in the named scope occurrence, as every arming is
queued in its host's scope (`Scopes.enter`, `Work`, `Call.invoke`, `MultiInstance`, `Flow`'s Event-Based Gateway);
every queued instance end records a failure exactly when it fails (`FailureRecorded`). The other queued work checks
what it names itself (`Step.requireScope`, `Step.gone`) or does nothing to what is gone; a queued completion names an
issued identity, so a reservation made later is never one it completes (`Typed`), and a queued compensation resumes
where an issued scope occurrence holds it under a counted trigger (`CompensationQueued`), and a queued Cancel raise
names a counted thrower (`CancelCounted`), what the run a catch starts keeps (`RenameCovered`). Queued
work naming a scope
occurrence an interruption removed (`Kernel/Step/Stale.lean`) keeps this clause: what it names was issued. -/
structure QueueSound (s : State) : Prop where
  arm : ∀ host element scope, Signal.arm host element scope ∈ allSignals s → OccurrenceIssued s host ∧ ScopeIssued s scope ∧
    ∀ occurrence ∈ s.occurrences, occurrence.id = host → occurrence.begun = true ∧ occurrence.scope = scope
  armScope : ∀ scope, Signal.armScope scope ∈ allSignals s → ScopeIssued s scope
  armGateway : ∀ occurrence gateway scope, Signal.armGateway occurrence gateway scope ∈ allSignals s →
    OccurrenceIssued s occurrence ∧ ScopeIssued s scope ∧
      ∀ found ∈ s.occurrences, found.id = occurrence → found.begun = true ∧ found.scope = scope
  ends : ∀ status failure, Signal.endInstance status failure ∈ allSignals s → (failure.isSome = true ↔ status = .failed)
  completes : ∀ id leave writes rule, Signal.complete id leave writes rule ∈ allSignals s → OccurrenceIssued s id
  compensates : ∀ scope activity trigger leave resume, Signal.compensate scope activity trigger leave resume ∈ allSignals s →
    CompensationQueued s trigger leave resume
  cancels : ∀ raised origin, Signal.raise raised origin ∈ allSignals s → CancelCounted s raised origin

/-- Every start fact of the input in progress counts an activation its counter has issued, so a fresh activation never
repeats one (`StartedOnce`, R8). -/
def StartsCounted (s : State) : Prop :=
  ∀ fact ∈ starts s, Counted s fact.occurrence

/-- Every occurrence, a reservation included, counts an activation its counter has issued, so a fresh activation never
takes an occurrence's key (`Distinct.keys`, `ReservationsUnstarted`, R8). -/
def OccurrencesCounted (s : State) : Prop :=
  ∀ occurrence ∈ s.occurrences, Counted s (key s occurrence)

/-- A scope occurrence an occurrence owns lies directly below the scope occurrence that occurrence runs in, as every
caller of `State.enterScope` enters it, so removing an occurrence with what it owns leaves the scope occurrence it ran
in standing. -/
def OwnedBelow (s : State) : Prop :=
  ∀ scope ∈ s.scopes, ∀ occurrence ∈ s.occurrences, scope.occurrence = some occurrence.id →
    scope.parent = some occurrence.scope

/-! ## Reservations -/

/-- The reservations a begin request names: the one it begins (`reserved`) and an Event Sub-Process's start Event's
(`inner`). -/
def names (request : BeginRequest) : List OccurrenceId := request.reserved.toList ++ request.inner.toList

/-- A begin request is queued: as a `begin` signal or as a deferred begin, keyed by the closure or in the running
micro-step's batch. -/
def Queued (s : State) (request : BeginRequest) : Prop :=
  Signal.begin request ∈ allSignals s ∨ Token.begin request ∈ allQueuedTokens s

/-- A queued request of a state with fewer queued entries was queued before. -/
theorem Queued.shrink {before after : State} (signals : ∀ signal ∈ allSignals after, signal ∈ allSignals before)
    (tokens : ∀ token ∈ allQueuedTokens after, token ∈ allQueuedTokens before) {request : BeginRequest} (queued : Queued after request) :
    Queued before request := by
  rcases queued with signal | token
  · exact .inl (signals _ signal)
  · exact .inr (tokens _ token)

/-! ## What the commit's renaming fixes (DC12, DC21) -/

/-- A continuation whose identities hold no fresh issue, so the commit's re-keying keeps it (`Step.compact`). Stated by
constructor equations, since only `Kernel.Step` and its laws match on `Continuation` (guard 1). -/
def ContinuationSettled (continuation : Continuation) : Prop :=
  (∀ body, continuation = .multiInstance body →
    body.ordinal.isFresh = false ∧ ∀ segment ∈ body.scope.segments, segment.ordinal.isFresh = false) ∧
  ∀ run, continuation = .compensation run → ∀ segment ∈ run.segments, segment.ordinal.isFresh = false

/-- A continuation's identities were issued, so the commit renames each to a committed one; by constructor equations, as
`ContinuationSettled`. -/
def ContinuationIssued (s : State) (continuation : Continuation) : Prop :=
  (∀ body, continuation = .multiInstance body → OccurrenceIssued s body) ∧
  ∀ run, continuation = .compensation run → ScopeIssued s run

theorem ContinuationSettled.body {continuation : Continuation} (settled : ContinuationSettled continuation) :
    ∀ body, continuation = .multiInstance body →
      body.ordinal.isFresh = false ∧ ∀ segment ∈ body.scope.segments, segment.ordinal.isFresh = false :=
  settled.1

theorem ContinuationSettled.run {continuation : Continuation} (settled : ContinuationSettled continuation) :
    ∀ run, continuation = .compensation run → ∀ segment ∈ run.segments, segment.ordinal.isFresh = false :=
  settled.2

theorem ContinuationIssued.body {s : State} {continuation : Continuation} (issued : ContinuationIssued s continuation) :
    ∀ body, continuation = .multiInstance body → OccurrenceIssued s body :=
  issued.1

theorem ContinuationIssued.run {s : State} {continuation : Continuation} (issued : ContinuationIssued s continuation) :
    ∀ run, continuation = .compensation run → ScopeIssued s run :=
  issued.2

theorem ContinuationSettled.flow : ContinuationSettled .flow := ⟨fun _ same => (nomatch same), fun _ same => (nomatch same)⟩

theorem ContinuationIssued.flow {s : State} : ContinuationIssued s .flow :=
  ⟨fun _ same => (nomatch same), fun _ same => (nomatch same)⟩

theorem ContinuationIssued.multiInstance {s : State} {body : OccurrenceId} (issued : OccurrenceIssued s body) :
    ContinuationIssued s (.multiInstance body) :=
  ⟨fun _ same => by cases Continuation.multiInstance.inj same; exact issued, fun _ same => (nomatch same)⟩

theorem ContinuationIssued.compensation {s : State} {run : ScopeOccurrenceId} (issued : ScopeIssued s run) :
    ContinuationIssued s (.compensation run) :=
  ⟨fun _ same => (nomatch same), fun _ same => by cases Continuation.compensation.inj same; exact issued⟩

/-- A queued begin's continuation was issued, and one that begins a reservation holds no fresh issue, since a
reservation begun where its key leads keeps that key (`State.beginOccurrence`). -/
def BeginCovered (s : State) (request : BeginRequest) : Prop :=
  ContinuationIssued s request.continuation ∧ (request.reserved.isSome = true → ContinuationSettled request.continuation)

/-- Every compensation run stands in its scope occurrence: a run starts in one that stands (`Compensation.compensate`
takes a queued compensation only there, `Compensation.beginHandler` enters a group's context before it adds the nested
run), and leaving a scope occurrence drops every run inside it (`Compensations.dropScopes`); so the commit renames the
runs' keys apart (`Laws.Step.standing_apart`). -/
def RunsStanding (s : State) : Prop :=
  ∀ run ∈ s.slots.compensation.runs, run.scope ∈ scopeIds s

/-- Every compensation run resumes where an issued scope occurrence holds it (`ResumeIssued`), so the positions its
resume holds move at the commit only onto a fresh key, never onto a standing one (`Step.commitSeed` seeds none). -/
def ResumesIssued (s : State) : Prop :=
  ∀ run ∈ s.slots.compensation.runs, ResumeIssued s run.resume

/-- Every compensation run's trigger was counted (`Counted`), so the commit renames two runs' triggers apart
(`Laws.Step.renameKey_apart`) and keeps the run map's keys (`Laws.Step.compact_runs_perm`). -/
def RunTriggersCounted (s : State) : Prop :=
  ∀ run ∈ s.slots.compensation.runs, Counted s (triggerKey run.trigger)

/-- A key's fresh activation, and every pending activation its process instance's name carries, is in the issue table,
so the commit numbers it (`KeyCommitted` after it). -/
def KeyTabled (s : State) (k : OccurrenceKey) : Prop :=
  (∀ unit index, k.activation = .fresh unit index → ∃ slot, s.issued[Issue.fresh unit index]? = some (.activation slot)) ∧
    NameTabled s k.processInstanceId

/-- A compensation position (a record's completion, a kept record's group entry, a join or a readied mark) is a committed
one below the position counter or one the closure issued, tabled in the position slot: so the commit numbers it
(DC13) above every committed one, and renaming keeps the positions that key records apart. -/
def PositionTabled (s : State) : Issue → Prop
  | .committed ordinal => ordinal < s.nextOrder
  | position@(.fresh _ _) => s.issued[position]? = some .position

/-- A kept record's key and positions are tabled. -/
def ChildTabled (s : State) (child : CompensableChild) : Prop :=
  KeyTabled s child.occurrence ∧ PositionTabled s child.completion ∧ ∀ position ∈ child.group, PositionTabled s position

/-- A compensation record's scope occurrence was issued and its keys and positions, its children's included, are
tabled. -/
def RecordTabled (s : State) (record : Compensable) : Prop :=
  ScopeIssued s record.scope ∧ KeyTabled s record.occurrence ∧ PositionTabled s record.completion ∧
    ∀ (k : Issue) (child : CompensableChild), record.children[k]? = some child → PositionTabled s k ∧ ChildTabled s child

/-- Every compensation record retained or claimed by a run is tabled under a tabled key, every join and readied mark
tabled, and every run leaves an issued occurrence, so the commit renames each to a committed one (`TouchedCommitted`
after it): a record keys a completed occurrence (`Feature.Compensation.completed`) or a child of a record, in a scope
occurrence that stood, and a run leaves the occurrence a caught Cancel's Transaction ran as (`Feature.Propagation`). -/
structure RecordsTabled (s : State) (compensation : Compensations) : Prop where
  retained : ∀ (k : Issue) (record : Compensable), compensation.retained[k]? = some record → PositionTabled s k ∧ RecordTabled s record
  pending : ∀ run ∈ compensation.runs, ∀ (k : Issue) (record : Compensable), run.pending[k]? = some record → PositionTabled s k ∧ RecordTabled s record
  running : ∀ run ∈ compensation.runs, ∀ (context : ScopeOccurrenceId) (record : Compensable), run.running[context]? = some record → RecordTabled s record
  joins : ∀ run ∈ compensation.runs, ∀ (k : Issue), k ∈ run.joins → PositionTabled s k
  readied : ∀ run ∈ compensation.runs, ∀ (k : Issue), k ∈ run.readied → PositionTabled s k
  leaves : ∀ run ∈ compensation.runs, LeaveIssued s run.leave

/-- A key with a committed activation in a resolved process instance. -/
def KeyCommitted (k : OccurrenceKey) : Prop :=
  k.activation.isFresh = false ∧ k.processInstanceId.unresolved = false

/-- A kept record holding no fresh issue in its key and positions. -/
def ChildCommitted (child : CompensableChild) : Prop :=
  KeyCommitted child.occurrence ∧ child.completion.isFresh = false ∧ ∀ position ∈ child.group, position.isFresh = false

/-- A compensation record holding no fresh issue under its issued scope occurrence, its tabled keys and positions. -/
def RecordCommitted (record : Compensable) : Prop :=
  record.scope.fresh = false ∧ KeyCommitted record.occurrence ∧ record.completion.isFresh = false ∧
    ∀ (k : Issue) (child : CompensableChild), record.children[k]? = some child → k.isFresh = false ∧ ChildCommitted child

/-- A compensation run holding no fresh issue where its identities were issued or tabled (`RunsStanding`,
`RecordsTabled`, `SlotsSettled`): its scope occurrence, trigger, records, contexts, the occurrence it leaves and where
it resumes; a group's context is its scope occurrence (`RunPlaced`). Stated by constructor equations for the resume. -/
def RunCommitted (run : CompensationRun) : Prop :=
  run.scope.fresh = false ∧ KeyCommitted (triggerKey run.trigger) ∧
    (∀ (k : Issue) (record : Compensable), run.pending[k]? = some record → k.isFresh = false ∧ RecordCommitted record) ∧
    (∀ (context : ScopeOccurrenceId) (record : Compensable), run.running[context]? = some record → context.fresh = false ∧ RecordCommitted record) ∧
    (∀ (k : Issue), k ∈ run.joins → k.isFresh = false) ∧ (∀ (k : Issue), k ∈ run.readied → k.isFresh = false) ∧
    (∀ id, run.leave = some id → id.ordinal.isFresh = false) ∧
    (∀ id leave, run.resume = some (.complete id leave) → id.ordinal.isFresh = false) ∧
    ∀ element scope leave, run.resume = some (.occur element scope leave) → scope.fresh = false

/-- **The compensation a closure did not write holds no fresh issue** (DC12, DC13, DC21): every run it did not mark
(`Compensations.touchedRuns`), and every retained record it did not mark, under its key
(`Compensations.touchedRetained`), so the commit renames only what the closure wrote (`State.renameSlots`). A commit
leaves no mark and every identity committed. -/
def TouchedCommitted (compensation : Compensations) : Prop :=
  (∀ run ∈ compensation.runs, compensation.touchedRuns.contains run.key = false → RunCommitted run) ∧
    ∀ (k : Issue) (record : Compensable), compensation.retained[k]? = some record →
      compensation.touchedRetained.contains k = false → k.isFresh = false ∧ RecordCommitted record

/-- `after` keeps some of `before`'s retained records, each under its key, and its marks: a record `before` marked that
`after` keeps stays marked, and so does every run. -/
structure MarksKept (before after : Compensations) : Prop where
  retained : ∀ (k : Issue) (record : Compensable), after.retained[k]? = some record → before.retained[k]? = some record
  marks : ∀ (k : Issue), before.touchedRetained.contains k = true → after.retained.contains k = true →
    after.touchedRetained.contains k = true
  runs : ∀ k, before.touchedRuns.contains k = true → after.touchedRuns.contains k = true

theorem MarksKept.same (compensation : Compensations) : MarksKept compensation compensation :=
  ⟨fun _ _ found => found, fun _ marked _ => marked, fun _ => id⟩

theorem KeyTabled.grow {s t : State} (table : TableGrows s t) {k : OccurrenceKey} (tabled : KeyTabled s k) : KeyTabled t k :=
  ⟨fun unit index fresh => let ⟨slot, held⟩ := tabled.1 unit index fresh; ⟨slot, table _ _ held⟩, tabled.2.grow table⟩

theorem PositionTabled.grow {s t : State} (table : TableGrows s t) (order : s.nextOrder ≤ t.nextOrder) {position : Issue}
    (tabled : PositionTabled s position) : PositionTabled t position := by
  cases position with
  | committed ordinal => exact Nat.lt_of_lt_of_le tabled order
  | fresh unit index => exact table _ _ tabled

theorem ChildTabled.grow {s t : State} (table : TableGrows s t) (order : s.nextOrder ≤ t.nextOrder)
    {child : CompensableChild} (tabled : ChildTabled s child) : ChildTabled t child :=
  ⟨tabled.1.grow table, tabled.2.1.grow table order, fun position member => (tabled.2.2 position member).grow table order⟩

theorem RecordTabled.grow {s t : State} (table : TableGrows s t) (order : s.nextOrder ≤ t.nextOrder) (grows : ScopeGrows s t)
    {record : Compensable} (tabled : RecordTabled s record) : RecordTabled t record :=
  ⟨grows.issued tabled.1, tabled.2.1.grow table, tabled.2.2.1.grow table order, fun k child found =>
    ⟨((tabled.2.2.2 k child found).1).grow table order, ((tabled.2.2.2 k child found).2).grow table order⟩⟩

/-- Runs and records kept from a state whose issue table and histories grow stay tabled. -/
theorem RecordsTabled.keep {s t : State} {c c' : Compensations} (tabled : RecordsTabled s c) (table : TableGrows s t)
    (grows : ScopeGrows s t) (issued : OccurrenceGrows s t) (runs : ∀ run ∈ c'.runs, run ∈ c.runs)
    (retained : ∀ (k : Issue) (record : Compensable), c'.retained[k]? = some record → c.retained[k]? = some record)
    (order : s.nextOrder ≤ t.nextOrder := by exact Nat.le_refl _) :
    RecordsTabled t c' where
  retained k record found :=
    ⟨(tabled.retained k record (retained k record found)).1.grow table order,
      (tabled.retained k record (retained k record found)).2.grow table order grows⟩
  pending run member k record held :=
    ⟨(tabled.pending run (runs run member) k record held).1.grow table order,
      (tabled.pending run (runs run member) k record held).2.grow table order grows⟩
  running run member context record inside :=
    (tabled.running run (runs run member) context record inside).grow table order grows
  joins run member k inside := (tabled.joins run (runs run member) k inside).grow table order
  readied run member k inside := (tabled.readied run (runs run member) k inside).grow table order
  leaves run member id left := issued _ (tabled.leaves run (runs run member) id left)

/-- Fewer runs and records stay tabled. -/
theorem RecordsTabled.sub {s : State} {c c' : Compensations} (tabled : RecordsTabled s c) (runs : ∀ run ∈ c'.runs, run ∈ c.runs)
    (retained : ∀ (k : Issue) (record : Compensable), c'.retained[k]? = some record → c.retained[k]? = some record) :
    RecordsTabled s c' where
  retained k record found := tabled.retained k record (retained k record found)
  pending run member := tabled.pending run (runs run member)
  running run member := tabled.running run (runs run member)
  joins run member := tabled.joins run (runs run member)
  readied run member := tabled.readied run (runs run member)
  leaves run member := tabled.leaves run (runs run member)

/-- Runs kept with their marks keep what the closure did not write committed. -/
theorem TouchedCommitted.keep {c c' : Compensations} (committed : TouchedCommitted c) (runs : ∀ run ∈ c'.runs, run ∈ c.runs)
    (marks : MarksKept c c') : TouchedCommitted c' := by
  refine ⟨fun run member unmarked => committed.1 run (runs run member) ?_, fun k record found unmarked =>
    committed.2 k record (marks.retained k record found) ?_⟩
  rotate_left
  · cases mark : c.touchedRetained.contains k
    · rfl
    · rw [marks.marks k mark (Std.ExtTreeMap.contains_eq_isSome_getElem?.trans (by rw [found]; rfl))] at unmarked
      cases unmarked
  cases mark : c.touchedRuns.contains run.key
  · rfl
  · rw [marks.runs _ mark] at unmarked; cases unmarked

/-- Filtering the retained records keeps the marks. -/
theorem MarksKept.filter {before after : Compensations} (kept : MarksKept before after) (p : Issue → Compensable → Bool) :
    MarksKept before { after with retained := after.retained.filter p } :=
  ⟨fun k record found => kept.retained k record (getElem?_of_filter found),
    fun k marked held => kept.marks k marked (Std.ExtTreeMap.contains_of_contains_filter held),
    kept.runs⟩

/-- Dropping the records retained in scope occurrences by the index keeps the marks a filter keeps. -/
theorem MarksKept.dropRetainedIn {before after : Compensations} (kept : MarksKept before after)
    (scopes : List ScopeOccurrenceId) : MarksKept before (after.dropRetainedIn scopes) := by
  rw [dropRetainedIn_eq, Range.foldl_erase_eq_filter]
  have filtered := kept.filter fun key _ => !(scopes.flatMap fun scope => (after.retainedIn.getD scope ∅).keys).contains key
  exact ⟨filtered.retained, filtered.marks, filtered.runs⟩

/-- Runs kept from a state whose standing scope occurrences stay keep standing. -/
theorem RunsStanding.keep {s t : State} (standing : RunsStanding s)
    (runs : ∀ run ∈ t.slots.compensation.runs, run ∈ s.slots.compensation.runs)
    (scopes : ∀ x ∈ scopeIds s, x ∈ scopeIds t) : RunsStanding t :=
  fun run member => scopes _ (standing run (runs run member))

/-- Runs kept from a state whose scope histories grow keep their resumes issued. -/
theorem ResumesIssued.grow {s t : State} (issued : ResumesIssued s) (grows : ScopeGrows s t)
    (runs : ∀ run ∈ t.slots.compensation.runs, run ∈ s.slots.compensation.runs) : ResumesIssued t :=
  fun run member => (issued run (runs run member)).grow grows

/-- **The commit's renaming fixes every entry it does not touch** (DC12, DC21, `State.renameTouched`): an entry under a
committed key holds no fresh issue the renaming would move, a held occurrence stands under an issued key in its standing
scope occurrence, a Multi-Instance record's scope occurrence stands below its body's and is owned by it
(`Feature.MultiInstance` enters it there; `WellFormed.bodiesOwned` reads a body scope occurrence's run by its owner), a record the closure did not mark (`FeatureSlots.touchedBodies`) holds no fresh scope occurrence, and the
compensation runs stand, resume where an issued scope occurrence holds them and throw under counted triggers
(`RunsStanding`, `ResumesIssued`, `RunTriggersCounted`), their records are tabled (`RecordsTabled`) and what the
closure did not write holds no fresh issue (`TouchedCommitted`; root decision 2026-12-02: a fact a kernel-wide operation
relies on lives here, not in a lane relation).
A record's fresh running instances are issued (`SlotsSettled.placed`), standing or not, so the commit finds every entry
it moves from the issue table and the marks (`Laws.Step.ordered_covers`). -/
structure RenameCovered (s : State) : Prop where
  scopes : ∀ entry ∈ s.scopes, entry.id.fresh = false → entry.position.isFresh = false ∧
    (∀ owner, entry.occurrence = some owner → owner.ordinal.isFresh = false) ∧
    ∀ name, entry.calledInstance = some name → name.unresolved = false
  occurrences : ∀ occurrence ∈ s.occurrences, occurrence.id.ordinal.isFresh = false →
    occurrence.position.isFresh = false ∧ occurrence.activation.isFresh = false ∧
      ContinuationSettled occurrence.continuation
  continuations : ∀ occurrence ∈ s.occurrences, ContinuationIssued s occurrence.continuation
  /-- A fresh activation of an occurrence is in the issue table (`State.activate`), so the commit numbers it. -/
  activations : ∀ occurrence ∈ s.occurrences, ∀ unit index, occurrence.activation = .fresh unit index →
    ∃ slot, s.issued[Issue.fresh unit index]? = some (.activation slot)
  /-- A fresh order position of an open item is in the issue table (`State.issuePosition`), as `IssuedBelow.positions`
  says of a scope occurrence's. -/
  itemPositions : ∀ item ∈ itemList s.openItems, ∀ unit index, item.position = .fresh unit index →
    s.issued[Issue.fresh unit index]? = some .position
  items : ∀ item ∈ itemList s.openItems, item.id.ordinal.isFresh = false → item.position.isFresh = false ∧
    ∀ host, item.attachedTo = some host → host.ordinal.isFresh = false
  held : ∀ (k : OccurrenceId) v, s.slots.heldMap[k]? = some v → v = k.scope ∧ k.scope ∈ standingKeys s ∧
    OccurrenceIssued s k
  bodies : ∀ (k : OccurrenceId) v, s.slots.multiInstanceMap[k]? = some v → v.scope ∈ standingKeys s ∧
    ∀ entry ∈ s.scopes, entry.id = v.scope → entry.parent = some k.scope ∧ entry.occurrence = some k
  touched : ∀ (k : OccurrenceId) v, s.slots.multiInstanceMap[k]? = some v → k.ordinal.isFresh = false →
    s.slots.touchedBodies.contains k = false → v.scope.fresh = false ∧ ∀ x, x ∈ v.active → x.fresh = false
  begins : ∀ request, Queued s request → BeginCovered s request
  runsStanding : RunsStanding s
  resumesIssued : ResumesIssued s
  runTriggers : RunTriggersCounted s
  records : RecordsTabled s s.slots.compensation
  committed : TouchedCommitted s.slots.compensation

/-- The reservation `id` may begin in the scope occurrence `scope`: it was issued, and while it stands it is unbegun, no
item waits for it or hangs on it, it lies in `scope`'s process instance, so its key is the one its begin journals
(`State.beginOccurrence` places a reservation in the request's scope occurrence), and it is no job's anchor, which only
its job's run completes (`Feature.Subscriptions.fireJob`; PROPOSAL AD8: the clause `Step.begin` relies on). -/
def Beginnable (s : State) (scope : ScopeOccurrenceId) (id : OccurrenceId) : Prop :=
  OccurrenceIssued s id ∧ ∀ occurrence ∈ s.occurrences, occurrence.id = id → occurrence.begun = false ∧
    (∀ item ∈ itemList s.openItems, item.id.occurrence ≠ id ∧ item.attachedTo ≠ some id) ∧
    (scope ∈ scopeIds s → s.instanceOf scope = s.instanceOf occurrence.scope) ∧ occurrence.role ≠ .job

/-- A feature slot, a queued compensation or a queued raise will complete the occurrence `id`: a join parks it, a
Multi-Instance body runs on it, a compensation run resumes it once it ends, or it is the Activity a raise leaves once
its search has decided (`Feature.Propagation.hostLeaves`; what `SlotsSettled` reads). -/
def SlotCompletes (s : State) (id : OccurrenceId) : Prop :=
  (∃ waiting ∈ s.slots.parked, waiting.occurrence = id) ∨ (∃ run ∈ s.slots.multiInstances, run.occurrence = id) ∨
    (∃ run ∈ s.slots.compensation.runs, ∃ leave, run.resume = some (.complete id leave)) ∨
    (∃ scope activity trigger leave resume,
      Signal.compensate scope activity trigger leave (some (.complete id resume)) ∈ allSignals s) ∨
    ∃ raised origin, Signal.raise raised origin ∈ allSignals s ∧ origin.host = some id

/-- What a slot completes in a state with the same slots and fewer queued signals, it completes in the other. -/
theorem SlotCompletes.shrink {before after : State} (slots : after.slots = before.slots)
    (signals : ∀ signal ∈ allSignals after, signal ∈ allSignals before) {id : OccurrenceId}
    (completes : SlotCompletes after id) :
    SlotCompletes before id := by
  rw [SlotCompletes, ← slots]
  rcases completes with parked | bodies | runs | ⟨scope, activity, trigger, rest⟩ | ⟨raised, origin, member, host⟩
  · exact .inl parked
  · exact .inr (.inl bodies)
  · exact .inr (.inr (.inl runs))
  · obtain ⟨leave, resume, member⟩ := rest
    exact .inr (.inr (.inr (.inl ⟨scope, activity, trigger, leave, resume, signals _ member⟩)))
  · exact .inr (.inr (.inr (.inr ⟨raised, origin, signals _ member, host⟩)))

/-- Nothing claims the reservation `id`: no queued begin names it, and no queued completion or feature slot completes
it. -/
def Unclaimed (s : State) (id : OccurrenceId) : Prop :=
  (∀ request, Queued s request → id ∉ names request) ∧
    (∀ leave writes rule, Signal.complete id leave writes rule ∉ allSignals s) ∧ ¬ SlotCompletes s id

/-- The Event Sub-Process start reservation a begin request names (`BeginRequest.inner`) lies, while it stands, in the
scope occurrence the request begins in. -/
def InnerPlaced (s : State) (request : BeginRequest) : Prop :=
  ∀ id ∈ request.inner.toList, ∀ occurrence ∈ s.occurrences, occurrence.id = id → occurrence.scope = request.scope

/-- `first` occurs in `l` before `second`. -/
def Precedes {α : Type} (l : List α) (first second : α) : Prop := [first, second].Sublist l

/-- Begins apart in some order are apart in every order: apartness is symmetric, so it survives taking entries off a
queue view and reordering it (`Fewer`). -/
theorem apart_fewer {β : Type} {begin : BeginRequest → β} {l l' : List β} (fewer : Fewer l' l)
    (apart : ∀ first second, Precedes l (begin first) (begin second) → ∀ id ∈ names first, id ∉ names second) :
    ∀ first second, Precedes l' (begin first) (begin second) → ∀ id ∈ names first, id ∉ names second := by
  let R : β → β → Prop := fun x y => ∀ first second, x = begin first → y = begin second →
    ∀ id ∈ names first, id ∉ names second
  have symm : ∀ {x y}, R x y → R y x := fun r first second same same' id inFirst inSecond =>
    r second first same' same id inSecond inFirst
  have holds : l.Pairwise R := List.pairwise_iff_forall_sublist.mpr fun pair first second same same' => by
    subst same; subst same'; exact apart first second pair
  intro first second pair
  exact List.pairwise_iff_forall_sublist.mp (fewer.pairwise symm holds) pair first second rfl rfl

/-- Each reservation has one claimant, so it begins once: an item attached to a host holds its unbegun reservation
alone, as `State.openSubscription` reserves afresh for each subscription; a queued begin names distinct beginnable reservations,
which no other queued begin or completion names, as a firing that queues a begin closes the item that held its
reservation (`Subscriptions.fireBoundary`, `fireEventStart`). -/
structure ReservationsClaimed (s : State) : Prop where
  attached : ∀ item ∈ itemList s.openItems, item.attachedTo.isSome = true →
    (∃ occurrence ∈ s.occurrences, occurrence.id = item.id.occurrence ∧ occurrence.begun = false) → ∀ other ∈ itemList s.openItems,
      other.id.occurrence = item.id.occurrence → other = item
  named : ∀ request, Queued s request → (names request).Nodup ∧ ∀ id ∈ names request, Beginnable s request.scope id
  signalsApart : ∀ first second, Precedes (allSignals s) (.begin first) (.begin second) →
    ∀ id ∈ names first, id ∉ names second
  tokensApart : ∀ first second, Precedes (allQueuedTokens s) (.begin first) (.begin second) →
    ∀ id ∈ names first, id ∉ names second
  queuesApart : ∀ first second, Signal.begin first ∈ allSignals s → Token.begin second ∈ allQueuedTokens s →
    ∀ id ∈ names first, id ∉ names second
  uncompleted : ∀ request id leave writes rule, Queued s request → id ∈ names request →
    Signal.complete id leave writes rule ∉ allSignals s
  /-- A queued begin names an issued scope occurrence, so a scope occurrence entered later is never the one it
  begins in. -/
  scopesIssued : ∀ request, Queued s request → ScopeIssued s request.scope
  /-- A queued begin's Event Sub-Process start reservation lies in the scope occurrence it begins in, as the firing
  that queues the begin reads both off the item that held it (`Subscriptions.fireEventStart`), so the interrupting
  entry's clearing of that scope occurrence keeps it housed (`Scopes.arriveScope`). -/
  innerPlaced : ∀ request, Queued s request → InnerPlaced s request

/-! ## What the slots complete -/

/-- The occurrence `id` has begun: it was issued, it is begun while it stands, and no queued begin names it, so a
completion of it completes no reservation (`ReservationsClaimed.uncompleted`). -/
def Settled (s : State) (id : OccurrenceId) : Prop :=
  OccurrenceIssued s id ∧ (∀ occurrence ∈ s.occurrences, occurrence.id = id → occurrence.begun = true) ∧
    ∀ request, Queued s request → id ∉ names request

/-- A Multi-Instance run's active instances were entered below its body's scope occurrence: each was issued, and while
it stands its parent is the body's (`MultiInstance.beginInstances`), so the instance a completion leaves is never the
root and leaving it keeps the body's scope occurrence standing. -/
def Placed (s : State) (run : MultiInstanceRun) : Prop :=
  ∀ scope, Iteration.active scope ∈ run.instances → ScopeIssued s scope ∧
    ∀ entry ∈ s.scopes, entry.id = scope → entry.parent = some run.scope

/-- A compensation run's handlers run in context scope occurrences entered below its scope occurrence: each was issued,
and while it stands its parent is the run's (`Compensation.beginHandler`), so releasing a context that stands advances
the run in a scope occurrence that stands (`Compensation.release`); a group's nested run resumes from its own context,
the one it runs in. -/
def RunPlaced (s : State) (run : CompensationRun) : Prop :=
  (∀ context, run.resume = some (.group context) → context = run.scope) ∧
    ∀ context ∈ run.running.keys, ScopeIssued s context ∧
      ∀ entry ∈ s.scopes, entry.id = context → entry.parent = some run.scope

/-- A compensation run in `scope` may end with `resume`: the occurrence it completes has begun, the group context it
releases is `scope` itself (`Compensation.advance`), and where it resumes was issued (`ResumeIssued`). -/
def Resumable (s : State) (scope : ScopeOccurrenceId) (resume : Resume) : Prop :=
  (∀ occurrence leave, resume = .complete occurrence leave → Settled s occurrence) ∧
    (∀ context, resume = .group context → context = scope) ∧ ResumeIssued s (some resume)

/-- What the feature slots and a queued compensation will complete has begun: the occurrences parked at a join
(`Feature.Flow.join` completes them when it fires), a Multi-Instance body's occurrence (`MultiInstance.finish`), and
the occurrence a compensation run, or a queued one, completes once it ends (`Compensation.advance`), and the Activity a
queued raise leaves once its search has decided (`Propagation.hostLeaves`), whose effect failed while it waited for it
(`Worked`). Each arrived, entered, threw or worked while begun, and an identity is never issued again (`IssuedBelow`). A
body's instances are `Placed` and its indexes `Coherent` with them, a compensation run's handler contexts `RunPlaced`. -/
structure SlotsSettled (s : State) : Prop where
  parked : ∀ waiting ∈ s.slots.parked, Settled s waiting.occurrence
  bodies : ∀ run ∈ s.slots.multiInstances, Settled s run.occurrence
  resumed : ∀ run ∈ s.slots.compensation.runs, ∀ occurrence leave, run.resume = some (.complete occurrence leave) →
    Settled s occurrence
  queued : ∀ scope activity trigger leave occurrence resume,
    Signal.compensate scope activity trigger leave (some (.complete occurrence resume)) ∈ allSignals s → Settled s occurrence
  placed : ∀ run ∈ s.slots.multiInstances, Placed s run
  coherent : ∀ run ∈ s.slots.multiInstances, Coherent run
  runsPlaced : ∀ run ∈ s.slots.compensation.runs, RunPlaced s run
  /-- A queued compensation releases no group context but its own scope occurrence: `Propagation` queues none that
  resumes a group. -/
  grouped : ∀ scope activity trigger leave context,
    Signal.compensate scope activity trigger leave (some (.group context)) ∈ allSignals s → context = scope
  raised : ∀ raised origin host, Signal.raise raised origin ∈ allSignals s → origin.host = some host → Settled s host

/-- What a slot completes no queued begin names. -/
theorem SlotsSettled.free {s : State} (settled : SlotsSettled s) {request : BeginRequest} (queued : Queued s request)
    {id : OccurrenceId} (named : id ∈ names request) : ¬ SlotCompletes s id := by
  rintro (⟨waiting, member, rfl⟩ | ⟨run, member, rfl⟩ | ⟨run, member, leave, resume⟩ |
    ⟨scope, activity, trigger, rest⟩ | ⟨raised, origin, member, host⟩)
  · exact (settled.parked waiting member).2.2 request queued named
  · exact (settled.bodies run member).2.2 request queued named
  · exact (settled.resumed run member id leave resume).2.2 request queued named
  · obtain ⟨leave, resume, member⟩ := rest
    exact (settled.queued scope activity trigger leave id resume member).2.2 request queued named
  · exact (settled.raised raised origin id member host).2.2 request queued named

/-! ## What an open item waits on -/

/-- No occurrence of `s` with the identity `id` has begun: it is an unbegun reservation, or it is absent. -/
def Unbegun (s : State) (id : OccurrenceId) : Prop :=
  ∀ occurrence ∈ s.occurrences, occurrence.id = id → occurrence.begun = false

/-- An item attached to a host holds an unbegun reservation: only `State.openSubscription` attaches an item, and it
reserves afresh for it, while `State.openItem` opens an unattached item for a begun occurrence; the reservation begins
only once its item has gone. So nothing attached waits on a begun occurrence, which a clearing that keeps one leaves
standing (`Throw.terminate`). -/
def AttachedReserved (s : State) : Prop :=
  ∀ item ∈ itemList s.openItems, item.attachedTo.isSome = true → Unbegun s item.id.occurrence

/-- What an item waits for is a trigger, not work: no effect result or incident command closes it. An asynchronous
continuation's job waits for its job input, as a Timer for its fire, so it awaits a trigger on an unbegun anchor. -/
def AwaitsTrigger (kind : OpenKind) : Prop := kind.view.effect = none ∧ kind.view.incident = none

/-- An item of an element the program declares a start Event, an Event Sub-Process start's, holds an unbegun
reservation alone, which no queued completion completes, and waits for a trigger: `Feature.Subscriptions.trigger`
reads the program to tell such an item from a boundary's or a catch Event's, and begins the Event Sub-Process with the
item's reservation (`ReservationsClaimed.named`), while an item for a begun occurrence (`State.openItem`) is opened only
for an Activity or an intermediate Event, which `Step.dispatch` tells from a start Event by the same query, and only
such an item is completed while it waits or given an effect or an incident (`Feature.Work`). -/
def Typed (program : Program) (s : State) : Prop :=
  ∀ item ∈ itemList s.openItems, ((program.element? item.element).bind (·.start?)).isSome = true →
    Unbegun s item.id.occurrence ∧ (∀ other ∈ itemList s.openItems, other.id.occurrence = item.id.occurrence → other = item) ∧
      (∀ leave writes rule, Signal.complete item.id.occurrence leave writes rule ∉ allSignals s) ∧ AwaitsTrigger item.kind

/-- An item that waits for work, an effect or an incident, waits on a begun occurrence: `State.openItem` opens it for
one and `Feature.Work` turns only such an item into another of them, while a subscription's item, the one that holds a
reservation (`State.openSubscription`), waits for a trigger. So the Activity whose effect failed, which its raise leaves
once the search has decided, has begun (`SlotsSettled.raised`). -/
def Worked (s : State) : Prop :=
  ∀ item ∈ itemList s.openItems, ¬ AwaitsTrigger item.kind → ∀ occurrence ∈ s.occurrences, occurrence.id = item.id.occurrence →
    occurrence.begun = true

/-- An occurrence of an element the program declares an Event numbers under the element's own counter, or, as the anchor
of the Event's asynchronous continuation job (`Program.jobAnchorable`), under its job counter: never as a Multi-Instance
body, which only a looping Activity has (`Step.roleOf`), an Event having no envelope. A preservation fact: every law
reading it carries it across a step, none takes it as a premise. -/
def EventRoles (program : Program) (s : State) : Prop :=
  ∀ occurrence ∈ s.occurrences, ((program.element? occurrence.element).bind (·.event?)).isSome = true →
    occurrence.role = .element ∨ occurrence.role = .job

/-- What a queued raise from an Event, a throw Event or a Message throw's effect, reads of the occurrence its origin
names: `Feature.Propagation.throwerLeaves` completes the standing occurrence keyed by the origin's thrower, so that
occurrence, while it stands, has begun. The thrower's key was issued, so a reservation made later never takes it. -/
def Raisable (program : Program) (s : State) (origin : Origin) : Prop :=
  ((program.element? origin.element).bind (·.event?)).isSome = true →
    ScopeIssued s origin.scope ∧ OccurrenceIssued s origin.thrower ∧
    ∀ occurrence ∈ s.occurrences, occurrence.id = origin.thrower → occurrence.begun = true

/-- Every queued raise is `Raisable`. -/
def RaisesSound (program : Program) (s : State) : Prop :=
  ∀ raised origin, Signal.raise raised origin ∈ allSignals s → Raisable program s origin

/-- An occurrence numbered as a Multi-Instance body is of an element the program declares a Multi-Instance envelope:
`Step.roleOf` numbers a body only for such an element, a reservation numbers under the element's own counter
(`State.reserve`), and an occurrence keeps its role. So `Step.dispatch` hands every body to
`Hooks.arriveMultiInstance` (`Step.bodyLoop?`), and every other hook an occurrence numbered under its element's
counter. An occurrence on its element's job counter, a job's anchor, is of no start Event (`Program.jobAnchorable`), so
the start Event's reservation a begin names is no job's anchor (`Beginnable`). -/
def BodyRoles (program : Program) (s : State) : Prop :=
  ∀ occurrence ∈ s.occurrences, (occurrence.role = .multiInstanceBody →
    (((program.element? occurrence.element).bind (·.envelope?)).bind (·.multiInstance)).isSome = true) ∧
    (occurrence.role = .job → ((program.element? occurrence.element).bind (·.start?)).isSome = false)

/-- Every open item waits for an occurrence numbered under its element's own counter, or an asynchronous continuation's
job for its anchor on the element's job counter, never a Multi-Instance body: `State.openItem` opens an item only for the
occurrence an Activity's or an intermediate Event's hook is handed, which is no body (`BodyRoles`), and
`State.openSubscription` for a fresh reservation, a job's on the job counter (`Feature.Flow.openJob`). So an item's public
identity is that of an occurrence `Step.occurrenceOf?` finds under the item's role: a body and its first instance share
their element and activation, since each role numbers under its own counter (R8). -/
def ItemRoles (s : State) : Prop :=
  ∀ item ∈ itemList s.openItems, ∀ occurrence ∈ s.occurrences, occurrence.id = item.id.occurrence →
    occurrence.role ≠ .multiInstanceBody

/-- Where a repeating Timer may wait: a boundary, or a start Event (`Feature.Subscriptions.Arming.repeats`). -/
def Repeatable (program : Program) (element : ElementId) : Prop :=
  Laws.IL.BoundaryOf program element ∨ ∃ start ∈ program.elements, start.header.id = element ∧ start.start?.isSome = true

/-- Where an item of `kind` stands at `element` (opener reshape P, owner 2026-12-11; hub class H4): a User Task at an
Activity, a Message at an Activity or a subscription's element, a Signal or Timer at a subscription's element, a
repeating one `Repeatable`, an effect or incident at an Activity or an Event, a job where one may anchor, a `before`
job where its flow ends, a `finish` job where none leaves; an `after` job's flow `fireJob` checks. -/
def Sited (program : Program) (kind : OpenKind) (element : ElementId) : Prop :=
  let activity := ((program.element? element).bind (·.activity?)).isSome = true
  (kind.view.userTask.isSome = true → activity) ∧ (kind.view.channel.isSome = true → activity ∨ Laws.IL.Reservable program element) ∧
    (kind.view.signal.isSome = true ∨ kind.view.timer.isSome = true → Laws.IL.Reservable program element) ∧
    (kind.view.effect.isSome = true ∨ kind.view.incident.isSome = true → activity ∨ ((program.element? element).bind (·.event?)).isSome = true) ∧
    (∀ timer, kind.view.timer = some timer → timer.recurrence.isSome = true → Repeatable program element) ∧
    ∀ job, kind.view.job = some job → Laws.IL.JobAnchorable program element ∧
      (∀ incoming, job.phase = .before incoming → program.target? incoming = some element) ∧
      (job.phase = .finish → (program.outgoing? element).any (·.isEmpty) = true)

/-- Every item stands where its kind says, a job on an unbegun anchor on its job counter per phase (R-01 adds one). -/
def ItemsSited (program : Program) (s : State) : Prop :=
  ∀ item ∈ itemList s.openItems, Sited program item.kind item.element ∧ ∀ job, item.kind.view.job = some job →
    ∀ occurrence ∈ s.occurrences, occurrence.id = item.id.occurrence → occurrence.begun = false ∧
      (∀ incoming, job.phase = .before incoming → occurrence.role = .job) ∧
      (∀ flow, job.phase = .after flow → occurrence.role = .job) ∧ (job.phase = .finish → occurrence.role = .job)

/-- The busy index counts `busyScopes` (DC21, DC29): each scope occurrence's count is its multiplicity there, zero when
absent, so a reader may take the index for the list. Every writer of a family the list reads moves the index with it
(`Kernel.Laws.State.BusyIndex`). -/
def BusyCounted (s : State) : Prop := ∀ scope, s.busyCount.getD scope 0 = s.busyScopes.count scope

/-- The called-instance index counts the instances the scope occurrences call (DC21, DC29): each name's count is how
many standing scope occurrences call it, zero when absent, so the commit's liveness read (`Step.instanceLive`) takes the
index for the scope occurrences. Every writer of the scope occurrences moves it with them
(`Kernel.Laws.State.CalledKept`). -/
def CalledIndexed (s : State) : Prop := ∀ name, s.calledIn.getD name 0 = (s.scopes.flatMap (·.calledInstance.toList)).count name

/-- A writer of neither the index nor the scope occurrences keeps it counted. -/
theorem CalledIndexed.frame {s t : State} (indexed : CalledIndexed s) (index : t.calledIn = s.calledIn)
    (scopes : t.scopeMap = s.scopeMap) : CalledIndexed t := fun x => by
  rw [index, scopes_congr scopes]; exact indexed x

/-- The reference index holds each occurrence's identity under its public key and nothing else (DC21, DC29), so a
reference resolves by lookup (`Hooks.Ctx.refOccurrences`). Every writer of the occurrences moves it with them
(`Kernel.Laws.State.Refs`); a writer of the scope occurrences keeps every standing occurrence's key. -/
abbrev RefsIndexed (s : State) : Prop := RefsBy (key s) s.refs s.occurrenceMap

/-- A writer of neither the index nor the occurrences that keeps every occurrence's key keeps it. -/
theorem RefsIndexed.frame {s t : State} (indexed : RefsIndexed s) (index : t.refs = s.refs)
    (occurrences : t.occurrenceMap = s.occurrenceMap) (keys : ∀ o ∈ s.occurrences, key t o = key s o) : RefsIndexed t := by
  unfold RefsIndexed
  rw [index]
  exact indexed.congr (fun x => by rw [occurrences]) fun id o at_ =>
    keys o (mem_occurrenceList.mpr ⟨id, at_⟩)

/-- No two occurrences share a key: their keys are apart in the map. -/
theorem Distinct.apart {s : State} (distinct : Distinct s) : KeysApart (key s) s.occurrenceMap := by
  intro id id' o o' at_ at' same
  have member : o ∈ s.occurrences := mem_occurrenceList.mpr ⟨id, at_⟩
  have member' : o' ∈ s.occurrences := mem_occurrenceList.mpr ⟨id', at'⟩
  rw [← distinct.occurrencesKeyed _ _ at_, ← distinct.occurrencesKeyed _ _ at', nodup_map_eq distinct.keys member member' same]

/-- `State.tokensIn` indexes `State.queuedTokens` (`TokensIndexedBy`). -/
abbrev TokensIndexed (s : State) : Prop := TokensIndexedBy s.tokensIn s.queuedTokens

/-- `State.owners` indexes the owners of `State.scopeMap` (`OwnersIndexedBy`). -/
abbrev OwnersIndexed (s : State) : Prop := OwnersIndexedBy s.owners s.scopeMap

/-- The parking order index indexes the parked arrivals (DC14, DC21), so its reads are the map's (`leastParked_eq`). -/
abbrev ParkedIndexed (s : State) : Prop := Covers s.slots.parkedIndex s.slots.parkedMap

/-- The state invariants together: what holds of every committed state and between any two micro-steps of a closure,
relative to the program the instance runs. -/
structure WellFormed (program : Program) (s : State) : Prop where
  issued : IssuedBelow s
  distinct : Distinct s
  startedOnce : StartedOnce s
  activations : ActivationsKeyed s
  reservations : ReservationsUnstarted s
  owned : Owned s
  rooted : Rooted s
  failure : FailureRecorded s
  queue : QueueSound s
  counted : StartsCounted s
  occurrencesCounted : OccurrencesCounted s
  ownedBelow : OwnedBelow s
  claimed : ReservationsClaimed s
  settled : SlotsSettled s
  attachedReserved : AttachedReserved s
  typed : Typed program s
  worked : Worked s
  roles : EventRoles program s
  raises : RaisesSound program s
  bodyRoles : BodyRoles program s
  itemRoles : ItemRoles s
  issuer : IssuerFresh s
  busy : BusyCounted s
  tokensIn : TokensIndexed s
  owners : OwnersIndexed s
  attached : AttachedIndexed s
  elements : ElementsIndexed s
  holders : HoldersIndexed s.slots.compensation
  retainedIn : RetainedIndexed s.slots.compensation
  resumes : ResumesCounted s.slots.compensation
  reach : ReachCounted s
  called : CalledIndexed s
  refs : RefsIndexed s
  triggers : TriggersCounted s.slots.compensation
  parkedTargets : ParkedTargets program s.slots.parkedMap
  parkedArrived : ParkedArrived s
  parkedIndexed : ParkedIndexed s
  rounds : RoundsCounted s
  /-- The queues' keys belong to units that ran (DC23), so a queue grows by exactly its batch (K0.14). -/
  queues : QueuesKeyed s
  covered : RenameCovered s
  sited : ItemsSited program s

/-- **DC23's `record`**: a parked arrival's occurrence record, while one stands, arrived by the arrival's flow, in the
arrival's scope occurrence (`Owned.occurrenceKeys`), at the element the flow leads to (`ParkedTargets`,
`Owned.occurrenceElements`). -/
theorem WellFormed.parkedRecord {program : Program} {s : State} (formed : WellFormed program s) {waiting : Parked}
    (parked : waiting ∈ s.slots.parked) {occurrence : Occurrence} (present : occurrence ∈ s.occurrences)
    (named : occurrence.id = waiting.occurrence) :
    occurrence.incoming = some waiting.flow ∧ occurrence.scope = waiting.occurrence.scope ∧
      program.target? waiting.flow = some occurrence.element :=
  ⟨formed.parkedArrived waiting parked occurrence present named,
    by rw [← formed.owned.occurrenceKeys occurrence present, named],
    by rw [← formed.owned.occurrenceElements occurrence present, named]; exact (formed.parkedTargets waiting parked).target⟩

/-- A parked arrival's flow leads to a gateway joining at least two flows: the two lookups `Step.offerParked` reports
`parked-without-gateway` for both succeed in a well-formed state. Its third arm, a missing record, is not excluded:
`ParkedArrived` claims nothing of an arrival whose record has left. -/
theorem WellFormed.parkedGateway {program : Program} {s : State} (formed : WellFormed program s) {waiting : Parked}
    (parked : waiting ∈ s.slots.parked) : ∃ element header payload,
      (program.target? waiting.flow).bind program.element? = some element ∧ element.gateway? = some (header, payload) ∧
        2 ≤ payload.incoming.length := by
  have at_ := formed.parkedTargets waiting parked
  rw [at_.target]
  exact at_.join

/-- An open item of a well-formed state with a committed ordinal has it below its occurrence's counter: its occurrence
stands (`Owned.itemOccurrences`). -/
theorem WellFormed.itemBelow {program : Program} {s : State} (formed : WellFormed program s) {item : OpenItem}
    (member : item ∈ itemList s.openItems) {n : Nat} (committed : item.id.ordinal = .committed n) :
    n < s.itemOrdinals.getD item.id.occurrence 0 :=
  (formed.issued.items item member).2.1
    (let ⟨occurrence, present, same, _⟩ := formed.owned.itemOccurrences item member; ⟨occurrence, present, same⟩)
    n committed

/-! ## The scope tree of a well-formed state

`Rooted` and `Distinct` make the scope occurrences a tree: each has one record, so one parent, and a depth below
`State.root`, which grows by one from parent to child, so no parent chain returns to where it started. -/

/-- `Depth s scope n`: `scope` lies `n` parent links below `State.root`. -/
inductive Depth (s : State) : ScopeOccurrenceId → Nat → Prop where
  | root : Depth s State.root 0
  | child (child : ScopeOccurrence) (parent : ScopeOccurrenceId) (depth : Nat) :
      child ∈ s.scopes → child.parent = some parent → Depth s parent depth → Depth s child.id (depth + 1)

/-- A scope occurrence within `State.root` has a depth. -/
theorem Within.depth {s : State} {scope : ScopeOccurrenceId} (within : Within s scope State.root) : ∃ n, Depth s scope n := by
  generalize rooted : State.root = root at within
  induction within with
  | refl => exact ⟨0, rooted ▸ .root⟩
  | parent child parent _ member link _ ih =>
    obtain ⟨n, depth⟩ := ih rooted
    exact ⟨n + 1, .child child parent n member link depth⟩

/-- Two scope occurrences of a state whose identifiers are distinct and which share an identifier are one. -/
theorem scope_unique {s : State} (distinct : Distinct s) {first second : ScopeOccurrence} (one : first ∈ s.scopes)
    (two : second ∈ s.scopes) (same : first.id = second.id) : first = second :=
  nodup_map_eq distinct.scopes one two same

/-- A scope occurrence's depth is one more than its parent's. -/
theorem Depth.parent {s : State} (formed : WellFormed program s) {child : ScopeOccurrence} {parent : ScopeOccurrenceId}
    {n : Nat} (member : child ∈ s.scopes) (link : child.parent = some parent) (depth : Depth s child.id n) :
    ∃ m, n = m + 1 ∧ Depth s parent m := by
  generalize named : child.id = id at depth
  cases depth with
  | root =>
    have := (formed.rooted.2.1 child member).mpr named
    simp [this] at link
  | child other parent' m inside link' depth' =>
    have same := scope_unique formed.distinct member inside named
    subst same
    rw [link] at link'
    cases link'
    exact ⟨m, rfl, depth'⟩

/-- Depths are unique. -/
theorem Depth.unique {s : State} (formed : WellFormed program s) {scope : ScopeOccurrenceId} {n m : Nat}
    (first : Depth s scope n) (second : Depth s scope m) : n = m := by
  induction first generalizing m with
  | root =>
    generalize named : State.root = id at second
    cases second with
    | root => rfl
    | child child _ _ member link _ =>
      have := (formed.rooted.2.1 child member).mpr named.symm
      simp [this] at link
  | child child parent n member link _ ih =>
    obtain ⟨k, rfl, depth⟩ := Depth.parent formed member link second
    rw [ih depth]

/-- A scope occurrence lies no higher than one it is within, and strictly lower when it is another. -/
theorem Within.deeper {s : State} (formed : WellFormed program s) {inner outer : ScopeOccurrenceId} (within : Within s inner outer)
    {n m : Nat} (innerDepth : Depth s inner n) (outerDepth : Depth s outer m) : m ≤ n ∧ (inner ≠ outer → m < n) := by
  induction within generalizing n with
  | refl => exact ⟨Nat.le_of_eq (Depth.unique formed outerDepth innerDepth), fun distinct => absurd rfl distinct⟩
  | parent child parent _ member link _ ih =>
    obtain ⟨k, rfl, depth⟩ := Depth.parent formed member link innerDepth
    have := (ih depth outerDepth).1
    exact ⟨by omega, fun _ => by omega⟩

/-- No scope occurrence's parent lies within it. -/
theorem parent_not_within {s : State} (formed : WellFormed program s) {child : ScopeOccurrence} {parent : ScopeOccurrenceId}
    (member : child ∈ s.scopes) (link : child.parent = some parent) : ¬ Within s parent child.id := fun within => by
  obtain ⟨n, depth⟩ := (formed.rooted.2.2 child member).depth
  obtain ⟨m, rfl, parentDepth⟩ := Depth.parent formed member link depth
  have := (within.deeper formed parentDepth depth).1
  omega

/-- What a scope occurrence with a depth lies within has a depth. -/
theorem Within.depthUp {s : State} (formed : WellFormed program s) {inner outer : ScopeOccurrenceId}
    (within : Within s inner outer) {n : Nat} (depth : Depth s inner n) : ∃ m, Depth s outer m := by
  induction within generalizing n with
  | refl => exact ⟨n, depth⟩
  | parent child parent _ member link _ ih =>
    obtain ⟨k, _, parentDepth⟩ := Depth.parent formed member link depth
    exact ih parentDepth

/-- Two scope occurrences within each other are one. -/
theorem Within.antisymm {s : State} (formed : WellFormed program s) {first second : ScopeOccurrenceId}
    (present : first ∈ scopeIds s) (down : Within s first second) (up : Within s second first) : first = second := by
  obtain ⟨entry, member, same⟩ := List.mem_map.mp present
  obtain ⟨n, firstDepth⟩ := (same ▸ formed.rooted.2.2 entry member).depth
  obtain ⟨m, secondDepth⟩ := down.depthUp formed firstDepth
  by_cases same : first = second
  · exact same
  · have := (down.deeper formed firstDepth secondDepth).2 same
    have := (up.deeper formed secondDepth firstDepth).1
    omega

/-! ## Non-vacuity

A process instance (the root scope occurrence) with a Sub-Process occurrence `subKey` whose scope occurrence `Sub#0`
holds a waiting occurrence `innerKey` and its item at position 4, beside a waiting occurrence `outerKey` of the root and
its item at position 6. The open-item kind is a parameter, so no witness
depends on what an item waits for. -/

def processRoot : ScopeOccurrenceId := .ofSegments []
def subScope : ScopeOccurrenceId := .ofSegments [{ element := ⟨"Sub"⟩, ordinal := 0 }]

/-- The witnesses' occurrence keys, each the first of its element in its scope occurrence; `ghostKey` names no
occurrence. They unfold under `simp`, so distinct keys read as distinct. -/
@[simp] def subKey : OccurrenceId := { scope := processRoot, element := ⟨"Sub"⟩, ordinal := 0 }
@[simp] def innerKey : OccurrenceId := { scope := subScope, element := ⟨"Inner"⟩, ordinal := 0 }
@[simp] def outerKey : OccurrenceId := { scope := processRoot, element := ⟨"Outer"⟩, ordinal := 0 }
@[simp] def timerKey : OccurrenceId := { scope := processRoot, element := ⟨"Timer"⟩, ordinal := 0 }
@[simp] def ghostKey : OccurrenceId := { scope := processRoot, element := ⟨"Ghost"⟩, ordinal := 0 }

def subProcess : Occurrence := { id := subKey, element := ⟨"Sub"⟩, scope := processRoot, activation := 1, position := 1 }
def innerTask : Occurrence := { id := innerKey, element := ⟨"Inner"⟩, scope := subScope, activation := 1, position := 2 }
def outerTask : Occurrence := { id := outerKey, element := ⟨"Outer"⟩, scope := processRoot, activation := 1, position := 3 }

def rootScope : ScopeOccurrence := { id := processRoot, element := none, position := 0 }
def childScope : ScopeOccurrence := { id := subScope, element := some ⟨"Sub"⟩, position := 0, occurrence := some subKey }

def innerItem (kind : OpenKind) : OpenItem := { id := ⟨innerKey, .wait, 0⟩, position := 4, kind, element := ⟨"Inner"⟩, scope := subScope }
def outerItem (kind : OpenKind) : OpenItem := { id := ⟨outerKey, .wait, 0⟩, position := 6, kind, element := ⟨"Outer"⟩, scope := processRoot }

/-- The sample's occurrence counters: one `Sub` and one `Outer` issued in the root, one `Inner` in `Sub#0`. -/
def sampleCounters : TreeMap ScopeSlot Nat compare :=
  (((∅ : Std.ExtTreeMap ScopeSlot Nat compare).insert { parent := processRoot, element := ⟨"Sub"⟩ } 1).insert
    { parent := processRoot, element := ⟨"Outer"⟩ } 1).insert { parent := subScope, element := ⟨"Inner"⟩ } 1

/-- The sample's scope occurrences, read through the map's list view. -/
@[simp] theorem mem_rootChild {x : ScopeOccurrence} :
    x ∈ scopeList (ofScopes [rootScope, childScope]) ↔ x = rootScope ∨ x = childScope := by
  rw [mem_ofScopes (by simp [rootScope, childScope, processRoot, subScope])]; simp

/-- The sample's scope map, named so that a simp set unfolding `rootScope` or `childScope` leaves it whole. -/
def sampleScopes : ScopeMap := ofScopes [rootScope, childScope]

@[simp] theorem mem_sampleScopes {x : ScopeOccurrence} : x ∈ scopeList sampleScopes ↔ x = rootScope ∨ x = childScope :=
  mem_rootChild

/-- The scope map of the root alone. -/
def rootScopes : ScopeMap := ofScopes [rootScope]

@[simp] theorem mem_rootScopes {x : ScopeOccurrence} : x ∈ scopeList rootScopes ↔ x = rootScope := by
  rw [rootScopes, mem_ofScopes (by simp)]; simp

/-- The sample's occurrences, keyed. -/
def sampleOccurrences : OccurrenceMap := ofOccurrences [subProcess, innerTask, outerTask]

@[simp] theorem mem_sampleOccurrences {x : Occurrence} :
    x ∈ occurrenceList sampleOccurrences ↔ x = subProcess ∨ x = innerTask ∨ x = outerTask := by
  rw [sampleOccurrences, mem_ofOccurrences (by simp [subProcess, innerTask, outerTask, processRoot, subScope])]; simp

/-- The sample's occurrences, up to order. -/
theorem sampleOccurrences_perm : (occurrenceList sampleOccurrences).Perm [subProcess, innerTask, outerTask] :=
  occurrenceList_ofOccurrences_perm (by simp [subProcess, innerTask, outerTask, processRoot, subScope])

def sample (kind : OpenKind) : State :=
  { instanceId := "p", scopeMap := sampleScopes, occurrenceMap := sampleOccurrences
    variables := ((∅ : TreeMap ScopeOccurrenceId Variables compare).insert processRoot ((∅ : Variables).insert "a" (.int 1 .unknown))).insert
      subScope ∅
    openItems := ofItems [innerItem kind, outerItem kind]
    itemOrdinals := ((∅ : Std.ExtTreeMap OccurrenceId Nat compare).insert innerKey 1).insert outerKey 1
    occurrenceOrdinals := sampleCounters
    scopeOrdinals := (∅ : Std.ExtTreeMap ScopeSlot Nat compare).insert { parent := processRoot, element := ⟨"Sub"⟩ } 1
    activations := (((∅ : TreeMap ActivationSlot Nat compare).insert ⟨.named "p", ⟨"Inner"⟩, .element⟩ 1).insert
      ⟨.named "p", ⟨"Outer"⟩, .element⟩ 1).insert ⟨.named "p", ⟨"Sub"⟩, .element⟩ 1
    busyCount := ((∅ : TreeMap ScopeOccurrenceId Nat compare).insert processRoot 4).insert subScope 2
    reachIn := reachMark ∅ [(subScope, (innerItem kind).reachKey), (processRoot, (outerItem kind).reachKey),
      (processRoot, .element ⟨"Sub"⟩)]
    owners := ownersOf sampleScopes, attached := itemsOf (·.attachedTo) (ofItems [innerItem kind, outerItem kind])
    elements := itemsOf (·.byElement) (ofItems [innerItem kind, outerItem kind])
    refs := State.refsOf { instanceId := "p", scopeMap := sampleScopes, occurrenceMap := sampleOccurrences } }

/-- The sample's standing keys are its history. -/
theorem sample_historic (kind : OpenKind) : Historic (sample kind) :=
  historic_of_standing
    (fun segment rest member => by
      simp [scopes_eq, sample, rootScope, childScope, processRoot, subScope] at member ⊢
      exact .inl member.2)
    (fun segment rest n member committed => by
      simp [scopes_eq, sample, rootScope, childScope, processRoot, subScope] at member
      obtain ⟨rfl, rfl⟩ := member
      cases committed
      simp [slotCount, sample, processRoot, Std.ExtTreeMap.getD_insert_self])
    (fun segment rest unit index member fresh => by
      simp [scopes_eq, sample, rootScope, childScope, processRoot, subScope] at member
      obtain ⟨rfl, rfl⟩ := member
      cases fresh)
    (fun x member => by
      simp [scopes_eq, sample, rootScope, childScope, processRoot, subScope] at member
      rcases member with rfl | rfl <;> simp [Layered])

/-- The sample's key `Sub#9` lies beyond its root's counter of `Sub`, so it was never issued. -/
theorem sample_unissued {kind : OpenKind} {s : State} (issued : ScopeIssued s (.ofSegments [{ element := ⟨"Sub"⟩, ordinal := 9 }]))
    (scopes : s.scopes = (sample kind).scopes) (ordinals : s.scopeOrdinals = (sample kind).scopeOrdinals) : False := by
  rw [show (.ofSegments [{ element := ⟨"Sub"⟩, ordinal := 9 }] : ScopeOccurrenceId) = processRoot.child ⟨"Sub"⟩ 9 by
    rw [child_eq, processRoot, ScopeOccurrenceId.ofSegments_segments]] at issued
  exact unissued_of_count (parent := processRoot) (by simp [scopes, scopes_eq, sample, rootScope, childScope, processRoot, subScope])
    (by simp [slotCount, ordinals, sample, processRoot, Std.ExtTreeMap.getD_insert_self]) issued

@[simp] theorem mem_sample_itemList {kind : OpenKind} {item : OpenItem} :
    item ∈ itemList (ofItems [innerItem kind, outerItem kind]) ↔ item = innerItem kind ∨ item = outerItem kind := by
  rw [mem_ofItems (by simp [innerItem, outerItem])]; simp

theorem mem_sample_items {kind : OpenKind} {item : OpenItem} :
    item ∈ itemList (sample kind).openItems ↔ item = innerItem kind ∨ item = outerItem kind := by
  rw [sample, mem_ofItems (by simp [innerItem, outerItem])]; simp

theorem root_parentless {s : State} (scopes : s.scopeMap = ofScopes [rootScope, childScope]) :
    ∀ scope ∈ s.scopes, scope.id = processRoot → scope.parent = none := by
  simp [scopes_eq, scopes, rootScope, childScope, processRoot, subScope]

theorem sub_within {kind : OpenKind} : Within (sample kind) subScope processRoot :=
  .parent childScope processRoot processRoot (by simp [scopes_eq, sample, rootScope, childScope, processRoot, subScope])
    (by simp [childScope, subScope, processRoot, ScopeOccurrenceId.parent?_cons]) (.refl _)

theorem root_outside {s : State} (scopes : s.scopeMap = ofScopes [rootScope, childScope]) : ¬ Within s processRoot subScope :=
  fun within => by
  have := Within.parentless (root_parentless scopes) within
  simp [processRoot, subScope] at this

end Kernel.Laws.State
