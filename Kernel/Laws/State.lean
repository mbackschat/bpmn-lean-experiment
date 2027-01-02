module

public import Kernel.Laws.State.Draft
public import Kernel.Laws.State.Reserve
public import Kernel.Laws.State.Transitions
public import Kernel.State.Removal
public import Kernel.State.Called
public import Kernel.State.Variables
public import Kernel.Laws.State.Slots
public import Kernel.Laws.State.Tree
public import Kernel.Laws.State.Subtree
public import Kernel.Laws.State.Wait
import all Kernel.State
import all Kernel.State.Variables
import all Kernel.State.Raise
import all Kernel.State.Failure
import all Kernel.State.Signal

/-! # Laws of the kernel state: the operations

The lemmas about `Kernel.State`'s operations that the proof wave composes: what each does to the fields the invariant
(`Kernel.Laws.State.Invariant`) reads, as the frames of `Kernel.Laws.State.Frames`, `Kernel.Laws.State.Clear` and
`Kernel.Laws.State.Begins` state it; `Kernel.Laws.State.Keeps` composes them into what each keeps of `WellFormed`. This is
the one module that sees their bodies ([module table](../../docs/kernel/ARCHITECTURE-SPEC.md#modules-and-build-shape))
except `Kernel.State.Removal`'s, `Kernel.State.Slots`', `Kernel.State.Tree`'s and `Kernel.State.Called`'s, which
`Kernel.Laws.State.Removal`, `Kernel.Laws.State.Slots`, `Kernel.Laws.State.Tree` and `Kernel.Laws.State.Called` open, so `State.root`'s value is stated here (`root_eq`), and `Kernel.Laws.State.Sample`'s witness that the sample instance
is well-formed reads it through that lemma. What follows from its equations without a body is proved outside it, in
`Kernel.Laws.State.Derived` or, for the scope chain's searches, `Kernel.Laws.State.Chain`. Nothing executable imports
this module.
-/

-- guard-exception(10): the operation lemmas read `Kernel.State`'s bodies, which only this module may open; 2026-12-12:
-- moving `bindLocals`' frame lemmas to `Laws.State.Variables` drew an `import all Kernel.State` finding.

@[expose] public section

namespace Kernel.Laws.State

variable {program : Program}

open Kernel

/-! ## A step's stop (`Halt.failure?`, `Halt.code?`), by constructor, so no reader outside `Step` matches `Halt` -/

@[simp] theorem failure?_failure (stop : FailureOf SemanticCause) : (Halt.failure stop).failure? = some (none, stop) := by
  simp [Halt.failure?]
@[simp] theorem failure?_located (element : ElementId) (stop : FailureOf SemanticCause) :
    (Halt.located element stop).failure? = some (some element, stop) := by simp [Halt.failure?]
@[simp] theorem failure?_request (asked : HostRequest) : (Halt.request asked).failure? = none := by simp [Halt.failure?]

@[simp] theorem code?_rejected (code : String) (stale : Bool) : (Halt.rejected code stale).code? = some code := by
  simp [Halt.code?, Halt.failure?, FailureOf.stopCode]
@[simp] theorem code?_rolledBack (code : String) : (Halt.rolledBack code).code? = some code := by
  simp [Halt.code?, Halt.failure?, FailureOf.stopCode]
@[simp] theorem code?_semanticFailure (cause : SemanticCause) (code : String) :
    (Halt.semanticFailure cause code).code? = some code := by simp [Halt.code?, Halt.failure?, FailureOf.stopCode]
@[simp] theorem code?_unsupported (code : String) : (Halt.unsupported code).code? = some code := by
  simp [Halt.code?, Halt.failure?, FailureOf.stopCode]
@[simp] theorem code?_request (asked : HostRequest) : (Halt.request asked).code? = none := by simp [Halt.code?, Halt.failure?]

/-! ## The readers' bodies

`Kernel.State`'s readers keep their bodies hidden from every importer; these are their equations, and what follows from
them is proved here or above this module. -/

@[simp] theorem isRunning_iff {status : InstanceStatus} : status.isRunning = true ↔ status = .running := by
  cases status <;> simp [InstanceStatus.isRunning, InstanceStatus.endMark?]

/-- A running instance carries no end mark. -/
@[simp] theorem endMark?_running : InstanceStatus.running.endMark? = none := by simp [InstanceStatus.endMark?]

@[simp] theorem isRunning_eq_false {status : InstanceStatus} : status.isRunning = false ↔ status ≠ .running := by
  rw [Ne, ← isRunning_iff, Bool.not_eq_true]

theorem running_ne_failed : InstanceStatus.running ≠ .failed := nofun
theorem completed_ne_failed : InstanceStatus.completed ≠ .failed := nofun
theorem cancelled_ne_failed : InstanceStatus.cancelled ≠ .failed := nofun
theorem terminated_ne_failed : InstanceStatus.terminated ≠ .failed := nofun

theorem handling_eq (state : State) (failure : Option InstanceFailure) :
    state.handling failure = { state with handledError := failure } := by
  unfold State.handling; rfl

theorem interrupt_eq (state : State) (scope : ScopeOccurrenceId) :
    state.interrupt scope = { state with interrupted := state.interrupted.insert scope () } := by
  unfold State.interrupt; rfl

theorem reachReported_def (state : State) (scopes : List ScopeOccurrenceId) (ids : List OccurrenceId) :
    state.reachReported scopes ids =
      if state.slots.parkedMap.isEmpty then state.reporting else scopes ++ ids.map (·.scope) ++ state.reporting := by
  unfold State.reachReported; rfl

/-- The reports read only the parked map and the reports before. -/
theorem reachReported_congr {s t : State} (parked : t.slots.parkedMap = s.slots.parkedMap) (reporting : t.reporting = s.reporting)
    (scopes : List ScopeOccurrenceId) (ids : List OccurrenceId) : t.reachReported scopes ids = s.reachReported scopes ids := by
  rw [reachReported_def, reachReported_def, parked, reporting]

theorem scopeOf?_def (state : State) (id : ScopeOccurrenceId) :
    state.scopeOf? id = (state.scopeMap[id]?).filter (·.id == id) := by
  unfold State.scopeOf?; rfl

/-- The lookup reads only the scope map. -/
theorem scopeOf?_congr {s t : State} (scopes : t.scopeMap = s.scopeMap) (id : ScopeOccurrenceId) :
    t.scopeOf? id = s.scopeOf? id := by
  rw [scopeOf?_def, scopeOf?_def, scopes]

theorem calledAt_def (state : State) (id : ScopeOccurrenceId) :
    state.calledAt id = (state.scopeMap[id]?).toList.filterMap (·.calledInstance) := by
  unfold State.calledAt; rfl

theorem ownedBy_def (state : State) (owner : OccurrenceId) :
    state.ownedBy owner = ownedIn state.owners state.scopeMap owner := by
  unfold State.ownedBy; rfl

theorem reachEntries_def (state : State) : state.reachEntries =
    state.allTokens.flatMap Token.flowReach ++ (itemList state.openItems).flatMap OpenItem.elementReach ++
      state.scopes.flatMap ScopeOccurrence.elementReach ++ state.slots.parked.flatMap Parked.reach ++
      state.slots.held.flatMap Held.reach := by
  unfold State.reachEntries; rfl

theorem idle_def (state : State) (scope : ScopeOccurrenceId) : state.idle scope = (state.busyCount.getD scope 0 == 0) := by
  unfold State.idle; rfl

/-- Idleness reads only the busy index. -/
theorem idle_congr {s t : State} (count : t.busyCount = s.busyCount) : t.idle = s.idle := by
  funext scope; rw [idle_def, idle_def, count]

theorem activationCount_def (state : State) (slot : ActivationSlot) :
    state.activationCount slot = state.activations.getD slot 0 := by
  unfold State.activationCount; rfl

/-- The counter read reads only the activation counters. -/
theorem activationCount_congr {s t : State} (same : t.activations = s.activations) (slot : ActivationSlot) :
    t.activationCount slot = s.activationCount slot := by
  rw [activationCount_def, activationCount_def, same]

theorem occurrence?_def (state : State) (id : OccurrenceId) :
    state.occurrence? id = (state.occurrenceMap[id]?).filter (·.id == id) := by
  unfold State.occurrence?; rfl

theorem busyPut_def (state : State) (occurrence : Occurrence) : state.busyPut occurrence =
    busyUnmark (busyMark state.busyCount occurrence.busy) ((state.occurrenceMap[occurrence.id]?).toList.flatMap Occurrence.busy) := by
  unfold State.busyPut; rfl

theorem idlePut_def (state : State) (occurrence : Occurrence) : state.idlePut occurrence =
    idleReport state.idled state.issuing ((state.occurrenceMap[occurrence.id]?).toList.flatMap Occurrence.busy) := by
  unfold State.idlePut; rfl

theorem root_eq : State.root = ScopeOccurrenceId.ofSegments [] := by
  unfold State.root; rfl

theorem mem_idleReport {reports : IdleReports} {at_ : UnitKey} {scopes : List ScopeOccurrenceId} {count : UnitKey}
    {x : ScopeOccurrenceId} :
    x ∈ (idleReport reports at_ scopes).getD count ∅ ↔
      x ∈ reports.getD count ∅ ∨ count = at_ ∧ x ∈ scopes ∧ x ≠ State.root := by
  rw [Laws.State.idleReport_def, mem_idleInsert, List.mem_filter, bne_iff_ne, ← root_eq]

/-- What a micro-step's body and the hooks its conclusion run keep of the idle scope occurrences of the state `b` the
body started from (DC21, DC29): the issuer, every report, and every scope occurrence other than the root that `s` holds
idle is one `b` held idle, entry for entry, or `s` reports it under the issuer. The closure's idle index reads it
(`Laws.Step.IdleIndexed`). -/
def IdleReported (b s : State) : Prop :=
  s.issuing = b.issuing ∧ (∀ issuer x, x ∈ b.idled.getD issuer ∅ → x ∈ s.idled.getD issuer ∅) ∧
    ∀ entry ∈ s.scopes, entry.id ≠ State.root → s.idle entry.id = true →
      (entry ∈ b.scopes ∧ b.idle entry.id = true) ∨ entry.id ∈ s.idled.getD b.issuing ∅

/-- What a writer of the busy index keeps of idleness from `s` to `t`: every report of `s`, and every scope occurrence
`t` holds idle `s` held idle or `t` reports under its issuer. -/
def IdleStep (s t : State) : Prop :=
  (∀ issuer x, x ∈ s.idled.getD issuer ∅ → x ∈ t.idled.getD issuer ∅) ∧
    ∀ x, x ≠ State.root → t.idle x = true → s.idle x = true ∨ x ∈ t.idled.getD t.issuing ∅

theorem IdleStep.same {s t : State} (count : t.busyCount = s.busyCount) (idled : t.idled = s.idled) : IdleStep s t :=
  ⟨fun _ _ inside => idled ▸ inside, fun x _ idle => .inl (by unfold State.idle at idle ⊢; rw [count] at idle; exact idle)⟩

/-- A writer that marks `marked`, unmarks `unmarked` and reports `reported` under its issuer, which holds every scope
occurrence it unmarks, keeps `IdleStep`. -/
theorem IdleStep.unmark {s t : State} {marked unmarked reported : List ScopeOccurrenceId}
    (count : t.busyCount = busyUnmark (busyMark s.busyCount marked) unmarked)
    (idled : t.idled = idleReport s.idled t.issuing reported) (covers : ∀ x ∈ unmarked, x ∈ reported) : IdleStep s t := by
  refine ⟨fun u x inside => ?_, fun x root idle => ?_⟩
  · rw [idled, mem_idleReport]
    exact .inl inside
  · unfold State.idle at idle ⊢
    rw [count, beq_iff_eq] at idle
    rcases busyUnmark_idle idle with zero | unmarked
    · exact .inl (by rw [zero]; rfl)
    · exact .inr (by rw [idled, mem_idleReport]; exact .inr ⟨rfl, covers _ unmarked, root⟩)

theorem IdleStep.trans {s t u : State} (first : IdleStep s t) (second : IdleStep t u) (issuing : u.issuing = t.issuing) :
    IdleStep s u :=
  ⟨fun _ x inside => second.1 _ x (first.1 _ x inside), fun x root idle => by
    rcases second.2 x root idle with idleT | reported
    · rcases first.2 x root idleT with idleS | reportedT
      · exact .inl idleS
      · exact .inr (second.1 _ x (issuing ▸ reportedT))
    · exact .inr reported⟩

/-- A writer that keeps the issuer and `IdleStep`, and whose scope occurrences are old ones or reported under the
issuer, keeps `IdleReported`. -/
theorem IdleReported.step {b s t : State} (held : IdleReported b s) (issuing : t.issuing = s.issuing) (step : IdleStep s t)
    (scopes : ∀ entry ∈ t.scopes, entry.id ≠ State.root → entry ∈ s.scopes ∨ entry.id ∈ t.idled.getD t.issuing ∅) :
    IdleReported b t := by
  obtain ⟨issuer, grows, local_⟩ := held
  have toB : t.issuing = b.issuing := issuing.trans issuer
  refine ⟨toB, fun u x inside => step.1 u x (grows u x inside), fun entry member root idle => ?_⟩
  rcases scopes entry member root with old | new
  · rcases step.2 _ root idle with idleBefore | new
    · rcases local_ entry old root idleBefore with kept | reportedBefore
      · exact .inl kept
      · exact .inr (step.1 _ _ reportedBefore)
    · exact .inr (toB ▸ new)
  · exact .inr (toB ▸ new)

/-- `IdleReported` reads of its base only the issuer, the reports, the scope occurrences and the busy index. -/
theorem IdleReported.of_base {b b' s : State} (held : IdleReported b' s) (issuing : b'.issuing = b.issuing)
    (idled : b'.idled = b.idled) (scopes : b'.scopeMap = b.scopeMap) (count : b'.busyCount = b.busyCount) : IdleReported b s := by
  obtain ⟨issuer, grows, local_⟩ := held
  refine ⟨issuer.trans issuing, fun u x inside => grows u x (idled ▸ inside), fun entry member root idle => ?_⟩
  rcases local_ entry member root idle with ⟨old, idleB⟩ | reported
  · exact .inl ⟨by simpa only [State.scopes, scopes] using old, by rwa [idle_congr count] at idleB⟩
  · exact .inr (issuing ▸ reported)

theorem IdleReported.refl (b : State) : IdleReported b b :=
  ⟨rfl, fun _ _ inside => inside, fun _ member _ idle => .inl ⟨member, idle⟩⟩

/-- `IdleReported` composes: what `s` reports is reported in `t`, under the one issuer. -/
theorem IdleReported.trans {b s t : State} (first : IdleReported b s) (second : IdleReported s t) : IdleReported b t := by
  obtain ⟨issuer, grows, local_⟩ := first
  obtain ⟨issuer', grows', local'⟩ := second
  refine ⟨issuer'.trans issuer, fun u x inside => grows' u x (grows u x inside), fun entry member root idle => ?_⟩
  rcases local' entry member root idle with ⟨old, idleS⟩ | reported
  · rcases local_ entry old root idleS with kept | reportedS
    · exact .inl kept
    · exact .inr (grows' _ _ reportedS)
  · exact .inr (issuer ▸ reported)

/-- A writer that keeps the scope occurrences, the issuer and `IdleStep` keeps `IdleReported`. -/
theorem IdleReported.kept {b s t : State} (held : IdleReported b s) (scopes : t.scopes = s.scopes)
    (issuing : t.issuing = s.issuing) (step : IdleStep s t) : IdleReported b t :=
  held.step issuing step fun _ member _ => .inl (scopes ▸ member)

/-! ### The checked lookups

`State.scopeOf?` and `State.occurrence?` find one record by one lookup in its map (DC21). -/

theorem occurrence?_some {state : State} {id : OccurrenceId} {occurrence : Occurrence}
    (found : state.occurrence? id = some occurrence) : occurrence ∈ state.occurrences ∧ occurrence.id = id := by
  unfold State.occurrence? at found
  rw [occurrences_eq, occurrenceList_eq]; exact Keyed.checked_some found

/-- The occurrence lookup is the list view's search by key wherever every occurrence sits under its own key. -/
theorem occurrence?_find {state : State} (keyed : OccurrencesKeyed state.occurrenceMap) (id : OccurrenceId) :
    state.occurrence? id = state.occurrences.find? (·.id == id) := by
  unfold State.occurrence?; rw [occurrences_eq, occurrenceList_eq]; exact Keyed.checked_find keyed id

theorem occurrence?_none {state : State} {id : OccurrenceId} (keyed : OccurrencesKeyed state.occurrenceMap)
    (absent : state.occurrence? id = none) : ∀ occurrence ∈ state.occurrences, occurrence.id ≠ id :=
  fun occurrence member same => by
    rw [occurrence?_find keyed] at absent
    simpa [same] using List.find?_eq_none.mp absent occurrence member

/-- What the scope occurrence lookup finds stands under the key it was asked for. -/
theorem scopeOf?_some {state : State} {id : ScopeOccurrenceId} {scope : ScopeOccurrence}
    (found : state.scopeOf? id = some scope) : scope ∈ state.scopes ∧ scope.id = id := by
  unfold State.scopeOf? at found
  rw [scopes_eq, scopeList_eq]; exact Keyed.checked_some found

/-- The occurrence an Error exit's run raises from (`State.exitOwner?`) stands and owns a standing scope occurrence. -/
theorem exitOwner?_some {s : State} {scope : ScopeOccurrenceId} {owner : Occurrence}
    (found : s.exitOwner? scope = some owner) :
    owner ∈ s.occurrences ∧ ∃ entry ∈ s.scopes, entry.id = scope ∧ entry.occurrence = some owner.id := by
  unfold State.exitOwner? at found
  obtain ⟨id, owned, lookup⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨entry, scopeFound, occupied⟩ := Option.bind_eq_some_iff.mp owned
  obtain ⟨member, same⟩ := occurrence?_some lookup
  exact ⟨member, entry, (scopeOf?_some scopeFound).1, (scopeOf?_some scopeFound).2, by rw [same]; exact occupied⟩

theorem exitOwner?_def (s : State) (scope : ScopeOccurrenceId) :
    s.exitOwner? scope = ((s.scopeOf? scope).bind (·.occurrence)).bind s.occurrence? := by
  unfold State.exitOwner?; rfl

theorem exitOrigin_def (owner : Occurrence) (decided : DecidedCatch) : State.exitOrigin owner decided =
    { element := owner.element, scope := owner.scope, activation := owner.activation, thrower := some owner.id,
      host := some owner.id, decided := some decided } := by
  unfold State.exitOrigin; rfl

/-- The scope occurrence lookup is the list view's search by key wherever every scope occurrence sits under its own
key. -/
theorem scopeOf?_find {state : State} (keyed : ScopesKeyed state.scopeMap) (id : ScopeOccurrenceId) :
    state.scopeOf? id = state.scopes.find? (·.id == id) := by
  unfold State.scopeOf?; rw [scopes_eq, scopeList_eq]; exact Keyed.checked_find keyed id

/-- A keyed map's lookup finds each of its scope occurrences under its own key. -/
theorem scopeOf?_of_mem {state : State} (keyed : ScopesKeyed state.scopeMap) {scope : ScopeOccurrence}
    (member : scope ∈ state.scopes) : state.scopeOf? scope.id = some scope := by
  unfold State.scopeOf?; rw [scopes_eq, scopeList_eq] at member; exact Keyed.checked_of_mem keyed member

/-- The lookup finds nothing where no scope occurrence carries the key. -/
theorem scopeOf?_none_of {state : State} {id : ScopeOccurrenceId} (absent : ∀ scope ∈ state.scopes, scope.id ≠ id) :
    state.scopeOf? id = none := by
  unfold State.scopeOf?; rw [scopes_eq, scopeList_eq] at absent; exact Keyed.checked_none_of absent

/-- A scope occurrence stands exactly when the lookup finds one. -/
theorem stands_eq (state : State) (id : ScopeOccurrenceId) : state.stands id = (state.scopeOf? id).isSome := by
  unfold State.stands; rfl

/-- What stands is a scope occurrence under its key. -/
theorem mem_of_stands {state : State} {id : ScopeOccurrenceId} (stands : state.stands id = true) :
    ∃ scope ∈ state.scopes, scope.id = id := by
  obtain ⟨scope, found⟩ := Option.isSome_iff_exists.mp stands
  exact ⟨scope, scopeOf?_some found⟩

/-- A key no scope occurrence of the list view carries does not stand. -/
theorem stands_false_of {state : State} {id : ScopeOccurrenceId} (absent : state.scopes.any (·.id == id) = false) :
    state.stands id = false := by
  rw [stands_eq, scopeOf?_none_of fun scope member same => by simp at absent; exact absent scope member same]; rfl

/-- A scope occurrence of a keyed map stands. -/
theorem stands_of_mem {state : State} (keyed : ScopesKeyed state.scopeMap) {scope : ScopeOccurrence}
    (member : scope ∈ state.scopes) : state.stands scope.id = true := by
  rw [stands_eq, scopeOf?_of_mem keyed member]; rfl

/-- In a keyed map a scope occurrence stands exactly when the list view holds one under its key. -/
theorem stands_any {state : State} (keyed : ScopesKeyed state.scopeMap) (id : ScopeOccurrenceId) :
    state.stands id = state.scopes.any (·.id == id) := by
  rw [stands_eq, scopeOf?_find keyed]
  cases search : state.scopes.find? (·.id == id) with
  | none => simpa using List.find?_eq_none.mp search
  | some scope =>
    simp only [Option.isSome_some]
    exact (List.any_eq_true.mpr ⟨scope, List.mem_of_find?_eq_some search, List.find?_some search⟩).symm

/-- A keyed map's lookup finds each of its occurrences under its own key. -/
theorem occurrence?_of_mem {state : State} (keyed : OccurrencesKeyed state.occurrenceMap) {occurrence : Occurrence}
    (member : occurrence ∈ state.occurrences) : state.occurrence? occurrence.id = some occurrence := by
  unfold State.occurrence?; rw [occurrences_eq, occurrenceList_eq] at member; exact Keyed.checked_of_mem keyed member

/-- The occurrence lookup finds nothing where no occurrence carries the key. -/
theorem occurrence?_none_of {state : State} {id : OccurrenceId} (absent : ∀ occurrence ∈ state.occurrences, occurrence.id ≠ id) :
    state.occurrence? id = none := by
  unfold State.occurrence?; rw [occurrences_eq, occurrenceList_eq] at absent; exact Keyed.checked_none_of absent

/-! ### An owner's scope occurrences

What `State.ownedBy` reads off the owner index (DC21): scope occurrences that stand and name the owner, whatever the
state (`mem_ownedBy`), and, wherever the index indexes the scope occurrences, exactly the filter of `State.scopes` by
owner in its order (`ownedBy_eq`), so a reader that replaced that filter, or a first match in it, reads what it read
(`ownedBy_find?`, `ownedBy_head?`). -/

/-- `State.ownedBy` reads what it finds standing and naming the owner, whatever the state. -/
theorem mem_ownedBy {s : State} {owner : OccurrenceId} {entry : ScopeOccurrence} (member : entry ∈ s.ownedBy owner) :
    entry ∈ s.scopes ∧ entry.occurrence = some owner := by
  obtain ⟨⟨scope, found⟩, named⟩ := mem_ownedIn member
  exact ⟨mem_scopeList.mpr ⟨scope, found⟩, named⟩

/-- **`State.ownedBy` is the filter of the scope occurrences by owner**, in the same order, wherever the owner index
indexes them (`OwnersIndexedBy`). -/
theorem ownedBy_eq {s : State} (indexed : OwnersIndexedBy s.owners s.scopeMap) (owner : OccurrenceId) :
    s.ownedBy owner = s.scopes.filter (·.occurrence == some owner) := by
  rw [State.ownedBy, ownedIn_eq indexed, scopes_eq, scopeList_eq]
  rfl

/-- An occurrence the owner index lists as owning nothing owns no scope occurrence, wherever the index indexes them. -/
theorem ownedBy_nil {s : State} (indexed : OwnersIndexedBy s.owners s.scopeMap) {owner : OccurrenceId}
    (listed : s.ownedBy owner = []) : ∀ scope ∈ s.scopes, scope.occurrence ≠ some owner := fun scope member same => by
  rw [ownedBy_eq indexed, List.filter_eq_nil_iff] at listed
  exact absurd (by simp [same]) (listed scope member)

/-- The first owned scope occurrence `p` selects is the first scope occurrence of the owner that `p` selects. -/
theorem ownedBy_find? {s : State} (indexed : OwnersIndexedBy s.owners s.scopeMap) (owner : OccurrenceId)
    (p : ScopeOccurrence → Bool) :
    (s.ownedBy owner).find? p = s.scopes.find? fun entry => entry.occurrence == some owner && p entry := by
  rw [ownedBy_eq indexed, List.find?_filter]
  congr 1
  funext entry
  rw [Bool.beq_eq_decide_eq]
  simp

/-- The first owned scope occurrence is the first scope occurrence of the owner. -/
theorem ownedBy_head? {s : State} (indexed : OwnersIndexedBy s.owners s.scopeMap) (owner : OccurrenceId) :
    (s.ownedBy owner).head? = s.scopes.find? (·.occurrence == some owner) := by
  rw [ownedBy_eq indexed, List.head?_filter]

/-- A committed count's activation stands at or below its slot's `activationCount`, the counters keyed: `find?` meets
the one entry of the slot. -/
theorem le_activationCount {u : State} {count : ActivationCount} (member : count ∈ u.counts) :
    count.count ≤ u.activationCount { processInstance := count.processInstance, element := count.element, role := count.role } := by
  simp [activationCount_def, Std.ExtTreeMap.getD_eq_getD_getElem?, mem_counts.mp member]

/-- Pruning counters lowers every slot's count. -/
theorem filter_activationCount {u : State} (p : ActivationSlot → Nat → Bool) (slot : ActivationSlot) :
    ({ u with activations := u.activations.filter p } : State).activationCount slot ≤ u.activationCount slot := by
  simp only [activationCount_def, Std.ExtTreeMap.getD_eq_getD_getElem?, Std.ExtTreeMap.getElem?_filter']
  cases u.activations[slot]? with
  | none => simp
  | some n => simp only [Option.filter]; split <;> simp

/-- `State.subtree` reads only the scope occurrences. -/
theorem subtree_congr {s t : State} (scopes : t.scopeMap = s.scopeMap) (le : Issue → Issue → Bool) (scope : ScopeOccurrenceId) :
    t.subtree le scope = s.subtree le scope :=
  subtree_congr_of scopes (scopeOf?_congr scopes) le scope

/-! ## Operations

What `Kernel.State`'s operations do to the fields the laws read. -/

/-- A begin without a reservation issues an occurrence of the requested element, in the requested scope occurrence, on
the requested flow, numbered under `role`. -/
theorem beginOccurrence_fresh {state : State} {request : BeginRequest} {role : ActivationRole} {sourceType : String}
    (fresh : request.reserved = none) :
    (state.beginOccurrence request role sourceType).2.element = request.element ∧
      (state.beginOccurrence request role sourceType).2.scope = request.scope ∧
      (state.beginOccurrence request role sourceType).2.incoming = request.incoming ∧
      (state.beginOccurrence request role sourceType).2.role = role := by
  simp [State.beginOccurrence, fresh]

/-- A begin, of a reservation or fresh, arrives on the requested flow. -/
theorem beginOccurrence_incoming (state : State) (request : BeginRequest) (role : ActivationRole) (sourceType : String) :
    (state.beginOccurrence request role sourceType).2.incoming = request.incoming := by
  simp only [State.beginOccurrence]

/-- A reservation arrives on no flow. -/
theorem reserve_incoming (state : State) (element : ElementId) (scope : ScopeOccurrenceId) (role : ActivationRole := .element) (continuation : Continuation := .flow) (released : Option FlowSource := none) :
    (state.reserve element scope role continuation released).2.incoming = none := by rfl

/-- `State.instanceOf` reads only the scope occurrences and the instance identifier. -/
theorem instanceOf_congr {s t : State} (scopes : t.scopeMap = s.scopeMap) (named : t.instanceId = s.instanceId)
    (x : ScopeOccurrenceId) : t.instanceOf x = s.instanceOf x := by
  have found : t.scopeOf? = s.scopeOf? := by funext id; simp [State.scopeOf?, scopes]
  have called : t.calledRoot = s.calledRoot := by funext id; simp [State.calledRoot, found]
  have go : ∀ segments, State.instanceRoot.go t segments = State.instanceRoot.go s segments := by
    intro segments
    induction segments with
    | nil => simp [State.instanceRoot.go]
    | cons segment rest ih => simp [State.instanceRoot.go, called, State.stands, found, ih]
  simp [State.instanceOf, State.instanceRoot, go, found, named]

/-- `State.definitionSuspended` reads the scope occurrences and the instance entries only. -/
theorem definitionSuspended_congr {s t : State} (scopes : t.scopeMap = s.scopeMap)
    (instances : t.slots.instances = s.slots.instances) : t.definitionSuspended = s.definitionSuspended := by
  have found : t.scopeOf? = s.scopeOf? := by funext id; simp [State.scopeOf?, scopes]
  have called : t.calledRoot = s.calledRoot := by funext id; simp [State.calledRoot, found]
  have go : ∀ segments, State.instanceRoot.go t segments = State.instanceRoot.go s segments := by
    intro segments
    induction segments with
    | nil => simp [State.instanceRoot.go]
    | cons segment rest ih => simp [State.instanceRoot.go, called, State.stands, found, ih]
  funext scope definition
  simp [State.definitionSuspended, State.instanceRoot, go, instances]

/-- `State.parentKey` reads the scope occurrences, the occurrences and the instance identifier only. -/
theorem parentKey_congr {s t : State} (scopes : t.scopeMap = s.scopeMap) (occurrences : t.occurrenceMap = s.occurrenceMap)
    (named : t.instanceId = s.instanceId) (x : ScopeOccurrenceId) : t.parentKey x = s.parentKey x := by
  have found : t.scopeOf? = s.scopeOf? := by funext id; simp [State.scopeOf?, scopes]
  have held : t.occurrence? = s.occurrence? := by funext id; simp [State.occurrence?, occurrences]
  have keyed : t.keyOf = s.keyOf := by funext o; simp [State.keyOf, instanceOf_congr scopes named]
  have go : ∀ segments (scope : ScopeOccurrenceId) (same : scope.segments = segments),
      State.parentKey.go t segments scope same = State.parentKey.go s segments scope same := by
    intro segments
    induction segments with
    | nil => intro scope same; simp [State.parentKey.go]
    | cons segment rest ih => intro scope same; simp [State.parentKey.go, found, held, keyed, ih]
  simp [State.parentKey, go]

/-- `State.parentKey` reads an occurrence only where a standing scope occurrence names it as its owner, so a change
that adds or removes other occurrences keeps it. -/
theorem parentKey_owners {s t : State} (scopes : t.scopeMap = s.scopeMap) (named : t.instanceId = s.instanceId)
    (owners : ∀ entry ∈ s.scopes, ∀ o, entry.occurrence = some o → t.occurrence? o = s.occurrence? o)
    (x : ScopeOccurrenceId) : t.parentKey x = s.parentKey x := by
  have found : t.scopeOf? = s.scopeOf? := by funext id; simp [State.scopeOf?, scopes]
  have keyed : t.keyOf = s.keyOf := by funext o; simp [State.keyOf, instanceOf_congr scopes named]
  have go : ∀ segments (scope : ScopeOccurrenceId) (same : scope.segments = segments),
      State.parentKey.go t segments scope same = State.parentKey.go s segments scope same := by
    intro segments
    induction segments with
    | nil => intro scope same; simp [State.parentKey.go]
    | cons segment rest ih =>
      intro scope same
      simp only [State.parentKey.go, found]
      cases entry : s.scopeOf? scope with
      | none => rfl
      | some entry' =>
        have lookups : entry'.occurrence.bind t.occurrence? = entry'.occurrence.bind s.occurrence? := by
          cases owner : entry'.occurrence with
          | none => rfl
          | some o => simp only [Option.bind_some]; exact owners entry' (scopeOf?_some entry).1 o owner
        simp only [lookups, keyed, ih]
  simp [State.parentKey, go]

/-- An Event's frame calls no instance. -/
theorem eventFrame_uncalled {program : Program} {entry : ScopeOccurrence} (frame : State.eventFrame program entry = true) :
    entry.calledInstance = none :=
  Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp (by simpa only [State.eventFrame] using frame)).1

/-- A compensation handler is published where its run lies or in a scope occurrence that stands. -/
theorem publishedIn_from (state : State) (program : Program) (scope : ScopeOccurrenceId) :
    state.publishedIn program scope = scope ∨ state.stands (state.publishedIn program scope) = true := by
  have go : ∀ segments (scope : ScopeOccurrenceId) (same : scope.segments = segments),
      State.publishedIn.go state program segments scope same = scope ∨
        state.stands (State.publishedIn.go state program segments scope same) = true := by
    intro segments
    induction segments with
    | nil => intro scope same; exact .inl (by simp [State.publishedIn.go])
    | cons segment rest ih =>
      intro scope same
      simp only [State.publishedIn.go]
      split
      · rename_i climbs
        rcases ih (scope.up same) rfl with stays | stands
        · exact .inr (by rw [stays]; exact (Bool.and_eq_true_iff.mp climbs).2)
        · exact .inr stands
      · exact .inl rfl
  exact go scope.segments scope rfl

/-- `State.instanceOf` as a function of the two fields it reads, so a simp normal form (`instanceOf_in`) compares two
states' readings by those fields alone. -/
def instanceOfIn (scopes : ScopeMap) (named : String) (x : ScopeOccurrenceId) : InstanceName :=
  ({ instanceId := named, scopeMap := scopes } : State).instanceOf x

theorem instanceOf_in (t : State) (x : ScopeOccurrenceId) : t.instanceOf x = instanceOfIn t.scopeMap t.instanceId x :=
  (instanceOf_congr (s := t) (t := { instanceId := t.instanceId, scopeMap := t.scopeMap }) rfl rfl x).symm

/-- `State.parentKey` as a function of the three fields it reads, so a simp normal form (`parentKey_in`) compares two
states' readings by those fields alone. -/
def parentKeyIn (scopes : ScopeMap) (occurrences : OccurrenceMap) (named : String) (x : ScopeOccurrenceId) :
    Option OccurrenceKey :=
  ({ instanceId := named, scopeMap := scopes, occurrenceMap := occurrences } : State).parentKey x

theorem parentKey_in (t : State) (x : ScopeOccurrenceId) :
    t.parentKey x = parentKeyIn t.scopeMap t.occurrenceMap t.instanceId x :=
  (parentKey_congr (s := t) (t := { instanceId := t.instanceId, scopeMap := t.scopeMap, occurrenceMap := t.occurrenceMap })
    rfl rfl rfl x).symm

/-- Adding an occurrence that owns no standing scope occurrence keeps every parent key. -/
theorem parentKeyIn_insert {scopes : ScopeMap} {occurrences : OccurrenceMap} {named : String} {id : OccurrenceId}
    (notOwner : ∀ entry ∈ scopeList scopes, entry.occurrence ≠ some id) (o : Occurrence) (x : ScopeOccurrenceId) :
    parentKeyIn scopes (occurrences.insert id o) named x = parentKeyIn scopes occurrences named x := by
  unfold parentKeyIn
  refine parentKey_owners (s := { instanceId := named, scopeMap := scopes, occurrenceMap := occurrences })
    (t := { instanceId := named, scopeMap := scopes, occurrenceMap := occurrences.insert id o }) rfl rfl
    (fun entry member o' owner => ?_) x
  have apart : compare id o' ≠ .eq := fun same =>
    notOwner entry member (by rw [owner, Std.LawfulEqCmp.eq_of_compare same])
  simp only [State.occurrence?, Std.ExtTreeMap.getElem?_insert, apart, ite_false]

/-- `State.refsErase` erases through the record the occurrence map holds (`eraseBy`). -/
theorem refsErase_eq (s : State) (refs : RefIndex) (id : OccurrenceId) :
    s.refsErase refs id = eraseBy s.keyOf s.occurrenceMap refs id := by
  unfold State.refsErase eraseBy
  cases s.occurrenceMap[id]? <;> rfl

/-- Erasing the key of an identity the occurrence map does not hold leaves the reference index as it is. -/
theorem refsErase_none {s : State} {id : OccurrenceId} (absent : s.occurrenceMap[id]? = none) (refs : RefIndex) :
    s.refsErase refs id = refs := by
  unfold State.refsErase; rw [absent]

/-- `State.keyOf` is the key the laws read, as a function. -/
theorem keyOf_eq_key (s : State) : s.keyOf = key s := funext fun _ => by simp only [State.keyOf, key]

/-- `key` as a function of the two fields it reads (`instanceOfIn`). -/
def keyIn (scopes : ScopeMap) (named : String) (occurrence : Occurrence) : OccurrenceKey :=
  key { instanceId := named, scopeMap := scopes } occurrence

theorem key_in (t : State) : key t = keyIn t.scopeMap t.instanceId :=
  funext fun _ => key_congr (instanceOf_congr (s := { instanceId := t.instanceId, scopeMap := t.scopeMap }) (t := t) rfl rfl _)

/-- The reference index rebuilt from the occurrences (`State.refsOf`, as the commit's bulk renaming and the host's
decode rebuild it) indexes them wherever their keys are apart. -/
theorem refsOf_indexed {s : State} (keyed : OccurrencesKeyed s.occurrenceMap) (apart : KeysApart (key s) s.occurrenceMap) :
    RefsBy (key s) s.refsOf s.occurrenceMap := by
  unfold State.refsOf
  rw [keyOf_eq_key]
  exact RefsBy.ofFold keyed apart

/-- `beginOccurrence` places the begun occurrence over its state, without the reservation's record in DC26. -/
theorem beginOccurrence_placed (state : State) (request : BeginRequest) (role : ActivationRole) (sourceType : String) :
    ∃ (base : State) (issued : TreeMap Issue ClaimSlot compare) (issueNext : Nat) (draft : Draft),
      (base = state ∨ ∃ id, base = { state with
        occurrenceMap := state.occurrenceMap.erase id, refs := state.refsErase state.refs id, itemOrdinals := state.itemOrdinals.erase id
        busyCount := busyUnmark state.busyCount ((state.occurrenceMap[id]?).toList.flatMap Occurrence.busy)
        idled := idleReport state.idled state.issuing ((state.occurrenceMap[id]?).toList.flatMap Occurrence.busy), reporting := id.scope :: state.reporting }) ∧
      (state.beginOccurrence request role sourceType).1 = { base with
        issued, issueNext, draft, busyCount := base.busyPut (state.beginOccurrence request role sourceType).2, idled := base.idlePut (state.beginOccurrence request role sourceType).2
        occurrenceMap := base.occurrenceMap.insert (state.beginOccurrence request role sourceType).2.id
          (state.beginOccurrence request role sourceType).2, reporting := base.reachReported [] [(state.beginOccurrence request role sourceType).2.id]
        refs := (base.refsErase base.refs (state.beginOccurrence request role sourceType).2.id).insert
          (base.keyOf (state.beginOccurrence request role sourceType).2) (state.beginOccurrence request role sourceType).2.id } := by
  simp only [State.beginOccurrence, State.recordStart, refsErase_eq, keyOf_eq_key, key_in]
  (split <;> try split) <;> first | exact ⟨state, _, _, _, .inl rfl, rfl⟩ | exact ⟨_, _, _, _, .inr ⟨_, rfl⟩, rfl⟩

theorem startReserved_placed (state : State) (occurrence : Occurrence) (sourceType : String) (unbegun : occurrence.begun = false) :
    ∃ draft, (state.startReserved occurrence sourceType).1 =
      { state with
        draft, busyCount := state.busyPut { occurrence with begun := true }, idled := state.idlePut { occurrence with begun := true }
        occurrenceMap := state.occurrenceMap.insert occurrence.id { occurrence with begun := true }, reporting := state.reachReported [] [occurrence.id] } := by
  simp only [State.startReserved, unbegun, State.recordStart]; exact ⟨_, rfl⟩

/-- `beginOccurrence` keeps the scope occurrences, the variable sets and the logical time. -/
theorem beginOccurrence_keeps (state : State) (request : BeginRequest) (role : ActivationRole) (sourceType : String) :
    (state.beginOccurrence request role sourceType).1.scopeMap = state.scopeMap ∧
      (state.beginOccurrence request role sourceType).1.variables = state.variables ∧
      (state.beginOccurrence request role sourceType).1.logicalTimeMs = state.logicalTimeMs := by
  simp only [State.beginOccurrence, State.recordStart]
  (split <;> try split) <;> simp [State.activate, State.issueOccurrence, State.issue]

/-- An Error raise is no Cancel raise (`Raised.isCancel`), so it queues no trigger. -/
theorem isCancel_error (code : String) (message : Option String) : (Raised.error code message).isCancel = false := by
  simp [Raised.isCancel]

/-- A Cancel raise is one (`Raised.isCancel`), so it queues its origin as a trigger. -/
theorem isCancel_cancel : Raised.cancel.isCancel = true := by
  simp [Raised.isCancel]

/-- `setVariable` changes only the variable sets and the write log. -/
theorem setVariable_same (state : State) (target : ScopeOccurrenceId) (name : String) (value : Value) :
    SameButVariables state (state.setVariable target name value) := by
  unfold State.setVariable
  dsimp only
  split <;> exact {
      scopeMap := rfl, scopeOrdinals := rfl, occurrenceMap := rfl, items := rfl, ordinals := rfl, tokens := rfl, activations := rfl,
      occurrenceOrdinals := rfl, journal := rfl, transitions := rfl, draft := rfl, status := rfl, failure := rfl, signals := rfl,
      queues := .of_eq rfl rfl rfl rfl, instances := fun _ => by apply instanceOf_congr <;> rfl, instanceId := rfl,
      slots := rfl, issued := rfl, issuing := rfl, issueNext := rfl, busyCount := rfl }

/-- `bindLocals` changes only the variable sets. -/
theorem bindLocals_same (state : State) (scope : ScopeOccurrenceId) (locals : List (String × Value)) :
    SameButVariables state (state.bindLocals scope locals) :=
  {
      scopeMap := rfl, scopeOrdinals := rfl, occurrenceMap := rfl, items := rfl, ordinals := rfl, tokens := rfl, activations := rfl,
      occurrenceOrdinals := rfl, journal := rfl, transitions := rfl, draft := rfl, status := rfl, failure := rfl, signals := rfl,
      queues := .of_eq rfl rfl rfl rfl, instances := fun _ => by apply instanceOf_congr <;> rfl, instanceId := rfl,
      slots := rfl, issued := rfl, issuing := rfl, issueNext := rfl, busyCount := rfl }

/-- `bindLocals`, whole: only the scope occurrence's variable set changes; for a law that compares states in every
field. -/
theorem bindLocals_eq (state : State) (scope : ScopeOccurrenceId) (locals : List (String × Value)) :
    state.bindLocals scope locals = { state with
      variables := state.variables.insert scope
        (locals.foldl (fun set (name, value) => set.insert name value) (state.variables.getD scope ∅)) } := by
  simp only [State.bindLocals]

/-- The variable sets after `bindLocals`: only the scope occurrence's set changes. -/
theorem bindLocals_variables (state : State) (scope : ScopeOccurrenceId) (locals : List (String × Value)) :
    (state.bindLocals scope locals).variables = state.variables.insert scope
      (locals.foldl (fun set (name, value) => set.insert name value) (state.variables.getD scope ∅)) := by
  simp only [State.bindLocals]

/-- The variable sets after `setVariable`: the target's set, empty if it held none, binds the name to the value. -/
theorem setVariable_variables (state : State) (target : ScopeOccurrenceId) (name : String) (value : Value) :
    (state.setVariable target name value).variables =
      state.variables.insert target ((state.variables.getD target ∅).insert name value) := by
  unfold State.setVariable
  rfl

/-- `setVariable`, whole: the target's set binds the name to the value and the write is logged; for a law that compares
two units' states in every field. -/
theorem setVariable_eq (state : State) (target : ScopeOccurrenceId) (name : String) (value : Value) :
    state.setVariable target name value = { state with
      writes := state.writes ++ [{ scope := target, name,
                                   kind := if (state.variables.getD target ∅).contains name then .update else .create }]
      variables := state.variables.insert target ((state.variables.getD target ∅).insert name value) } := by
  simp only [State.setVariable]

/-- `setUnoffered`, whole: the target's set binds the name to the value and no write is logged. -/
theorem setUnoffered_eq (state : State) (target : ScopeOccurrenceId) (name : String) (value : Value) :
    state.setUnoffered target name value = { state with
      variables := state.variables.insert target ((state.variables.getD target ∅).insert name value) } := by
  unfold State.setUnoffered State.setVariable
  rfl

/-- `setVariableAs` is `setVariable` for offered writes and `setUnoffered` for the rest. -/
theorem setVariableAs_cases (state : State) (offered : Bool) (target : ScopeOccurrenceId) (name : String) (value : Value) :
    state.setVariableAs offered target name value = state.setVariable target name value ∨
      state.setVariableAs offered target name value = state.setUnoffered target name value := by
  cases offered <;> simp [State.setVariableAs]

/-- `setUnoffered` changes only the variable sets. -/
theorem setUnoffered_same (state : State) (target : ScopeOccurrenceId) (name : String) (value : Value) :
    SameButVariables state (state.setUnoffered target name value) := by
  rw [setUnoffered_eq]
  exact {
      scopeMap := rfl, scopeOrdinals := rfl, occurrenceMap := rfl, items := rfl, ordinals := rfl, tokens := rfl, activations := rfl,
      occurrenceOrdinals := rfl, journal := rfl, transitions := rfl, draft := rfl, status := rfl, failure := rfl, signals := rfl,
      queues := .of_eq rfl rfl rfl rfl, instances := fun _ => by apply instanceOf_congr <;> rfl, instanceId := rfl,
      slots := rfl, issued := rfl, issuing := rfl, issueNext := rfl, busyCount := rfl }

/-- `setVariableAs` changes only the variable sets and the write log. -/
theorem setVariableAs_same (state : State) (offered : Bool) (target : ScopeOccurrenceId) (name : String) (value : Value) :
    SameButVariables state (state.setVariableAs offered target name value) := by
  rcases setVariableAs_cases state offered target name value with same | same <;> rw [same]
  · exact setVariable_same state target name value
  · exact setUnoffered_same state target name value

/-- The variable sets after `setUnoffered` are those after `setVariable`. -/
theorem setUnoffered_variables (state : State) (target : ScopeOccurrenceId) (name : String) (value : Value) :
    (state.setUnoffered target name value).variables = (state.setVariable target name value).variables := by
  unfold State.setUnoffered
  rfl

/-- The variable sets after `setVariableAs` are those after `setVariable`. -/
theorem setVariableAs_variables (state : State) (offered : Bool) (target : ScopeOccurrenceId) (name : String)
    (value : Value) : (state.setVariableAs offered target name value).variables = (state.setVariable target name value).variables := by
  rcases setVariableAs_cases state offered target name value with same | same <;> rw [same]
  exact setUnoffered_variables state target name value

/-- A scope occurrence's own variables are its set's list view, in name order. -/
theorem ownVariables_eq (state : State) (scope : ScopeOccurrenceId) :
    state.ownVariables scope = (state.variables.getD scope ∅).toList := by
  simp only [State.ownVariables]

/-- `removeVariable` changes only the variable sets and the write log. -/
theorem removeVariable_same (state : State) (target : ScopeOccurrenceId) (name : String) :
    SameButVariables state (state.removeVariable target name) :=
  {
      scopeMap := rfl, scopeOrdinals := rfl, occurrenceMap := rfl, items := rfl, ordinals := rfl, tokens := rfl, activations := rfl,
      occurrenceOrdinals := rfl, journal := rfl, transitions := rfl, draft := rfl, status := rfl, failure := rfl, signals := rfl,
      queues := .of_eq rfl rfl rfl rfl, instances := fun _ => by apply instanceOf_congr <;> rfl, instanceId := rfl,
      slots := rfl, issued := rfl, issuing := rfl, issueNext := rfl, busyCount := rfl }

/-- `keyed` keeps the last binding of each name: a binding enters unless a binding after it has its name. -/
theorem keyed_eq : keyed [] = [] ∧ ∀ (binding : String × Value) (rest : List (String × Value)),
    keyed (binding :: rest) = if (keyed rest).any (·.1 == binding.1) then keyed rest else binding :: keyed rest :=
  ⟨rfl, fun _ _ => rfl⟩

/-! ### What `Step` reads of the operations it applies -/

/-- A fresh begin issues its occurrence's key, then its activation, as the running unit's next two issues (KD5): what it
begins and what it tables read the issuer and the request alone (`Laws.Step.begins_commute`). -/
theorem beginOccurrence_issues {s : State} {request : BeginRequest} (fresh : request.reserved = none) (role : ActivationRole)
    (sourceType : String) : (s.beginOccurrence request role sourceType).2 = ⟨⟨request.scope, request.element, .fresh s.issuing s.issueNext⟩,
      request.element, request.scope, .fresh s.issuing (s.issueNext + 1), .fresh s.issuing s.issueNext, role, request.continuation, request.incoming, true, none⟩ ∧
    (s.beginOccurrence request role sourceType).1.issued = (s.issued.insert (.fresh s.issuing s.issueNext) (.occurrence ⟨request.scope, request.element⟩)).insert
      (.fresh s.issuing (s.issueNext + 1)) (.activation ⟨s.instanceOf request.scope, request.element, role⟩) := by
  simp [State.beginOccurrence, fresh, State.activate, State.issueOccurrence, State.issue, State.recordStart]

/-- A fresh begin, whole: the begun occurrence (`beginOccurrence_issues`) inserted under its key with its busy entries
and start fact, its two issues tabled; for a law that compares two units' begins in every field. -/
theorem beginOccurrence_eq {s : State} {request : BeginRequest} (fresh : request.reserved = none) (role : ActivationRole)
    (sourceType : String) :
    s.beginOccurrence request role sourceType =
      let begun : Occurrence := ⟨⟨request.scope, request.element, .fresh s.issuing s.issueNext⟩, request.element, request.scope,
        .fresh s.issuing (s.issueNext + 1), .fresh s.issuing s.issueNext, role, request.continuation, request.incoming, true, none⟩
      ({ s with
          issued := (s.issued.insert (.fresh s.issuing s.issueNext) (.occurrence ⟨request.scope, request.element⟩)).insert
            (.fresh s.issuing (s.issueNext + 1)) (.activation ⟨s.instanceOf request.scope, request.element, role⟩)
          issueNext := s.issueNext + 2, occurrenceMap := s.occurrenceMap.insert begun.id begun
          busyCount := s.busyPut begun, idled := s.idlePut begun, reporting := s.reachReported [] [begun.id]
          refs := (s.refsErase s.refs begun.id).insert (s.keyOf begun) begun.id
          draft := { s.draft with started := s.draft.started ++
            [{ occurrence := s.keyOf begun, parent := s.parentKey (request.continuation.home?.getD request.scope), sourceType }] } },
        begun) := by
  simp [State.beginOccurrence, fresh, State.activate, State.issueOccurrence, State.issue, State.recordStart, State.busyPut,
    State.keyOf, State.idlePut, State.reachReported, State.refsErase, instanceOf_in]

/-- A fresh begin numbers its occurrence under the role it is given. -/
theorem beginOccurrence_role_fresh {state : State} {request : BeginRequest} (role : ActivationRole) (sourceType : String)
    (found : request.reserved.bind state.occurrence? = none) : (state.beginOccurrence request role sourceType).2.role = role := by
  simp only [State.beginOccurrence, found, State.recordStart]

/-- A begin of a reservation keeps the reservation's role. -/
theorem beginOccurrence_role_reserved {state : State} {request : BeginRequest} (role : ActivationRole) (sourceType : String)
    {reserved : Occurrence} (found : request.reserved.bind state.occurrence? = some reserved) :
    (state.beginOccurrence request role sourceType).2.role = reserved.role := by
  simp only [State.beginOccurrence, found, State.recordStart]
  split <;> rfl

/-- `beginOccurrence` holds the occurrence it begins, begun. -/
theorem beginOccurrence_mem (state : State) (request : BeginRequest) (role : ActivationRole) (sourceType : String) :
    (state.beginOccurrence request role sourceType).2 ∈ (state.beginOccurrence request role sourceType).1.occurrences ∧
      (state.beginOccurrence request role sourceType).2.begun = true ∧
      (state.beginOccurrence request role sourceType).2.scope = request.scope ∧
      (state.beginOccurrence request role sourceType).1.scopes = state.scopes := by
  refine ⟨?_, ?_, ?_, scopes_congr (beginOccurrence_keeps state request role sourceType).1⟩ <;>
    simp only [State.beginOccurrence, State.recordStart]
  · (split <;> try split) <;> simp [State.activate, State.issueOccurrence, State.issue, occurrences_eq, mem_occurrenceList_insert_self]

/-- `startReserved` holds the occurrence it starts, begun, under its identity and in its scope occurrence, and keeps
the scope occurrences. -/
theorem startReserved_facts {state : State} {occurrence : Occurrence} (sourceType : String)
    (member : occurrence ∈ state.occurrences) :
    (state.startReserved occurrence sourceType).2 ∈ (state.startReserved occurrence sourceType).1.occurrences ∧
      (state.startReserved occurrence sourceType).2.begun = true ∧
      (state.startReserved occurrence sourceType).2.id = occurrence.id ∧
      (state.startReserved occurrence sourceType).2.scope = occurrence.scope ∧
      (state.startReserved occurrence sourceType).1.scopeMap = state.scopeMap ∧
      (state.startReserved occurrence sourceType).2.element = occurrence.element ∧
      (state.startReserved occurrence sourceType).1.slots = state.slots := by
  unfold State.startReserved
  split
  · rename_i begun
    exact ⟨member, begun, rfl, rfl, rfl, rfl, rfl⟩
  · refine ⟨?_, by rfl, by rfl, by rfl, by rfl, by rfl, by rfl⟩
    simp only [State.recordStart, occurrences_eq]
    exact mem_occurrenceList_insert_self

theorem recordEnd_scopes (state : State) (key : OccurrenceKey) (terminal : Terminal) :
    (state.recordEnd key terminal).scopes = state.scopes := by
  simp only [State.recordEnd, State.scopes]

theorem recordEnd_scopeMap (state : State) (key : OccurrenceKey) (terminal : Terminal) :
    (state.recordEnd key terminal).scopeMap = state.scopeMap := by
  simp only [State.recordEnd]

/-- The operations that only append to or filter one field. -/
theorem signal_eq (state : State) (signal : Signal) : state.signal signal = { state with batchSignals := state.batchSignals ++ [signal] } := by
  simp only [State.signal]

/-- A listener's raise queues its signal carrying, after what its origin carries, the writes no stage offered, which it
marks offered. -/
theorem raiseCarrying_eq (state : State) (event : Raised) (origin : Origin) :
    state.raiseCarrying event origin = { state with draft := { state.draft with offered := state.writes.length } }.signal
      (.raise event { origin with offers := origin.offers ++ state.writes.drop state.draft.offered }) := by
  simp only [State.raiseCarrying, State.carryUnoffered]

/-- A carry marks the micro-step's writes offered and hands them on after `carried`. -/
theorem carryUnoffered_eq (state : State) (carried : List WriteEvent) :
    state.carryUnoffered carried = ({ state with draft := { state.draft with offered := state.writes.length } },
      carried ++ state.writes.drop state.draft.offered) := by
  simp only [State.carryUnoffered]

theorem markEndRaised_eq (state : State) (id : OccurrenceId) :
    state.markEndRaised id = { state with endRaised := state.endRaised.insert id () } := by
  simp only [State.markEndRaised]

@[simp] theorem markEndRaised_occurrences (state : State) (id : OccurrenceId) :
    (state.markEndRaised id).occurrences = state.occurrences := by
  rw [markEndRaised_eq]

theorem issue_eq (state : State) (slot : ClaimSlot) : state.issue slot =
    ({ state with issueNext := state.issueNext + 1
                  issued := state.issued.insert (.fresh state.issuing state.issueNext) slot },
      .fresh state.issuing state.issueNext) := by
  simp only [State.issue]

theorem activate_eq (state : State) (processInstance : InstanceName) (element : ElementId) (role : ActivationRole) :
    state.activate processInstance element role = state.issue (.activation { processInstance, element, role }) := by
  simp only [State.activate]

theorem issuePosition_eq (state : State) : state.issuePosition =
    ({ state with issueNext := state.issueNext + 1
                  issued := state.issued.insert (.fresh state.issuing state.issueNext) .position },
      .fresh state.issuing state.issueNext) := by
  simp only [State.issuePosition, State.issue]

/-- An item takes its position, the running unit's next issue, then its key, the issue after it (DC13, DC12), and is
put under its key (`State.putItem`), of the kind a job created in its occurrence's instance takes (R-31). -/
theorem openItem_eq (state : State) (kind : OpenKind) (occurrence : Occurrence) : state.openItem kind occurrence =
    State.putItem { state with
        issueNext := state.issueNext + 2
        issued := (state.issued.insert (.fresh state.issuing state.issueNext) .position).insert
          (.fresh state.issuing (state.issueNext + 1)) (.item occurrence.id) }
      { id := ⟨occurrence.id, .wait, .fresh state.issuing (state.issueNext + 1)⟩,
        position := .fresh state.issuing state.issueNext,
        kind := kind.created (state.definitionSuspended occurrence.scope) occurrence.element, element := occurrence.element,
        scope := occurrence.scope }
      occurrence := by
  simp only [State.openItem, State.openItemKey, State.issuePosition, State.issueItem, State.issue]

/-- A wait's item is of the kind a job created in its occurrence's instance takes (R-31): an intermediate Timer catch's
Timer under a suspended Timer job definition is suspended, as a subscription's is (`openSubscription_kind`). -/
theorem openItemKey_kind (state : State) (kind : OpenKind) (occurrence : Occurrence) :
    ((state.openItemKey kind occurrence).1.openItems[(state.openItemKey kind occurrence).2]?).map (·.kind) =
      some (kind.created (state.definitionSuspended occurrence.scope) occurrence.element) := by
  simp only [State.openItemKey, State.issuePosition, State.issueItem, State.issue, State.putItem,
    Std.ExtTreeMap.getElem?_insert_self, Option.map_some]

/-- `State.openItemKey`'s state is `State.openItem`'s. -/
theorem openItemKey_fst (state : State) (kind : OpenKind) (occurrence : Occurrence) :
    (state.openItemKey kind occurrence).1 = state.openItem kind occurrence := by
  simp only [State.openItem]

/-- A subscription reserves its occurrence, then issues its item's position and then its key, and puts the item under it
(`State.putItem`). -/
theorem openSubscription_eq (state : State) (kind : OpenKind) (element : ElementId) (scope : ScopeOccurrenceId)
    (site : ItemSite) (released : Option FlowSource := none) :
    (state.openSubscription kind element scope site released).1 =
      State.putItem { (state.reserve element scope site.role .flow released).1 with
          issueNext := (state.reserve element scope site.role .flow released).1.issueNext + 2
          issued := ((state.reserve element scope site.role .flow released).1.issued.insert
            (.fresh (state.reserve element scope site.role .flow released).1.issuing (state.reserve element scope site.role .flow released).1.issueNext) .position).insert
            (.fresh (state.reserve element scope site.role .flow released).1.issuing ((state.reserve element scope site.role .flow released).1.issueNext + 1))
            (.item (state.reserve element scope site.role .flow released).2.id) }
        { id := ⟨(state.reserve element scope site.role .flow released).2.id, .subscription,
            .fresh (state.reserve element scope site.role .flow released).1.issuing ((state.reserve element scope site.role .flow released).1.issueNext + 1)⟩,
          position := .fresh (state.reserve element scope site.role .flow released).1.issuing (state.reserve element scope site.role .flow released).1.issueNext,
          kind := kind.created (state.definitionSuspended scope) element, element, scope, site }
        (state.reserve element scope site.role .flow released).2 := by
  simp only [State.openSubscription, State.issuePosition, State.issueItem, State.issue]

/-- `State.openInstanceJob`'s full record: a reservation continuing into `body`, and its staged instance's job. -/
theorem openInstanceJob_eq (state : State) (dueMs : Nat) (priority : Option Int) (element : ElementId) (scope : ScopeOccurrenceId)
    (body : OccurrenceId) :
    (state.openInstanceJob dueMs priority element scope body).1 =
      State.putItem { (state.reserve element scope .element (.multiInstance body)).1 with
          issueNext := (state.reserve element scope .element (.multiInstance body)).1.issueNext + 2
          issued := ((state.reserve element scope .element (.multiInstance body)).1.issued.insert
            (.fresh (state.reserve element scope .element (.multiInstance body)).1.issuing
              (state.reserve element scope .element (.multiInstance body)).1.issueNext) .position).insert
            (.fresh (state.reserve element scope .element (.multiInstance body)).1.issuing
              ((state.reserve element scope .element (.multiInstance body)).1.issueNext + 1))
            (.item (state.reserve element scope .element (.multiInstance body)).2.id) }
        { id := ⟨(state.reserve element scope .element (.multiInstance body)).2.id, .subscription,
            .fresh (state.reserve element scope .element (.multiInstance body)).1.issuing
              ((state.reserve element scope .element (.multiInstance body)).1.issueNext + 1)⟩,
          position := .fresh (state.reserve element scope .element (.multiInstance body)).1.issuing
            (state.reserve element scope .element (.multiInstance body)).1.issueNext,
          kind := OpenKind.created (state.definitionSuspended scope) element (.job { phase := .staged, dueMs, priority }),
          element, scope, site := .staged }
        (state.reserve element scope .element (.multiInstance body)).2 := by
  simp only [State.openInstanceJob, State.issuePosition, State.issueItem, State.issue]

/-- `State.openInstanceAfterJob`'s full record: a job-counter reservation continuing into `body`, and the instance's
`asyncAfter` job on it (R-04). -/
theorem openInstanceAfterJob_eq (state : State) (dueMs : Nat) (priority : Option Int) (element : ElementId) (scope : ScopeOccurrenceId)
    (body : OccurrenceId) :
    (state.openInstanceAfterJob dueMs priority element scope body).1 =
      State.putItem { (state.reserve element scope .job (.multiInstance body)).1 with
          issueNext := (state.reserve element scope .job (.multiInstance body)).1.issueNext + 2
          issued := ((state.reserve element scope .job (.multiInstance body)).1.issued.insert
            (.fresh (state.reserve element scope .job (.multiInstance body)).1.issuing
              (state.reserve element scope .job (.multiInstance body)).1.issueNext) .position).insert
            (.fresh (state.reserve element scope .job (.multiInstance body)).1.issuing
              ((state.reserve element scope .job (.multiInstance body)).1.issueNext + 1))
            (.item (state.reserve element scope .job (.multiInstance body)).2.id) }
        { id := ⟨(state.reserve element scope .job (.multiInstance body)).2.id, .subscription,
            .fresh (state.reserve element scope .job (.multiInstance body)).1.issuing
              ((state.reserve element scope .job (.multiInstance body)).1.issueNext + 1)⟩,
          position := .fresh (state.reserve element scope .job (.multiInstance body)).1.issuing
            (state.reserve element scope .job (.multiInstance body)).1.issueNext,
          kind := OpenKind.created (state.definitionSuspended scope) element (.job { phase := .counted, dueMs, priority }),
          element, scope, site := .job }
        (state.reserve element scope .job (.multiInstance body)).2 := by
  simp only [State.openInstanceAfterJob, State.issuePosition, State.issueItem, State.issue]

/-- `State.openHandlerJob` is a subscription in the `handler` phase on the handler's job counter in its context (R-07). -/
theorem openHandlerJob_eq (state : State) (dueMs : Nat) (priority : Option Int) (element : ElementId) (context : ScopeOccurrenceId) :
    state.openHandlerJob dueMs priority element context =
      state.openSubscription (.job { phase := .handler, dueMs, priority }) element context .job := by
  simp only [State.openHandlerJob]

/-- A subscription's item is of the kind a job created in its scope occurrence's instance takes (R-31): the one place
a job's suspension at creation is decided. -/
theorem openSubscription_kind (state : State) (kind : OpenKind) (element : ElementId) (scope : ScopeOccurrenceId)
    (site : ItemSite) :
    (state.openSubscription kind element scope site).2.kind = kind.created (state.definitionSuspended scope) element := by
  simp only [State.openSubscription, State.issuePosition, State.issueItem, State.issue]

/-- The item a subscription opens is open under its key. -/
theorem openSubscription_item_mem (state : State) (kind : OpenKind) (element : ElementId) (scope : ScopeOccurrenceId)
    (site : ItemSite) :
    (state.openSubscription kind element scope site).2 ∈ itemList (state.openSubscription kind element scope site).1.openItems := by
  simp only [State.openSubscription, State.issuePosition, State.issueItem, State.issue, State.putItem]
  exact mem_itemList.mpr ⟨_, Std.ExtTreeMap.getElem?_insert_self⟩

/-- A scope occurrence is entered below its parent as the running unit's next issue, which the issue table records
under its slot, then takes the unit's following issue as its order position (DC25), with its locals as one variable set. -/
theorem enterScope_eq {frame : Bool} (state : State) (element : ElementId) (parent : ScopeOccurrenceId)
    (locals : List (String × Value)) (occurrence : Option OccurrenceId) :
    state.enterScope element parent locals occurrence frame =
      ({ state with
          issueNext := state.issueNext + 1 + 1
          issued := (state.issued.insert (.fresh state.issuing state.issueNext) (.scope { parent, element })).insert
            (.fresh state.issuing (state.issueNext + 1)) .position
          scopeMap := state.scopeMap.insert (parent.child element (.fresh state.issuing state.issueNext))
            { id := parent.child element (.fresh state.issuing state.issueNext), element := some element,
               position := .fresh state.issuing (state.issueNext + 1), occurrence, frame }
          owners := ownersPut (ownersDrop state.owners (parent.child element (.fresh state.issuing state.issueNext))
            (ownerIn state.scopeMap (parent.child element (.fresh state.issuing state.issueNext))))
            (parent.child element (.fresh state.issuing state.issueNext)) occurrence
          variables := state.variables.insert (parent.child element (.fresh state.issuing state.issueNext)) (Variables.ofBindings locals),
          busyCount := busyUnmark (busyMark state.busyCount (parent.child element (.fresh state.issuing state.issueNext)).parent?.toList) ((state.scopeMap[parent.child element (.fresh state.issuing state.issueNext)]?).toList.filterMap (·.parent)),
          idled := idleReport state.idled state.issuing (parent.child element (.fresh state.issuing state.issueNext) :: (state.scopeMap[parent.child element (.fresh state.issuing state.issueNext)]?).toList.filterMap (·.parent)),
          reachIn := reachUnmark (reachMark state.reachIn ({ id := parent.child element (.fresh state.issuing state.issueNext), element := some element, position := .fresh state.issuing (state.issueNext + 1), occurrence, frame } : ScopeOccurrence).elementReach)
            ((state.scopeMap[parent.child element (.fresh state.issuing state.issueNext)]?).toList.flatMap ScopeOccurrence.elementReach), reporting := state.reachReported ((({ id := parent.child element (.fresh state.issuing state.issueNext), element := some element, position := .fresh state.issuing (state.issueNext + 1), occurrence, frame } : ScopeOccurrence).elementReach ++ (state.scopeMap[parent.child element (.fresh state.issuing state.issueNext)]?).toList.flatMap ScopeOccurrence.elementReach).map (·.1)),
          calledIn := countUnmark state.calledIn (state.calledAt (parent.child element (.fresh state.issuing state.issueNext))), leftInstances := leftRecord state.leftInstances (state.calledAt (parent.child element (.fresh state.issuing state.issueNext))) },
        parent.child element (.fresh state.issuing state.issueNext)) := by
  simp only [State.enterScope, State.issuePosition, State.issue, ownerIn, State.calledAt, State.reachReported] <;> rfl

theorem enterScope_nextOrder (state : State) (element : ElementId) (parent : ScopeOccurrenceId)
    (locals : List (String × Value)) (occurrence : Option OccurrenceId) :
    (state.enterScope element parent locals occurrence).1.nextOrder = state.nextOrder := by
  rw [enterScope_eq]

theorem recordWrites_eq (state : State) (facts : List WriteFact) :
    state.recordWrites facts = { state with draft := { state.draft with writes := state.draft.writes ++ facts } } := by
  simp only [State.recordWrites]

theorem holdTransient_eq (state : State) (scope : ScopeOccurrenceId) (name : String) :
    state.holdTransient scope name = { state with transients := state.transients.insert (scope, name) } := by
  simp only [State.holdTransient]

/-- The commit's drop of transient variables keeps which scope occurrences hold variables. -/
theorem mem_durableVariables {variables : TreeMap ScopeOccurrenceId Variables compare}
    {transients : List (ScopeOccurrenceId × String)} {scope : ScopeOccurrenceId} :
    scope ∈ State.durableVariables variables transients ↔ scope ∈ variables := by
  unfold State.durableVariables
  induction transients generalizing variables with
  | nil => rfl
  | cons head rest ih => rw [List.foldl_cons, ih]; exact Std.ExtTreeMap.mem_modify

/-- The commit's drop of transient variables keeps the number of scope occurrences holding variables. -/
theorem size_durableVariables {variables : TreeMap ScopeOccurrenceId Variables compare}
    {transients : List (ScopeOccurrenceId × String)} :
    (State.durableVariables variables transients).size = variables.size := by
  unfold State.durableVariables
  induction transients generalizing variables with
  | nil => rfl
  | cons head rest ih => rw [List.foldl_cons, ih]; exact Std.ExtTreeMap.size_modify

theorem recordDropped_eq (state : State) (facts : List DroppedFact) :
    state.recordDropped facts = { state with draft := { state.draft with dropped := state.draft.dropped ++ facts } } := by
  simp only [State.recordDropped]

theorem recordDecision_eq (state : State) (fact : DecisionFact) :
    state.recordDecision fact = { state with draft := { state.draft with decisions := state.draft.decisions ++ [fact] } } := by
  simp only [State.recordDecision]

theorem recordEnd_eq (state : State) (key : OccurrenceKey) (terminal : Terminal) :
    state.recordEnd key terminal = { state with draft := { state.draft with ended := state.draft.ended ++ [(key, terminal)] } } := by
  simp only [State.recordEnd]

/-- Every queued token: the closure's queued content and the running micro-step's batch, a membership view (DC4). -/
theorem allTokens_eq (state : State) : state.allTokens = allQueuedTokens state := by
  simp only [State.allTokens, allQueuedTokens]

/-- `State.queueBatch`'s count of the ungrouped signals it has placed is `signalPlace`. -/
theorem queueSignals_eq (unit : UnitKey) (grouped : Nat → Option UnitKey) (batch : List Signal) (start : Nat)
    (queued : TreeMap UnitKey Signal compare) :
    ((batch.zipIdx start).foldl (fun (queued, place) (signal, index) =>
        match grouped index with
        | some root => (queued.insert root signal, place)
        | none => (queued.insert (unit.signalUnit place) signal, place + 1)) (queued, signalPlace grouped start)).1 =
      (batch.zipIdx start).foldl (fun queued (signal, index) => queued.insert (batchKey unit grouped index) signal) queued := by
  induction batch generalizing start queued with
  | nil => rfl
  | cons first rest ih =>
    simp only [List.zipIdx_cons, List.foldl_cons]
    cases found : grouped start with
    | none => rw [batchKey_none found, ← ih]; simp [signalPlace, found]
    | some root => rw [batchKey_some found, ← ih]; simp [signalPlace, found]

/-- A micro-step's batches move under its unit key, each token keyed by its index in the batch (DC4) and each signal by
`batchKey` (DC30). -/
theorem queueBatch_grouped_eq (state : State) (unit : UnitKey) (grouped : Nat → Option UnitKey) :
    state.queueBatch unit grouped = { state with
    queuedSignals := state.batchSignals.zipIdx.foldl
      (fun queued (signal, index) => queued.insert (batchKey unit grouped index) signal) state.queuedSignals
    queuedTokens := state.batchTokens.zipIdx.foldl (fun queued (token, index) => queued.insert (unit.tokenUnit index) token) state.queuedTokens
    busyCount := busyUnmark state.busyCount (state.batchTokens.zipIdx.filterMap fun (_, index) => (state.queuedTokens[unit.tokenUnit index]?).map (·.busyScope))
    idled := idleReport state.idled state.issuing (state.batchTokens.zipIdx.filterMap fun (_, index) => (state.queuedTokens[unit.tokenUnit index]?).map (·.busyScope))
    tokensIn := state.batchTokens.zipIdx.foldl (fun tokens (token, index) => tokensAdd (tokensReplaced tokens ((state.queuedTokens[unit.tokenUnit index]?).map (·.busyScope)) (unit.tokenUnit index)) token.busyScope (unit.tokenUnit index)) state.tokensIn
    reachIn := reachUnmark state.reachIn (state.batchTokens.zipIdx.flatMap fun (_, index) => (state.queuedTokens[unit.tokenUnit index]?).toList.flatMap Token.flowReach), reporting := state.reachReported ((state.batchTokens.zipIdx.flatMap fun (_, index) => (state.queuedTokens[unit.tokenUnit index]?).toList.flatMap Token.flowReach).map (·.1))
    outboxes := if state.batchIntents.isEmpty then state.outboxes else state.outboxes.insert unit state.batchIntents
    batchSignals := [], batchTokens := [], batchIntents := [] } := by
  simp only [State.queueBatch]
  rw [← queueSignals_eq unit grouped state.batchSignals 0 state.queuedSignals]; rfl

/-- `State.queueBatch` leaves no running batch (`Laws.Step.Unbatched`). -/
theorem queueBatch_unbatched (state : State) (unit : UnitKey) (grouped : Nat → Option UnitKey := fun _ => none) :
    (state.queueBatch unit grouped).batchSignals = [] ∧ (state.queueBatch unit grouped).batchTokens = [] ∧
      (state.queueBatch unit grouped).batchIntents = [] := by
  simp [queueBatch_grouped_eq]

/-- The busy scope occurrences: each queued token's, each live open item's, each begun occurrence's, each parent and
each one a feature slot keeps alive. -/
theorem busyScopes_eq (state : State) : state.busyScopes = (allQueuedTokens state).map (·.busyScope) ++
    ((itemList state.openItems).filter fun item => !item.passive).map (·.scope) ++ (state.occurrences.filter (·.begun)).map (·.scope) ++
      state.scopes.filterMap (·.parent) ++ state.slots.keptAlive := by
  simp only [State.busyScopes, State.allTokens, allQueuedTokens]

theorem deferBegins_eq (state : State) (requests : List BeginRequest) : state.deferBegins requests = { state with
      batchTokens := state.batchTokens ++ (requests.map Token.begin).reverse
      busyCount := busyMark state.busyCount (((requests.map Token.begin).reverse).map (·.busyScope)) } := by
  simp only [State.deferBegins]

theorem emit_eq (state : State) (flows : List FlowId) (scope : ScopeOccurrenceId) (source : Option FlowSource) :
    state.emit flows scope source = { state with
      batchTokens := state.batchTokens ++ flows.map (Token.flow · scope source)
      busyCount := busyMark state.busyCount ((flows.map (Token.flow · scope source)).map (·.busyScope)), reachIn := reachMark state.reachIn ((flows.map (Token.flow · scope source)).flatMap Token.flowReach), reporting := state.reachReported (((flows.map (Token.flow · scope source)).flatMap Token.flowReach).map (·.1)) } := by
  simp only [State.emit]

theorem putItem_eq (state : State) (item : OpenItem) (occurrence : Occurrence) : state.putItem item occurrence = { state with
      draft := { state.draft with opened := state.draft.opened ++ [{ occurrence := state.keyOf occurrence, kind := item.kind }] }
      openItems := state.openItems.insert item.id item
      attached := itemsPut (itemsDrop state.attached item.id ((state.openItems[item.id]?).bind (·.attachedTo))) item.id
        item.attachedTo
      elements := itemsPut (itemsDrop state.elements item.id ((state.openItems[item.id]?).bind (·.byElement))) item.id
        item.byElement
      busyCount := busyUnmark (busyMark state.busyCount item.busy) ((state.openItems[item.id]?).toList.flatMap OpenItem.busy), idled := idleReport state.idled state.issuing ((state.openItems[item.id]?).toList.flatMap OpenItem.busy)
      reachIn := reachUnmark (reachMark state.reachIn item.elementReach) ((state.openItems[item.id]?).toList.flatMap OpenItem.elementReach), reporting := state.reachReported ((item.elementReach ++ (state.openItems[item.id]?).toList.flatMap OpenItem.elementReach).map (·.1)) } := by
  simp only [State.putItem]

theorem closeItem_eq (state : State) (id : ItemKey) : state.closeItem id = { state with
      openItems := state.openItems.erase id
      attached := itemsDrop state.attached id ((state.openItems[id]?).bind (·.attachedTo))
      elements := itemsDrop state.elements id ((state.openItems[id]?).bind (·.byElement))
      busyCount := busyUnmark state.busyCount ((state.openItems[id]?).toList.flatMap OpenItem.busy), idled := idleReport state.idled state.issuing ((state.openItems[id]?).toList.flatMap OpenItem.busy)
      reachIn := reachUnmark state.reachIn ((state.openItems[id]?).toList.flatMap OpenItem.elementReach), reporting := state.reachReported (((state.openItems[id]?).toList.flatMap OpenItem.elementReach).map (·.1)) } := by
  simp only [State.closeItem]

/-- `startReserved` keeps the open items, so a premise on them carries to the state it begins. -/
theorem startReserved_openItems (state : State) (occurrence : Occurrence) (sourceType : String) :
    (state.startReserved occurrence sourceType).1.openItems = state.openItems := by
  cases begun : occurrence.begun <;> simp only [State.startReserved, begun, State.recordStart] <;> rfl

theorem removeVariable_variables (state : State) (target : ScopeOccurrenceId) (name : String) :
    (state.removeVariable target name).variables = state.variables.modify target (·.erase name) := by
  simp only [State.removeVariable]

/-! ### What the hooks read of the operations they apply

`State.visible`, `State.owner?`, `State.declaring?` and `State.instanceRoot` search the scope chain by auxiliary
functions of the key that only this module can name. Each equation states its search as some function of fuel, run
from one step per segment of the key and one more, and given one step at a time, so `Kernel.Laws.State.Chain` derives
what they find without opening a body. -/

/-- Whether a scope occurrence is a called instance's root reads its own record alone. -/
theorem calledRoot_eq (state : State) (scope : ScopeOccurrenceId) :
    state.calledRoot scope = ((state.scopeOf? scope).bind (·.calledInstance)).isSome := by
  simp only [State.calledRoot]

/-- An occurrence's own scope occurrence stands, it owns it, and it is no called root. -/
theorem localScope?_owned {state : State} {host : OccurrenceId} {scope : ScopeOccurrenceId}
    (found : state.localScope? host = some scope) :
    ∃ entry, (entry ∈ state.scopes ∧ entry.occurrence = some host ∧ entry.calledInstance = none) ∧ entry.id = scope := by
  obtain ⟨entry, member, same⟩ := Option.map_eq_some_iff.mp (by simpa only [State.localScope?] using found)
  have owned := mem_ownedBy (List.mem_of_find?_eq_some member)
  exact ⟨entry, ⟨owned.1, owned.2, by simpa using List.find?_some member⟩, same⟩

/-- An occurrence has an own scope occurrence exactly when one stands that it owns and no called instance roots, wherever
the owner index indexes the scope occurrences. -/
theorem localScope?_isSome_iff {state : State} (indexed : OwnersIndexedBy state.owners state.scopeMap)
    {host : OccurrenceId} :
    (state.localScope? host).isSome = true ↔
      ∃ entry ∈ state.scopes, entry.occurrence = some host ∧ entry.calledInstance = none := by
  rw [State.localScope?, Option.isSome_map, List.find?_isSome]
  constructor
  · rintro ⟨entry, member, uncalled⟩
    exact ⟨entry, (mem_ownedBy member).1, (mem_ownedBy member).2, by simpa using uncalled⟩
  · rintro ⟨entry, member, owned, uncalled⟩
    exact ⟨entry, by rw [ownedBy_eq indexed, List.mem_filter]; exact ⟨member, by simp [owned]⟩, by simp [uncalled]⟩

/-- The scope occurrence an occurrence owns stands. -/
theorem localScope?_stands {state : State} {host : OccurrenceId} {scope : ScopeOccurrenceId}
    (found : state.localScope? host = some scope) : ∃ entry ∈ state.scopes, entry.id = scope :=
  let ⟨entry, owned, same⟩ := localScope?_owned found
  ⟨entry, owned.1, same⟩

/-- An occurrence's own scope is the first scope occurrence it owns that no called instance roots, else `scope`. -/
theorem ownScope_eq (state : State) (host : OccurrenceId) (scope : ScopeOccurrenceId) :
    state.ownScope host scope = (((state.ownedBy host).find? (·.calledInstance.isNone)).map (·.id)).getD scope := by
  simp only [State.ownScope, State.localScope?]

/-- A frame shows every name but an item of a Scope that encloses the reader and is not the frame's own element. -/
theorem shows_eq (state : State) (program : Program) (reader scope : ScopeOccurrenceId) (name : String) :
    state.shows program reader scope name =
      (program.itemScope? name).all fun element =>
        ((state.scopeOf? scope).bind (·.element)) == some element || (state.declaring? reader element).isNone := by
  unfold State.shows
  cases program.itemScope? name <;> rfl

/-- A search's parent step: the parent of the record it finds, which is its key's parent when the record stands. -/
theorem find_parent (state : State) (x : ScopeOccurrenceId) :
    (state.scopeOf? x).bind (·.parent) = if state.stands x then x.parent? else none := by
  cases found : state.scopeOf? x with
  | none => simp [State.stands, found]
  | some entry =>
    have same : entry.id = x := (scopeOf?_some found).2
    simp [State.stands, found, ScopeOccurrence.parent, same]

/-- A search by key, given fuel one step at a time: the shape `Kernel.Laws.State.Chain` reasons over. The executable
searches climb the key itself, so each needs exactly one step per segment and one more; a run with that much fuel is
the search (`visible_go`, `owner?_go`, `declaring?_go`, `instanceRoot_go`). -/
private def visibleWalk (state : State) (program : Program) (reader : ScopeOccurrenceId) :
    Nat → Option ScopeOccurrenceId → List (String × Value)
  | 0, _ => []
  | _ + 1, none => []
  | fuel + 1, some id => state.frame program reader id ++
      if state.calledRoot id then [] else visibleWalk state program reader fuel ((state.scopeOf? id).bind (·.parent))

private def ownerWalk (state : State) (name : String) : Nat → ScopeOccurrenceId → Option ScopeOccurrenceId
  | 0, _ => none
  | fuel + 1, current =>
    if state.bindsOwn current name then some current
    else if state.calledRoot current then none
    else ((state.scopeOf? current).bind (·.parent)).bind (ownerWalk state name fuel)

private def declaringWalk (state : State) (element : ElementId) : Nat → ScopeOccurrenceId → Option ScopeOccurrenceId
  | 0, _ => none
  | fuel + 1, current =>
    if ((state.scopeOf? current).bind (·.element)) == some element then some current
    else if state.calledRoot current then none
    else ((state.scopeOf? current).bind (·.parent)).bind (declaringWalk state element fuel)

private def rootWalk (state : State) : Nat → ScopeOccurrenceId → ScopeOccurrenceId
  | 0, _ => State.root
  | fuel + 1, current =>
    if state.calledRoot current then current
    else ((state.scopeOf? current).bind (·.parent)).elim State.root (rootWalk state fuel)

private theorem visibleWalk_none (state : State) (program : Program) (reader : ScopeOccurrenceId) (fuel : Nat) :
    visibleWalk state program reader fuel none = [] := by
  cases fuel <;> simp [visibleWalk]

/-- A search's step at a key with no segment: the key is the root, which has no parent. -/
private theorem root_of_nil {scope : ScopeOccurrenceId} (same : scope.segments = []) : scope = State.root :=
  ScopeOccurrenceId.ext (by simp [same, State.root, ScopeOccurrenceId.ofSegments_segments])

private theorem visible_walk (state : State) (program : Program) (reader : ScopeOccurrenceId) :
    ∀ segments (scope : ScopeOccurrenceId) (same : scope.segments = segments) fuel, segments.length < fuel →
      State.visible.go state program reader segments scope same = visibleWalk state program reader fuel (some scope)
  | [], scope, same, fuel + 1, _ => by
    cases root_of_nil same
    simp [State.visible.go, visibleWalk, find_parent, visibleWalk_none, State.root]
  | segment :: rest, scope, same, fuel + 1, enough => by
    simp only [State.visible.go, visibleWalk, find_parent, ScopeOccurrenceId.parent?_up same]
    by_cases stands : state.stands scope <;>
      simp [stands, visible_walk state program reader rest (.ofSegments rest) (ScopeOccurrenceId.ofSegments_segments rest) fuel (by simp at enough; omega), visibleWalk_none]

private theorem owner_walk (state : State) (name : String) :
    ∀ segments (scope : ScopeOccurrenceId) (same : scope.segments = segments) fuel, segments.length < fuel →
      State.owner?.go state name segments scope same = ownerWalk state name fuel scope
  | [], scope, same, fuel + 1, _ => by
    cases root_of_nil same
    simp only [State.owner?.go, ownerWalk, find_parent, State.root, ScopeOccurrenceId.parent?_nil]
    by_cases d : state.bindsOwn (.ofSegments []) name <;> by_cases c : state.calledRoot (.ofSegments []) <;> simp [d, c]
  | segment :: rest, scope, same, fuel + 1, enough => by
    simp only [State.owner?.go, ownerWalk, find_parent, ScopeOccurrenceId.parent?_up same]
    by_cases stands : state.stands scope <;>
      simp [stands, owner_walk state name rest (.ofSegments rest) (ScopeOccurrenceId.ofSegments_segments rest) fuel (by simp at enough; omega)]

private theorem declaring_walk (state : State) (element : ElementId) :
    ∀ segments (scope : ScopeOccurrenceId) (same : scope.segments = segments) fuel, segments.length < fuel →
      State.declaring?.go state element segments scope same = declaringWalk state element fuel scope
  | [], scope, same, fuel + 1, _ => by
    cases root_of_nil same
    simp only [State.declaring?.go, declaringWalk, find_parent, State.root, ScopeOccurrenceId.parent?_nil]
    by_cases c : state.calledRoot (.ofSegments []) <;> simp [c]
  | segment :: rest, scope, same, fuel + 1, enough => by
    simp only [State.declaring?.go, declaringWalk, find_parent, ScopeOccurrenceId.parent?_up same]
    by_cases stands : state.stands scope <;>
      simp [stands, declaring_walk state element rest (.ofSegments rest) (ScopeOccurrenceId.ofSegments_segments rest) fuel (by simp at enough; omega)]

private theorem root_walk (state : State) :
    ∀ segments (scope : ScopeOccurrenceId) (same : scope.segments = segments) fuel, segments.length < fuel →
      State.instanceRoot.go state segments scope same = rootWalk state fuel scope
  | [], scope, same, fuel + 1, _ => by
    cases root_of_nil same
    simp only [State.instanceRoot.go, rootWalk, find_parent, State.root, ScopeOccurrenceId.parent?_nil]
    cases fuel <;> by_cases stands : state.stands (.ofSegments []) <;> simp [stands, rootWalk]
  | segment :: rest, scope, same, fuel + 1, enough => by
    simp only [State.instanceRoot.go, rootWalk, find_parent, ScopeOccurrenceId.parent?_up same]
    by_cases stands : state.stands scope <;>
      simp [stands, root_walk state rest (.ofSegments rest) (ScopeOccurrenceId.ofSegments_segments rest) fuel (by simp at enough; omega)]

/-- `State.visible`: the bindings each frame shows the reader, innermost first, up to and including a called root. -/
theorem visible_go (state : State) (program : Program) (reader : ScopeOccurrenceId) :
    ∃ go : Nat → Option ScopeOccurrenceId → List (String × Value),
      state.visible program reader = go (reader.segments.length + 1) (some reader) ∧ (∀ current, go 0 current = []) ∧
      (∀ fuel, go (fuel + 1) none = []) ∧ ∀ fuel id, go (fuel + 1) (some id) =
        (state.ownVariables id).filter (state.shows program reader id ·.1) ++
          if state.calledRoot id then [] else go fuel ((state.scopeOf? id).bind (·.parent)) :=
  ⟨visibleWalk state program reader, visible_walk state program reader reader.segments reader rfl _ (by omega),
    fun _ => by rfl, fun _ => rfl, fun _ _ => by rfl⟩

/-- `State.owner?`: the first scope occurrence whose frame binds the name, up to and including a called root. -/
theorem owner?_go (state : State) (name : String) :
    ∃ go : Nat → ScopeOccurrenceId → Option ScopeOccurrenceId,
      (∀ scope, state.owner? scope name = go (scope.segments.length + 1) scope) ∧ (∀ current, go 0 current = none) ∧
      ∀ fuel current, go (fuel + 1) current =
        if (state.variables.getD current ∅).contains name then some current
        else if state.calledRoot current then none
        else ((state.scopeOf? current).bind (·.parent)).bind (go fuel) :=
  ⟨ownerWalk state name, fun scope => owner_walk state name scope.segments scope rfl _ (by omega), fun _ => rfl,
    fun _ _ => rfl⟩

/-- `State.declaring?`: the first occurrence of the element, up to and including a called root. -/
theorem declaring?_go (state : State) (element : ElementId) :
    ∃ go : Nat → ScopeOccurrenceId → Option ScopeOccurrenceId,
      (∀ scope, state.declaring? scope element = go (scope.segments.length + 1) scope) ∧ (∀ current, go 0 current = none) ∧
      ∀ fuel current, go (fuel + 1) current =
        if ((state.scopeOf? current).bind (·.element)) == some element then some current
        else if state.calledRoot current then none
        else ((state.scopeOf? current).bind (·.parent)).bind (go fuel) :=
  ⟨declaringWalk state element, fun scope => declaring_walk state element scope.segments scope rfl _ (by omega), fun _ => rfl,
    fun _ _ => rfl⟩

/-- `State.instanceOf`: the identifier its instance root's record calls, else the instance's own. -/
theorem instanceOf_root (state : State) (scope : ScopeOccurrenceId) : state.instanceOf scope =
    ((state.scopeOf? (state.instanceRoot scope)).bind (·.calledInstance)).getD (.named state.instanceId) := by
  simp only [State.instanceOf]

/-- A scope occurrence's process instance is tabled: it is the instance's own name or a called root's. -/
theorem instanceOf_tabled {s : State} (issued : IssuedBelow s) (x : ScopeOccurrenceId) : NameTabled s (s.instanceOf x) := by
  rw [instanceOf_root]
  cases found : s.scopeOf? (s.instanceRoot x) with
  | none => exact trivial
  | some y =>
    cases called : y.calledInstance with
    | none => simp only [Option.bind_some, called, Option.getD_none]; exact trivial
    | some name =>
      simp only [Option.bind_some, called, Option.getD_some]
      exact issued.names y (scopeOf?_some found).1 name called

/-- `State.instanceRoot`: the first called root, else the process root. -/
theorem instanceRoot_go (state : State) :
    ∃ go : Nat → ScopeOccurrenceId → ScopeOccurrenceId,
      (∀ scope, state.instanceRoot scope = go (scope.segments.length + 1) scope) ∧ (∀ current, go 0 current = State.root) ∧
      ∀ fuel current, go (fuel + 1) current =
        if state.calledRoot current then current
        else ((state.scopeOf? current).bind (·.parent)).elim State.root (go fuel) :=
  ⟨rootWalk state, fun scope => root_walk state scope.segments scope rfl _ (by omega), fun _ => rfl, fun _ _ => rfl⟩

/-- A start's fresh instance, which `Kernel.Laws.State.Keeps` reads through this lemma alone. -/
theorem initial_eq (instanceId : String) (variables : List (String × Value)) (businessKey : Option String) :
    State.initial instanceId variables businessKey =
      { instanceId
        scopeMap := (∅ : ScopeMap).insert State.root { id := State.root, element := none, position := 0 }
        variables := (∅ : TreeMap ScopeOccurrenceId Variables compare).insert State.root (Variables.ofBindings variables)
        slots := { instances := (∅ : TreeMap ScopeOccurrenceId InstanceData compare).insert State.root { businessKey } }
        draft := { instances := [{ processInstanceId := .named instanceId, definition := none, businessKey, caller := none }]
                   writes := State.entryFacts (.instance (.named instanceId)) (.instance (.named instanceId)) ∅
                     (Variables.ofBindings variables).toList }
        writes := State.startWrites variables } := by
  simp only [State.initial]

/-! ## Process instances -/

/-- `State.keyOf` is the key the laws read. -/
theorem keyOf_eq (state : State) (occurrence : Occurrence) : state.keyOf occurrence = key state occurrence := by
  simp only [State.keyOf, key]

/-- `State.refsErase` reads only the occurrence map and the process instances. -/
theorem refsErase_congr {s t : State} (occurrences : t.occurrenceMap = s.occurrenceMap) (scopes : t.scopeMap = s.scopeMap)
    (named : t.instanceId = s.instanceId) : t.refsErase = s.refsErase := by
  funext refs id
  rw [refsErase_eq, refsErase_eq, occurrences]
  have keys : t.keyOf = s.keyOf := funext fun o => by
    rw [keyOf_eq, keyOf_eq]
    exact key_congr (instanceOf_congr scopes named _)
  rw [keys]


/-- `State.instanceOf` reads the process instance `InstanceIn` states, in a state whose scope identifiers are distinct
and whose parentless scope occurrences are the root: its search takes one step per segment of the key and one more, and
the chain climbs one segment per step. -/
theorem instanceOf_eq {s : State} (keyed : ScopesKeyed s.scopeMap)
    (parentless : ∀ entry ∈ s.scopes, entry.parent = none → entry.id = State.root) {x : ScopeOccurrenceId}
    {name : InstanceName} {chain : List ScopeOccurrence} (reading : InstanceIn s x name chain)
    (_distinct : (chain.map (·.id)).Nodup) : s.instanceOf x = name := by
  have bound : ∀ {x name chain}, InstanceIn s x name chain → chain.length ≤ x.segments.length + 1 := by
    intro x name chain reading
    induction reading with
    | called => simp
    | up entry parent _ _ _ _ link _ ih =>
      obtain ⟨_, keyed⟩ := ScopeOccurrenceId.parent?_eq_some.mp (by simpa only [ScopeOccurrence.parent] using link)
      simp [keyed]; omega
    | root => simp
  have go : ∀ fuel, chain.length ≤ fuel →
      ((s.scopeOf? (rootWalk s fuel x)).bind (·.calledInstance)).getD (.named s.instanceId) = name := by
    clear _distinct
    induction reading with
    | called entry name member called =>
      intro fuel enough
      obtain ⟨fuel, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by simp at enough; omega⟩
      simp [rootWalk, State.calledRoot, scopeOf?_of_mem keyed member, called]
    | up entry parent name chain member uncalled link _ ih =>
      intro fuel enough
      obtain ⟨fuel, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by simp at enough; omega⟩
      simp only [rootWalk, State.calledRoot, scopeOf?_of_mem keyed member, Option.bind_some, uncalled,
        Option.isSome_none, Bool.false_eq_true, ite_false, link]
      exact ih fuel (by simp at enough; omega)
    | root entry member uncalled orphan =>
      intro fuel enough
      obtain ⟨fuel, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by simp at enough; omega⟩
      have named := parentless entry member orphan
      simp only [rootWalk, State.calledRoot, scopeOf?_of_mem keyed member, Option.bind_some, uncalled,
        Option.isSome_none, Bool.false_eq_true, ite_false, orphan, ← named]
      simp [scopeOf?_of_mem keyed member, uncalled]
  simp only [State.instanceOf]
  rw [show State.instanceRoot s x = rootWalk s (x.segments.length + 1) x from root_walk s x.segments x rfl _ (by omega)]
  exact go _ (bound reading)

/-! ## Issuing and beginning occurrences -/

/-- A reservation numbers its activation by the second of its two issues and leaves the committed counters. -/
theorem reserve_activation (state : State) (element : ElementId) (scope : ScopeOccurrenceId) (role : ActivationRole := .element) (continuation : Continuation := .flow) (released : Option FlowSource := none) :
    (state.reserve element scope role continuation released).2.activation = .fresh state.issuing (state.issueNext + 1) ∧
      (state.reserve element scope role continuation released).1.activations = state.activations := by
  simp [State.reserve, State.activate, State.issueOccurrence, State.issue]

/-- A reservation keeps the feature slots. -/
theorem reserve_slots (state : State) (element : ElementId) (scope : ScopeOccurrenceId) (role : ActivationRole := .element) (continuation : Continuation := .flow) (released : Option FlowSource := none) :
    (state.reserve element scope role continuation released).1.slots = state.slots := by
  simp [State.reserve, State.activate, State.issueOccurrence, State.issue]

/-- A reservation queues no signal. -/
theorem reserve_signals (state : State) (element : ElementId) (scope : ScopeOccurrenceId) (role : ActivationRole := .element)
    (continuation : Continuation := .flow) (released : Option FlowSource := none) :
    (state.reserve element scope role continuation released).1.queuedSignals = state.queuedSignals ∧
      (state.reserve element scope role continuation released).1.batchSignals = state.batchSignals := by
  simp [State.reserve, State.activate, State.issueOccurrence, State.issue]

/-- An opened subscription keeps the scope occurrences and every variable: it adds a reservation and an item only. -/
theorem openSubscription_stores (state : State) (kind : OpenKind) (element : ElementId) (scope : ScopeOccurrenceId)
    (site : ItemSite) :
    (state.openSubscription kind element scope site).1.scopeMap = state.scopeMap ∧
      (state.openSubscription kind element scope site).1.variables = state.variables := by
  rw [openSubscription_eq, putItem_eq]
  simp [State.reserve, State.activate, State.issueOccurrence, State.issue]

/-- A reservation puts its record and its key unless a record already stands under its identity. -/
theorem reserve_refs_eq (s : State) (element : ElementId) (scope : ScopeOccurrenceId) (role : ActivationRole := .element)
    (continuation : Continuation := .flow) (released : Option FlowSource := none) :
    (s.reserve element scope role continuation released).1.occurrenceMap =
        s.occurrenceMap.insertIfNew (s.reserve element scope role continuation released).2.id (s.reserve element scope role continuation released).2 ∧
      (s.reserve element scope role continuation released).1.refs = if s.occurrenceMap.contains (s.reserve element scope role continuation released).2.id then s.refs
        else s.refs.insert (key s (s.reserve element scope role continuation released).2) (s.reserve element scope role continuation released).2.id := by
  constructor <;> simp only [State.reserve, State.activate, State.issueOccurrence, State.issue, keyOf_eq_key, key_in]

/-- A source `State.sourceTabled` admits is numbered by the commit: a pending activation of it is in the issue table. -/
theorem sourceTabled_numbered {s : State} {source : FlowSource} (admitted : s.sourceTabled source = true) :
    ∀ unit index, source.activation = .fresh unit index → ∃ slot, s.issued[Issue.fresh unit index]? = some (.activation slot) := by
  intro unit index fresh
  unfold State.sourceTabled at admitted
  rw [fresh] at admitted
  simp only [isFresh_fresh, Bool.not_true, Bool.false_or, Option.isSome_iff_exists, Option.bind_eq_some_iff] at admitted
  obtain ⟨slot, claim, held, found⟩ := admitted
  exact ⟨slot, by rw [held, ClaimSlot.claimActivation_eq_some.mp found]⟩

/-- `State.reserve`. -/
theorem reserve_reserves (state : State) (element : ElementId) (scope : ScopeOccurrenceId) (role : ActivationRole := .element)
    (continuation : Continuation := .flow) (released : Option FlowSource := none) : Reserves state (state.reserve element scope role continuation released).1 element scope
      (state.reserve element scope role continuation released).2 role continuation released := by
  have instances : ∀ x, (state.reserve element scope role continuation released).1.instanceOf x = state.instanceOf x :=
    instanceOf_congr (by rfl)
      (by rfl)
  have id : (state.reserve element scope role continuation released).2.id = { scope, element, ordinal := .fresh state.issuing state.issueNext } := by
    simp [State.reserve, State.activate, State.issueOccurrence, State.issue]
  have issued : (state.reserve element scope role continuation released).1.issued =
      (state.issued.insert (.fresh state.issuing state.issueNext) (.occurrence { parent := scope, element })).insert
        (.fresh state.issuing (state.issueNext + 1)) (.activation { processInstance := state.instanceOf scope, element, role }) := by
    simp [State.reserve, State.activate, State.issueOccurrence, State.issue]
  have next := occurrence_next₂ (before := state) (after := (state.reserve element scope role continuation released).1) (scope := scope)
    (element := element) (by rfl)
    (by rfl) (by rfl) issued
  refine {
      occurrenceMap := by rfl,
      fresh := fun fresh _ => id ▸ next.1 fresh,
      issued := fun fresh within => id ▸ next.2.1 fresh (by simpa [State.reserve] using within),
      occurrenceGrows := next.2.2, table := fun fresh => .insert_insert fresh issued,
      slotsFrom := fun fresh below _ _ held => (slots_of_activate issued held).imp (fun held => held) fun same => by
        subst same; exact (instanceOf_tabled below scope).grow (.insert_insert fresh issued),
      issuer := fun fresh => fresh.issue_issue issued (by rfl) (by rfl) (by rfl),
      scopeOrdinals := by rfl, kind := by rfl,
      occurrenceOrdinals := by rfl,
      placed := by rfl, role := by rfl, unbegun := by rfl, releases := by rfl, freshKey := by rw [id]; exact isFresh_fresh _ _,
      positioned := fun unit index same => by
        have taken : (state.reserve element scope role continuation released).2.position = .fresh state.issuing state.issueNext := by
          simp [State.reserve, State.activate, State.issueOccurrence, State.issue]
        rw [taken] at same; cases same; rw [issued]
        exact ⟨_, double_first _ _ _ _ _⟩,
      activated := fun keyed => ?_, scopeMap := by rfl,
      instances := instances, instanceId := by rfl,
      itemMap := by simp [State.reserve, State.activate, State.issueOccurrence, State.issue],
      tokens := by rfl,
      signals := by rfl,
      queues := .of_eq (by rfl)
        (by rfl)
        (by rfl)
        (by rfl),
      variables := by rfl,
      journal := by rfl, transitions := by rfl,
      issuing := by rfl,
      busyCount := by rfl, idled := by rfl, reporting := by rfl,
      draft := by rfl,
      status := by rfl,
      failure := by rfl,
      slots := by rfl, continued := rfl, keyed := by rw [id], elementKeyed := by rw [id] }
  have numbered : (state.reserve element scope role continuation released).2.activation = .fresh state.issuing (state.issueNext + 1) := by
    simp [State.reserve, State.activate, State.issueOccurrence, State.issue]
  rw [numbered]
  exact Activated.of_issue_issue issued (by rfl)

/-- `State.recordStart` journals the start under the key its result reads. -/
private theorem recordStart_started (state : State) (occurrence : Occurrence) (parent : Option OccurrenceKey)
    (sourceType : String) :
    (State.recordStart state occurrence parent sourceType).draft.started = state.draft.started ++ [{
      occurrence := key (State.recordStart state occurrence parent sourceType) occurrence, parent, sourceType }] := by
  have same : key (State.recordStart state occurrence parent sourceType) occurrence = key state occurrence :=
    key_congr (instanceOf_congr (by rfl) (by rfl) _)
  rw [same]
  simp only [State.recordStart, keyOf_eq]

/-- A reservation's start hands back its occurrence, begun. -/
theorem startReserved_snd (state : State) (occurrence : Occurrence) (sourceType : String) :
    (state.startReserved occurrence sourceType).2 = { occurrence with begun := true } := by
  unfold State.startReserved
  cases occurrence
  split <;> simp_all

/-- `State.startReserved` of an unbegun occurrence. -/
theorem startReserved_starts (state : State) {occurrence : Occurrence} (sourceType : String)
    (unbegun : occurrence.begun = false) :
    StartsReserved state (state.startReserved occurrence sourceType).1 occurrence sourceType := by
  have instances : ∀ x, (state.startReserved occurrence sourceType).1.instanceOf x = state.instanceOf x :=
    instanceOf_congr (by simp [State.startReserved, unbegun, State.recordStart])
      (by simp [State.startReserved, unbegun, State.recordStart])
  revert instances
  simp only [State.startReserved, unbegun, Bool.false_eq_true, ite_false]
  intro instances
  refine {
      occurrenceMap := by rfl, started := ?_,
      scopeMap := by rfl, instances := instances, scopeOrdinals := by rfl,
      instanceId := by rfl, activations := by rfl,
      occurrenceOrdinals := by rfl, itemMap := by simp [State.recordStart],
      tokens := by rfl, signals := by rfl,
      queues := .of_eq (by rfl) (by rfl) (by rfl)
        (by rfl),
      variables := by rfl, journal := by rfl, transitions := by rfl,
      ended := by rfl, status := by rfl,
      failure := by rfl, slots := by rfl,
      issued := by rfl, issuing := by rfl,
      issueNext := by rfl }
  rw [recordStart_started]
  simp [key]

/-- `State.startReserved` of a begun occurrence changes nothing. -/
theorem startReserved_begun (state : State) {occurrence : Occurrence} (sourceType : String)
    (begun : occurrence.begun = true) : state.startReserved occurrence sourceType = (state, occurrence) := by
  simp [State.startReserved, begun]

/-- `State.beginOccurrence` in a state whose counters are keyed and whose occurrences sit under their keys, so a
reservation its lookup misses is held nowhere. -/
theorem beginOccurrence_begins {state : State} (request : BeginRequest)
    (keyed : request.reserved.isSome → OccurrencesKeyed state.occurrenceMap) (role : ActivationRole) (sourceType : String) :
    Begins state (state.beginOccurrence request role sourceType).1 request role sourceType
      (state.beginOccurrence request role sourceType).2 := by
  have instances : ∀ x, (state.beginOccurrence request role sourceType).1.instanceOf x = state.instanceOf x :=
    instanceOf_congr (beginOccurrence_keeps state request role sourceType).1 (by
      simp only [State.beginOccurrence, State.recordStart]
      (split <;> try split) <;> simp [State.activate, State.issueOccurrence, State.issue])
  have keeps := beginOccurrence_keeps state request role sourceType
  revert instances keeps
  simp only [State.beginOccurrence]
  split
  · rename_i reserved found
    obtain ⟨id, named, lookup⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨member, same⟩ := occurrence?_some lookup
    subst same
    split
    · rename_i placed
      have placed : reserved.id.scope = request.scope := beq_iff_eq.mp placed
      intro instances keeps
      refine {
          occurrenceMap := by
            simp only [State.recordStart]
            rw [Keyed.filter_eq_self fun _ o _ => ?_]
            by_cases h : o.id = reserved.id
            · simp [h]
            · simp [named, Ne.symm h],
          started := by rw [recordStart_started], scope := rfl, isBegun := rfl,
          source := .inl ⟨reserved, member, named, placed, rfl, rfl, rfl, rfl, by rfl,
            by rfl⟩,
          scopeMap := keeps.1, instances := instances, instanceId := by rfl,
          scopeOrdinals := by rfl, occurrenceOrdinals := by rfl,
          itemMap := ⟨by rfl, .inl (by rfl)⟩,
          tokens := by rfl,
          signals := by rfl, variables := keeps.2.1,
          queues := .of_eq (by rfl) (by rfl) (by rfl)
            (by rfl),
          journal := by rfl, transitions := by rfl,
          issuing := by rfl, ended := by rfl,
          status := by rfl, failure := by rfl,
          slots := by rfl, continued := rfl,
          table := fun _ => .of_eq (by rfl),
          slotsFrom := fun _ _ _ _ held => .inl (by simpa [State.recordStart] using held),
          issuer := fun fresh => fresh.same (by rfl) (by rfl)
            (by rfl) (by rfl),
          keyed := placed, elementKeyed := fun keyed => keyed reserved member,
          positioned := fun _ _ _ => .inl ⟨reserved, member, rfl⟩,
          committed := fun _ => ⟨reserved, member, rfl, rfl, rfl, named⟩,
          released := fun _ persisted => ⟨reserved, member, persisted, fun _ => rfl⟩ }
    · rename_i moved
      have moved : reserved.id.scope ≠ request.scope := fun same => moved (beq_iff_eq.mpr same)
      have dropped := Keyed.erase_eq_filter_val (keyed (by simp [named])) reserved.id
      intro instances keeps
      refine {
          occurrenceMap := by
            simp only [State.recordStart, State.issueOccurrence, State.issue, dropped]
            congr 1
            congr 1
            funext _ o
            rw [named]
            by_cases h : o.id = reserved.id
            · simp only [h, bne_self_eq_false, Bool.false_eq, Bool.or_false, ne_eq, beq_eq_false_iff_ne]
              exact fun same => moved (by rw [same])
            · have kept : (o.id != reserved.id) = true := bne_iff_ne.mpr h
              have unnamed : (some reserved.id != some o.id) = true := bne_iff_ne.mpr fun same => h (Option.some.inj same).symm
              rw [kept, unnamed, Bool.or_true],
          started := by rw [recordStart_started]; simp [State.recordStart, State.issueOccurrence, State.issue],
          scope := rfl, isBegun := rfl, scopeMap := keeps.1, instances := instances, variables := keeps.2.1,
          continued := rfl, keyed := rfl, elementKeyed := fun _ => rfl,
          positioned := fun _ _ _ => .inl ⟨reserved, member, rfl⟩,
          committed := fun committed => by simp [State.issueOccurrence, State.issue] at committed,
          released := fun _ persisted => ⟨reserved, member, persisted, fun committed => by
            simp [State.issueOccurrence, State.issue] at committed⟩,
          source := .inr (.inl ⟨reserved, member, named, moved, fun fresh _ => ?unissued, fun fresh within => ?reissued,
            ?grown, rfl, rfl, rfl, ?_, ?_⟩),
          itemMap := ⟨?_, .inr ⟨reserved.id, named, fun same => moved (congrArg OccurrenceId.scope same), ?_⟩⟩,
          queues := .of_eq ?_ ?_ ?_ ?_,
          table := fun fresh => .insert (slot := .occurrence { parent := request.scope, element := reserved.element })
            fresh.next ?_,
          slotsFrom := fun _ _ _ _ held => .inl (slots_of_insert (k := .fresh state.issuing state.issueNext) (v := .occurrence { parent := request.scope, element := reserved.element })
            nofun (by rfl) held),
          issuer := fun fresh => fresh.issue (slot := .occurrence { parent := request.scope, element := reserved.element })
            ?_ ?_ ?_ ?_, scopeOrdinals := ?_,
          occurrenceOrdinals := ?_, instanceId := ?_, tokens := ?_, signals := ?_, journal := ?_, transitions := ?_,
          issuing := ?_, ended := ?_, status := ?_, failure := ?_, slots := ?_ }
      case unissued =>
        simpa [State.issueOccurrence, State.issue] using
          occurrence_unissued (scope := request.scope) (element := reserved.element) fresh.next
      case reissued =>
        exact (occurrence_next (before := state) (scope := request.scope) (element := reserved.element)
          (by rfl)
          (by rfl)
          (by rfl)
          (by rfl)).2.1 fresh within
      case grown =>
        exact fun fresh => (occurrence_next (before := state) (scope := request.scope) (element := reserved.element)
          (by rfl)
          (by rfl)
          (by rfl)
          (by rfl)).2.2 fresh
      all_goals simp [State.recordStart, State.issueOccurrence, State.issue, allQueuedTokens, allSignals]
  · rename_i found
    intro instances keeps
    have absent : ∀ id, request.reserved = some id → ∀ occurrence ∈ state.occurrences, occurrence.id ≠ id :=
      fun id named occurrence member same => by
        exact occurrence?_none (keyed (by simp [named])) (Option.bind_eq_none_iff.mp found id named) occurrence member same
    refine {
        occurrenceMap := by
          simp only [State.recordStart, State.issueOccurrence, State.issue, State.activate]
          rw [Keyed.filter_eq_self fun _ o found => ?_]
          cases named : request.reserved with
          | none => simp
          | some id =>
            have member : o ∈ state.occurrences := mem_occurrenceList.mpr ⟨_, found⟩
            simp [Ne.symm (absent id named o member)],
        started := by rw [recordStart_started]; simp [State.recordStart, State.issueOccurrence, State.issue, State.activate], scope := rfl, isBegun := rfl,
        source := .inr (.inr ⟨absent, fun fresh _ => ?fresh, fun fresh within => ?issued, ?grows, rfl, rfl, ?_⟩),
        scopeMap := keeps.1, instances := instances, instanceId := by rfl,
        scopeOrdinals := by rfl,
        occurrenceOrdinals := by rfl,
        itemMap := by simp [State.recordStart, State.issueOccurrence, State.issue, State.activate],
        tokens := by rfl,
        signals := by rfl, variables := keeps.2.1,
        queues := .of_eq (by rfl)
          (by rfl) (by rfl)
          (by rfl),
        journal := by rfl, transitions := by rfl,
        issuing := by rfl,
        ended := by rfl,
        status := by rfl,
        failure := by rfl,
        slots := by rfl, continued := rfl,
        table := fun fresh => .insert_insert (first := .occurrence { parent := request.scope, element := request.element }) (second := .activation { processInstance := state.instanceOf request.scope, element := request.element, role }) fresh (by rfl),
        slotsFrom := fun fresh below _ _ held =>
          (slots_of_activate (k := .fresh state.issuing state.issueNext) (k' := .fresh state.issuing (state.issueNext + 1))
            (occurrence := { parent := request.scope, element := request.element })
            (activation := { processInstance := state.instanceOf request.scope, element := request.element, role })
            (by rfl) held).imp (fun held => held) fun same => by
            subst same
            exact (instanceOf_tabled below request.scope).grow (.insert_insert (first := .occurrence { parent := request.scope, element := request.element }) (second := .activation { processInstance := state.instanceOf request.scope, element := request.element, role }) fresh (by rfl)),
        issuer := fun fresh => fresh.issue_issue (first := .occurrence { parent := request.scope, element := request.element }) (second := .activation { processInstance := state.instanceOf request.scope, element := request.element, role }) (by rfl) (by rfl) (by rfl)
          (by rfl), keyed := rfl, elementKeyed := fun _ => rfl,
        positioned := fun unit index same => .inr ⟨{ parent := request.scope, element := request.element }, by
          simp only [State.issueOccurrence, State.issue] at same
          cases same
          simp only [State.recordStart, State.issueOccurrence, State.issue, State.activate]
          exact double_first _ _ _ _ _⟩,
        committed := fun committed => by simp [State.issueOccurrence, State.issue] at committed,
        released := fun _ persisted => by simp at persisted }
    case fresh =>
      simpa [State.issueOccurrence, State.issue] using
        occurrence_unissued (scope := request.scope) (element := request.element) fresh.next
    case issued => exact (occurrence_next₂ (before := state) (scope := request.scope) (element := request.element)
        (second := .activation { processInstance := state.instanceOf request.scope, element := request.element, role })
        (by rfl) (by rfl) (by rfl)
        (by rfl)).2.1 fresh within
    case grows => exact (occurrence_next₂ (before := state) (scope := request.scope) (element := request.element)
        (second := .activation { processInstance := state.instanceOf request.scope, element := request.element, role })
        (by rfl) (by rfl) (by rfl)
        (by rfl)).2.2
    simp only [State.recordStart, State.issueOccurrence, State.issue, State.activate]
    exact Activated.of_issue_issue (first := .occurrence { parent := request.scope, element := request.element }) (by rfl) (by rfl)

/-- The same operations leave the issued positions' counter where it was: inside a closure only the commit raises it
(`Step.advanceCounters`), which `CountersFrom.positions` reads. -/
theorem orders_kept (state : State) :
    (∀ element scope role continuation released, (state.reserve element scope role continuation released).1.nextOrder = state.nextOrder) ∧
    (∀ request role sourceType, (state.beginOccurrence request role sourceType).1.nextOrder = state.nextOrder) ∧
    (∀ occurrence sourceType, (state.startReserved occurrence sourceType).1.nextOrder = state.nextOrder) ∧
    (∀ target name value, (state.setVariable target name value).nextOrder = state.nextOrder) ∧
    ∀ target name, (state.removeVariable target name).nextOrder = state.nextOrder := by
  refine ⟨fun _ _ _ _ _ => by rfl, fun request role sourceType => ?_,
    fun occurrence _ => ?_, fun target name value => ?_, fun _ _ => rfl⟩
  · simp only [State.beginOccurrence, State.recordStart]
    (split <;> try split) <;> simp [State.activate, State.issueOccurrence, State.issue]
  · unfold State.startReserved
    split <;> simp [State.recordStart]
  · unfold State.setVariable
    dsimp only

/-! ## Removing occurrences -/

/-- `State.childrenOf` restated: a called root that binds a definition declares that definition's first process's top
level, any other scope occurrence the children of its element. -/
theorem childrenOf_eq (s : State) (program : Program) (scope : ScopeOccurrenceId) : s.childrenOf program scope =
    match (s.scopeOf? scope).bind (·.calledInstance),
        s.slots.instances[scope]?.bind (·.definition) with
    | some _, some definition => ((program.processes.find? (·.definition == definition)).map program.processChildren).getD []
    | _, _ => program.children ((s.scopeOf? scope).bind (·.element)) := by
  unfold State.childrenOf; rfl

/-- `State.childrenOf` is what the scope map and instance slots declare (`declaredAt`), which the laws below this module
read. -/
theorem childrenOf_declaredAt (s : State) (program : Program) (scope : ScopeOccurrenceId) :
    s.childrenOf program scope = declaredAt program s scope := by
  rw [childrenOf_eq, scopeOf?_def]; rfl

end Kernel.Laws.State
