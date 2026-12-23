module

public import Kernel.Laws.Step.Signals
public import Kernel.Proofs.Frame
public import Kernel.Laws.Work
public import Kernel.Laws.State.Chain
public import Kernel.Laws.State.Begin
public import Kernel.Laws.Population
public import Kernel.Proofs.Former.Placed
public import Kernel.Proofs.Former.PlacedLane
public import Kernel.Laws.Step.CompactedKeys
public import Kernel.Laws.Step.Settled

/-! # Proofs: the former lanes, Calls (P7)

The former theorems (`Kernel.Proofs.Former`) of PC-SCOPE-04 and PC-SCOPE-05 that read a Call's own hooks or the
identities of the instances it calls: a Call installs its evaluated inputs as the called root's only variables, its
return continues exactly the Call occurrence that owns the root, and each derived instance identity names exactly one
called instance. Each statement is over a hooks parameter and closes when `Kernel.Proofs.Step` proves it of
`Registry.hooks`.

The model premises are that a process's authored identifiers are distinct (`PublicIdsApart`), which the codec does not
check, and, for identities apart, that the program's references stay in one process (`ReferencesPlaced`). The names of
called roots are a lane invariant beside `Laws.State.WellFormed`, as P4's `RunsFormed` is (`CallsFormed`): held at a
start, in every instance of a population run and across a committed input, by every state operation the hooks and `Step`
apply. Nothing executable imports this module.
-/

@[expose] public section

/-! ## Call Activities' relation across compaction at commit (DC12)

The fields `CallsFormed` reads across `Step.orderJournal`'s compaction.

A commit renames a called root with its owner, and the owner keeps its element, role, activation and, renamed, the
scope occurrence it stands in, whose process instance stays (`Laws.Step.compact_instanceOf`); two owners the renaming
would merge are one (`Laws.Step.renamed_apart`).
-/

namespace Kernel.Proofs.Former

open Kernel Kernel.Step Kernel.Laws.State Kernel.Laws.Step

section Calls

variable {schedule : BranchSchedule} {program : Program} {start state : State} {log : RunLog} {after : State}

/-- A scope occurrence's owner the commit renames onto a standing occurrence's key is that occurrence's. -/
theorem owner_apart (formed : WellFormed program state) (counted : CountersFrom start state)
    (batches : state.batchSignals = [] ∧ state.batchTokens = [] ∧ state.batchIntents = [])
    (keys : ∀ occurrence ∈ state.occurrences, occurrence.id.scope = occurrence.scope)
    {root : ScopeOccurrence} (member : root ∈ state.scopes) {owner : OccurrenceId} (link : root.occurrence = some owner)
    {occurrence : Occurrence} (present : occurrence ∈ state.occurrences)
    (same : renameId (commitRenaming schedule start log (ordered log state)) owner =
      renameId (commitRenaming schedule start log (ordered log state)) occurrence.id) : owner = occurrence.id := by
  have facts := ordered_facts log formed counted batches
  have counted := facts.counted
  have issued := facts.issued
  have owned := facts.owned
  have rooted := facts.rooted
  obtain ⟨holder, holderIn, named, -⟩ := formed.owned.scopeOwners root member owner link
  exact renamed_apart counted issued owned rooted keys (named ▸ issued.occurrences holder holderIn) present same

/-- `root`, owned by `call`, is the settled called root `old` owned by `owner`, under the commit's renaming `r`. -/
structure OwnerRenamed (state : State) (r : Issue → Issue) (old : ScopeOccurrence) (owner : Occurrence)
    (root : ScopeOccurrence) (call : Occurrence) : Prop where
  scopeIn : old ∈ state.scopes
  ownerIn : owner ∈ state.occurrences
  calledInstance : old.calledInstance.map (·.rename r) = root.calledInstance
  link : old.occurrence = some owner.id
  element : call.element = owner.element
  role : call.role = owner.role
  activation : call.activation = r owner.activation
  scope : call.scope = renameScope r owner.scope

/-- A called root the commit leaves, with an owner it leaves: the settled state's, renamed, with its owner's. -/
theorem compact_owner (formed : WellFormed program state) (counted : CountersFrom start state)
    (batches : state.batchSignals = [] ∧ state.batchTokens = [] ∧ state.batchIntents = [])
    (keys : ∀ occurrence ∈ state.occurrences, occurrence.id.scope = occurrence.scope)
    (made : orderJournal schedule start (.ok (state, log)) = .ok after) {root : ScopeOccurrence} (member : root ∈ after.scopes)
    {call : Occurrence} (present : call ∈ after.occurrences) (link : root.occurrence = some call.id) :
    ∃ old owner, OwnerRenamed state (commitRenaming schedule start log (ordered log state)) old owner root call := by
  have ran := orderJournal_spec formed counted batches made
  obtain ⟨old, inside, rfl⟩ := compact_scope_eq ran member
  obtain ⟨owner, ownerIn, mapped⟩ := compact_occurrence_of ran present
  obtain ⟨a, was, same⟩ := Option.map_eq_some_iff.mp link
  rw [mapped.id] at same
  have apart := owner_apart formed counted batches keys inside was ownerIn same
  refine ⟨old, owner,
    { scopeIn := inside, ownerIn, calledInstance := rfl, link := ?_, element := mapped.element, role := mapped.role
      activation := mapped.activation, scope := mapped.scope }⟩
  rw [was, apart]

/-- **`CallsFormed.named` across the commit** (`Named`, stated over its body): a called root is named by its owner,
whose process instance, element and activation the commit keeps. -/
theorem orderJournal_named (formed : WellFormed program state) (counted : CountersFrom start state)
    (batches : state.batchSignals = [] ∧ state.batchTokens = [] ∧ state.batchIntents = [])
    (keys : ∀ occurrence ∈ state.occurrences, occurrence.id.scope = occurrence.scope)
    (named : ∀ root ∈ state.scopes, root.calledInstance.isSome → root.occurrence.isSome ∧ ∀ call ∈ state.occurrences,
      root.occurrence = some call.id → root.calledInstance =
        some ((state.instanceOf call.scope).calledBy (program.publicId call.element) call.activation))
    (made : orderJournal schedule start (.ok (state, log)) = .ok after) :
    ∀ root ∈ after.scopes, root.calledInstance.isSome → root.occurrence.isSome ∧ ∀ call ∈ after.occurrences,
      root.occurrence = some call.id → root.calledInstance =
        some ((after.instanceOf call.scope).calledBy (program.publicId call.element) call.activation) := by
  have ran := orderJournal_spec formed counted batches made
  have facts := ordered_facts log formed counted batches
  have counted' := facts.counted
  have issued := facts.issued
  have owned := facts.owned
  have rooted := facts.rooted
  intro root member called
  refine ⟨?_, fun call present link => ?_⟩
  · obtain ⟨old, inside, rfl⟩ := compact_scope_eq ran member
    simpa using (named old inside (by simpa using called)).1
  · obtain ⟨old, owner, renamed⟩ := compact_owner formed counted batches keys made member present link
    have oldCalled : old.calledInstance.isSome := by simpa [← renamed.calledInstance] using called
    rw [← renamed.calledInstance, (named old renamed.scopeIn oldCalled).2 owner renamed.ownerIn
      renamed.link, renamed.element, renamed.activation, renamed.scope,
      compact_instanceOf ran counted' formed rfl rfl issued rooted formed.distinct.scopes
        (formed.owned.occurrenceScopes owner renamed.ownerIn),
      instanceOf_congr (s := state) (t := ordered log state) rfl rfl, Option.map_some,
      rename_calledBy (fun n => commitRenaming_committed start log _ n)]

/-- **`CallsFormed.roled` across the commit** (`Roled`, stated over its body). -/
theorem orderJournal_roled (formed : WellFormed program state) (counted : CountersFrom start state)
    (batches : state.batchSignals = [] ∧ state.batchTokens = [] ∧ state.batchIntents = [])
    (keys : ∀ occurrence ∈ state.occurrences, occurrence.id.scope = occurrence.scope)
    (roled : ∀ root ∈ state.scopes, root.calledInstance.isSome → ∀ call ∈ state.occurrences,
      root.occurrence = some call.id → call.role = .element)
    (made : orderJournal schedule start (.ok (state, log)) = .ok after) :
    ∀ root ∈ after.scopes, root.calledInstance.isSome → ∀ call ∈ after.occurrences,
      root.occurrence = some call.id → call.role = .element := by
  intro root member called call present link
  obtain ⟨old, owner, renamed⟩ := compact_owner formed counted batches keys made member present link
  rw [renamed.role]
  exact roled old renamed.scopeIn (by simpa [← renamed.calledInstance] using called) owner renamed.ownerIn renamed.link

/-- **`CallsFormed.activities` across the commit** (`ActivityOwners`, stated over its body). -/
theorem orderJournal_activities (formed : WellFormed program state) (counted : CountersFrom start state)
    (batches : state.batchSignals = [] ∧ state.batchTokens = [] ∧ state.batchIntents = [])
    (keys : ∀ occurrence ∈ state.occurrences, occurrence.id.scope = occurrence.scope)
    (activities : ∀ root ∈ state.scopes, root.calledInstance.isSome → ∀ call ∈ state.occurrences,
      root.occurrence = some call.id → ((program.element? call.element).bind (·.activity?)).isSome)
    (made : orderJournal schedule start (.ok (state, log)) = .ok after) :
    ∀ root ∈ after.scopes, root.calledInstance.isSome → ∀ call ∈ after.occurrences,
      root.occurrence = some call.id → ((program.element? call.element).bind (·.activity?)).isSome := by
  intro root member called call present link
  obtain ⟨old, owner, renamed⟩ := compact_owner formed counted batches keys made member present link
  rw [renamed.element]
  exact activities old renamed.scopeIn (by simpa [← renamed.calledInstance] using called) owner renamed.ownerIn renamed.link

/-- **`CallsFormed.ownersApart` across the commit** (`OwnersApart`, stated over its body): two called roots' owners the
renaming would merge are one, so the roots were one. -/
theorem orderJournal_ownersApart (formed : WellFormed program state) (counted : CountersFrom start state)
    (batches : state.batchSignals = [] ∧ state.batchTokens = [] ∧ state.batchIntents = [])
    (keys : ∀ occurrence ∈ state.occurrences, occurrence.id.scope = occurrence.scope)
    (apart : ∀ first ∈ state.scopes, ∀ second ∈ state.scopes, first.calledInstance.isSome →
      second.calledInstance.isSome → first.occurrence = second.occurrence → first.id = second.id)
    (made : orderJournal schedule start (.ok (state, log)) = .ok after) :
    ∀ first ∈ after.scopes, ∀ second ∈ after.scopes, first.calledInstance.isSome →
      second.calledInstance.isSome → first.occurrence = second.occurrence → first.id = second.id := by
  have ran := orderJournal_spec formed counted batches made
  intro first firstIn second secondIn firstCalled secondCalled same
  obtain ⟨one, oneIn, rfl⟩ := compact_scope_eq ran firstIn
  obtain ⟨two, twoIn, rfl⟩ := compact_scope_eq ran secondIn
  have owners : one.occurrence = two.occurrence := by
    cases oneLink : one.occurrence with
    | none =>
      cases twoLink : two.occurrence with
      | none => rfl
      | some b => simp [oneLink, twoLink] at same
    | some a =>
      cases twoLink : two.occurrence with
      | none => simp [oneLink, twoLink] at same
      | some b =>
        simp only [oneLink, twoLink, Option.map_some, Option.some.injEq] at same
        obtain ⟨holder, holderIn, named, -⟩ := formed.owned.scopeOwners two twoIn b twoLink
        rw [← named] at same ⊢
        rw [owner_apart formed counted batches keys oneIn oneLink holderIn same]
  change renameScope _ one.id = renameScope _ two.id
  rw [apart one oneIn two twoIn (by simpa using firstCalled) (by simpa using secondCalled) owners]

end Calls

end Kernel.Proofs.Former

namespace Kernel.Proofs.Former

variable {le : Issue → Issue → Bool}

variable {program : Program}

open Kernel
open Kernel.Laws.IL (definitionAt ReferencesPlaced)
open Kernel.Laws.State (WellFormed Within Queues InstanceRoot)

/-- The program's authored identifiers (`Program.publicId`) are distinct within each process it carries, the root
process's included: two elements of one process with one `ElementOrigin.sourceId` are one element. Admission refuses
every program that breaks it (`element.origin.sourceId`): an identifier is its authored one, or in a carried copy of
another deployment's process exactly that renamed by the deployment (`Admission.Data.origin`), and identifiers are
distinct (`il.reference`). Two Calls of one process sharing an authored identifier would name
their instances alike at one activation, so `CalledIdentityUnique` is false of a program that breaks it.
A cross-cone premise (guard 15), composed with its discharge in `scripts/kernel-compositions.lean`. -/
def PublicIdsApart (program : Program) : Prop :=
  ∀ first ∈ program.elements, ∀ second ∈ program.elements,
    (program.processOf first.header).map (·.definition) = (program.processOf second.header).map (·.definition) →
    first.header.origin.sourceId = second.header.origin.sourceId → first.header.id = second.header.id

/-- PC-SCOPE-04 (`CVM-IN-01`): a Call's invocation installs a called root whose variable set is exactly the called
initiator's binding (`Feature.Work.Call.calledInitiator`, empty unless the process it selects names one under
`Initiator.installsActor`, R-61) followed by its input list's copies (`Feature.Work.Call.inputCopies`, a
`variables="all"` entry copying what the frame sees, R-34, refused at admission) evaluated against what the Call's own
frame sees once its entry ran (`State.ownScope`), its own input locals included, as CIB sets the initiator as the called root initializes and then
evaluates `camunda:in` on the Call's execution (`ExecutionEntity.java:400-406`, `CallableElementActivityBehavior.java:116`;
R-49, R-56), so a copy of the initiator's name replaces it. Stated of a Call's begin, its entry `Hooks.enterActivity` and its behaviour
`Hooks.behaveActivity` on the state the entry left, which `Step` runs when the Call's occurrence begins; a Call with
boundaries opens and evaluates them between the two (`Hooks.openBegun`, `Hooks.evaluateBegun`, R-69), within `Laws.Step.ArmFrame`. The
failed-source half is `FailedSourcesRead`.

P0 stated it for some mappings, which any list of literal mappings rebuilding the installed frame witnesses, so it is
bound to the Call's own inputs. The called root is fresh only in a well-formed state, whose scope occurrences were all
issued below the one the root takes. Stated for a program whose called processes declare no start listener (listener
design D9): a start listener runs at the called root before its start Event begins and may write it
(`Feature.Listeners.calledListen`). -/
def CallInstallsSnapshot (hooks : Hooks) : Prop :=
  ∀ (ctx : Ctx) (header : Header) (payload : ActivityPayload) (work : CallWork) (occurrence : Occurrence)
    (inputs : List (String × Value)) (state entered after : State) (root : ScopeOccurrence),
    WellFormed ctx.program state →
    (∀ process ∈ ctx.program.processes, ∀ listener ∈ process.listeners, listener.event ≠ some "start") →
    payload.work.call? = some work →
    hooks.enterActivity ctx header payload occurrence state = .ok (entered, some inputs) →
    hooks.behaveActivity ctx header payload occurrence inputs state entered = .ok after →
    root ∈ after.scopes → root.calledInstance.isSome → root.occurrence = some occurrence.id → root ∉ state.scopes →
    ∃ process initiator installed, Feature.Work.Call.calledProcess ctx header work = .ok process ∧
      Feature.Work.Call.calledInitiator ctx entered occurrence process = .ok initiator ∧
      Feature.Work.Call.inputCopies ctx entered occurrence work = .ok (some installed) ∧
      after.variables[root.id]? = some (Variables.ofBindings (initiator ++ installed))

/-- PC-SCOPE-05 (`CALLN-RETURN-01`, `CALLN-OUTSIDE-01`): a called root that is idle continues exactly the Call
occurrence that owns it, found by its own `occurrence`, never by the called definition, and keeps every other scope
occurrence, wait and token. Stated of `Hooks.completeCall`, of the signals it newly queues (`Laws.State.Queues`); that
`Step` calls it only for a called root, with the occurrence the root's own `occurrence` names, is
`Laws.Step.completeIdleScope_called`. Stated for a program whose called processes declare no end listener (listener
design D9): an end listener runs at the called root before the Call's outputs are read and may write it
(`Feature.Listeners.calledListen`). -/
def ReturnContinuesCaller (hooks : Hooks) : Prop :=
  ∀ (ctx : Ctx) (header : Header) (payload : ActivityPayload) (root : ScopeOccurrence) (occurrence : Occurrence)
    (state after : State),
    (∀ process ∈ ctx.program.processes, ∀ listener ∈ process.listeners, listener.event ≠ some "end") →
    root.occurrence = some occurrence.id → hooks.completeCall ctx header payload root occurrence state = .ok after →
    (∃ new, Queues state after new ∧ ∀ queued ∈ new, ∀ id leave writes rule, queued = .complete id leave writes rule →
      id = occurrence.id) ∧
    (∀ other ∈ state.scopes, other.id ≠ root.id → other ∈ after.scopes) ∧
    (∀ item ∈ itemList state.openItems, ¬ Within state item.scope root.id → item ∈ itemList after.openItems) ∧ Laws.State.allQueuedTokens after = Laws.State.allQueuedTokens state

/-! ## The identities of called instances -/

/-- Every called root belongs to an occurrence, and an occurrence that owns one names it: `InstanceName.calledBy` of
its own instance, its element's authored identifier and its activation. Stated of every owner rather than of one that
stands, so that removing an occurrence keeps it; `Laws.State.Owned.scopeOwners` supplies the owner. -/
def Named (program : Program) (s : State) : Prop :=
  ∀ root ∈ s.scopes, root.calledInstance.isSome → root.occurrence.isSome ∧ ∀ call ∈ s.occurrences,
    root.occurrence = some call.id →
      root.calledInstance = some ((s.instanceOf call.scope).calledBy (program.publicId call.element) call.activation)

/-- An occurrence that owns a called root numbers under its element's own counter, never as a Multi-Instance body: a
looping Call's body and its first instance share their element and activation, each role numbering apart, so a body
owning a called root would name it as the first instance's invocation does (root decision C-1, 2026-11-15). -/
def Roled (s : State) : Prop :=
  ∀ root ∈ s.scopes, root.calledInstance.isSome → ∀ call ∈ s.occurrences, root.occurrence = some call.id →
    call.role = .element

/-- An occurrence that owns a called root is of an Activity the program declares: only a Call invokes, and `Step.dispatch`
hands a Call's entry its element as an Activity (`Laws.Step.HookContract.enterActivity`). With `PublicIdsApart`, an
owner's authored identifier is then its element's own (root decision C-8, 2026-11-15). -/
def ActivityOwners (program : Program) (s : State) : Prop :=
  ∀ root ∈ s.scopes, root.calledInstance.isSome → ∀ call ∈ s.occurrences, root.occurrence = some call.id →
    ((program.element? call.element).bind (·.activity?)).isSome

/-- No occurrence owns two called roots. -/
def OwnersApart (s : State) : Prop :=
  ∀ first ∈ s.scopes, ∀ second ∈ s.scopes, first.calledInstance.isSome → second.calledInstance.isSome →
    first.occurrence = second.occurrence → first.id = second.id

/-- Each derived identity names exactly one called instance: two called roots with one instance identifier are one
scope occurrence. A state property, not a clause of `CallsFormed`: it follows from `CallsFormed` where every occurrence
lies in the process its instance runs (`identitiesApart_of`). -/
def IdentitiesApart (s : State) : Prop :=
  ∀ first ∈ s.scopes, ∀ second ∈ s.scopes, first.calledInstance.isSome →
    first.calledInstance = second.calledInstance → first.id = second.id

/-- The lane invariant of called instances, beside `Laws.State.WellFormed`, as P4's `RunsFormed` is: every called root
is named by the occurrence that owns it (`Named`), which numbers under its element's counter (`Roled`), is of an
Activity (`ActivityOwners`) and owns no other (`OwnersApart`). An input keeps it (root decisions D3, C-1, C-7 and C-8,
2026-11-15). -/
structure CallsFormed (program : Program) (s : State) : Prop where
  named : Named program s
  roled : Roled s
  activities : ActivityOwners program s
  ownersApart : OwnersApart s

/-- Under `WellFormed`, a called root is named by the occurrence that owns it, which stands. -/
theorem Named.owner {program : Program} {s : State} (formed : WellFormed program s) (named : Named program s)
    {root : ScopeOccurrence} (member : root ∈ s.scopes) (called : root.calledInstance.isSome) :
    ∃ call ∈ s.occurrences, root.occurrence = some call.id ∧
      root.calledInstance = some ((s.instanceOf call.scope).calledBy (program.publicId call.element)
        call.activation) := by
  obtain ⟨owned, names⟩ := named root member called
  obtain ⟨id, link⟩ := Option.isSome_iff_exists.mp owned
  obtain ⟨call, present, same, _⟩ := formed.owned.scopeOwners root member id link
  have owns : root.occurrence = some call.id := link.trans (congrArg some same.symm)
  exact ⟨call, present, owns, names call present owns⟩

/-! ### Distinct identities

Two called roots with one identifier have owners with one caller instance, one authored identifier and one activation
(`Laws.State.calledBy_injective`). The caller instance names one instance root: the process root, whose identifier no
called root takes since each is longer than its caller's, or a called root whose identifier is shorter, one by
induction on the identifier's length. Where owners of one instance root with one authored identifier are of one element
(`OwnersPlaced`), the owners share their key and are one occurrence (`Laws.State.Distinct`), which owns one called root
(`OwnersApart`). -/

/-- Two owners of called roots whose scope occurrences lie in one process instance and whose elements have one
authored identifier are of one element: what `PublicIdsApart` gives where every occurrence lies in the process its
instance runs (`ownersPlaced_of`). -/
def OwnersPlaced (program : Program) (s : State) : Prop :=
  ∀ first ∈ s.occurrences, ∀ second ∈ s.occurrences,
    (∃ root ∈ s.scopes, root.calledInstance.isSome ∧ root.occurrence = some first.id) →
    (∃ root ∈ s.scopes, root.calledInstance.isSome ∧ root.occurrence = some second.id) →
    s.instanceRoot first.scope = s.instanceRoot second.scope →
    program.publicId first.element = program.publicId second.element → first.element = second.element

/-- A present scope occurrence lies in the process instance, rooted at `State.root`, or in the called instance whose
root carries its identifier. -/
theorem instanceOf_home {program : Program} {s : State} (formed : WellFormed program s) {x : ScopeOccurrenceId}
    (present : x ∈ Laws.State.scopeIds s) :
    (s.instanceOf x = .named s.instanceId ∧ s.instanceRoot x = State.root) ∨
      ∃ root ∈ s.scopes, root.id = s.instanceRoot x ∧ root.calledInstance = some (s.instanceOf x) := by
  have inInstance := Laws.State.instanceRoot_spec formed present
  rw [Laws.State.instanceOf_root]
  by_cases called : Laws.State.CalledRoot s (s.instanceRoot x)
  · obtain ⟨root, member, named, isCalled⟩ := called
    obtain ⟨name, carried⟩ := Option.isSome_iff_exists.mp isCalled
    refine .inr ⟨root, member, named, ?_⟩
    rw [← named, Laws.State.find?_record formed.distinct.scopesKeyed member]
    simp [carried]
  · have rooted := inInstance.2.1.resolve_left called
    refine .inl ⟨?_, rooted⟩
    cases found : s.scopeOf? (s.instanceRoot x) with
    | none => rfl
    | some entry =>
      obtain ⟨member, named⟩ := Laws.State.scopeOf?_some found
      cases carried : entry.calledInstance with
      | none => simp [carried]
      | some name =>
        exact absurd ⟨entry, member, named, by simp [carried]⟩ called

/-- Every called root's identifier is longer than the process instance's, so none is the instance's own. -/
theorem instanceId_shorter {program : Program} {s : State} (formed : WellFormed program s) (named : Named program s) :
    ∀ root ∈ s.scopes, ∀ name, root.calledInstance = some name → s.instanceId.length < name.text.length := by
  suffices bounded : ∀ bound, ∀ root ∈ s.scopes, ∀ name, root.calledInstance = some name → name.text.length ≤ bound →
      s.instanceId.length < name.text.length from
    fun root member name carried => bounded _ root member name carried (Nat.le_refl _)
  intro bound
  induction bound with
  | zero =>
    intro root member name carried short
    obtain ⟨call, _, _, names⟩ := named.owner formed member (by simp [carried])
    rw [carried] at names
    have longer := Laws.State.calledBy_longer (s.instanceOf call.scope) (program.publicId call.element)
      call.activation
    rw [← Option.some.inj names] at longer
    omega
  | succ bound ih =>
    intro root member name carried short
    obtain ⟨call, present, _, names⟩ := named.owner formed member (by simp [carried])
    rw [carried] at names
    have longer := Laws.State.calledBy_longer (s.instanceOf call.scope) (program.publicId call.element)
      call.activation
    rw [← Option.some.inj names] at longer
    rcases instanceOf_home formed (formed.owned.occurrenceScopes call present) with ⟨own, _⟩ | ⟨caller, inside, _, calls⟩
    · rw [own, Laws.State.text_named] at longer; exact longer
    · have := ih caller inside _ calls (by omega)
      omega

/-- Under `WellFormed` and the lane invariant, where owners of one instance root with one authored identifier are of one
element, each derived identity names exactly one called instance. -/
theorem identitiesApart_of {program : Program} {s : State} (formed : WellFormed program s) (calls : CallsFormed program s)
    (placed : OwnersPlaced program s) : IdentitiesApart s := by
  suffices bounded : ∀ bound, ∀ first ∈ s.scopes, ∀ second ∈ s.scopes, ∀ name, first.calledInstance = some name →
      second.calledInstance = some name → name.text.length ≤ bound → first.id = second.id by
    intro first one second two called same
    obtain ⟨name, carried⟩ := Option.isSome_iff_exists.mp called
    exact bounded _ first one second two name carried (same ▸ carried) (Nat.le_refl _)
  intro bound
  induction bound with
  | zero =>
    intro first one _ _ name carried _ short
    have := instanceId_shorter formed calls.named first one name carried
    omega
  | succ bound ih =>
    intro first one second two name carried carried' short
    obtain ⟨call, present, owns, names⟩ := calls.named.owner formed one (by simp [carried])
    obtain ⟨call', present', owns', names'⟩ := calls.named.owner formed two (by simp [carried'])
    rw [carried] at names
    rw [carried'] at names'
    obtain ⟨caller, element, activation⟩ := Laws.State.calledBy_injective ((Option.some.inj names).symm.trans
      (Option.some.inj names'))
    have longer := Laws.State.calledBy_longer (s.instanceOf call.scope) (program.publicId call.element)
      call.activation
    rw [← Option.some.inj names] at longer
    have rooted : s.instanceRoot call.scope = s.instanceRoot call'.scope := by
      rcases instanceOf_home formed (formed.owned.occurrenceScopes call present) with ⟨own, home⟩ |
          ⟨root, inside, home, carries⟩ <;>
        rcases instanceOf_home formed (formed.owned.occurrenceScopes call' present') with ⟨own', home'⟩ |
          ⟨root', inside', home', carries'⟩
      · rw [home, home']
      · rw [← caller, own] at carries'
        exact absurd (instanceId_shorter formed calls.named root' inside' _ carries') (by rw [Laws.State.text_named]; exact Nat.lt_irrefl _)
      · rw [caller, own'] at carries
        exact absurd (instanceId_shorter formed calls.named root inside _ carries) (by rw [Laws.State.text_named]; exact Nat.lt_irrefl _)
      · rw [← home, ← home', ih root inside root' inside' _ carries (caller ▸ carries') (by omega)]
    have same := placed call present call' present' ⟨first, one, by simp [carried], owns⟩
      ⟨second, two, by simp [carried'], owns'⟩ rooted element
    have keys : Laws.State.key s call = Laws.State.key s call' := by
      simp only [Laws.State.key, caller, same, activation,
        calls.roled first one (by simp [carried]) call present owns,
        calls.roled second two (by simp [carried']) call' present' owns']
    have one_ := Laws.State.nodup_map_eq formed.distinct.keys present present' keys
    subst one_
    exact calls.ownersApart first one second two (by simp [carried]) (by simp [carried']) (owns.trans owns'.symm)

/-- An element `Program.element?` finds belongs to the process of its own header. -/
private theorem definitionAt_element {program : Program} {id : ElementId} {element : Element}
    (found : program.element? id = some element) :
    definitionAt program id = (program.processOf element.header).map (·.definition) := by
  simp [definitionAt, found]

/-- An occurrence's instance root has an entry: it is `State.root` or a called root (`Placed.rooted`, `Placed.entered`). -/
private theorem entry_of_root {program : Program} {s : State} (formed : WellFormed program s) (placed : Placed program s)
    {x : ScopeOccurrenceId} (present : x ∈ Laws.State.scopeIds s) :
    ∃ data, s.slots.instances[s.instanceRoot x]? = some data := by
  rcases (Laws.State.instanceRoot_spec formed present).2.1 with ⟨root, member, named, called⟩ | rooted
  · rw [← named]
    exact placed.entered root member called
  · rw [rooted]
    exact placed.rooted

/-- An owner of a called root is of an element the program declares. -/
private theorem declared {program : Program} {id : ElementId} (active : ((program.element? id).bind (·.activity?)).isSome) :
    ∃ element, program.element? id = some element := by
  cases found : program.element? id with
  | none => rw [found] at active; simp at active
  | some element => exact ⟨element, rfl⟩

/-- Where every occurrence is placed and the authored identifiers are apart within each process, owners of called roots
of one instance root with one authored identifier are of one element: both are Activities (`ActivityOwners`), so their
authored identifiers are their elements' own, and both elements belong to the process the root's entry records. -/
theorem ownersPlaced_of {program : Program} {s : State} (formed : WellFormed program s) (calls : CallsFormed program s)
    (placed : Placed program s) (apart : PublicIdsApart program) : OwnersPlaced program s := by
  intro first one second two owner owner' rooted named
  obtain ⟨root, member, called, owns⟩ := owner
  obtain ⟨root', member', called', owns'⟩ := owner'
  obtain ⟨element, found⟩ := declared (calls.activities root member called first one owns)
  obtain ⟨element', found'⟩ := declared (calls.activities root' member' called' second two owns')
  obtain ⟨data, recorded⟩ := entry_of_root formed placed (formed.owned.occurrenceScopes first one)
  have process := placed.occurrences first one data recorded
  have process' := placed.occurrences second two data (rooted ▸ recorded)
  rw [definitionAt_element found] at process
  rw [definitionAt_element found'] at process'
  rw [Laws.IL.publicId_element found, Laws.IL.publicId_element found'] at named
  have same := apart element (Laws.IL.element?_mem found) element' (Laws.IL.element?_mem found')
    (process.trans process'.symm) (ElementId.mk.inj named)
  rw [← Laws.IL.element?_header found, ← Laws.IL.element?_header found', same]

/-! ### The clauses reject

A Call `CallIt`'s first occurrence in the process root and called roots of ordinals 2 and 3 below it: each clause rejects
a state the others accept. -/

/-- The process root of the witnesses. -/
def witnessRoot : ScopeOccurrence := { id := (.ofSegments []), element := none, position := 0 }

/-- The key of `CallIt`'s first occurrence in the process root. -/
def callItKey : OccurrenceId := { scope := (.ofSegments []), element := ⟨"CallIt"⟩, ordinal := 0 }

/-- A called root of the witnesses, the `ordinal`th of `CallIt` in the process root, owned by `owner`. -/
def witnessCalled (ordinal : Nat) (owner : Option OccurrenceId) : ScopeOccurrence :=
  { id := (.ofSegments [{ element := ⟨"CallIt"⟩, ordinal := .committed ordinal }]), element := some ⟨"CallIt"⟩, position := 0
    occurrence := owner, calledInstance := some (.named "I1-call") }

/-- A called root that no occurrence owns breaks `Named`. -/
theorem unowned_root_rejected (program : Program) :
    ¬ Named program { instanceId := "I1", scopeMap := Laws.State.ofScopes [witnessRoot, witnessCalled 2 none] } := fun named => by
  simpa [witnessCalled] using (named (witnessCalled 2 none) (by simp [Laws.State.scopes_eq, witnessRoot, witnessCalled, Laws.State.ScopeOccurrenceId.ofSegments_inj]) rfl).1

/-- A called root owned by a Multi-Instance body breaks `Roled`: the body and its first instance share their element
and activation, so the instance's invocation would name its root alike. -/
theorem body_owner_rejected :
    ¬ Roled { instanceId := "I1", scopeMap := Laws.State.ofScopes [witnessRoot, witnessCalled 2 (some callItKey)]
              occurrenceMap := Laws.State.ofOccurrences
                [{ id := callItKey, element := ⟨"CallIt"⟩, scope := (.ofSegments []), activation := 1
                   position := 1, role := .multiInstanceBody }] } := fun roled => by
  have := roled (witnessCalled 2 (some callItKey)) (by simp [Laws.State.scopes_eq, witnessRoot, witnessCalled, Laws.State.ScopeOccurrenceId.ofSegments_inj]) rfl _ (Laws.State.mem_ofOccurrences_singleton.mpr rfl) rfl
  exact absurd (congrArg ActivationRole.isElement this) (by simp)

/-- A called root owned by an occurrence of no Activity breaks `ActivityOwners`: the program holds no element. -/
theorem nonActivity_owner_rejected (program : Program) :
    ¬ ActivityOwners { program with elements := [] }
      { instanceId := "I1", scopeMap := Laws.State.ofScopes [witnessRoot, witnessCalled 2 (some callItKey)]
        occurrenceMap := Laws.State.ofOccurrences
          [{ id := callItKey, element := ⟨"CallIt"⟩, scope := (.ofSegments []), activation := 1, position := 1 }] } := fun owners => by
  have activity := owners (witnessCalled 2 (some callItKey)) (by simp [Laws.State.scopes_eq, witnessRoot, witnessCalled, Laws.State.ScopeOccurrenceId.ofSegments_inj]) rfl _ (Laws.State.mem_ofOccurrences_singleton.mpr rfl) rfl
  cases found : ({ program with elements := [] } : Program).element? ⟨"CallIt"⟩ with
  | none => simp [found] at activity
  | some element => simpa using Laws.IL.element?_mem found

/-- One occurrence owning two called roots breaks `OwnersApart`. -/
theorem twice_owned_rejected :
    ¬ OwnersApart { instanceId := "I1", scopeMap := Laws.State.ofScopes [witnessRoot, witnessCalled 2 (some callItKey), witnessCalled 3 (some callItKey)] } :=
  fun apart => by
    simpa [witnessCalled] using apart (witnessCalled 2 (some callItKey)) (by simp [Laws.State.scopes_eq, witnessRoot, witnessCalled, Laws.State.ScopeOccurrenceId.ofSegments_inj])
      (witnessCalled 3 (some callItKey)) (by simp [Laws.State.scopes_eq, witnessRoot, witnessCalled, Laws.State.ScopeOccurrenceId.ofSegments_inj]) rfl rfl rfl

/-- A committed start keeps the lane invariant. -/
def CallsFormedAtStart (hooks : Hooks) : Prop :=
  ∀ (program : Program) (input : Input) (after : State),
    Step.step hooks program none input = .ok after → CallsFormed program after

/-- Every instance a committed population run holds keeps the lane invariant under its deployment's program. -/
def CallsFormedInPopulation (hooks : Hooks) : Prop :=
  ∀ (admission : Program → Option String) (stimuli : List Population.Stimulus) (result : Population.Result),
    Population.runStimuli hooks admission stimuli = .ok result →
    ∀ instance_ ∈ result.instances, CallsFormed instance_.deployment.program instance_.state

/-- PC-SCOPE-05: an invocation creates exactly the derived identity, and keeps call associations valid. Every called
root an input creates belongs to a present Call occurrence and is named `InstanceName.calledBy` of its caller's
instance, the Call's authored identifier and its activation; the lane invariant and the placement lane hold after the
input; and two called roots with one instance identifier are one scope occurrence (`IdentitiesApart`).

P0 stated it of every well-formed before-state, which is false three times. A program whose process lists two Calls
with one authored identifier names both instances alike at one activation (`PublicIdsApart`). A well-formed state
whose called roots are already named alike, or misnamed, is no state a run reaches: `WellFormed` does not speak of
called identities, so the before-state keeps the lane invariant (`CallsFormed`), which `CallsFormedAtStart` and
`CallsFormedInPopulation` establish. And identities stay apart only where every occurrence lies in the process its
instance runs (root decision C-7, 2026-11-15): the before-state keeps the placement lane (`PlacedLane`, which
`PlacedAtStart` and `PlacedInPopulation` establish) under the model premise that the program's references stay in
one process and its identifiers are unique (`ReferencesPlaced`). -/
def CalledIdentityUnique (hooks : Hooks) : Prop :=
  ∀ (program : Program) (input : Input) (before after : State),
    PublicIdsApart program → ReferencesPlaced program → Laws.Step.AtRest hooks program before →
    CallsFormed program before → PlacedLane program before → Step.step hooks program (some before) input = .ok after →
    (∀ root ∈ after.scopes, root ∉ before.scopes → root.calledInstance.isSome →
      ∃ call ∈ after.occurrences, root.occurrence = some call.id ∧ root.calledInstance =
        some ((after.instanceOf call.scope).calledBy (program.publicId call.element) call.activation)) ∧
    CallsFormed program after ∧ PlacedLane program after ∧ IdentitiesApart after

/-! ## A Call's own hooks

Generic in the hooks: a statement of `Hooks.enterActivity` and `Hooks.behaveActivity` or of `Hooks.completeCall` holds of
every hooks record whose hooks are Work's (`Laws.Work.beginCall_eq`, `Laws.Work.completeCall_queues`); `Kernel.Proofs.Step` instantiates it
at `Registry.hooks`. -/

open Kernel.Laws.State (scopeIds)

/-- An Activity's inputs, entered from a well-formed state, add only a scope occurrence that calls no instance, and
leave every identifier below the next one to issue. -/
private theorem enterInputs_facts {program : Program} {framed : Bool} {header : Header} {inputs : List (String × Value)}
    {occurrence : Occurrence} {state : State} (formed : WellFormed program state) :
      (∀ root ∈ (Feature.Work.enterInputs framed header inputs occurrence state).scopes, root.calledInstance.isSome →
        root ∈ state.scopes) ∧
      ∀ entry ∈ (Feature.Work.enterInputs framed header inputs occurrence state).scopes,
        entry.id ≠ occurrence.scope.child occurrence.element
          (.fresh (Feature.Work.enterInputs framed header inputs occurrence state).issuing
            (Feature.Work.enterInputs framed header inputs occurrence state).issueNext) := by
  have below : ∀ entry ∈ state.scopes, Laws.State.ScopeIssued state entry.id := formed.issued.scopes
  rw [Laws.Work.enterInputs_eq]
  split
  · exact ⟨fun _ inside _ => inside, Laws.State.scopes_fresh formed⟩
  · obtain ⟨facts, shown⟩ : ∃ facts, state.recordOwned occurrence inputs = state.recordWrites facts := ⟨_, rfl⟩
    have recorded := Laws.State.recordWrites_eq state facts
    rw [shown]
    refine ⟨fun root inside called => ?_, fun entry inside same => ?_⟩
    · rw [recorded, Laws.State.enterScope_eq] at inside
      rcases Laws.State.mem_scopeList_insert_cases inside with old | new
      · exact old
      · rw [new] at called; cases called
    · rw [recorded, Laws.State.enterScope_eq] at inside same
      dsimp only at same
      rcases Laws.State.mem_scopeList_insert_cases inside with old | new
      · -- The scope occurrences that stood were issued, and the issuer's next issue but two is not in the table (DC12).
        have untabled : state.issued[Issue.fresh state.issuing (state.issueNext + 1 + 1)]? = none := by
          cases tabled : state.issued[Issue.fresh state.issuing (state.issueNext + 1 + 1)]? with
          | none => rfl
          | some slot => exact absurd (formed.issuer.below _ slot tabled) (by omega)
        exact Laws.State.entered_unissued _ _ untabled (by rw [← same]; exact below entry old)
      · rw [new] at same
        simp [Laws.State.child_eq, Laws.State.ScopeOccurrenceId.ofSegments_inj] at same
        exact absurd same.2 (by omega)

theorem callInstallsSnapshot {hooks : Hooks} {workHooks : Feature.Work.WorkHooks}
    {write behaving : Ctx → ScopeOccurrenceId → List (String × Value) → Writer → State → Outcome}
    (enter : hooks.enterActivity = Feature.Work.enterActivity write)
    (behave : hooks.behaveActivity = Feature.Work.behaveActivity workHooks behaving)
    (opens : ∀ ctx root s s', workHooks.openCalled ctx root s = .ok s' →
      s'.scopeMap = s.scopeMap ∧ s'.variables = s.variables)
    (stored : ∀ ctx start root s s', workHooks.standCalled ctx start root s = .ok s' →
      s'.scopeMap = s.scopeMap ∧ s'.variables = s.variables) : CallInstallsSnapshot hooks := by
  intro ctx header payload work occurrence _ state _ after root formed quiet called entry ran inside isCalled _ fresh
  rw [enter] at entry
  rw [behave] at ran
  obtain ⟨framed, inputs, process, invoked⟩ := Laws.Work.beginCall_eq called entry ran
  obtain ⟨initiator, installed, start, invoked⟩ := invoked
  obtain ⟨key, rfl, selected, invoked⟩ := invoked
  obtain ⟨initiated, evaluated, invoked⟩ := invoked
  obtain ⟨heard, listened, ended⟩ := invoked
  have opened := opens _ _ _ _ listened
  obtain ⟨rootsKept, unissued⟩ := enterInputs_facts (framed := framed) (header := header) (inputs := inputs) formed
  refine ⟨process, initiator, installed, selected, initiated, evaluated, ?_⟩
  have scopes : (Feature.Work.enterInputs framed header inputs occurrence state |>.enterCalled ctx.program occurrence
      (initiator ++ installed) process.definition key).1.scopeMap = (Feature.Work.enterInputs framed header inputs occurrence state).scopeMap.insert
      (occurrence.scope.child occurrence.element
        (.fresh (Feature.Work.enterInputs framed header inputs occurrence state).issuing
          (Feature.Work.enterInputs framed header inputs occurrence state).issueNext))
       { id := occurrence.scope.child occurrence.element
           (.fresh (Feature.Work.enterInputs framed header inputs occurrence state).issuing
             (Feature.Work.enterInputs framed header inputs occurrence state).issueNext)
         element := some occurrence.element
         position := .fresh (Feature.Work.enterInputs framed header inputs occurrence state).issuing
           ((Feature.Work.enterInputs framed header inputs occurrence state).issueNext + 1)
         occurrence := some occurrence.id
         calledInstance := some (((Feature.Work.enterInputs framed header inputs occurrence state).instanceOf occurrence.scope).calledBy
           (ctx.program.publicId occurrence.element) occurrence.activation) } ∧
      (Feature.Work.enterInputs framed header inputs occurrence state |>.enterCalled ctx.program occurrence
        (initiator ++ installed) process.definition key).1.variables = (Feature.Work.enterInputs framed header inputs occurrence state).variables.insert
        (occurrence.scope.child occurrence.element
          (.fresh (Feature.Work.enterInputs framed header inputs occurrence state).issuing
            (Feature.Work.enterInputs framed header inputs occurrence state).issueNext))
        (Variables.ofBindings (initiator ++ installed)) := by
    rw [Laws.State.enterCalled_eq _ _ _ _ _]; simp
  -- The none start's begin is queued, or its job stood (R-37), which opens subscriptions only.
  have kept : after.scopeMap = (Feature.Work.enterInputs framed header inputs occurrence state |>.enterCalled ctx.program
      occurrence (initiator ++ installed) process.definition key).1.scopeMap ∧
      after.variables = (Feature.Work.enterInputs framed header inputs occurrence state |>.enterCalled ctx.program
        occurrence (initiator ++ installed) process.definition key).1.variables := by
    rcases ended with rfl | stood
    · simp only [Laws.State.signal_eq]; exact opened
    · exact ⟨(stored _ _ _ _ _ stood).1.trans opened.1, (stored _ _ _ _ _ stood).2.trans opened.2⟩
  rw [Laws.State.scopes_eq, kept.1, scopes.1] at inside
  rcases Laws.State.mem_scopeList_insert_cases inside with old | new
  · exact absurd (rootsKept root old isCalled) fresh
  · rw [new, kept.2, scopes.2]
    exact Std.ExtTreeMap.getElem?_insert_self

theorem returnContinuesCaller {hooks : Hooks} {workHooks : Feature.Work.WorkHooks}
    {write : Ctx → ScopeOccurrenceId → List (String × Value) → Writer → State → Outcome}
    (call : hooks.completeCall = Feature.Work.completeCall workHooks write) (inPlace : Laws.Work.WritesInPlace write)
    (silent : ∀ ctx process root state, (∀ listener ∈ process.listeners, listener.event ≠ some "end") →
      workHooks.calledListen ctx process (.end false) root state = .ok state) : ReturnContinuesCaller hooks := by
  intro ctx header payload root occurrence state after quiet _ ran
  rw [call] at ran
  obtain ⟨process, heard, listed, returned⟩ := Laws.Work.completeCall_queues inPlace ran
  obtain ⟨listened, returned⟩ := returned
  obtain ⟨mid, queued, ⟨signals, tokens, batchTokens, ⟨scopeMap, items⟩⟩, ⟨written, rfl⟩⟩ := returned
  cases (silent _ _ _ _ (quiet process listed)).symm.trans listened
  refine ⟨⟨queued ++ [.complete occurrence.id .outgoing (.activity .outputSet [] []) .outward],
    by unfold Laws.State.Queues Laws.State.allSignals; simp [signals],
    fun signal member id leave writes rule same => ?_⟩,
    fun other inside _ => by rw [Laws.State.scopes_eq] at inside ⊢; simpa [scopeMap] using inside,
    fun item inside _ => Laws.State.items_same inside (by simp [items]),
    by unfold Laws.State.allQueuedTokens; simp [tokens, batchTokens]⟩
  rcases List.mem_append.mp member with member | member
  · obtain ⟨_, _, _, rfl⟩ := written signal member
    exact absurd same Laws.Step.write_ne_complete
  · rw [List.mem_singleton.mp member] at same
    exact (Laws.Step.complete_inj same).1.symm

/-! ## The lane invariant through an input

Every state operation but a Call's entry keeps the called roots and their owners' names: it adds no called root, and
an owner that stays keeps its record and its process instance (`CallsFormed.carry`), since what an operation removes
lies within what it removes (`Laws.State.Left`, `Laws.State.Cleared`) and what it adds lies below what stands. A
Call's entry adds the one called root its begun Call, which owns none yet, names (`CallsFormed.enterCalled`). The
feature records follow from these frames (`Proofs.Frame`); `Kernel.Proofs.Step` composes them for the registered
hooks. -/

open Kernel.Proofs.Frame (Clause FrameAlongside Alongside StoresAlongside OccursAlongside ClosureAlongside StepAlongside phases_alongside)

/-- `call` of `t` names the called roots it owns as a record of `s` with its identity, role and element named them. -/
def NamesAlike (program : Program) (s t : State) (call : Occurrence) : Prop :=
  ∃ old ∈ s.occurrences, old.id = call.id ∧ old.role = call.role ∧ old.element = call.element ∧
    (t.instanceOf call.scope).calledBy (program.publicId call.element) call.activation =
      (s.instanceOf old.scope).calledBy (program.publicId old.element) old.activation

/-- A record of `s` that stays in its process instance names alike. -/
theorem NamesAlike.same {program : Program} {s t : State} {call : Occurrence} (member : call ∈ s.occurrences)
    (stays : t.instanceOf call.scope = s.instanceOf call.scope) : NamesAlike program s t call :=
  ⟨call, member, rfl, rfl, rfl, by rw [stays]⟩

section Carry

variable {program under : Program} {s t : State}

/-- A change that adds no called root, and whose owners of called roots name alike, keeps the lane invariant. -/
theorem CallsFormed.carry (kept : CallsFormed program s)
    (roots : ∀ root ∈ t.scopes, root.calledInstance.isSome → root ∈ s.scopes)
    (owners : ∀ root ∈ t.scopes, root.calledInstance.isSome → ∀ call ∈ t.occurrences, root.occurrence = some call.id →
      NamesAlike program s t call) : CallsFormed program t where
  named root member called := by
    have old := roots root member called
    refine ⟨(kept.named root old called).1, fun call inside owned => ?_⟩
    obtain ⟨record, present, alike⟩ := owners root member called call inside owned
    obtain ⟨same, _, _, names⟩ := alike
    rw [names]
    exact (kept.named root old called).2 record present (owned.trans (congrArg some same.symm))
  roled root member called call inside owned := by
    obtain ⟨record, present, alike⟩ := owners root member called call inside owned
    obtain ⟨same, role, _⟩ := alike
    exact role ▸ kept.roled root (roots root member called) called record present (owned.trans (congrArg some same.symm))
  activities root member called call inside owned := by
    obtain ⟨record, present, alike⟩ := owners root member called call inside owned
    obtain ⟨same, _, element, _⟩ := alike
    exact element ▸
      kept.activities root (roots root member called) called record present (owned.trans (congrArg some same.symm))
  ownersApart first one second two called called' same :=
    kept.ownersApart first (roots first one called) second (roots second two called') called called' same

/-- A change that keeps the scope occurrences and the instance identifier and adds no occurrence keeps the lane
invariant. -/
theorem CallsFormed.same (kept : CallsFormed program s) (scopeMap : t.scopeMap = s.scopeMap)
    (occurrences : ∀ occurrence ∈ t.occurrences, occurrence ∈ s.occurrences) (named : t.instanceId = s.instanceId) :
    CallsFormed program t :=
  kept.carry (fun _ member _ => Laws.State.scopes_congr scopeMap ▸ member) fun _ _ _ call inside _ =>
    .same (occurrences call inside) (Laws.State.instanceOf_congr scopeMap named _)

/-- Queuing a signal keeps the lane invariant. -/
theorem CallsFormed.signal (kept : CallsFormed program s) (signal : Signal) : CallsFormed program (s.signal signal) :=
  kept.same (by rw [Laws.State.signal_eq]) (by rw [Laws.State.signal_eq]; exact fun _ member => member)
    (by rw [Laws.State.signal_eq])

/-- Dropping an occurrence record keeps the lane invariant. -/
theorem CallsFormed.withoutRecord (kept : CallsFormed program s) (id : OccurrenceId) :
    CallsFormed program (State.withoutRecord s id) := by
  have fewer := (Laws.State.withoutRecord_occurrences_sublist s id).subset
  rw [Laws.State.withoutRecord_eq] at fewer ⊢
  exact kept.same rfl (fun _ member => fewer member) rfl

/-- A change that removes what lies within the scope occurrence it leaves keeps the lane invariant: an owner that stays
lies outside it, and so does its scope occurrence, which keeps its process instance. -/
theorem CallsFormed.left {scope : ScopeOccurrenceId} (formed : WellFormed under s) (left : Laws.State.Left s t scope)
    (kept : CallsFormed program s) : CallsFormed program t :=
  kept.carry (fun _ member _ => left.scopesSubset member) fun _ _ _ call inside _ => by
    obtain ⟨present, outside⟩ := (left.occurrences call).mp inside
    obtain ⟨entry, member, named⟩ := List.mem_map.mp (formed.owned.occurrenceScopes call present)
    exact .same present (left.instances _
      (List.mem_map.mpr ⟨entry, (left.scopes entry).mpr ⟨member, named ▸ outside⟩, named⟩))

/-- A clearing that keeps only occurrences lying in no scope occurrence strictly within the cleared one keeps the lane
invariant. -/
theorem CallsFormed.cleared {scope : ScopeOccurrenceId} {keep : List OccurrenceId} (formed : WellFormed under s)
    (cleared : Laws.State.Cleared s t scope keep)
    (kept : ∀ occurrence ∈ s.occurrences, occurrence.id ∈ keep → ¬ Laws.State.StrictlyWithin s occurrence.scope scope)
    (holds : CallsFormed program s) : CallsFormed program t :=
  holds.carry (fun _ member _ => cleared.scopesSubset member) fun _ _ _ call inside _ => by
    obtain ⟨present, outside⟩ := (cleared.occurrences call).mp inside
    have strict : ¬ Laws.State.StrictlyWithin s call.scope scope := by
      rcases outside with outside | stays
      · exact fun within => outside within.1
      · exact kept call present stays
    obtain ⟨entry, member, named⟩ := List.mem_map.mp (formed.owned.occurrenceScopes call present)
    exact .same present (cleared.instances _
      (List.mem_map.mpr ⟨entry, (cleared.scopes entry).mpr ⟨member, named ▸ strict⟩, named⟩))

/-- A scope occurrence added below a parent, with an identifier not yet taken, keeps the process instance of every
scope occurrence that stood. -/
theorem instanceOf_grown {entry : ScopeOccurrence} (formed : WellFormed under s)
    (scopeMap : t.scopeMap = s.scopeMap.insert entry.id entry)
    (fresh : ∀ other ∈ s.scopes, other.id ≠ entry.id) (linked : entry.parent.isSome) (named : t.instanceId = s.instanceId)
    {x : ScopeOccurrenceId} (present : x ∈ scopeIds s) : t.instanceOf x = s.instanceOf x := by
  have members : ∀ found, found ∈ t.scopes ↔ found ∈ s.scopes ∨ found = entry := fun _ => by
    rw [Laws.State.scopes_eq t, scopeMap]
    exact Laws.State.mem_scopeList_insert_fresh formed.distinct.scopesKeyed fresh
  have keyedT : Laws.State.ScopesKeyed t.scopeMap := by
    rw [scopeMap]; exact Laws.State.scopesKeyed_insert formed.distinct.scopesKeyed entry
  refine Laws.State.instanceOf_kept formed keyedT (fun other member orphan => ?_) named present
    fun above upper _ => (members above).mpr (.inl upper)
  rcases (members other).mp member with old | rfl
  · exact (formed.rooted.2.1 other old).mp orphan
  · rw [orphan] at linked; cases linked

/-- Entering a scope occurrence, which calls no instance, keeps the lane invariant. -/
theorem CallsFormed.entered {frame : Bool} (formed : WellFormed under s) (holds : CallsFormed program s) (element : ElementId)
    (parent : ScopeOccurrenceId) (locals : List (String × Value)) (owner : Option OccurrenceId) :
    CallsFormed program (s.enterScope element parent locals owner frame).1 := by
  have scopes := (Laws.State.enterScope_eq s element parent locals owner (frame := frame) ▸ rfl :
    (s.enterScope element parent locals owner frame).1.scopeMap =
      s.scopeMap.insert (parent.child element (.fresh s.issuing s.issueNext))
        { id := parent.child element (.fresh s.issuing s.issueNext), element := some element,
          position := .fresh s.issuing (s.issueNext + 1), occurrence := owner, frame })
  have occurrences : (s.enterScope element parent locals owner frame).1.occurrences = s.occurrences := by
    rw [Laws.State.enterScope_eq]
  have named : (s.enterScope element parent locals owner frame).1.instanceId = s.instanceId := by
    rw [Laws.State.enterScope_eq]
  refine holds.carry (fun root member called => ?_) fun _ _ _ call inside _ => ?_
  · rw [Laws.State.scopes_eq, scopes] at member
    rcases Laws.State.mem_scopeList_insert_cases member with old | new
    · exact old
    · rw [new] at called; cases called
  · rw [occurrences] at inside
    exact .same inside (instanceOf_grown (entry := { id := _, element := _, position := _, occurrence := _, calledInstance := _, frame := _ }) formed scopes
      (Laws.State.scopes_fresh formed) rfl named
      (formed.owned.occurrenceScopes call inside))

/-- Reserving an occurrence keeps the lane invariant: the reservation's identity is fresh, so it owns no called root. -/
theorem CallsFormed.reserved (formed : WellFormed under s) (holds : CallsFormed program s) (element : ElementId)
    {scope : ScopeOccurrenceId} (stands : scope ∈ Laws.State.scopeIds s) (role : ActivationRole := .element) (continuation : Continuation := .flow) (released : Option FlowSource := none) :
    CallsFormed program (s.reserve element scope role continuation released).1 := by
  have reserves := Laws.State.reserve_reserves s element scope role continuation released
  refine holds.carry (fun _ member _ => reserves.scopes ▸ member) fun root member _ call inside owned => ?_
  rcases reserves.mem_occurrences inside with old | new
  · exact .same old (reserves.instances _)
  · rw [new] at owned
    rw [reserves.scopes] at member
    obtain ⟨owner, present, named, _⟩ := formed.owned.scopeOwners root member _ owned
    have below := formed.issued.occurrences owner present
    rw [named] at below
    exact (reserves.fresh formed.issuer (by rw [reserves.placed]; exact stands) below).elim

/-- Beginning an admitted request keeps the lane invariant: the begun occurrence owns no scope occurrence
(`Laws.State.begin_unowned`). -/
theorem CallsFormed.begun (formed : WellFormed under s) (holds : CallsFormed program s) (request : BeginRequest)
    (role : ActivationRole) (sourceType : String) (stands : request.scope ∈ Laws.State.scopeIds s)
    (admitted : ∀ id ∈ Laws.State.names request, Laws.State.Startable s request.scope id ∧ Laws.State.Unclaimed s id) :
    CallsFormed program (s.beginOccurrence request role sourceType).1 := by
  have begins := Laws.State.beginOccurrence_begins (state := s) request (fun _ => formed.distinct.occurrencesKeyed) role sourceType
  have unowned := Laws.State.begin_unowned formed request role sourceType stands admitted
  refine holds.carry (fun _ member _ => begins.scopes ▸ member) fun root member _ call inside owned => ?_
  rcases begins.mem_occurrences inside with old | new
  · exact .same old (begins.instances _)
  · rw [new] at owned
    exact absurd owned (unowned root member)

/-- Starting a reservation's occurrence keeps the lane invariant: its record keeps its identity, role, element, scope
occurrence and activation. -/
theorem CallsFormed.startReserved (holds : CallsFormed program s) {occurrence : Occurrence}
    (member : occurrence ∈ s.occurrences) (sourceType : String) :
    CallsFormed program (s.startReserved occurrence sourceType).1 := by
  cases begun : occurrence.begun with
  | true => rw [Laws.State.startReserved_begun s sourceType begun]; exact holds
  | false =>
    have starts := Laws.State.startReserved_starts s sourceType begun
    refine holds.carry (fun _ inside _ => starts.scopes ▸ inside) fun _ _ _ call inside _ => ?_
    rcases starts.mem_occurrences inside with present | made
    · exact .same present (starts.instances _)
    · subst made
      exact ⟨occurrence, member, rfl, rfl, rfl, by rw [starts.instances]⟩

/-- A Call's entry of its called root keeps the lane invariant, for a present Call of the element role, of an Activity
the program declares, that owns no called root yet: the new root is the one called root its Call owns, named as `State.enterCalled` names it, and every
scope occurrence that stood keeps its process instance. -/
theorem CallsFormed.enterCalled (formed : WellFormed under s) (holds : CallsFormed program s) {call : Occurrence}
    (member : call ∈ s.occurrences) (role : call.role = .element)
    (activity : ((program.element? call.element).bind (·.activity?)).isSome)
    (unowned : ∀ root ∈ s.scopes, root.calledInstance.isSome → root.occurrence ≠ some call.id)
    (variables : List (String × Value)) (definition : DefinitionRef) (businessKey : Option String) :
    CallsFormed program (s.enterCalled program call variables definition businessKey).1 := by
  have stays : ∀ {x}, x ∈ scopeIds s → (s.enterCalled program call variables definition businessKey).1.instanceOf x = s.instanceOf x :=
    fun present => instanceOf_grown (t := (s.enterCalled program call variables definition businessKey).1)
      (entry := { id := _, element := _, position := _, occurrence := _, calledInstance := _, frame := _ }) formed
      (by rw [Laws.State.enterCalled_eq]) (Laws.State.scopes_fresh formed) rfl (by rw [Laws.State.enterCalled_eq]) present
  rw [Laws.State.enterCalled_eq _ _ _ _ _] at stays ⊢
  have only : ∀ other ∈ s.occurrences, other.id = call.id → other = call := fun other inside same =>
    Laws.State.nodup_map_eq formed.distinct.occurrences inside member same
  refine ⟨fun root inside called => ?_, fun root inside called other present owned => ?_,
    fun root inside called other present owned => ?_, fun first one second two called called' same => ?_⟩
  · rcases Laws.State.mem_scopeList_insert_cases inside with old | new
    · refine ⟨(holds.named root old called).1, fun other present owned => ?_⟩
      rw [stays (formed.owned.occurrenceScopes other present)]
      exact (holds.named root old called).2 other present owned
    · rw [new]
      refine ⟨rfl, fun other present owned => ?_⟩
      obtain rfl := only other present (Option.some.inj owned).symm
      rw [stays (formed.owned.occurrenceScopes other present)]
  · rcases Laws.State.mem_scopeList_insert_cases inside with old | new
    · exact holds.roled root old called other present owned
    · rw [new] at owned
      obtain rfl := only other present (Option.some.inj owned).symm
      exact role
  · rcases Laws.State.mem_scopeList_insert_cases inside with old | new
    · exact holds.activities root old called other present owned
    · rw [new] at owned
      obtain rfl := only other present (Option.some.inj owned).symm
      exact activity
  · rcases Laws.State.mem_scopeList_insert_cases one with old | new <;>
      rcases Laws.State.mem_scopeList_insert_cases two with old' | new'
    · exact holds.ownersApart first old second old' called called' same
    · rw [new'] at same
      exact absurd same (unowned first old called)
    · rw [new] at same
      exact absurd same.symm (unowned second old' called')
    · rw [new, new']

end Carry

/-- What `CallsFormed` reads: the scope occurrences, the occurrences and the instance's own name. -/
def callsFormedReads : List Clause := [.scopeMap, .occurrences, .instanceId]

theorem callsFormed_frame (program : Program) : FrameAlongside program (CallsFormed program) :=
  .derive callsFormedReads
    (fun _ _ agree held => held.same (agree .scopeMap (by decide +kernel))
      (fun _ member => (show _ = _ from agree .occurrences (by decide +kernel)) ▸ member) (agree .instanceId (by decide +kernel)))
    (enterScope := .given fun _ element parent locals owner formed _ _ _ _ held => held.entered formed element parent locals owner)
    (reserve := .given fun _ element _ formed stands _ _ held => held.reserved formed element stands.mem)
    (leaveScope := .given fun _ _ _ formed present _ held => held.left formed (Laws.State.leaveScope_left formed present))
    (clearInside := .given fun _ _ _ keep formed present kept held =>
      held.cleared formed (Laws.State.clearInside_cleared formed present keep) kept)
    (disarm := .given fun _ host _ held => held.same (by rw [Laws.State.disarm_def])
      (fun _ member => (Laws.State.disarm_occurrences _ host).subset member) (by rw [Laws.State.disarm_def]))

/-- The state operations the hooks apply keep the lane invariant. -/
theorem callsFormed_alongside (program : Program) : Alongside program (CallsFormed program) :=
  { callsFormed_frame program with
    instanceBegin := fun _ request _ _ _ held => held.signal (.begin request)
    defer := fun _ requests _ _ _ held => held.same (by rw [Laws.State.deferBegins_eq])
      (by rw [Laws.State.deferBegins_eq]; exact fun _ member => member) (by rw [Laws.State.deferBegins_eq])
    leaveInstance := fun _ _ _ _ formed _ _ present held => held.left formed (Laws.State.leaveScope_left formed present)
    runs := fun _ _ _ _ _ held => held.same rfl (fun _ member => member) rfl }

/-- Storing compensation runs keeps the lane invariant. -/
theorem callsFormed_stores (program : Program) : StoresAlongside program (CallsFormed program) :=
  { callsFormed_frame program with
    storeRuns := fun _ _ _ _ _ held _ _ => held.same rfl (fun _ member => member) rfl }

/-- The features' reservations, queued triggers and a Call's entry of its called root keep the lane invariant. -/
theorem callsFormed_occursAlongside (program : Program) : OccursAlongside program (CallsFormed program) where
  reserve _ element _ role continuation released formed stands _ _ held :=
    held.reserved formed element stands.mem role continuation released
  occur _ element scope leave writes rule offers _ _ _ held := held.signal (.occur element scope leave writes rule offers)
  compensate _ _ _ _ _ _ _ _ _ _ _ held := held.signal _
  throwCompensate _ _ _ _ _ _ _ _ _ _ held := held.signal _
  errorCompensate _ _ _ _ _ _ _ _ held := held.signal _
  raise _ _ _ _ _ held := held.signal _
  enterCalled _ _ variables definition businessKey formed member _ role binds framed held :=
    held.enterCalled formed member role binds.activity framed.uncalled variables definition businessKey

/-- `Step`'s own phases keep the lane invariant; cancelling is `Proofs.Frame.FrameAlongside.cancelOccurrence`. -/
theorem callsFormed_stepAlongside (program : Program) : StepAlongside program (CallsFormed program) where
  toFrameAlongside := callsFormed_frame program
  journal _ _ _ _ held _ _ _ := held.same rfl (fun _ member => member) rfl
  unreport _ held := held.same rfl (fun _ member => member) rfl
  queueBatch _ _ _ _ _ held := by
    rw [Laws.State.queueBatch_grouped_eq]
    exact held.same rfl (fun _ member => member) rfl
  dequeue _ _ _ _ held := held.same rfl (fun _ member => member) rfl
  unqueue _ _ _ held := held.same rfl (fun _ member => member) rfl
  untoken _ _ _ _ held := by rw [Laws.State.takeToken_eq]; exact held.same rfl (fun _ member => member) rfl
  begin _ request role sourceType formed stands admitted _ _ held :=
    held.begun formed request role sourceType stands.mem admitted.2.1
  cancel le _ _ formed held := (callsFormed_frame program).cancelOccurrence le
    (fun _ id _ _ kept => kept.withoutRecord id) (fun _ _ _ kept => kept.same rfl (fun _ member => member) rfl) formed held
  runOrder _ _ _ formed held counted batches keys _ made :=
    { named := orderJournal_named formed counted batches keys held.named made
      roled := orderJournal_roled formed counted batches keys held.roled made
      activities := orderJournal_activities formed counted batches keys held.activities made
      ownersApart := orderJournal_ownersApart formed counted batches keys held.ownersApart made }

/-- `WellFormed` and the lane invariant of called instances. -/
def Formed (program : Program) (s : State) : Prop :=
  WellFormed program s ∧ CallsFormed program s

/-- An input starts from an empty journal, intents, draft and write log (`Step.onRunning`), which keeps `Formed`. -/
theorem formed_reset {s : State} (holds : Formed program s) (committed : Laws.State.Committed s) :
    Formed program { s with journal := [], intents := [], transitions := ∅, offerRounds := ∅, outboxes := ∅, draft := {}, writes := [], completionBase := s.nextOrder } :=
  ⟨Laws.State.reset_wellFormed holds.1 committed, holds.2.same rfl (fun _ inside => inside) rfl⟩

/-- The completion pipeline's own phases keep the lane invariant where they keep `WellFormed`. -/
theorem callsFormed_pipelinePhases (pipeline : Laws.Step.PipelinePhases WellFormed) : Laws.Step.PipelinePhases Formed where
  startReserved _ s occurrence sourceType holds member unnamed origin :=
    ⟨pipeline.startReserved _ _ occurrence sourceType holds.1 member unnamed (origin.mono fun _ held => held.1), by
      rw [Laws.State.closeOwnItems_def]
      exact (holds.2.startReserved member sourceType).same rfl (fun _ inside => inside) rfl⟩
  removeOccurrence program le _ occurrence holds member free :=
    have removed := pipeline.removeOccurrence _ le _ occurrence holds.1 member free
    ⟨⟨removed.1, (callsFormed_frame program).removeOccurrence le
      (fun _ id _ _ kept => kept.withoutRecord id) holds.1 holds.2⟩, removed.2⟩
  recordEnd _ _ key terminal holds :=
    ⟨pipeline.recordEnd _ _ key terminal holds.1, by
      rw [Laws.State.recordEnd_eq]
      exact holds.2.same rfl (fun _ inside => inside) rfl⟩

/-- `Step`'s phases keep `WellFormed` and the lane invariant. -/
theorem formed_phases (phases : Laws.Step.Phases WellFormed) : Laws.Step.Phases Formed :=
  phases_alongside phases callsFormed_stepAlongside fun _ _ _ held => held.same rfl (fun _ inside => inside) rfl

/-- A start's fresh instance calls no instance. -/
theorem callsFormed_initial (program : Program) (instanceId : String) (variables : List (String × Value))
    (businessKey : Option String) :
    CallsFormed program (State.initial instanceId variables businessKey) := by
  rw [Laws.State.initial_eq]
  refine ⟨fun root member called => ?_, fun root member called => ?_, fun root member called => ?_,
    fun first member _ _ called => ?_⟩ <;>
    simp only [Laws.State.scopes_eq, Laws.State.mem_scopeList_single] at member <;> subst member <;> cases called

end Kernel.Proofs.Former
