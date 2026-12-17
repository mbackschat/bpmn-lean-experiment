module

public import Kernel.Proofs.Frame
public import Kernel.Laws.Step.Commits
public import Kernel.Laws.Step.Ends
public import Kernel.Laws.Scopes
public import Kernel.Laws.Step.Covers
public import Kernel.Laws.State.Committed

/-! # Proofs: cancellation (P3)

The statements of the proof wave's cancellation lane ([PLAN, P3](../../docs/PLAN.md#proof-wave)), from a
`Laws.State.WellFormed` before-state: subtree removal leaves no token, open item, occurrence or variable of the removed
subtree; an input addressed to a removed occurrence is rejected without effect; queued work naming a removed scope
occurrence has no effect; every owning feature is notified once. Each is stated over a hooks parameter and closes when
`Kernel.Proofs.Step` proves it of `Registry.hooks`. No model premise is needed: removal is generic (`State.clearInside`,
`State.cancelOccurrence`) and reads no IL.

A proof here composes `Laws.Step`'s, `Laws.Hooks`' and `Laws.State`'s lemmas and opens no body. Subtree removal rests on
the state-invariant lane's preservation of `WellFormed` and on the step keeping its before-state's scope occurrences
(`StepKeepsScopes`), an invariant of the closure relative to the before-state, which the state operations keep
(`Alongside`) and `Kernel.Proofs.Cancellation.Registered` carries through the registered hooks. A removed occurrence's
single end fact rests on each micro-step keeping the input's end facts from its start (`MicroStepsKeepEnds`,
`Laws.Step.EndsKept`), which the completion pipeline keeps only as a unit (`Laws.Step.complete_ends`). Nothing
executable imports this module.
-/

@[expose] public section

/-! ## Cancellation's relation across compaction at commit (DC12)

The fields `ScopesKept` reads across `Step.orderJournal`'s compaction.

The before-state is committed (`Laws.State.Committed`), so every key it holds is committed throughout and the commit's
renaming fixes it: a scope occurrence it held is issued after the commit, and one the committed state holds under its
key is its record, renamed onto itself.
-/

namespace Kernel.Laws.State

/-- **A committed state holds no pending activation** (KD5): the commit numbered every activation and resolved every
called instance's name, so publication reads committed numbers only. Its issue table is empty, which a pending
occurrence activation (`OccurrencesCounted`) or name (`IssuedBelow.names`) would have to be in. -/
theorem Committed.resolved {program : Program} {s : State} (committed : Committed s) (formed : WellFormed program s) :
    (∀ occurrence ∈ s.occurrences, occurrence.activation.isFresh = false) ∧
      ∀ scope ∈ s.scopes, ∀ name, scope.calledInstance = some name → name.unresolved = false := by
  refine ⟨fun occurrence member => ?_, fun scope member name called =>
    (formed.issued.names scope member name called).resolved_of_empty committed.issued⟩
  have counted := formed.occurrencesCounted occurrence member
  unfold Counted at counted
  split at counted
  · rename_i activation; simp [key] at activation; rw [activation]; exact isFresh_committed _
  · simp [committed.issued] at counted

end Kernel.Laws.State

namespace Kernel.Proofs.Cancellation

variable {schedule : BranchSchedule}

open Kernel Kernel.Step Kernel.Laws.State Kernel.Laws.Step

/-- **`ScopesKept before` across the commit** (discharges `scopesKept_stepAlongside`'s `runOrder`, both fields of
`ScopesKept`, stated over them): what the settled state kept of a committed, well-formed before-state's scope
occurrences, the committed state keeps. -/
theorem orderJournal_scopesKept {programBefore program : Program} {before start state : State} {log : RunLog}
    {after : State} (formedBefore : WellFormed programBefore before) (committed : Committed before)
    (formed : WellFormed program state)
    (counted : CountersFrom start state)
    (batches : state.batchSignals = [] ∧ state.batchTokens = [] ∧ state.batchIntents = [])
    (kept : (∀ old ∈ before.scopes, ScopeIssued state old.id) ∧
      ∀ entry ∈ state.scopes, entry.id ∈ scopeIds before → entry ∈ before.scopes)
    (made : orderJournal schedule start (.ok (state, log)) = .ok after) :
    (∀ old ∈ before.scopes, ScopeIssued after old.id) ∧
      ∀ entry ∈ after.scopes, entry.id ∈ scopeIds before → entry ∈ before.scopes := by
  have ran := orderJournal_spec formed counted batches made
  have facts := ordered_facts log formed counted batches
  have counted := facts.counted
  have rooted := facts.rooted
  have fixes : Fixes (commitRenaming schedule start log (ordered log state)) := renameBy_fixes _
  have fixed : ∀ old ∈ before.scopes, renameScope (commitRenaming schedule start log (ordered log state)) old.id = old.id :=
    fun old member => scope_fixed committed.issued (formedBefore.issued.scopes old member) fixes
  refine ⟨fun old member => ?_, fun entry member standing => ?_⟩
  · have issued := compact_scopeIssued ran counted rooted (kept.1 old member)
    rwa [fixed old member] at issued
  · obtain ⟨settled, inside, rfl⟩ := compact_scope_eq ran member
    obtain ⟨old, oldIn, oldId⟩ := List.mem_map.mp standing
    have same : old.id = settled.id := renameScope_apart counted rooted (kept.1 old oldIn) (List.mem_map_of_mem inside)
      (by rw [fixed old oldIn]; exact oldId)
    have held := kept.2 settled inside (by rw [← same]; exact List.mem_map_of_mem oldIn)
    have owner : settled.occurrence.map (renameId (commitRenaming schedule start log (ordered log state))) = settled.occurrence := by
      cases link : settled.occurrence with
      | none => rfl
      | some id =>
        obtain ⟨occurrence, present, named, -⟩ := formedBefore.owned.scopeOwners settled held id link
        rw [Option.map_some, id_fixed committed.issued (named ▸ formedBefore.issued.occurrences occurrence present) fixes]
    have position : commitRenaming schedule start log (ordered log state) settled.position = settled.position := by
      cases standing : settled.position with
      | committed n => exact fixes n
      | fresh unit index =>
        have tabled := formedBefore.issued.positions settled held unit index standing
        rw [committed.issued] at tabled
        simp at tabled
    have called : settled.calledInstance.map (·.rename (commitRenaming schedule start log (ordered log state))) =
        settled.calledInstance := by
      cases carried : settled.calledInstance with
      | none => rfl
      | some name =>
        rw [Option.map_some, rename_resolved _ ((committed.resolved formedBefore).2 settled held name carried)]
    rw [← same, fixed old oldIn, same, owner, position, called]
    exact held

end Kernel.Proofs.Cancellation

namespace Kernel.Proofs.Cancellation

variable {le : Issue → Issue → Bool}

variable {program : Program} {schedule : BranchSchedule}

open Kernel
open Kernel.Laws.State (WellFormed Within scopeIds occurrenceIds)
open Kernel.Proofs.Frame

/-- After a committed input, nothing lies in the subtree, in the before-state, of a scope occurrence the input
removed: no token, open item, occurrence or variable set (BPMN 2.0.2 §13.5.3, §10.5.6; `Laws.State.ClearsInside`). The
feature slots' entries there (parked joins, Multi-Instance runs, compensation runs) are not stated. -/
def SubtreeRemoved (hooks : Hooks) : Prop :=
  ∀ (program : Program) (input : Input) (before after : State) (removed : ScopeOccurrenceId),
    Laws.Step.AtRest hooks program before → Step.step hooks program (some before) input = .ok after →
    removed ∈ scopeIds before → removed ∉ scopeIds after →
    (∀ token ∈ Laws.State.allQueuedTokens after, ¬ Within before token.busyScope removed) ∧
    (∀ item ∈ itemList after.openItems, ¬ Within before item.scope removed) ∧
    (∀ occurrence ∈ after.occurrences, ¬ Within before occurrence.scope removed) ∧
    (∀ x ∈ after.variables, ¬ Within before x removed)

/-- The occurrence `occurrence` of `state` has the public identity `ref`: its element, activation and process instance
are the reference's, it is numbered under its element's counter, and it has begun or an open item waits for it. The
role matters because each role numbers under its own counter (R8), so a Multi-Instance body and its first instance
share element and activation; a reservation no item waits for answers to no reference. -/
def Designates (program : Program) (state : State) (ref : OccurrenceRef) (occurrence : Occurrence) : Prop :=
  (program.publicId occurrence.element = ref.element ∧ occurrence.activation = .committed ref.activation ∧
    (state.instanceOf occurrence.scope).text = ref.processInstanceId) ∧ occurrence.role = ref.role ∧
    (occurrence.begun = true ∨ ∃ item ∈ itemList state.openItems, item.id.occurrence = occurrence.id)

/-- The input addresses the occurrence with public identity `ref`: a command, a timer firing or an effect result. -/
def AddressedTo (input : Input) (ref : OccurrenceRef) : Prop :=
  (∃ payload : CommandInput, input = .command payload ∧ payload.subject = .occurrence ref) ∨
    (∃ payload : TimerInput, input = .timerFire payload ∧ payload.occurrence = ref) ∨
    ∃ payload : EffectInput, input = .effectResult payload ∧ payload.occurrence = ref

/-- An input addressed to an occurrence the before-state no longer holds is rejected, so it commits nothing
(`unknown-user-task`, `unknown-incident`, `unknown-occurrence`, `unknown-timer`, `unknown-effect`). -/
def LateInputRejected (hooks : Hooks) : Prop :=
  ∀ (program : Program) (input : Input) (before : State) (ref : OccurrenceRef),
    WellFormed program before → AddressedTo input ref → (∀ occurrence ∈ before.occurrences, ¬ Designates program before ref occurrence) →
    ∃ code, Step.step hooks program (some before) input = .error (.rejected code)

/-- The queued signal acts in the scope occurrence `scope`: its work, as `Step.signalWork` builds it, does something
in `scope` (an arming, a begin, an `occur`: `SignalWork.scopes`) or acts from it (a write, a removal, a compensation, a
compensation's failure in its handler context: `SignalWork.requires`). The signal alone fixes both
(`Laws.Step.signalWork_targets`), so the hooks and context the work is read under are immaterial. A queued raise
(`Signal.raise`) names neither, so `QueuedWorkInert` states nothing of it: its search starts at its origin's scope
occurrence and fails the micro-step if that is gone (`raise-from-missing-scope`, `Feature.Propagation.searchScopes`),
but a raising Activity's own catching boundary fires before any search reads the scope tree
(`Feature.Propagation.raise`). -/
def ActsIn (signal : Signal) (scope : ScopeOccurrenceId) : Prop :=
  ∃ (hooks : Hooks) (ctx : Ctx),
    scope ∈ (Step.signalWork hooks ctx signal).scopes ∨ scope ∈ (Step.signalWork hooks ctx signal).requires

/-- Nothing a later micro-step or the observation boundary reads changed but the journal: the scope tree, occurrences,
open items, tokens, variables, queued signals, feature slots, the occurrence, position and activation
counters, status, failure and the running batch's intents are as they were. -/
structure Inert (before after : State) : Prop where
  scopes : after.scopes = before.scopes
  occurrences : after.occurrences = before.occurrences
  openItems : after.openItems = before.openItems
  tokens : Laws.State.allQueuedTokens after = Laws.State.allQueuedTokens before
  variables : after.variables = before.variables
  signals : Laws.State.allSignals after = Laws.State.allSignals before
  slots : after.slots = before.slots
  occurrenceOrdinals : after.occurrenceOrdinals = before.occurrenceOrdinals
  nextOrder : after.nextOrder = before.nextOrder
  activations : after.activations = before.activations
  status : after.status = before.status
  failure : after.failure = before.failure
  batchIntents : after.batchIntents = before.batchIntents

/-- Queued work naming a scope occurrence that was issued and has since been removed has no effect: the closure
micro-step that runs it either fails the input or changes nothing but the journal (`Kernel/Step/Stale.lean`). Under
`Step` it never commits (`queuedWorkInert`): the micro-step fails and the input with it, so "no effect" is that
failure and `Inert` holds vacuously. It is stated of any closure state: such work keeps `WellFormed`, which asks only
that what queued work names was issued (`Laws.State.QueueSound`). -/
def QueuedWorkInert (hooks : Hooks) : Prop :=
  ∀ (ctx : Ctx) (state after : State) (next : Signal) (unit : UnitKey) (scope : ScopeOccurrenceId),
    state.queuedSignals[unit]? = some next → ActsIn next scope → Laws.State.ScopeIssued state scope →
    scope ∉ scopeIds state →
    Step.microStep hooks ctx unit (.signal (Step.signalName next)) none State.root (Step.dispatchSignal hooks ctx next)
      { state with queuedSignals := state.queuedSignals.erase unit } = .ok after →
    Inert { state with queuedSignals := state.queuedSignals.erase unit } after

/-- Every begun occurrence a committed input removes ends exactly once in the input's journal, which is when `Step`
hands a cancelled one to `Hooks.cancelled`, the owning features' notice: the journal's cancelled facts and their end
facts are made together (`Laws.State.removal_cancels_with_ends` of `State.clearInside` and `State.cancelOccurrence`);
the input's other end facts come from `State.recordEnd`. It covers every removed begun occurrence, a completed one as
much as a cancelled one; under the registered hooks `Hooks.cancelled` does nothing (`Laws.Registry.hooks_cancelled`),
so the single end fact is the whole notice. -/
def RemovedEndOnce (hooks : Hooks) : Prop :=
  ∀ (program : Program) (input : Input) (before after : State) (occurrence : Occurrence),
    Laws.Step.AtRest hooks program before → Step.step hooks program (some before) input = .ok after →
    occurrence ∈ before.occurrences → occurrence.begun = true → occurrence.id ∉ occurrenceIds after →
    ∃ earlier terminal later, after.journal.flatMap (·.ended) = earlier ++ (before.keyOf occurrence, terminal) :: later ∧
      ∀ fact ∈ earlier ++ later, fact.1 ≠ before.keyOf occurrence

/-! ## Queued work naming a removed scope occurrence -/

/-- `QueuedWorkInert` holds vacuously: the micro-step never commits. Work that does something in a removed scope
occurrence (an arming, a begin, an `occur`) is stale, and work that acts from one (a write, a removal, a compensation, a
compensation's failure) is gone (#121), which the signal's targets decide whatever the hooks
(`Laws.Step.signalWork_targets`, `Laws.Step.perform_absent`); either fails the micro-step's body, which a committed
micro-step ran (`Laws.Step.microStep_ok`). -/
theorem queuedWorkInert {hooks : Hooks} : QueuedWorkInert hooks := by
  intro ctx state after next unit scope _ acts issued removed ran
  obtain ⟨-, -, ran⟩ := Laws.Step.microStep_ok ran
  obtain ⟨_, _, body, -⟩ := ran
  rw [Laws.Step.dispatchSignal_eq] at body
  obtain ⟨other, otherCtx, names⟩ := acts
  obtain ⟨scopes, _, requires, _⟩ := Laws.Step.signalWork_targets hooks other ctx otherCtx next
  rcases Laws.Step.perform_absent
      (state := { { state with queuedSignals := state.queuedSignals.erase unit } with issuing := unit, issueNext := 0 })
      (by rw [scopes, requires]; exact names)
      issued fun entry member same => removed (List.mem_map.mpr ⟨entry, member, same⟩) with failed | failed <;>
    rw [failed] at body <;> cases body

/-! ## Inputs addressed to a removed occurrence -/

/-- An item an addressed lookup finds in a state with the before-state's occurrences, items, scope tree and instance
identity waits for an occurrence of the before-state that the lookup's reference designates: `WellFormed` gives every
open item an occurrence of its own element in its own scope occurrence (`Laws.State.Owned.itemOccurrences`) numbered
under its element's counter (`Laws.State.ItemRoles`), and the distinct identifiers make it the one the item's
activation was read from. -/
theorem item_designates {program : Program} {before s : State} {ref : OccurrenceRef} {item : OpenItem}
    (formed : WellFormed program before) (occurrences : s.occurrences = before.occurrences)
    (items : itemList s.openItems = itemList before.openItems) (sameInstance : s.instanceOf = before.instanceOf)
    (member : item ∈ itemList s.openItems) (named : program.publicId item.element = ref.element)
    (activation : (s.occurrence? item.id.occurrence).map (·.activation) = some (.committed ref.activation))
    (instance_ : (s.instanceOf item.scope).text = ref.processInstanceId)
    (role : (s.occurrence? item.id.occurrence).map (·.role) = some ref.role) :
    ∃ occurrence ∈ before.occurrences, Designates program before ref occurrence := by
  obtain ⟨owner, owned, ownerId, ownerFacts⟩ := formed.owned.itemOccurrences item (items ▸ member)
  obtain ⟨ownerElement, ownerScope⟩ := ownerFacts
  obtain ⟨found, lookup, foundActivation⟩ := Option.map_eq_some_iff.mp activation
  rw [lookup, Option.map_some, Option.some.injEq] at role
  obtain ⟨foundMember, foundId⟩ := Laws.State.occurrence?_some lookup
  have same : found = owner :=
    Laws.State.nodup_map_eq formed.distinct.occurrences (occurrences ▸ foundMember) owned (foundId.trans ownerId.symm)
  subst same
  exact ⟨found, owned, ⟨⟨ownerElement ▸ named, foundActivation, ownerScope ▸ sameInstance ▸ instance_⟩,
    role, .inr ⟨item, items ▸ member, ownerId.symm⟩⟩⟩

/-- `LateInputRejected`: an input addressed to an occurrence the before-state does not hold finds nothing to act on,
neither the occurrence (`Laws.Step.occurrenceOf?_some` reads `Designates`' clauses) nor an open item of it
(`item_designates`), so `Step` rejects it before its transition commits anything (`Laws.Step.step_unknown`). -/
theorem lateInputRejected {hooks : Hooks} : LateInputRejected hooks := by
  intro program input before ref formed addressed undesignated
  refine Laws.Step.step_unknown addressed fun ctx s program_ occurrences items scopes named => ?_
  have sameInstance : s.instanceOf = before.instanceOf := funext (Laws.State.instanceOf_congr scopes named)
  subst program_
  refine ⟨?_, fun detail => ?_⟩
  · refine Option.eq_none_iff_forall_ne_some.mpr fun occurrence found => ?_
    obtain ⟨member, ⟨publicId, activation, instance_⟩, role, held⟩ := Laws.Step.occurrenceOf?_some found
    exact undesignated occurrence (occurrences ▸ member)
      ⟨⟨publicId, activation, sameInstance ▸ instance_⟩, role, items ▸ held⟩
  · refine Option.eq_none_iff_forall_ne_some.mpr fun pair found => ?_
    have facts := Laws.Hooks.itemDetail?_some (item := pair.1) (value := pair.2) found
    obtain ⟨occurrence, owned, designated⟩ :=
      item_designates formed occurrences items sameInstance facts.1 facts.2.1 facts.2.2.1 facts.2.2.2.1 facts.2.2.2.2
    exact undesignated occurrence owned designated

/-! ## Subtree removal

A committed input leaves nothing in the subtree of a scope occurrence it removed because two facts of the after-state
meet: it is well-formed, so everything it holds lies in a scope occurrence it holds whose parent it holds
(`Laws.State.Owned`, `Laws.State.Rooted`), and every scope occurrence it holds that the before-state held is the
before-state's record (`ScopesKept`), so its parent link is unchanged. Climbing the before-state's links from anything
inside the removed subtree would then reach the removed scope occurrence inside the after-state. -/

/-- The scope occurrences of `before` survive into `s` unchanged, if at all, and `s` issues above them, so a scope
occurrence `s` enters is none of them: what a committed input keeps of its before-state's scope tree (a scope
occurrence is entered once with its parent, `State.enterScope`, and removed whole, `State.clearInside`,
`State.leaveScope`). -/
def ScopesKept (before s : State) : Prop :=
  (∀ old ∈ before.scopes, Laws.State.ScopeIssued s old.id) ∧ ∀ entry ∈ s.scopes, entry.id ∈ scopeIds before → entry ∈ before.scopes

/-- A committed input keeps its well-formed before-state's scope occurrences (`ScopesKept`). -/
def StepKeepsScopes (hooks : Hooks) : Prop :=
  ∀ (program : Program) (input : Input) (before after : State),
    Laws.Step.AtRest hooks program before → Step.step hooks program (some before) input = .ok after →
    ScopesKept before after

/-- In a well-formed state the parent of a scope occurrence is one of its scope occurrences. -/
theorem parent_stands {s : State} (formed : WellFormed program s) {entry : ScopeOccurrence} (member : entry ∈ s.scopes)
    {parent : ScopeOccurrenceId} (link : entry.parent = some parent) : parent ∈ scopeIds s := by
  rcases Within.up (formed.rooted.2.2 entry member) with isRoot | ⟨child, inside, same, above⟩
  · simp [(formed.rooted.2.1 entry member).mpr isRoot] at link
  · obtain ⟨above, childLink, reaches⟩ := above
    obtain rfl := Laws.State.scope_unique formed.distinct inside member same
    obtain rfl := Option.some.inj (childLink.symm.trans link)
    rcases Within.up reaches with isRoot | ⟨top, topInside, topSame, _⟩
    · exact isRoot ▸ formed.rooted.1
    · exact List.mem_map.mpr ⟨top, topInside, topSame⟩

/-- No scope occurrence of a well-formed after-state that keeps its well-formed before-state's scope occurrences lies,
in the before-state, within one the after-state no longer holds. -/
theorem outside_removed {before after : State} (formedBefore : WellFormed program before) (formedAfter : WellFormed program after)
    (kept : ScopesKept before after) {removed : ScopeOccurrenceId} (gone : removed ∉ scopeIds after)
    {scope : ScopeOccurrenceId} (member : scope ∈ scopeIds after) : ¬ Within before scope removed := by
  intro within
  refine gone ?_
  clear gone
  induction within with
  | refl => exact member
  | parent child parent _ inside link _ climb =>
    obtain ⟨entry, kept_, same⟩ := List.mem_map.mp member
    have old := kept.2 entry kept_ (same ▸ List.mem_map.mpr ⟨child, inside, rfl⟩)
    obtain rfl := Laws.State.scope_unique formedBefore.distinct old inside same
    exact climb (parent_stands formedAfter kept_ link)

/-- `SubtreeRemoved`, from the state-invariant lane's `Proofs.State.StepKeepsWellFormed` (`wellFormed`, stated here
as its unfolding so that this module does not import `Proofs.State`'s feature laws) and `StepKeepsScopes`: the
after-state's tokens, open items, occurrences and variable sets lie in its scope occurrences (`Laws.State.Owned`), none
of which lies within a removed one (`outside_removed`). -/
theorem subtreeRemoved {hooks : Hooks}
    (wellFormed : ∀ (program : Program) (input : Input) (before after : State),
      Laws.Step.AtRest hooks program before → Step.step hooks program (some before) input = .ok after →
        WellFormed program after)
    (scopes : StepKeepsScopes hooks) : SubtreeRemoved hooks := by
  intro program input before after removed rest ran _ gone
  have formedAfter := wellFormed program input before after rest ran
  have outside := fun {scope} => outside_removed rest.formed formedAfter
    (scopes program input before after rest ran) gone (scope := scope)
  exact ⟨fun token member => outside (formedAfter.owned.tokenScopes token member),
    fun item member => outside (formedAfter.owned.itemScopes item member),
    fun occurrence member => outside (formedAfter.owned.occurrenceScopes occurrence member),
    fun variables member => outside (formedAfter.owned.variableScopes variables member)⟩

/-- Well-formed, with the scope occurrences of `before` kept: the invariant a committed input carries from its
before-state through every hook and phase. -/
def KeepsScopes (before : State) (program : Program) (s : State) : Prop :=
  WellFormed program s ∧ ScopesKept before s

/-- A well-formed state keeps its own scope occurrences, issued below its counter. -/
theorem KeepsScopes.self {program : Program} {before : State} (formed : WellFormed program before) :
    KeepsScopes before program before :=
  ⟨formed, fun old member => formed.issued.scopes old member, fun _ member _ => member⟩

/-- A committed input keeps `KeepsScopes` of its well-formed, committed before-state: what the walk gives from the
hooks' contract and `Step`'s phases of `KeepsScopes` of every before-state and the input's start, which keeps it
(`KeepsScopes.self`), since an input's reset changes no field `ScopesKept` reads (`Kernel.Proofs.Cancellation.Registered`
walks it through `Proofs.State.running_keeps`). -/
def KeepsScopesWalk (hooks : Hooks) : Prop :=
  ∀ (program : Program) (input : Input) (before after : State), Laws.Step.AtRest hooks program before →
    Step.step hooks program (some before) input = .ok after → KeepsScopes before program after

/-- `StepKeepsScopes` from the walk of `KeepsScopes`. -/
theorem stepKeepsScopes {hooks : Hooks} (keeps : KeepsScopesWalk hooks) : StepKeepsScopes hooks :=
  fun program input before after rest ran => (keeps program input before after rest ran).2

/-- `SubtreeRemoved` from the walk of `KeepsScopes` alone: its `WellFormed` half is the state-invariant lane's
preservation, and its scope half `StepKeepsScopes`. -/
theorem subtreeRemoved_of_keeps {hooks : Hooks} (keeps : KeepsScopesWalk hooks) : SubtreeRemoved hooks :=
  subtreeRemoved (fun program input before after rest ran => (keeps program input before after rest ran).1)
    (stepKeepsScopes keeps)

/-! ### What the state operations keep of the before-state's scope occurrences

A hook or phase keeps `KeepsScopes before` when it keeps `WellFormed` (the state-invariant lane's records) and each
state operation it applies keeps `ScopesKept before`: it adds only a scope occurrence issued at the counter, drops
some, or leaves them, and never lowers the counter. The hooks' primitive operations are gathered in `FrameAlongside`
(`Kernel.Proofs.Frame`), which any property carried beside `WellFormed` fills, and those whose records carry no
premise for it in `Alongside`; `Kernel.Proofs.Cancellation.Registered` turns them into each feature's operations record
and the registered hooks' contract. -/

/-- `t` keeps the scope occurrences `before` held at `s`: those of `s` or ones under keys `s` never issued, while every
key `s` issued stays issued. -/
theorem ScopesKept.grow {before s t : State} (kept : ScopesKept before s) (grows : Laws.State.ScopeGrows s t)
    (scopes : ∀ entry ∈ t.scopes, entry ∈ s.scopes ∨ ¬ Laws.State.ScopeIssued s entry.id) : ScopesKept before t := by
  refine ⟨fun old member => grows.issued (kept.1 old member), fun entry member named => ?_⟩
  rcases scopes entry member with old | fresh
  · exact kept.2 entry old named
  · obtain ⟨prior, inside, same⟩ := List.mem_map.mp named
    exact absurd (same ▸ kept.1 prior inside) fresh

/-- `ScopesKept.grow` for an operation that drops scope occurrences. -/
theorem ScopesKept.shrink {before s t : State} (kept : ScopesKept before s) (fewer : t.scopes.Sublist s.scopes)
    (grows : Laws.State.ScopeGrows s t) : ScopesKept before t :=
  kept.grow grows fun _ member => .inl (fewer.subset member)

/-- `ScopesKept.grow` for an operation that keeps the scope occurrences and their counters. -/
theorem ScopesKept.same {before s t : State} (kept : ScopesKept before s) (scopes : t.scopes = s.scopes)
    (ordinals : t.scopeOrdinals = s.scopeOrdinals) (table : Laws.State.TableGrows s t := by exact .of_eq rfl) :
    ScopesKept before t :=
  kept.shrink (scopes ▸ .refl _) (.of_same (congrArg (List.map ScopeOccurrence.id) scopes) ordinals table)

/-- `ScopesKept.grow` for an operation that enters at most one scope occurrence, under a key fresh from `s`. -/
theorem ScopesKept.enter {before s t : State} (kept : ScopesKept before s) {x : ScopeOccurrenceId}
    (fresh : Laws.State.ScopeFresh s t x) (scopes : ∀ entry ∈ t.scopes, entry ∈ s.scopes ∨ entry.id = x) :
    ScopesKept before t :=
  kept.grow fresh.2.2 fun entry member => (scopes entry member).imp_right fun same => by
    rw [same]
    exact fresh.1

/-- The state operations the hooks apply keep the scope occurrences of any before-state. -/
theorem scopesKept_alongside (before : State) (program : Program) : Alongside program (ScopesKept before) where
  frame _ _ moved kept := kept.same moved.scopes moved.scopeOrdinals moved.table
  emit s _ _ _ _ _ kept := by rw [Laws.State.emit_eq]; exact kept
  complete s _ _ _ _ _ kept := by rw [Laws.State.signal_eq]; exact kept
  park _ _ _ _ kept := by rw [Laws.State.park_eq]; exact kept
  raise s _ _ _ _ _ kept := by rw [Laws.State.signal_eq]; exact kept
  signalBegin s _ _ _ _ kept := by
    rw [Laws.State.signal_eq]
    exact kept
  enterScope {frame} s element parent locals owner formed stands _ kept := by
    have fresh := Laws.State.enterScope_fresh (frame := frame) formed.historic formed.issuer element stands locals owner
    rw [Laws.State.enterScope_eq] at fresh ⊢
    exact kept.enter fresh fun entry member => (Laws.State.mem_scopeList_insert_cases member).imp_right fun new => by
      rw [new]
  reserve s element scope formed _ _ _ kept :=
    have reserves := Laws.State.reserve_reserves s element scope
    kept.same reserves.scopes reserves.scopeOrdinals (reserves.table formed.issuer)
  leaveScope le s scope formed _ _ kept :=
    kept.shrink ((Laws.State.removal_shrinks formed.distinct.scopesKeyed).2.1 scope).1
      ((Laws.State.removal_shrinks formed.distinct.scopesKeyed).2.1 scope).2.2
  clearInside le s scope keep formed _ _ kept :=
    kept.shrink ((Laws.State.removal_shrinks formed.distinct.scopesKeyed).1 scope keep).1
      ((Laws.State.removal_shrinks formed.distinct.scopesKeyed).1 scope keep).2.2
  disarm s host _ kept := by
    rw [Laws.State.disarm_def]
    exact kept
  setVariable s target name value _ kept :=
    have same := Laws.State.setVariable_same s target name value
    kept.same same.scopes same.scopeOrdinals (.of_eq same.issued)
  removeVariable s target name _ kept :=
    have same := Laws.State.removeVariable_same s target name
    kept.same same.scopes same.scopeOrdinals (.of_eq same.issued)
  instanceBegin s _ _ _ _ kept := by
    rw [Laws.State.signal_eq]
    exact kept
  defer s _ _ _ _ kept := by
    rw [Laws.State.deferBegins_eq]
    exact kept
  leaveInstance le s _ scope formed _ _ _ kept :=
    kept.shrink ((Laws.State.removal_shrinks formed.distinct.scopesKeyed).2.1 scope).1
      ((Laws.State.removal_shrinks formed.distinct.scopesKeyed).2.1 scope).2.2
  runs _ _ _ _ _ kept := kept.shrink (.refl _) (.refl _)

/-- Storing compensation runs keeps the scope occurrences of any before-state. -/
theorem scopesKept_stores (before : State) (program : Program) : StoresAlongside program (ScopesKept before) :=
  { (scopesKept_alongside before program).toFrameAlongside with
    storeRuns := fun _ _ _ _ _ kept _ _ => kept.shrink (.refl _) (.refl _) }

/-- `Step`'s phases keep the scope occurrences of a committed, well-formed before-state: journalling moves no scope
occurrence nor the counter, beginning issues at most one identity and enters no scope occurrence, cancelling drops some
(`Laws.State.removal_shrinks`), and the commit's renaming fixes the before-state's keys (`orderJournal_scopesKept`). -/
theorem scopesKept_stepAlongside {programBefore : Program} (before : State) (formedBefore : WellFormed programBefore before)
    (committed : Laws.State.Committed before) (program : Program) : StepAlongside program (ScopesKept before) where
  toFrameAlongside := (scopesKept_alongside before program).toFrameAlongside
  journal _ _ _ _ kept _ _ _ := kept
  queueBatch _ _ _ _ _ kept := by rw [Laws.State.queueBatch_grouped_eq]; exact kept
  runOrder _ _ _ formed kept counted batches _ _ made :=
    orderJournal_scopesKept formedBefore committed formed counted batches kept made
  dequeue _ _ _ _ kept := kept
  unqueue _ _ _ kept := kept
  untoken _ _ _ _ kept := by rw [Laws.State.takeToken_eq]; exact kept
  begin s request role sourceType formed _ _ _ _ kept :=
    have begins := Laws.State.beginOccurrence_begins (state := s) request (fun _ => formed.distinct.occurrencesKeyed) role sourceType
    kept.same begins.scopes begins.scopeOrdinals (begins.table formed.issuer)
  cancel le s id formed kept :=
    kept.shrink ((Laws.State.removal_shrinks formed.distinct.scopesKeyed).2.2.2 id).1
      ((Laws.State.removal_shrinks formed.distinct.scopesKeyed).2.2.2 id).2.2

/-- `Step`'s phases keep `KeepsScopes before` where they keep `WellFormed`. -/
theorem keepsScopes_phases {programBefore : Program} (phases : Laws.Step.Phases WellFormed) (before : State)
    (formedBefore : WellFormed programBefore before) (committed : Laws.State.Committed before) :
    Laws.Step.Phases (KeepsScopes before) :=
  phases_alongside phases (scopesKept_stepAlongside before formedBefore committed) fun _ _ _ kept => kept.same rfl rfl

/-- The completion pipeline's own phases keep `KeepsScopes before` where they keep `WellFormed`: starting a reservation
keeps the scope occurrences, removing an occurrence drops some (`Laws.State.removal_shrinks`), and journalling an end
moves none. -/
theorem keepsScopes_pipelinePhases (pipeline : Laws.Step.PipelinePhases WellFormed)
    (before : State) : Laws.Step.PipelinePhases (KeepsScopes before) where
  startReserved _ s occurrence sourceType holds member unnamed := by
    refine ⟨pipeline.startReserved _ _ occurrence sourceType holds.1 member unnamed, ?_⟩
    rw [Laws.State.closeOwnItems_def]
    show ScopesKept before (s.startReserved occurrence sourceType).1
    cases begun : occurrence.begun
    · have starts := Laws.State.startReserved_starts s sourceType begun
      exact holds.2.same starts.scopes starts.scopeOrdinals (.of_eq starts.issued)
    · rw [Laws.State.startReserved_begun s sourceType begun]
      exact holds.2
  removeOccurrence _ le s occurrence holds member free :=
    have removed := pipeline.removeOccurrence _ le _ occurrence holds.1 member free
    ⟨⟨removed.1, holds.2.shrink ((Laws.State.removal_shrinks holds.1.distinct.scopesKeyed).2.2.1 occurrence.id).1
      ((Laws.State.removal_shrinks holds.1.distinct.scopesKeyed).2.2.1 occurrence.id).2.2⟩, removed.2⟩
  recordEnd _ _ key terminal holds := ⟨pipeline.recordEnd _ _ key terminal holds.1, by
    rw [Laws.State.recordEnd_eq]
    exact holds.2⟩

/-! ## Every removed occurrence ends once

A committed input ends each begun occurrence it removes exactly once in its journal because it keeps, from its start
(the before-state with an empty journal and draft), what `Laws.Step.EndsKept` says of its end facts: they are distinct,
and each begun occurrence of the start that is gone has ended under its key there. Each micro-step keeps it and leaves
no end fact in the draft (`MicroStepsKeepEnds`), the hooks through their contract of `Laws.Step.EndsInv` and the
completion pipeline as a unit (`Laws.Step.complete_ends`). The invariant is indexed by the input's start, not by each
micro-step's: `WellFormed` says nothing of the end facts an input has journalled, so a micro-step from a well-formed
state whose journal already ends an occurrence it holds would end that occurrence twice. -/

/-- Each committed micro-step of an input on a running instance keeps the input's end facts from its start `b` and
leaves none in the draft: the input's own transition and every closure micro-step (`Laws.Step.ClosureStep`), between
micro-steps (`Laws.Step.Between`, DC12). -/
def MicroStepsKeepEnds (hooks : Hooks) : Prop :=
  (∀ (ctx : Ctx) (unit : UnitKey) (cause : Cause) (transition : State → Outcome) (b state after : State),
    Laws.Step.RunsTransition hooks ctx transition → Laws.Step.EndsInv b none ctx.program state →
    Laws.Step.Between state → Laws.State.InputStart state → Step.microStep hooks ctx unit cause none State.root transition state = .ok after →
    (Laws.Step.EndsInv b none ctx.program after ∧ Laws.Step.Between after) ∧ after.draft.ended = []) ∧
  ∀ (ctx : Ctx) (log : Step.RunLog) (unit : UnitKey) (b state after : State), Laws.Step.EndsInv b none ctx.program state →
    Laws.Step.Between state → Laws.Step.ClosureStep hooks ctx log unit state after →
    (Laws.Step.EndsInv b none ctx.program after ∧ Laws.Step.Between after) ∧ after.draft.ended = []

/-- Each committed micro-step of an input on a running instance keeps `inv` between micro-steps: its transition and
every closure micro-step. -/
def MicroStepsKeep (hooks : Hooks) (inv : Program → State → Prop) : Prop :=
  (∀ (ctx : Ctx) (unit : UnitKey) (cause : Cause) (transition : State → Outcome) (state after : State),
    Laws.Step.RunsTransition hooks ctx transition → inv ctx.program state → Laws.Step.Between state →
    Laws.State.InputStart state → Step.microStep hooks ctx unit cause none State.root transition state = .ok after →
    inv ctx.program after ∧ Laws.Step.Between after) ∧
  ∀ (ctx : Ctx) (log : Step.RunLog) (unit : UnitKey) (state after : State), inv ctx.program state →
    Laws.Step.Between state → Laws.Step.ClosureStep hooks ctx log unit state after →
    inv ctx.program after ∧ Laws.Step.Between after

/-- The walk of `Laws.Step.Keeps` keeps a property beside `WellFormed` through each micro-step, with the completion
pipeline as a premise: the closure's phases keep it by `ClosureAlongside` (`closurePhases_alongside`) when the issuer
resets keep it (`reissue`), and each body runs beside the transitions and the issuer it starts from (`framing`). -/
theorem microStepsKeep_alongside {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} {rel : Program → State → Prop}
    (contract : Laws.Step.HookContract hooks hookWrites fun program s => WellFormed program s ∧ rel program s)
    (phases : Laws.Step.ClosurePhases WellFormed) (side : ∀ program, ClosureAlongside program (rel program))
    (reissue : ∀ program s unit, rel program s → rel program { s with issuing := unit, issueNext := 0 })
    (facts : Laws.Step.StateFacts)
    (pipeline : Laws.Step.PipelineKeeps hooks fun program s => WellFormed program s ∧ rel program s)
    (framing : Laws.Step.Framing hooks hookWrites WellFormed) :
    MicroStepsKeep hooks fun program s => WellFormed program s ∧ rel program s :=
  ⟨fun _ _ _ _ _ _ runs holds between first ran => Laws.Step.microStep_carries contract
      (closurePhases_alongside phases side reissue) pipeline framing (fun _ _ holds => holds.1) holds between
      (fun _ keeps keepPhases kept _ transitioned => Laws.Step.transition_keeps keeps keepPhases runs kept first transitioned) ran,
    fun _ _ _ _ _ holds between step => Laws.Step.closureStep_carries contract (closurePhases_alongside phases side reissue)
      facts pipeline framing (fun _ _ holds => holds.1) holds between step⟩

/-- A list whose keys hold `key` once holds one fact of it, every other fact apart from it. -/
theorem once_of_count {α β : Type} [BEq α] [LawfulBEq α] {facts : List (α × β)} {key : α}
    (once : (facts.map (·.1)).count key = 1) :
    ∃ earlier value later, facts = earlier ++ (key, value) :: later ∧ ∀ fact ∈ earlier ++ later, fact.1 ≠ key := by
  obtain ⟨⟨found, value⟩, inside, named⟩ := List.mem_map.mp (List.count_pos_iff.mp (by omega) : key ∈ facts.map (·.1))
  simp only at named
  subst named
  obtain ⟨earlier, later, rfl⟩ := List.append_of_mem inside
  refine ⟨earlier, value, later, rfl, fun fact other same => ?_⟩
  simp only [List.map_append, List.map_cons, List.count_append, List.count_cons_self] at once
  have none : ∀ l : List (α × β), (l.map (·.1)).count found = 0 → fact ∉ l := fun l zero held =>
    List.count_eq_zero.mp zero (same ▸ List.mem_map_of_mem held)
  rcases List.mem_append.mp other with early | late
  · exact none earlier (by omega) early
  · exact none later (by omega) late

/-- `RemovedEndOnce` from `MicroStepsKeepEnds`: the input's start is well-formed and has ended nothing, so it keeps its
own end facts (`Laws.Step.EndsKept.start`); its micro-steps carry them to the settled closure, whose draft is empty, so
the removed occurrence's key, among distinct end keys, ends once in the journal, which run order only permutes. The
closure keeps the start's counters (`aux`, `counts`), so the commit is the specified one (`Laws.Step.orderJournal_spec`). -/
theorem removedEndOnce {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} {aux : State → Program → State → Prop} {base : Program → State → Prop}
    (kept : MicroStepsKeepEnds hooks) (relative : Laws.Step.StartKeeps hooks hookWrites aux) (facts : Laws.Step.StateFacts)
    (framing : Laws.Step.Framing hooks hookWrites base) (auxBased : ∀ start program s, aux start program s → base program s)
    (entry : ∀ program s, WellFormed program s → (∀ o ∈ s.occurrences, o.id.scope = o.scope) → aux s program s)
    (counts : ∀ start program s, aux start program s → Laws.State.CountersFrom start s)
    (settles : Laws.Step.SettlesFrom hooks WellFormed) (stable : Laws.Step.OfferStable hooks) : RemovedEndOnce hooks := by
  intro program input before after occurrence rest ran member begun gone
  obtain ⟨formed, committed, rested⟩ := rest
  rcases Laws.Step.step_ok ran with ⟨_, _, fresh, _⟩ | ⟨_, transition, runs, ran⟩
  · simp at fresh
  obtain ⟨_, start, moved, rest⟩ := Laws.Step.onRunning_ok ran
  obtain ⟨settled, present, running, rest⟩ := rest
  obtain ⟨clocked, stepped, settling, made⟩ := rest
  obtain rfl := Option.some.inj present
  have entered : WellFormed (Laws.Step.inputCtx hooks program (some before) input).program before := by
    rw [Laws.Step.inputCtx_program]
    exact formed
  have startFormed : WellFormed (Laws.Step.inputCtx hooks program (some before) input).program start := by
    rcases Laws.Step.advanceClock_ok clocked with rfl | ⟨_, rfl⟩
    · exact Laws.State.reset_wellFormed entered committed
    · exact Laws.State.clock_wellFormed (Laws.State.reset_wellFormed entered committed) _
  have startEmpty : Laws.Step.endKeys start = [] := by
    rcases Laws.Step.advanceClock_ok clocked with rfl | ⟨_, rfl⟩ <;> rfl
  have sameInstance : ∀ scope, start.instanceOf scope = before.instanceOf scope := by
    rcases Laws.Step.advanceClock_ok clocked with rfl | ⟨_, rfl⟩ <;> exact Laws.State.instanceOf_congr rfl rfl
  have startMember : occurrence ∈ start.occurrences := by
    rcases Laws.Step.advanceClock_ok clocked with rfl | ⟨_, rfl⟩ <;> exact member
  have first := Laws.Step.reset_inputStart committed rested clocked
  obtain ⟨movedHolds, movedDraft⟩ :=
    kept.1 _ _ _ _ start start moved runs ⟨startFormed, Laws.Step.EndsKept.start startFormed startEmpty⟩
      (Laws.Step.advanceClock_between (Laws.Step.reset_between committed) clocked) first stepped
  rw [settles _ _ _ _ _ _ _ _ runs startFormed (Laws.Step.advanceClock_between (Laws.Step.reset_between committed) clocked)
    first (Laws.Step.reset_unqueued committed clocked)
    (Laws.Step.rested_seeded stable Laws.Step.inputCtx_program (Laws.Step.tagged_of_covers formed.parkedIndexed)
      committed.keyed running rested clocked) stepped] at settling
  obtain ⟨⟨⟨settledFormed, settledKept⟩, _⟩, settledDraft⟩ := Laws.Step.settle_induction
    (fun s => (Laws.Step.EndsInv start none (Laws.Step.inputCtx hooks program (some before) input).program s ∧ Laws.Step.Between s) ∧
      s.draft.ended = [])
    (fun log unit s s' holds closure => kept.2 _ log unit start s s' holds.1.1 holds.1.2 closure)
    (fun s holds => ⟨⟨⟨Laws.State.reports_wellFormed holds.1.1.1 [], Laws.Step.EndsKept.unreport s holds.1.1.2⟩,
      holds.1.2.untabled, holds.1.2.seed, holds.1.2.seeded⟩, holds.2⟩) _ _ _ _ moved settled
    ⟨movedHolds, movedDraft⟩ settling
  have keys : ∀ o ∈ start.occurrences, o.id.scope = o.scope := by
    rcases Laws.Step.advanceClock_ok clocked with rfl | ⟨_, rfl⟩ <;> exact committed.keyed
  have done := Laws.Step.input_carries (relative.contract start) (relative.phases start) facts (relative.pipeline start)
    framing (auxBased start) runs (entry _ _ startFormed keys)
    (Laws.Step.advanceClock_between (Laws.Step.reset_between committed) clocked) first stepped settling
  have unbatched := Laws.Step.settle_unbatched framing.queueUnbatched
    (Laws.Step.microStep_unbatched framing.queueUnbatched stepped) settling
  have compacted := Laws.Step.orderJournal_spec settledFormed (counts _ _ _ done.1) unbatched made
  -- The commit renames only fresh issues; the removed occurrence's key was committed before the input.
  have stays : occurrence.id ∉ occurrenceIds settled.1 := fun inside => by
    obtain ⟨old, oldIn, same⟩ := List.mem_map.mp inside
    obtain ⟨renamed, renamedIn, named⟩ := Laws.Step.compact_occurrenceKey_mem compacted oldIn
    rw [same, Laws.Step.id_fixed committed.issued (formed.issued.occurrences occurrence member)
      (Laws.Step.renameBy_fixes _)] at named
    exact gone (List.mem_map.mpr ⟨renamed, renamedIn, named⟩)
  have key : before.keyOf occurrence ∈ Laws.Step.endKeys settled.1 := by
    have ended := settledKept.removed occurrence startMember begun stays fun _ none => by cases none
    rwa [Laws.State.keyOf_eq, Laws.State.key, ← sameInstance]
  -- The commit renames the end keys (`Laws.Step.compact_frame`); only the removed occurrence's renames onto its key,
  -- which is committed under a resolved name and at or below the start's counter (`Laws.Step.renameKey_onto_committed`).
  have startCount : start.activationCount = before.activationCount := by
    rcases Laws.Step.advanceClock_ok clocked with rfl | ⟨_, rfl⟩ <;> funext slot <;>
      simp only [Laws.State.activationCount_def]
  obtain ⟨n, fixedActivation, resolvedName, below⟩ : ∃ n, (before.keyOf occurrence).activation = .committed n ∧
      (before.keyOf occurrence).processInstanceId.unresolved = false ∧
      n ≤ start.activationCount (Laws.Step.slotOf (before.keyOf occurrence)) := by
    have counted := formed.occurrencesCounted occurrence member
    rw [← Laws.State.keyOf_eq] at counted
    unfold Laws.State.Counted at counted
    split at counted
    · rename_i n activation
      obtain ⟨count, held, named, more⟩ := counted
      obtain ⟨elemented, roled, bound⟩ := more
      have up := Laws.State.le_activationCount held
      rw [named, elemented, roled] at up
      exact ⟨n, activation, named ▸ formed.activations.resolved count held, by
        rw [startCount]; exact Nat.le_trans bound up⟩
    · rw [committed.issued] at counted; simp at counted
  have onto : ∀ k ∈ Laws.Step.endKeys settled.1, renameKey
      (Laws.Step.commitRenaming (Laws.Step.inputCtx hooks program (some before) input).program.options.branchSchedule start settled.2
        (Laws.Step.ordered settled.2 settled.1)) k = before.keyOf occurrence → k = before.keyOf occurrence :=
    fun k inside same => Laws.Step.renameKey_onto_committed (s := Laws.Step.ordered settled.2 settled.1)
      settledFormed.activations rfl
      (fun issue slot inside => Laws.State.NameTabled.grow (s := settled.1) (t := Laws.Step.ordered settled.2 settled.1)
        (fun _ _ found => found) (settledFormed.issued.slots issue slot inside))
      (settledKept.counted k inside) fixedActivation resolvedName below same
  have fixed : renameKey
      (Laws.Step.commitRenaming (Laws.Step.inputCtx hooks program (some before) input).program.options.branchSchedule start settled.2
        (Laws.Step.ordered settled.2 settled.1)) (before.keyOf occurrence) = before.keyOf occurrence := by
    rw [Laws.State.renameKey_eq, Laws.State.rename_resolved _ resolvedName, fixedActivation]
    simp only [Laws.Step.commitRenaming, Laws.Step.renameBy_committed]
    rw [← fixedActivation]
  have keys : (((Laws.Step.ordered settled.2 settled.1).journal.flatMap (·.ended)).map (·.1)).Perm
      (Laws.Step.endKeys settled.1) := by
    simp only [Laws.Step.endKeys, show settled.1.draft.ended = [] from settledDraft, List.append_nil]
    exact ((Laws.Step.byRun_perm _ _).flatMap_right _).map _
  have nodup := keys.nodup_iff.mpr settledKept.nodup
  refine once_of_count ?_
  rw [(Laws.Step.compact_frame compacted).2.2.2.2]
  have shape : ∀ (r : OccurrenceKey → OccurrenceKey) (journal : List Transition),
      (journal.flatMap fun transition => transition.ended.map fun (key, terminal) => (r key, terminal)).map (·.1) =
        ((journal.flatMap (·.ended)).map (·.1)).map r := fun r journal => by
    simp only [List.map_flatMap, List.map_map, Function.comp_def]
  rw [shape, List.count, List.countP_map, ← nodup.count.trans (ite_eq_left_iff.mpr fun absent => absurd (keys.mem_iff.mpr key) absent)]
  refine List.countP_congr fun k inside => ?_
  simp only [Function.comp_apply, beq_iff_eq]
  exact ⟨onto k (keys.mem_iff.mp inside), fun same => same ▸ fixed⟩

end Kernel.Proofs.Cancellation
