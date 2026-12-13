module

public import Kernel.Proofs.Frame.Derived
public import Kernel.Laws.State.InstanceAfterJob

/-! # Proofs: an instance's `asyncAfter` anchor finds its instance awaiting (R-04)

`Hooks.instanceCompleted` fails as `instance-anchor-not-awaiting` when a job's anchor continuing into a body completes
and the body's record keeps no writes for the anchor's instance. The hook runs only after `Step.complete` has started
the anchor, closed its items, run the other features' pipeline phases and removed its record (`Laws.Step.Continues`), so
whether the instance awaits is read off a state the anchor no longer stands in. Each of those phases writes within its
part write set (`Laws.State.Writes`, the hooks' `PipelineWrites`), and the anchor owns no scope occurrence, having never
begun (`Laws.State.ownedBy_unbegun`), so the state the hook reads agrees with the one the completion started from on
every part outside them (`continues_keptOutside`). Where the hooks write no Multi-Instance slot, Multi-Instance's
anchors invariant `AnchorsAwait` of the starting state gives the awaited writes (`continues_awaited`); the registry
discharges that premise (`Proofs.MultiInstance.registered_anchor_counts`). `AnchorsAwait` is kept beside `WellFormed`
by the state operations that write what it reads (`anchorsAwait_frame`). It reads the slot, not `Feature.MultiInstance`,
so this module lies in no feature's rebuild cone (guard 15). Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Proofs.MultiInstance

open Kernel Kernel.Step
open Kernel.Laws.State (WellFormed Part KeptOutside Within StrictlyWithin scopeIds)

/-- The instance an anchor `o` continuing into `body` stands for awaits its job: the body's run stands, its slot is
active in `o`'s scope occurrence, and it keeps the instance's writes (`MultiInstanceRun.awaiting`). -/
def Awaits (s : State) (o : Occurrence) (body : OccurrenceId) : Prop :=
  ∃ run ∈ s.slots.multiInstances, run.occurrence = body ∧ ∃ index, run.activeIndex o.scope = some index ∧
    (run.awaiting[index]?).isSome

/-- **Multi-Instance's anchors invariant**: every `asyncAfter` job anchor of an instance (R-04), a job-role occurrence
continuing into a body, has not begun, and its instance awaits it. -/
def AnchorsAwait (s : State) : Prop :=
  ∀ o ∈ s.occurrences, o.role = .job → ∀ body, o.continuation = .multiInstance body → o.begun = false ∧ Awaits s o body

theorem Awaits.congr {s t : State} (same : t.slots.multiInstances = s.slots.multiInstances) {o : Occurrence}
    {body : OccurrenceId} (awaits : Awaits s o body) : Awaits t o body := by
  rw [Awaits, same]; exact awaits

/-! ## What the completion hands an anchor's continuation -/

/-- The parts a completion that reached its continuation may have written: the reservation's start, its items'
closing, the pipeline's hooks' writes (`PipelineWrites`) and the record's removal. -/
def continueWrites (hookWrites : Laws.Step.PipelineWrites) : List Part :=
  Laws.State.Writes.startReserved ++ Laws.State.Writes.closeOwnItems ++ hookWrites.parts ++
    Laws.State.Writes.withoutRecord

/-- A completion that reached its continuation, from a well-formed state, of an occurrence that may complete there
(`Laws.State.Completable`) and owns no scope occurrence, hands the continuation a state that agrees with the one it
started from on every part outside `continueWrites`: each phase writes within its own set, and removing a record that
owns nothing leaves no scope occurrence, so clears nothing (`Laws.State.removeOccurrence_keptOutside`). -/
theorem continues_keptOutside {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites}
    (contract : Laws.Step.HookContract hooks hookWrites WellFormed) (pipeline : Laws.Step.PipelinePhases WellFormed)
    (facts : Laws.Step.StateFacts) {ctx : Ctx} {id : OccurrenceId} {leave : Leave} {writes : List (String × Value)}
    {rule : WriteRule} {state : State} {occurrence : Occurrence} {sourceType : String} {left written retained : State}
    {selected : Leave} {mid : State} (formed : WellFormed ctx.program state)
    (completable : Laws.State.Completable state occurrence) (unowning : state.ownedBy id = [])
    (reaches : Laws.Step.Continues hooks ctx id leave writes rule state occurrence sourceType left written retained
      selected mid) :
    KeptOutside (continueWrites hookWrites) state mid := by
  obtain ⟨member, named⟩ := facts.found _ _ _ reaches.found
  obtain ⟨begunMember, begunFlag, _, reservation⟩ := facts.startReserved state occurrence sourceType member
  obtain ⟨begunScope, reservedScopes, _⟩ := reservation
  have closedHolds := pipeline.startReserved _ state occurrence sourceType formed member completable
  rw [named] at closedHolds
  obtain ⟨closedFrame, _⟩ := facts.closeOwnItems (state.startReserved occurrence sourceType).1 id
    (Laws.State.startReserved_openItems state occurrence sourceType ▸ formed.distinct.items)
  have inClosed := closedFrame.begun _ begunMember begunFlag
  obtain ⟨leftHolds, leftFrame, _⟩ := contract.leave _ _ _ _ closedHolds inClosed reaches.departs
  have stands : Laws.Step.ScopeStands left (state.startReserved occurrence sourceType).2.scope := by
    obtain ⟨entry, inside, same⟩ := List.mem_map.mp (formed.owned.occurrenceScopes _ member)
    refine ⟨entry, ?_, same.trans begunScope.symm⟩
    rw [leftFrame.scopes, closedFrame.scopes, reservedScopes]
    exact inside
  obtain ⟨writtenHolds, writtenFrame⟩ := contract.writeOutputs _ _ _ _ _ _ leftHolds stands reaches.wrote
  have inWritten := writtenFrame.begun _ (leftFrame.begun _ inClosed begunFlag) begunFlag
  obtain ⟨retainedHolds, retainedFrame⟩ := contract.completed _ _ _ _ writtenHolds inWritten reaches.retains
  have toRetained : KeptOutside (Laws.State.Writes.startReserved ++ Laws.State.Writes.closeOwnItems ++ hookWrites.parts)
      state retained :=
    ((((Laws.State.startReserved_keptOutside state occurrence sourceType).trans closedFrame.within).trans
      leftFrame.within).trans writtenFrame.within).trans retainedFrame.within |>.mono fun p inside => by
        simp only [List.mem_append] at inside ⊢
        rcases inside with (((inside | inside) | inside) | inside) | inside
        · exact .inl (.inl inside)
        · exact .inl (.inr inside)
        all_goals exact .inr inside
  have scopes : retained.scopes = state.scopes := Laws.State.scopes_congr (toRetained .scopeMap fun inside => by
    simp only [List.mem_append] at inside
    rcases inside with (inside | inside) | inside
    · exact absurd inside (by decide +kernel)
    · exact absurd inside (by decide +kernel)
    · exact hookWrites.scopes inside)
  have owned : retained.ownedBy id = [] := by
    rw [Laws.State.ownedBy_eq retainedHolds.owners, scopes, ← Laws.State.ownedBy_eq formed.owners]
    exact unowning
  rw [reaches.removed]
  exact (toRetained.trans (Laws.State.removeOccurrence_keptOutside retained id owned)).mono fun _ inside => by
    simp only [continueWrites, List.mem_append] at inside ⊢
    exact inside

/-- An anchor of `AnchorsAwait` may complete: no queued begin names a job's anchor (`Laws.State.Startable`), and it is
no staged instance, whose role is the element's (`Laws.State.StagedInstance`). -/
theorem anchor_completable {program : Program} {s : State} (formed : WellFormed program s) {o : Occurrence}
    (member : o ∈ s.occurrences) (job : o.role = .job) : Laws.State.Completable s o := by
  refine ⟨fun request queued named => ?_, fun staged => ?_⟩
  · have startable := ((formed.claimed.named request queued).2 o.id named).1
    exact (startable.2 o member (Eq.refl _)).2.2.2 job
  · exact Laws.State.element_ne_job (staged.2.1.symm.trans job)

/-- **Where the hooks write no Multi-Instance slot, an anchor's continuation finds its instance awaiting**: a
completion of an `asyncAfter` anchor (R-04) that reached its continuation, from a well-formed state keeping
`AnchorsAwait`, hands the continuation a state in which the anchor's instance awaits it. -/
theorem continues_awaited {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites}
    (contract : Laws.Step.HookContract hooks hookWrites WellFormed) (pipeline : Laws.Step.PipelinePhases WellFormed)
    (facts : Laws.Step.StateFacts) (unwritten : Part.multiInstanceMap ∉ hookWrites.parts) {ctx : Ctx}
    {id : OccurrenceId} {leave : Leave} {writes : List (String × Value)} {rule : WriteRule} {state : State}
    {o : Occurrence} {sourceType : String} {left written retained : State} {selected : Leave} {mid : State}
    {body : OccurrenceId} (formed : WellFormed ctx.program state) (awaits : AnchorsAwait state)
    (reaches : Laws.Step.Continues hooks ctx id leave writes rule state o sourceType left written retained selected mid)
    (job : o.role = .job) (into : o.continuation = .multiInstance body) : Awaits mid o body := by
  obtain ⟨member, named⟩ := Laws.State.occurrence?_some reaches.found
  obtain ⟨unbegun, awaited⟩ := awaits o member job body into
  have unowning : state.ownedBy id = [] := by
    rw [← named]; exact Laws.State.ownedBy_unbegun formed member unbegun
  have kept := continues_keptOutside contract pipeline facts formed (anchor_completable formed member job) unowning
    reaches
  have slot : mid.slots.multiInstanceMap = state.slots.multiInstanceMap := kept .multiInstanceMap fun inside => by
    simp only [continueWrites, List.mem_append] at inside
    rcases inside with ((inside | inside) | inside) | inside
    · exact absurd inside (by decide +kernel)
    · exact absurd inside (by decide +kernel)
    · exact unwritten inside
    · exact absurd inside (by decide +kernel)
  exact awaited.congr (by rw [Laws.State.multiInstances_eq, Laws.State.multiInstances_eq, slot])

/-! ## Carrying `AnchorsAwait` beside `WellFormed`

`AnchorsAwait` reads the occurrences and the Multi-Instance slot, so its frame record is derived
(`Proofs.Frame.FrameAlongside.derive`) but where an operation writes either: a reservation adds an occurrence of the
element role, which anchors nothing, a disarming only drops occurrences, and leaving or clearing a scope occurrence drops
a run only with its instances' scope occurrences, below the run's (Multi-Instance's nesting: `Laws.State.Coherent.under`,
`Laws.State.Placed`), so an anchor whose run goes goes too. -/

open Kernel.Proofs.Frame (Clause Transfers FrameAlongside)

/-- What `AnchorsAwait` reads: the occurrences and the Multi-Instance slot. -/
def anchorsReads : List Clause := [.occurrences, .multiInstances]

theorem anchorsAwait_transfers : Transfers anchorsReads AnchorsAwait :=
  fun s t agree held o member job body into => by
    have occurrences : t.occurrences = s.occurrences := agree .occurrences (by decide +kernel)
    have slot : t.slots.multiInstances = s.slots.multiInstances := agree .multiInstances (by decide +kernel)
    obtain ⟨unbegun, awaited⟩ := held o (occurrences ▸ member) job body into
    exact ⟨unbegun, awaited.congr slot⟩

/-- **Multi-Instance's nesting**: an instance's scope occurrence active in a run has the run's body scope occurrence
as its parent, so a scope occurrence the run's lies within holds the instance's strictly. -/
theorem active_nested {program : Program} {s : State} (formed : WellFormed program s) {o : Occurrence}
    (member : o ∈ s.occurrences) {run : MultiInstanceRun} (inRuns : run ∈ s.slots.multiInstances) {index : Nat}
    (indexed : run.activeIndex o.scope = some index) {outer : ScopeOccurrenceId} (within : Within s run.scope outer) :
    StrictlyWithin s o.scope outer := by
  have slot := (formed.settled.coherent run inRuns).slot_of indexed
  obtain ⟨entry, inside, named⟩ := List.mem_map.mp (formed.owned.occurrenceScopes _ member)
  have link := ((formed.settled.placed run inRuns o.scope (List.mem_of_getElem? slot)).2 entry inside named).1
  refine ⟨named ▸ .parent entry run.scope outer inside link within, fun same => ?_⟩
  exact Laws.State.parent_not_within formed inside link (named ▸ same ▸ within)

/-- A clearing of `scope` that keeps the anchor `o` keeps the run its instance is active in: a run within `scope` would
hold `o` strictly within it (`active_nested`), which the clearing removes, `keep` holding none strictly within. -/
theorem active_cleared {program : Program} {le : Issue → Issue → Bool} {s : State} (formed : WellFormed program s)
    {scope : ScopeOccurrenceId} (present : scope ∈ scopeIds s) {keep : List OccurrenceId}
    (kept : ∀ o ∈ s.occurrences, o.id ∈ keep → ¬ StrictlyWithin s o.scope scope) {o : Occurrence}
    (stays : o ∈ s.occurrences ∧ (¬ Within s o.scope scope ∨ o.id ∈ keep)) {run : MultiInstanceRun}
    (inRuns : run ∈ s.slots.multiInstances) {index : Nat} (indexed : run.activeIndex o.scope = some index) :
    run ∈ (s.clearInside le scope keep).slots.multiInstances := by
  rw [(Laws.State.clearInside_cleared (le := le) formed present keep).bodies]
  refine List.mem_filter.mpr ⟨inRuns, ?_⟩
  cases inside : (s.inside scope).contains run.scope
  · exact Eq.refl _
  · have strictly := active_nested formed stays.1 inRuns indexed
      ((Laws.State.inside_iff formed present run.scope).mp (List.contains_iff_mem.mp inside))
    rcases stays.2 with outside | listed
    · exact absurd strictly.1 outside
    · exact absurd strictly (kept o stays.1 listed)

/-- A clearing of `scope` keeps the instance awaiting an anchor it keeps (`active_cleared`). -/
theorem Awaits.cleared {program : Program} {le : Issue → Issue → Bool} {s : State} (formed : WellFormed program s)
    {scope : ScopeOccurrenceId} (present : scope ∈ scopeIds s) {keep : List OccurrenceId}
    (kept : ∀ o ∈ s.occurrences, o.id ∈ keep → ¬ StrictlyWithin s o.scope scope) {o : Occurrence}
    (stays : o ∈ s.occurrences ∧ (¬ Within s o.scope scope ∨ o.id ∈ keep)) {body : OccurrenceId}
    (awaits : Awaits s o body) : Awaits (s.clearInside le scope keep) o body := by
  obtain ⟨run, inRuns, owns, rest⟩ := awaits
  obtain ⟨index, indexed, awaited⟩ := rest
  exact ⟨run, active_cleared formed present kept stays inRuns indexed, owns, index, indexed, awaited⟩

theorem anchorsAwait_frame (program : Program) : FrameAlongside program AnchorsAwait :=
  .derive anchorsReads anchorsAwait_transfers
    (reserve := .given fun s element scope _ _ _ _ held o member job body into => by
      have reserves := Laws.State.reserve_reserves s element scope
      rcases reserves.mem_occurrences member with old | new
      · obtain ⟨unbegun, awaited⟩ := held o old job body into
        exact ⟨unbegun, awaited.congr (by rw [reserves.slots])⟩
      · rw [new, reserves.role] at job
        exact absurd job Laws.State.element_ne_job)
    (disarm := .given fun s host _ held o member job body into => by
      obtain ⟨unbegun, awaited⟩ := held o ((Laws.State.disarm_occurrences s host).subset member) job body into
      exact ⟨unbegun, awaited.congr (by rw [Laws.State.disarm_def])⟩)
    (leaveScope := .given fun le s scope formed present _ held o member job body into => by
      have stays := ((Laws.State.leaveScope_left (le := le) formed present).occurrences o).mp member
      obtain ⟨unbegun, awaited⟩ := held o stays.1 job body into
      refine ⟨unbegun, (awaited.cleared (le := le) formed present (keep := []) (fun _ _ listed => by cases listed)
        ⟨stays.1, .inl stays.2⟩).congr ?_⟩
      rw [Laws.State.multiInstances_eq, Laws.State.multiInstances_eq, (Laws.State.leaveScope_eq (le := le) s scope).1])
    (clearInside := .given fun le s scope keep formed present kept held o member job body into => by
      have stays := ((Laws.State.clearInside_cleared (le := le) formed present keep).occurrences o).mp member
      obtain ⟨unbegun, awaited⟩ := held o stays.1 job body into
      exact ⟨unbegun, awaited.cleared formed present kept stays⟩)

end Kernel.Proofs.MultiInstance
