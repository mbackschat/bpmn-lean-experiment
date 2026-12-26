module

public import Kernel.Laws.Step.Listens
public import Kernel.Proofs.Frame.Derived
public import Kernel.Laws.State.InstanceAfterJob
public import Kernel.Laws.Step.Covers

/-! # Proofs: an instance's `asyncAfter` anchor finds its instance awaiting (R-04)

`Hooks.instanceCompleted` fails as `instance-anchor-not-awaiting` when a job's anchor continuing into a body completes
and the body's record keeps no writes for the anchor's instance. The hook runs only after `Step.complete` has started
the anchor, closed its items, run the other features' pipeline phases and removed its record (`Laws.Step.Continues`), so
whether the instance awaits is read off a state the anchor no longer stands in. Each of those phases writes within its
part write set (`Laws.State.Writes`, the hooks' `PipelineWrites`), so where the hooks write no Multi-Instance slot the
state the anchor's removal starts from keeps the slot of the completion's (`continues_retained`), and removing the
anchor keeps the run its instance is active in, whatever scope occurrences the anchor owns: they lie below its own
(`Awaits.removed`). Multi-Instance's anchors invariant `AnchorsAwait` of the starting state so gives the awaited
writes (`continues_awaited`). `AnchorsAwait` holds of every state a step passes through, the anchor's own pipeline
included, so it needs no weaker form there: the state operations keep it by their frames (`anchorsAwait_frame`), a
reservation adds an anchor only with its instance awaiting it (`InstanceReserved.awaits`), `Step`'s phases
and the pipeline's keep it (`anchorsAwait_closureAlongside`, `anchorsAwait_pipelinePhases`), and the commit renames an
anchor and its run alike (`anchorsAwait_runOrder`); the Multi-Instance hooks' records are
`Proofs.MultiInstance.anchorsAwait_ops`, and `Proofs.MultiInstance.registered_anchorsAwait` composes the lane. It reads
the slot, not `Feature.MultiInstance`, so this module lies in no feature's rebuild cone (guard 15). Nothing executable
imports this module.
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

/-- **Multi-Instance's anchors invariant**: the instance of every `asyncAfter` job anchor (R-04), a job-role occurrence
continuing into a body, awaits it. It holds of every state a step passes through, the anchor's own completion pipeline
included: the pipeline starts the anchor where it stands and removes it before its continuation reads the slot. -/
def AnchorsAwait (s : State) : Prop :=
  ∀ o ∈ s.occurrences, o.role = .job → ∀ body, o.continuation = .multiInstance body → Awaits s o body

theorem Awaits.congr {s t : State} (same : t.slots.multiInstances = s.slots.multiInstances) {o : Occurrence}
    {body : OccurrenceId} (awaits : Awaits s o body) : Awaits t o body := by
  rw [Awaits, same]; exact awaits

/-! ## Multi-Instance's nesting -/

/-- **Multi-Instance's nesting**: an instance's scope occurrence `x` active in a run has the run's body scope occurrence
as its parent, so a scope occurrence the run's lies within holds `x` strictly. -/
theorem active_nested {program : Program} {s : State} (formed : WellFormed program s) {x : ScopeOccurrenceId}
    (standing : x ∈ scopeIds s) {run : MultiInstanceRun} (inRuns : run ∈ s.slots.multiInstances) {index : Nat}
    (indexed : run.activeIndex x = some index) {outer : ScopeOccurrenceId} (within : Within s run.scope outer) :
    StrictlyWithin s x outer := by
  have slot := (formed.settled.coherent run inRuns).slot_of indexed
  obtain ⟨entry, inside, named⟩ := List.mem_map.mp standing
  have link := ((formed.settled.placed run inRuns x (List.mem_of_getElem? slot)).2 entry inside named).1
  refine ⟨named ▸ .parent entry run.scope outer inside link within, fun same => ?_⟩
  exact Laws.State.parent_not_within formed inside link (named ▸ same ▸ within)

/-- A clearing of `scope` that leaves the standing scope occurrence `x` outside it keeps a run active in `x`: a run
within `scope` would hold `x` strictly within it (`active_nested`). -/
theorem active_cleared {program : Program} {le : Issue → Issue → Bool} {s : State} (formed : WellFormed program s)
    {scope : ScopeOccurrenceId} (present : scope ∈ scopeIds s) (keep : List OccurrenceId) {x : ScopeOccurrenceId}
    (standing : x ∈ scopeIds s) (outside : ¬ StrictlyWithin s x scope) {run : MultiInstanceRun}
    (inRuns : run ∈ s.slots.multiInstances) {index : Nat} (indexed : run.activeIndex x = some index) :
    run ∈ (s.clearInside le scope keep).slots.multiInstances := by
  rw [(Laws.State.clearInside_cleared (le := le) formed present keep).bodies]
  refine List.mem_filter.mpr ⟨inRuns, ?_⟩
  cases inside : (s.inside scope).contains run.scope
  · exact Eq.refl _
  · exact absurd (active_nested formed standing inRuns indexed
      ((Laws.State.inside_iff formed present run.scope).mp (List.contains_iff_mem.mp inside))) outside

/-- A clearing of `scope` keeps the instance awaiting an anchor whose scope occurrence it leaves standing
(`active_cleared`). -/
theorem Awaits.cleared {program : Program} {le : Issue → Issue → Bool} {s : State} (formed : WellFormed program s)
    {scope : ScopeOccurrenceId} (present : scope ∈ scopeIds s) (keep : List OccurrenceId) {o : Occurrence}
    (standing : o.scope ∈ scopeIds s) (outside : ¬ StrictlyWithin s o.scope scope) {body : OccurrenceId}
    (awaits : Awaits s o body) : Awaits (s.clearInside le scope keep) o body := by
  obtain ⟨run, inRuns, owns, rest⟩ := awaits
  obtain ⟨index, indexed, awaited⟩ := rest
  exact ⟨run, active_cleared formed present keep standing outside inRuns indexed, owns, index, indexed, awaited⟩

/-- Leaving `scope` keeps the instance awaiting an anchor whose scope occurrence lies outside it. -/
theorem Awaits.left {program : Program} {le : Issue → Issue → Bool} {s : State} (formed : WellFormed program s)
    {scope : ScopeOccurrenceId} (present : scope ∈ scopeIds s) {o : Occurrence} (standing : o.scope ∈ scopeIds s)
    (outside : ¬ Within s o.scope scope) {body : OccurrenceId} (awaits : Awaits s o body) :
    Awaits (s.leaveScope le scope) o body :=
  (awaits.cleared (le := le) formed present [] standing fun strictly => outside strictly.1).congr (by
    rw [Laws.State.multiInstances_eq, Laws.State.multiInstances_eq, (Laws.State.leaveScope_eq (le := le) s scope).1])

/-- **Removing an occurrence keeps its instance awaiting it**: the scope occurrences it owns are children of its own
(`Laws.State.OwnedBelow`), so leaving them leaves its scope occurrence and the run its instance is active in
standing, and dropping its record moves no slot. `o.scope` keys `o` (`Laws.State.Owned.occurrenceKeys`), so whatever
record stands under `o.id` stands in it. -/
theorem Awaits.removed {program : Program} {le : Issue → Issue → Bool} {s : State} (formed : WellFormed program s)
    {o : Occurrence} (keyed : o.id.scope = o.scope) (standing : o.scope ∈ scopeIds s) {body : OccurrenceId}
    (awaits : Awaits s o body) : Awaits (s.removeOccurrence le o.id) o body :=
  (Laws.State.removeOccurrence_kept (P := fun t => o.scope ∈ scopeIds t ∧ Awaits t o body) (le := le) formed
    (fun t entry formedT inside owns held => by
      obtain ⟨owner, present, ownerId, _⟩ := formedT.owned.scopeOwners entry inside o.id owns
      have link : entry.parent = some o.scope := by
        rw [formedT.ownedBelow entry inside owner present (ownerId ▸ owns), ← formedT.owned.occurrenceKeys owner present,
          ownerId, keyed]
      have outside := Laws.State.parent_not_within formedT inside link
      have entered : entry.id ∈ scopeIds t := List.mem_map_of_mem inside
      obtain ⟨kept, keptIn, keptNamed⟩ := List.mem_map.mp held.1
      refine ⟨List.mem_map.mpr ⟨kept, ((Laws.State.leaveScope_left (le := le) formedT entered).scopes kept).mpr
        ⟨keptIn, keptNamed ▸ outside⟩, keptNamed⟩, held.2.left formedT entered held.1 outside⟩)
    (fun _ _ aligned held => by
      obtain ⟨_, _, same⟩ := aligned
      subst same
      exact held)
    (fun t _ _ held => by rw [Laws.State.withoutRecord_eq]; exact held) ⟨standing, awaits⟩).2

/-! ## What the completion hands an anchor's continuation -/

/-- A completion that reached its continuation, from a well-formed state, of an occurrence that may complete there
(`Laws.State.Completable`), runs its pipeline's hooks to a well-formed state that agrees with the one it started from on
every part outside the reservation's start, its items' closing and the hooks' writes (`PipelineWrites`). It takes the
start phase's `WellFormed` fact (`started`) rather than `PipelinePhases`, whose start phase also takes the completion's
origin (`CompletionFrom`), which a continuation does not carry. -/
theorem continues_retained {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites}
    (contract : Laws.Step.HookContract hooks hookWrites WellFormed) (phases : Laws.Step.BodyPhases WellFormed)
    (started : ∀ program state occurrence sourceType, WellFormed program state → occurrence ∈ state.occurrences →
      Laws.State.Completable state occurrence →
      WellFormed program ((state.startReserved occurrence sourceType).1.closeOwnItems occurrence.id))
    (facts : Laws.Step.StateFacts) {ctx : Ctx} {id : OccurrenceId} {leave : Leave} {outputs : Outputs} {writes : List (String × Value)}
    {rule : WriteRule} {state : State} {occurrence : Occurrence} {sourceType : String} {left offered written retained : State}
    {selected : Leave} {mid : State} (formed : WellFormed ctx.program state)
    (completable : Laws.State.Completable state occurrence)
    (reaches : Laws.Step.Continues hooks ctx id leave outputs writes rule state occurrence sourceType left offered written retained
      selected mid) :
    WellFormed ctx.program retained ∧ retained.scopes = state.scopes ∧
      (Part.multiInstanceMap ∉ hookWrites.parts → retained.slots.multiInstanceMap = state.slots.multiInstanceMap) := by
  obtain ⟨member, named⟩ := facts.found _ _ _ reaches.found
  obtain ⟨begunMember, begunFlag, _, reservation⟩ := facts.startReserved state occurrence sourceType member
  obtain ⟨begunScope, reservedScopes, _⟩ := reservation
  have closedHolds := started _ state occurrence sourceType formed member completable
  rw [named] at closedHolds
  obtain ⟨closedFrame, _⟩ := facts.closeOwnItems (state.startReserved occurrence sourceType).1 id
    (Laws.State.startReserved_openItems state occurrence sourceType ▸ formed.distinct.items)
  have inClosed := closedFrame.begun _ begunMember begunFlag
  obtain ⟨leftHolds, leftFrame, _⟩ := contract.leave _ _ _ _ closedHolds inClosed reaches.departs
  have inLeft := leftFrame.begun _ inClosed begunFlag
  obtain ⟨offeredHolds, offeredFrame, _⟩ :=
    Laws.Step.listensThrough_keeps contract phases.offered leftHolds inLeft begunFlag reaches.listens
  have stands : Laws.Step.ScopeStands offered (state.startReserved occurrence sourceType).2.scope := by
    obtain ⟨entry, inside, same⟩ := List.mem_map.mp (formed.owned.occurrenceScopes _ member)
    refine ⟨entry, ?_, same.trans begunScope.symm⟩
    rw [offeredFrame.scopes, leftFrame.scopes, closedFrame.scopes, reservedScopes]
    exact inside
  obtain ⟨writtenHolds, writtenFrame⟩ := contract.writeOutputs _ _ _ _ _ _ offeredHolds stands reaches.wrote
  have inWritten := writtenFrame.begun _ (offeredFrame.occurrences _ inLeft) begunFlag
  obtain ⟨retainedHolds, retainedFrame⟩ := contract.completed _ _ _ _ writtenHolds inWritten reaches.retains
  have before := (Laws.State.startReserved_keptOutside state occurrence sourceType).trans closedFrame.within
  refine ⟨retainedHolds, ?_, fun unwritten => ?_⟩
  · rw [retainedFrame.scopes, writtenFrame.scopes, offeredFrame.scopes, leftFrame.scopes, closedFrame.scopes, reservedScopes]
  · have first : _ = state.slots.multiInstanceMap := before .multiInstanceMap (by decide +kernel)
    have left_ : left.slots.multiInstanceMap = _ := leftFrame.within .multiInstanceMap unwritten
    have written_ : written.slots.multiInstanceMap = offered.slots.multiInstanceMap := writtenFrame.within .multiInstanceMap unwritten
    have retained_ : retained.slots.multiInstanceMap = written.slots.multiInstanceMap := retainedFrame.within .multiInstanceMap unwritten
    rw [retained_, written_, offeredFrame.slots, left_, first]

/-- An anchor may complete: no queued begin names a job's anchor (`Laws.State.Startable`), and it is no staged
instance, whose role is the element's (`Laws.State.StagedInstance`). -/
theorem anchor_completable {program : Program} {s : State} (formed : WellFormed program s) {o : Occurrence}
    (member : o ∈ s.occurrences) (job : o.role = .job) : Laws.State.Completable s o := by
  refine ⟨fun request queued named => ?_, fun staged => ?_⟩
  · have startable := ((formed.claimed.named request queued).2 o.id named).1
    exact Laws.State.ActivationRole.ne_job_of_isFlowNode (startable.2 o member (Eq.refl _)).2.2.2 job
  · exact Laws.State.element_ne_job (staged.2.1.symm.trans job)

/-- **Where the hooks write no Multi-Instance slot, an anchor's continuation finds its instance awaiting**: a
completion of an `asyncAfter` anchor (R-04) that reached its continuation, from a well-formed state keeping
`AnchorsAwait`, hands the continuation a state in which the anchor's instance awaits it: the hooks leave the slot and
the scope occurrences as they were (`continues_retained`), and removing the anchor keeps the instance awaiting
(`Awaits.removed`). -/
theorem continues_awaited {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites}
    (contract : Laws.Step.HookContract hooks hookWrites WellFormed) (phases : Laws.Step.BodyPhases WellFormed)
    (started : ∀ program state occurrence sourceType, WellFormed program state → occurrence ∈ state.occurrences →
      Laws.State.Completable state occurrence →
      WellFormed program ((state.startReserved occurrence sourceType).1.closeOwnItems occurrence.id))
    (facts : Laws.Step.StateFacts) (unwritten : Part.multiInstanceMap ∉ hookWrites.parts) {ctx : Ctx}
    {id : OccurrenceId} {leave : Leave} {outputs : Outputs} {writes : List (String × Value)} {rule : WriteRule} {state : State}
    {o : Occurrence} {sourceType : String} {left offered written retained : State} {selected : Leave} {mid : State}
    {body : OccurrenceId} (formed : WellFormed ctx.program state) (awaits : AnchorsAwait state)
    (reaches : Laws.Step.Continues hooks ctx id leave outputs writes rule state o sourceType left offered written retained selected mid)
    (job : o.role = .job) (into : o.continuation = .multiInstance body) : Awaits mid o body := by
  obtain ⟨member, named⟩ := Laws.State.occurrence?_some reaches.found
  obtain ⟨retainedHolds, scopes, slots⟩ := continues_retained contract phases started facts formed (anchor_completable formed member job)
    reaches
  have slot := slots unwritten
  have standing : o.scope ∈ scopeIds retained := by
    rw [scopeIds, scopes]; exact formed.owned.occurrenceScopes o member
  rw [reaches.removed, ← named]
  exact Awaits.removed retainedHolds (formed.owned.occurrenceKeys o member) standing
    ((awaits o member job body into).congr (by rw [Laws.State.multiInstances_eq, Laws.State.multiInstances_eq, slot]))

/-! ## Carrying `AnchorsAwait` beside `WellFormed`

`AnchorsAwait` reads the occurrences and the Multi-Instance slot, so its frame record is derived
(`Proofs.Frame.FrameAlongside.derive`) but where an operation writes either: a reservation adds an occurrence of the
element role, which anchors nothing, a disarming only drops occurrences, and leaving or clearing a scope occurrence drops
a run only with its instances' scope occurrences, below the run's (Multi-Instance's nesting: `Laws.State.Coherent.under`,
`Laws.State.Placed`), so an anchor whose run goes goes too. -/

open Kernel.Proofs.Frame (Clause Transfers FrameAlongside OccursAlongside StoresAlongside ClosureAlongside)

/-- What `AnchorsAwait` reads: the occurrences and the Multi-Instance slot. -/
def anchorsReads : List Clause := [.occurrences, .multiInstances]

/-- A change that keeps the occurrences and the Multi-Instance slot keeps `AnchorsAwait`. -/
theorem AnchorsAwait.same {s t : State} (held : AnchorsAwait s) (occurrences : t.occurrences = s.occurrences)
    (slots : t.slots.multiInstances = s.slots.multiInstances) : AnchorsAwait t :=
  fun o member job body into => (held o (occurrences ▸ member) job body into).congr slots

/-- A reservation keeps `AnchorsAwait` where, if it is a job's anchor continuing into a body, the instance active in
its scope occurrence awaits it. -/
theorem AnchorsAwait.reserve {s : State} (held : AnchorsAwait s) (element : ElementId) (scope : ScopeOccurrenceId)
    {role : ActivationRole} {continuation : Continuation} {released : Option FlowSource}
    (awaits : role = .job → ∀ body, continuation = .multiInstance body → Laws.MultiInstance.SlotAwaits s scope body) :
    AnchorsAwait (s.reserve element scope role continuation released).1 := fun o member job body into => by
  have reserves := Laws.State.reserve_reserves s element scope role continuation released
  rcases reserves.mem_occurrences member with old | new
  · exact (held o old job body into).congr (by rw [reserves.slots])
  · subst new
    obtain ⟨run, inRuns, owns, rest⟩ :=
      awaits (reserves.role ▸ job) body (reserves.continued ▸ into)
    obtain ⟨index, indexed, awaited⟩ := rest
    exact ⟨run, by rw [reserves.slots]; exact inRuns, owns, index, by rw [reserves.placed]; exact indexed, awaited⟩

theorem anchorsAwait_transfers : Transfers anchorsReads AnchorsAwait :=
  fun s t agree held o member job body into => by
    have occurrences : t.occurrences = s.occurrences := agree .occurrences (by decide +kernel)
    have slot : t.slots.multiInstances = s.slots.multiInstances := agree .multiInstances (by decide +kernel)
    exact (held o (occurrences ▸ member) job body into).congr slot

theorem anchorsAwait_frame (program : Program) : FrameAlongside program AnchorsAwait :=
  .derive anchorsReads anchorsAwait_transfers
    (reserve := .given fun _ element scope _ _ _ _ held =>
      held.reserve element scope fun job => absurd job Laws.State.element_ne_job)
    (disarm := .given fun s host _ held o member job body into =>
      (held o ((Laws.State.disarm_occurrences s host).subset member) job body into).congr (by rw [Laws.State.disarm_def]))
    (leaveScope := .given fun le s scope formed present _ held o member job body into => by
      have stays := ((Laws.State.leaveScope_left (le := le) formed present).occurrences o).mp member
      exact (held o stays.1 job body into).left formed present (formed.owned.occurrenceScopes o stays.1) stays.2)
    (clearInside := .given fun le s scope keep formed present kept held o member job body into => by
      have stays := ((Laws.State.clearInside_cleared (le := le) formed present keep).occurrences o).mp member
      exact (held o stays.1 job body into).cleared formed present keep (formed.owned.occurrenceScopes o stays.1)
        fun strictly => stays.2.elim (fun outside => outside strictly.1) fun listed => kept o stays.1 listed strictly)

/-- A reservation adds an anchor only as an instance's `asyncAfter` anchor whose instance awaits it
(`InstanceReserved.awaits`); a queued occurrence, compensation or raise and a Call's entry move neither the
occurrences nor the slot. -/
theorem anchorsAwait_occursAlongside (program : Program) : OccursAlongside program AnchorsAwait where
  reserve _ element scope _ _ _ _ _ on _ held := held.reserve element scope fun job body into => by
    rcases on with ⟨roled, -⟩ | ⟨-, flows⟩ | ⟨named, same, reserved⟩
    · exact absurd (roled.symm.trans job) Laws.State.element_ne_job
    · exact absurd (flows.symm.trans into) (Laws.Step.flow_ne_multiInstance body)
    · rw [same] at into
      cases into
      exact reserved.awaits job
  occur s _ _ _ _ _ _ _ _ _ held := held.same (by rw [Laws.State.signal_eq]) (by rw [Laws.State.signal_eq])
  compensate s _ _ _ _ _ _ _ _ _ _ held := held.same (by rw [Laws.State.signal_eq]) (by rw [Laws.State.signal_eq])
  throwCompensate s _ _ _ _ _ _ _ _ _ held := held.same (by rw [Laws.State.signal_eq]) (by rw [Laws.State.signal_eq])
  errorCompensate s _ _ _ _ _ _ _ held := held.same (by rw [Laws.State.signal_eq]) (by rw [Laws.State.signal_eq])
  raise s _ _ _ _ held := held.same (by rw [Laws.State.signal_eq]) (by rw [Laws.State.signal_eq])
  enterCalled s call variables definition businessKey _ _ _ _ _ _ held :=
    held.same (by rw [Laws.State.enterCalled_eq _ _ _ _ _]) (by rw [Laws.State.enterCalled_eq _ _ _ _ _])

/-- Storing compensation runs moves neither the occurrences nor the Multi-Instance slot. -/
theorem anchorsAwait_stores (program : Program) : StoresAlongside program AnchorsAwait where
  toFrameAlongside := anchorsAwait_frame program
  storeRuns _ _ _ _ _ held _ _ := held.same (Eq.refl _) (Eq.refl _)

/-! ## The commit's renaming

The commit renames an anchor and the run its instance is active in by one renaming (`Laws.Step.commitRenaming`), which
keeps the body keys apart (`Laws.State.RenameCovers.bodies`) and every issued scope occurrence apart from a standing one
(`Laws.Step.renameScope_apart`), so the renamed run reads the anchor's renamed scope occurrence at the item it read
before, and keeps the writes it kept there. -/

/-- Two predicates that agree on a list's members find the same first index in it. -/
theorem findIdx?_congr {α : Type} {p q : α → Bool} {l : List α} (agree : ∀ a ∈ l, p a = q a) :
    l.findIdx? p = l.findIdx? q := by
  have first : (l.map p).findIdx? id = l.findIdx? p := List.findIdx?_map
  have second : (l.map q).findIdx? id = l.findIdx? q := List.findIdx?_map
  rw [← first, ← second, List.map_congr_left agree]

/-- A commit keeps every body the state it renames holds, renamed. -/
theorem compact_body_kept {schedule : BranchSchedule} {start : State} {log : RunLog} {u t : State}
    (ran : Laws.Step.compactSpec schedule start log u = .ok t) (covers : Laws.Step.CommitCovers schedule start log u)
    {run : MultiInstanceRun} (member : run ∈ u.slots.multiInstances) :
    Laws.State.renamedBody (Laws.Step.commitRenaming schedule start log u) run ∈ t.slots.multiInstances := by
  rw [Laws.State.multiInstances_eq, Laws.State.mem_multiInstanceList] at member
  have found := Laws.State.Keyed.rekey_getElem?_of
    (g := Laws.State.renamedRecord (Laws.Step.commitRenaming schedule start log u))
    (fun a b a' b' aFound bFound same => covers.bodies.apart a a' b b' aFound bFound same) member
  have same : Laws.State.renamedBody (Laws.Step.commitRenaming schedule start log u) (run.asRecord.asRun run.occurrence) =
      (Laws.State.renamedRecord (Laws.Step.commitRenaming schedule start log u) run.asRecord).asRun
        (renameId (Laws.Step.commitRenaming schedule start log u) run.occurrence) := by
    simp only [Laws.State.run_eq]
  rw [Laws.State.run_record] at same
  rw [same, Laws.Step.compact_slots ran, Laws.State.multiInstances_eq, Laws.State.mem_multiInstanceList]
  simpa only [Laws.State.run_occurrence, Laws.State.record_run, Laws.State.renameSlots_eq] using found

/-- **The commit keeps `AnchorsAwait`**: an anchor and the run its instance is active in are renamed alike, the renamed
run is held (`compact_body_kept`), and its instances run where they ran, their scope occurrences renamed apart. -/
theorem anchorsAwait_runOrder {program : Program} {start s after : State} {log : RunLog} (formed : WellFormed program s)
    (formedAfter : WellFormed program after) (held : AnchorsAwait s) (counted : Laws.State.CountersFrom start s)
    (batches : s.batchSignals = [] ∧ s.batchTokens = [] ∧ s.batchIntents = [])
    (made : Step.orderJournal program.options.branchSchedule start (.ok (s, log)) = .ok after) : AnchorsAwait after := by
  have ran := Laws.Step.orderJournal_spec formed counted batches made
  have facts := Laws.Step.ordered_facts log formed counted batches
  have covers : Laws.Step.CommitCovers program.options.branchSchedule start log (Laws.Step.ordered log s) :=
    Laws.Step.ordered_covers formed counted batches
  intro o inside job body into
  obtain ⟨old, oldIn, renamedOld⟩ := Laws.Step.compact_occurrence_eq ran inside
  subst renamedOld
  obtain ⟨earlier, continued, renamed⟩ := Continuation.rekey_eq_multiInstance into
  obtain ⟨run, inRuns, owns, rest⟩ := held old oldIn job earlier continued
  obtain ⟨index, indexed, awaited⟩ := rest
  have member := compact_body_kept ran covers inRuns
  have coherent := formed.settled.coherent run inRuns
  refine ⟨_, member, by rw [← renamed, ← owns], index, ?_, awaited⟩
  rw [(formedAfter.settled.coherent _ member).activeIndex_eq, Laws.State.renamedBody_instances, List.findIdx?_map]
  rw [coherent.activeIndex_eq] at indexed
  rw [← indexed]
  refine findIdx?_congr fun slot inside => ?_
  cases runs : slot.runningIn? with
  | none => simp only [Function.comp_apply, Laws.State.renameIteration_idle runs, runs, Option.none_beq_some]
  | some scope =>
    cases Laws.State.runningIn?_eq.mp runs
    simp only [Function.comp_apply, Laws.State.renameIteration_active, Laws.State.runningIn?_active, Option.some_beq_some]
    have issued : Laws.State.ScopeIssued (Laws.Step.ordered log s) scope :=
      (formed.settled.placed run inRuns scope inside).1
    refine Bool.eq_iff_iff.mpr ⟨fun same => beq_iff_eq.mpr (Laws.Step.renameScope_apart facts.counted facts.rooted issued
      (formed.owned.occurrenceScopes old oldIn) (beq_iff_eq.mp same)), fun same => ?_⟩
    rw [beq_iff_eq.mp same]
    exact beq_self_eq_true _

/-! ## `Step`'s phases and the completion pipeline -/

/-- Dropping a record moves no slot and keeps the other occurrences. -/
theorem AnchorsAwait.withoutRecord {t : State} (held : AnchorsAwait t) (id : OccurrenceId) :
    AnchorsAwait (State.withoutRecord t id) := fun o member job body into => by
  have kept := (Laws.State.withoutRecord_occurrences_sublist t id).subset member
  exact (held o kept job body into).congr (by rw [Laws.State.withoutRecord_eq])

/-- `Step`'s phases but the commit keep `AnchorsAwait`: a begin begins no job (`Step.roleOf` names none, and a
reservation it begins is no job's, `Laws.State.Startable`), a cancellation is a removal, and the queues and the journal
are read by neither the occurrences nor the slot. -/
theorem anchorsAwait_closureAlongside (program : Program) : ClosureAlongside program AnchorsAwait where
  toFrameAlongside := anchorsAwait_frame program
  dequeue _ _ _ _ held := held.same (Eq.refl _) (Eq.refl _)
  unqueue _ _ _ held := held.same (Eq.refl _) (Eq.refl _)
  untoken s unit _ _ held := held.same (by rw [Laws.State.takeToken_eq]) (by rw [Laws.State.takeToken_eq])
  begin s request role sourceType formed _ admitted assigned _ held o member job body into := by
    have begins := Laws.State.beginOccurrence_begins (state := s) request (fun _ => formed.distinct.occurrencesKeyed)
      role sourceType
    rcases begins.mem_occurrences member with old | new
    · exact (held o old job body into).congr (by rw [begins.slots])
    · subst new
      have named : ∀ reserved, request.reserved = some reserved → reserved ∈ Laws.State.names request :=
        fun reserved same => by
          simp only [Laws.State.names, same, Option.toList_some, List.cons_append, List.nil_append, List.mem_cons,
            true_or]
      rcases begins.source with ⟨reserved, reservation⟩ | ⟨reserved, rekeyed⟩ | fresh
      · exact absurd (reservation.role.symm.trans job) (Laws.State.ActivationRole.ne_job_of_isFlowNode
          ((((admitted.2.1 reserved.id (named _ reservation.named)).1).2 reserved reservation.member (Eq.refl _)).2.2.2))
      · exact absurd (rekeyed.role.symm.trans job) (Laws.State.ActivationRole.ne_job_of_isFlowNode
          ((((admitted.2.1 reserved.id (named _ rekeyed.named)).1).2 reserved rekeyed.member (Eq.refl _)).2.2.2))
      · exact absurd (assigned.symm.trans (fresh.roled.symm.trans job)) Laws.Step.roleOf_notJob
  cancel le _ _ formed held := (anchorsAwait_frame program).cancelOccurrence le
    (fun _ id _ _ kept => kept.withoutRecord id) (fun _ _ _ kept => kept.same (Eq.refl _) (Eq.refl _)) formed held
  journal _ _ _ _ held _ _ _ := held.same (Eq.refl _) (Eq.refl _)
  queueBatch s unit grouped _ _ held :=
    held.same (by rw [Laws.State.queueBatch_grouped_eq]) (by rw [Laws.State.queueBatch_grouped_eq])
  unreport _ held := held.same (Eq.refl _) (Eq.refl _)

/-- The completion pipeline's own phases keep `AnchorsAwait` where they keep `WellFormed`: starting a reservation
begins it where it stands, removing an occurrence is `FrameAlongside.removeOccurrence`, and journalling an end moves
nothing it reads. -/
theorem anchorsAwait_pipelinePhases (pipeline : Laws.Step.PipelinePhases WellFormed) :
    Laws.Step.PipelinePhases fun program s => WellFormed program s ∧ AnchorsAwait s where
  startReserved program s occurrence sourceType holds member unnamed origin := by
    refine ⟨pipeline.startReserved _ _ occurrence sourceType holds.1 member unnamed (origin.mono fun _ held => held.1), ?_⟩
    rw [Laws.State.closeOwnItems_def]
    suffices started : AnchorsAwait (s.startReserved occurrence sourceType).1 from
      started.same (Eq.refl _) (Eq.refl _)
    cases begun : occurrence.begun
    · have starts := Laws.State.startReserved_starts s sourceType begun
      intro o inside job body into
      rcases starts.mem_occurrences inside with old | new
      · exact (holds.2 o old job body into).congr (by rw [starts.slots])
      · subst new
        exact (holds.2 occurrence member job body into).congr (by rw [starts.slots])
    · rw [Laws.State.startReserved_begun s sourceType begun]
      exact holds.2
  removeOccurrence program le _ occurrence holds member free :=
    have removed := pipeline.removeOccurrence _ le _ occurrence holds.1 member free
    ⟨⟨removed.1, (anchorsAwait_frame program).removeOccurrence le (fun _ id _ _ kept => kept.withoutRecord id) holds.1
      holds.2⟩, removed.2⟩
  recordEnd _ _ key terminal holds := ⟨pipeline.recordEnd _ _ key terminal holds.1, by
    rw [Laws.State.recordEnd_eq]
    exact holds.2.same (Eq.refl _) (Eq.refl _)⟩

/-- A fresh instance holds no occurrence. -/
theorem anchorsAwait_initial (instanceId : String) (variables : List (String × Value)) (businessKey : Option String) :
    AnchorsAwait (State.initial instanceId variables businessKey) := fun o member => by
  simp [Laws.State.initial_eq, Laws.State.occurrences_eq, Laws.State.occurrenceList_empty] at member

end Kernel.Proofs.MultiInstance
