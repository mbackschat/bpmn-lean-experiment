module

public import Kernel.Proofs.Former.LevelCompletions
public import Kernel.Laws.AdmissionRegistry
import Kernel.Laws.Admission.Scopes

/-! # Proofs: the former lanes, the level lane across the frame's operations

`Leveling` is the property the level lane is carried as beside `WellFormed`: the compensation slots are empty, as in K5b's
stage one, and work is placed and on its level. Each theorem is one field of `Proofs.Frame.FrameAlongside`, `Alongside`,
`OccursAlongside` or `StepAlongside` for it, under the field's own premises, or, where those place work in its process only,
under the source on the level that replaces them (`LevelSource`, `BeginSource`, `OfferSource`, `OutflowSource`,
`RaiseSource`). Those fields are why the records themselves are not instantiated here. Nothing executable imports this
module.
-/

@[expose] public section

namespace Kernel.Proofs.Former

open Kernel
open Kernel.Laws.State (WellFormed scopeIds ilParent Queued Within StrictlyWithin)

variable {program : Program} {s t : State}

/-! ## The program's premise -/

/-- **An admitted program has its references on their levels.** `untimed` holds of every admitted program too, which refuses
every timeout listener (`Admission.Work.taskListenerRefusal`); its proof reads that check's body, so it belongs in
`Kernel.Laws.Admission.Work`. -/
theorem referencesLevelled_of_admit (admitted : AdmissionRegistry.admit program = none)
    (untimed : ∀ element, ¬ Laws.IL.TimesOut program element) : ReferencesLevelled program where
  untimed
  placed := Laws.AdmissionRegistry.referencesPlaced_of_admit admitted
  flows flow member := by
    have references := Laws.AdmissionRegistry.references_of_admit admitted
    obtain ⟨target, enters⟩ := Option.isSome_iff_exists.mp (Laws.Admission.Flow.references_resolve references flow member)
    rw [Laws.State.ilParent_of_element enters]
    cases found : program.element? flow.source with
    | some source =>
      rw [Laws.State.ilParent_of_element found]
      exact Laws.Admission.Flow.flowParents_of_references references member (.inl found) enters
    | none =>
      rcases Laws.Admission.Flow.leaving_iff.mp (Laws.Admission.Flow.leaving_of_references references member) with
        ⟨_, located, -⟩ | ⟨-, host, boundary, ⟨held, -⟩⟩
      · rw [found] at located; cases located
      · simp only [ilParent, found, held, Option.bind_some]
        exact Laws.Admission.Flow.flowParents_of_references references member (.inr ⟨found, boundary, held⟩) enters
  siblings := Laws.AdmissionRegistry.levelled_of_admit admitted
  tops process listed child inside := by
    obtain ⟨_, named, located⟩ := Laws.IL.mem_processChildren_found inside
    exact Laws.Admission.Scopes.membership_called (Laws.AdmissionRegistry.membership_of_admit admitted) listed named located

/-! ## What the lane is carried as -/

/-- Work is placed and on its level, and no compensation run stands. -/
def Leveling (program : Program) (s : State) : Prop :=
  s.slots.compensation.runs = [] ∧ PlacedLane program s ∧ LevelLane program s

theorem Leveling.leveled (held : Leveling program s) (formed : WellFormed program s) : Leveled program s :=
  ⟨formed, held.2.1, held.2.2⟩

/-- What the placement lane's records read of a state that kept the lane. -/
theorem Leveled.placing (held : Leveled program s) : WellFormed program s ∧ Placing program s :=
  ⟨held.1, fun _ => held.2.1⟩

/-! ## The state operations the hooks apply -/

theorem Leveling.frame (moved : Proofs.Frame.Unmoved s t) (held : Leveling program s) : Leveling program t :=
  ⟨moved.compensation ▸ held.1, held.2.1.frame moved, held.2.2.frame moved⟩

/-- `FrameAlongside.emit`, with the state the pipeline left the occurrence begun in (`OutflowSource`). -/
theorem Leveling.emit (refs : ReferencesLevelled program) (formed : WellFormed program s) {o : Occurrence}
    {flows : List FlowId} (source : Option FlowSource) (stands : ∃ entry ∈ s.scopes, entry.id = o.scope)
    (continues : o.continuation = .flow) (leaves : OutflowSource (Leveled program) program s o (.flows flows))
    (held : Leveling program s) : Leveling program (s.emit flows o.scope source) :=
  ⟨by rw [Laws.State.emit_eq]; exact held.1,
    (placedAlongside program).emit s o flows source formed stands continues (leaves.1.mono fun _ => Leveled.placing)
      (fun _ => held.2.1) refs.placed,
    held.2.2.emitted formed (leaves.level refs continues)⟩

/-- `FrameAlongside.complete`, with each flow offered on the level (`OfferSource`); a completion that names no flow needs
none. -/
theorem Leveling.complete (refs : ReferencesLevelled program) (formed : WellFormed program s) {id : OccurrenceId} {leave : Leave}
    (writes : Outputs) (rule : WriteRule)
    (placed : Laws.Flow.LeaveOffered (Leveled program) program s id leave)
    (source : OfferSource (Leveled program) program s id leave) (held : Leveling program s) :
    Leveling program (s.signal (.complete id leave writes rule)) :=
  ⟨by rw [Laws.State.signal_eq]; exact held.1,
    (placedAlongside program).complete s id leave writes rule (.inl (placed.mono fun _ => Leveled.placing))
      (fun _ => held.2.1) refs.placed,
    held.2.2.signalled formed (.ofComplete (source.lies refs))⟩

/-- `FrameAlongside.park`. -/
theorem Leveling.park (refs : ReferencesLevelled program) (formed : WellFormed program s) {waiting : Parked}
    (arrived : ∃ o ∈ s.occurrences, o.id = waiting.occurrence ∧ o.begun = true ∧ o.scope = waiting.occurrence.scope ∧
      o.incoming = some waiting.flow) (held : Leveling program s) : Leveling program (s.park waiting) :=
  ⟨by rw [Laws.State.park_eq]; exact held.1,
    (placedAlongside program).park s waiting formed arrived (fun _ => held.2.1) refs.placed, held.2.2.parkedAt formed waiting⟩

/-- `FrameAlongside.raise` and `OccursAlongside.raise`, with a begun occurrence behind a host (`RaiseSource`). -/
theorem Leveling.raise (refs : ReferencesLevelled program) (formed : WellFormed program s) {raised : Raised} {origin : Origin}
    (catchable : raised.isCancel = false)
    (placed : Proofs.Frame.RaisePlaced (Leveled program) program s origin) (source : RaiseSource s origin)
    (held : Leveling program s) : Leveling program (s.signal (.raise raised origin)) :=
  ⟨by rw [Laws.State.signal_eq]; exact held.1,
    (placedAlongside program).raise s raised origin formed catchable (placed.mono fun _ => Leveled.placing)
      (fun _ => held.2.1) refs.placed,
    held.2.2.signalled formed (.ofRaise (source.lies (held.leveled formed)))⟩

/-- `FrameAlongside.signalBegin` and `Alongside.instanceBegin`, with the begin placed on its level (`BeginSource`). -/
theorem Leveling.signalBegin (refs : ReferencesLevelled program) (formed : WellFormed program s) {request : BeginRequest}
    (placed : Laws.Flow.BeginAnchored (Leveled program) program s request)
    (source : BeginSource (Leveled program) program s request) (held : Leveling program s) :
    Leveling program (s.signal (.begin request)) :=
  ⟨by rw [Laws.State.signal_eq]; exact held.1,
    held.2.1.signalled (.ofBegin (beginAnchored_placed refs.placed formed held.2.1 (placed.mono fun _ => Leveled.placing))),
    held.2.2.signalled formed (.ofBegin (source.lies refs (held.leveled formed)))⟩

/-- `Alongside.defer`, as `Leveling.signalBegin`. -/
theorem Leveling.defer (refs : ReferencesLevelled program) (formed : WellFormed program s) {requests : List BeginRequest}
    (placed : ∀ request ∈ requests, Laws.Flow.BeginAnchored (Leveled program) program s request)
    (source : ∀ request ∈ requests, BeginSource (Leveled program) program s request) (held : Leveling program s) :
    Leveling program (s.deferBegins requests) :=
  ⟨by rw [Laws.State.deferBegins_eq]; exact held.1,
    held.2.1.deferred refs.placed formed fun request inside => (placed request inside).mono fun _ => Leveled.placing,
    held.2.2.deferred formed fun request inside => (source request inside).lies refs (held.leveled formed)⟩

/-- `FrameAlongside.enterScope`. -/
theorem Leveling.enterScope {frame : Bool} (refs : ReferencesLevelled program) (formed : WellFormed program s)
    {element : ElementId} {parent : ScopeOccurrenceId} (locals : List (String × Value)) {owner : Option OccurrenceId}
    (stands : parent ∈ scopeIds s) (anchored : Laws.Flow.Anchored (Leveled program) program s element parent)
    (source : Laws.Flow.EntrySource s element parent owner) (held : Leveling program s) :
    Leveling program (s.enterScope element parent locals owner frame).1 :=
  ⟨by rw [Laws.State.enterScope_eq]; exact held.1,
    (placedAlongside program).enterScope s element parent locals owner formed stands
      (anchored.mono fun _ => Leveled.placing) source (fun _ => held.2.1) refs.placed,
    held.2.2.enteredScope formed held.2.1 held.1 stands source locals⟩

/-- `OccursAlongside.enterCalled`. -/
theorem Leveling.enterCalled (refs : ReferencesLevelled program) (formed : WellFormed program s) {call : Occurrence}
    (variables : List (String × Value)) {definition : DefinitionRef} (businessKey : Option String)
    (member : call ∈ s.occurrences) (begun : call.begun = true) (role : call.role = .element)
    (binds : Laws.IL.BindsProcess program call.element definition)
    (first : ∀ root ∈ s.scopes, root.calledInstance.isSome → root.occurrence ≠ some call.id) (held : Leveling program s) :
    Leveling program (s.enterCalled program call variables definition businessKey).1 :=
  ⟨by rw [Laws.State.enterCalled_eq]; exact held.1,
    (placedOccursAlongside program).enterCalled s call variables definition businessKey formed member begun role binds first
      (fun _ => held.2.1) refs.placed,
    held.2.2.enteredCalled formed held.2.1 held.1 program member begun variables definition businessKey⟩

/-- `OccursAlongside.reserve`, with the reservation where its work will lie, or an Event Sub-Process's start below. -/
theorem Leveling.reserve (refs : ReferencesLevelled program) (formed : WellFormed program s) {element : ElementId}
    {scope : ScopeOccurrenceId} {role : ActivationRole} {continuation : Continuation} (released : Option FlowSource)
    (stands : Laws.Step.ScopeStands s scope) (unbodied : role ≠ .multiInstanceBody)
    (anchored : Laws.Flow.Anchored (Leveled program) program s element scope)
    (lies : LiesAt program s continuation element scope ∨
      (role = .element ∧ continuation = .flow ∧ StartBelow program s element scope)) (held : Leveling program s) :
    Leveling program (s.reserve element scope role continuation released).1 :=
  ⟨by rw [(Laws.State.reserve_reserves s element scope role continuation released).slots]; exact held.1,
    held.2.1.reserved formed (stands_present stands)
      (anchored_placed refs.placed formed held.2.1 (anchored.mono fun _ held => ⟨held.1, held.2.1⟩) (stands_present stands))
      role continuation released,
    held.2.2.reservedAt formed (stands_present stands) unbodied lies⟩

/-- `FrameAlongside.reserve`: the reservation a queued occurrence asks for. -/
theorem Leveling.reservePopped (refs : ReferencesLevelled program) (formed : WellFormed program s) {element : ElementId}
    {scope : ScopeOccurrenceId} (stands : Laws.Step.ScopeStands s scope) {leave : Leave} {writes : List (String × Value)}
    {rule : WriteRule} {offers : List WriteEvent}
    (popped : Laws.State.Popped (Leveled program) (.occur element scope leave writes rule offers) s)
    (held : Leveling program s) : Leveling program (s.reserve element scope).1 :=
  ⟨by rw [(Laws.State.reserve_reserves s element scope).slots]; exact held.1,
    held.2.1.reserved formed (stands_present stands)
      (popped_placed refs.placed ⟨leave, writes, rule, offers, popped.imp fun _ => Leveled.placing⟩ (stands_present stands)),
    held.2.2.reservedAt formed (stands_present stands) (by simp) (.inl (popped_level popped).lies)⟩

/-- `OccursAlongside.occur`, with the element on the level (`LevelSource`). -/
theorem Leveling.occur (refs : ReferencesLevelled program) (formed : WellFormed program s) {element : ElementId}
    {scope : ScopeOccurrenceId} {leave : Leave} (writes : List (String × Value)) (rule : WriteRule) (offers : List WriteEvent)
    (anchored : Laws.Flow.OccurAnchored (Leveled program) program s element scope leave)
    (source : LevelSource (Leveled program) program s element scope) (held : Leveling program s) :
    Leveling program (s.signal (.occur element scope leave writes rule offers)) :=
  ⟨by rw [Laws.State.signal_eq]; exact held.1,
    held.2.1.signalled (.ofOccur (occurAnchored_placed refs.placed formed held.2.1
      (anchored.mono fun _ => Leveled.placing))),
    held.2.2.signalled formed (.ofOccur (source.level refs (held.leveled formed)))⟩

/-- `Alongside.runs`, with each stored run's scope occurrence of its element, as an entry of it is (`stored_run`). -/
theorem Leveling.runs (refs : ReferencesLevelled program) (formed : WellFormed program s) {runs : MultiInstanceMap}
    (marks : TreeMap OccurrenceId Unit compare)
    (anchored : ∀ run ∈ multiInstanceList runs, Laws.Flow.Anchored (Leveled program) program s run.element run.scope)
    (source : ∀ run ∈ multiInstanceList runs, run ∈ s.slots.multiInstances ∨
      Laws.Flow.EntrySource s run.element run.scope none) (held : Leveling program s) :
    Leveling program { s with slots := { s.slots with multiInstanceMap := runs, touchedBodies := marks } } :=
  ⟨held.1, held.2.1.bodied refs.placed formed fun run inside => (anchored run inside).mono fun _ => Leveled.placing,
    held.2.2.bodied formed fun run inside => (source run inside).imp_right (stored_run formed held.2.2 held.1)⟩

/-- `FrameAlongside.leaveScope` and `Alongside.leaveInstance`: any standing scope occurrence but the process root. -/
theorem Leveling.leaveScope (le : Issue → Issue → Bool) (formed : WellFormed program s) {scope : ScopeOccurrenceId}
    (present : scope ∈ scopeIds s) (inner : scope ≠ State.root) (held : Leveling program s) :
    Leveling program (s.leaveScope le scope) :=
  ⟨by rw [(Laws.State.leaveScope_slots s scope).2.2, Laws.State.clearInside_runs, held.1]; rfl, held.2.1.left formed present inner, held.2.2.left formed present⟩

/-- `FrameAlongside.clearInside`. -/
theorem Leveling.clearInside (le : Issue → Issue → Bool) (formed : WellFormed program s) {scope : ScopeOccurrenceId}
    {keep : List OccurrenceId} (present : scope ∈ scopeIds s)
    (kept : ∀ o ∈ s.occurrences, o.id ∈ keep → ¬ StrictlyWithin s o.scope scope) (held : Leveling program s) :
    Leveling program (s.clearInside le scope keep) :=
  ⟨by rw [Laws.State.clearInside_runs, held.1]; rfl, held.2.1.cleared formed present kept, held.2.2.cleared formed present⟩

/-- `FrameAlongside.disarm`. -/
theorem Leveling.disarm (formed : WellFormed program s) (host : OccurrenceId) (held : Leveling program s) :
    Leveling program (s.disarm host) := by
  refine ⟨by rw [Laws.State.disarm_def]; exact held.1, ?_, held.2.2.disarmed formed host⟩
  have within := fun o (inside : o ∈ (s.disarm host).occurrences) => (Laws.State.disarm_occurrences s host).subset inside
  rw [Laws.State.disarm_def] at within ⊢
  exact held.2.1.queue rfl rfl rfl (.refl _) within rfl rfl listKept

/-- `FrameAlongside.setVariable` and `removeVariable`. -/
theorem Leveling.sameBut (formed : WellFormed program s) (same : Laws.State.SameButVariables s t)
    (held : Leveling program s) : Leveling program t :=
  ⟨same.slots ▸ held.1, held.2.1.sameBut same, held.2.2.sameBut formed same⟩

/-- A change of nothing either lane reads. -/
theorem Leveling.requeued (held : Leveling program s) (placed : PlacedLane program t) (scopes : t.scopeMap = s.scopeMap)
    (occurrences : t.occurrenceMap = s.occurrenceMap) (slots : t.slots = s.slots)
    (tokens : ∀ token ∈ Laws.State.allQueuedTokens t, token ∈ Laws.State.allQueuedTokens s)
    (signals : ∀ signal ∈ Laws.State.allSignals t, signal ∈ Laws.State.allSignals s) : Leveling program t := by
  have scopes := Laws.State.scopes_congr scopes
  have occurrences := Laws.State.occurrences_congr occurrences
  exact ⟨slots ▸ held.1, placed, held.2.2.shrink (fun _ inside => scopes ▸ inside)
    (fun _ _ _ member _ => occurrences ▸ member) (fun _ inside => occurrences ▸ inside) (fun _ inside => slots ▸ inside)
    tokens signals⟩

/-! ## The phases of `Step` -/

/-- `BodyAlongside.dequeue`. -/
theorem Leveling.dequeue (formed : WellFormed program s) {signals : List Signal} (fewer : signals.Sublist s.batchSignals)
    (refs : Laws.IL.ReferencesPlaced program) (held : Leveling program s) : Leveling program { s with batchSignals := signals } :=
  held.requeued ((placedStepAlongside program).dequeue s signals formed fewer (fun _ => held.2.1) refs) rfl rfl rfl
    (fun _ inside => inside) (Laws.State.allSignals_batch fewer)

/-- `BodyAlongside.unqueue`. -/
theorem Leveling.unqueue (formed : WellFormed program s) (unit : UnitKey) (refs : Laws.IL.ReferencesPlaced program)
    (held : Leveling program s) : Leveling program { s with queuedSignals := s.queuedSignals.erase unit } :=
  held.requeued ((placedStepAlongside program).unqueue s unit formed (fun _ => held.2.1) refs) rfl rfl rfl
    (fun _ inside => inside) fun _ inside => Laws.State.allSignals_unqueue _ inside

/-- `BodyAlongside.untoken`. -/
theorem Leveling.untoken (formed : WellFormed program s) {unit : UnitKey} (issuing : s.issuing = unit)
    (refs : Laws.IL.ReferencesPlaced program) (held : Leveling program s) : Leveling program (s.takeToken unit) := by
  have placed := (placedStepAlongside program).untoken s unit issuing formed (fun _ => held.2.1) refs
  have fewer := Laws.State.allQueuedTokens_untoken (s := s) (unit := unit)
  rw [Laws.State.takeToken_eq] at placed fewer ⊢
  exact held.requeued placed rfl rfl rfl (fun _ inside => fewer _ inside) fun _ inside => inside

/-- **`BodyAlongside.begin`**: a begin of any origin, fresh or taken off a queue that kept the lane. -/
theorem Leveling.begin (refs : ReferencesLevelled program) (formed : WellFormed program s) {request : BeginRequest}
    {role : ActivationRole} (sourceType : String) (stands : Laws.Step.ScopeStands s request.scope)
    (admitted : Laws.Step.Admitted s request) (roled : role = Step.roleOf program request)
    (origin : Laws.Step.BeginOrigin .free (fun _ => Leveled program) program s request) (held : Leveling program s) :
    Leveling program (s.beginOccurrence request role sourceType).1 := by
  have begins := Laws.State.beginOccurrence_begins (state := s) request (fun _ => formed.distinct.occurrencesKeyed) role sourceType
  exact ⟨by rw [begins.slots]; exact held.1,
    held.2.1.begun refs.placed formed stands admitted (origin.mono fun _ => Leveled.placing),
    held.2.2.begunAt formed stands admitted (fun body => (Laws.Step.roleOf_body.mp (roled ▸ body)).2)
      (beginOrigin_lies refs.placed formed held.2.1 origin)⟩

/-- `ClosureAlongside.queueBatch`. -/
theorem Leveling.queueBatch (formed : WellFormed program s) (unit : UnitKey) {grouped : Nat → Option UnitKey}
    (groups : Laws.Step.GroupsRoots s grouped) (refs : Laws.IL.ReferencesPlaced program) (held : Leveling program s) :
    Leveling program (s.queueBatch unit grouped) := by
  have placed := (placedStepAlongside program).queueBatch s unit grouped groups formed (fun _ => held.2.1) refs
  have tokens := Laws.State.allQueuedTokens_queueBatch s unit grouped
  have signals := Laws.State.allSignals_queueBatch s unit grouped
  rw [Laws.State.queueBatch_grouped_eq] at placed tokens signals ⊢
  exact held.requeued placed rfl rfl rfl (fun _ inside => tokens.subset inside) fun _ inside => signals.subset inside

/-- `BodyAlongside.cancel`. -/
theorem Leveling.cancel (le : Issue → Issue → Bool) (formed : WellFormed program s) (id : OccurrenceId)
    (refs : Laws.IL.ReferencesPlaced program) (held : Leveling program s) : Leveling program (s.cancelOccurrence le id) := by
  refine ⟨?_, (placedStepAlongside program).cancel le s id formed (fun _ => held.2.1) refs, held.2.2.cancelled formed id⟩
  cases found : s.occurrence? id with
  | none => rw [Laws.State.cancelOccurrence_absent found]; exact held.1
  | some occurrence =>
    obtain ⟨ended, cancelled, cancels⟩ := Laws.State.cancelOccurrence_some (le := le) found
    rw [cancels]
    have withdrawn := (Laws.State.withdrawAll (((s.closeOwnItems id).disarm id).scopes.filter (·.occurrence == some id)) _
      (Laws.State.disarm_wellFormed (Laws.State.closeOwnItems_wellFormed formed id) id)).1
    rw [← Laws.State.withdrawOccurrence_eq formed.owners] at withdrawn
    exact Laws.State.removeOccurrence_kept (le := le) (P := fun t => t.slots.compensation.runs = []) withdrawn
      (fun t entry _ _ _ kept => by
        rw [(Laws.State.leaveScope_slots t entry.id).2.2, Laws.State.clearInside_runs, kept]; rfl)
      (fun _ _ aligned kept => by obtain ⟨_, _, rfl⟩ := aligned; exact kept)
      (fun _ _ _ kept => by rw [Laws.State.withoutRecord_eq]; exact kept)
      (by rw [(Laws.State.withdrawOccurrence_kept s id).2.2]; exact held.1)

/-- **`StepAlongside.runOrder`: the commit.** -/
theorem Leveling.commit {start after : State} {log : Step.RunLog}
    (formed : WellFormed program s) (counted : Laws.State.CountersFrom start s)
    (batches : s.batchSignals = [] ∧ s.batchTokens = [] ∧ s.batchIntents = [])
    (keys : ∀ o ∈ s.occurrences, o.id.scope = o.scope) (held : Leveling program s)
    (made : Step.orderJournal program.options.branchSchedule start (.ok (s, log)) = .ok after) : Leveling program after := by
  refine ⟨?_, orderJournal_placedLane formed counted batches keys held.2.1 made, orderJournal_levelLane formed counted batches keys held.2.1 held.2.2 made⟩
  have ran := Laws.Step.orderJournal_spec formed counted batches made
  refine List.eq_nil_iff_forall_not_mem.mpr fun run inside => ?_
  obtain ⟨old, oldIn, -⟩ := Laws.Step.compact_runs_of ran (Laws.Step.ordered_moved formed counted batches) inside
  have oldIn : old ∈ s.slots.compensation.runs := oldIn
  rw [held.1] at oldIn; cases oldIn

/-- `Laws.Step.PipelinePhases.startReserved`, once the queue completes in place. -/
theorem Leveling.startReserved (formed : WellFormed program s) {o : Occurrence}
    (member : o ∈ s.occurrences) (sourceType : String)
    (origin : Laws.Step.CompletionFrom (fun t => Leveled program t ∧ CompletesInPlace program t) s o.id)
    (held : Leveling program s) : Leveling program ((s.startReserved o sourceType).1.closeOwnItems o.id) := by
  have placed : PlacedLane program ((s.startReserved o sourceType).1.closeOwnItems o.id) := by
    rw [Laws.State.closeOwnItems_def]
    exact (held.2.1.started formed member sourceType).queue rfl rfl rfl (.refl _) (fun _ inside => inside) rfl rfl listKept
  refine ⟨?_, placed, held.2.2.startedAt formed member sourceType origin⟩
  rw [Laws.State.closeOwnItems_def]
  cases begun : o.begun with
  | true => rw [Laws.State.startReserved_begun s sourceType begun]; exact held.1
  | false => dsimp only; rw [(Laws.State.startReserved_starts s sourceType begun).slots]; exact held.1

/-- A start's fresh instance. -/
theorem leveling_initial (program : Program) (instanceId : String) (variables : List (String × Value))
    (businessKey : Option String) : Leveling program (State.initial instanceId variables businessKey) :=
  ⟨(Laws.State.initial_empty instanceId variables businessKey).2.2.2, placedLane_initial program instanceId variables businessKey,
    levelLane_initial program instanceId variables businessKey⟩

end Kernel.Proofs.Former
