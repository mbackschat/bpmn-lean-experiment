module

public import Kernel.Proofs.Concurrency.EqualBegin
public import Kernel.Laws.State.Attached
public import Kernel.Laws.Step.Stale
public import Kernel.Laws.Listeners
import all Kernel.State
import all Kernel.State.Busy
import all Kernel.State.Removal
import all Kernel.Hooks
import all Kernel.IL.Types.Work
import all Kernel.Step
import all Kernel.Registry
import all Kernel.Feature.Listeners
import all Kernel.Step.Begin
import all Kernel.Step.Jobs
import all Kernel.Step.Finish
import all Kernel.Step.Stale
import all Kernel.Feature.Work
import all Kernel.Feature.Subscriptions
import all Kernel.Feature.Flow
import all Kernel.Feature.Data
import all Kernel.Feature.Compensation

/-! # Spike: the unit of a token that begins a plain Task, writes its outputs and leaves

The whole unit on the registered hooks, its absorbed completion included, as four stages: the begin, the write
(`Hooks.writeOutputs`), the leave, and `conclude`. -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal

open Kernel Kernel.Step Kernel.Laws.State Kernel.Laws.Step

/-- The leave: the record removed, the token emitted and the end recorded. -/
def leftTask (occurrence : Occurrence) (out : FlowId) (s : State) : State :=
  ((s.withoutRecord occurrence.id).emit [out] occurrence.scope (Feature.Flow.leaveSource occurrence)).recordEnd (s.keyOf occurrence) .completed

/-- A write changes the variables, the write log and the journal draft alone. -/
theorem writeOutputs_shape {ctx : Ctx} {base : ScopeOccurrenceId} {writer : Writer} (plain : Plain writer) {writes : List (String × Value)}
    {s t : State} (ran : Registry.hooks.writeOutputs ctx base writes writer s = .ok t) :
    ∃ variables log facts, t = { s with variables, writes := log, draft := { s.draft with writes := facts } } := by
  rw [Laws.Registry.hooks_writeOutputs] at ran
  unfold Feature.Data.writeOutputs at ran
  induction writes generalizing s with
  | nil => cases ran; exact ⟨_, _, _, rfl⟩
  | cons entry rest ih =>
    rw [List.foldlM_cons] at ran
    obtain ⟨mid, one, ran⟩ := Laws.Step.bind_ok ran
    obtain ⟨name, value⟩ := entry
    rw [write_landing ctx plain] at one
    split at one
    · cases one
    cases lands : landing ctx base name s with
    | error e => rw [lands] at one; cases one
    | ok target =>
      rw [lands] at one
      simp only [Except.bind] at one
      split at one
      · cases one
      cases one
      obtain ⟨variables, log, facts, rfl⟩ := ih ran
      exact ⟨variables, log, facts, by simp only [setVariable_eq, State.recordWrite, State.recordWrites]⟩

/-! ## What the fresh occurrence does not meet -/

section Fresh

variable {program : Program} {s : State} {id : OccurrenceId}

theorem unwaited (formed : WellFormed program s) (absent : s.occurrenceMap[id]? = none) :
    ∀ item ∈ itemList s.openItems, item.id.occurrence ≠ id ∧ item.attachedTo ≠ some id := by
  have no : ∀ o ∈ s.occurrences, o.id ≠ id := fun o inside same => by
    have := occurrence?_of_mem formed.distinct.occurrencesKeyed inside
    rw [same] at this
    simp [State.occurrence?, absent] at this
  intro item inside
  refine ⟨fun same => ?_, fun same => ?_⟩
  · obtain ⟨o, member, named, _⟩ := formed.owned.itemOccurrences item inside
    exact no o member (named.trans same)
  · obtain ⟨o, member, named, _⟩ := formed.owned.attachments item inside id same
    exact no o member named

theorem closeOwnItems_none (formed : WellFormed program s) (absent : s.occurrenceMap[id]? = none) {t : State}
    (items : t.openItems = s.openItems) : t.closeOwnItems id = t := by
  have none_ : (itemList t.openItems).filter (·.id.occurrence == id) = [] :=
    List.filter_eq_nil_iff.mpr fun item inside => by simpa using (unwaited formed absent item (items ▸ inside)).1
  have keyed : KeyedBy t.openItems := items ▸ formed.distinct.items
  rw [closeOwnItems_eq _ _ keyed, none_]
  have whole : (t.openItems.filter fun _ item => item.id.occurrence != id) = t.openItems :=
    Std.ExtTreeMap.ext_getElem? fun k => by
      rw [Std.ExtTreeMap.getElem?_filter]
      cases found : t.openItems[k]? with
      | none => rfl
      | some item =>
        have := (unwaited formed absent item (items ▸ mem_itemList.mpr ⟨k, found⟩)).1
        simp [Option.filter, this]
  simp [whole, reachReported_def]

theorem disarm_none (formed : WellFormed program s) (absent : s.occurrenceMap[id]? = none) {t : State}
    (items : t.openItems = s.openItems) (attached : t.attached = s.attached) : t.disarm id = t := by
  have none_ : t.attachedItems id = [] := by
    have : t.attachedItems id = s.attachedItems id := by simp only [State.attachedItems, items, attached]
    rw [this, attachedItems_eq formed.attached]
    exact List.filter_eq_nil_iff.mpr fun item inside => by simpa using (unwaited formed absent item inside).2
  unfold State.disarm
  simp [none_, reachReported_def]

end Fresh

/-! ## The unit -/

/-- No multi-instance body runs on an occurrence no unit issued. -/
theorem unissued_body {program : Program} {s : State} (formed : WellFormed program s) (idle : s.issuing = .ofRoot .seed)
    {unit : UnitKey} (fresh : s.transitions.contains unit = false) (unseeded : unit ≠ .ofRoot .seed)
    (scope : ScopeOccurrenceId) (element : ElementId) (index : Nat) :
    s.slots.multiInstanceMap[(⟨scope, element, .fresh unit index⟩ : OccurrenceId)]? = none := by
  cases found : s.slots.multiInstanceMap[(⟨scope, element, .fresh unit index⟩ : OccurrenceId)]? with
  | none => rfl
  | some run =>
    have settled := formed.settled.bodies (run.asRun _) (by rw [multiInstances_eq, mem_multiInstanceList]; simpa using found)
    have tabled := settled.1.2.2.2 unit index (by rw [run_occurrence])
    rcases formed.issuer.ran unit index _ tabled with ran | same
    · rw [fresh] at ran; cases ran
    · exact absurd (same.trans idle) unseeded

/-- What the begin leaves as it found it, and what it makes. -/
theorem openedTask_kept {u : UnitKey} {f : FlowId} {d : ElementId} {σ : ScopeOccurrenceId} {type_ : String} (s : State) :
    let t := (openedTask u f d σ type_ s).1
    t.scopeMap = s.scopeMap ∧ t.variables = s.variables ∧ t.logicalTimeMs = s.logicalTimeMs ∧ t.owners = s.owners ∧
      t.openItems = s.openItems ∧ t.attached = s.attached ∧ t.batchSignals = s.batchSignals ∧ t.batchIntents = s.batchIntents ∧
      t.writes = s.writes ∧ t.draft.cancelled = s.draft.cancelled ∧ t.issuing = u ∧ t.slots = s.slots ∧
      t.occurrenceMap[(⟨σ, d, .fresh u 0⟩ : OccurrenceId)]? = some (begunTask u f d σ) := by
  simp [openedTask, beginOccurrence_eq, takeToken_eq]

/-- No element, flow or process carries an execution listener, as admission refuses every one (`listener.execution.profile`,
`Admission.Listeners`): each listener hook is silent. -/
structure Unlistened (ctx : Ctx) : Prop where
  listen : ∀ occurrence leave carried t, Registry.hooks.listen ctx occurrence leave carried t = .ok (t, .silent)
  take : ∀ flow scope source t, Registry.hooks.take ctx flow scope source t = .ok (t, .silent)
  processEnd : ∀ t, processEnd Registry.hooks ctx t = .ok t
  /-- A cancellation runs no end listener, its own or its called process's, and leaves all but the draft's removed
  frames: an empty listener run still writes its chain back (`State.rewriteFrames`). -/
  cancelled : ∀ occurrence t, ∃ frames, Registry.hooks.cancelled ctx occurrence t = .ok { t with draft := { t.draft with frames } }

/-- **The listeners are silent where admission leaves none** (D9): no execution listener, no take listener and no end
listener of the root process, which admission's `listener.*` refusals give, discharge `Unlistened` through Listeners'
own laws. -/
theorem unlistened_of {ctx : Ctx} (executions : ∀ id, ctx.program.executionListeners id = [])
    (takes : ∀ flow record, ctx.program.flow? flow = some record → record.listeners = [])
    (ends : ∀ listener ∈ ctx.program.listeners, listener.event ≠ some "end")
    (called : ∀ process ∈ ctx.program.processes, ∀ listener ∈ process.listeners, listener.event ≠ some "end") : Unlistened ctx where
  listen _ _ _ _ := by rw [Laws.Registry.hooks_listen]; exact Laws.Listeners.listen_silent executions
  take _ _ _ _ := by rw [Laws.Registry.hooks_take]; exact Laws.Listeners.take_silent takes
  processEnd t := by
    unfold processEnd
    split
    · rfl
    · rw [Laws.Registry.hooks_processListen]
      exact Laws.Listeners.rootEnd_silent ends
  cancelled occurrence t := by
    have endless : ∀ (ls : List ExecutionListener), (∀ l ∈ ls, l.event ≠ some "end") → ls.filter (·.event == some "end") = [] :=
      fun ls none => List.filter_eq_nil_iff.mpr fun l m => by simpa using none l m
    have own : (ctx.program.executionListeners occurrence.element).filter (·.event == some "end") = [] := by
      rw [executions]; rfl
    rw [Laws.Registry.hooks_cancelled]
    unfold Feature.Listeners.cancelledEnds Feature.Listeners.calledEnds
    split
    · rename_i frame name process _ resolved
      have member : process ∈ ctx.program.processes := by
        simp only [Registry.listenersHooks, Registry.callProcessOf, Option.bind_eq_some_iff] at resolved
        obtain ⟨_, _, work, _, made⟩ := resolved
        cases resolvedIs : Feature.Work.Call.calledProcess ctx _ work with
        | error => rw [resolvedIs] at made; cases made
        | ok found => rw [resolvedIs] at made; cases made; exact Laws.Work.calledProcess_mem resolvedIs
      have none' := endless _ (called process member)
      refine ⟨(t.rewriteFrames [frame]).draft.frames, ?_⟩
      simp only [none', Feature.Listeners.runAt, bind, Except.bind, own]
      split <;> simp [Laws.State.rewriteFrames_eq]
    · refine ⟨t.draft.frames, ?_⟩
      simp only [bind, Except.bind, own]
      split <;> rfl

/-- `unit` is no join firing's, whose lone completion runs as a unit of its own: a queued token's never is. -/
def Absorbs (ctx : Ctx) (unit : UnitKey) : Prop := ∀ t : State, t.issuing = unit → offerFiring ctx t = false

end Kernel.Proofs.Concurrency.Equal
