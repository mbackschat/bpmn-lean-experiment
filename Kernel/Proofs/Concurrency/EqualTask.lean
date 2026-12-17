module

public import Kernel.Proofs.Concurrency.EqualBegin
public import Kernel.Laws.State.Attached
public import Kernel.Laws.Step.Stale
import all Kernel.State
import all Kernel.State.Busy
import all Kernel.State.Removal
import all Kernel.Hooks
import all Kernel.IL.Types.Work
import all Kernel.Step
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
  ((s.withoutRecord occurrence.id).emit [out] occurrence.scope).recordEnd (s.keyOf occurrence) .completed

/-- A write changes the variables and the write log alone. -/
theorem writeOutputs_shape {ctx : Ctx} {base : ScopeOccurrenceId} {writes : List (String × Value)} {s t : State}
    (ran : Registry.hooks.writeOutputs ctx base writes .outward s = .ok t) :
    ∃ variables log, t = { s with variables, writes := log } := by
  rw [Laws.Registry.hooks_writeOutputs] at ran
  unfold Feature.Data.writeOutputs at ran
  induction writes generalizing s with
  | nil => cases ran; exact ⟨_, _, rfl⟩
  | cons entry rest ih =>
    rw [List.foldlM_cons] at ran
    obtain ⟨mid, one, ran⟩ := Laws.Step.bind_ok ran
    obtain ⟨name, value⟩ := entry
    rw [write_landing] at one
    cases lands : landing ctx base name s with
    | error e => rw [lands] at one; cases one
    | ok target =>
      rw [lands] at one
      cases one
      obtain ⟨variables, log, rfl⟩ := ih ran
      exact ⟨variables, log, by simp only [setVariable_eq]⟩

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
    have settled := formed.settled.bodies (run.toRun _) (by rw [multiInstances_eq, mem_multiInstanceList]; simpa using found)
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

/-- `unit` is no join firing's, whose lone completion runs as a unit of its own: a queued token's never is. -/
def Absorbs (ctx : Ctx) (unit : UnitKey) : Prop := ∀ t : State, t.issuing = unit → offerFiring ctx t = false

end Kernel.Proofs.Concurrency.Equal
