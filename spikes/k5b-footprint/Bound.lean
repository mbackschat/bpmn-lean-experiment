module

public import Needs
public import EqualBound
public import Kernel.Proofs.Former.Calls
public import Kernel.Proofs.Concurrency.Removal
import all Needs
import all EqualBound
import all Mixed
import all Crosses
import all Breaks
import all Kernel.State
import all Kernel.Laws.State
import all Kernel.Laws.Step
import all Kernel.Step
import all Kernel.Step.Commit
import all Kernel.Laws.Step.Commit

/-! # Spike (K5b, second trial): what the grid must carry besides

`calls_mixed` carries `CallsFormed` along the grid, so `CalledOnce` holds at every state of it. `VarsBound` cannot be carried the way every
other property is: the frame record asks it across any pair of states its clauses relate, and no clause reads the variables
(`varsBound_unframed`). Every operation that writes scope occurrences or bindings keeps it, the commit included, so one clause more is all
that is missing. `exposedApart_of` says what is left of `ExposedApart` once the scope tree is read off the invariant. -/

@[expose] public section

namespace K5bGeneral

open Kernel Kernel.Laws.State Kernel.Laws.Step Kernel.Proofs.Frame K5bMixed Kernel.Proofs.Concurrency.Equal

/-! ## Called instances -/

theorem formed_unqueues : Unqueues Proofs.Former.Formed := fun program s unit held =>
  ⟨unqueue_wellFormed held.1 unit, (Proofs.Former.callsFormed_stepAlongside program).unqueue s unit held.1 held.2⟩

/-- **One unit of the grid keeps the lane of called instances.** -/
theorem calls_mixed {ctx : Ctx} {unit : UnitKey} {s t : State} (held : Proofs.Former.Formed ctx.program s) (between : Between s)
    (step : MixedStep Registry.hooks ctx unit s t) : Proofs.Former.Formed ctx.program t :=
  have phases := Proofs.Former.formed_phases Proofs.Step.phases
  (mixedStep_carries Proofs.Step.formed_contract phases.toClosurePhases Proofs.State.stateFacts
    (Laws.Step.complete_keeps Proofs.Step.formed_contract phases.toBodyPhases (Proofs.Former.callsFormed_pipelinePhases Proofs.Step.pipelinePhases) Proofs.State.stateFacts)
    Proofs.Step.registered_framing (fun _ _ held => held.1) formed_unqueues held between step).1

/-! ## Bindings -/

/-- **No frame record holds of `VarsBound`**: its clauses relate a fresh instance to the same state without bindings. -/
theorem varsBound_unframed (program : Program) : ¬ FrameAlongside program VarsBound := fun side => by
  have gone := side.frame (State.initial "i" [] none) { State.initial "i" [] none with variables := ∅ } .same (initial_bound "i" [] none) State.root
    (by simp only [State.initial, Std.ExtTreeMap.mem_insert]; exact .inl Std.ReflCmp.compare_self)
  exact Std.ExtTreeMap.not_mem_empty gone

/-- What the clause would say, and what it gives. -/
def Bounds (s t : State) : Prop := ∀ x, x ∈ s.variables → x ∈ t.variables

theorem varsBound_transfers {s t : State} (moved : Unmoved s t) (bounds : Bounds s t) (bound : VarsBound s) : VarsBound t :=
  bound.grow (fun _ h => moved.scopeMap ▸ h) bounds

theorem advanceCounters_bound (r : Issue → Issue) (next : Std.ExtTreeMap ClaimSlot Nat compare) (renamed : State) :
    (Step.advanceCounters r next renamed).scopeMap = renamed.scopeMap ∧ (Step.advanceCounters r next renamed).variables = renamed.variables := by
  unfold Step.advanceCounters
  rw [Std.ExtTreeMap.foldl_eq_foldl_toList]
  refine foldl_holds (Q := fun s : State => s.scopeMap = renamed.scopeMap ∧ s.variables = renamed.variables) _ (fun state x _ held => ?_) _ ⟨rfl, rfl⟩
  obtain ⟨slot, ordinal⟩ := x
  cases slot <;> dsimp only <;> (try split) <;> exact held

/-- **The commit keeps it.** -/
theorem runOrder_bound {program : Program} {start s after : State} {log : Step.RunLog} (formed : WellFormed program s) (bound : VarsBound s) (counted : CountersFrom start s)
    (batches : s.batchSignals = [] ∧ s.batchTokens = [] ∧ s.batchIntents = []) (made : Step.orderJournal program.options.branchSchedule start (.ok (s, log)) = .ok after) :
    VarsBound after := by
  have ordered_bound : VarsBound (Laws.Step.ordered log s) := bound.grow (fun _ h => h) fun _ h => mem_durableVariables.mpr h
  have keyed : ScopesKeyed (Laws.Step.ordered log s).scopeMap := formed.distinct.scopesKeyed
  rcases compact_cases (orderJournal_spec formed counted batches made) with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact ordered_bound
  · have same := advanceCounters_bound (commitRenaming program.options.branchSchedule start log (Laws.Step.ordered log s)) (Step.assign program.options.branchSchedule start log (Laws.Step.ordered log s)).2
      (renameState (commitRenaming program.options.branchSchedule start log (Laws.Step.ordered log s)) (commitPositioning program.options.branchSchedule start log (Laws.Step.ordered log s))
        (commitRekey program.options.branchSchedule start log (Laws.Step.ordered log s)) (Laws.Step.ordered log s))
    exact (renameState_bound ordered_bound keyed _ _ _).frame same.1 same.2

/-! ## Where a removal reaches -/

/-- **`ExposedApart` is what the account exposes**: where every place of the other unit's work lies in a standing scope occurrence as the
scope tree places it, a removal reaches it only as its region may remove its element, so all that is left is that the other's account
exposes the element of each place its effect names. -/
theorem exposedApart_of {program : Program} {s : State} (il : Laws.IL.ILNested program) (nested : NestedKey program s) (distinct : Distinct s)
    {own other : Laws.Flow.Account} {e e' : Proofs.Concurrency.Bridge.Effect}
    (placed : ∀ place, e'.places place → (program.element? place.element).isSome = true ∧ ∃ holder ∈ s.scopes, holder.id = place.scope ∧ PlacedIn program holder place.element)
    (exposed : ∀ place, e'.places place → other.exposed place.element) :
    Proofs.Concurrency.Bridge.ExposedApart program (Proofs.Concurrency.Removal.RunRemoves program s) own other e e' :=
  fun _region _removed place _ _ bounded lies reached =>
    have ⟨known, _, held, at_, inside⟩ := placed place lies
    ⟨place.element, exposed place lies, .removes (Proofs.Concurrency.Removal.removes_of_run il nested distinct bounded held at_ inside known reached)⟩

end K5bGeneral
