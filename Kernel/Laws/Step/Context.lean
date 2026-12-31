module

public import Kernel.Laws.Hooks
public import Kernel.Laws.Step.Offer
public import Kernel.Laws.Step.Order
public import Kernel.Laws.Step.Ran
import all Kernel.Step.Context

/-! # Laws of the step function: the context a step gives its closure

The context `Step.step` builds runs the step's program, so an invariant relative to the program (`Laws.State.WellFormed`)
passes through the closure (`inputCtx_program`); it answers what the hooks record
(`inputCtx_queries`); and under `orderInvariant` it reads no before-state and no unit that ran (`settleCtx_orderInvariant`).
This is the one module that sees `Kernel.Step.Context`'s bodies. Nothing executable imports it.
-/

public section

namespace Kernel.Laws.Step

open Kernel Kernel.Step

/-- `Step.withTakeOrder` changes nothing of the context but its take order. -/
theorem withTakeOrder_cases (ctx : Ctx) (before : Option State) (chain : TakeOrder)
    (resumed : State → Option Occurrence) :
    ∃ order, withTakeOrder ctx before chain resumed = { ctx with takeOrder := order } := by
  unfold withTakeOrder
  split
  · exact ⟨ctx.takeOrder, rfl⟩
  · exact ⟨ctx.takeOrder, rfl⟩
  · exact ⟨_, rfl⟩

theorem withTakeOrder_program (ctx : Ctx) (before : Option State) (chain : TakeOrder)
    (resumed : State → Option Occurrence) : (withTakeOrder ctx before chain resumed).program = ctx.program := by
  obtain ⟨_, same⟩ := withTakeOrder_cases ctx before chain resumed
  rw [same]

/-- Under `orderInvariant` the closure context reads no before-state: `Step.withTakeOrder` keeps the issuer context. -/
theorem inputCtx_orderInvariant {hooks : Hooks} {program : Program} {before : Option State} {input : Input}
    (invariant : program.options.branchSchedule = .orderInvariant) :
    inputCtx hooks program before input = inputCtx hooks program none input := by
  cases input <;> simp only [inputCtx, withTakeOrder, issuerContext, context, invariant]

theorem inputCtx_program {hooks : Hooks} {program : Program} {before : Option State} {input : Input} :
    (inputCtx hooks program before input).program = program := by
  cases input <;> simp only [inputCtx, withTakeOrder_program, issuerContext, context]

/-- Under `orderInvariant` a unit's body reads an input's closure context as it stands, whatever ran before it (DC16). -/
theorem settleCtx_orderInvariant {hooks : Hooks} {program : Program} {input : Input} {log : RunLog} {state : State}
    (invariant : program.options.branchSchedule = .orderInvariant) :
    settleCtx (inputCtx hooks program none input) log state = inputCtx hooks program none input := by
  unfold settleCtx unitCtx
  rw [inputCtx_program, invariant, issuerOrder_orderInvariant, issueRanks_orderInvariant, scheduledRuns_orderInvariant,
    oneAtATime_orderInvariant]
  cases input <;> simp only [inputCtx, withTakeOrder, issuerContext, context, invariant]

/-- **Under `orderInvariant` a called instance's name decides no refusal before the commit**: every name fits the context a
unit's body runs in, whatever ran before it, so no body's outcome depends on the activations issued so far
(`Kernel.Feature.Work.Call.invoke`, the one reader of `Ctx.nameFits`); `Step.boundIdentities` refuses the committed name. -/
theorem nameFits_orderInvariant {ctx : Ctx} (invariant : ctx.program.options.branchSchedule = .orderInvariant) (log : RunLog)
    (runs : ParkedIndex) (state : State) (name : InstanceName) (bound : Nat) :
    (unitCtx ctx log runs).nameFits state name bound = true :=
  Laws.Hooks.nameFits_open (by simp only [invariant, oneAtATime_orderInvariant]) state name bound

theorem context_program (hooks : Hooks) (program : Program) : (context hooks program).program = program := by
  simp only [context]

theorem issuerContext_program (hooks : Hooks) (program : Program) (issuer : Option Issuer) (answers : Answers) :
    (issuerContext hooks program issuer answers).program = program := by
  simp only [issuerContext, context]

/-- The context `Step.step` gives every hook answers how a catch trigger catches and an Event Sub-Process's start as the
hooks record. -/
theorem inputCtx_queries (hooks : Hooks) (program : Program) (before : Option State) (input : Input) :
    (inputCtx hooks program before input).catches = hooks.catches ∧
      (inputCtx hooks program before input).eventStart = hooks.eventStart := by
  have kept : ∀ (ctx : Ctx) chain resumed, (withTakeOrder ctx before chain resumed).catches = ctx.catches ∧
      (withTakeOrder ctx before chain resumed).eventStart = ctx.eventStart := fun ctx chain resumed => by
    obtain ⟨_, same⟩ := withTakeOrder_cases ctx before chain resumed
    rw [same]
    exact ⟨rfl, rfl⟩
  cases input <;> simp only [inputCtx, kept, issuerContext, context, and_self]

/-- The context `Step.step` gives every hook evaluates as the issuer context of some issuer and answers. -/
theorem inputCtx_evaluate (hooks : Hooks) (program : Program) (before : Option State) (input : Input) :
    ∃ issuer answers, (inputCtx hooks program before input).evaluate = (issuerContext hooks program issuer answers).evaluate := by
  have kept : ∀ (ctx : Ctx) chain resumed, (withTakeOrder ctx before chain resumed).evaluate = ctx.evaluate :=
    fun ctx chain resumed => by
      obtain ⟨_, same⟩ := withTakeOrder_cases ctx before chain resumed
      rw [same]
  refine ⟨(inputHead input).2.2.2.1, inputAnswers input, ?_⟩
  cases input <;> simp only [inputCtx, kept, issuerContext, context]

/-- An issuer context reads an Event Sub-Process's start as the hooks record, and evaluates as they do for its issuer,
with its answers set. -/
theorem issuerContext_queries (hooks : Hooks) (program : Program) (issuer : Option Issuer) (answers : Answers) :
    (issuerContext hooks program issuer answers).eventStart = hooks.eventStart ∧
      (issuerContext hooks program issuer answers).evaluate = fun reads => hooks.evaluate issuer { reads with answers } := by
  simp only [issuerContext, context, and_self]

/-- `Step.timerItem?` restated: a Timer or job firing's item is its deadline's, its job's, or its Timer's. -/
theorem timerItem?_eq {ctx : Ctx} {state : State} {occurrence : OccurrenceRef} :
    timerItem? ctx state occurrence =
      ((item? ctx state occurrence (·.deadlineMs) <|> item? ctx state occurrence (·.job)) <|>
        item? ctx state occurrence (·.timer)) := by
  unfold timerItem?; rfl

/-- `Step` calls a scope occurrence a compensation handler's context (`scopeRole`) exactly when the running-context
index finds a run holding it (`Compensations.held`, read as the runs' content by `held_any`). -/
theorem scopeRole_handler {state : State} {scope : ScopeOccurrenceId} :
    scopeRole state scope = .compensationHandler ↔ state.slots.compensation.held scope = true := by
  rw [Laws.Hooks.scopeRole_def]
  dsimp only
  split
  · simp_all
  · split <;> simp_all

/-- `Step` calls a scope occurrence a Multi-Instance instance's (`scopeRole`) exactly as the list reader the
running-scope index replaced did, written out below, for a state whose runs are coherent and owned, as `WellFormed` holds
them (`SlotsSettled.coherent`, `Laws.State.WellFormed.bodiesOwned`): the index lists exactly the running instances
(`Laws.State.Coherent.contains_eq`), and the owner of an instance's parent keys its run (`Laws.State.instanceRunning_eq`). -/
theorem scopeRole_eq {state : State} (coherent : ∀ run ∈ state.slots.multiInstances, Laws.State.Coherent run)
    (owned : Laws.State.BodiesOwned (fun body => (state.scopeOf? body).bind (·.occurrence)) state.slots.multiInstanceMap)
    (scope : ScopeOccurrenceId) :
    scopeRole state scope =
      let ownedByInstance := (((state.scopeOf? scope).bind (·.occurrence)).bind state.occurrence?).any fun owner =>
        owner.continuation.body?.isSome
      if state.slots.compensation.held scope then .compensationHandler
      else if ownedByInstance || state.slots.multiInstances.any (fun run => run.instances.any (·.runningIn? == some scope)) then .multiInstanceInstance
      else .ordinary := by
  have same : Kernel.instanceRunning (fun body => (state.scopeOf? body).bind (·.occurrence))
      state.slots.multiInstanceMap scope =
      state.slots.multiInstances.any (fun run => run.instances.any (·.runningIn? == some scope)) := by
    rw [Laws.State.instanceRunning_eq coherent owned scope, Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    exact exists_congr fun run => and_congr_right fun member => by
      rw [(coherent run member).contains_eq scope]
  rw [Laws.Hooks.scopeRole_def, same]

end Kernel.Laws.Step
