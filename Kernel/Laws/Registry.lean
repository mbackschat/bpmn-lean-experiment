module

public import Kernel.Registry
import all Kernel.Registry

/-! # Laws of the registry

Which feature fills each field of the hooks record `Kernel.Registry` registers, so that a proof about `Step.step`,
which takes the hooks as a parameter, reaches the feature that runs. This is the one module that sees the registry's
body ([module table](../../docs/kernel/ARCHITECTURE-SPEC.md#modules-and-build-shape)); a field enters here when a proof
first needs it, one statement per field, never a copy of the record. Nothing executable imports this module.
-/

public section

namespace Kernel.Laws.Registry

open Kernel

/-- Flow arrives at every Gateway. -/
theorem hooks_arriveGateway : Registry.hooks.arriveGateway = Feature.Flow.arriveGateway := by
  simp only [Registry.hooks]

/-- Flow queues every outgoing token. -/
theorem hooks_outflow : Registry.hooks.outflow = Feature.Flow.outflow := by
  simp only [Registry.hooks]

/-- Flow opens the `before` job of every element a token reaches that stands one. -/
theorem hooks_standBefore : Registry.hooks.standBefore = Feature.Flow.standBefore := by
  simp only [Registry.hooks]

/-- Flow picks a completion's flows. -/
theorem hooks_select : Registry.hooks.select = Feature.Flow.select := by
  simp only [Registry.hooks]

/-- Listeners runs a site's listeners, writing as Data does. -/
theorem hooks_listen : Registry.hooks.listen = Feature.Listeners.listen Registry.listenersHooks := by
  simp only [Registry.hooks]

/-- Listeners runs a flow's take listeners, writing as Data does. -/
theorem hooks_take : Registry.hooks.take = Feature.Listeners.take Registry.listenersHooks := by
  simp only [Registry.hooks]

theorem hooks_processListen : Registry.hooks.processListen = Feature.Listeners.processListen Registry.listenersHooks := by
  simp only [Registry.hooks]

/-- Subscriptions evaluates the root's Conditional starts at a root start that begins. -/
theorem hooks_evaluateRoot : Registry.hooks.evaluateRoot = Feature.Subscriptions.evaluateRoot := by
  simp only [Registry.hooks]

/-- Subscriptions offers a take's listener writes. -/
theorem hooks_evaluateTaken : Registry.hooks.evaluateTaken = Feature.Subscriptions.evaluateTaken := by
  simp only [Registry.hooks]

/-- A listener's variable operations are applied by Data. -/
theorem listenersHooks_apply : Registry.listenersHooks.apply = Feature.Data.applyOps := by
  simp only [Registry.listenersHooks]

/-- A listener's own target is Work's. -/
theorem listenersHooks_ownTarget : Registry.listenersHooks.ownTarget = Feature.Work.ownTarget := by
  simp only [Registry.listenersHooks]

/-- The process a listener reads a Call to have called is one the program carries. -/
theorem listenersHooks_calledProcess {ctx : Ctx} {element : ElementId} {process : CalledProcess}
    (called : Registry.listenersHooks.calledProcess ctx element = some process) :
    ∃ header work, Feature.Work.Call.calledProcess ctx header work = .ok process := by
  simp only [Registry.listenersHooks, Registry.callProcessOf] at called
  obtain ⟨⟨header, payload⟩, -, called⟩ := Option.bind_eq_some_iff.mp called
  obtain ⟨work, -, called⟩ := Option.bind_eq_some_iff.mp called
  refine ⟨header, work, ?_⟩
  cases found : Feature.Work.Call.calledProcess ctx header work with
  | error _ => simp [found, Except.toOption] at called
  | ok _ => simp only [found, Except.toOption, Option.some.injEq] at called; rw [called]

/-- A called process's start and end listeners are Listeners'. -/
theorem workHooks_calledListen :
    Registry.workHooks.calledListen = Feature.Listeners.calledListen Registry.listenersHooks := by
  simp only [Registry.workHooks]

/-- A Call's stand of its called process's marked start is Flow's job (R-37). -/
theorem workHooks_standCalled (ctx : Ctx) (start : ElementId) (root : ScopeOccurrenceId) (state : State) :
    Registry.workHooks.standCalled ctx start root state = Feature.Flow.standBefore ctx start none root state := by
  simp only [Registry.workHooks, Registry.standCalled]

/-- A Call opens its called process's starts with Subscriptions' opening. -/
theorem workHooks_openCalled : Registry.workHooks.openCalled = Feature.Subscriptions.openStarts := by
  simp only [Registry.workHooks]

/-- Flow arrives at every Link. -/
theorem hooks_arriveLink : Registry.hooks.arriveLink = Feature.Flow.arriveLink := by
  simp only [Registry.hooks]

/-- Starts arrives at every start Event, with the registry's hooks for firing and payloads. -/
theorem hooks_startValues : Registry.hooks.startValues = Feature.Starts.startValues Registry.startsHooks := by
  simp only [Registry.hooks]

theorem hooks_arriveStart : Registry.hooks.arriveStart = Feature.Starts.arriveStart := by
  simp only [Registry.hooks]

/-- Propagation arrives at every throw Event. -/
theorem hooks_arriveThrow : Registry.hooks.arriveThrow = Feature.Propagation.arriveThrow := by
  simp only [Registry.hooks]

/-- Propagation searches for a catcher with Work's Error-path writes, Data's outward writes of the catch variables and of
a Call's raised outputs, Compensation's drop of the runs an interrupting catcher removes, its record of the handler
running in a context and the innermost level an Error exit compensates first. -/
theorem hooks_raise : Registry.hooks.raise = Feature.Propagation.raise
    { mappedErrorOutputs := Feature.Work.mappedErrorOutputs Feature.Data.writeOutputs
      writeCaught := fun ctx scope writes state =>
        Feature.Data.writeOutputs ctx scope writes { rule := .outward, source := state.scopeSource scope } state
      callOutputs := Feature.Work.raisedCallOutputs Feature.Data.writeOutputs
      dropRuns := Feature.Compensation.dropWithin
      handlerRecord := Feature.Compensation.runningRecord
      handlerFailed := Feature.Compensation.handlerFailed
      exitRetained := Feature.Compensation.exitRetained
      standBefore := Feature.Flow.standBefore } := by
  simp only [Registry.hooks, Registry.propagationHooks]

/-- Flow stands the job a marked boundary's firing stands (R-37). -/
theorem subscriptionsHooks_standBefore : Registry.subscriptionsHooks.standBefore = Feature.Flow.standBefore := by
  simp only [Registry.subscriptionsHooks]

/-- Scopes enters every Scope. -/
theorem hooks_enterSubProcess : Registry.hooks.enterSubProcess = Feature.Scopes.enterSubProcess := by
  simp only [Registry.hooks]

/-- Scopes begins every entered Scope's start. -/
theorem hooks_behaveSubProcess : Registry.hooks.behaveSubProcess = Feature.Scopes.behaveSubProcess := by
  simp only [Registry.hooks]

/-- Subscriptions opens what every begun occurrence's entry created. -/
theorem hooks_openRoot : Registry.hooks.openRoot = Feature.Subscriptions.openRoot := by
  simp only [Registry.hooks]

theorem hooks_openBegun : Registry.hooks.openBegun = Feature.Subscriptions.openBegun := by
  simp only [Registry.hooks]

/-- Work opens an Activity's own Timers. -/
theorem hooks_openTimers : Registry.hooks.openTimers = Feature.Work.openTimers Registry.workHooks := by
  simp only [Registry.hooks]

/-- Subscriptions evaluates the Conditionals a begin opened. -/
theorem hooks_evaluateBegun : Registry.hooks.evaluateBegun = Feature.Subscriptions.evaluateBegun := by
  simp only [Registry.hooks]

/-- Scopes completes every idle Scope. -/
theorem hooks_completeScope : Registry.hooks.completeScope = Feature.Scopes.completeScope := by
  simp only [Registry.hooks]

/-- Listeners runs a cancelled occurrence's end listeners. -/
theorem hooks_cancelled : Registry.hooks.cancelled = Feature.Listeners.cancelledEnds Registry.listenersHooks := by
  simp only [Registry.hooks]

/-- Subscriptions finds the item every delivery fires. -/
theorem hooks_delivered : Registry.hooks.delivered = Feature.Subscriptions.delivered := by
  simp only [Registry.hooks]

/-- Starts fires the root starts of every start input. -/
theorem hooks_startsFired : Registry.hooks.startsFired = Feature.Starts.startsFired Registry.startsHooks := by
  simp only [Registry.hooks]

/-- Work completes every User Task. -/
theorem hooks_completeUserTask : Registry.hooks.completeUserTask = Feature.Work.completeUserTask Feature.Data.writeOutputs := by
  simp only [Registry.hooks]

/-- Work takes every User Task update. -/
theorem hooks_updateUserTask : Registry.hooks.updateUserTask = Feature.Work.updateUserTask := by
  simp only [Registry.hooks]

/-- Work takes every effect result. -/
theorem hooks_effectResult :
    Registry.hooks.effectResult = Feature.Work.effectResult Feature.Data.applyOpsAt Feature.Data.writeOutputs := by
  simp only [Registry.hooks]

/-- Work retries every incident. -/
theorem hooks_retryIncident : Registry.hooks.retryIncident = Feature.Work.retryIncident := by
  simp only [Registry.hooks]

/-- Work cancels every incident's process. -/
theorem hooks_cancelIncidentProcess : Registry.hooks.cancelIncidentProcess = Feature.Work.cancelIncidentProcess := by
  simp only [Registry.hooks]

/-- Subscriptions sets every job's retries. -/
theorem hooks_setJobRetries : Registry.hooks.setJobRetries = Feature.Subscriptions.setJobRetries := by
  simp only [Registry.hooks]

/-- Subscriptions disarms every completing occurrence. -/
theorem hooks_leave : Registry.hooks.leave = Feature.Subscriptions.leave := by
  simp only [Registry.hooks]

/-- Subscriptions offers every write. -/
theorem hooks_written : Registry.hooks.written = Feature.Subscriptions.offerWrites := by
  simp only [Registry.hooks]

/-- Compensation retains every completion's record. -/
theorem hooks_completed : Registry.hooks.completed = Feature.Compensation.completed := by
  simp only [Registry.hooks]

/-- Compensation runs every queued trigger. -/
theorem hooks_compensate : Registry.hooks.compensate = Feature.Compensation.compensate := by
  simp only [Registry.hooks]

/-- Compensation runs a run's readiness work (DC30). -/
theorem hooks_compensationReady : Registry.hooks.compensationReady = Feature.Compensation.ready := by
  simp only [Registry.hooks]

/-- Compensation releases every completed handler's context. -/
theorem hooks_handlerCompleted : Registry.hooks.handlerCompleted = Feature.Compensation.handlerCompleted := by
  simp only [Registry.hooks]

/-- Compensation decides every handler left without completing. -/
theorem hooks_handlerEnded : Registry.hooks.handlerEnded = Feature.Compensation.handlerEnded := by
  simp only [Registry.hooks]

/-- Work enters every Event's frame. -/
theorem hooks_enterEvent : Registry.hooks.enterEvent = Feature.Work.enterEvent := by
  simp only [Registry.hooks]

/-- Subscriptions opens every catch Event's own item. -/
theorem hooks_openCatch : Registry.hooks.openCatch = Feature.Subscriptions.openCatch := by
  simp only [Registry.hooks]

/-- Subscriptions behaves as every catch Event. -/
theorem hooks_behaveCatch : Registry.hooks.behaveCatch = Feature.Subscriptions.behaveCatch := by
  simp only [Registry.hooks]

/-- Flow says which Gateway's begin opens arms. -/
theorem hooks_opensArms : Registry.hooks.opensArms = Feature.Flow.opensArms := by
  simp only [Registry.hooks]

/-- Work answers every delivery to an Activity. -/
theorem hooks_triggerActivity :
    Registry.hooks.triggerActivity = Feature.Work.triggerActivity Registry.workHooks Feature.Data.writeOutputs := by
  simp only [Registry.hooks]

/-- Subscriptions fires every other item. -/
theorem hooks_trigger : Registry.hooks.trigger = Feature.Subscriptions.trigger Registry.subscriptionsHooks := by
  simp only [Registry.hooks]

/-- Work returns from every called instance. -/
theorem hooks_completeCall : Registry.hooks.completeCall = Feature.Work.completeCall Registry.workHooks Feature.Data.writeOutputs := by
  simp only [Registry.hooks]

/-- Multi-Instance completes every idle body. -/
theorem hooks_completeBody : Registry.hooks.completeBody = Feature.MultiInstance.completeBody := by
  simp only [Registry.hooks]

/-- Work enters every Activity that begins, writing a User Task's properties through Data. -/
theorem hooks_enterActivity :
    Registry.hooks.enterActivity = Feature.Work.enterActivity Feature.Data.writeOutputs := by
  simp only [Registry.hooks]

/-- Work runs every entered Activity's behaviour, with the registry's decision runner. -/
theorem hooks_behaveActivity :
    Registry.hooks.behaveActivity = Feature.Work.behaveActivity Registry.workHooks Feature.Data.writeOutputs := by
  simp only [Registry.hooks]

/-- Multi-Instance enters every body that begins. -/
theorem hooks_enterBody : Registry.hooks.enterBody = Feature.MultiInstance.enterBody := by
  simp only [Registry.hooks]

/-- Multi-Instance begins every entered body's instances. -/
theorem hooks_behaveBody : Registry.hooks.behaveBody = Feature.MultiInstance.behaveBody := by
  simp only [Registry.hooks]

/-- Multi-Instance records every instance's completion. -/
theorem hooks_instanceCompleted : Registry.hooks.instanceCompleted = Feature.MultiInstance.instanceCompleted := by
  simp only [Registry.hooks]

/-- Multi-Instance counts an instance raised away. -/
theorem hooks_instanceEnded : Registry.hooks.instanceEnded = Feature.MultiInstance.instanceEnded := by
  simp only [Registry.hooks]

/-- Data applies every write. -/
theorem hooks_writeOutputs : Registry.hooks.writeOutputs = Feature.Data.writeOutputs := by
  simp only [Registry.hooks]

/-- Data removes every variable. -/
theorem hooks_removeVariables : Registry.hooks.removeVariables = Feature.Data.removeVariables := by
  simp only [Registry.hooks]

/-- Subscriptions decides how every catch trigger catches a raised event. -/
theorem hooks_catches : Registry.hooks.catches = Feature.Subscriptions.catches := by
  simp only [Registry.hooks]

/-- Scopes reads every Event Sub-Process's start and declared flag, and Subscriptions decides whether it interrupts. -/
theorem hooks_eventStart : Registry.hooks.eventStart = fun payload => (Feature.Scopes.eventStart payload).map
    fun (start, declared) => (start, Feature.Subscriptions.startInterrupts start declared) := by
  funext payload
  simp only [Registry.hooks, Registry.startReading]

end Kernel.Laws.Registry
