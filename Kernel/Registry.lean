module

public import Kernel.Feature.Listeners
public import Kernel.Feature.Data
public import Kernel.Feature.Decision
public import Kernel.Feature.Flow
public import Kernel.Feature.Work
public import Kernel.Feature.Compensation
public import Kernel.Feature.MultiInstance
public import Kernel.Feature.Propagation
public import Kernel.Feature.Scopes
public import Kernel.Feature.Subscriptions
public import Kernel.Feature.Subscriptions.Delivery
public import Kernel.Feature.Starts
public import Kernel.Feature.Correlation

/-! # Registry: the hooks record the features fill. Only `Kernel.Run` imports it. -/

public section

namespace Kernel.Registry

/-- What Starts reaches of Subscriptions: whether a trigger fires a start, and a Message payload's bindings. -/
def startsHooks : Feature.Starts.StartsHooks :=
  { fires := Feature.Subscriptions.fires, payloadBindings := Feature.Subscriptions.payloadBindings }

/-- What Subscriptions reaches of Correlation and Flow: the recheck of a Message firing's correlation, and the job a
marked boundary's firing stands. -/
def subscriptionsHooks : Feature.Subscriptions.SubscriptionsHooks :=
  { correlationAccepts := Feature.Correlation.correlationAccepts, standBefore := Feature.Flow.standBefore }

/-- What Propagation's catcher search reaches of the others: Work's Error-path writes, Data's outward writes of the catch
variables and of a Call's raised outputs, Compensation's drop of the runs an interrupting catcher removes its record
of the handler running in a context and what that handler's failure names, and Flow's job a marked caught boundary
stands (R-37). -/
def propagationHooks : Feature.Propagation.PropagationHooks :=
  { mappedErrorOutputs := Feature.Work.mappedErrorOutputs Feature.Data.writeOutputs
    writeCaught := fun ctx scope writes state =>
      Feature.Data.writeOutputs ctx scope writes { rule := .outward, source := state.scopeSource scope } state
    callOutputs := Feature.Work.raisedCallOutputs Feature.Data.writeOutputs
    dropRuns := Feature.Compensation.dropWithin
    handlerRecord := Feature.Compensation.runningRecord
    exitRetained := Feature.Compensation.exitRetained
    handlerFailed := Feature.Compensation.handlerFailed
    standBefore := Feature.Flow.standBefore }

/-- The process the Call `element` calls, none for an element that calls none. -/
def callProcessOf (ctx : Ctx) (element : ElementId) : Option CalledProcess :=
  ((ctx.program.element? element).bind (·.activity?)).bind fun (header, payload) =>
    payload.work.call?.bind fun work => (Feature.Work.Call.calledProcess ctx header work).toOption

/-- What Listeners reaches of Data, its applier of variable operations and a script's bindings, and of Work, a
listener's own target and a Call's called process. -/
def listenersHooks : Feature.Listeners.ListenersHooks :=
  { apply := Feature.Data.applyOps, ownTarget := Feature.Work.ownTarget, bindings := Feature.Data.scriptBindings
    calledProcess := callProcessOf }

/-- `WorkHooks.standCalled`: Flow stands the called process's start as its `asyncBefore` job in the called root (R-37). -/
def standCalled (ctx : Ctx) (start : ElementId) (root : ScopeOccurrenceId) (state : State) : Outcome :=
  Feature.Flow.standBefore ctx start none root state

/-- What Work reaches of its sub-features: Decision's tables, Correlation's API criteria, a Message payload's bindings,
a called process's end listeners, the opening of its called root's Event Sub-Process starts, and the stand of its
marked start (`standCalled`). -/
def workHooks : Feature.Work.WorkHooks :=
  { runDecision := Feature.Decision.runDecision, criteriaHold := Feature.Correlation.criteriaHold
    payloadBindings := Feature.Subscriptions.payloadBindings
    timeoutDetail := Feature.Subscriptions.timeoutDetail
    calledListen := Feature.Listeners.calledListen listenersHooks
    openCalled := Feature.Subscriptions.openStarts
    standCalled := standCalled }

/-- `Hooks.eventStart`: Scopes reads an Event Sub-Process's start and declared flag; Subscriptions decides whether that
start interrupts. -/
def startReading : ScopePayload → Option (Subscription × Bool) := fun payload =>
  (Feature.Scopes.eventStart payload).map fun (start, declared) =>
    (start, Feature.Subscriptions.startInterrupts start declared)

def hooks : Hooks :=
  { arriveStart := Feature.Starts.arriveStart
    startValues := Feature.Starts.startValues startsHooks
    enterActivity := Feature.Work.enterActivity Feature.Data.writeOutputs
    openTimers := Feature.Work.openTimers workHooks
    behaveActivity := Feature.Work.behaveActivity workHooks Feature.Data.writeOutputs
    enterBody := Feature.MultiInstance.enterBody, behaveBody := Feature.MultiInstance.behaveBody
    enterSubProcess := Feature.Scopes.enterSubProcess, behaveSubProcess := Feature.Scopes.behaveSubProcess
    opensArms := Feature.Flow.opensArms, arriveGateway := Feature.Flow.arriveGateway
    arriveLink := Feature.Flow.arriveLink, enterEvent := Feature.Work.enterEvent
    openCatch := Feature.Subscriptions.openCatch, behaveCatch := Feature.Subscriptions.behaveCatch
    arriveThrow := Feature.Propagation.arriveThrow
    completeScope := Feature.Scopes.completeScope
    completeCall := Feature.Work.completeCall workHooks Feature.Data.writeOutputs
    completeBody := Feature.MultiInstance.completeBody
    completeUserTask := Feature.Work.completeUserTask Feature.Data.writeOutputs, updateUserTask := Feature.Work.updateUserTask
    effectResult := Feature.Work.effectResult Feature.Data.applyOpsAt Feature.Data.writeOutputs
    retryIncident := Feature.Work.retryIncident
    cancelIncidentProcess := Feature.Work.cancelIncidentProcess
    setJobRetries := Feature.Subscriptions.setJobRetries
    triggerActivity := Feature.Work.triggerActivity workHooks Feature.Data.writeOutputs
    trigger := Feature.Subscriptions.trigger subscriptionsHooks
    openBegun := Feature.Subscriptions.openBegun
    evaluateBegun := Feature.Subscriptions.evaluateBegun, evaluateTaken := Feature.Subscriptions.evaluateTaken
    openRoot := Feature.Subscriptions.openRoot, evaluateRoot := Feature.Subscriptions.evaluateRoot
    raise := Feature.Propagation.raise propagationHooks
    compensate := Feature.Compensation.compensate
    compensationReady := Feature.Compensation.ready
    leave := Feature.Subscriptions.leave
    written := Feature.Subscriptions.offerWrites
    select := Feature.Flow.select, listen := Feature.Listeners.listen listenersHooks, take := Feature.Listeners.take listenersHooks, cancelled := Feature.Listeners.cancelledEnds listenersHooks, processListen := Feature.Listeners.processListen listenersHooks
    writeOutputs := Feature.Data.writeOutputs
    removeVariables := Feature.Data.removeVariables
    completed := Feature.Compensation.completed
    outflow := Feature.Flow.outflow
    standBefore := Feature.Flow.standBefore
    instanceCompleted := Feature.MultiInstance.instanceCompleted
    instanceEnded := Feature.MultiInstance.instanceEnded
    handlerCompleted := Feature.Compensation.handlerCompleted
    handlerEnded := Feature.Compensation.handlerEnded
    -- The evaluators read no issuer: admission refuses JUEL's readers of it (`expression.juel.engineContext`,
    -- `expression.juel.function`).
    evaluate := fun _ => Feature.Data.evaluate
    -- A structured value's leaves and keys are read by the same evaluator.
    construct := fun _ => Feature.Data.construct Feature.Data.evaluate
    catches := Feature.Subscriptions.catches
    competes := Feature.Subscriptions.competes
    correlates := Feature.Correlation.correlates
    startsFired := Feature.Starts.startsFired startsHooks
    delivered := Feature.Subscriptions.delivered
    eventStart := startReading }

end Kernel.Registry
