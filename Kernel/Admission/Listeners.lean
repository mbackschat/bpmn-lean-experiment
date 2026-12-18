module

public import Kernel.IL.Types

/-! # Admission of CIB execution listeners. A refusal carries a stable code.

The kernel runs no listener, so every one is refused under every profile. A site CIB treats apart from a plain element's
start and end names its own code, so each can be admitted on its own. The standards profile refuses every listener
permanently, since BPMN 2.0.2 has none.
-/

public section

namespace Kernel.Admission.Listeners

/-- What decides the refusal of a holder's listeners besides the listeners themselves: whether the holder is a process;
whether it is a Sequence Flow whose source, an element or a boundary Event, leaves by an `asyncAfter` job, so that CIB
runs its listeners in that job; whether it is a Sequence Flow whose source is a Multi-Instance element, which leaves by
its body; both leave a token that names no element occurrence (`Feature.Flow.leaveSource`), whose activation a take
listener's raise would name (R-18); whether it is a Sub-Process holding an Error Event Sub-Process, which CIB lets catch what the Sub-Process's own end
listener raises; whether the element has a compensation handler, whose subscription CIB creates before the end
listeners run; and whether an Error path maps the element's outputs (CIB-EXT-0016), which a catch writes before the
kernel runs the end listeners of the element it cancels, where CIB runs them first (CIB-LIM-0191); and whether an End
Event that interrupts a flow scope enclosing the element can cancel it, whose end listeners CIB runs before that End
Event's own listeners and the kernel after them (CIB-LIM-0193). -/
structure Site where
  process : Bool := false
  behindJob : Bool := false
  multiInstanceSource : Bool := false
  ownErrorHandler : Bool := false
  compensated : Bool := false
  interruptedOutputs : Bool := false
  flowScopeInterrupted : Bool := false

/-- Whether a `camunda:script` selects the listener's implementation. -/
def runsScript (listener : ExecutionListener) : Bool :=
  match listener.implementation with
  | some (.script _) => true
  | some (.handler _) => false
  | none => false

/-- The refusal of a handler listener's attribute, read as a Service Task's declared implementation is
(`Admission.Work.declaredImplementation`): a blank text, which names no handler; one over `Bounds.textBytes`, which would
not fit the host's identifiers; the `externalTask` family, which no listener declares; `camunda:field` injections, which
the host contract does not carry (as `work.field`); and a delegate token a declared name shadows (`delegateRoot`,
CIB-LIM-0017). -/
def handlerRefusal (bounds : Bounds) (delegateRoot : Option String → Option String) (handler : ListenerHandler) :
    Option String :=
  if handler.text.toList.all (· ≤ ' ') then some "listener.execution.blankHandler"
  else if handler.text.utf8ByteSize > bounds.textBytes then some "listener.execution.handlerTooLong"
  else if handler.family == .externalTask then some "listener.execution.externalTask"
  else if !handler.fields.isEmpty then some "listener.execution.field"
  else delegateRoot handler.delegateRoot

/-- The handler refusal of a listener, if a handler implements it. -/
def listenerHandlerRefusal (bounds : Bounds) (delegateRoot : Option String → Option String) (listener : ExecutionListener) :
    Option String :=
  match listener.implementation with
  | some (.handler handler) => handlerRefusal bounds delegateRoot handler
  | some (.script _) => none
  | none => none

/-- The refusal of the `listeners` of one holder at `site`: a script listener first, wherever it stands, then a handler's
attribute (`handlerRefusal`), then a process's, a flow's behind a job or from a Multi-Instance element, an end listener whose error the Sub-Process could
catch itself, which reruns its end listeners after its own Event Sub-Process completes it (D3, unwitnessed and able to
loop), then an end listener a retained compensation follows, then one whose element's outputs an Error path maps, then
one a flow-scope interruption can cancel, and every other. -/
def siteRefusal (bounds : Bounds) (delegateRoot : Option String → Option String) (site : Site)
    (listeners : List ExecutionListener) : Option String :=
  let ends := listeners.any (·.event == some "end")
  if listeners.isEmpty then none
  else if listeners.any runsScript then some "listener.execution.script"
  else if let some code := listeners.findSome? (listenerHandlerRefusal bounds delegateRoot) then some code
  else if site.process then some "listener.execution.process"
  else if site.behindJob then some "listener.execution.take.asyncAfter"
  else if site.multiInstanceSource then some "listener.execution.take.multiInstance"
  else if ends && site.ownErrorHandler then some "listener.execution.eventSubProcess.error"
  else if ends && site.compensated then some "listener.execution.compensated"
  else if ends && site.interruptedOutputs then some "listener.execution.interruptedOutputs"
  else if ends && site.flowScopeInterrupted then some "listener.execution.flowScopeInterrupted"
  else some "listener.execution.profile"

end Kernel.Admission.Listeners
