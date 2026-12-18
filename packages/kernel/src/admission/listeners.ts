/**
 * Admission of CIB execution listeners, transcribed from `Kernel/Admission/Listeners.lean`. A refusal carries a stable
 * code.
 *
 * The kernel runs no listener, so every one is refused under every profile. A site CIB treats apart from a plain
 * element's start and end names its own code, so each can be admitted on its own. The standards profile refuses every
 * listener permanently, since BPMN 2.0.2 has none.
 */
import {
  ImplementationFamily, ListenerImplementationTag, assertNever, type Bounds, type ExecutionListener, type ListenerHandler, utf8ByteSize,
} from "../il/types.js";

/**
 * Lean's `Site`: what decides the refusal of a holder's listeners besides the listeners themselves: whether the holder
 * is a process; whether it is a Sequence Flow whose source, an element or a boundary Event, leaves by an `asyncAfter` job,
 * so that CIB runs its listeners in that job; whether it is a Sequence Flow whose source is a Multi-Instance element,
 * which leaves by its body; both leave a token that names no element occurrence (`leaveSource`), whose activation a take
 * listener's raise would name (R-18); whether it is a Sub-Process holding an Error Event Sub-Process, which CIB lets catch what the
 * Sub-Process's own end listener raises; whether the element has a compensation handler, whose subscription CIB
 * creates before the end listeners run; and whether an Error path maps the element's outputs (CIB-EXT-0016), which a
 * catch writes before the kernel runs the end listeners of the element it cancels, where CIB runs them first
 * (CIB-LIM-0191); and whether an End Event that interrupts a flow scope enclosing the element can cancel it, whose end
 * listeners CIB runs before that End Event's own listeners and the kernel after them (CIB-LIM-0193).
 */
export interface Site {
  readonly process: boolean;
  readonly behindJob: boolean;
  readonly multiInstanceSource: boolean;
  readonly ownErrorHandler: boolean;
  readonly compensated: boolean;
  readonly interruptedOutputs: boolean;
  readonly flowScopeInterrupted: boolean;
}

/** The site of a plain element or boundary Event. */
export const plainSite: Site = { process: false, behindJob: false, multiInstanceSource: false, ownErrorHandler: false, compensated: false, interruptedOutputs: false,
  flowScopeInterrupted: false,
};

/** Whether a `camunda:script` selects the listener's implementation. */
export function runsScript(listener: ExecutionListener): boolean {
  const implementation = listener.implementation;
  if (implementation === null) return false;
  switch (implementation.tag) {
    case ListenerImplementationTag.Script: return true;
    case ListenerImplementationTag.Handler: return false;
  }
  return assertNever(implementation);
}

/**
 * Lean's `handlerRefusal`: the refusal of a handler listener's attribute, read as a Service Task's declared
 * implementation is (`declaredImplementation` in `admission/work.ts`): a blank text, which names no handler; one over
 * `Bounds.textBytes`, which would not fit the host's identifiers; the `externalTask` family, which no listener declares;
 * `camunda:field` injections, which the host contract does not carry (as `work.field`); and a delegate token a declared
 * name shadows (`delegateRoot`, CIB-LIM-0017).
 */
export function handlerRefusal(bounds: Bounds, delegateRoot: (token: string | null) => string | null, handler: ListenerHandler): string | null {
  if (/^[\u0000-\u0020]*$/u.test(handler.text)) return "listener.execution.blankHandler";
  if (utf8ByteSize(handler.text) > bounds.textBytes) return "listener.execution.handlerTooLong";
  if (handler.family === ImplementationFamily.ExternalTask) return "listener.execution.externalTask";
  if (handler.fields.length > 0) return "listener.execution.field";
  return delegateRoot(handler.delegateRoot);
}

/** Lean's `listenerHandlerRefusal`: the handler refusal of a listener, if a handler implements it. */
export function listenerHandlerRefusal(
  bounds: Bounds, delegateRoot: (token: string | null) => string | null, listener: ExecutionListener,
): string | null {
  const implementation = listener.implementation;
  if (implementation === null) return null;
  switch (implementation.tag) {
    case ListenerImplementationTag.Handler: return handlerRefusal(bounds, delegateRoot, implementation.payload);
    case ListenerImplementationTag.Script: return null;
  }
  return assertNever(implementation);
}

/**
 * The refusal of the `listeners` of one holder at `site`: a script listener first, wherever it stands, then a handler's
 * attribute (`handlerRefusal`), then a process's, a flow's behind a job or from a Multi-Instance element, an end listener whose error the Sub-Process could
 * catch itself, which reruns its end listeners after its own Event Sub-Process completes it (D3, unwitnessed and able to
 * loop), then an end listener a retained compensation follows, then one whose element's outputs an Error path maps, then
 * one a flow-scope interruption can cancel, and every other.
 */
export function siteRefusal(
  bounds: Bounds, delegateRoot: (token: string | null) => string | null, site: Site, listeners: readonly ExecutionListener[],
): string | null {
  const ends = listeners.some((listener) => listener.event === "end");
  if (listeners.length === 0) return null;
  if (listeners.some(runsScript)) return "listener.execution.script";
  for (const listener of listeners) {
    const code = listenerHandlerRefusal(bounds, delegateRoot, listener);
    if (code !== null) return code;
  }
  if (site.process) return "listener.execution.process";
  if (site.behindJob) return "listener.execution.take.asyncAfter";
  if (site.multiInstanceSource) return "listener.execution.take.multiInstance";
  if (ends && site.ownErrorHandler) return "listener.execution.eventSubProcess.error";
  if (ends && site.compensated) return "listener.execution.compensated";
  if (ends && site.interruptedOutputs) return "listener.execution.interruptedOutputs";
  if (ends && site.flowScopeInterrupted) return "listener.execution.flowScopeInterrupted";
  return "listener.execution.profile";
}
