/**
 * Admission of CIB execution listeners, transcribed from `Kernel/Admission/Listeners.lean`. A refusal carries a stable
 * code.
 *
 * The kernel runs no listener, so every one is refused under every profile. A site CIB treats apart from a plain
 * element's start and end names its own code, so each can be admitted on its own. The standards profile refuses every
 * listener permanently, since BPMN 2.0.2 has none.
 */
import { ListenerImplementationTag, assertNever, type ExecutionListener } from "../il/types.js";

/**
 * Lean's `Site`: what decides the refusal of a holder's listeners besides the listeners themselves: whether the holder
 * is a process; whether it is a Sequence Flow whose source leaves by an `asyncAfter` job, so that CIB runs its listeners
 * in that job; whether it is a Sub-Process holding an Error Event Sub-Process, which CIB lets catch what the
 * Sub-Process's own end listener raises; and whether the element has a compensation handler, whose subscription CIB
 * creates before the end listeners run.
 */
export interface Site {
  readonly process: boolean;
  readonly behindJob: boolean;
  readonly ownErrorHandler: boolean;
  readonly compensated: boolean;
}

/** The site of a plain element or boundary Event. */
export const plainSite: Site = { process: false, behindJob: false, ownErrorHandler: false, compensated: false };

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
 * The refusal of the `listeners` of one holder at `site`: a script listener first, wherever it stands, then a
 * process's, a flow's behind a job, an end listener whose error the Sub-Process could catch itself or which a retained
 * compensation follows, and every other.
 */
export function siteRefusal(site: Site, listeners: readonly ExecutionListener[]): string | null {
  const ends = listeners.some((listener) => listener.event === "end");
  if (listeners.length === 0) return null;
  if (listeners.some(runsScript)) return "listener.execution.script";
  if (site.process) return "listener.execution.process";
  if (site.behindJob) return "listener.execution.take.asyncAfter";
  if (ends && site.ownErrorHandler) return "listener.execution.eventSubProcess.error";
  if (ends && site.compensated) return "listener.execution.compensated";
  return "listener.execution.profile";
}
