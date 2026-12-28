/**
 * The timer of a definition version: whether its root Timer start begins instances by itself at its due dates. It does so
 * only once its caller made it active, and the engine has no default of its own.
 * Its dates count from the version's registration: first set `active` later, it begins the oldest that passed at once, where one
 * that was `held` meanwhile makes up none.
 *
 * Every change names the revision it was made on, 0 for a timer that was never set, and the engine takes only the one on
 * its own revision; sent again, the change that brought the present one is taken as it was. A caller whose records are older
 * than the engine, as after a restored database, is told so and adopts what the engine says.
 */
import {
  TimerDriverState, type TimerDriverView, type TimerName, type TimerOrderState,
} from "@bpmn-lean/temporal-host/host";

import { requireWireString, type EngineDefinitionIdentity, type EngineFailure } from "./common.js";
import { engineDeploymentScope } from "./definition-deployment.js";
import type { EngineHost } from "./host.js";
import { engineProcessLocatorForCanonicalProcess, type EngineProcessLocator } from "./process-locator.js";

export { TimerDriverState as EngineTimerState, TimerNotMadeReason as EngineTimerNotMadeReason } from "@bpmn-lean/temporal-host/host";

export type EngineTimerRequest = Readonly<{ host: EngineHost; definition: EngineDefinitionIdentity; startEventId: string }>;

export type EngineTimerChangeRequest = EngineTimerRequest & Readonly<{
  /** `active` or `held`, or `replaced` once a later version of the process is registered, which ends the timer for good. */
  state: TimerOrderState;
  /** The revision of the timer the change was made on, 0 when it was never set. */
  revision: number;
}>;

/** The dates that began no instance for one reason, counted from the timer's beginning; `atLeast` when there were more. */
export type EngineTimerNotMade = Readonly<{
  reason: TimerDriverView["notMade"][number]["reason"];
  /** The code of a refusal, `null` for dates that were passed over. */
  refusal: string | null;
  count: number;
  atLeast: boolean;
  firstDueAtEpochMs: number;
  lastDueAtEpochMs: number;
}>;

export type EngineTimer = Readonly<{
  state: TimerDriverState;
  revision: number;
  /** The next date, of a held timer the one a release now would go on with; `null` when there is none or the engine still looks for it. */
  nextDueAtEpochMs: number | null;
  /** The date whose start is under way. It may still begin its instance though the timer is held. */
  startingDueAtEpochMs: number | null;
  lastStart: Readonly<{ dueAtEpochMs: number; processInstanceId: string; locator: EngineProcessLocator }> | null;
  notMade: readonly EngineTimerNotMade[];
  /** Why the timer stopped, `null` in every other state. */
  stoppedBy: string | null;
}>;

export enum EngineTimerStatus {
  /** The timer is as the change wants it, or, read, as told. */
  Known = "known",
  /** The change was made on another revision, or the timer has ended; nothing changed. */
  Conflict = "conflict",
  /** There is no timer: it was never set, or it ended so long ago that the engine forgot it. */
  Missing = "missing",
  /** The version is not registered. */
  Rejected = "rejected",
}

export type EngineTimerResult =
  | Readonly<{ status: EngineTimerStatus.Known; timer: EngineTimer }>
  | Readonly<{ status: EngineTimerStatus.Missing }>
  | Readonly<{ status: EngineTimerStatus.Rejected; failure: EngineFailure }>;

export type EngineTimerChangeResult = EngineTimerResult | Readonly<{ status: EngineTimerStatus.Conflict; timer: EngineTimer }>;

/**
 * Sets the timer of a version. A hold stops the dates only, never a start by hand, and a date under way may still begin its
 * instance; a release goes on with the first date after it. A call that fails may have changed the timer, so it is made again.
 */
export async function changeEngineTimer(request: EngineTimerChangeRequest): Promise<EngineTimerChangeResult> {
  const { host, state, revision } = request;
  if (!Number.isSafeInteger(revision) || revision < 0) throw new RangeError("revision must be a non-negative safe integer");
  if (state !== TimerDriverState.Active && state !== TimerDriverState.Held && state !== TimerDriverState.Replaced) {
    throw new TypeError("state must be active, held or replaced");
  }
  const name = await timerName(request);
  if ("code" in name) return { status: EngineTimerStatus.Rejected, failure: name };
  const answer = await host.timers.order(name, { state, revision });
  if (answer === null) return { status: EngineTimerStatus.Missing };
  return { status: answer.taken ? EngineTimerStatus.Known : EngineTimerStatus.Conflict, timer: timerOf(name.population, answer.view) };
}

export async function readEngineTimer(request: EngineTimerRequest): Promise<EngineTimerResult> {
  const name = await timerName(request);
  if ("code" in name) return { status: EngineTimerStatus.Rejected, failure: name };
  const view = await request.host.timers.read(name);
  return view === null ? { status: EngineTimerStatus.Missing } : { status: EngineTimerStatus.Known, timer: timerOf(name.population, view) };
}

async function timerName({ host, definition, startEventId }: EngineTimerRequest): Promise<TimerName | EngineFailure> {
  const startEvent = requireWireString(startEventId, "startEventId");
  const scope = await engineDeploymentScope(host, definition);
  return "code" in scope ? scope : { population: scope.population, deploymentId: scope.deploymentId, startEvent };
}

function timerOf(population: string, view: TimerDriverView): EngineTimer {
  const { lastStart } = view;
  return {
    state: view.state,
    revision: view.revision,
    nextDueAtEpochMs: view.nextDueMs,
    startingDueAtEpochMs: view.underWayDueMs,
    lastStart: lastStart === null ? null : {
      dueAtEpochMs: lastStart.dueMs, processInstanceId: lastStart.processInstanceId,
      locator: engineProcessLocatorForCanonicalProcess(population, lastStart.processInstanceId),
    },
    notMade: view.notMade.map(({ reason, refusal, count, atLeast, firstDueMs, lastDueMs }) =>
      ({ reason, refusal, count, atLeast, firstDueAtEpochMs: firstDueMs, lastDueAtEpochMs: lastDueMs })),
    stoppedBy: view.stoppedBy,
  };
}
