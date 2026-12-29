/**
 * Product 2's view of the timer that starts instances of a definition version by itself: its state, dates and what did not happen,
 * without the engine's locator. The engine takes a change only on the revision it was made on (`changeEngineTimer`).
 */
import {
  EngineTimerNotMadeReason, EngineTimerState, EngineTimerStatus, changeEngineTimer, readEngineTimer,
  type EngineDefinitionCapabilities, type EngineHost, type EngineTimer, type EngineTimerChangeRequest, type EngineTimerChangeResult,
} from "@bpmn-lean/engine-api";
import { TimerStartNotMadeReason, TimerStartState } from "@bpmn-lean/platform-contracts";
import type { PublicationDefinitionIdentity, TimerStartNotMade, TimerStartSchedule, TimerStartWish } from "@bpmn-lean/platform-contracts";

import { engineDefinitionIdentity } from "./gateway-context.js";

export type DefinitionTimer = Readonly<{
  state: TimerStartState;
  /** The engine's own, from 1; a timer begun anew counts from 1 again. */
  revision: number;
  /** `null` when there is none, when the engine still looks for it and for one after the year 9999. */
  nextDueAt: string | null;
  /** The date whose start is under way; it may still begin its instance though the timer is held. */
  startingDueAt: string | null;
  lastStart: Readonly<{ dueAt: string; processInstanceId: string }> | null;
  notMade: readonly TimerStartNotMade[];
  /** The engine's code for why it gave the timer up, `null` in every other state. It never leaves the platform. */
  stoppedBy: string | null;
}>;

export type DefinitionTimerAnswer =
  | Readonly<{ kind: "known"; timer: DefinitionTimer }>
  /** The timer stands on another revision or has ended, so the change was not taken. */
  | Readonly<{ kind: "conflict"; timer: DefinitionTimer }>
  /** The engine has none for the version. */
  | Readonly<{ kind: "missing" }>
  /** The engine has not registered the version. */
  | Readonly<{ kind: "rejected"; code: string }>;

export type DefinitionTimerOrder = Readonly<{
  state: TimerStartWish | typeof TimerStartState.Replaced;
  /** The engine's revision the order is made on, 0 for a timer that was never set. */
  revision: number;
}>;

export interface DefinitionTimerHost {
  order(definition: PublicationDefinitionIdentity, startEventId: string, order: DefinitionTimerOrder): Promise<DefinitionTimerAnswer>;
  read(definition: PublicationDefinitionIdentity, startEventId: string): Promise<DefinitionTimerAnswer>;
}

export class BpmnTimerStartGateway implements DefinitionTimerHost {
  constructor(private readonly host: EngineHost) {}

  async order(definition: PublicationDefinitionIdentity, startEventId: string, { state, revision }: DefinitionTimerOrder): Promise<DefinitionTimerAnswer> {
    return answerOf(await changeEngineTimer({
      host: this.host, definition: engineDefinitionIdentity(definition), startEventId, state: orderStates[state], revision,
    }));
  }

  async read(definition: PublicationDefinitionIdentity, startEventId: string): Promise<DefinitionTimerAnswer> {
    return answerOf(await readEngineTimer({ host: this.host, definition: engineDefinitionIdentity(definition), startEventId }));
  }
}

/** The schedule of the definition's Timer start, `null` without one. A date after the year 9999 has no public form and is none. */
export function timerStartSchedule({ starts }: EngineDefinitionCapabilities): TimerStartSchedule | null {
  const schedule = starts.find((start) => start.schedule !== null)?.schedule ?? null;
  if (schedule === null) return null;
  if ("durationMs" in schedule) return { kind: "duration", ms: schedule.durationMs };
  if ("cycle" in schedule) return { kind: "cycle", periodMs: schedule.cycle.periodMs, repetitions: schedule.cycle.repetitions };
  if ("cron" in schedule) return { kind: "cron", expression: schedule.cron };
  const at = publicInstant(schedule.instantMs);
  return at === null ? null : { kind: "date", at };
}

const orderStates: Readonly<Record<DefinitionTimerOrder["state"], EngineTimerChangeRequest["state"]>> = {
  active: EngineTimerState.Active, held: EngineTimerState.Held, replaced: EngineTimerState.Replaced,
};

const timerStates: Readonly<Record<EngineTimerState, TimerStartState>> = {
  [EngineTimerState.Active]: TimerStartState.Active,
  [EngineTimerState.Held]: TimerStartState.Held,
  [EngineTimerState.Finished]: TimerStartState.Finished,
  [EngineTimerState.Replaced]: TimerStartState.Replaced,
  [EngineTimerState.Stopped]: TimerStartState.Stopped,
};

const notMadeReasons: Readonly<Record<EngineTimerNotMadeReason, TimerStartNotMadeReason>> = {
  [EngineTimerNotMadeReason.Refused]: TimerStartNotMadeReason.Refused,
  [EngineTimerNotMadeReason.Skipped]: TimerStartNotMadeReason.Skipped,
  [EngineTimerNotMadeReason.AnswerLost]: TimerStartNotMadeReason.AnswerLost,
};

function answerOf(result: EngineTimerChangeResult): DefinitionTimerAnswer {
  switch (result.status) {
    case EngineTimerStatus.Known: return { kind: "known", timer: timerOf(result.timer) };
    case EngineTimerStatus.Conflict: return { kind: "conflict", timer: timerOf(result.timer) };
    case EngineTimerStatus.Missing: return { kind: "missing" };
    case EngineTimerStatus.Rejected: return { kind: "rejected", code: result.failure.code };
  }
}

function timerOf(timer: EngineTimer): DefinitionTimer {
  return {
    state: timerStates[timer.state],
    revision: timer.revision,
    nextDueAt: timer.nextDueAtEpochMs === null ? null : publicInstant(timer.nextDueAtEpochMs),
    startingDueAt: timer.startingDueAtEpochMs === null ? null : instant(timer.startingDueAtEpochMs),
    lastStart: timer.lastStart === null ? null
      : { dueAt: instant(timer.lastStart.dueAtEpochMs), processInstanceId: timer.lastStart.processInstanceId },
    notMade: timer.notMade.map(({ reason, refusal, count, atLeast, firstDueAtEpochMs, lastDueAtEpochMs }) => ({
      reason: notMadeReasons[reason], refusal, count, atLeast, firstDueAt: instant(firstDueAtEpochMs), lastDueAt: instant(lastDueAtEpochMs),
    })),
    stoppedBy: timer.stoppedBy,
  };
}

const lastPublicInstantMs = Date.parse("9999-12-31T23:59:59.999Z");

/** The date in the public form, which ends with the year 9999. */
function publicInstant(epochMs: number): string | null {
  return epochMs > lastPublicInstantMs ? null : instant(epochMs);
}

/** A date that has passed is always one of the public form. */
function instant(epochMs: number): string {
  return new Date(epochMs).toISOString();
}
