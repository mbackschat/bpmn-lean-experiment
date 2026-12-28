/**
 * What is wanted of a version's timer against what the engine tells of it. The two can part: either database can be put back to an older
 * state, and an answer can be lost. Where nobody can tell which state is the later one, the timer is held, since a timer held for too
 * long is seen on its page, but work it started cannot be taken back.
 */
import { TimerStartSetter, TimerStartState, TimerStartWish } from "@bpmn-lean/platform-contracts";
import type { PublicTimerStart } from "@bpmn-lean/platform-contracts";
import type { DefinitionTimer, DefinitionTimerAnswer, DefinitionTimerOrder } from "@bpmn-lean/platform-engine-gateway";

import type { DefinitionReference } from "./contracts.js";
import type { NewTimerStart, ProcessTimerStarts, StoredTimerStart, TimerStartChange, TimerStartChangeOutcome } from "./definition-timer-start-contracts.js";

/** Raised when the engine does not know the version of a timer, as after Temporal was put back to a state before its registration. */
export class DefinitionTimerRejectedError extends Error {
  constructor({ processId, version }: DefinitionReference, code: string) {
    super(`the engine took no order for the timer of definition ${processId}/${version}: ${code}`);
    this.name = "DefinitionTimerRejectedError";
  }
}

export function hasEnded({ engine }: StoredTimerStart): boolean {
  return engine !== null && isEnd(engine.state);
}

function isEnd(state: TimerStartState): boolean {
  switch (state) {
    case TimerStartState.Active:
    case TimerStartState.Held:
      return false;
    case TimerStartState.Finished:
    case TimerStartState.Replaced:
    case TimerStartState.Stopped:
      return true;
  }
}

/** A caller that says nothing of the timer of the version it stores gets one that starts nothing by itself. */
export function heldTimerStart(): NewTimerStart {
  return { choice: null, fallback: TimerStartWish.Held, schedule: null, atEpochMs: Date.now() };
}

/** The timer of a new version; `before` is what is wanted of the timer of the version before. */
export function newTimerStart(
  reference: DefinitionReference, startEventId: string, { choice, fallback, schedule, atEpochMs }: NewTimerStart, before: TimerStartWish | null,
): StoredTimerStart {
  const wanted = choice ?? before ?? fallback;
  return {
    reference, startEventId, schedule, wanted, revision: 1,
    setBy: choice !== null ? TimerStartSetter.Deployment : before !== null ? TimerStartSetter.Inherited : TimerStartSetter.Default,
    actorId: null, setAtEpochMs: atEpochMs, confirmed: false, beginsHeld: wanted === TimerStartWish.Held,
    engine: null, readAtEpochMs: null, writes: 1,
  };
}

/** A change against the timers of its process, with every row it writes. A hold also holds the later versions, which wait for the engine. */
export function changedTimers(
  { running, newest, timers }: ProcessTimerStarts, change: TimerStartChange,
): Readonly<{ outcome: TimerStartChangeOutcome; writes: readonly Readonly<{ read: StoredTimerStart; next: StoredTimerStart }>[] }> {
  const refuse = (outcome: TimerStartChangeOutcome) => ({ outcome, writes: [] });
  const { version } = change.reference;
  if (newest === null || version > newest) return refuse({ kind: "notFound" });
  if (running !== null && version < running) return refuse({ kind: "superseded", version: newest });
  const timer = timers.find(({ reference }) => reference.version === version);
  if (timer === undefined) return refuse({ kind: "notFound" });
  if (hasEnded(timer)) return refuse({ kind: "ended" });
  const isRepeat = timer.revision === change.revision + 1 && timer.wanted === change.state &&
    timer.setBy === TimerStartSetter.Operator && timer.actorId === change.actorId;
  if (isRepeat) return refuse({ kind: "changed" });
  if (timer.revision !== change.revision) return refuse({ kind: "otherRevision" });
  if (timer.wanted === change.state) return refuse({ kind: "changed" });
  if (change.state === TimerStartWish.Active && !timer.confirmed) return refuse({ kind: "unconfirmed" });
  const changed = change.state === TimerStartWish.Active ? [timer]
    : timers.filter(({ reference, wanted }) => reference.version >= version && wanted !== change.state);
  return {
    outcome: { kind: "changed" },
    writes: changed.map((read) => ({ read, next: wishing(read, change.state, TimerStartSetter.Operator, change.actorId, change.atEpochMs) })),
  };
}

/** What the engine is to be told now, `null` when it stands on what is wanted. */
export function nextOrder(timer: StoredTimerStart, isSuperseded: boolean): DefinitionTimerOrder | null {
  if (hasEnded(timer)) return null;
  const revision = timer.engine?.revision ?? 0;
  if (isSuperseded) return { state: TimerStartState.Replaced, revision };
  if (timer.confirmed) return null;
  return { state: timer.engine === null && timer.beginsHeld ? TimerStartWish.Held : timer.wanted, revision };
}

/** The timer after the engine's answer to `order`, or to a read, which `null` stands for. */
export function answered(
  timer: StoredTimerStart, order: DefinitionTimerOrder | null, answer: DefinitionTimerAnswer, nowEpochMs: number,
): StoredTimerStart {
  const read = { ...timer, readAtEpochMs: nowEpochMs, beginsHeld: timer.beginsHeld || timer.engine !== null };
  switch (answer.kind) {
    case "rejected":
      throw new DefinitionTimerRejectedError(timer.reference, answer.code);
    case "missing":
      // One that never began needs no end.
      return order?.state === TimerStartState.Replaced
        ? { ...read, confirmed: true, engine: { ...(timer.engine ?? withoutDates), state: TimerStartState.Replaced, nextDueAt: null } }
        : { ...read, confirmed: false, engine: null };
    case "known":
      return order === null ? told(read, answer.timer, nowEpochMs) : standingOn(read, answer.timer);
    case "conflict":
      return told(read, answer.timer, nowEpochMs);
  }
}

/** The engine's timer where nobody ordered this state of it now. */
function told(timer: StoredTimerStart, engine: DefinitionTimer, nowEpochMs: number): StoredTimerStart {
  return standingOn(adopts(timer, engine) ? wishing(timer, wishOf(engine.state), TimerStartSetter.Engine, null, nowEpochMs) : timer, engine);
}

function standingOn(timer: StoredTimerStart, engine: DefinitionTimer): StoredTimerStart {
  return { ...timer, engine, confirmed: isEnd(engine.state) || engine.state === timer.wanted };
}

/**
 * Whether the engine's state takes the place of the wanted one. A higher revision means that these records are older than the engine; on
 * a lower one the engine is the older, and never decides. A hold that the engine was not told yet is never given up.
 */
function adopts(timer: StoredTimerStart, engine: DefinitionTimer): boolean {
  if (isEnd(engine.state) || engine.state === timer.wanted) return false;
  const known = timer.engine?.revision ?? 0;
  return engine.state === TimerStartState.Held
    ? engine.revision > known || engine.revision === known && timer.engine?.state !== TimerStartState.Held
    : engine.revision > known && timer.confirmed;
}

/**
 * The timer of a new version whose `active` was taken over from the version `before`, once the engine told the timer of that one: held
 * where that one is held and these records do not know it, as after they were put back to a state from before the hold.
 */
export function heldAsBefore(timer: StoredTimerStart, before: StoredTimerStart, answer: DefinitionTimerAnswer, nowEpochMs: number): StoredTimerStart {
  return answer.kind === "known" && before.wanted === TimerStartWish.Active && told(before, answer.timer, nowEpochMs).wanted === TimerStartWish.Held
    ? wishing(timer, TimerStartWish.Held, TimerStartSetter.Engine, null, nowEpochMs)
    : timer;
}

function wishing(timer: StoredTimerStart, wanted: TimerStartWish, setBy: TimerStartSetter, actorId: string | null, atEpochMs: number): StoredTimerStart {
  return {
    ...timer, wanted, setBy, actorId, setAtEpochMs: atEpochMs, revision: timer.revision + 1, confirmed: false,
    beginsHeld: timer.beginsHeld || wanted === TimerStartWish.Held,
  };
}

function wishOf(state: TimerStartState): TimerStartWish {
  return state === TimerStartState.Active ? TimerStartWish.Active : TimerStartWish.Held;
}

const withoutDates: DefinitionTimer = {
  state: TimerStartState.Held, revision: 0, nextDueAt: null, startingDueAt: null, lastStart: null, notMade: [], stoppedBy: null,
};

/** Whether something did not happen that somebody should look at. */
export function needsAttention({ engine }: StoredTimerStart): boolean {
  return engine !== null && (engine.notMade.length > 0 || engine.state === TimerStartState.Stopped);
}

export function toPublicTimerStart(timer: StoredTimerStart, nowEpochMs: number): PublicTimerStart {
  const { reference, startEventId, schedule, engine } = timer;
  const isOver = hasEnded(timer);
  const nextDueAt = engine?.nextDueAt ?? null;
  // The next date of a held timer was the next one when it was read.
  const hasPassed = nextDueAt !== null && engine?.state === TimerStartState.Held && Date.parse(nextDueAt) <= nowEpochMs;
  return {
    processId: reference.processId, version: reference.version, startEventId, schedule,
    state: engine !== null && isOver ? engine.state : timer.wanted,
    revision: timer.revision,
    pending: !timer.confirmed,
    setBy: { by: timer.setBy, actorId: timer.actorId, at: new Date(timer.setAtEpochMs).toISOString() },
    nextDueAt: hasPassed ? null : nextDueAt,
    lastStart: engine?.lastStart ?? null,
    notMade: engine?.notMade ?? [],
  };
}
