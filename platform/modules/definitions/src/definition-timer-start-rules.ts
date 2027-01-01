/**
 * What is wanted of a version's timer against what the engine tells of it. The two can part: either database can be put back to an older
 * state, and an answer can be lost. Where nobody can tell which state is the later one, the timer is held, since a timer held for too
 * long is seen on its page, but work it started cannot be taken back.
 */
import { TimerStartEngineLack, TimerStartSetter, TimerStartState, TimerStartWish, openNotMade } from "@bpmn-lean/platform-contracts";
import type { PublicTimerStart, PublicTimerStartNotMade, TimerStartNotMade } from "@bpmn-lean/platform-contracts";
import { engineRefusalReason } from "@bpmn-lean/platform-engine-gateway";
import type { DefinitionTimer, DefinitionTimerAnswer, DefinitionTimerOrder } from "@bpmn-lean/platform-engine-gateway";

import type { DefinitionReference } from "./contracts.js";
import type {
  NewTimerStart, ProcessTimerStarts, StoredTimerStart, TimerStartChange, TimerStartChangeOutcome, TimerStartMark,
} from "./definition-timer-start-contracts.js";

/** Raised when the engine does not know the version of a timer, as after Temporal was put back to a state before its registration. */
export class DefinitionTimerRejectedError extends Error {
  /** `isKnown` where an earlier answer told the same, which the log and the page have then. */
  constructor({ processId, version }: DefinitionReference, code: string, readonly isKnown: boolean) {
    super(`the engine took no order for the timer of definition ${processId}/${version}: ${code}`);
    this.name = "DefinitionTimerRejectedError";
  }
}

/** Whether a failure to settle a process tells of a loss that was told already: a reading finds it again every time. */
export function isKnownLoss(error: unknown): boolean {
  return error instanceof DefinitionTimerRejectedError && error.isKnown;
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
  return { choice: null, fallback: TimerStartWish.Held, schedule: null, afterLoss: false, atEpochMs: Date.now() };
}

/** What is wanted of the timer of the version before a new one. */
export type TimerWishBefore = Readonly<{ version: number; wanted: TimerStartWish }>;

/** The timer of a new version. */
export function newTimerStart(
  reference: DefinitionReference, startEventId: string, { choice, fallback, schedule, afterLoss, atEpochMs }: NewTimerStart, before: TimerWishBefore | null,
): StoredTimerStart {
  const isRecovered = afterLoss && choice !== TimerStartWish.Held;
  const wanted = isRecovered ? TimerStartWish.Held : choice ?? before?.wanted ?? fallback;
  const setBy = isRecovered ? TimerStartSetter.Recovered
    : choice !== null ? TimerStartSetter.Deployment : before !== null ? TimerStartSetter.Inherited : TimerStartSetter.Default;
  return {
    reference, startEventId, schedule, wanted, revision: 1, setBy,
    fromVersion: before !== null && setBy === TimerStartSetter.Inherited ? before.version : null,
    actorId: null, setAtEpochMs: atEpochMs, confirmed: false, beginsHeld: wanted === TimerStartWish.Held,
    engine: null, readAtEpochMs: null, engineLacks: null, marks: [], startByHand: null, writes: 1,
  };
}

/**
 * A change against the timers of its process, with every row it writes. A hold also holds the later versions, which wait for the engine.
 * The state that is wanted already only has the engine asked again, so it leaves them as their deployments wanted them.
 */
export function changedTimers(
  { running, newest, timers }: ProcessTimerStarts, change: TimerStartChange,
): Readonly<{ outcome: TimerStartChangeOutcome; writes: readonly Readonly<{ read: StoredTimerStart; next: StoredTimerStart }>[] }> {
  const refuse = (outcome: TimerStartChangeOutcome) => ({ outcome, writes: [] });
  const { version } = change.reference;
  if (newest === null || version > newest) return refuse({ kind: "notFound" });
  const timer = timers.find(({ reference }) => reference.version === version);
  if (timer?.engineLacks === TimerStartEngineLack.LaterVersion) return refuse({ kind: "lost", isLater: true });
  if (running !== null && version < running) return refuse({ kind: "superseded", version: newest });
  if (timer === undefined) return refuse({ kind: "notFound" });
  if (hasEnded(timer)) return refuse({ kind: "ended" });
  const isRepeat = timer.revision === change.revision + 1 && timer.wanted === change.state &&
    timer.setBy === TimerStartSetter.Operator && timer.actorId === change.actorId;
  if (isRepeat) {
    const heldWithIt = timers.filter((other) => change.state === TimerStartWish.Held && other.reference.version > version &&
      other.setBy === TimerStartSetter.Operator && other.actorId === change.actorId && other.setAtEpochMs === timer.setAtEpochMs);
    return refuse({ kind: "changed", alsoHeld: heldWithIt.map(({ reference }) => reference.version) });
  }
  if (timer.revision !== change.revision) return refuse({ kind: "otherRevision" });
  if (change.state === TimerStartWish.Active && timer.wanted !== change.state && !timer.confirmed) {
    if (timer.engineLacks !== null) return refuse({ kind: "lost", isLater: false });
    return refuse({ kind: "unconfirmed", isRegistered: version === running });
  }
  const isWanted = timer.wanted === change.state && !isForEngineToSay(timer);
  const changed = change.state === TimerStartWish.Active || isWanted ? [timer] : timers.filter(({ reference }) => reference.version >= version);
  const writes = changed.filter((read) => read.wanted !== change.state || isForEngineToSay(read))
    .map((read) => ({ read, next: wishing(read, change.state, TimerStartSetter.Operator, change.actorId, change.atEpochMs) }));
  return { outcome: { kind: "changed", alsoHeld: writes.map(({ read }) => read.reference.version).filter((written) => written > version) }, writes };
}

/** What the engine is to be told now, `read` when it is only asked, and `null` when it stands on what is wanted. */
export function nextOrder(timer: StoredTimerStart, isSuperseded: boolean): DefinitionTimerOrder | "read" | null {
  if (hasEnded(timer)) return null;
  const revision = timer.engine?.revision ?? 0;
  if (isSuperseded) return { state: TimerStartState.Replaced, revision };
  if (timer.confirmed) return null;
  if (isForEngineToSay(timer)) return "read";
  return { state: timer.engine === null && timer.beginsHeld ? TimerStartWish.Held : timer.wanted, revision };
}

/**
 * The first date still to come of a timer that the engine is yet to be told of: by then it has to know a hold, or the date starts what
 * nobody wants, and an activation or a registration, or the date starts nothing. An active timer counts too while a newer version waits for
 * its registration, which ends it: until then the old version starts. Its dates move on with each start, so for an item that was left behind
 * (`RecoveryLoopOptions`) it counts only if it has a single one. Of a schedule that the engine never answered for, only that of one
 * date tells it. No later date is worked out, so a timer names each date that the engine told of once.
 */
export function neededBy({ running, newest, timers }: ProcessTimerStarts, nowEpochMs: number, isLeftBehind = false): number | null {
  const isEndedByNewest = ({ reference, engine, schedule }: StoredTimerStart): boolean =>
    (!isLeftBehind || schedule?.kind === "date" || schedule?.kind === "duration") &&
    running !== null && newest !== null && newest > running && reference.version === running && engine?.state === TimerStartState.Active;
  const dates = timers.filter((timer) => isEndedByNewest(timer) || nextOrder(timer, running !== null && timer.reference.version < running) !== null)
    .map(({ engine, schedule }) => engine?.nextDueAt ?? (schedule?.kind === "date" ? schedule.at : null))
    .flatMap((at) => at !== null && Date.parse(at) > nowEpochMs ? [Date.parse(at)] : []);
  return dates.length === 0 ? null : Math.min(...dates);
}

/** After a loss the engine's timer tells the state it had before. */
function isForEngineToSay({ setBy, readAtEpochMs }: StoredTimerStart): boolean {
  return setBy === TimerStartSetter.Recovered && readAtEpochMs === null;
}

/** The timer after the engine's answer to `order`, or to a read, which `null` stands for. */
export function answered(
  timer: StoredTimerStart, order: DefinitionTimerOrder | null, answer: DefinitionTimerAnswer, nowEpochMs: number, isSuperseded: boolean,
): StoredTimerStart {
  const read = { ...timer, readAtEpochMs: nowEpochMs, engineLacks: null, beginsHeld: timer.beginsHeld || timer.engine !== null };
  if (answer.kind !== "known" && answer.kind !== "conflict" && isSuperseded) {
    // One that never began, or that the engine lost with its version, needs no end.
    return { ...read, confirmed: true, engine: { ...(timer.engine ?? withoutDates), state: TimerStartState.Replaced, nextDueAt: null } };
  }
  switch (answer.kind) {
    case "rejected":
      return { ...timer, confirmed: false, engineLacks: TimerStartEngineLack.Version };
    case "missing":
      // Temporal forgets a timer some time after its end.
      return hasEnded(timer) ? { ...read, confirmed: true } : { ...read, confirmed: false, engine: null, marks: [] };
    case "known":
      return order === null ? toldOf(read, answer.timer, nowEpochMs, isSuperseded) : standingOn(read, answer.timer);
    case "conflict":
      return toldOf(read, answer.timer, nowEpochMs, isSuperseded);
  }
}

/**
 * The engine's timer as an answer tells it. The end of the running version's timer by an order shows that the platform lost the version
 * that took its place. Its wish is held from then on, since the next version may take it over and this end is seen as unknown only once.
 */
function toldOf(timer: StoredTimerStart, engine: DefinitionTimer, nowEpochMs: number, isSuperseded: boolean): StoredTimerStart {
  const isAfterLoss = !isSuperseded && timer.wanted === TimerStartWish.Active && wasReplacedByOrder(engine, timer);
  return told(isAfterLoss ? heldAfterLoss(timer, nowEpochMs) : timer, engine, nowEpochMs);
}

/**
 * The timer that an engine without the running version has of an earlier one, which it takes for the current one: it is held there, and
 * what is wanted of it stays, since the next version may take that over.
 */
export function standingIn(timer: StoredTimerStart, answer: DefinitionTimerAnswer, nowEpochMs: number): StoredTimerStart {
  if (answer.kind !== "known" && answer.kind !== "conflict") return answered(timer, null, answer, nowEpochMs, true);
  const { state } = answer.timer;
  return {
    ...standingOn({ ...timer, readAtEpochMs: nowEpochMs, beginsHeld: true }, answer.timer),
    confirmed: state !== TimerStartState.Active, engineLacks: isEnd(state) ? null : TimerStartEngineLack.LaterVersion,
  };
}

/** The engine's timer where nobody ordered this state of it now. */
function told(timer: StoredTimerStart, engine: DefinitionTimer, nowEpochMs: number): StoredTimerStart {
  const wanted = engine.state === TimerStartState.Active ? TimerStartWish.Active : TimerStartWish.Held;
  if (timer.setBy === TimerStartSetter.Recovered && timer.engine === null) return standingOn({ ...timer, wanted }, engine);
  return standingOn(adopts(timer, engine) ? wishing(timer, wanted, TimerStartSetter.Engine, null, nowEpochMs) : timer, engine);
}

function standingOn(timer: StoredTimerStart, engine: DefinitionTimer): StoredTimerStart {
  const marks = timer.engine !== null && beganAnew(timer.engine, engine) ? [] : timer.marks;
  return { ...timer, engine, marks, confirmed: isEnd(engine.state) || engine.state === timer.wanted };
}

const isSameReason = (one: Pick<TimerStartNotMade, "reason" | "refusal">, other: Pick<TimerStartNotMade, "reason" | "refusal">): boolean =>
  one.reason === other.reason && one.refusal === other.refusal;

/** The engine only adds to a count, so a lower one is of another beginning, or of a state it was put back to. */
function beganAnew(before: DefinitionTimer, now: DefinitionTimer): boolean {
  return before.notMade.some((entry) => (now.notMade.find((other) => isSameReason(entry, other))?.count ?? 0) < entry.count);
}

/** The timer with a mark, the same one where these dates are marked already, and `null` where the engine did not tell so many. */
export function markedTimer(timer: StoredTimerStart, mark: TimerStartMark): StoredTimerStart | null {
  const told = timer.engine?.notMade.find((entry) => isSameReason(entry, mark));
  if (told === undefined || told.count < mark.count) return null;
  const before = timer.marks.find((other) => isSameReason(other, mark));
  if (before !== undefined && before.count >= mark.count) return timer;
  return { ...timer, marks: [...timer.marks.filter((other) => other !== before), mark] };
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

/** Whether a timer is held as the engine tells it, also where these records do not know it, as after they were put back to a state from before the hold. */
export function isHeldIn(engine: DefinitionTimer, timer: StoredTimerStart, nowEpochMs: number): boolean {
  return told(timer, engine, nowEpochMs).wanted === TimerStartWish.Held;
}

/**
 * Whether the platform ordered the end of a timer without these records knowing it, as after it lost the version that took the place.
 * The engine also ends one by itself when its next date comes after a later registration, which raises no revision. One such end is taken
 * for an ordered one: where the answer to a release was lost and the timer ended before it was read again. The next version is held then,
 * which its page shows.
 */
export function wasReplacedByOrder({ state, revision }: DefinitionTimer, { engine }: StoredTimerStart): boolean {
  return state === TimerStartState.Replaced && revision > (engine?.revision ?? 1);
}

/**
 * What a new version takes over from the engine's timer `before` where the record of that one cannot be read: `null` where nobody knows.
 * Of the ends, only the one by an order tells nothing: a held timer has no dates, so one that ended by itself was active.
 */
export function wishWithoutRecord({ state, revision }: DefinitionTimer): TimerStartWish | null {
  if (state === TimerStartState.Held) return TimerStartWish.Held;
  return state === TimerStartState.Replaced && revision > 1 ? null : TimerStartWish.Active;
}

/** A timer wanted `active` from before the platform lost a version, whose own state nobody knows. */
export function heldAfterLoss(timer: StoredTimerStart, nowEpochMs: number): StoredTimerStart {
  return wishing(timer, TimerStartWish.Held, TimerStartSetter.Recovered, null, nowEpochMs);
}

/** The timer of a new version whose `active` was taken over from one that turned out to be held. */
export function heldByEngine(timer: StoredTimerStart, nowEpochMs: number): StoredTimerStart {
  return { ...wishing(timer, TimerStartWish.Held, TimerStartSetter.Engine, null, nowEpochMs), fromVersion: timer.fromVersion };
}

function wishing(timer: StoredTimerStart, wanted: TimerStartWish, setBy: TimerStartSetter, actorId: string | null, atEpochMs: number): StoredTimerStart {
  return {
    ...timer, wanted, setBy, actorId, fromVersion: null, setAtEpochMs: atEpochMs, revision: timer.revision + 1, confirmed: false,
    beginsHeld: timer.beginsHeld || wanted === TimerStartWish.Held,
  };
}

const withoutDates: DefinitionTimer = {
  state: TimerStartState.Held, revision: 0, nextDueAt: null, startingDueAt: null, lastStart: null, notMade: [], stoppedBy: null,
};

function notMade({ engine, marks }: StoredTimerStart): readonly PublicTimerStartNotMade[] {
  return (engine?.notMade ?? []).map((entry) => {
    const mark = marks.find((other) => isSameReason(entry, other));
    const refusalReason = engineRefusalReason(entry.refusal);
    return { ...entry, ...(refusalReason === null ? {} : { refusalReason }), done: mark === undefined ? null : { count: mark.count, actorId: mark.actorId, at: new Date(mark.atEpochMs).toISOString() } };
  });
}

/** What did not happen and nobody is done with yet, by a name for each reason. */
function openReasons(timer: StoredTimerStart): readonly string[] {
  const reasons = notMade(timer).filter((entry) => openNotMade(entry) > 0).map(({ reason, refusal }) => JSON.stringify([reason, refusal]));
  return timer.engine?.state === TimerStartState.Stopped ? [...reasons, TimerStartState.Stopped] : reasons;
}

/** Whether something did not happen that somebody should look at. */
export function needsAttention(timer: StoredTimerStart): boolean {
  return openReasons(timer).length > 0;
}

/** Whether `next` tells of something to look at that `read` did not, so that a reason is told once and not at each of its dates. */
export function needsNewAttention(read: StoredTimerStart, next: StoredTimerStart): boolean {
  const before = openReasons(read);
  return openReasons(next).some((reason) => !before.includes(reason));
}

export function toPublicTimerStart(timer: StoredTimerStart, nowEpochMs: number): PublicTimerStart {
  const { reference, startEventId, schedule, engine, engineLacks, readAtEpochMs, startByHand } = timer;
  const isTheEngines = hasEnded(timer) || engineLacks === TimerStartEngineLack.LaterVersion;
  const nextDueAt = engine?.nextDueAt ?? null;
  // The next date of a held timer was the next one when it was read.
  const hasPassed = nextDueAt !== null && engine?.state === TimerStartState.Held && Date.parse(nextDueAt) <= nowEpochMs;
  return {
    processId: reference.processId, version: reference.version, startEventId, schedule,
    state: engine !== null && isTheEngines ? engine.state : timer.wanted,
    revision: timer.revision,
    pending: !timer.confirmed,
    engineLacks,
    readAt: readAtEpochMs === null ? null : new Date(readAtEpochMs).toISOString(),
    setBy: { by: timer.setBy, actorId: timer.actorId, fromVersion: timer.fromVersion, at: new Date(timer.setAtEpochMs).toISOString() },
    nextDueAt: hasPassed ? null : nextDueAt,
    startingDueAt: engine?.startingDueAt ?? null,
    lastStart: engine?.lastStart ?? null,
    lastStartByHand: startByHand === null ? null : {
      state: startByHand.state, processInstanceId: startByHand.processInstanceId, actorId: startByHand.actorId, at: new Date(startByHand.atEpochMs).toISOString(),
    },
    notMade: notMade(timer),
  };
}

/** For whoever deploys a version and may be outside the operations group: nobody of that group is named. */
export function withoutActors(timer: PublicTimerStart): PublicTimerStart {
  return { ...timer, setBy: { ...timer.setBy, actorId: null }, lastStartByHand: null, notMade: timer.notMade.map((entry) => ({ ...entry, done: null })) };
}
