import type { StartByHandState, TimerStartEngineLack, TimerStartNotMade, TimerStartSchedule, TimerStartSetter, TimerStartWish } from "@bpmn-lean/platform-contracts";
import type { DefinitionTimer } from "@bpmn-lean/platform-engine-gateway";

import type { DefinitionReference } from "./contracts.js";
import type { PassOver } from "./damaged-entries.js";

/** What a new version is stored with beside its metadata; a version stored without it is held, so that it starts nothing by itself. */
export type NewTimerStart = Readonly<{
  /** The choice of the deployment, `null` for none: then the version before decides, and without one the installation. */
  choice: TimerStartWish | null;
  fallback: TimerStartWish;
  schedule: TimerStartSchedule | null;
  /**
   * The platform lost this version, which gets its number back, or the one before it, so that only the engine may know that an operator
   * held the timer. An `active` choice is not kept then: a date long past would start an instance.
   */
  afterLoss: boolean;
  atEpochMs: number;
}>;

/** That `actorId` is done with the first `count` dates of one reason. */
export type TimerStartMark = Pick<TimerStartNotMade, "reason" | "refusal" | "count"> & Readonly<{ actorId: string; atEpochMs: number }>;

/** A start by hand of a version that has a Timer start. */
export type StartByHand = Readonly<{ reference: DefinitionReference; processInstanceId: string; actorId: string; atEpochMs: number }>;

/** The timer of one stored version: what is wanted of it, and what the engine last told. */
export type StoredTimerStart = Readonly<{
  reference: DefinitionReference;
  startEventId: string;
  schedule: TimerStartSchedule | null;
  wanted: TimerStartWish;
  /** Counts the changes of `wanted`; the engine counts its own. */
  revision: number;
  setBy: TimerStartSetter;
  /** Of `operator` only. */
  actorId: string | null;
  /** Of `inherited`, and of `engine` where the engine held this version before. */
  fromVersion: number | null;
  setAtEpochMs: number;
  /** Whether the engine was told the last change and stands on it. */
  confirmed: boolean;
  /**
   * Whether a timer the engine has none for begins `held`: this one was held before, or the engine had it already. Begun `active` it
   * would start an instance for a date that passed long ago.
   */
  beginsHeld: boolean;
  /** `null` while the engine is not known to have the timer. */
  engine: DefinitionTimer | null;
  readAtEpochMs: number | null;
  /** Of `laterVersion` the wish of this one stands as it was, since only its timer in the engine is held. */
  engineLacks: TimerStartEngineLack | null;
  /** Of the counts in `engine`: one per reason at most, and none once the engine's timer began anew and counts from its beginning. */
  marks: readonly TimerStartMark[];
  /** The last start by hand that is confirmed or can still be; `replace` does not write it. */
  startByHand: Readonly<{ state: StartByHandState; processInstanceId: string; actorId: string; atEpochMs: number }> | null;
  /** Counts what was written to the row, so that of two writers who read the same one only the first is heard. */
  writes: number;
}>;

/** The timers of a process with the versions that decide which of them runs. */
export type ProcessTimerStarts = Readonly<{
  /** The newest version the engine registered: the only one whose timer runs. `null` for none. */
  running: number | null;
  /** The newest version that the engine registered before `running`, which is the one that `running` replaced. */
  replaced: number | null;
  /** The newest version but those the engine refused. It is later than `running` while it waits for the engine. */
  newest: number | null;
  /** Of every version that has one and was not refused, by version. */
  timers: readonly StoredTimerStart[];
}>;

export type TimerStartChange = Readonly<{
  reference: DefinitionReference;
  state: TimerStartWish;
  /** The revision the change was made on. */
  revision: number;
  actorId: string;
  atEpochMs: number;
}>;

export type TimerStartChangeOutcome =
  | Readonly<{ kind: "changed"; alsoHeld: readonly number[] }>
  /** The version is not stored, was refused or has no Timer start. */
  | Readonly<{ kind: "notFound" }>
  | Readonly<{ kind: "superseded"; version: number }>
  | Readonly<{ kind: "otherRevision" }>
  | Readonly<{ kind: "ended" }>
  /** The engine lacks this version, which cannot be released then, or the later one (`TimerStartEngineLack`). */
  | Readonly<{ kind: "lost"; isLater: boolean }>
  /** A release waits until the engine confirmed the hold, which it cannot while the version is not registered. */
  | Readonly<{ kind: "unconfirmed"; isRegistered: boolean }>;

export interface DefinitionTimerStartRepository {
  /** `passOver` is told of each timer that cannot be read; without it one fails the reading. */
  ofProcess(processId: string, passOver?: PassOver): Promise<ProcessTimerStarts>;
  /** Decides and stores a change (`changedTimers`) while no version of the process can be stored. */
  change(change: TimerStartChange): Promise<TimerStartChangeOutcome>;
  /** Stores `next` in the place of `read`; `false` when somebody wrote the row since `read`. */
  replace(read: StoredTimerStart, next: StoredTimerStart): Promise<boolean>;
  /** Keeps who starts an instance by hand and when, before the engine is asked; the same instance is kept once. */
  recordStartByHand(start: StartByHand): Promise<void>;
  /**
   * The timers of the running and the waiting versions and those the engine runs in the place of one it lacks: first the ones that are
   * not confirmed or lack something, then those with something that did not happen and nobody is done with. Which timer
   * cannot be read goes to `passOver`, and without it the list fails.
   */
  list(limit: number, passOver?: PassOver): Promise<readonly StoredTimerStart[]>;
}

/**
 * The processes with a timer to order or to read (`timerReadIntervals`), first those with one that is not confirmed and then those that
 * waited longest. Of the timers that ended, the one of the running version is read on, or without one there the latest before it: an
 * engine that was put back to an older state may run it again.
 */
export interface DueTimerProcesses {
  listDue(nowEpochMs: number, limit: number): Promise<readonly string[]>;
}

/** How long after a read of an engine's timer it is read again. */
export const timerReadIntervals = Object.freeze({
  /** Its next date has passed. */
  afterDateMs: 30_000,
  /** It is active and has not found its next date yet. */
  withoutDateMs: 5_000,
  /**
   * Every other one, held or not, and one that ended while no later one took its place. Only a read shows that Temporal was put back to a
   * state from before a hold, whose timer runs again although the platform tells it as held.
   */
  otherwiseMs: 300_000,
});
