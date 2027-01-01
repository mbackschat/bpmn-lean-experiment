/** What the pages say of a process's timer. They speak to somebody who knows the process and not the engine. */
import { StartByHandState, TimerStartEngineLack, TimerStartNotMadeReason, TimerStartSetter, TimerStartState, TimerStartWish, openNotMade } from "@bpmn-lean/platform-contracts";
import type { PublicTimerStart, PublicTimerStartNotMade, TimerStartSchedule } from "@bpmn-lean/platform-contracts";

import { refusedDateMessage } from "./start-refusal.ts";

export const pausedText = "Automatic starts are paused. Starts by hand are available.";

/** Beside the choice at the deployment form, `null` for none. Nobody reads the model before it is deployed, so it is said of every model. */
export function choiceText(choice: TimerStartWish | null): string {
  switch (choice) {
    case null:
      return "A held timer stays held. The timer of a new process is active, unless this installation holds new timers. An active timer whose date has passed starts one instance at once.";
    case TimerStartWish.Active:
      return "If the timer's date has already passed, one instance starts at once.";
    case TimerStartWish.Held:
      return "The timer starts no instance until somebody releases it under Operations, Timers.";
  }
}

export const startBesideTimerText =
  "A timer can start this process as well. Your start is an extra one. It neither replaces nor moves a start of the timer.";

/** After an explicit choice of `active` that was not followed. */
export const notStartedAsChosenText =
  "Not started as you chose, because this platform had lost a version of the process. The engine's own state was kept. Release the timer in Operations if it should run.";

const dateForm = { day: "numeric", month: "long", year: "numeric" } as const;
const timeForm = { hour: "2-digit", minute: "2-digit", hourCycle: "h23" } as const;

function told(at: string, timeZone: string): Readonly<{ date: string; time: string }> {
  const instant = new Date(at);
  const seconds = instant.getUTCSeconds() === 0 ? {} : { second: "2-digit" } as const;
  return {
    date: new Intl.DateTimeFormat("en-GB", { ...dateForm, timeZone }).format(instant),
    time: new Intl.DateTimeFormat("en-GB", { ...timeForm, ...seconds, timeZone }).format(instant),
  };
}

/** A date in UTC, by which timers run, and in the zone of the person who reads it. */
export function zonedDate(at: string, timeZone: string = new Intl.DateTimeFormat().resolvedOptions().timeZone): string {
  const utc = told(at, "UTC");
  const here = told(at, timeZone);
  const text = `${utc.date}, ${utc.time} UTC`;
  if (here.date === utc.date && here.time === utc.time) return text;
  return `${text} (${here.date === utc.date ? here.time : `${here.date}, ${here.time}`} ${timeZone})`;
}

export function timerName({ processId, version }: Pick<PublicTimerStart, "processId" | "version">): string {
  return `${processId}, version ${version}`;
}

/** Of a version that the engine has not taken or whose timer it has not confirmed: why an instance of the old version can still begin after a new one was deployed. */
export const versionBeforeText = "Until then a version before it goes on starting instances if its timer is active.";

export function stateText({ state, pending, engineLacks }: Pick<PublicTimerStart, "state" | "pending" | "engineLacks">): string {
  switch (engineLacks) {
    case TimerStartEngineLack.Version:
      return "The engine has lost this version, as after it was put back to an older state. The version starts nothing by itself until the process is deployed again.";
    case TimerStartEngineLack.LaterVersion:
      return pending
        ? "The engine has lost the later version of this process and runs this one again. It is told to hold the timer, but can still start an instance by itself."
        : "Held, since the engine has lost the later version of this process. Nothing starts by itself until the process is deployed again.";
    case null:
  }
  switch (state) {
    case TimerStartState.Active:
      return pending
        ? `Active, but the engine has not confirmed it yet, so a start may not come. ${versionBeforeText}`
        : "Active. It starts instances by itself.";
    case TimerStartState.Held:
      return pending
        ? "Held. The engine has not confirmed it yet; until then an instance can still start by itself, of this version if it already runs, or of a version before it."
        : pausedText;
    case TimerStartState.Finished:
      return "Finished. It has no further date.";
    case TimerStartState.Replaced:
      return "Replaced. A later version starts the process now.";
    case TimerStartState.Stopped:
      return "Stopped by the engine. It starts nothing more. A new version of the process gets a new timer.";
  }
}

/** The engine is asked at least every five minutes where nothing is wrong. */
const oldReadingMs = 600_000;

/** How old what is shown of a timer is, `null` while it is as fresh as readings are. */
export function ageText({ readAt }: Pick<PublicTimerStart, "readAt">, nowMs: number, timeZone?: string): string | null {
  return readAt === null || nowMs - Date.parse(readAt) < oldReadingMs ? null
    : `As it was on ${zonedDate(readAt, timeZone)}. The engine has told nothing newer of this timer since, so it may be different now.`;
}

/** Who decided that the timer is active or held. */
export function sourceText({ setBy: { by, actorId, fromVersion } }: Pick<PublicTimerStart, "setBy">): string {
  switch (by) {
    case TimerStartSetter.Default:
      return "By the setting of this installation";
    case TimerStartSetter.Inherited:
      return `Inherited from version ${String(fromVersion)}`;
    case TimerStartSetter.Deployment:
      return "Chosen at the deployment of this version";
    case TimerStartSetter.Operator:
      return `Set by ${actorId ?? "an operator"}`;
    case TimerStartSetter.Engine:
      return fromVersion === null ? "Taken over from the engine, where the timer was in this state" : "Held because the version before it was held in the engine";
    case TimerStartSetter.Update:
      return "Held by an update of this platform, since the version never started anything by itself before";
    case TimerStartSetter.Recovered:
      return "Decided after this platform had lost a version of the process or could not read its record";
  }
}

export function scheduleText(schedule: TimerStartSchedule | null, timeZone?: string): string {
  if (schedule === null) return "Not known, since this version is older than this page";
  switch (schedule.kind) {
    case "date":
      return `Once, on ${zonedDate(schedule.at, timeZone)}`;
    case "duration":
      return schedule.ms === 0 ? "Once, as soon as the version was deployed" : `Once, ${duration(schedule.ms)} after the version was deployed`;
    case "cycle":
      return `Every ${duration(schedule.periodMs).replace(/^1 (?=[a-z]+$)/u, "")}${schedule.repetitions === null ? "" : `, ${counted(schedule.repetitions, "time")} in all`}`;
    case "cron":
      return `By the rule ${schedule.expression}`;
  }
}

/** Whether a timer can have no further date. One of a version older than this page can. */
function canRunOut(schedule: TimerStartSchedule | null): boolean {
  switch (schedule?.kind) {
    case "cycle":
      return schedule.repetitions !== null;
    case "cron":
      return false;
    case "date":
    case "duration":
    case undefined:
      return true;
  }
}

export const untilDeployedText = "None until the process is deployed again";

/** A timer that runs is read again within this time after each of its dates. */
const lateDateMs = 60_000;

/** The next date, of a held timer the one it would keep, which is not known between its passing and the next reading. `nowMs` is when the timer was read. */
export function nextText(
  { state, nextDueAt, pending, engineLacks, schedule }: Pick<PublicTimerStart, "state" | "nextDueAt" | "pending" | "engineLacks" | "schedule">, nowMs: number, timeZone?: string,
): string {
  if (engineLacks !== null) return untilDeployedText;
  switch (state) {
    case TimerStartState.Active:
      if (nextDueAt === null) return pending ? "None before the engine has confirmed the timer" : "Not known yet";
      return nowMs - Date.parse(nextDueAt) <= lateDateMs ? zonedDate(nextDueAt, timeZone)
        : `Was due on ${zonedDate(nextDueAt, timeZone)}; the engine has not told what became of it`;
    case TimerStartState.Held:
      if (nextDueAt !== null) return `None while it is held. Released now, it would start next on ${zonedDate(nextDueAt, timeZone)}`;
      return `None while it is held. ${canRunOut(schedule) ? "No further date is known." : "Released, it goes on with its next date."}`;
    case TimerStartState.Finished:
    case TimerStartState.Replaced:
    case TimerStartState.Stopped:
      return "None";
  }
}

/** Since when what is wanted of a timer stands, `null` where the timer does not follow it any more. */
export function sinceText({ state, pending, engineLacks, setBy }: Pick<PublicTimerStart, "state" | "pending" | "engineLacks" | "setBy">, timeZone?: string): string | null {
  if (engineLacks !== null || state !== TimerStartState.Active && state !== TimerStartState.Held) return null;
  const wish = state === TimerStartState.Active ? "Active" : "Held";
  return pending ? `${wish} as asked for on ${zonedDate(setBy.at, timeZone)}, but not confirmed by the engine yet` : `${wish} since ${zonedDate(setBy.at, timeZone)}`;
}

export function requestedText(startingDueAt: string, timeZone?: string): string {
  return `Start requested for ${zonedDate(startingDueAt, timeZone)}. No instance is confirmed yet.`;
}

export function startedText(dueAt: string, timeZone?: string): string {
  return `Started for ${zonedDate(dueAt, timeZone)}`;
}

export function byHandText({ state, actorId, at }: NonNullable<PublicTimerStart["lastStartByHand"]>, timeZone?: string): string {
  return state === StartByHandState.Started
    ? `Started by hand by ${actorId} on ${zonedDate(at, timeZone)}`
    : `Start by hand requested by ${actorId} on ${zonedDate(at, timeZone)}. No instance is confirmed yet.`;
}

/** Why there is no instance for these dates, and what somebody can do. */
export function notMadeText(entry: PublicTimerStartNotMade, timeZone?: string): string {
  const { reason, refusal, refusalReason, count, atLeast, firstDueAt, lastDueAt } = entry;
  const dates = `${counted(count, "date")}${atLeast ? " or more" : ""}`;
  const when = count === 1 ? `on ${zonedDate(lastDueAt, timeZone)}` : `from ${zonedDate(firstDueAt, timeZone)} to ${zonedDate(lastDueAt, timeZone)}`;
  switch (reason) {
    case TimerStartNotMadeReason.Refused:
      return `The engine refused to start the process at ${dates}, ${when}. ${refusedDateMessage(String(refusal), "timer", refusalReason)}`;
    case TimerStartNotMadeReason.Skipped:
      return `The timer started no instance at ${dates}, ${when}, because another date was late or its start still under way. These dates are not made up.`;
    case TimerStartNotMadeReason.AnswerLost:
      return `Whether an instance started at ${dates}, ${when}, is not known, because the answer was lost. Look for it under Process instances before you start one by hand.`;
  }
}

/** What the button at an entry marks as done, since a timer can have an entry for each reason. */
export function doneActionName(timer: PublicTimerStart, { reason, refusal }: PublicTimerStartNotMade): string {
  const dates = {
    [TimerStartNotMadeReason.Refused]: `dates refused with ${String(refusal)}`,
    [TimerStartNotMadeReason.Skipped]: "skipped dates",
    [TimerStartNotMadeReason.AnswerLost]: "dates with a lost answer",
  }[reason];
  return `Mark as done: ${dates} of ${timerName(timer)}`;
}

/** Who is done with how many of these dates, `null` while nobody is. */
export function doneText(entry: PublicTimerStartNotMade, timeZone?: string): string | null {
  const { done, count } = entry;
  if (done === null) return null;
  const by = `by ${done.actorId} on ${zonedDate(done.at, timeZone)}`;
  const open = openNotMade(entry);
  return open === 0 ? `Marked as done ${by}` : `${counted(Math.min(done.count, count), "date")} marked as done ${by}, ${open} since`;
}

export type TimerQuestion = Readonly<{ title: string; confirm: string; cancel: string; consequences: readonly string[] }>;

/** What somebody is asked before a timer is held or released. */
export function changeQuestion(timer: PublicTimerStart, wish: TimerStartWish, timeZone?: string): TimerQuestion {
  const name = timerName(timer);
  if (wish === TimerStartWish.Active) {
    return {
      title: `Release the timer of ${name}?`, confirm: "Release timer", cancel: "Keep it held",
      consequences: [
        timer.nextDueAt === null && canRunOut(timer.schedule)
          ? "The page knows no further date of this timer. If its last date has passed, nothing will start."
          : "The process starts instances by itself again, from the first date after the release.",
        "Dates that passed while the timer was held are not made up.",
      ],
    };
  }
  return {
    title: `Hold the timer of ${name}?`, confirm: "Hold timer", cancel: "Keep it active",
    consequences: [
      "The process starts no instance by itself until somebody releases the timer. Dates that pass meanwhile are not made up.",
      "Instances that already run go on, and you can still start one by hand.",
      ...(timer.startingDueAt === null ? [] : [`The start for ${zonedDate(timer.startingDueAt, timeZone)} is already requested, so its instance can still begin.`]),
    ],
  };
}

/** What a change came to, as the engine stands to it now. */
export function changedText(timer: PublicTimerStart, alsoHeld: readonly number[]): string {
  const later = alsoHeld.length === 0 ? "" : ` ${alsoHeld.length === 1 ? "Version" : "Versions"} ${new Intl.ListFormat("en").format(alsoHeld.map(String))}, which ${
    alsoHeld.length === 1 ? "waits" : "wait"} for the engine, ${alsoHeld.length === 1 ? "is" : "are"} held as well.`;
  return `${standingText(timer)}${later}`;
}

function standingText(timer: PublicTimerStart): string {
  if (timer.pending && timer.engineLacks === null) {
    const name = timerName(timer);
    if (timer.state === TimerStartState.Held) {
      return `Not held yet. The engine has not confirmed the hold of ${name}; if this version already runs, an instance can still start by itself.`;
    }
    if (timer.state === TimerStartState.Active) return `Not active yet. The engine has not confirmed the timer of ${name}, so a start may not come.`;
  }
  return `The timer of ${timerName(timer)}: ${stateText(timer)}`;
}

const units = [["day", 86_400_000], ["hour", 3_600_000], ["minute", 60_000], ["second", 1_000], ["millisecond", 1]] as const;

function duration(ms: number): string {
  let rest = ms;
  const parts: string[] = [];
  for (const [unit, unitMs] of units) {
    const amount = Math.floor(rest / unitMs);
    if (amount > 0) parts.push(counted(amount, unit));
    rest -= amount * unitMs;
  }
  return new Intl.ListFormat("en").format(parts);
}

function counted(count: number, noun: string): string {
  return `${count} ${noun}${count === 1 ? "" : "s"}`;
}
