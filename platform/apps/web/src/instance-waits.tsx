/**
 * Why due steps of one instance wait, beside its open waits: the page's state says which waits are open and when they are due,
 * and a reading of the engine, with a time of its own, says why one of them waits. Only what the shown state still bears out is
 * said, so that the two never contradict each other.
 */
import { publicInstant, publicWaitingCause, WaitingCause, waitingStepsNotKnown } from "@bpmn-lean/platform-contracts";
import type { PublicCommittedExecution, PublicInstanceWaitingSteps, PublicWaitingCause, StateOccurrenceId, StateOpenWait, WaitingStep, WaitingStepsReading } from "@bpmn-lean/platform-contracts";
import { useCallback, useEffect, useRef } from "react";
import type { ReactNode } from "react";

import type { IncidentOperationsApi } from "./incident-operations-api.ts";
import { isCancellable } from "./instance-cancellation.ts";
import { usePagePart, type PartView } from "./page-part.ts";
import { readAgainAfterMs, useReadAgain } from "./read-again.ts";
import { zonedDate } from "./timer-start-texts.ts";
import { WhatItWaitsFor } from "./waiting-steps.tsx";

/** What the list of open waits says of each wait, and below the list of the steps that it does not mark. */
export type WaitNotes = Readonly<{ of(wait: StateOpenWait): ReactNode; rest: ReactNode }>;

/** Reads why steps wait for as long as `isOn`, which is while the person sees the open waits of an instance that goes on. */
export function useInstanceWaits(api: Pick<IncidentOperationsApi, "getInstanceWaitingSteps">, processInstanceId: string, current: PublicCommittedExecution | null, isOn: boolean): PartView<PublicInstanceWaitingSteps> {
  // A question that is under way answers the next one too: some pages read their state twice a second.
  const underWay = useRef<Promise<PublicInstanceWaitingSteps> | null>(null);
  const { view, load, loadAgain } = usePagePart(useCallback(async () => {
    underWay.current ??= api.getInstanceWaitingSteps(processInstanceId).finally(() => { underWay.current = null; });
    return await underWay.current;
  }, [api, processInstanceId]));
  // A state of a new revision is shown with a reading of its time.
  useEffect(() => { if (isOn) void load(); }, [current?.revision, isOn, load]);
  useReadAgain({ isOn, afterMs: readAgainAfterMs.quiet, readAtMs: null, read: loadAgain });
  return view;
}

export function waitNotes(current: PublicCommittedExecution, view: PartView<PublicInstanceWaitingSteps>): WaitNotes {
  const waits = current.state.openWaits;
  // Of an instance that goes on no more nothing waits, whatever a reading from before says.
  const told = isCancellable(current) ? view : null;
  const reading = told === null || told === "unknown" || told.waitingSteps === null || told.waitingSteps === waitingStepsNotKnown ? null : told.waitingSteps;
  const readAt = told === null || told === "unknown" ? null : told.readAt;
  const marks = new Map<string, Readonly<{ step: WaitingStep; cause: PublicWaitingCause }>>();
  if (reading !== null) {
    const open = new Map(waits.map((wait) => [key(wait.id), wait]));
    for (const step of reading.steps) {
      const wait = open.get(key(step.occurrence));
      // A step that is tried again keeps its identity and gets a new date, so only the same date is the same wait.
      if (wait === undefined || (stateDue(wait) ?? Date.parse(step.dueAt)) !== Date.parse(step.dueAt)) continue;
      const cause = stillBorneOut(step, reading, open);
      if (cause !== undefined) marks.set(key(step.occurrence), { step, cause });
    }
  }
  const unmarked = reading === null ? 0 : reading.steps.length - marks.size + reading.moreSteps;
  // A reading from before a date passed says nothing of its step, so the page says of when the reading is.
  const passed = reading === null && told !== null && told !== "unknown" && told.waitingSteps === null
    && waits.some((wait) => (stateDue(wait) ?? Infinity) < Date.now() - passedAfterMs);
  return {
    of(wait) {
      const mark = marks.get(key(wait.id));
      const dueMs = stateDue(wait) ?? (mark === undefined ? undefined : Date.parse(mark.step.dueAt));
      const due = dueMs === undefined ? null : publicInstant(dueMs);
      return (
        <>
          {due === null ? null : <>, due <Told at={due} /></>}
          {mark === undefined ? null : <p data-ui="waiting-step">Due and waiting. <WhatItWaitsFor cause={mark.cause} own={wait.id.processInstanceId} hosting={current.state.instanceId} standstillPage="the Incidents page" /></p>}
        </>
      );
    },
    rest: (
      <>
        {waits.length === 0 || told === null ? null
          : told === "unknown" ? <p>Whether steps that are due are held up could not be asked.</p>
          : told.readAt === null ? <p>Whether steps that are due are held up was not read yet.</p>
          : told.waitingSteps === waitingStepsNotKnown ? <p>Which steps that are due are held up is not known.</p> : null}
        {passed && readAt !== null ? <p>A step whose date has passed may have run since this page was read. When the engine was last asked, on <Told at={readAt} />, it told of no step that waits.</p> : null}
        {reading === null || readAt === null ? null : <p>What waits, and why, was read on <Told at={readAt} />; it may have changed since.</p>}
        {unmarked === 0 ? null : <p>{unmarked === 1 ? "At that time 1 step that is not marked above was due and waited." : `At that time ${unmarked} steps that are not marked above were due and waited.`}</p>}
      </>
    ),
  };
}

/** A date is told as passed once it is this long past, as a step is listed as waiting only then. */
const passedAfterMs = 60_000;

/** A date of the instance page, in UTC, by which the engine runs, and in the zone of the reader. */
function Told({ at }: Readonly<{ at: string }>) {
  return <time dateTime={at}>{zonedDate(at)}</time>;
}

/** Why `step` waits, as far as what it waits for is still open in the shown state. */
function stillBorneOut(step: WaitingStep, reading: WaitingStepsReading, open: ReadonlyMap<string, StateOpenWait>): PublicWaitingCause | undefined {
  if (step.cause === WaitingCause.Calls) return publicWaitingCause(step, { ...reading, awaitedCalls: reading.awaitedCalls.filter((call) => open.has(key(call))) });
  if ((step.cause === WaitingCause.EarlierDates || step.cause === WaitingCause.FreePlace) && !open.has(key(step.follows))) return undefined;
  return publicWaitingCause(step, reading);
}

/** When a Timer or a job is due, which the state itself says. */
function stateDue({ detail }: StateOpenWait): number | undefined {
  const due = detail.kind === "timer" ? detail["deadlineMs"] : detail.kind === "job" ? detail["dueMs"] : undefined;
  return typeof due === "number" ? due : undefined;
}

function key({ processInstanceId, elementId, activation, role }: StateOccurrenceId): string {
  return JSON.stringify([processInstanceId, elementId, activation, role ?? null]);
}
