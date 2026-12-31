/**
 * Why due steps of one instance wait, beside its open waits: the page's state says which waits are open and when they are due,
 * and a reading of the engine, with a time of its own, says why one of them waits. Only what the shown state still bears out is
 * said, so that the two never contradict each other.
 */
import { publicWaitingCause, WaitingCause, waitingStepsNotKnown } from "@bpmn-lean/platform-contracts";
import type { PublicCommittedExecution, PublicInstanceWaitingSteps, PublicWaitingCause, StateOccurrenceId, StateOpenWait, WaitingStep, WaitingStepsReading } from "@bpmn-lean/platform-contracts";
import { useCallback, useEffect } from "react";
import type { ReactNode } from "react";

import type { IncidentOperationsApi } from "./incident-operations-api.ts";
import { isCancellable } from "./instance-cancellation.ts";
import { usePagePart, type PartView } from "./page-part.ts";
import { readAgainAfterMs, useReadAgain } from "./read-again.ts";
import { dueText, WhatItWaitsFor } from "./waiting-steps.tsx";

/** What the list of open waits says of each wait, and below the list of the steps that it does not mark. */
export type WaitNotes = Readonly<{ of(wait: StateOpenWait): ReactNode; rest: ReactNode }>;

/** Reads why steps wait for as long as `isOn`, which is while the person sees the open waits of an instance that goes on. */
export function useInstanceWaits(api: Pick<IncidentOperationsApi, "getInstanceWaitingSteps">, processInstanceId: string, current: PublicCommittedExecution | null, isOn: boolean): PartView<PublicInstanceWaitingSteps> {
  const { view, load, loadAgain } = usePagePart(useCallback(async () => await api.getInstanceWaitingSteps(processInstanceId), [api, processInstanceId]));
  // A state that was read anew is shown with a reading of its time.
  useEffect(() => { if (isOn) void load(); }, [current, isOn, load]);
  useReadAgain({ isOn, afterMs: readAgainAfterMs.quiet, readAtMs: null, read: loadAgain });
  return view;
}

export function waitNotes(current: PublicCommittedExecution, view: PartView<PublicInstanceWaitingSteps>): WaitNotes {
  const waits = current.state.openWaits;
  // Of an instance that goes on no more nothing waits, whatever a reading from before says.
  const told = isCancellable(current) ? view : null;
  const reading = told === null || told === "unknown" || told.waitingSteps === null || told.waitingSteps === waitingStepsNotKnown ? null : told.waitingSteps;
  const readAtMs = told === null || told === "unknown" || told.readAt === null ? 0 : Date.parse(told.readAt);
  const marks = new Map<string, Readonly<{ step: WaitingStep; cause: PublicWaitingCause }>>();
  if (reading !== null) {
    const open = new Map(waits.map((wait) => [key(wait.id), wait]));
    for (const step of reading.steps) {
      const wait = open.get(key(step.occurrence));
      if (wait === undefined || (stateDue(wait) ?? 0) > readAtMs) continue;
      const cause = stillBorneOut(step, reading, open);
      if (cause !== undefined) marks.set(key(step.occurrence), { step, cause });
    }
  }
  const unmarked = reading === null ? 0 : reading.steps.length - marks.size + reading.moreSteps;
  return {
    of(wait) {
      const mark = marks.get(key(wait.id));
      const due = stateDue(wait) ?? (mark === undefined ? undefined : Date.parse(mark.step.dueAt));
      return (
        <>
          {due === undefined ? null : <>, due <time dateTime={new Date(due).toISOString()}>{dueText(new Date(due).toISOString())}</time></>}
          {mark === undefined ? null : <p data-ui="waiting-step">Due and waiting. <WhatItWaitsFor cause={mark.cause} own={wait.id.processInstanceId} hosting={current.state.instanceId} standstillPage="the Incidents page" /></p>}
        </>
      );
    },
    rest: (
      <>
        {waits.length === 0 || told === null ? null
          : told === "unknown" ? <p>Whether steps wait could not be asked.</p>
          : told.readAt === null ? <p>Whether steps wait was not read yet.</p>
          : told.waitingSteps === waitingStepsNotKnown ? <p>Which steps of this instance wait is not known.</p> : null}
        {unmarked === 0 ? null : <p>{unmarked === 1 ? "1 more step waited then that is not marked above." : `${unmarked} more steps waited then that are not marked above.`}</p>}
        {reading === null || readAtMs === 0 ? null : <p>What waits, and why, was read on <time dateTime={new Date(readAtMs).toISOString()}>{dueText(new Date(readAtMs).toISOString())}</time>; it may have changed since.</p>}
      </>
    ),
  };
}

/** Why `step` waits, as far as what it waits for is still open in the shown state. */
function stillBorneOut(step: WaitingStep, reading: WaitingStepsReading, open: ReadonlyMap<string, StateOpenWait>): PublicWaitingCause | undefined {
  if (step.cause === WaitingCause.Calls) return publicWaitingCause(step, { ...reading, awaitedCalls: reading.awaitedCalls.filter((call) => open.has(key(call))) });
  if (step.cause === WaitingCause.EarlierDates && !open.has(key(step.follows))) return undefined;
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
