/**
 * Event History of a host chain for hosted tests: one Run's history read in small pages, the histories of every Run
 * of a chain, and the replay of closed Runs against this package's Workflow bundle.
 */
import type { Client } from "@temporalio/client";

import { runHistoryEvents, type RunHistoryEvent } from "./run-history.js";
import { replayHistory } from "./worker.js";

export type { RunHistoryEvent };
export type RunHistory = Readonly<{ events: RunHistoryEvent[] }>;

/** A Run's whole Event History (`runHistoryEvents`). */
export async function fetchRunHistory(client: Client, workflowId: string, runId?: string): Promise<RunHistory> {
  const events: RunHistoryEvent[] = [];
  for await (const event of runHistoryEvents(client, workflowId, runId)) events.push(event);
  return { events };
}

/** The Event Histories of the chain's Runs, newest first; a Run's start names the Run it continued. */
export async function chainHistories(client: Client, workflowId: string): Promise<RunHistory[]> {
  const histories: RunHistory[] = [];
  for (let runId: string | undefined = undefined; ;) {
    const history = await fetchRunHistory(client, workflowId, runId);
    histories.push(history);
    runId = history.events[0]?.workflowExecutionStartedEventAttributes?.continuedExecutionRunId ?? undefined;
    if (runId === undefined || runId === "") return histories;
  }
}

/**
 * Replays closed Runs only, and rejects any other. `EngineWorker.runReplayHistory` settles on the replay Worker's eviction,
 * which sdk-core requests after the first activation that is no longer replaying (`replay/mod.rs`,
 * `get_post_activate_hook`, SDK 1.27.0); the replay of an open Run's history never settled in the hosted runs of
 * 2026-11-13.
 */
export async function replayClosedRuns(workflowId: string, histories: readonly RunHistory[]): Promise<void> {
  for (const history of histories) {
    const last = history.events.at(-1);
    if (last?.workflowExecutionContinuedAsNewEventAttributes == null && last?.workflowExecutionCompletedEventAttributes == null) {
      throw new Error(`a Run of ${workflowId} that neither continued as new nor completed is not replayed`);
    }
    await replayHistory(history, workflowId);
  }
}
