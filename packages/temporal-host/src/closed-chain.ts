/**
 * What a chain that closed had committed. A Query tells it, as the last Run's handlers replay it, but not of every chain:
 * the server refuses the Query of a Run that closed before it completed a Workflow Task, and of one whose Workflow Task had
 * failed until its third attempt, for good (Server 1.31.2, `service/history/api/queryworkflow/api.go` 115-145); and the
 * Query of a chain no Worker can replay any more fails each time, with the code of a Query nobody registered
 * (`service/matching/matching_engine.go` 1126-1127). Whoever repeats such a Query waits without end. What an operator
 * terminates is just such a chain, so the server's own records are asked then, which take no Worker: the argument the last
 * Run was handed, which holds all that earlier Runs committed, what that Run answered each Update, and what it asked of its
 * Activities. Of a chain that still runs they tell the Signals it threw alone (`thrownBy`).
 */
import {
  QueryNotRegisteredError, WorkflowNotFoundError, WorkflowUpdateFailedError, isGrpcServiceError, type Client, type QueryRejectedError, type WorkflowExecutionDescription,
  type WorkflowHandle,
} from "@temporalio/client";

import { ResultKind, type KeptStart, type ProcessResult, type RunProcessArgs } from "./host-contract.js";
import type { EmitRequest, HeldIntents, PopulationActivities, RegistrationRequest } from "./population-contract.js";
import type { ReachOutcome } from "./port.js";
import { EndedUnreadableError } from "./process-port.js";
import { emitSettledSignal } from "./protocol.js";
import { activityRequest, runHistoryBackwards, runHistoryEvents, signalArgument, workflowInput, workflowResult, type ReadPlaces, type RunHistoryEvent } from "./run-history.js";
import type { RunEnd } from "./run-verdict.js";
import { isServersNotFound } from "./status-detail.js";
import { Transmissions, runIsClosing } from "./transmissions.js";

/** `temporal.api.enums.v1.WorkflowExecutionStatus`, whose names the SDK's client does not export. */
type ChainStatus = QueryRejectedError["status"];

/**
 * Whether a chain of each status never runs again; one this SDK does not know has no entry and is no such evidence. A
 * successor's Run or a resumed one still takes what its predecessor was sent.
 */
export const closedForGood: Readonly<Record<ChainStatus, boolean>> = {
  0: false, // UNSPECIFIED
  1: false, // RUNNING
  2: true, // COMPLETED
  3: true, // FAILED
  4: true, // CANCELED
  5: true, // TERMINATED
  6: false, // CONTINUED_AS_NEW
  7: true, // TIMED_OUT
  8: false, // PAUSED
};

/** The gRPC status of a request the state of what it addresses forbids ([status codes](https://grpc.github.io/grpc/core/md_doc_statuscodes.html)). */
const grpcFailedPrecondition = 9;

/**
 * What the server says of a Run it puts no Query to, by the state it keeps of it: it completed no Workflow Task, or its
 * Workflow Task failed until the third attempt (Server 1.31.2, `service/history/consts/const.go` 115,
 * `service/history/api/queryworkflow/api.go` 115-145). A closed Run keeps that state. The status alone does not tell them,
 * since a namespace active in another cluster has it too; the typed detail does not either, since a state that only is not
 * ready yet carries the same.
 */
const unaskable = ["Workflow execution closed before WorkflowTaskStarted event", "Unable to query workflow due to Workflow Task in failed state."];

/** Whether `error` is the server's word that it puts no Query to the Run, by the state it keeps of it. */
export function isUnaskable(error: unknown): boolean {
  for (let cause: unknown = error; cause instanceof Error; cause = cause.cause) {
    if (isGrpcServiceError(cause) && cause.code === grpcFailedPrecondition) {
      const said = cause.details || cause.message;
      return unaskable.some((text) => said.includes(text));
    }
  }
  return false;
}

/**
 * What `ask` reads of the chain `workflowId` by a Query. `EndedUnreadableError` once the chain was terminated and its last
 * Run answers none: the server puts it no Query, or no Worker that took one could run it. Temporal must say so of the very
 * Run that refused, before the refusal and after it, since a Reset may give the chain another Run at any moment. A Query
 * that fails otherwise, as for a lost connection, is thrown as it failed.
 */
export async function askChain<T>(client: Client, workflowId: string, ask: (chain: WorkflowHandle) => Promise<T>): Promise<T> {
  try {
    return await ask(client.workflow.getHandle(workflowId));
  } catch (error) {
    if (!refusedByRun(error)) throw error;
    const runId = await terminatedRun(client, workflowId);
    if (runId === null) throw error;
    try {
      return await ask(client.workflow.getHandle(workflowId, runId));
    } catch (refused) {
      if (!refusedByRun(refused) || await terminatedRun(client, workflowId) !== runId) throw refused;
      throw new EndedUnreadableError(workflowId, refused);
    }
  }
}

/** A Worker that cannot replay a Run fails its Query with the code of one that is not registered (`committedBy`). */
const refusedByRun = (error: unknown): boolean => isUnaskable(error) || error instanceof QueryNotRegisteredError;

/** The chain's last Run when somebody or the server terminated it, else `null`. */
async function terminatedRun(client: Client, workflowId: string): Promise<string | null> {
  const { runId, status } = await client.workflow.getHandle(workflowId).describe();
  return status.name === "TERMINATED" ? runId : null;
}

/** What a closed Run did with an Update. */
export type Taken =
  /** It never accepted it, and now never will. */
  | { readonly kind: "never" }
  | { readonly kind: "answered"; readonly answer: unknown }
  /** It accepted it, so its handler ran and may have committed, but no answer was recorded. */
  | { readonly kind: "unanswered" };

/** The last Run of a chain, by what its history tells of the Signals it threw. */
export interface ThrowingRun {
  /** What it was handed. Its first Event keeps that for as long as Temporal retains the Run. */
  readonly args: RunProcessArgs;
  /** Whether it completed a Workflow Task; one that did not took nothing. */
  readonly tasked: boolean;
  /** Whether it may still go on. */
  readonly open: boolean;
  /**
   * What it records of the Signals thrown by the commit at `revision`: `settled` once the ingress said that it dealt with them,
   * else those that an offer told, `undefined` for neither. A settlement comes after the offer, so the later of the two decides,
   * and it stands near the Run's end as a rule: the history is read from there.
   */
  readonly handOff: (revision: number, places: ReadPlaces) => Promise<HeldIntents | "settled" | undefined>;
}

/** The last Run of a chain that closed for good, by the server's records alone. */
export interface ClosedRun extends ThrowingRun {
  readonly taken: (updateId: string) => Promise<Taken>;
  /**
   * What the population start did that its first Workflow Task took and nobody had asked for by then: the request of its
   * registration tells it, or the Run's result when the start committed nothing; `undefined` when neither does.
   */
  readonly startOutcome: () => Promise<ReachOutcome | undefined>;
}

/**
 * What `ask` reads of the chain `workflowId` by a Query. When that fails and the chain closed for good, what `recorded`
 * finds in the server's records of its last Run, unless that is `undefined`: then only a replay could tell, and the
 * Query's failure is thrown. The failure itself says nothing of the chain, whatever it is, since a Worker's own defect or
 * a lost connection fails a Query as well; `replaced` is told the one that an answer from the records would hide.
 */
export async function committedBy<T>(client: Client, workflowId: string, ask: () => Promise<T>,
  recorded: (run: ClosedRun) => Promise<T | undefined>, replaced?: (error: unknown) => void): Promise<T> {
  try {
    return await ask();
  } catch (error) {
    const run = await lastRunClosed(client, workflowId);
    const found = run === null ? undefined : await recorded(run);
    if (found === undefined) throw error;
    replaced?.(error);
    return found;
  }
}

/** Whose Signals are asked for: `askedMs`, when they first were, by the server's clock; `reading`, whether an earlier attempt that got no answer already reads the history. */
interface ThrownAsk {
  readonly workflowId: string;
  readonly askedMs: number;
  readonly reading: boolean;
}

/**
 * What `ask` reads by a Query of the Signals that a chain threw. When that fails, what `recorded` finds in the history of its
 * last Run, open or closed: a commit's Signals never change, and they are offered only once they stand there, so the chain itself
 * says nothing else. `undefined` is no answer, as for `committedBy`. A Query that nobody answers takes half an
 * attempt, so one that goes on `reading` puts it only once the history told nothing. `unanswered` is told why the history is read.
 */
export async function thrownBy<T>(client: Client, { workflowId, askedMs, reading }: ThrownAsk, ask: () => Promise<T>,
  recorded: (run: ThrowingRun) => Promise<T | undefined>, unanswered: (error: unknown) => void): Promise<T> {
  if (reading) {
    const run = await lastRunThrowing(client, workflowId, askedMs);
    const found = run === null ? undefined : await recorded(run);
    return found === undefined ? ask() : found;
  }
  try {
    return await ask();
  } catch (error) {
    const run = await lastRunThrowing(client, workflowId, askedMs);
    if (run === null) throw error;
    unanswered(error);
    const found = await recorded(run);
    if (found === undefined) throw error;
    return found;
  }
}

/** The chain's last Run, `null` where its history may not yet tell all that the Run was sent before `askedMs`. */
async function lastRunThrowing(client: Client, workflowId: string, askedMs: number): Promise<ThrowingRun | null> {
  const { runId, status, raw } = await client.workflow.getHandle(workflowId).describe();
  if (closedForGood[status.code]) return recordsOf(client, workflowId, runId, false);
  if (status.name !== "RUNNING" && status.name !== "PAUSED") return null;
  return inTaskSince(raw.pendingWorkflowTask, askedMs) ? null : recordsOf(client, workflowId, runId, true);
}

/** `temporal.api.enums.v1.PendingWorkflowTaskState`, a Workflow Task that a Worker has. */
const taskStarted = 2;

/**
 * Whether a Worker has had `task` since `askedMs` or longer. The server keeps a Signal that comes meanwhile out of the
 * history until that Task ends (Server 1.31.2, `service/history/workflow/mutable_state_impl.go`, `closeTransactionPrepareEvents`),
 * at the latest by its timeout, so the word that Signals are dealt with may be missing there, and they would act twice.
 */
function inTaskSince(task: WorkflowExecutionDescription["raw"]["pendingWorkflowTask"], askedMs: number): boolean {
  if (task?.state !== taskStarted) return false;
  const { seconds, nanos } = task.startedTime ?? {};
  return seconds == null || seconds.toNumber() * 1_000 + Math.floor((nanos ?? 0) / 1_000_000) <= askedMs;
}

/** The chain's last Run when it closed for good, else `null`. */
async function lastRunClosed(client: Client, workflowId: string): Promise<ClosedRun | null> {
  // One Run is judged and read: a Reset may give the chain another meanwhile, whose argument says nothing of what it took.
  const { runId, status } = await client.workflow.getHandle(workflowId).describe();
  if (!closedForGood[status.code]) return null;
  const run = await recordsOf(client, workflowId, runId, false);
  return { ...run,
    taken: async (updateId) => run.tasked ? takenBy(client, workflowId, runId, updateId) : { kind: "never" },
    startOutcome: async () => run.tasked ? keptStart(client, workflowId, runId) : undefined,
  };
}

/**
 * The Run `runId`, read forward to the first completed Workflow Task. It leaves no place for another attempt: few Events
 * stand there, but that bounds their count and not the time they take, so an attempt that cannot read them within its own
 * begins again at the first, however often it is made (`keptStart` too).
 */
async function recordsOf(client: Client, workflowId: string, runId: string, open: boolean): Promise<ThrowingRun> {
  let started: RunHistoryEvent | undefined;
  let tasked = false;
  for await (const event of runHistoryEvents(client, workflowId, runId)) {
    started ??= event;
    tasked = event.workflowTaskCompletedEventAttributes != null;
    if (tasked) break;
  }
  const args = await workflowInput<RunProcessArgs>(client, workflowId, started);
  if (args === undefined) throw new TypeError(`the Run ${runId} of ${workflowId} holds no argument`);
  return { args, tasked, open, handOff: (revision, places) => handOffOf(client, workflowId, runId, revision, places) };
}

/**
 * What `ClosedRun.startOutcome` finds in the Run `runId`: the commands of a Workflow Task follow its completion. No place
 * is left for another attempt, since a reader ends with that one Task, which schedules no more than `pendingTimers` Timers
 * and at most `pendingActivities` Activities and as many timers of delayed runs (`capacity.ts`). Beside
 * them stand the Updates in flight and what Temporal records
 * of the Activities, in all a few hundred Events; only Signals or cancellations sent by somebody else could add to them.
 * That bounds their count, not the time a slow server takes for them.
 */
async function keptStart(client: Client, workflowId: string, runId: string): Promise<ReachOutcome | undefined> {
  let tasked = false;
  for await (const event of runHistoryEvents(client, workflowId, runId)) {
    if (tasked && event.workflowTaskStartedEventAttributes != null) return undefined;
    tasked ||= event.workflowTaskCompletedEventAttributes != null;
    let kept: Partial<KeptStart> | undefined;
    if (event.activityTaskScheduledEventAttributes?.activityType?.name === ("registerPopulation" satisfies keyof PopulationActivities)) {
      kept = await activityRequest<RegistrationRequest>(client, workflowId, event);
    } else if (event.workflowExecutionCompletedEventAttributes != null) {
      kept = await workflowResult<ProcessResult>(client, workflowId, event) as Partial<KeptStart> | undefined;
    }
    if (kept?.populationStart != null) return kept.populationStart;
  }
  return undefined;
}

/** What `ThrowingRun.handOff` finds in the Run `runId`. */
async function handOffOf(client: Client, workflowId: string, runId: string, revision: number, places: ReadPlaces): Promise<HeldIntents | "settled" | undefined> {
  for await (const event of runHistoryBackwards(client, workflowId, runId, places)) {
    if (await settles(client, workflowId, event, revision)) return "settled";
    if (event.activityTaskScheduledEventAttributes?.activityType?.name !== ("offerEmit" satisfies keyof PopulationActivities)) continue;
    const request = await activityRequest<EmitRequest>(client, workflowId, event);
    if (request?.reference.revision === revision && request.told !== null) return request.told;
  }
  return undefined;
}

/** Whether `event` is the arrival of the ingress' word that it dealt with the Signals of the commit at `revision`. */
async function settles(client: Client, workflowId: string, event: RunHistoryEvent, revision: number): Promise<boolean> {
  return event.workflowExecutionSignaledEventAttributes?.signalName === emitSettledSignal.name &&
    await signalArgument<number>(client, workflowId, event) === revision;
}

/**
 * Whether the closed Run `runId` got that word after its last completed Workflow Task. The server took it, so whoever sent it
 * went on, but no handler ever ran for it, and a Query that replays the Run may answer as if it had not come.
 */
export async function settledUnheard(client: Client, workflowId: string, runId: string, revision: number): Promise<boolean> {
  // The few Events behind that Task take one attempt, and a place left here would mislead a longer reading of the same Run.
  for await (const event of runHistoryBackwards(client, workflowId, runId, { left: null, leave: () => undefined })) {
    if (event.workflowTaskCompletedEventAttributes != null) return false;
    if (await settles(client, workflowId, event, revision)) return true;
  }
  return false;
}

/** What a Run that closed has of an Update it did not take when it was sent. */
export type Missed =
  | { readonly kind: "answered"; readonly answer: unknown }
  /** It never accepted it, and the chain closed for good, or went on in another Run. */
  | { readonly kind: "closed" }
  | { readonly kind: "continued" };

/** Whether the Run `runId` closed, by continuing as new or for good. */
export async function runClosed(client: Client, workflowId: string, runId: string): Promise<boolean> {
  const { status } = await client.workflow.getHandle(workflowId, runId).describe();
  return status.name === "CONTINUED_AS_NEW" || closedForGood[status.code];
}

/** How the Run `runId` ended (`RunEnd`), `open` while it may go on. */
export async function runEnd(client: Client, workflowId: string, runId: string): Promise<RunEnd | "open"> {
  if (!await runClosed(client, workflowId, runId)) return "open";
  const run = client.workflow.getHandle<(args: RunProcessArgs) => Promise<ProcessResult>>(workflowId, runId, { followRuns: false });
  if ((await run.describe()).status.name !== "COMPLETED") return { refused: null };
  const result = await run.result();
  return { refused: result.kind === ResultKind.Refused ? result.code : null };
}

/**
 * What the Run `runId` has of the Update `updateId`, which it did not find, or told that it was closing, when it was sent.
 * That answer alone proves nothing: whoever waited while the Run closed is told so as well, and so is who asks for a Run
 * Temporal removed. A Run that is closed takes nothing any more, so it is asked anew once it is seen closed, and must still
 * stand afterwards (`takenBy`). Anything else is thrown: a Run that runs, one that accepted the Update and never answered
 * it, and a read that failed.
 */
export async function missedBy(client: Client, workflowId: string, runId: string, updateId: string): Promise<Missed> {
  const { status } = await client.workflow.getHandle(workflowId, runId).describe();
  const continued = status.name === "CONTINUED_AS_NEW";
  if (!continued && !closedForGood[status.code]) {
    throw new Error(`the Run ${runId} of ${workflowId} is ${status.name}, yet an Update found no Workflow to take it`);
  }
  const taken = await takenBy(client, workflowId, runId, updateId);
  switch (taken.kind) {
    case "answered": return taken;
    case "never": return { kind: continued ? "continued" : "closed" };
    case "unanswered": throw new Error(`the Run ${runId} of ${workflowId} accepted an Update and closed without its answer`);
  }
}

/** `temporal.api.enums.v1.UpdateWorkflowExecutionLifecycleStage`, an Update whose outcome is known. */
const updateCompleted = 3;

/** Whether the server itself says of the closed Run `runId` that it does not know the Update `updateId`, or that the Run was closing. */
async function isUnknownUpdate(client: Client, workflowId: string, runId: string, updateId: string): Promise<boolean> {
  try {
    await new Transmissions().run(() => client.workflowService.pollWorkflowExecutionUpdate({
      namespace: client.options.namespace, updateRef: { workflowExecution: { workflowId, runId }, updateId }, waitPolicy: { lifecycleStage: updateCompleted },
    }));
    return false;
  } catch (error) {
    if (isServersNotFound(error) || runIsClosing(error)) return true;
    throw error;
  }
}

/**
 * What the closed Run `runId` did with the Update `updateId`. The server finds an Update a closed Run accepted (Server 1.31.2,
 * `service/history/api/pollupdate/api.go`, `update/registry.go` 205-220 and 455-481), and one that a Run did not accept
 * before it continued as new, for as long as it keeps that Run in memory. It answers that one alone that the Run is
 * closing, since one the Run had accepted gets its outcome or a failure (`update/abort_reason.go` 70-84). Any other it does
 * not find, and answers alike for a Run it removed since that Run was read, so only a Run that still stands afterwards shows
 * that it took nothing. The SDK makes one error of that answer and of a proxy's that found nothing, so `isUnknownUpdate` asks
 * the service itself.
 */
async function takenBy(client: Client, workflowId: string, runId: string, updateId: string): Promise<Taken> {
  const run = client.workflow.getHandle(workflowId, runId);
  try {
    // Recorded, so that the word of a closing Run is not asked for again and again (`recordingRetries`).
    return { kind: "answered", answer: await new Transmissions().run(() => run.getUpdateHandle(updateId).result()) };
  } catch (error) {
    if (error instanceof WorkflowUpdateFailedError) return { kind: "unanswered" };
    if (error instanceof WorkflowNotFoundError ? !await isUnknownUpdate(client, workflowId, runId, updateId) : !runIsClosing(error)) throw error;
  }
  try {
    await run.describe();
  } catch (error) {
    if (error instanceof WorkflowNotFoundError) throw new Error(`Temporal removed the Run ${runId} of ${workflowId} while it was read`, { cause: error });
    throw error;
  }
  return { kind: "never" };
}
