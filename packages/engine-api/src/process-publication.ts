/**
 * Committed publication of one process chain: the execution batches (one transition per kernel micro-step, its cause
 * as role) and the flow-node-occurrence batches the host derives from the kernel journal, paged by revision. An
 * execution page that reaches the head also carries the committed state at that head. A revision that an earlier Run of
 * the chain published is read back from it, which may take several requests; one that Temporal no longer retains answers
 * with a gap. The caller names the definition and instance it expects; a chain that
 * retains another is an integrity failure, never a page.
 */
import {
  CapacityBound, ChainState, EndedUnreadableError, PageKind, addressKeyCapacityCode, capacityCode, instanceIdentityBoundCode, registrationCapacityCode, registrationSupersededCode, registryShardFullCode,
  type Batch, type ExecutionTransition, type HostSnapshot, type OccurrenceTransition, type ProcessDescription, type RegistrationRefusalCode,
} from "@bpmn-lean/temporal-host/host";

import { requireWireString, type EngineDefinitionIdentity, type JsonValue } from "./common.js";
import { reportUnanswered, type EngineHost } from "./host.js";
import { running, type EngineStateObservation } from "./process-observation.js";
import { engineProcessLocatorWorkflowId, parseEngineProcessLocator, type EngineProcessLocator } from "./process-locator.js";
import { retainedStartRuns } from "./start-dispatch.js";

export type EngineExecutionBatch = Batch<ExecutionTransition>;
export type EngineOccurrenceBatch = Batch<OccurrenceTransition>;

export enum EnginePublicationStatus {
  Available = "available",
  Gap = "gap",
  Unknown = "unknown",
  Unavailable = "unavailable",
  IntegrityFailure = "integrityFailure",
}

/** Why an instance whose committed state is still `running` goes on no more. */
export enum EngineStop {
  /** Its chain halted (`HostSnapshot.halt`). */
  StoppedByEngine = "stoppedByEngine",
  /** Its chain was terminated (`ChainState.EndedOutside`), by a request or by the Temporal server itself. */
  EndedOutsideEngine = "endedOutsideEngine",
  /** Its chain closed and nothing tells why. */
  StoppedUnknown = "stoppedUnknown",
}

/**
 * Why the engine stopped an instance (`EngineStop.StoppedByEngine`): it did not take note of what the instance waits for, and
 * without that no Message or Signal would ever reach it. A step that fails, or whose result cannot be taken, stops none.
 */
export enum EngineStopReason {
  /** As many instances as the engine takes were waiting for a Message or a Signal already (CIB-LIM-0143). */
  WaitingInstancesFull = "waitingInstancesFull",
  /** The waiting instances waited at as many addresses as the engine takes, each instance's own counted: two at one Signal are two. */
  WaitedAddressesFull = "waitedAddressesFull",
  /** The part of the engine's record this instance belongs to was full, although the whole was not: many identities fell into one part. */
  RecordPartFull = "recordPartFull",
  /** An earlier life of the same instance identity ended outside the engine and left an entry that is taken for a later one. */
  EarlierEntry = "earlierEntry",
  /** Its identity is longer than any deployed definition allows. */
  IdentityTooLong = "identityTooLong",
}

const stopReasons: Readonly<Record<RegistrationRefusalCode, EngineStopReason>> = {
  [registrationCapacityCode]: EngineStopReason.WaitingInstancesFull,
  [addressKeyCapacityCode]: EngineStopReason.WaitedAddressesFull,
  [registryShardFullCode]: EngineStopReason.RecordPartFull,
  [capacityCode(CapacityBound.Continuation)]: EngineStopReason.RecordPartFull,
  [registrationSupersededCode]: EngineStopReason.EarlierEntry,
  [instanceIdentityBoundCode]: EngineStopReason.IdentityTooLong,
};

/** Of a halt that another release wrote, the code may be one that this one does not know. */
const stopReasonOf = (code: string): EngineStopReason | undefined =>
  Object.hasOwn(stopReasons, code) ? stopReasons[code as RegistrationRefusalCode] : undefined;

/**
 * The canonical state observation (`Kernel.Run.observationJson`) as committed at `revision`. `stopped` is there exactly
 * when the instance went no further without a BPMN end, and then the state is its last one. `stopReason` is there for one the
 * engine stopped, unless it gives a reason that this release does not know.
 */
export type EngineCommittedState = Readonly<{ revision: number; state: EngineStateObservation; stopped?: EngineStop; stopReason?: EngineStopReason }>;

export type EnginePublicationResult<B, Head = Readonly<Record<never, never>>> =
  | (Readonly<{ status: EnginePublicationStatus.Available; headRevision: number; batches: readonly B[] }> & Head)
  /**
   * What was published after the cursor and through `retainedAfterRevision` can no longer be reached; the rest can. `early`
   * where it was gone although the time for which Temporal keeps it had not passed, or was not known.
   */
  | Readonly<{ status: EnginePublicationStatus.Gap; retainedAfterRevision: number; headRevision: number; early: boolean }>
  | Readonly<{ status: EnginePublicationStatus.Unknown }>
  /**
   * `stopped` where the chain was terminated and answers no Query any more, so that what a reader has of the instance is
   * all there is; without it another reading may tell more. One that closed in another way has no `stopped`: its instance
   * may have ended.
   *
   * `paused` where an earlier part of the history could not be read and the engine tries again only after a minute or more,
   * so asking sooner is of no use. While such a part is being read, or after a shorter pause, the answer has neither.
   */
  | Readonly<{ status: EnginePublicationStatus.Unavailable; stopped?: EngineStop.EndedOutsideEngine; paused?: true }>
  | Readonly<{ status: EnginePublicationStatus.IntegrityFailure; evidence: string }>;

export type EnginePublicationRequest = Readonly<{
  host: EngineHost;
  locator: EngineProcessLocator;
  definition: EngineDefinitionIdentity;
  processInstanceId: string;
  afterRevision: number;
  limit?: number;
}>;

/** `current` is non-null exactly when the page reaches the head and the state read there is still the head's. */
export type EngineExecutionPublicationResult =
  EnginePublicationResult<EngineExecutionBatch, Readonly<{ current: EngineCommittedState | null }>>;

export async function observeEngineProcessExecution(
  request: EnginePublicationRequest,
): Promise<EngineExecutionPublicationResult> {
  const named = snapshot(request);
  const { processes } = named.host;
  return await executionOf(await observe(named), named, () => processes.observation(named.workflowId), () => processes.hostView(named.workflowId));
}

/** The execution batches of `published`, with the state at the head where they reach it, which is only then asked for. */
export async function executionOf(
  published: PublishedPage, { host, afterRevision }: Pick<PublicationQuestion, "host" | "afterRevision">, state: () => Promise<JsonValue | null>, hostView: () => Promise<HostSnapshot>,
): Promise<EngineExecutionPublicationResult> {
  if (published.status !== EnginePublicationStatus.Available) return published;
  const { status, headRevision, execution: batches, chain } = published;
  const through = batches.at(-1)?.throughRevision ?? afterRevision;
  try {
    const current = through === headRevision && headRevision > 0 ? await headState(state, hostView, headRevision, chain) : null;
    return { status, headRevision, batches, current };
  } catch (error) {
    reportUnanswered(host, error);
    return { status: EnginePublicationStatus.Unavailable };
  }
}

export async function observeEngineProcessFlowNodeOccurrences(
  request: EnginePublicationRequest,
): Promise<EnginePublicationResult<EngineOccurrenceBatch>> {
  return occurrencesOf(await observe(snapshot(request)));
}

export function occurrencesOf(published: PublishedPage): EnginePublicationResult<EngineOccurrenceBatch> {
  if (published.status !== EnginePublicationStatus.Available) return published;
  const { status, headRevision, occurrences: batches } = published;
  return { status, headRevision, batches };
}

/** What a request named when it was made: its caller may change it while its several reads run, which must read one instance. */
export function snapshot(request: EnginePublicationRequest) {
  const { host, afterRevision, limit = 100 } = request;
  const workflowId = engineProcessLocatorWorkflowId(parseEngineProcessLocator(request.locator));
  const processInstanceId = requireWireString(request.processInstanceId, "processInstanceId");
  if (!Number.isSafeInteger(afterRevision) || afterRevision < 0) {
    throw new RangeError("afterRevision must be a non-negative safe integer");
  }
  if (!Number.isSafeInteger(limit) || limit <= 0) throw new RangeError("limit must be a positive safe integer");
  return { host, workflowId, processInstanceId, definition: structuredClone(request.definition), afterRevision, limit };
}

export type PublicationQuestion = ReturnType<typeof snapshot>;

/** One page as the chain published it, both kinds of batches in it, with how the chain stood before it was read. */
export type PublishedPage =
  | Readonly<{ status: EnginePublicationStatus.Available; headRevision: number; execution: readonly EngineExecutionBatch[]; occurrences: readonly EngineOccurrenceBatch[]; chain: ChainState }>
  | Exclude<EnginePublicationResult<never>, { status: EnginePublicationStatus.Available }>;

/**
 * The state at `headRevision`. The host answers the state and the publication as separate reads, so the state counts
 * as the head's only when the head has not moved after it was read. `chain` was described before all of it, so what a
 * closed one published by then is everything.
 */
async function headState(
  readState: () => Promise<JsonValue | null>, hostView: () => Promise<HostSnapshot>, headRevision: number, chain: ChainState,
): Promise<EngineCommittedState | null> {
  const state = await readState() as unknown as EngineStateObservation | null;
  const { revision, halt } = await hostView();
  if (state === null || revision !== headRevision) return null;
  const stopped = state.status !== running ? null
    : halt !== null ? EngineStop.StoppedByEngine
    : chain === ChainState.EndedOutside ? EngineStop.EndedOutsideEngine
    : chain === ChainState.Ended ? EngineStop.StoppedUnknown
    : null;
  const stopReason = stopped === EngineStop.StoppedByEngine ? stopReasonOf(halt!.code) : undefined;
  return { revision, state, ...(stopped === null ? {} : { stopped }), ...(stopReason === undefined ? {} : { stopReason }) };
}

async function observe(question: PublicationQuestion): Promise<PublishedPage> {
  let described;
  try {
    described = await question.host.processes.describe(question.workflowId);
  } catch (error) {
    reportUnanswered(question.host, error);
    return { status: EnginePublicationStatus.Unavailable };
  }
  return await publishedPage(question, described);
}

/** The page of the chain that `described` tells of. */
export async function publishedPage(
  { host, workflowId, processInstanceId, definition, afterRevision, limit }: PublicationQuestion, described: ProcessDescription | null,
): Promise<PublishedPage> {
  try {
    if (described === null) return { status: EnginePublicationStatus.Unknown };
    if (!await retainedStartRuns(host, described.memo, definition, processInstanceId)) {
      return {
        status: EnginePublicationStatus.IntegrityFailure,
        evidence: "The chain behind the locator does not run the expected definition and instance.",
      };
    }
    const page = await host.processes.publication(workflowId, afterRevision, limit);
    switch (page.kind) {
      case PageKind.Available:
        return { status: EnginePublicationStatus.Available, headRevision: page.headRevision, execution: page.execution, occurrences: page.occurrences, chain: described.chain };
      case PageKind.Gap:
        return { status: EnginePublicationStatus.Gap, retainedAfterRevision: page.retainedAfterRevision, headRevision: page.headRevision, early: page.early };
      // No failure, so nobody is told: how a part could not be read is thrown once and then reported below.
      case "pending":
        return { status: EnginePublicationStatus.Unavailable, ...(page.paused ? { paused: true } : {}) };
    }
  } catch (error) {
    if (error instanceof EndedUnreadableError) return { status: EnginePublicationStatus.Unavailable, stopped: EngineStop.EndedOutsideEngine };
    reportUnanswered(host, error);
    return { status: EnginePublicationStatus.Unavailable };
  }
}
