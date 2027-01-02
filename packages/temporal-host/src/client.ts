/**
 * Starts a process instance as one Workflow chain, submits its inputs as Updates, and reads its queries. A read
 * addresses the Workflow ID, so it reaches whichever Run of the chain is current, but for what earlier Runs published
 * (`earlier-runs.ts`); an input is sent to one Run by its ID (`submitUpdate`).
 *
 * A refused Update comes back as the kernel's `rejected` outcome with the validator's code, unless the chain only had no
 * room for it at that moment, which is thrown (`NotTakenError`); an Update sent to a chain that has ended is `rejected`
 * too, since no instance is running to take it, and one sent to an address that holds no chain Temporal can describe is
 * `rejected` as unknown.
 */
import { randomUUID } from "node:crypto";

import {
  ApplicationFailure,
  WithStartWorkflowOperation,
  WorkflowExecutionAlreadyStartedError,
  WorkflowFailedError,
  WorkflowNotFoundError,
  WorkflowUpdateFailedError,
  type Client,
  type WorkflowHandle,
  type WorkflowUpdateHandle,
} from "@temporalio/client";

import { CapacityBound, Refuser, capacityCode, instanceTaskTimeout, oversized, oversizedStart, readPages } from "./capacity.js";
import { askChain, closedForGood, committedBy, missedBy, runClosed } from "./closed-chain.js";
import { answeredInput, inputIdPrefix } from "./input-ledger.js";
import { rememberedReceipt } from "./held-steps.js";
import { isAbsent } from "./not-found.js";
import { NotTakenError, chainMovedOnCode, endsByItself, inputSkippedCode } from "./not-taken.js";
import { inputUpdateId } from "./population-address.js";
import { EarlierRuns, namespaceRetentionMs, runReads, type EarlierRunTerms } from "./earlier-runs.js";
import { failingReason, readFailingChains } from "./failing-chains.js";
import type { FailingChains } from "./failing-step.js";
import { listChains, listEndedChains } from "./listed-chains.js";
import { pendingSteps } from "./pending-steps.js";
import { PageKind } from "./publication.js";
import type { JsonValue, OccurrenceId } from "./port.js";
import { ChainState, changeMark, type ListedChains, type ProcessDescription, type ProcessHost, type PublicationReading, type ReleaseAnswer, type StartRequest, type TaskObservation } from "./process-port.js";
import { ServerWatch } from "./server-watch.js";
import { resendingSkipped, updateSkipped } from "./skipped-update.js";
import { Transmissions, runIsClosing, updatesSpent } from "./transmissions.js";
import {
  ResultKind,
  RunKind,
  commandUpdate,
  deliverUpdate,
  effectResultUpdate,
  hostViewQuery,
  observationQuery,
  publicationQuery,
  recordedAnswerQuery,
  rejectionType,
  releaseHoldUpdate,
  settleUpdate,
  startNotCommitted,
  stateQuery,
  taskObservationQuery,
  timerFireUpdate,
  workflowClosed,
  workflowType,
  workflowUnknown,
  type CommandResult,
  type FullRunDetail,
  type HoldRelease,
  type ReleaseReceipt,
  type HostSnapshot,
  type ProcessResult,
  type RunProcessArgs,
} from "./protocol.js";
import { assertNever } from "./host-machine.js";

export {
  ResultKind,
  Scheduling,
  workflowType,
  type CommandResult,
  type Halt,
  type HostConfig,
  type HostSnapshot,
  type ProcessResult,
  type RunProcessArgs,
} from "./protocol.js";
export { PageKind, type Batch, type ExecutionTransition, type OccurrenceTransition, type PublicationPage } from "./publication.js";
export type { HostView, JsonValue, OccurrenceId, Requirements, WaitView } from "./port.js";
export type { PopulationHost, ProcessDescription, ProcessHost, StartRequest } from "./process-port.js";
export { EarlierUnreadError, NotTakenError } from "./not-taken.js";
export { ScheduleClient } from "./schedule-client.js";
export { TimerClient } from "./timer-client.js";
export { PopulationClient } from "./population-client.js";
export { setUpEnginePopulation } from "./population-setup.js";
export { PopulationGoneError, PopulationStandsError } from "./population-gone.js";
export type { PopulationRefusal, PopulationResult } from "./population-contract.js";
export { inputUpdateId, processInstanceWorkflowId, timerFiringWorkflowId } from "./population-address.js";

type ProcessWorkflow = (args: RunProcessArgs) => Promise<ProcessResult>;

/** The refusal of a start under a Workflow ID that a chain holds or held. */
const startedAlready = "workflow-already-started";

/** How many Runs one call sends an input to, each of them once the one before it closed without it. */
const runsAsked = 3;

/**
 * The waits before a Run that says it is closing, and still runs, is asked again, in all 31 seconds: its Workflow Task
 * decides whether it closes, and may take `instanceTaskTimeout`.
 */
const closingWaitsMs = [100, 200, 400, 800, 1_600, ...Array<number>(14).fill(2_000)];

/** What a caller sends to a chain as an Update: `Told` is what the Update answers, `Answer` what the caller is told. */
interface Submission<Told, Answer> {
  /** The code of a content too large to be sent at all (`oversized`), `null` for any other. */
  readonly tooLarge: string | null;
  /** Sends it to `run` as the Update `updateId`, until the Run accepted it. */
  readonly send: (run: WorkflowHandle<ProcessWorkflow>, updateId: string) => Promise<WorkflowUpdateHandle<Told>>;
  readonly told: (answer: Told) => Answer;
  /** The answer when the chain, or the lack of one, refused it as `code` says. */
  readonly refused: (code: string) => Answer;
  /** The answer when the chain remembers it by `first` (`input-ledger.ts`). */
  readonly remembered: (first: CommandResult) => Answer;
  /** Whether a chain that still runs and remembers it owes more than that answer says. */
  readonly owes: boolean;
}

/** An input, whose answer says that its waits are registered, which what the chain remembers of it does not. */
const inputTo = (update: typeof commandUpdate, stimulus: JsonValue): Submission<CommandResult, CommandResult> => ({
  tooLarge: oversized(CapacityBound.Stimulus, stimulus),
  send: (run, updateId) => run.startUpdate(update, { args: [stimulus], updateId, waitForStage: "ACCEPTED" }),
  told: (answer) => answer, refused: (code) => ({ outcome: "rejected", code, revision: null }), remembered: (first) => first, owes: true,
});

/** The release of a held step, whose receipt promises no registration, so what the chain remembers says all of it. */
const releaseOf = (release: HoldRelease): Submission<ReleaseReceipt, ReleaseAnswer> => ({
  tooLarge: oversized(CapacityBound.Stimulus, release),
  send: (run, updateId) => run.startUpdate(releaseHoldUpdate, { args: [release], updateId, waitForStage: "ACCEPTED" }),
  told: (receipt) => receipt, refused: (code) => ({ kind: "refused", code }),
  remembered: (first) => rememberedReceipt(first, release.commandId), owes: false,
});

/**
 * Sends `submission` to the chain `workflowId`. `updateId`, when given, makes a repeated submission the
 * same Update: Temporal answers it with its first result within a Run, also the last one once the chain closed, and the
 * chain's own ledger does for an earlier Run's, which a closed chain is asked for here.
 *
 * One call is not one transmission: SDK 1.27.0 sends a request whose answer was lost again by itself (`grpc-retry.js`),
 * and only the Run that accepted an Update knows its ID (Server 1.31.2, `service/history/api/updateworkflow/api.go`
 * 109-125). So a call names the Run it asks. Were each transmission to reach the Run that is current by then, one that
 * comes after a rollover would be judged against what the first one left, once the ledger holds that one no longer. The
 * call goes on to the next Run only when the one it asked closed and shows, on being asked anew, that it never accepted
 * the input (`missedBy`); whatever else hides the answer is thrown, as a lost answer is. A Run that says it is closing
 * (`runIsClosing`) may still go on and take it, so while it runs it is asked again after a short wait, and no other. So is
 * one whose Worker skipped the input (`skipped-update.ts`): the record of the call's transmissions goes on, so an earlier copy
 * on its way is still reckoned with, which the Run takes as this same Update.
 *
 * A validator's refusal leaves no trace, so an earlier transmission that is still on its way may be taken after its repeat
 * was refused. A refusal is therefore an answer only for a request that was sent once, or whose earlier transmissions the
 * server is known not to have taken (`transmissions.ts`), and is thrown like a lost answer otherwise. Copies that the
 * server or a proxy makes stay unseen.
 *
 * A caller that waits only until `sendBeforeEpochMs` has the call send nothing from then on, whatever it still waits for:
 * whoever took the matter over may have settled it. What was sent before is not taken back.
 *
 * One too large to be sent is refused with the code of the chain's validator, which says first as well that the chain is closed.
 *
 * A submission the chain's fence did not take is judged anew when repeated. The fence refuses a repeat too, whose first
 * submission may have committed in an earlier Run, and an input whose Runs all closed before it came may be such a repeat as
 * well. So a chain that did not take a named input is asked whether it remembers it, and one that does still owes its
 * answer. The recorded answer is not returned here, since a Query answers before the waits of that commit are registered,
 * and the caller may send its next population command on it. An ordinary error, as for a lost answer, has the caller
 * repeat the input, which waits for them. A release's receipt speaks of neither, so it is returned (`Submission.owes`).
 */
async function submitUpdate<Told, Answer>(
  client: Client,
  workflowId: string,
  submission: Submission<Told, Answer>,
  updateId?: string,
  sendBeforeEpochMs?: number,
): Promise<Answer> {
  // One name for each Run the call asks: the SDK's own would be another one each time.
  const name = updateId ?? randomUUID();
  let firstRunId: string | null = null;
  for (let asked = 0; asked < runsAsked; asked += 1) {
    const current = await currentRun(client, workflowId);
    if (current === null) {
      if (firstRunId === null) return submission.refused(workflowUnknown);
      throw new Error(`Temporal removed the chain ${workflowId} while an input was sent to it`);
    }
    if (firstRunId !== null && current.firstRunId !== firstRunId) {
      throw new Error(`the chain ${workflowId} gave way to another one while an input was sent to it`);
    }
    firstRunId = current.firstRunId;
    if (submission.tooLarge !== null) {
      const { status } = await client.workflow.getHandle(workflowId).describe();
      return submission.refused(closedForGood[status.code] ? workflowClosed : submission.tooLarge);
    }
    const told = await answerOfRun(client, workflowId, current, submission, name, new Transmissions(sendBeforeEpochMs));
    if (told !== null) return told;
    const missed = await missedBy(client, workflowId, current.runId, name);
    switch (missed.kind) {
      case "answered": return submission.told(missed.answer as Told);
      case "closed": {
        const { recorded, last } = await rememberedBy(client, workflowId, firstRunId, submission, name);
        if (recorded !== null) return recorded;
        // A Reset closes the Run too, and the chain runs on in another one.
        if (last !== current.runId) {
          throw new Error(`the Run ${current.runId} of ${workflowId} closed, and is not the last one`);
        }
        return submission.refused(workflowClosed);
      }
      case "continued": break;
    }
  }
  return await notTaken(client, workflowId, firstRunId, submission, name, chainMovedOnCode);
}

/** One Run of a chain, which its first Run names for good: another chain may hold the Workflow ID later. */
interface ChainRun {
  readonly runId: string;
  readonly firstRunId: string;
}

/** The answer that the chain which began with `firstRunId` remembers of the Update `name`, and its last Run after that was read. */
async function rememberedBy<Told, Answer>(client: Client, workflowId: string, firstRunId: string | null,
  submission: Submission<Told, Answer>, name: string): Promise<{ readonly recorded: Answer | null; readonly last: string }> {
  const recorded = await recordedAnswerOf(client, workflowId, submission, name);
  const last = await currentRun(client, workflowId);
  if (last === null || last.firstRunId !== firstRunId) {
    throw new Error(`the chain ${workflowId} gave way to another one while it was asked whether it remembers an input`);
  }
  return { recorded, last: last.runId };
}

/**
 * Throws that the chain did not take the Update `name`, as `code` says. One that the chain remembers it took before: its answer
 * is what that says, or is thrown as still owed.
 */
async function notTaken<Told, Answer>(client: Client, workflowId: string, firstRunId: string | null, submission: Submission<Told, Answer>,
  name: string, code: string, waitsForService = false): Promise<Answer> {
  const { recorded } = await rememberedBy(client, workflowId, firstRunId, submission, name);
  if (recorded !== null) {
    if (!submission.owes) return recorded;
    throw new Error(`the input committed and its answer is still owed: ${workflowId} did not take it again (${code})`);
  }
  throw new NotTakenError(code, waitsForService);
}

/** The Run of the chain `workflowId` that is current now, a closed one included, `null` when Temporal holds none. */
async function currentRun(client: Client, workflowId: string): Promise<ChainRun | null> {
  try {
    const { runId, raw } = await client.workflow.getHandle(workflowId).describe();
    return { runId, firstRunId: raw.workflowExecutionInfo?.firstRunId || runId };
  } catch (error) {
    if (error instanceof WorkflowNotFoundError) return null;
    throw error;
  }
}

/**
 * What the Run `runId` answers the Update `name`, `null` when it does not find it, or closed as it said it would, neither of
 * which says that it never took it.
 */
async function answerOfRun<Told, Answer>(client: Client, workflowId: string, run: ChainRun, submission: Submission<Told, Answer>,
  name: string, transmissions: Transmissions): Promise<Answer | null> {
  for (let asked = 0; ; asked += 1) {
    try {
      return await toldByRun(client, workflowId, run, submission, name, transmissions);
    } catch (error) {
      if (!runIsClosing(error)) throw error;
      if (await runClosed(client, workflowId, run.runId)) return null;
      const waitMs = closingWaitsMs[asked];
      if (waitMs === undefined) throw error;
      const leftMs = Math.max(0, transmissions.sendBeforeEpochMs - Date.now());
      await new Promise((resolve) => { setTimeout(resolve, Math.min(waitMs, leftMs)); });
    }
  }
}

/** What one request tells of the Update `name`, `null` when the Run `runId` does not find it. */
async function toldByRun<Told, Answer>(client: Client, workflowId: string, { runId, firstRunId }: ChainRun, submission: Submission<Told, Answer>,
  name: string, transmissions: Transmissions): Promise<Answer | null> {
  let accepted = false;
  try {
    return submission.told(await resendingSkipped(async () => {
      accepted = false;
      const taken = await transmissions.run(() => submission.send(client.workflow.getHandle<ProcessWorkflow>(workflowId, runId), name));
      accepted = true;
      return await taken.result();
    }, transmissions.sendBeforeEpochMs));
  } catch (error) {
    if (updateSkipped(error)) {
      transmissions.requireWholeAnswer(inputSkippedCode);
      return await notTaken(client, workflowId, firstRunId, submission, name, inputSkippedCode);
    }
    if (error instanceof WorkflowUpdateFailedError && error.cause instanceof ApplicationFailure &&
        error.cause.type === rejectionType) {
      transmissions.requireWholeAnswer(error.cause.message);
      if (endsByItself(Refuser.Chain, error.cause.message)) {
        const [full] = (error.cause.details ?? []) as readonly (FullRunDetail | undefined)[];
        return await notTaken(client, workflowId, firstRunId, submission, name, error.cause.message, full?.waitsForService);
      }
      return submission.refused(error.cause.message);
    }
    if (updatesSpent(error)) {
      const code = capacityCode(CapacityBound.Updates);
      transmissions.requireWholeAnswer(code);
      return await notTaken(client, workflowId, firstRunId, submission, name, code);
    }
    if (!(error instanceof WorkflowNotFoundError)) throw error;
    if (accepted) throw new Error(`the Run ${runId} of ${workflowId} accepted the input, and its answer cannot be read`, { cause: error });
    return null;
  }
}

/** The first answer of the Update `updateId`, `null` when its chain does not remember it, as none without a content's name. */
async function recordedAnswerOf<Told, Answer>(client: Client, workflowId: string, submission: Submission<Told, Answer>,
  updateId: string): Promise<Answer | null> {
  if (!updateId.startsWith(inputIdPrefix)) return null;
  const handle = client.workflow.getHandle<ProcessWorkflow>(workflowId);
  const answerOf = (first: CommandResult | null): Answer | null => first === null ? null : submission.remembered(first);
  return committedBy(client, workflowId, async () => answerOf(await readPages((from) => handle.query(recordedAnswerQuery, updateId, from)) as CommandResult | null),
    async ({ args, taken }) => {
      const earlier = args.kind === RunKind.Continue ? answeredInput(args.carry.inputs, updateId) : null;
      if (earlier !== null) return answerOf(earlier);
      const last = await taken(updateId);
      switch (last.kind) {
        case "answered": return submission.told(last.answer as Told);
        case "unanswered": return undefined;
        case "never": return null;
      }
    });
}

/**
 * The canonical state observation of the chain behind `handle`. The Query answers in pages of canonical JSON
 * (`textPage`), so a caller that queries `observationQuery` itself reads one page envelope, not the observation.
 */
export async function observationOf(handle: WorkflowHandle): Promise<JsonValue> {
  return await readPages((from) => handle.query(observationQuery, from)) as JsonValue;
}

/** The snapshot of the chain or of the one Run behind `handle`. */
async function hostViewOf(handle: WorkflowHandle<ProcessWorkflow>): Promise<HostSnapshot> {
  return await readPages((from) => handle.query(hostViewQuery, from)) as HostSnapshot;
}

/** The verdict of a Run whose start committed nothing, which its result holds. */
async function refusedStart(run: WorkflowHandle<ProcessWorkflow>): Promise<CommandResult> {
  const result = await run.result();
  switch (result.kind) {
    case ResultKind.NotStarted: return { outcome: result.outcome, code: result.code, revision: null };
    case ResultKind.Refused: return { outcome: "unsupported", code: result.code, revision: null };
    case ResultKind.Ended:
    case ResultKind.Halted:
      throw new Error(`Workflow ${run.workflowId} ended as ${result.kind} without a committed start`);
  }
  return assertNever(result);
}

export class ProcessClient implements ProcessHost {
  private readonly earlierRuns: EarlierRuns;
  private readonly server: ServerWatch;

  /** `closing` is aborted when the connection is about to close (`runReads`). */
  constructor(private readonly client: Client, private readonly taskQueue: string, earlierRuns: Partial<EarlierRunTerms> = {},
    closing: AbortSignal = new AbortController().signal) {
    this.earlierRuns = new EarlierRuns(runReads(client, closing), earlierRuns);
    this.server = new ServerWatch(client);
  }

  /**
   * Starts the chain and reports the start's verdict. A Workflow ID is one instance for good: a second start under it
   * is `rejected`, whether the first chain still runs or has ended.
   *
   * The start carries its `settle` Update (Update-with-Start), which answers once the start committed, its waits are
   * registered and the ingress answered the Signals it threw, so the caller's next population command never overtakes
   * them. Sent with the start, it is the Run's first Update and no fence refuses it; should it fail all the same, the chain
   * says whether the start was answered for: if so it is committed, a committed one that was not is thrown, as a lost
   * answer is, and one that did not commit answers the Run's own verdict. Only the Run this start began is asked: once
   * Temporal retains it no longer, another start may hold the Workflow ID, whose verdict is not this one's.
   *
   * A start too large to be sent gets the verdict its Run would give, and begins none, so its Workflow ID stays free.
   */
  async start(request: StartRequest): Promise<CommandResult> {
    const tooLarge = oversizedStart(request);
    if (tooLarge !== null) {
      return { outcome: "rejected", code: await currentRun(this.client, request.workflowId) === null ? tooLarge : startedAlready, revision: null };
    }
    const startWorkflowOperation = new WithStartWorkflowOperation<ProcessWorkflow>(workflowType, {
      taskQueue: this.taskQueue,
      workflowId: request.workflowId,
      workflowTaskTimeout: instanceTaskTimeout,
      workflowIdConflictPolicy: "FAIL",
      workflowIdReusePolicy: "REJECT_DUPLICATE",
      args: [{
        kind: RunKind.Start,
        program: request.program,
        config: request.config,
        population: request.population ?? null,
        start: request.start,
      }],
      ...(request.memo === undefined ? {} : { memo: request.memo }),
    });
    let failure: unknown;
    let begun: string | undefined;
    try {
      // The Update's handle names the Run; the operation's own Workflow handle keeps it to itself (SDK 1.27.0, `_startUpdateWithStart`).
      const settle = await this.client.workflow.startUpdateWithStart(settleUpdate, { startWorkflowOperation, waitForStage: "ACCEPTED" });
      begun = settle.workflowRunId;
      let asked: WorkflowUpdateHandle<number> | null = settle;
      const revision = await resendingSkipped(async () => {
        // The start stands though its question was skipped, so the question alone goes again, to the Run it began.
        const sent = asked ?? await this.begunRun(request.workflowId, begun, null).startUpdate(settleUpdate, { updateId: settle.updateId, waitForStage: "ACCEPTED" });
        asked = null;
        return await sent.result();
      });
      return { outcome: "committed", code: null, revision };
    } catch (error) {
      if (error instanceof WorkflowExecutionAlreadyStartedError) {
        return { outcome: "rejected", code: startedAlready, revision: null };
      }
      // A settle that failed, or found the Run already closed, says nothing about the start itself; the chain does.
      if (!(error instanceof WorkflowUpdateFailedError) && !(error instanceof WorkflowNotFoundError)) throw error;
      failure = error;
      // Except that the start committed nothing. A Query would replay its whole step on the closed Run (TD-008).
      if (error instanceof WorkflowUpdateFailedError && error.cause instanceof ApplicationFailure &&
          error.cause.type === rejectionType && error.cause.message === startNotCommitted) {
        return await refusedStart(this.begunRun(request.workflowId, begun, failure));
      }
    }
    const run = this.begunRun(request.workflowId, begun, failure);
    const snapshot = await hostViewOf(run);
    if (snapshot.view === null) return await refusedStart(run);
    if (!snapshot.startAnswered) throw new Error(`the start of ${request.workflowId} committed and is not confirmed: its waits or Signals have no answer`, { cause: failure });
    return { outcome: "committed", code: null, revision: snapshot.revision };
  }

  /** The Run a start began, `runId` by the server's answer; without one its outcome is unknown, which `failure` caused. */
  private begunRun(workflowId: string, runId: string | undefined, failure: unknown): WorkflowHandle<ProcessWorkflow> {
    if (!runId) throw new Error(`the outcome of the start of ${workflowId} is unknown: its Run is not known`, { cause: failure });
    return this.client.workflow.getHandle<ProcessWorkflow>(workflowId, runId);
  }

  command(workflowId: string, stimulus: JsonValue, updateId?: string, sendBeforeEpochMs?: number): Promise<CommandResult> {
    return this.submit(workflowId, commandUpdate, stimulus, updateId, sendBeforeEpochMs);
  }

  deliver(workflowId: string, stimulus: JsonValue, updateId?: string, sendBeforeEpochMs?: number): Promise<CommandResult> {
    return this.submit(workflowId, deliverUpdate, stimulus, updateId, sendBeforeEpochMs);
  }

  /** Accepted only by a chain started with `Scheduling.External`. */
  timerFire(workflowId: string, stimulus: JsonValue, updateId?: string): Promise<CommandResult> {
    return this.submit(workflowId, timerFireUpdate, stimulus, updateId);
  }

  /** Accepted only by a chain started with `Scheduling.External`. */
  effectResult(workflowId: string, stimulus: JsonValue, updateId?: string): Promise<CommandResult> {
    return this.submit(workflowId, effectResultUpdate, stimulus, updateId);
  }

  release(workflowId: string, release: HoldRelease, sendBeforeEpochMs: number): Promise<ReleaseAnswer> {
    return submitUpdate(this.client, workflowId, releaseOf(release), inputUpdateId("releaseHold", release as unknown as JsonValue), sendBeforeEpochMs);
  }

  async observation(workflowId: string): Promise<JsonValue> {
    return await this.server.whileThere(() => observationOf(this.handle(workflowId)));
  }

  async taskObservation(workflowId: string, task: OccurrenceId, names: readonly string[]): Promise<TaskObservation> {
    const handle = this.handle(workflowId);
    return await this.server.whileThere(() => readPages((from) => handle.query(taskObservationQuery, task, names, from))) as TaskObservation;
  }

  /** The chain's encoded kernel state (`stateQuery`); a closed Workflow still answers it. */
  async state(workflowId: string): Promise<JsonValue> {
    const handle = this.handle(workflowId);
    return await this.server.whileThere(() => readPages((from) => handle.query(stateQuery, from))) as JsonValue;
  }

  async hostView(workflowId: string): Promise<HostSnapshot> {
    return await this.server.whileThere(() => hostViewOf(this.handle(workflowId)));
  }

  async publication(workflowId: string, afterRevision: number, limit = 100): Promise<PublicationReading> {
    return await this.server.whileThere(async () => {
      const page = await askChain(this.client, workflowId, (chain) => chain.query(publicationQuery, afterRevision, limit));
      return page.kind === PageKind.Gap ? await this.earlierRuns.read(workflowId, afterRevision, limit) : page;
    });
  }

  result(workflowId: string): Promise<ProcessResult> {
    return this.handle(workflowId).result();
  }

  async startVerdict(workflowId: string): Promise<CommandResult | null> {
    try {
      return await refusedStart(this.handle(workflowId));
    } catch (error) {
      if (error instanceof WorkflowFailedError || error instanceof WorkflowNotFoundError) return null;
      throw error;
    }
  }

  describe(workflowId: string): Promise<ProcessDescription | null> {
    return this.server.whileThere(() => this.described(workflowId));
  }

  private async described(workflowId: string): Promise<ProcessDescription | null> {
    try {
      const description = await this.handle(workflowId).describe();
      const chain = !closedForGood[description.status.code] ? ChainState.Running
        : description.status.name === "TERMINATED" ? ChainState.EndedOutside : ChainState.Ended;
      const memo = (description.memo ?? null) as Readonly<Record<string, JsonValue>> | null;
      return {
        workflowId: description.workflowId,
        firstRunId: description.raw.workflowExecutionInfo?.firstRunId || description.runId,
        workflowType: description.type,
        taskQueue: description.taskQueue,
        chain,
        memo, mark: changeMark(description.runId, memo),
        pending: pendingSteps(description.raw.pendingActivities),
        // Only a completed task removes the server's mark, so a chain that was ended keeps it.
        failing: chain === ChainState.Running ? failingReason(description.searchAttributes) : null,
      };
    } catch (error) {
      if (await isAbsent(this.client, workflowId, error)) return null;
      throw error;
    }
  }

  failing(taskQueue: string): Promise<FailingChains> {
    return readFailingChains(this.client, taskQueue);
  }

  instancesSince(taskQueue: string, sinceMs: number | null, page: string | null, running = false): Promise<ListedChains> {
    return listChains(this.client, taskQueue, sinceMs, page, running);
  }

  endedSince(taskQueue: string, sinceMs: number, page: string | null): Promise<ListedChains> {
    return listEndedChains(this.client, taskQueue, sinceMs, page);
  }

  retentionMs(): Promise<number | null> {
    return namespaceRetentionMs(this.client);
  }

  private handle(workflowId: string): WorkflowHandle<ProcessWorkflow> {
    return this.client.workflow.getHandle<ProcessWorkflow>(workflowId);
  }

  private submit(workflowId: string, update: typeof commandUpdate, stimulus: JsonValue, updateId?: string, sendBeforeEpochMs?: number): Promise<CommandResult> {
    return submitUpdate(this.client, workflowId, inputTo(update, stimulus), updateId, sendBeforeEpochMs);
  }
}
