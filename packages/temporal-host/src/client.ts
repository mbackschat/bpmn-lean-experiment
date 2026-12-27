/**
 * Starts a process instance as one Workflow chain, submits its inputs as Updates, and reads its queries. Every call
 * addresses the Workflow ID, never a Run ID, so it reaches whichever Run of the chain is current.
 *
 * A refused Update comes back as the kernel's `rejected` outcome with the validator's code, unless the chain only had no
 * room for it at that moment, which is thrown (`NotTakenError`); an Update sent to a chain that has ended is `rejected`
 * too, since no instance is running to take it, and one sent to an address that holds no chain Temporal can describe is
 * `rejected` as unknown.
 */
import {
  ApplicationFailure,
  WithStartWorkflowOperation,
  WorkflowExecutionAlreadyStartedError,
  WorkflowNotFoundError,
  WorkflowUpdateFailedError,
  type Client,
  type WorkflowHandle,
} from "@temporalio/client";

import { Refuser, readPages } from "./capacity.js";
import { askChain, closedForGood, committedBy } from "./closed-chain.js";
import { answeredInput } from "./input-ledger.js";
import { NotTakenError, endsByItself } from "./not-taken.js";
import type { PublicationPage } from "./publication.js";
import type { JsonValue } from "./port.js";
import { ChainState, type ProcessDescription, type ProcessHost, type StartRequest } from "./process-port.js";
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
  settleUpdate,
  startNotCommitted,
  stateQuery,
  timerFireUpdate,
  workflowClosed,
  workflowType,
  workflowUnknown,
  type CommandResult,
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
export { PopulationClient } from "./population-client.js";
export type { PopulationRefusal, PopulationResult } from "./population-contract.js";
export { inputUpdateId, processInstanceWorkflowId, timerFiringWorkflowId } from "./population-address.js";

type ProcessWorkflow = (args: RunProcessArgs) => Promise<ProcessResult>;

/**
 * Submits `stimulus` as `update` to the chain `workflowId`. `updateId`, when given, makes a repeated submission the
 * same Update: Temporal answers it with its first result within a Run, also the last one once the chain closed, and the
 * chain's own ledger does for an earlier Run's, which a closed chain is asked for here.
 *
 * The chain's fence refuses in its validator, which leaves no trace, so a submission it did not take is judged anew when
 * repeated. It refuses a repeat too, and the first submission may be one no caller knows of: SDK 1.27.0 sends a request
 * whose answer was lost again by itself (`grpc-retry.js`). So a chain that refused a named input for the moment is asked
 * whether it remembers it, and one that does still owes its answer. The recorded answer is not returned
 * here, since a Query answers before the waits of that commit are registered, and the caller may send its next population
 * command on it. An ordinary error, as for a lost answer, has the caller repeat the input, which waits for them.
 */
export async function submitUpdate(
  client: Client,
  workflowId: string,
  update: typeof commandUpdate,
  stimulus: JsonValue,
  updateId?: string,
): Promise<CommandResult> {
  try {
    return await client.workflow.getHandle<ProcessWorkflow>(workflowId)
      .executeUpdate(update, { args: [stimulus], ...(updateId === undefined ? {} : { updateId }) });
  } catch (error) {
    if (error instanceof WorkflowUpdateFailedError && error.cause instanceof ApplicationFailure &&
        error.cause.type === rejectionType) {
      if (endsByItself(Refuser.Chain, error.cause.message)) {
        if (updateId !== undefined && await recordedAnswerOf(client, workflowId, updateId) !== null) {
          throw new Error(`the input committed and its answer is still owed: ${workflowId} has no room to give it (${error.cause.message})`);
        }
        throw new NotTakenError(error.cause.message);
      }
      return { outcome: "rejected", code: error.cause.message, revision: null };
    }
    if (error instanceof WorkflowNotFoundError) {
      const code = await notFoundVerdict(client, workflowId);
      const recorded = code === workflowClosed && updateId !== undefined ? await recordedAnswerOf(client, workflowId, updateId) : null;
      return recorded ?? { outcome: "rejected", code, revision: null };
    }
    throw error;
  }
}

/** The first answer of the committed input `updateId`, `null` when its chain does not remember it. */
function recordedAnswerOf(client: Client, workflowId: string, updateId: string): Promise<CommandResult | null> {
  const handle = client.workflow.getHandle<ProcessWorkflow>(workflowId);
  return committedBy(client, workflowId, async () => await readPages((from) => handle.query(recordedAnswerQuery, updateId, from)) as CommandResult | null,
    async ({ args, taken }) => {
      const earlier = args.kind === RunKind.Continue ? answeredInput(args.carry.inputs, updateId) : null;
      if (earlier !== null) return earlier;
      const last = await taken(updateId);
      switch (last.kind) {
        case "answered": return last.answer as CommandResult;
        case "unanswered": return undefined;
        case "never": return null;
      }
    });
}

/**
 * Why an Update found no Workflow at `workflowId`. SDK 1.27.0 raises `WorkflowNotFoundError` both for a closed
 * Workflow and for an address Temporal never held or no longer retains; a closed execution is still described within
 * its retention period, an unknown one is not. A running description contradicts the Update's answer and propagates.
 */
async function notFoundVerdict(client: Client, workflowId: string): Promise<string> {
  let status: string;
  try {
    status = (await client.workflow.getHandle(workflowId).describe()).status.name;
  } catch (error) {
    if (error instanceof WorkflowNotFoundError) return workflowUnknown;
    throw error;
  }
  if (status === "RUNNING") throw new Error(`Workflow ${workflowId} is running, yet an Update found no Workflow to take it`);
  return workflowClosed;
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
  constructor(private readonly client: Client, private readonly taskQueue: string) {}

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
   */
  async start(request: StartRequest): Promise<CommandResult> {
    const startWorkflowOperation = new WithStartWorkflowOperation<ProcessWorkflow>(workflowType, {
      taskQueue: this.taskQueue,
      workflowId: request.workflowId,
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
      return { outcome: "committed", code: null, revision: await settle.result() };
    } catch (error) {
      if (error instanceof WorkflowExecutionAlreadyStartedError) {
        return { outcome: "rejected", code: "workflow-already-started", revision: null };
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

  command(workflowId: string, stimulus: JsonValue, updateId?: string): Promise<CommandResult> {
    return this.submit(workflowId, commandUpdate, stimulus, updateId);
  }

  deliver(workflowId: string, stimulus: JsonValue, updateId?: string): Promise<CommandResult> {
    return this.submit(workflowId, deliverUpdate, stimulus, updateId);
  }

  /** Accepted only by a chain started with `Scheduling.External`. */
  timerFire(workflowId: string, stimulus: JsonValue, updateId?: string): Promise<CommandResult> {
    return this.submit(workflowId, timerFireUpdate, stimulus, updateId);
  }

  /** Accepted only by a chain started with `Scheduling.External`. */
  effectResult(workflowId: string, stimulus: JsonValue, updateId?: string): Promise<CommandResult> {
    return this.submit(workflowId, effectResultUpdate, stimulus, updateId);
  }

  async observation(workflowId: string): Promise<JsonValue> {
    return await observationOf(this.handle(workflowId));
  }

  /** The chain's encoded kernel state (`stateQuery`); a closed Workflow still answers it. */
  async state(workflowId: string): Promise<JsonValue> {
    const handle = this.handle(workflowId);
    return await readPages((from) => handle.query(stateQuery, from)) as JsonValue;
  }

  async hostView(workflowId: string): Promise<HostSnapshot> {
    return await hostViewOf(this.handle(workflowId));
  }

  publication(workflowId: string, afterRevision: number, limit = 100): Promise<PublicationPage> {
    return askChain(this.client, workflowId, (chain) => chain.query(publicationQuery, afterRevision, limit));
  }

  result(workflowId: string): Promise<ProcessResult> {
    return this.handle(workflowId).result();
  }

  async describe(workflowId: string): Promise<ProcessDescription | null> {
    try {
      const description = await this.handle(workflowId).describe();
      return {
        workflowId: description.workflowId,
        firstRunId: description.raw.workflowExecutionInfo?.firstRunId || description.runId,
        workflowType: description.type,
        taskQueue: description.taskQueue,
        chain: !closedForGood[description.status.code] ? ChainState.Running
          : description.status.name === "TERMINATED" ? ChainState.EndedOutside : ChainState.Ended,
        memo: (description.memo ?? null) as Readonly<Record<string, JsonValue>> | null,
      };
    } catch (error) {
      if (error instanceof WorkflowNotFoundError) return null;
      throw error;
    }
  }

  private handle(workflowId: string): WorkflowHandle<ProcessWorkflow> {
    return this.client.workflow.getHandle<ProcessWorkflow>(workflowId);
  }

  private submit(workflowId: string, update: typeof commandUpdate, stimulus: JsonValue, updateId: string | undefined): Promise<CommandResult> {
    return submitUpdate(this.client, workflowId, update, stimulus, updateId);
  }
}
