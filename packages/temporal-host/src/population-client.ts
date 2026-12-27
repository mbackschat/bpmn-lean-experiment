/**
 * A population's client: it registers deployments with the population ingress and submits population commands to it,
 * each by Update-with-Start, so the first call starts the ingress and every later one reaches the running one. Every
 * call names the chain configuration it expects, and an ingress running with another refuses it
 * (`host.population.configurationConflict`). A refusal before acceptance is answered as `{ refused }`, unless time alone
 * ends it: then the ingress did not take the request, which is thrown (`NotTakenError`). A command answered
 * `pending`, since the ingress lets only a few Updates wait for their answers, is read back from `populationResult`.
 *
 * A pending command that the ingress holds no longer has settled, and its first answer stands in its record
 * (`population-record.ts`), which the client then reads; so it does once the ingress closed for good, or ended while the
 * command waited in its Update. Without a record, or with the record of other content, the answer is lost
 * (`AnswerLostError`, or the Update's own failure): the Namespace's retention period removed the record, the ingress
 * closed before it settled the command, or the answer was a refusal of other content. The client never submits it again
 * by itself, since without a record the command would act a second time.
 *
 * A refusal speaks of one sending only: an earlier one of the same content may wait in the queue or have settled, its
 * caller's connection lost since. So before a caller is told that a command or a registration was refused, the client
 * asks for that one, which costs a refused command one Query and one read of its record. Behind a refusal for the moment
 * it waits for that one's answer while it is pending, and answers it. A refusal for good, as of another configuration,
 * stays one, and tells what the look found (`PopulationRefusal.earlier`), never a success, whatever the record holds. If the
 * look cannot tell, the call fails otherwise than by the refusal: once a read saw the command pending and nothing holds its
 * answer any more (`AnswerLostError`), and after a read that failed, or `refusedReads` in a row that the server had no room
 * for, of which none is a sign of an earlier sending; beside a refusal for good that failure names both (`EarlierUnreadError`).
 * Only a sending of which nothing is known, not even a refusal, is answered from the record alone (`Sending`). It cannot see
 * a sending still on its way to the ingress, and a caller that submits and reads by itself (`submit`, `answered`), as a
 * Timer's firing does, is told of the one sending alone.
 *
 * The server's refusal of an Update past the ingress's unfinished ones is no such answer but transport's, which the SDK's
 * client retries (RESOURCE_EXHAUSTED, ten attempts over about forty seconds) before it throws; a call that threw may be
 * made again, since a command's Update ID and a deployment's request identifier name it. An ingress Run that is ending
 * takes nothing either, and one whose fan-out needs what is left of it takes nothing until that fan-out can be carried,
 * which may last minutes (`nextRunCode`): the client asks again for about forty seconds, which covers the end of a Run but
 * not a long fan-out, and then throws.
 */
import {
  ApplicationFailure,
  ServiceError,
  WithStartWorkflowOperation,
  WorkflowNotFoundError,
  WorkflowUpdateFailedError,
  isGrpcServiceError,
  type Client,
} from "@temporalio/client";

import { Refuser } from "./capacity.js";
import type { HostConfig } from "./host-contract.js";
import { EarlierUnreadError, NotTakenError, unlessNotTaken } from "./not-taken.js";
import {
  commandRecordWorkflowId,
  deploymentWorkflowId,
  keyShardWorkflowId,
  populationCommandDigest,
  populationCommandUpdateId,
  populationIngressWorkflowId,
} from "./population-address.js";
import {
  populationIngressWorkflowType,
  type CommandAnswer,
  type CommandRecordArgs,
  type DeploymentAnswer,
  type DeploymentRequest,
  type PopulationCommandOutcome,
  type CommandRecord,
  type PopulationIngressArgs,
  type PopulationRefusal,
  type PopulationResult,
  type RegisteredAnswer,
  type RegisteredDeployment,
  type RegistrationAnswer,
  type TakenCommand,
} from "./population-contract.js";
import type { JsonValue } from "./port.js";
import { nextRunCode } from "./population.js";
import { keyShardOf, type DeploymentRequestRecord } from "./population-keys.js";
import { runHistoryEvents, type RunHistoryEvent } from "./run-history.js";
import type { PopulationHost } from "./process-port.js";
import {
  deploymentProgramQuery,
  keyShardRequestQuery,
  populationBacklogQuery,
  populationCommandUpdate,
  populationDeploymentsQuery,
  populationResultQuery,
  registerDeploymentUpdate,
  rejectionType,
} from "./protocol.js";

type PopulationCommand = JsonValue & { readonly commandId: string };

/** The statuses a Workflow execution keeps for good. */
const closedStatuses: ReadonlySet<string> = new Set(["COMPLETED", "FAILED", "CANCELLED", "TERMINATED", "TIMED_OUT"]);

type Ingress = (args: PopulationIngressArgs) => Promise<void>;

/**
 * The Update's answer, or the refusal the ingress's validator or handler raised or answered before it took the request,
 * thrown when it ends by itself.
 */
async function refusing<T extends object>(call: () => Promise<T>): Promise<T | PopulationRefusal> {
  return unlessNotTaken<T>(Refuser.Ingress, await call().catch((error: unknown): PopulationRefusal => {
    if (error instanceof WorkflowUpdateFailedError && error.cause instanceof ApplicationFailure &&
        error.cause.type === rejectionType) {
      return { refused: error.cause.message };
    }
    throw error;
  }));
}

/**
 * What one request's sending came to: `refused` for good, `notTaken` for the moment, or `uncertain`, when its failure says
 * nothing of the request. A value and not an exception, so that no later failure is taken for the sending's own.
 */
type Sending<T> =
  | { readonly kind: "answered"; readonly answer: T }
  | { readonly kind: "refused"; readonly code: string }
  | { readonly kind: "notTaken"; readonly error: NotTakenError }
  | { readonly kind: "uncertain"; readonly error: unknown };

/**
 * The longest pause between two reads of a pending command's answer: once at it, the 256 commands a queue holds ask for
 * fewer than a hundred Queries a second together. An answer stays readable for `populationCapacity.answerUnreadMs`, so
 * only reads that take or fail longer than that find it in the command's record alone.
 */
const longestPollMs = 5_000;

/** With the pauses `longestPollMs` caps, over 40 s: longer than an ending Run stays for its unread answers. */
const nextRunAttempts = 15;

/** gRPC's NOT_FOUND and RESOURCE_EXHAUSTED ([status codes](https://grpc.github.io/grpc/core/md_doc_statuscodes.html)). */
const grpcNotFound = 5;
const grpcResourceExhausted = 8;

/**
 * Whether the server only had no room for a Query: it buffers one for a Workflow whose task is under way and refuses the
 * next (`history.maxBufferedQueryCount`, Temporal Server 1.31.2). It says nothing of the command, so its client asks again.
 */
function queryRefused(error: unknown): boolean {
  for (let cause: unknown = error; cause instanceof Error; cause = cause.cause) {
    if (isGrpcServiceError(cause) && cause.code === grpcResourceExhausted) return true;
  }
  return false;
}

/**
 * After how many reads of a pending command's answer its client asks each time whether the ingress still runs. A closed
 * ingress answers Queries as it stood, `pending` for ever, so the check stays due until one was made: a throttled read or
 * check does not count as it, or a client whose due reads alone are throttled would read on without end.
 */
const readsPerCheck = 8;

/**
 * How many reads in a row the server may have no room for before their caller is told so. The SDK's client made each ten
 * times, over about forty seconds, so the client waits minutes for a look and never without end.
 */
const refusedReads = 4;

/** What a read of a command found, or that the server had no room for it, which says nothing of the command. */
type Look = PopulationResult | { readonly kind: "unread"; readonly error: unknown };

/** A pending command's answer that can no longer be read; whether the command acted is not known from here. */
export class AnswerLostError extends Error {
  override readonly name = "AnswerLostError";
}

const answerGone = (command: PopulationCommand): AnswerLostError =>
  new AnswerLostError(`neither the ingress nor a record holds the answer of population command ${command.commandId}`);

/**
 * The first answer recorded for the command `commandId` of `population`, `null` when none is, or no longer. It is the
 * input of the record's Workflow, read from the first Event of its history, which takes no Worker and stands for one that
 * ended or was terminated as well.
 */
export async function readCommandRecord(client: Client, population: string, commandId: string): Promise<CommandRecord | null> {
  const workflowId = commandRecordWorkflowId(population, commandId);
  let started: RunHistoryEvent | undefined;
  try {
    ({ value: started = undefined } = await runHistoryEvents(client, workflowId).next());
  } catch (error) {
    if (!isGrpcServiceError(error)) throw error;
    if (error.code === grpcNotFound) return null;
    // The service throws the bare failure, which the SDK's own calls wrap.
    throw new ServiceError(`the command record ${workflowId} could not be read`, { cause: error });
  }
  // Read as none, it would let the command act a second time; an operator finds the record by the Workflow ID.
  const args = await workflowInput<Partial<CommandRecordArgs>>(client, workflowId, started).catch((cause: unknown): never => {
    throw new TypeError(`the command record ${workflowId} cannot be decoded`, { cause });
  });
  if (args?.record?.answer?.commandId !== commandId) throw new TypeError(`the command record ${workflowId} holds no answer`);
  return args.record;
}

/**
 * The argument the Workflow `workflowId` began with, by its first Event, decoded as the SDK's client encoded it: the
 * codecs in opposite order, then the converter, each told the Workflow the payload belongs to. The SDK exports no
 * function for it. A payload the converter offloaded to external storage does not decode, which throws.
 */
async function workflowInput<T>(client: Client, workflowId: string, started: RunHistoryEvent | undefined): Promise<T | undefined> {
  const { namespace, loadedDataConverter: { payloadCodecs, payloadConverter } } = client.options;
  const context = { type: "workflow", namespace, workflowId } as const;
  let payloads = [...started?.workflowExecutionStartedEventAttributes?.input?.payloads ?? []];
  for (const codec of payloadCodecs.toReversed()) payloads = await codec.decode(payloads, context);
  const [payload] = payloads;
  return payload === undefined ? undefined : payloadConverter.fromPayload<T>(payload, context);
}

export class PopulationClient implements PopulationHost {
  /**
   * `config` is the configuration of the chains the ingress starts for the population's receivers; `rolloverEvents`
   * forces the ingress to continue as new, `continuationBytes` lowers its continuation bound and `historyBytes` its
   * Event History byte budget, for tests; `pollMs` is the pause before the second read of a pending answer, each later
   * one half as long again up to `longestPollMs`, so a poll adds at most about half of what the command took.
   */
  constructor(
    private readonly client: Client,
    private readonly taskQueue: string,
    readonly population: string,
    private readonly config: HostConfig,
    private readonly rolloverEvents: number | null = null,
    private readonly continuationBytes: number | null = null,
    private readonly historyBytes: number | null = null,
    private readonly pollMs = 200,
  ) {}

  /** What `call` came to once a Run of the ingress takes it, asked again while it takes nothing, `nextRunAttempts` times in all. */
  private async sent<T extends object>(call: () => Promise<T | { readonly refused: string }>): Promise<Sending<T>> {
    for (let attempt = 1, pauseMs = this.pollMs; ; attempt += 1, pauseMs = Math.min(longestPollMs, pauseMs * 1.7)) {
      try {
        const answer = await refusing(call);
        return "refused" in answer ? { kind: "refused", code: answer.refused } : { kind: "answered", answer };
      } catch (error) {
        if (!(error instanceof NotTakenError)) return { kind: "uncertain", error };
        if (error.code !== nextRunCode || attempt === nextRunAttempts) return { kind: "notTaken", error };
      }
      await new Promise((resolve) => setTimeout(resolve, pauseMs));
    }
  }

  /**
   * Registers a deployment. A request's record is written after every other record of its deployment, so one that is found
   * after a refusal shows a complete registration: its answer stands for a refusal for the moment and beside one for good.
   * None shows nothing: an earlier sending may be registering, its deployment visible before its record, or on its way.
   */
  async registerDeployment(request: Omit<DeploymentRequest, "config">): Promise<RegistrationAnswer> {
    const sending = await this.sent<RegisteredAnswer>(() => this.client.workflow.executeUpdateWithStart(registerDeploymentUpdate, {
      args: [{ ...request, config: this.config }], startWorkflowOperation: this.start(),
    }));
    const recorded = async (): Promise<DeploymentAnswer | null> => {
      const record = await this.deployment(request.deploymentRequestId);
      return record?.digest === request.digest ? record.answer : null;
    };
    switch (sending.kind) {
      case "answered": return sending.answer;
      case "uncertain": throw sending.error;
      case "notTaken": {
        const answer = await recorded();
        if (answer === null) throw sending.error;
        return answer;
      }
      case "refused": {
        const answer = await recorded().catch((cause: unknown): never => {
          throw new EarlierUnreadError(sending.code, cause);
        });
        return answer === null ? { refused: sending.code } : { refused: sending.code, earlier: answer };
      }
    }
  }

  /** What a deployment request's key shard records of it, `null` when it was never registered or its shard never started. */
  async deployment(deploymentRequestId: string): Promise<DeploymentRequestRecord | null> {
    try {
      return await this.client.workflow.getHandle(keyShardWorkflowId(this.population, keyShardOf("request", deploymentRequestId)))
        .query(keyShardRequestQuery, deploymentRequestId);
    } catch (error) {
      if (error instanceof WorkflowNotFoundError) return null;
      throw error;
    }
  }

  /**
   * Every registered deployment with its program, in deploy order, none when no ingress runs: the ingress names the
   * deployments and each deployment's Workflow answers its program.
   */
  async deployments(): Promise<readonly RegisteredDeployment[]> {
    let deploymentIds: readonly number[];
    try {
      deploymentIds = await this.ingress().query(populationDeploymentsQuery);
    } catch (error) {
      if (error instanceof WorkflowNotFoundError) return [];
      throw error;
    }
    return Promise.all(deploymentIds.map(async (deploymentId) => ({
      deploymentId,
      program: await this.client.workflow.getHandle(deploymentWorkflowId(this.population, deploymentId)).query(deploymentProgramQuery),
    })));
  }

  /**
   * Submit a command in the population scenario contract's form, `kind` its step kind; its answer once it settled. An
   * ingress that ends fails the Updates that wait, a command's too whose record it wrote before, so the record judges a
   * failure of which nothing else is known, and a refusal for the moment is judged by what the ingress holds as well.
   */
  async command(kind: string, command: PopulationCommand): Promise<CommandAnswer | PopulationRefusal> {
    const sending = await this.sent<PopulationCommandOutcome>(() => this.update(kind, command));
    switch (sending.kind) {
      case "answered": return sending.answer.kind === "answered" ? sending.answer.answer : this.awaited(kind, command);
      case "uncertain": return this.recordedOr(kind, command, sending.error);
      case "notTaken": {
        const earlier = await this.fate(kind, command, { taken: false, waits: true });
        if (earlier.kind !== "settled") throw sending.error;
        return earlier.answer;
      }
      case "refused": {
        // The settings a sending names are no part of the command's content, so an earlier answer never stands for their refusal.
        const earlier = await this.earlier(kind, command, sending.code);
        return earlier === null ? { refused: sending.code } : { refused: sending.code, earlier };
      }
    }
  }

  /** The answer of a command the ingress took, read once it settled. */
  private async awaited(kind: string, command: PopulationCommand): Promise<CommandAnswer> {
    let fate: PopulationResult;
    try {
      fate = await this.fate(kind, command, { taken: true, waits: true });
    } catch (error) {
      return this.recordedOr(kind, command, error);
    }
    if (fate.kind !== "settled") throw answerGone(command);
    return fate.answer;
  }

  /** The command's recorded answer, and without one, or when it cannot be read, `error`, which left it open whether the command settled. */
  private async recordedOr(kind: string, command: PopulationCommand, error: unknown): Promise<CommandAnswer> {
    const answer = await this.recordedAnswer(kind, command).catch(() => null);
    if (answer === null) throw error;
    return answer;
  }

  /**
   * What is known of an earlier sending of a command refused for good with `code`, `null` when neither the ingress nor a
   * record knows one. Where the ingress could not be asked the record alone may still tell; if it does not, the look says nothing.
   */
  private async earlier(kind: string, command: PopulationCommand, code: string): Promise<TakenCommand | null> {
    try {
      const fate = await this.fate(kind, command, { taken: false, waits: false });
      return fate.kind === "unknown" ? null : fate;
    } catch (cause) {
      const answer = await this.recordedAnswer(kind, command).catch(() => null);
      if (answer === null) throw new EarlierUnreadError(code, cause);
      return { kind: "settled", answer };
    }
  }

  /**
   * What became of a command: `waits` reads on while it is pending, a pause apart. One that was `taken`, or that a read
   * saw pending, is never `unknown` after it: its answer is lost then. `refusedReads` reads in a row that the server had
   * no room for fail as the last of them, since whether an ingress took the command stays open.
   */
  private async fate(kind: string, command: PopulationCommand, { taken, waits }: { readonly taken: boolean; readonly waits: boolean }): Promise<PopulationResult> {
    let accepted = taken;
    let unread = 0;
    for (let pauseMs = this.pollMs, unchecked = 1; ; pauseMs = Math.min(longestPollMs, pauseMs * 1.5), unchecked += 1) {
      const due = unchecked >= readsPerCheck;
      const held = await this.look(kind, command, due);
      if (due && held.kind !== "unread") unchecked = 0;
      switch (held.kind) {
        case "settled": return held;
        case "unknown":
          if (accepted) throw answerGone(command);
          return held;
        case "pending":
          if (!waits) return held;
          [accepted, unread] = [true, 0];
          break;
        case "unread":
          unread += 1;
          if (unread === refusedReads) throw held.error;
          break;
      }
      // The commands of one burst turn pending together, so each spreads its reads over the second half of its pause.
      await new Promise((resolve) => setTimeout(resolve, pauseMs * (1 + Math.random()) / 2));
    }
  }

  /** One submission of a command, for a caller that repeats a refused one and reads a pending answer itself (`answered`). */
  submit(kind: string, command: PopulationCommand): Promise<PopulationCommandOutcome | PopulationRefusal> {
    return refusing(() => this.update(kind, command));
  }

  /**
   * Read number `reads`, from 1, of the answer of a command that was `pending`; `null` while it still is, or while the
   * server had no room for a read at which no check is due (`readsPerCheck`). At one that is, the read fails, so that its
   * caller, which counts the reads, makes the same one again.
   */
  async answered(kind: string, command: PopulationCommand, reads: number): Promise<CommandAnswer | null> {
    const due = reads % readsPerCheck === 0;
    const held = await this.look(kind, command, due);
    if (due && held.kind === "unread") throw held.error;
    if (held.kind === "unknown") throw answerGone(command);
    return held.kind === "settled" ? held.answer : null;
  }

  /**
   * One read of what became of a command: `unknown` when neither the ingress nor a record holds it, `unread` when the
   * server had no room for it. When the check is `due`, a `pending` answer is told only once the ingress was seen to run,
   * and `unread` says as well that the check was not finished.
   */
  private async look(kind: string, command: PopulationCommand, due: boolean): Promise<Look> {
    const unread = (error: unknown): Look => {
      if (queryRefused(error)) return { kind: "unread", error };
      throw error;
    };
    const read = () => this.recorded(command.commandId, populationCommandDigest(kind, command)).catch(unread);
    let held = await read();
    if (held.kind === "pending") {
      if (!due) return held;
      const closed = await this.closed().catch(unread);
      if (closed === false) return held;
      if (closed !== true) return closed;
      // It may have settled the command and closed since that read.
      held = await read();
    }
    if (held.kind === "settled" || held.kind === "unread") return held;
    // The record is written before the ingress settles the command, so an ingress that holds it no longer left it.
    const answer = await this.recordedAnswer(kind, command);
    if (answer !== null) return { kind: "settled", answer };
    if (held.kind === "pending") throw new AnswerLostError(`the population ingress closed before it answered command ${command.commandId}`);
    return held;
  }

  /** The answer the command's record holds for its content, `null` without a record or with other content's. */
  private async recordedAnswer(kind: string, command: PopulationCommand): Promise<CommandAnswer | null> {
    const record = await readCommandRecord(this.client, this.population, command.commandId);
    return record !== null && record.digest === populationCommandDigest(kind, command) ? record.answer : null;
  }

  private update(kind: string, command: PopulationCommand): Promise<PopulationCommandOutcome> {
    const request = {
      commandId: command.commandId, kind, command, digest: populationCommandDigest(kind, command), config: this.config,
    };
    return this.client.workflow.executeUpdateWithStart(populationCommandUpdate, {
      args: [request], updateId: populationCommandUpdateId(request), startWorkflowOperation: this.start(),
    });
  }

  /** Whether the ingress ended other than by continuing as new, which it does only when it failed or was ended from outside. */
  private async closed(): Promise<boolean> {
    const { status } = await this.ingress().describe();
    return closedStatuses.has(status.name);
  }

  /**
   * The command's first answer from its record, and without one what the ingress holds. The record goes first since it
   * alone stays the same: the ingress says `pending` while a repeat waits, for ever once it closed, and answers with the
   * repeat's ordinal after it. It costs a command not settled yet one read more, and a settled one no Query and so no
   * Worker. An `unknown` command may have settled and been forgotten since the first look, so its record is read again.
   */
  async result(commandId: string): Promise<PopulationResult> {
    const settled = async (): Promise<PopulationResult | null> => {
      const record = await readCommandRecord(this.client, this.population, commandId);
      return record === null ? null : { kind: "settled", answer: record.answer };
    };
    const first = await settled();
    if (first !== null) return first;
    const held = await this.recorded(commandId, null);
    return held.kind === "unknown" ? await settled() ?? held : held;
  }

  /**
   * What the ingress holds of the command `commandId`, with `digest` of the one with that content only
   * (`populationResult`); before the first call no ingress runs, so it holds nothing.
   */
  private async recorded(commandId: string, digest: string | null): Promise<PopulationResult> {
    try {
      return await this.ingress().query(populationResultQuery, commandId, digest) as PopulationResult;
    } catch (error) {
      if (error instanceof WorkflowNotFoundError) return { kind: "unknown" };
      throw error;
    }
  }

  backlog(): Promise<number> {
    return this.ingress().query(populationBacklogQuery);
  }

  private ingress() {
    return this.client.workflow.getHandle<Ingress>(populationIngressWorkflowId(this.population));
  }

  private start(): WithStartWorkflowOperation<Ingress> {
    return new WithStartWorkflowOperation<Ingress>(populationIngressWorkflowType, {
      workflowId: populationIngressWorkflowId(this.population),
      taskQueue: this.taskQueue,
      workflowIdConflictPolicy: "USE_EXISTING",
      args: [{
        population: this.population, config: this.config, rolloverEvents: this.rolloverEvents,
        continuationBytes: this.continuationBytes, historyBytes: this.historyBytes, carried: null,
      }],
    });
  }
}
