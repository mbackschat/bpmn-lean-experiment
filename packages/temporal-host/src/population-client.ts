/**
 * A population's client: it registers deployments with the population ingress and submits population commands to it,
 * each by Update-with-Start, so the first call starts the ingress and every later one reaches the running one. Every
 * call names the chain configuration it expects, and an ingress running with another refuses it
 * (`host.population.configurationConflict`). A refusal before acceptance is answered as `{ refused }`, unless time alone
 * ends it: then the ingress did not take the request, which is thrown (`NotTakenError`). A command answered
 * `pending`, since the ingress lets only a few Updates wait for their answers, is read back from `populationResult`.
 *
 * A pending command that the ingress holds no longer has settled, and its answer yielded before a read reached it, for
 * instance while Queries were refused longer than an unread answer stays (`populationCapacity.answerUnreadMs`). The
 * client then throws and never submits it again: the ledger that would answer the repeat yielded with it, so the
 * command would act a second time. The same holds once the ingress closed for good (`AnswerLostError`).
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
  WithStartWorkflowOperation,
  WorkflowNotFoundError,
  WorkflowUpdateFailedError,
  isGrpcServiceError,
  type Client,
} from "@temporalio/client";

import { Refuser } from "./capacity.js";
import type { HostConfig } from "./host-contract.js";
import { NotTakenError, unlessNotTaken } from "./not-taken.js";
import {
  deploymentWorkflowId,
  keyShardWorkflowId,
  populationCommandDigest,
  populationCommandUpdateId,
  populationIngressWorkflowId,
} from "./population-address.js";
import {
  populationIngressWorkflowType,
  type CommandAnswer,
  type DeploymentAnswer,
  type DeploymentRequest,
  type PopulationCommandOutcome,
  type PopulationIngressArgs,
  type PopulationRefusal,
  type PopulationResult,
  type RegisteredDeployment,
} from "./population-contract.js";
import type { JsonValue } from "./port.js";
import { nextRunCode } from "./population.js";
import { keyShardOf } from "./population-keys.js";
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
 * The longest pause between two reads of a pending command's answer: once at it, the 256 commands a queue holds ask for
 * fewer than a hundred Queries a second together. An answer stays readable for `populationCapacity.answerUnreadMs`, so
 * only reads that take or fail longer than that miss it.
 */
const longestPollMs = 5_000;

/** With the pauses `longestPollMs` caps, over 40 s: longer than an ending Run stays for its unread answers. */
const nextRunAttempts = 15;

/** gRPC's RESOURCE_EXHAUSTED ([status codes](https://grpc.github.io/grpc/core/md_doc_statuscodes.html)). */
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

/** After how many reads of a pending command's answer its client asks each time whether the ingress still runs. */
const readsPerCheck = 8;

/** A pending command's answer that can no longer be read; whether the command acted is not known from here. */
export class AnswerLostError extends Error {
  override readonly name = "AnswerLostError";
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

  /** `call`'s answer once a Run of the ingress takes it, asked again while it takes nothing, `nextRunAttempts` times in all. */
  private async taken<T extends object>(call: () => Promise<T>): Promise<T | PopulationRefusal> {
    for (let attempt = 1, pauseMs = this.pollMs; ; attempt += 1, pauseMs = Math.min(longestPollMs, pauseMs * 1.7)) {
      try {
        return await refusing(call);
      } catch (error) {
        if (!(error instanceof NotTakenError) || error.code !== nextRunCode || attempt === nextRunAttempts) throw error;
      }
      await new Promise((resolve) => setTimeout(resolve, pauseMs));
    }
  }

  registerDeployment(request: Omit<DeploymentRequest, "config">): Promise<DeploymentAnswer> {
    return this.taken(() => this.client.workflow.executeUpdateWithStart(registerDeploymentUpdate, {
      args: [{ ...request, config: this.config }], startWorkflowOperation: this.start(),
    }));
  }

  /**
   * The answer a deployment request received, which its key shard records, `null` when it was never registered or its
   * shard never started.
   */
  async deployment(deploymentRequestId: string): Promise<DeploymentAnswer | null> {
    try {
      const read = await this.client.workflow.getHandle(keyShardWorkflowId(this.population, keyShardOf("request", deploymentRequestId)))
        .query(keyShardRequestQuery, deploymentRequestId);
      return read?.answer ?? null;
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

  /** Submit a command in the population scenario contract's form, `kind` its step kind; its answer once it settled. */
  async command(kind: string, command: PopulationCommand): Promise<CommandAnswer | PopulationRefusal> {
    const outcome = await this.taken(() => this.update(kind, command));
    if ("refused" in outcome) return outcome;
    if (outcome.kind === "answered") return outcome.answer;
    for (let pauseMs = this.pollMs, reads = 1; ; pauseMs = Math.min(longestPollMs, pauseMs * 1.5), reads += 1) {
      const answer = await this.answered(kind, command, reads);
      if (answer !== null) return answer;
      // The commands of one burst turn pending together, so each spreads its reads over the second half of its pause.
      await new Promise((resolve) => setTimeout(resolve, pauseMs * (1 + Math.random()) / 2));
    }
  }

  /** One submission of a command, for a caller that repeats a refused one and reads a pending answer itself (`answered`). */
  submit(kind: string, command: PopulationCommand): Promise<PopulationCommandOutcome | PopulationRefusal> {
    return refusing(() => this.update(kind, command));
  }

  /**
   * Read number `reads`, from 1, of the answer of a command that was `pending`; `null` while it still is. A closed
   * ingress answers Queries as it stood, `pending` for ever, so every `readsPerCheck`th read asks whether it runs.
   */
  async answered(kind: string, command: PopulationCommand, reads: number): Promise<CommandAnswer | null> {
    const read = () => this.recorded(command.commandId, populationCommandDigest(kind, command)).catch((error: unknown): PopulationResult => {
      if (queryRefused(error)) return { kind: "pending" };
      throw error;
    });
    let recorded = await read();
    if (recorded.kind === "pending" && reads % readsPerCheck === 0 && await this.closed()) {
      // It may have settled the command and closed since that read.
      recorded = await read();
      if (recorded.kind === "pending") throw new AnswerLostError(`the population ingress closed before it answered command ${command.commandId}`);
    }
    if (recorded.kind === "unknown") throw new AnswerLostError(`the ingress no longer holds the answer of population command ${command.commandId}`);
    return recorded.kind === "settled" ? recorded.answer : null;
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

  /** Before the first call no ingress runs, so it recorded no command, as `deployment` reads it. */
  result(commandId: string): Promise<PopulationResult> {
    return this.recorded(commandId, null);
  }

  /** The result of the command `commandId`, with `digest` of the one with that content only (`populationResult`). */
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
