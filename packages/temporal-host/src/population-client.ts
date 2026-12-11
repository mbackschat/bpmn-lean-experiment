/**
 * A population's client: it registers deployments with the population ingress and submits population commands to it,
 * each by Update-with-Start, so the first call starts the ingress and every later one reaches the running one. Every
 * call names the chain configuration it expects, and an ingress running with another refuses it
 * (`host.population.configurationConflict`). A refusal before acceptance is answered as `{ refused }`. A command answered
 * `pending` (the ingress continued as new before it settled) is read back from `populationResult`.
 */
import {
  ApplicationFailure,
  WithStartWorkflowOperation,
  WorkflowNotFoundError,
  WorkflowUpdateFailedError,
  type Client,
} from "@temporalio/client";

import type { HostConfig } from "./host-contract.js";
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
  type PopulationIngressArgs,
  type PopulationRefusal,
  type PopulationResult,
  type RegisteredDeployment,
} from "./population-contract.js";
import type { JsonValue } from "./port.js";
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

type Ingress = (args: PopulationIngressArgs) => Promise<void>;

/** The Update's answer, or the refusal the ingress's validator or handler raised before it took the request. */
async function refusing<T>(call: () => Promise<T>): Promise<T | PopulationRefusal> {
  try {
    return await call();
  } catch (error) {
    if (error instanceof WorkflowUpdateFailedError && error.cause instanceof ApplicationFailure &&
        error.cause.type === rejectionType) {
      return { refused: error.cause.message };
    }
    throw error;
  }
}

export class PopulationClient implements PopulationHost {
  /**
   * `config` is the configuration of the chains the ingress starts for the population's receivers; `rolloverEvents`
   * forces the ingress to continue as new, `continuationBytes` lowers its continuation bound and `historyBytes` its
   * Event History byte budget, for tests.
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

  registerDeployment(request: Omit<DeploymentRequest, "config">): Promise<DeploymentAnswer> {
    return refusing(() => this.client.workflow.executeUpdateWithStart(registerDeploymentUpdate, {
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
  async command(kind: string, command: JsonValue & { readonly commandId: string }): Promise<CommandAnswer | PopulationRefusal> {
    const request = {
      commandId: command.commandId, kind, command, digest: populationCommandDigest(kind, command), config: this.config,
    };
    const outcome = await refusing(() => this.client.workflow.executeUpdateWithStart(populationCommandUpdate, {
      args: [request], updateId: populationCommandUpdateId(request), startWorkflowOperation: this.start(),
    }));
    if ("refused" in outcome) return outcome;
    if (outcome.kind === "answered") return outcome.answer;
    for (;;) {
      const recorded = await this.result(command.commandId);
      if (recorded.kind === "settled") return recorded.answer;
      if (recorded.kind === "unknown") throw new Error(`population command ${command.commandId} left the ledger unread`);
      await new Promise((resolve) => setTimeout(resolve, this.pollMs));
    }
  }

  /** Before the first call no ingress runs, so it recorded no command, as `deployment` reads it. */
  async result(commandId: string): Promise<PopulationResult> {
    try {
      return await this.ingress().query(populationResultQuery, commandId) as PopulationResult;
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
