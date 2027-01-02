/** The Temporal realization of `TimerHost`: a driver is a Workflow (`timer-driving.ts`), begun by its first order. */
import { WorkflowExecutionAlreadyStartedError, type Client } from "@temporalio/client";

import { askDeployment } from "./deployment-read.js";
import type { HostConfig } from "./host-contract.js";
import { isAbsent } from "./not-found.js";
import { NotTakenError, inputSkippedCode } from "./not-taken.js";
import { timerDriverWorkflowId } from "./population-address.js";
import { timerDriverWorkflowType, type TimerDriverArgs } from "./population-contract.js";
import { populationPort } from "./population-port.js";
import { deploymentSummaryQuery, timerOrderUpdate, timerViewQuery } from "./protocol.js";
import { resendingSkipped, updateSkipped } from "./skipped-update.js";
import { TimerDriverState, beginDriver, isAsOrdered, viewOf, type TimerDriverView, type TimerName, type TimerOrder } from "./timer-driver.js";
import type { TimerHost, TimerOrdered } from "./timer-host.js";

/** How long an order or a read waits for a Worker. An order that is not answered may still be taken, and its repeat is then the same one. */
const answerMs = 10_000;

export class TimerClient implements TimerHost {
  constructor(private readonly client: Client, private readonly taskQueue: string, private readonly config: HostConfig) {}

  async order(name: TimerName, order: TimerOrder): Promise<TimerOrdered | null> {
    const { state, revision } = order;
    if (revision === 0 && state !== TimerDriverState.Replaced) {
      const driver = beginDriver(state);
      const args: TimerDriverArgs = { ...name, config: this.config, driver };
      try {
        await this.client.workflow.start<(args: TimerDriverArgs) => Promise<TimerDriverView>>(timerDriverWorkflowType, {
          workflowId: this.workflowId(name), taskQueue: this.taskQueue, workflowIdReusePolicy: "ALLOW_DUPLICATE_FAILED_ONLY", args: [args],
        });
        return { taken: true, view: viewOf(driver) };
      } catch (error) {
        if (!(error instanceof WorkflowExecutionAlreadyStartedError)) throw error;
      }
    }
    try {
      return await this.answer(() => resendingSkipped(() => this.driver(name).executeUpdate(timerOrderUpdate, { args: [order] })));
    } catch (error) {
      const view = await this.ended(name);
      if (view === undefined) throw updateSkipped(error) ? new NotTakenError(inputSkippedCode) : error;
      return view === null ? null : { taken: isAsOrdered(view, order), view };
    }
  }

  async read(name: TimerName): Promise<TimerDriverView | null> {
    const ended = await this.ended(name);
    if (ended !== undefined) return ended;
    const view = await this.answer(() => this.driver(name).query(timerViewQuery));
    if (view.state !== TimerDriverState.Held) return view;
    const summary = await this.answer(() => askDeployment(this.client, name.population, name.deploymentId, (deployment) => deployment.query(deploymentSummaryQuery)));
    return summary === null ? view : { ...view, nextDueMs: populationPort.nextTimerOccurrence(summary.answer, name.startEvent, Date.now()) };
  }

  /** What a driver that ended came to, `null` when there is none or somebody ended it in Temporal, and `undefined` while it runs. */
  private async ended(name: TimerName): Promise<TimerDriverView | null | undefined> {
    const driver = this.driver(name);
    try {
      const { status } = await driver.describe();
      if (status.name === "RUNNING" || status.name === "PAUSED") return undefined;
      return status.name === "COMPLETED" ? await driver.result() : null;
    } catch (error) {
      if (await isAbsent(this.client, this.workflowId(name), error)) return null;
      throw error;
    }
  }

  private answer<T>(call: () => Promise<T>): Promise<T> {
    return this.client.withDeadline(Date.now() + answerMs, call);
  }

  private driver(name: TimerName) {
    return this.client.workflow.getHandle<(args: TimerDriverArgs) => Promise<TimerDriverView>>(this.workflowId(name));
  }

  private workflowId({ population, deploymentId, startEvent }: TimerName): string {
    return timerDriverWorkflowId(population, deploymentId, startEvent);
  }
}
