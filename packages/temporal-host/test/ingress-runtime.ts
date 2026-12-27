/**
 * The part of the Temporal Workflow runtime the population ingress uses, in process, with the server rules its progress
 * depends on (Temporal Server 1.31.2, `service/history/workflow/update/registry.go`): a Workflow execution holds at most
 * ten unfinished Updates, admitted ones included, and refuses the next until one completes; a Run takes 2,000 in all and
 * suggests to continue as new at 1,800; it keeps an accepted Update's outcome under its ID, a refusal included, and
 * forgets one its validator refused. Importing this module makes every later import of
 * `@temporalio/workflow` in the process resolve to it, so the compiled ingress runs unchanged; it counts a Run's events
 * and bytes and models no replay or persistence, which the hosted witnesses cover.
 *
 * One tick stands for one Workflow Task: it hands every admitted Update to its handler, runs the Workflow until nothing
 * more can proceed, and only then completes the finished Updates at the server, which frees their places. As in the
 * SDK, every condition that holds at one look wakes together, before any of the waiters runs.
 */
import { randomUUID } from "node:crypto";
import { registerHooks } from "node:module";

import { ApplicationFailure, WorkflowUpdateFailedError, type Client } from "@temporalio/client";

registerHooks({
  resolve: (specifier, context, next) => specifier === "@temporalio/workflow"
    ? { url: import.meta.url, shortCircuit: true } : next(specifier, context),
});

/** The server's default `history.maxInFlightUpdates`. */
export const serverPlaces = 10;
/** The server's default `history.maxTotalUpdates`, and the share of it at which it suggests to continue as new. */
export const serverUpdates = 2_000;
const suggestedUpdates = 1_800;
/** The history length at which the server suggests to continue as new (`limit.historyCount.suggestContinueAsNew`). */
const suggestedEvents = 4_096;

type Handler = (...args: unknown[]) => unknown;
type Definition = Readonly<{ type: "update" | "query"; name: string }>;
type Activities = Readonly<Record<string, (request: never) => Promise<unknown>>>;
type Update = Readonly<{ id: string; name: string; args: readonly unknown[]; settle: (value: unknown) => void; fail: (error: Error) => void }>;

/** The server's refusal of an Update past a limit, or an answer lost on its way; an Activity repeats either. */
export class UpdateRefused extends Error {}

class ContinuedAsNew {
  readonly args: unknown;
  constructor(args: unknown) {
    this.args = args;
  }
}

const pause = (ms: number): Promise<void> => new Promise((resolve) => setTimeout(resolve, ms));
const drained = (): Promise<void> => new Promise((resolve) => setImmediate(resolve));

/** One Workflow execution chain: its Runs, their handlers and the Updates the server holds for it. */
export class WorkflowRuntime {
  private readonly handlers = new Map<string, Readonly<{ run: Handler; validator: Handler | undefined }>>();
  private readonly conditions = new Set<Readonly<{ holds: () => boolean; until: number; resolve: (held: boolean) => void }>>();
  private readonly recorded = new Map<string, Promise<unknown>>();
  private admitted: Update[] = [];
  private completed: (() => void)[] = [];
  private open = true;
  runId = randomUUID();
  runs = 1;
  /** Updates the server holds unfinished, by name. */
  readonly unfinished: string[] = [];
  /** Handlers of this Run started and not returned. */
  running = 0;
  /** This Run's accepted Updates, history events and history bytes. */
  updates = 0;
  events = 0;
  bytes = 0;
  /** Set by a test to make the Run continue as new, as the server's suggestion does; a new Run clears it. */
  suggested = false;
  /** Whether the answer of the Update `name` is lost on its way to the caller, which then asks again. */
  loses: (name: string) => boolean = () => false;
  /** Every refusal the server gave, by Update name. */
  readonly refusals: string[] = [];
  failure: unknown = null;

  readonly activities: Activities;

  constructor(activities: Activities) {
    this.activities = activities;
  }

  /** Runs `workflow` from `args`, each Run after the last, until `close`. */
  start<A>(workflow: (args: A) => Promise<void>, args: A): void {
    current = this;
    const run = (given: A): void => {
      workflow(given).then(() => undefined, (error: unknown) => {
        if (!(error instanceof ContinuedAsNew)) {
          this.failure = error;
          return;
        }
        this.handlers.clear();
        this.conditions.clear();
        this.recorded.clear();
        this.runId = randomUUID();
        this.runs += 1;
        this.suggested = false;
        this.updates = this.events = this.bytes = 0;
        run(JSON.parse(JSON.stringify(error.args)) as A);
      });
    };
    run(args);
    void this.tick();
  }

  close(): void {
    this.open = false;
  }

  private async tick(): Promise<void> {
    while (this.open) {
      const batch = this.admitted;
      this.admitted = [];
      if (batch.length > 0) this.events += 3;
      for (const update of batch) {
        this.handle(update);
        this.wake();
      }
      do await drained(); while (this.wake());
      const completed = this.completed;
      this.completed = [];
      for (const complete of completed) complete();
      await pause(1);
    }
  }

  /** Wakes every waiter whose condition holds now; whether any did. */
  private wake(): boolean {
    const held = [...this.conditions].map((waiting) => [waiting, waiting.holds()] as const)
      .filter(([waiting, holds]) => holds || Date.now() >= waiting.until);
    for (const [waiting, holds] of held) {
      this.conditions.delete(waiting);
      waiting.resolve(holds);
    }
    return held.length > 0;
  }

  private handle(update: Update): void {
    const handler = this.handlers.get(update.name);
    if (handler === undefined) {
      this.admitted.push(update);
      return;
    }
    const failing = (error: unknown) => (): void => update.fail(new WorkflowUpdateFailedError("Workflow Update failed", error as Error));
    try {
      handler.validator?.(...update.args);
    } catch (error) {
      this.completed.push(() => {
        this.recorded.delete(update.id);
        failing(error)();
      });
      return;
    }
    this.running += 1;
    this.updates += 1;
    this.events += 2;
    this.bytes += JSON.stringify(update.args).length;
    void (async () => handler.run(...update.args))().then((value) => (): void => update.settle(value), failing).then((complete) => {
      this.running -= 1;
      this.completed.push(complete);
    });
  }

  /** One attempt at an Update: refused at either of the server's limits, attached to a recorded one of its ID. */
  update(name: string, args: readonly unknown[], updateId: string = randomUUID()): Promise<unknown> {
    const known = this.recorded.get(updateId);
    if (known !== undefined) return known;
    if (this.unfinished.length >= serverPlaces) {
      this.refusals.push(name);
      return Promise.reject(new UpdateRefused(`limit on number of concurrent in-flight updates has been reached (${String(serverPlaces)})`));
    }
    if (this.updates + this.admitted.length >= serverUpdates) {
      this.refusals.push(name);
      return Promise.reject(new UpdateRefused("The limit on the total number of distinct updates in this workflow has been reached"));
    }
    this.unfinished.push(name);
    const outcome = new Promise<unknown>((resolve, reject) => {
      const freeing = <T>(answer: (given: T) => void) => (given: T): void => {
        this.unfinished.splice(this.unfinished.indexOf(name), 1);
        answer(given);
      };
      this.admitted.push({ id: updateId, name, args: JSON.parse(JSON.stringify(args)) as unknown[], settle: freeing(resolve), fail: freeing(reject) });
    });
    outcome.catch(() => undefined);
    this.recorded.set(updateId, outcome);
    return outcome;
  }

  /** An Update as an Activity submits it: a refused attempt is retried for as long as the runtime is open. */
  async retried(name: string, args: readonly unknown[], updateId: string = randomUUID()): Promise<unknown> {
    for (;;) {
      try {
        const answer = await this.update(name, args, updateId);
        if (this.loses(name)) throw new UpdateRefused(`the answer of ${name} was lost`);
        return answer;
      } catch (error) {
        if (!(error instanceof UpdateRefused) || !this.open) throw error;
        await pause(5);
      }
    }
  }

  query(name: string, args: readonly unknown[]): unknown {
    const handler = this.handlers.get(name);
    if (handler === undefined) throw new Error(`no ${name} handler`);
    return JSON.parse(JSON.stringify(handler.run(...args))) as unknown;
  }

  /** A Temporal client whose every call reaches this Workflow, retrying a refused Update as `@temporalio/client` does. */
  client(): Client {
    return {
      workflow: {
        executeUpdateWithStart: (update: Definition, options: Readonly<{ args: readonly unknown[]; updateId?: string }>) =>
          this.retried(update.name, options.args, options.updateId),
        getHandle: () => ({
          query: async (query: Definition, ...args: unknown[]) => this.query(query.name, args),
          describe: async () => ({ status: { name: this.failure === null ? "RUNNING" : "FAILED" } }),
        }),
      },
    } as unknown as Client;
  }

  handler(definition: Definition, run: Handler, validator: Handler | undefined): void {
    this.handlers.set(definition.name, { run, validator });
  }

  /** An Activity's three events and its bytes, recorded once it answers. */
  async activity(name: string, request: unknown): Promise<unknown> {
    const activity = this.activities[name];
    if (activity === undefined) throw new Error(`unexpected Activity ${name}`);
    const answer = JSON.stringify(await activity(request as never) ?? null);
    this.events += 6;
    this.bytes += JSON.stringify(request).length + answer.length;
    return JSON.parse(answer) as unknown;
  }

  condition(holds: () => boolean, timeoutMs: number): Promise<boolean> {
    if (holds()) return Promise.resolve(true);
    return new Promise((resolve) => this.conditions.add({ holds, until: Date.now() + timeoutMs, resolve }));
  }
}

let current: WorkflowRuntime | null = null;
const active = (): WorkflowRuntime => {
  if (current === null) throw new Error("no Workflow runs");
  return current;
};

// What `@temporalio/workflow` exports, as far as the ingress and `protocol.ts` use it.
export { ApplicationFailure };
export const defineUpdate = (name: string): Definition => ({ type: "update", name });
export const defineQuery = (name: string): Definition => ({ type: "query", name });
export const setHandler = (definition: Definition, run: Handler, options?: Readonly<{ validator?: Handler }>): void =>
  active().handler(definition, run, options?.validator);
export const condition = (holds: () => boolean, timeoutMs: number = Infinity): Promise<boolean> => active().condition(holds, timeoutMs);
export const sleep = async (ms: number): Promise<void> => {
  await active().condition(() => false, ms);
};
export const allHandlersFinished = (): boolean => active().running === 0;
export const continueAsNew = (args: unknown): never => {
  throw new ContinuedAsNew(args);
};
export const workflowInfo = () => ({
  runId: active().runId, workflowId: "ingress", historyLength: active().events, historySize: active().bytes,
  continueAsNewSuggested: active().suggested || active().updates >= suggestedUpdates || active().events >= suggestedEvents,
});
export const proxyActivities = (): Activities => new Proxy({}, {
  get: (_target, name: string) => (request: unknown) => active().activity(name, request),
});
