/**
 * The part of the Temporal Workflow runtime the population ingress uses, in process, with the one server rule its
 * progress depends on: a Workflow execution holds at most ten unfinished Updates, admitted ones included, and refuses the
 * next until one completes (`limit on number of concurrent in-flight updates`, Temporal Server 1.31.2,
 * `service/history/workflow/update/registry.go`). Importing this module makes every later import of
 * `@temporalio/workflow` in the process resolve to it, so the compiled ingress runs unchanged; it models no history,
 * replay or persistence, which the hosted witnesses cover.
 *
 * One tick stands for one Workflow Task: it hands every admitted Update to its handler, runs the Workflow until nothing
 * more can proceed, and only then completes the finished Updates at the server, which frees their places.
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

type Handler = (...args: unknown[]) => unknown;
type Definition = Readonly<{ type: "update" | "query"; name: string }>;
type Activities = Readonly<Record<string, (request: never) => Promise<unknown>>>;
type Update = Readonly<{ name: string; args: readonly unknown[]; settle: (value: unknown) => void; fail: (error: Error) => void }>;

/** The server's refusal of an eleventh unfinished Update; its callers retry it as transport. */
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
  /** Set by a test to make the Run continue as new, as the server's suggestion does; a new Run clears it. */
  suggested = false;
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
      for (const update of batch) this.handle(update);
      await drained();
      for (let progressed = true; progressed;) {
        progressed = false;
        for (const waiting of [...this.conditions]) {
          const holds = waiting.holds();
          if (!holds && Date.now() < waiting.until) continue;
          this.conditions.delete(waiting);
          waiting.resolve(holds);
          progressed = true;
          await drained();
        }
      }
      const completed = this.completed;
      this.completed = [];
      for (const complete of completed) complete();
      await pause(1);
    }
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
      this.completed.push(failing(error));
      return;
    }
    this.running += 1;
    void (async () => handler.run(...update.args))().then((value) => (): void => update.settle(value), failing).then((complete) => {
      this.running -= 1;
      this.completed.push(complete);
    });
  }

  /** One attempt at an Update: refused while the server holds ten unfinished, attached to a recorded one of its ID. */
  update(name: string, args: readonly unknown[], updateId: string = randomUUID()): Promise<unknown> {
    const known = this.recorded.get(updateId);
    if (known !== undefined) return known;
    if (this.unfinished.length >= serverPlaces) {
      this.refusals.push(name);
      return Promise.reject(new UpdateRefused(`limit on number of concurrent in-flight updates has been reached (${String(serverPlaces)})`));
    }
    this.unfinished.push(name);
    const outcome = new Promise<unknown>((resolve, reject) => {
      const freeing = <T>(answer: (given: T) => void) => (given: T): void => {
        this.unfinished.splice(this.unfinished.indexOf(name), 1);
        answer(given);
      };
      this.admitted.push({ name, args: JSON.parse(JSON.stringify(args)) as unknown[], settle: freeing(resolve), fail: freeing(reject) });
    });
    outcome.catch(() => undefined);
    this.recorded.set(updateId, outcome);
    return outcome;
  }

  /** An Update as an Activity submits it: a refused attempt is retried for as long as the runtime is open. */
  async retried(name: string, args: readonly unknown[], updateId: string = randomUUID()): Promise<unknown> {
    for (;;) {
      try {
        return await this.update(name, args, updateId);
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
        getHandle: () => ({ query: async (query: Definition, ...args: unknown[]) => this.query(query.name, args) }),
      },
    } as unknown as Client;
  }

  handler(definition: Definition, run: Handler, validator: Handler | undefined): void {
    this.handlers.set(definition.name, { run, validator });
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
  runId: active().runId, workflowId: "ingress", continueAsNewSuggested: active().suggested, historyLength: 0, historySize: 0,
});
export const proxyActivities = (): Activities => new Proxy({}, {
  get: (_target, name: string) => async (request: unknown) => {
    const activity = active().activities[name];
    if (activity === undefined) throw new Error(`unexpected Activity ${name}`);
    return JSON.parse(JSON.stringify(await activity(request as never) ?? null)) as unknown;
  },
});
