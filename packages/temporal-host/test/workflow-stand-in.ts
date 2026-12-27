/**
 * Runs the compiled handlers and main loop of `workflow-host.ts` without a Temporal server. Loaded before that module, it
 * puts itself in the place of `@temporalio/workflow` there: every export is the SDK's own, but the functions that need a
 * Workflow context, which act on the one `HeldRun` a test drives. What a test sends between two calls of `settle` is one
 * activation, as the SDK runs it (1.27.0, `worker-interface.js`, `activate`, `tryUnblockConditions`): each job, an answer
 * or an Update's handler up to its first `await`, runs at once, the conditions are evaluated after each job, and whatever
 * they wake runs only after the last job, so a waiter may wake to a condition that a later job made false again. An
 * Activity stays unanswered until the test answers it, and a retry, which the Workflow never sees, is one that stays
 * unanswered longer. A function not replaced here fails outside a Workflow context, so a test that needs one says so. It proves nothing about Temporal's own scheduling, which the
 * hosted tests (`*.temporal-test.ts`) witness.
 */
import { registerHooks } from "node:module";

import type { ProcessResult, RunProcessArgs } from "../src/protocol.ts";

export * from "@temporalio/workflow";

const replacedIn = /\/packages\/temporal-host\/dist\/workflow-host\.js$/u;
registerHooks({
  resolve: (specifier, context, nextResolve) => specifier === "@temporalio/workflow" && replacedIn.test(context.parentURL ?? "")
    ? { url: import.meta.url, format: "module-typescript", shortCircuit: true } : nextResolve(specifier, context),
});

/** An Activity the Workflow scheduled and nobody answered yet. */
export interface OpenActivity {
  readonly name: string;
  readonly request: unknown;
  readonly answer: (result: unknown) => void;
  readonly fail: (error: Error) => void;
}

type Handler = (...args: unknown[]) => unknown;
interface HeldRun {
  readonly handlers: Map<string, Readonly<{ handler: Handler; validator: Handler | undefined }>>;
  readonly activities: OpenActivity[];
  readonly info: { readonly workflowId: string; readonly runId: string; historyLength: number; historySize: number; continueAsNewSuggested: boolean };
  readonly conditions: Readonly<{ holds: () => boolean; resolve: () => void }>[];
  /** The Update handlers that have not finished. */
  running: number;
}
let held: HeldRun | null = null;
const current = (): HeldRun => {
  if (held === null) throw new Error("no Run is held");
  return held;
};

/** Wakes every waiter whose condition holds now, and says whether there was one; none runs before the caller yields. */
function unblock({ conditions }: HeldRun): boolean {
  const met = conditions.filter(({ holds }) => holds());
  for (const waiting of met) {
    conditions.splice(conditions.indexOf(waiting), 1);
    waiting.resolve();
  }
  return met.length > 0;
}

/** The argument a Run continued as new with, thrown as the SDK throws its own. */
export class Continued extends Error {
  readonly next: RunProcessArgs;
  constructor(next: RunProcessArgs) {
    super("continued as new");
    this.next = next;
  }
}

export const workflowInfo = () => current().info;
export const setHandler = (definition: { readonly name: string }, handler: Handler, options?: { readonly validator?: Handler }): void => {
  current().handlers.set(definition.name, { handler, validator: options?.validator });
};
export const condition = (holds: () => boolean): Promise<void> =>
  holds() ? Promise.resolve() : new Promise((resolve) => { current().conditions.push({ holds, resolve }); });
export const allHandlersFinished = (): boolean => current().running === 0;
export const scheduleActivity = (name: string, [request]: readonly unknown[]): Promise<unknown> => new Promise((resolve, reject) => {
  const run = current();
  const { activities } = run;
  const close = (settled: () => void): void => {
    activities.splice(activities.indexOf(open), 1);
    settled();
    unblock(run);
  };
  const open: OpenActivity = { name, request, answer: (result) => close(() => resolve(result)), fail: (error) => close(() => reject(error)) };
  activities.push(open);
});
export const continueAsNew = async (next: RunProcessArgs): Promise<never> => { throw new Continued(next); };

/** One Run of the chain `workflowId`: its open Activities, its Updates and Queries, and how it ended. */
export function holdRun(workflowId: string, run: () => Promise<ProcessResult>) {
  const state: HeldRun = { handlers: new Map(), activities: [], conditions: [], running: 0,
    info: { workflowId, runId: "run", historyLength: 1, historySize: 1_000, continueAsNewSuggested: false } };
  held = state;
  let ended: ProcessResult | Error | null = null;
  run().then((result) => { ended = result; }, (error: unknown) => { ended = error as Error; });
  /** Ends the activation: runs the Workflow until nothing it can do is left. */
  const settle = async (): Promise<void> => {
    do await new Promise((resolve) => setImmediate(resolve)); while (unblock(state));
  };
  return {
    activities: state.activities as readonly OpenActivity[],
    info: state.info,
    settle,
    ended: () => ended,
    query: (name: string, ...args: unknown[]) => state.handlers.get(name)!.handler(...args),
    /** Sends an Update, its validator first; `answered` holds its answer once its handler finished. */
    update: (name: string, ...args: unknown[]): { answered: unknown } => {
      const { handler, validator } = state.handlers.get(name)!;
      validator?.(...args);
      const sent: { answered: unknown } = { answered: null };
      state.running += 1;
      void Promise.resolve(handler(...args)).then((result) => { sent.answered = result; }, (error: unknown) => { sent.answered = error; })
        .finally(() => { state.running -= 1; });
      unblock(state);
      return sent;
    },
  };
}
