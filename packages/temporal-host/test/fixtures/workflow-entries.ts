/**
 * How often a replay enters a Workflow's code. The SDK gives each entry 5 s, with all the microtasks it leaves (`@temporalio/worker`
 * 1.27.0, `src/workflow/reusable-vm.ts`, `callIntoVmScript`), so what stands in one entry shares that time. No test can wait for
 * it without depending on the speed of its machine, but each can count the entries.
 */
import { Script } from "node:vm";

const { EngineWorker } = await import(new URL("../../dist/engine-worker.js", import.meta.url).href) as typeof import("../../src/engine-worker.ts");
const { loadWorkflowBundle } = await import(new URL("../../dist/worker.js", import.meta.url).href) as typeof import("../../src/worker.ts");

/** The Workflow's code as the SDK enters it, and what the Workflow has given the SDK's log so far. */
interface Entered {
  readonly __temporal_args?: readonly [holder: unknown, name: string, args: readonly unknown[]];
  readonly __TEMPORAL_ACTIVATOR__?: { readonly sinkCalls: readonly { readonly ifaceName: string; readonly args: readonly unknown[] }[] };
}

/** One activation: how many Activities it resolves, and by entry that woke somebody the elements whose steps were held in it. */
export interface Activated {
  readonly resolved: number;
  readonly woken: readonly (readonly string[])[];
}

/** Replays `history` in this thread and tells of each activation of it that is no Query. */
export async function activationsOf(history: unknown, workflowId: string): Promise<readonly Activated[]> {
  const activations: { resolved: number; woken: string[][] }[] = [];
  const workflowBundle = await loadWorkflowBundle();
  const entering = Script.prototype.runInContext;
  Script.prototype.runInContext = function (this: Script, context, options) {
    const { __temporal_args: called, __TEMPORAL_ACTIVATOR__: activator } = context as Entered;
    const before = activator?.sinkCalls.length ?? 0;
    const answer: unknown = entering.call(this, context, options);
    if (called === undefined) return answer;
    const [, name, [first]] = called;
    if (name === "activate") {
      const { jobs } = first as { readonly jobs: readonly { readonly resolveActivity?: unknown }[] };
      activations.push({ resolved: jobs.filter(({ resolveActivity }) => resolveActivity != null).length, woken: [] });
    }
    if (name === "tryUnblockConditions" && answer !== 0) {
      // Copied out of the Workflow's own realm, whose arrays no strict comparison takes for this one's.
      activations.at(-1)!.woken.push([...activator?.sinkCalls ?? []].slice(before).flatMap(({ args }) => {
        const about = args[1] as { readonly element?: unknown } | undefined;
        return typeof about?.element === "string" ? [about.element] : [];
      }));
    }
    return answer;
  };
  try {
    await EngineWorker.runReplayHistory({ workflowBundle }, history, workflowId);
  } finally {
    Script.prototype.runInContext = entering;
  }
  return activations;
}
