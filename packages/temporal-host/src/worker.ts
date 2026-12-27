/**
 * The host Worker: the Workflow bundle, the caller's effect handler and the Script handler, on one task queue.
 */
import { fileURLToPath } from "node:url";

import {
  DefaultLogger,
  Worker,
  bundleWorkflowCode,
  type BundleOptions,
  type NativeConnection,
  type WorkflowBundleWithSourceMap,
} from "@temporalio/worker";

import { createHostActivities, type EffectHandler } from "./activities.js";

export { createHostActivities, type EffectContext, type EffectHandler, type HandlerRequest, type HostActivityOptions } from "./activities.js";
export type { ScriptRequest } from "./host-machine.js";
export { EffectResultKind, type Binding, type EffectResult } from "./port.js";
export {
  ConfiguredResultKind,
  configuredEffectHandler,
  decodeConfiguredEffects,
  parseConfiguredEffects,
  type ConfiguredEffect,
  type ConfiguredResult,
} from "./configured-effects.js";

const workflowsPath = fileURLToPath(new URL("./workflows.js", import.meta.url));

let bundle: Promise<WorkflowBundleWithSourceMap> | undefined;

/**
 * The Workflow bundle, built once per Node process, a failed build included, so a replacement Worker and a replay
 * never run a different artifact than the Worker that wrote the history.
 */
export function loadWorkflowBundle(): Promise<WorkflowBundleWithSourceMap> {
  // Successful Webpack progress is noise; compilation errors stay visible.
  bundle ??= bundleWorkflowCode({ workflowsPath, logger: new DefaultLogger("ERROR"), webpackConfigHook: concatenateModules })
    .then(bindBuiltIns);
  return bundle;
}

/** The Webpack configuration the SDK bundles with, as its bundler hook takes it (the host does not depend on Webpack). */
type WebpackConfiguration = Parameters<NonNullable<BundleOptions["webpackConfigHook"]>>[0];

/**
 * The SDK's Webpack configuration with its modules hoisted into one scope. The SDK bundles in development mode, where
 * each module's exports are getters, so every call between kernel modules ran one: hoisted, the first Workflow task of
 * `automatic-loop-tail-at-closure-bound` took about 13% less CPU time in the sandbox (2026-11-30, four interleaved rounds
 * of a local replay). Only the module layout changes, never the code that runs. The one bundler option the owner
 * admitted past TD-007's no-option direction (2026-11-30).
 */
export function concatenateModules(config: WebpackConfiguration): WebpackConfiguration {
  return { ...config, optimization: { ...config.optimization, concatenateModules: true } };
}

/**
 * The built-ins `bindBuiltIns` binds, as the parameter list it writes into the bundle's source. The SDK runs the bundle
 * in a `node:vm` context whose global Node contextifies with property interceptors, so every free read of a global
 * calls into Node: about 115 ns against 1.5 ns outside the sandbox (Node 26.10.0, 2026-11-29), and the kernel reads
 * `Math`, `BigInt`, `Number`, `Set` and their peers millions of times in one long closure, which made its step 2.3
 * times as costly in the sandbox as in the memory host. Only built-ins the SDK never replaces belong here: it swaps
 * `Date`, the timers, `WeakRef` and `FinalizationRegistry` per Workflow, and a bound copy would keep the original.
 */
export const boundBuiltIns = "Array, BigInt, Error, JSON, Map, Math, Number, Object, Reflect, Set, String, Symbol, TypeError";

/**
 * `built` with its code wrapped in a function whose parameters are `boundBuiltIns`, called once with them, so the code
 * reads each as a closure variable. The SDK's version annotation, which the Worker requires on the first line, its global
 * declaration on the second and the trailing source map stay outside; the source map then misplaces only columns of the
 * bundle's third line, Webpack's bootstrap. Any other shape is refused rather than run unbound.
 */
export function bindBuiltIns(built: WorkflowBundleWithSourceMap): WorkflowBundleWithSourceMap {
  const head = /^\/\* @temporalio\/workflow-bundle [^\n]* \*\/\nvar __TEMPORAL__;\n/.exec(built.code)?.[0];
  const sourceMap = built.code.lastIndexOf("\n//# sourceMappingURL=");
  if (head === undefined || sourceMap < head.length) throw new Error("unexpected Workflow bundle shape");
  const body = built.code.slice(head.length, sourceMap);
  return { ...built, code: `${head}(function (${boundBuiltIns}) {${body}\n})(${boundBuiltIns});${built.code.slice(sourceMap)}` };
}

export interface HostWorkerOptions {
  readonly connection: NativeConnection;
  readonly namespace?: string;
  readonly taskQueue: string;
  readonly effects: EffectHandler;
  /**
   * The bound on one Script's evaluation, after which it is the effect's technical failure. A Script of a chain whose
   * Activities have less time (`HostConfig.effectStartToCloseMs`) ends within that instead.
   */
  readonly scriptTimeoutMs: number;
  readonly identity?: string;
}

export async function createHostWorker(options: HostWorkerOptions): Promise<Worker> {
  return Worker.create({
    connection: options.connection,
    ...(options.namespace === undefined ? {} : { namespace: options.namespace }),
    ...(options.identity === undefined ? {} : { identity: options.identity }),
    taskQueue: options.taskQueue,
    workflowBundle: await loadWorkflowBundle(),
    activities: createHostActivities({ effects: options.effects, scriptTimeoutMs: options.scriptTimeoutMs }),
  });
}

/** Replays one captured history against this package's bundle; a nondeterminism error rejects. */
export async function replayHistory(history: unknown, workflowId?: string): Promise<void> {
  await Worker.runReplayHistory({ workflowBundle: await loadWorkflowBundle() }, history, workflowId);
}
