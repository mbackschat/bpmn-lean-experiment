/**
 * The host Worker: the Workflow bundle, the population's Activities and the Script handler on the engine's Task Queue, and
 * each of the caller's effect handlers on a Task Queue of its own (`handler-queue.ts`).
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

import { createEffectActivities, createHostActivities, type EffectRegistration } from "./activities.js";
import { engineQueueRefusal, handlerKeysRefusal, handlerQueue } from "./handler-queue.js";
import { workerGroup, type GroupedWorker } from "./worker-group.js";

export { createHostActivities, type EffectContext, type EffectHandler, type EffectRegistration, type HandlerRequest, type HostActivityOptions } from "./activities.js";
export type { ScriptRequest } from "./host-machine.js";
export { EffectResultKind, type Binding, type EffectResult } from "./port.js";
export {
  ConfiguredResultKind,
  configuredEffectHandlers,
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
  /** The engine's Task Queue, at most `engineQueueBytes` long and no handler's own. */
  readonly taskQueue: string;
  /**
   * The handlers this process serves, each protocol and operation at most once. An effect whose handler no process serves
   * waits until one does; a process that serves other handlers never takes it.
   */
  readonly effects: readonly EffectRegistration[];
  /**
   * The calls of one handler this process has under way at once, `defaultCallsPerHandler` without it. Each handler has
   * its own places, so one that hangs takes none of another's, nor of the population's Activities.
   */
  readonly callsPerHandler?: number;
  /**
   * The bound on one Script's evaluation, after which it is the effect's technical failure. A Script of a chain whose
   * Activities have less time (`HostConfig.effectStartToCloseMs`) ends within that instead.
   */
  readonly scriptTimeoutMs: number;
  readonly identity?: string;
}

/** The SDK's own default for all Activities of a Worker (1.27.0). */
const defaultCallsPerHandler = 100;
/** What a handler's Worker keeps open to ask for work, instead of the SDK's 10, since a process has one such Worker per handler. */
const pollersPerHandler = 2;

/** What one of the process's Workers serves; the engine's own also runs the Workflows. */
export interface WorkerPart {
  readonly taskQueue: string;
  readonly activities: object;
  readonly maxConcurrentActivityTaskExecutions?: number;
  readonly maxConcurrentActivityTaskPolls?: number;
}

/** The engine's own Worker and one per handler, as `options` ask for them; throws when no process can serve them together. */
export function workerParts(options: Omit<HostWorkerOptions, "connection">): { readonly engine: WorkerPart; readonly handlers: readonly WorkerPart[] } {
  const calls = options.callsPerHandler ?? defaultCallsPerHandler;
  const refusal = engineQueueRefusal(options.taskQueue) ?? handlerKeysRefusal(options.effects) ??
    (Number.isSafeInteger(calls) && calls > 0 ? null : "callsPerHandler must be a positive integer");
  if (refusal !== null) throw new TypeError(refusal);
  const byQueue = new Map(options.effects.map((effect) => [handlerQueue(options.taskQueue, effect), effect.handler]));
  return {
    engine: { taskQueue: options.taskQueue, activities: createHostActivities({
      scriptTimeoutMs: options.scriptTimeoutMs,
      effects: async (request, context) => {
        const handler = byQueue.get(handlerQueue(options.taskQueue, request));
        if (handler === undefined) throw new Error(`no effect handler is registered for ${request.protocol}/${request.operation}`);
        return handler(request, context);
      },
    }) },
    handlers: [...byQueue].map(([taskQueue, handler]) => ({
      taskQueue,
      activities: createEffectActivities(handler),
      maxConcurrentActivityTaskExecutions: calls,
      maxConcurrentActivityTaskPolls: Math.min(pollersPerHandler, calls),
    })),
  };
}

/** The Workers of one process as one: they start, stop and fail together (`workerGroup`). */
export type HostWorker = GroupedWorker;

/**
 * The process's Workers over `options.connection`, none of which polls before `run`. A handler list no process can serve is
 * refused before any of them exists.
 */
export async function createHostWorker(options: HostWorkerOptions): Promise<HostWorker> {
  const { engine, handlers } = workerParts(options);
  const shared = {
    connection: options.connection,
    ...(options.namespace === undefined ? {} : { namespace: options.namespace }),
    ...(options.identity === undefined ? {} : { identity: options.identity }),
  };
  const workflowBundle = await loadWorkflowBundle();
  return workerGroup(await Promise.all([
    Worker.create({ ...shared, ...engine, workflowBundle }),
    ...handlers.map((handler) => Worker.create({ ...shared, ...handler })),
  ]));
}

/** Replays one captured history against this package's bundle; a nondeterminism error rejects. */
export async function replayHistory(history: unknown, workflowId?: string): Promise<void> {
  await Worker.runReplayHistory({ workflowBundle: await loadWorkflowBundle() }, history, workflowId);
}
