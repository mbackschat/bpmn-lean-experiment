/**
 * The host Worker: the Workflow bundle and the population's Activities on the engine's Task Queue, the Activities that wait
 * for the population ingress on a second one, the Scripts on a third, and each of the caller's effect handlers on a Task Queue
 * of its own (`handler-queue.ts`).
 */
import { fileURLToPath } from "node:url";

import { Client, Connection } from "@temporalio/client";
import {
  DefaultLogger,
  bundleWorkflowCode,
  type BundleOptions,
  type NativeConnection,
  type WorkflowBundleWithSourceMap,
} from "@temporalio/worker";

import { createEngineActivities, createScriptActivities, createWaitingActivities } from "./activities.js";
import { EngineWorker, openEngineWorker } from "./engine-worker.js";
import type { EffectRegistration } from "./handler-contract.js";
import { intakeQueue, roomQueue, scriptQueue, searchQueue, waitingQueue } from "./handler-queue.js";
import { handlerParts, type WorkerPart } from "./handler-worker.js";
import { createIntakeActivities, createIntakeLocalActivities, createRoomLocalActivities, questionPlaces } from "./intake-activities.js";
import { scriptProcessLimits, scriptProcesses, type ScriptProcesses } from "./script-processes.js";
import { openWorker } from "./sdk-worker.js";
import { openWorkers, type GroupedWorker, type OpenedWorker } from "./worker-group.js";

export { createHostActivities, type HostActivityOptions } from "./activities.js";
export type { EffectContext, EffectHandler, EffectRegistration, HandlerRequest } from "./handler-contract.js";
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
/** Part of the bundle and not of one Worker, so a replay writes the same marks as the Worker that wrote the history. */
export const workflowInterceptorModules: readonly string[] = [fileURLToPath(new URL("./change-mark.js", import.meta.url))];

let bundle: Promise<WorkflowBundleWithSourceMap> | undefined;

/**
 * The Workflow bundle, built once per Node process, a failed build included, so a replacement Worker and a replay
 * never run a different artifact than the Worker that wrote the history.
 */
export function loadWorkflowBundle(): Promise<WorkflowBundleWithSourceMap> {
  // Successful Webpack progress is noise; compilation errors stay visible.
  bundle ??= bundled(workflowsPath);
  return bundle;
}
const bundled = async (path: string): Promise<WorkflowBundleWithSourceMap> =>
  bindBuiltIns(await bundleWorkflowCode({ workflowsPath: path, workflowInterceptorModules: [...workflowInterceptorModules], logger: new DefaultLogger("ERROR"), webpackConfigHook: concatenateModules }));
let intakeBundle: Promise<WorkflowBundleWithSourceMap> | undefined;
/** PROBE: the Workflows of the intake alone, without the kernel (`intake-bundle.ts`). */
export function loadIntakeBundle(): Promise<WorkflowBundleWithSourceMap> {
  intakeBundle ??= bundled(fileURLToPath(new URL("./intake-bundle.js", import.meta.url)));
  return intakeBundle;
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
  /** The engine's Task Queue, at most `engineQueueBytes` long and none of those named after an engine's (`handler-queue.ts`). */
  readonly taskQueue: string;
  /**
   * The handlers this process serves, each protocol and operation at most once. An effect whose handler no process serves
   * waits until one does; a process that serves other handlers never takes it (docs/TEMPORAL-PROCESS-LIFECYCLE-SPEC.md,
   * "Effects and incidents", says what that holds back).
   */
  readonly effects: readonly EffectRegistration[];
  /**
   * The Activity places of one handler in this process, 100 without it (`handler-worker.ts`). Each handler has its own, so
   * one that hangs takes none of another's, nor of the population's Activities. An abandoned attempt frees its place
   * while its code may still run (`EffectHandler`), so this does not bound the calls under way.
   */
  readonly callsPerHandler?: number;
  /**
   * The bound on one Script's evaluation, after which it is the effect's technical failure: a whole number of milliseconds of at most
   * 55,000, since the time of a Script's Activity (`scriptActivityOptions`) could not hold a longer one.
   */
  readonly scriptTimeoutMs: number;
  readonly identity?: string;
}

/**
 * The places of the Activities that wait for the population ingress, few so that a crowd of them queues at Temporal instead
 * of at the ingress. Temporal holds ten unfinished Updates of one execution and refuses the next; the SDK repeats a refused
 * one with growing pauses for about ten seconds and then fails the attempt. With 100 places, crowds of 150 and of 500
 * instances that started at once made 1,327 attempts fail (hosted run 52219042723, 2026-12-28).
 *
 * Two kinds wait here for the ingress's fan-outs: as many Timer firings as commands may wait for their answers
 * (`populationCapacity.commandsWaiting`), and the registration of the one chain being reached, which asks for its verdict.
 * One place more turns over whatever the fan-out does. With as many commands of clients waiting beside them all, these are
 * the ten. A process serves one population, the one its engine queue names, so the places are the population's; from the
 * second process on, more callers than ten may meet, and a refused one mostly finds a place at its next attempt.
 */
export const waitingPlaces = 6;

/** What a Worker keeps open to ask for Scripts, as for the calls of a handler (`handler-worker.ts`): the server counts such requests (`docs/ARCHITECTURE.md`). */
const scriptPolls = 2;

/**
 * How the engine's Worker asks for Workflow Tasks: eight polls on the queue all engine Workers share and eight on its own, which
 * brings it the instances it holds in memory. Without a setting the SDK's core 1.27.0 makes that one and four.
 *
 * One is too few. Until its next Workflow Task, an instance whose Worker was replaced is reached through the shared queue, its
 * Queries and its first command alike. Temporal Server 1.31.2 cuts that queue into four partitions, and what reaches one without a
 * free poll is handed to the first partition, at most ten times a second from each (`matching.numTaskqueueReadPartitions`,
 * `matching.forwarderMaxRatePerSecond`, `service/matching/pri_matcher.go`). 300 such instances, asked one after the other, took 15.2
 * and 16.0 s without a setting, 16.3 s with four polls and 3.2 s with eight (hosted measurement, 2026-12-29).
 *
 * Eight, because each partition but the first lends one waiting poll to the first, so that only a second one stays where the work
 * arrives. The price: beside eight such questions at a time a command took 25 ms in the median, not 10. A number also switches off the
 * scaling that a server may ask for (`poller_autoscaling_auto_enroll`), which 1.31.2 does not.
 *
 * A place for Workflow Tasks is held by each waiting poll and by each instance that waits to be rebuilt (`rebuild-gate.ts`). With the
 * SDK's 40, forty of these kept the last of sixty new instances waiting for 7.3 and 11.8 s, with 100 for 0.8 and 1.2 s, and 200 gave
 * no more (hosted run 53016230607, 2026-12-31). The price is memory: with each Task the core holds one page of its Run's history
 * (1.27.0, `history_update.rs`), which is the whole one where that has few and large Events (`docs/ARCHITECTURE.md`, The memory of an engine Worker).
 */
export const workflowPolls = { maxConcurrentWorkflowTaskPolls: 16, nonStickyToStickyPollRatio: 0.5, maxConcurrentWorkflowTaskExecutions: Number(process.env["INTAKE_PLACES"] ?? 100) } as const;

/** PROBE. Searches that wait for a place to ask from wait in a queue of searches alone, here or at Temporal. A room asks as soon as its Activity has a place. */
export const intakePlaces = { searches: 200, rooms: questionPlaces } as const;

export interface WorkerParts {
  /** The engine's own Worker, which also runs the Workflows. */
  readonly engine: WorkerPart & typeof workflowPolls;
  /** The Activities that wait for the population ingress (`WaitingActivity`). */
  readonly waiting: WorkerPart;
  /** The Scripts, which wait at Temporal for a process of this Worker or of another. */
  readonly scripts: WorkerPart;
  readonly handlers: readonly WorkerPart[];
}

/** The engine's own Worker, that of its waiting Activities, that of its Scripts and one per handler, as `options` ask for them; throws when no process can serve them together. */
export function workerParts(options: Omit<HostWorkerOptions, "connection">): WorkerParts {
  const handlers = handlerParts(options.taskQueue, options.effects, options.callsPerHandler);
  return {
    engine: { taskQueue: options.taskQueue, activities: { ...createEngineActivities(), ...createIntakeLocalActivities() }, ...workflowPolls },
    waiting: {
      taskQueue: waitingQueue(options.taskQueue),
      activities: createWaitingActivities(),
      maxConcurrentActivityTaskExecutions: waitingPlaces,
      maxConcurrentActivityTaskPolls: waitingPlaces,
    },
    scripts: {
      taskQueue: scriptQueue(options.taskQueue),
      activities: createScriptActivities({ scriptTimeoutMs: options.scriptTimeoutMs }),
      maxConcurrentActivityTaskExecutions: scriptProcessLimits.places,
      maxConcurrentActivityTaskPolls: scriptPolls,
    },
    handlers,
  };
}

/** The Workers of one process as one: they open, start, stop and fail together (`worker-group.ts`). */
export type HostWorker = GroupedWorker;

/**
 * Opens the Scripts' Worker once a process for them stood ready. One that can start none would take Scripts again and
 * again, keep them from the Workers that could evaluate them, and evaluate none, so such a process of Workers serves nothing.
 */
export async function openScriptWorker(processes: Pick<ScriptProcesses, "begin">, open: () => Promise<OpenedWorker>): Promise<OpenedWorker> {
  await processes.begin();
  return open();
}

/**
 * The process's Workers over `options.connection`, none of which polls before `run`. A handler list no process can serve is
 * refused before any of them exists, and when one cannot be created, or no process for Scripts can be started, the others are
 * ended before this fails.
 */
export async function createHostWorker(options: HostWorkerOptions): Promise<HostWorker> {
  const { engine, waiting, scripts, handlers } = workerParts(options);
  const shared = {
    connection: options.connection,
    ...(options.namespace === undefined ? {} : { namespace: options.namespace }),
    ...(options.identity === undefined ? {} : { identity: options.identity }),
  };
  const workflowBundle = await loadWorkflowBundle();
  // PROBE: a process may serve the instances alone or the parts, keys and commands alone; the searches ask over a connection without repeats of its own.
  const role = process.env["INTAKE_ROLE"] ?? "all";
  const quick = process.env["INTAKE_CURE"] === "1" && role !== "instances"
    ? new Client({ connection: await Connection.connect({ address: process.env["BPMN_TEMPORAL_ADDRESS"] ?? "", interceptors: [] }), ...(options.namespace === undefined ? {} : { namespace: options.namespace }) }) : undefined;
  const ownBundle = role === "instances" || process.env["INTAKE_BUNDLE"] === "whole" ? workflowBundle : await loadIntakeBundle();
  const intake = [
    // With the gate of the instances: a Worker holds hundreds of parts, which all have to be rebuilt when it dies.
    () => openEngineWorker({ ...shared, taskQueue: intakeQueue(options.taskQueue), workflowBundle: ownBundle, activities: { ...createIntakeActivities(quick), ...createRoomLocalActivities() }, ...workflowPolls }),
    // A search that waits costs no more than its place here; what it may ask at once `Places` says.
    ...quick === undefined ? [] : [() => openWorker({ ...shared, taskQueue: searchQueue(options.taskQueue), activities: createIntakeActivities(quick), maxConcurrentActivityTaskExecutions: intakePlaces.searches, maxConcurrentActivityTaskPolls: 16 })],
    () => openWorker({ ...shared, taskQueue: roomQueue(intakeQueue(options.taskQueue)), activities: createIntakeActivities(quick), maxConcurrentActivityTaskExecutions: intakePlaces.rooms, maxConcurrentActivityTaskPolls: 4 }),
  ];
  return openWorkers(role === "parts" ? intake : [
    () => openEngineWorker({ ...shared, ...engine, workflowBundle }),
    () => openWorker({ ...shared, ...waiting }),
    ...role === "instances" ? [] : intake,
    () => openScriptWorker(scriptProcesses, () => openWorker({ ...shared, ...scripts })),
    ...handlers.map((part) => () => openWorker({ ...shared, ...part })),
  ]);
}

/** Replays one captured history of a closed Run against this package's bundle and admission; a nondeterminism error rejects. */
export async function replayHistory(history: unknown, workflowId?: string): Promise<void> {
  await EngineWorker.runReplayHistory({ workflowBundle: await loadWorkflowBundle() }, history, workflowId);
}
