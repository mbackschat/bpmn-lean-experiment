/**
 * The population ingress Workflow, the deployment Workflow, the registry shard Workflow and the key shard Workflow
 * ([population ingress](../../../docs/kernel/ARCHITECTURE-SPEC.md#population-ingress)).
 *
 * The ingress takes deployments, chain registrations, population commands and emitted hand-offs as Updates and runs the
 * driver of `population.ts` from its main loop, one action at a time, each through one Activity. Its handlers change
 * only ingress state and never wait on a chain or on the main loop, except a command's handler, which waits for its own
 * answer, and the question of a chain being reached after the registration its answer brings (`registrationVerdict`); the
 * main loop waits for a chain's population handler or wake handler, which wait for neither, so the wait graph is acyclic. An Update also waits for a place, since Temporal refuses an
 * execution's eleventh unfinished one until another finishes: so at most `populationCapacity.commandsWaiting` command
 * handlers wait, every further one answers `pending` in the Workflow Task that queued its command, and the other places
 * are held, but for that one question, only by Updates that end without the main loop. A chain's registration waits on its
 * registry shard's opening and Update, which wait on nothing, on the chain's registration before it (`registration-order.ts`), and
 * near the population's count on the registrations already at their shards. A deployment's
 * registration reads its request's record from its shard and has its program judged by the Worker (`judgeProgram`), at most
 * two at once and beside everything else. Then it is serialized with every other: it reads that record again and
 * the key and name records it registers over from the key shards, takes the next ordinal, starts the deployment's Workflow, only then becomes
 * visible to commands, writes the records it changed to the key shards, and records its answer in the shard. A command's
 * read of a key record is serialized with the deployments, so it never sees one written midway.
 *
 * An emit the ingress cannot hold is deferred, not refused: its reference waits in this Run's memory, in arrival order,
 * and the Run accepts it as soon as a settled item or a shrunk registration leaves room; its chain, which already has its
 * answer, learns of it when the emit settles. The waiting references are never carried, since nothing bounds how many
 * chains defer: a Run certain to continue as new first hands them back, one `emitWake` per chain through `wakePopulationEmit`
 * naming its emits, and ends without those that do not take it. The capacity wait itself is never a retry and holds no Update: a
 * deferred emit waits at the ingress, or in its chain until the hand-back's wake or the chain's own Timer.
 *
 * Every refusal of a command is its validator's: Temporal keeps the outcome of an accepted Update under its ID for the
 * Run, a refusal included, so one the handler gave would answer every repeat though the room came back, while of an
 * Update the validator refused it keeps nothing. Validator and handler run in one job over one state, and a replay runs
 * no validator, so the handler takes the same judgement and a refusal there marks a broken invariant.
 *
 * A Run that is ending takes no Update: another one could keep it from ever ending. A chain's Activity and a caller's
 * client make a refused one again (`nextRunCode`) and reach the next Run.
 *
 * A command's first answer is written into a Workflow of the command's own before it settles, and looked for there before
 * a command begins (`population-record.ts`); the main loop waits for either Activity, and neither waits on anything.
 *
 * An Activity that fails for good, since the service refuses its request as invalid or an operator failed it, never ends the
 * ingress, for nothing would begin another. The ingress stands: it takes nothing, as a Run that is ending, tells a caller
 * why (`actionFailedCode`) and releases the command handlers that wait. What it took keeps its place and is done once. It
 * makes the same call again through options by which Temporal repeats that failure too (`unending`). That call
 * stays pending, and Temporal records no attempt of a pending Activity, so the history does not grow by the ingress's
 * standing, however long. Nor does it by the Updates refused meanwhile, but for one whose Workflow Task is under way as the
 * server stores the beginning or the end of an attempt: that Task's three Events are then kept, so six for an attempt at
 * most, which come a minute apart (server 1.31.2, `mutable_state_impl.go`, `closeTransactionHandleSpeculativeWorkflowTask`).
 * A rollover that is due waits as long, since the main loop or a handler does; the call's success ends the wait, or an
 * operator who fails the pending call and so lets the main loop look at the rollover before it calls again.
 * That mark is the Run's own: the next Run makes the call at once and finds out itself. A state the ingress cannot carry,
 * which is a defect of ours, an operator who ends or cancels it, and the server, at the limits of an execution's history,
 * still end it. A request beyond the server's `limit.blobSize.error` does not: the SDK fails the Workflow Task instead, again
 * and again (1.27.0, `sdk-core/crates/sdk-core/src/worker/workflow/mod.rs`, `make_payloads_too_large_failure`), so the
 * ingress would answer nobody. What it sends stays below about 1 MiB (`scanPageBytes`), which that limit must allow.
 *
 * It stands as well while a shard is lost that it opened (`shardLostCode`, `population-shards.ts`), and then one Activity,
 * repeated in the same way, looks for the shard; once it is back only the step at the shard is made again. A shard a scan or
 * a registration met is waited for within that work, so the rollover waits as well; of one that only a refused deployment
 * met the next Run knows nothing until it meets the shard.
 *
 * An instance that runs and does not answer fails no Activity for good, so Temporal asks it again without end. A command
 * whose first scan meets one is refused after a time, since it reached nobody (`population-silent.ts`); elsewhere the
 * ingress waits, and `populationResult` tells since when, so that a caller learns that the population stands.
 *
 * When its history suggests Continue-As-New the ingress releases every waiting command handler with `pending`, waits
 * for the handlers to finish and carries its state, the item in flight included: it may continue between two receivers
 * of one fan-out. The caller of a `pending` command reads the answer from `populationResult`, which finds it as long as
 * the Run that settled it lasts, whatever the ledger yields; the Run carries such an answer into the next, and one that
 * has no room for it ends only once it was readable for `populationCapacity.answerUnreadMs`, standing still that long.
 * Its argument stays within the continuation bound: a deployment, registration or command that would carry it past is
 * refused with `host.capacity.continuation`, an emit is deferred, the ledger yields its oldest answers first, and an item
 * in flight beyond the bound defers the rollover until enough of its receivers were reached (`population-fence.ts`).
 *
 * The deployment Workflow holds one registered deployment's program and registered summary, never steps, and answers
 * Queries over them. A registry shard holds its chains' registrations and its deployment requests' records
 * (`population-registry.ts`); it answers lookups a page at a time and continues as new on its own. A key shard holds the
 * compact registry's records of the keys and names spread to it (`population-keys.ts`); only deployments write them.
 */
import {
  ActivityFailure,
  ApplicationFailure,
  allHandlersFinished,
  CancellationScope,
  condition,
  continueAsNew,
  isCancellation,
  proxyActivities,
  currentUpdateInfo,
  setHandler,
  sleep,
  workflowInfo,
} from "@temporalio/workflow";

import { refusableRetry, transportRetry } from "./activity-retry.js";
import type {
  Answer,
  CommandAnswer,
  DeploymentAnswer,
  DeploymentArgs,
  EmitOffer,
  EmitReference,
  Handed,
  IngressState,
  KeyShardArgs,
  PopulationActivities,
  WaitingActivity,
  PopulationCommandRequest,
  NamedRegistration,
  PopulationIngressArgs,
  RegistryShardArgs,
  ScanRequest,
} from "./population-contract.js";
import { emitWakeMs } from "./population-contract.js";
import {
  actionFailedCode,
  admitWaiting,
  advance,
  answer,
  configurationConflict,
  emptyIngress,
  enqueueCommand,
  enqueueEmit,
  allInFlight,
  messageInFlight,
  messageSought,
  itemsInFlight,
  nextRunCode,
  populationCapacity,
  refuseUnreached,
  sameEmit,
  stopFanOut,
  thrownAhead,
  type Action,
  type Enqueued,
  type Queued,
} from "./population.js";
import {
  addressKeyRoom,
  admitsNewRegistration,
  assembledKeys,
  calledOvertakenCode,
  deploymentCandidate,
  deploymentWrites,
  overtaken,
  registerDeployment,
  registeredDeploymentIds,
  registrationCapacityCode,
  registrationProceeds,
  registrationRefusal,
  requestAnswer,
  requestAnswered,
  startedDeployment,
  waitingRoom,
  withRegistered,
  type PendingRegistrations,
} from "./population-registration.js";
import {
  IngressCapacityExceeded,
  carriedState,
  continuationBound,
  fittedIngress,
  holdingRoom,
  ingressContinuationCode,
  loweredContinuation,
  resumedState,
  unreadUntil,
  withUnread,
  withoutAnswers,
} from "./population-carry.js";
import { canonicalJson } from "./canonical-json.js";
import { CapacityBound, canonicalBytes, capacityCode, chainCapacity } from "./capacity.js";
import { admissionNoVerdictCode, type ProgramVerdict } from "./host-contract.js";
import { readOrRefusal } from "./host-machine.js";
import {
  askByShard, emptyKeyShard, keyShardNewest, keyShardOf, keyShardRead, keyShardRequest, keyShardRoom, keyShardWrite, noRecords,
  registrationReads, withRecords, writesByShard, type DeploymentRequestRecord, type KeyWrites, type NewestVersion, type RegistryAsk, type RegistryRecords,
} from "./population-keys.js";
import { populationResult, takeAnswer } from "./population-record.js";
import {
  emptyShard, registryCapacity, registryShardOf, shardIdentityLookup, shardLookup, shardRegister, type KeyedRegistration, type RegistrationVerdict,
} from "./population-registry.js";
import { carriedSilence, heldAt, lineWaitAt, receiverUnansweredCode, remembered, silencesOf, stillSilent, type EndedFor, type LineWait, type PassedOver } from "./population-silent.js";
import { WaitEnd, waitEnds } from "./population-waits.js";
import { toldOf, withAnswered, withLookedThrough, withRefused, type UnansweredLine } from "./unanswered-messages.js";
import { isLost, isOpen, shardLostCode, withOpen, type AtShard, type ShardName } from "./population-shards.js";
import { RunFence, loads, noLoad, updateBudget, type Load, type Sender } from "./population-fence.js";
import { budgetedScan, historyBound, loweredHistory, type ScanRun } from "./population-history.js";
import { scanPages } from "./population-scan.js";
import type { JsonValue, KernelPort, PopulationPort } from "./port.js";
import { populationAbsentCode } from "./population-gone.js";
import { RegistrationOrder } from "./registration-order.js";
import {
  deploymentConditionalStartsQuery,
  deploymentMessageStartsQuery,
  deploymentLabelQuery,
  deploymentProgramQuery,
  deploymentSignalStartsQuery,
  deploymentSummaryQuery,
  deploymentVersionsQuery,
  keyShardNewestQuery,
  keyShardReadQuery,
  keyShardRequestQuery,
  keyShardRoomQuery,
  keyShardWriteUpdate,
  populationCommandUpdate,
  earlierEmitsWait,
  populationEmitUpdate,
  populationRegisterUpdate,
  registrationUnknown,
  registrationVerdictUpdate,
  populationBacklogQuery,
  populationDeploymentsQuery,
  populationOrdinalsQuery,
  populationResultQuery,
  openPopulationSignal,
  openShardUpdate,
  populationShardQuery,
  populationStandingQuery,
  shardClosed,
  shardOpenedQuery,
  registerDeploymentUpdate,
  registryIdentityLookupQuery,
  registryLookupQuery,
  registryRegisterUpdate,
  rejectionType,
} from "./protocol.js";

/** None of them waits for the ingress, which would wait for itself. */
type Calls = Omit<PopulationActivities, WaitingActivity>;

/** An Activity's answer is a routing fact; its transport failure never is one, and Temporal repeats it. */
const activities = proxyActivities<Calls>({ startToCloseTimeout: "1m", retry: refusableRetry });

/**
 * A word to a chain that its own Timer makes good if the chain does not take it (`emit-offers.ts`): one attempt within a
 * time, since a chain whose Worker cannot run it never answers and must not keep a Run from ending.
 */
const kindly = proxyActivities<Pick<Calls, "wakePopulationEmit">>({ startToCloseTimeout: emitWakeMs, scheduleToCloseTimeout: emitWakeMs, retry: { maximumAttempts: 1 } });

/**
 * The same for a call that failed for good before. No time bounds it as a whole, since `scheduleToCloseTimeout` has no
 * default. Temporal's UI and CLI may show the summary to the operator who looks at the pending Activity.
 */
const unending = proxyActivities<Calls>({
  startToCloseTimeout: "1m", retry: transportRetry,
  summary: "The population stands until this call succeeds. Do not complete it by hand: the ingress would take the given result for the answer.",
});

function rejection(code: string): ApplicationFailure {
  return ApplicationFailure.create({ message: code, type: rejectionType, nonRetryable: true });
}

/**
 * The failure of an Activity's Update that reached a Run continuing as new, past its fence or standing, or an ingress nobody
 * opened: a transport failure its retry repeats until a Run takes it.
 */
function rollingOver(workflow = "the population ingress"): ApplicationFailure {
  return ApplicationFailure.create({ message: `${workflow} takes nothing now, as while it is continuing as new`, type: "PopulationIngressRollingOver" });
}

/**
 * The pause of a standing ingress before it makes a call again that failed through `unending` too, as an operator fails it,
 * that of Temporal's own retries at their longest: so each such call writes a few Events a minute at most.
 */
const standsMs = 60_000;

/** Whether an Activity failed as no retry of Temporal's repeats it. The cancellation of the ingress itself is none. */
const failedForGood = (error: unknown): boolean => error instanceof ActivityFailure && !isCancellation(error);

/** The ingress's way to its shards: whether it opened one, and what a step answers there once no shard it meets is lost. */
interface Shards {
  readonly opened: (name: ShardName) => boolean;
  /** The registry shards' bits, for a read that goes over all of them. */
  readonly registry: () => string;
  readonly at: <T>(step: () => Promise<AtShard<T>>) => Promise<T>;
}

/** The key shards' records of `ask`, one read for each shard it spreads to that was opened. */
async function readAsked(calls: Calls, shards: Shards, population: string, ask: RegistryAsk): Promise<RegistryRecords> {
  const found = await Promise.all(askByShard(ask, keyShardOf).filter(([shard]) => shards.opened({ kind: "keys", shard }))
    .map(([shard, part]) => shards.at(() => calls.readShardRecords({ population, shard, ask: part }))));
  return found.reduce(withRecords, noRecords);
}

/** Every record a registration reading `wanted` needs, read round by round (`registrationReads`). */
async function readRegistration(shards: Shards, population: string, wanted: RegistryAsk): Promise<RegistryRecords> {
  const reads = registrationReads(wanted);
  let step = reads.next();
  while (step.done !== true) step = reads.next(await readAsked(activities, shards, population, step.value));
  return step.value;
}

/** The newest versions of `keys`, none of a key whose shard was never opened. */
async function readNewest(shards: Shards, population: string, keys: readonly string[]): Promise<readonly NewestVersion[]> {
  const held = keys.filter((key) => shards.opened({ kind: "keys", shard: keyShardOf("key", key) }));
  return held.length === 0 ? [] : shards.at(() => activities.readNewestVersions({ population, keys: held }));
}

/** The first refusal a key shard would give `writes`, `null` when every shard it changes has room. */
async function keysRoom(shards: Shards, population: string, writes: KeyWrites | null): Promise<string | null> {
  if (writes === null) return null;
  const rooms = await Promise.all(writesByShard(writes, keyShardOf).map(async ([shard, part]) => shards.opened({ kind: "keys", shard })
    ? shards.at(() => activities.measureKeyShard({ population, shard, writes: part })) : keyShardRoom(emptyKeyShard, part)));
  return rooms.find((room) => room !== null) ?? null;
}

/** The refusal of a deployment that met the lost `shard` before anything of it was taken. */
class LostBefore extends Error {
  constructor(readonly shard: ShardName) {
    super(shardLostCode);
  }
}

const isScan = ({ kind }: Action): boolean => kind === "scanSignal" || kind === "scanSnapshot" || kind === "scanMessage" || kind === "scanMessageStarts" || kind === "scanConditionalStarts";

/** Ends a command's scan, whose reader found an instance that does not answer. */
class ScanUnanswered extends Error {
  constructor(readonly workflowId: string) {
    super(receiverUnansweredCode);
  }
}

/** What an instance reached answers, once `collected` made the registration it handed over; `stepped` is told of every page, `heard` of the instances that ran, `passed` of those passed over and of how long the look waited for some in its Worker's line, and `pauses` is kept for all deliveries of an item. */
async function perform(calls: Calls, shards: Shards, population: PopulationIngressArgs, action: Action, run: ScanRun, stepped: () => void, heard: (workflowId: string) => void, passed: (over: PassedOver | undefined, awaitedMs: number | undefined) => void,
  reach: string, collected: <O>(handed: Handed<O>) => Promise<O>, pauses: { paused?: number }): Promise<Answer | null> {
  switch (action.kind) {
    case "readRecord":
      return { kind: "record", record: await calls.readCommandRecord({ population: population.population, commandId: action.commandId }) };
    case "writeRecord":
      return { kind: "recorded", record: await calls.writeCommandRecord({ population: population.population, record: action.record }) };
    case "readIntents": {
      const held = await calls.readPopulationIntents({ workflowId: action.workflowId, revision: action.revision });
      return held === null ? { kind: "intents", instanceId: null, intents: [] } : { kind: "intents", ...held };
    }
    case "settleEmit":
      await calls.settlePopulationEmit({ workflowId: action.workflowId, revision: action.revision });
      return { kind: "settled" };
    case "scanSignal":
    case "scanSnapshot":
    case "scanMessage":
    case "scanMessageStarts":
    case "scanConditionalStarts":
      return budgetedScan(population.population, action, run, {
        page: async (scan, from) => {
          stepped();
          const silent = waitEnds[scan.kind] === WaitEnd.NoInstance ? { silent: [] } : run.silent();
          const page = await shards.at(() => calls.askReceivers({ population: population.population, action: scan, from, openShards: shards.registry(), ...silent }));
          for (const place of page.heard ?? []) heard(silent.silent[place]!);
          if ("unanswered" in page) throw new ScanUnanswered(page.unanswered);
          return page;
        },
        snapshot: async (scan, from, want) => {
          stepped();
          const silent = run.silent();
          const page = await shards.at(() => calls.readSnapshot({ population: population.population, action: scan, from, want, openShards: shards.registry(), ...silent }));
          for (const place of page.heard ?? []) heard(silent.silent[place]!);
          passed(page.answer.passedOver, page.awaitedMs);
          return page;
        },
        closing: async (request) => {
          const answer = await shards.at(() => calls.findFirstReceiver({ ...request, openShards: shards.registry() }));
          passed(answer.passedOver, answer.awaitedMs);
          return answer;
        },
      });
    case "readDeployment":
      return { kind: "deployment", summary: await calls.readDeployment({ population: population.population, deploymentId: action.deploymentId }) };
    case "readRegistry":
      return { kind: "registry", records: await readAsked(calls, shards, population.population, action.ask) };
    case "deliver": {
      const { paused, ...given } = await calls.deliverInOrder({ ...action, reach, ...pauses });
      if (paused !== undefined) pauses.paused = paused;
      const outcome = await collected(given);
      return outcome.kind === "owes" ? { kind: "owes", workflowId: action.workflowId, emit: outcome.emit } : { kind: "reached", outcome };
    }
    case "start":
      return {
        kind: "reached",
        outcome: await collected(await calls.startPopulation({
          reach, population: population.population, config: population.config, deploymentId: action.deploymentId,
          instanceId: action.instanceId, request: action.request,
        })),
      };
  }
}

export function createRunPopulationIngress<P, S, I, M>(
  kernel: KernelPort<P, S, I>,
  port: PopulationPort<P, S, M>,
): (args: PopulationIngressArgs) => Promise<void> {
  return (args) => hostIngress(kernel, port, args);
}

async function hostIngress<P, S, I, M>(kernel: KernelPort<P, S, I>, port: PopulationPort<P, S, M>, args: PopulationIngressArgs): Promise<void> {
  let state: IngressState<M> = args.carried === null ? emptyIngress : resumedState(port, args.carried);
  const frame = {
    population: args.population, config: args.config, rolloverEvents: args.rolloverEvents,
    continuationBytes: continuationBound(args.continuationBytes), historyBytes: historyBound(args.historyBytes),
    queryBytes: chainCapacity.queryBytes,
  };
  /** What an admission measures its room against: the frame, less the room of a deployment whose Workflow is starting. */
  let admission = frame;
  let rolling = false;
  /**
   * Serializes registrations: each takes its ordinal, starts its Workflow and writes its key records before the next is
   * considered.
   */
  let registering: Promise<unknown> = Promise.resolve();
  const serialized = <T>(work: () => Promise<T>): Promise<T> => {
    const turn = registering.then(work);
    registering = turn.catch(() => undefined);
    return turn;
  };
  /** How many calls failed for good and are to be made again; while there are any, the ingress stands. */
  let standing = 0;
  /** What `call` answers once it does, however long it fails for good. */
  const lasting = async <T>(call: (calls: Calls) => Promise<T>): Promise<T> => {
    let failed = false;
    try {
      for (;;) {
        try {
          return await call(failed ? unending : activities);
        } catch (error) {
          if (!failedForGood(error)) throw error;
        }
        if (failed) await sleep(standsMs);
        else standing += 1;
        failed = true;
      }
    } finally {
      if (failed) standing -= 1;
    }
  };
  /** The shards that are lost, by their names, each with the wait for its return. */
  const lost = new Map<string, Promise<void>>();
  /** The codes with which the ingress stands, none while it goes on. */
  const standings = (): readonly string[] => [...lost.size > 0 ? [shardLostCode] : [], ...standing > 0 ? [actionFailedCode] : []];
  /** The one its callers are told, `null` while it goes on. */
  const standsWith = (): string | null => standings()[0] ?? null;
  /** What `work` under way for the shard of `name` comes to, begun once however many wait for it. */
  const once = (under: Map<string, Promise<void>>, { kind, shard }: ShardName, work: () => Promise<void>): Promise<void> => {
    const name = `${kind} ${String(shard)}`;
    const begun = under.get(name) ?? work().finally(() => { under.delete(name); });
    under.set(name, begun);
    return begun;
  };
  /** Waits until the lost shard `name` is back, for which the ingress stands. */
  const returned = (name: ShardName): Promise<void> => once(lost, name, () => lasting((calls) => calls.findShard({ population: args.population, ...name })));
  const shards: Shards = {
    opened: ({ kind, shard }) => isOpen(state.shards[kind], shard),
    registry: () => state.shards.registry,
    at: async (step) => {
      for (;;) {
        const answer = await step();
        if (!isLost(answer)) return answer;
        await returned(answer.lostShard);
      }
    },
  };
  /** The same for a deployment of which nothing was taken yet: it is refused rather than wait. */
  const refusedAt: Shards = { ...shards, at: async (step) => {
    const answer = await step();
    if (isLost(answer)) throw new LostBefore(answer.lostShard);
    return answer;
  } };
  const openings = new Map<string, Promise<void>>();
  /**
   * Opens the shard `name` unless it is open. A shard is first started and then opened by the first Run that the start
   * told, in two Activities: an attempt that did both could come late, start a second shard in place of a lost one and open
   * it. Where the opening finds no such shard, nothing was written to it yet, and another is started.
   */
  const open = async (name: ShardName): Promise<void> => {
    if (shards.opened(name)) return;
    await once(openings, name, async () => {
      const shard = { population: args.population, ...name };
      for (let pauseMs = 1_000; ; pauseMs = Math.min(standsMs, 2 * pauseMs)) {
        const firstRunId = await lasting((calls) => calls.startShard(shard));
        if (await lasting((calls) => calls.openShard({ ...shard, firstRunId }))) break;
        await sleep(pauseMs);
      }
      state = { ...state, shards: withOpen(state.shards, name) };
    });
  };
  /** Since when each deployment is under way whose program is not judged yet. They stand in no line, and nothing waits for them. */
  const judging = new Set<Readonly<{ sinceMs: number }>>();
  /** Since when the deployment in the line is under way, `null` for none; one whose program is still judged stands in `judging`. */
  let deploymentSinceMs: number | null = null;
  /** `register` in its turn, or the refusal once the ingress stands before that turn came. */
  const inTurn = async (register: () => Promise<DeploymentAnswer>): Promise<DeploymentAnswer> => {
    let [begun, left] = [false, false];
    const turn = serialized(async (): Promise<DeploymentAnswer> => {
      begun = true;
      const code = standsWith();
      if (left || code !== null) return { refused: code ?? actionFailedCode };
      deploymentSinceMs = Date.now();
      try {
        return await register();
      } finally {
        deploymentSinceMs = null;
      }
    });
    await condition(() => begun || standsWith() !== null);
    left = !begun;
    return left ? { refused: standsWith() ?? actionFailedCode } : turn;
  };
  /** When the main loop began what it does now, which `populationResult` tells: its caller judges whether that takes too long. */
  let steppedMs = Date.now();
  const stepped = (): void => { steppedMs = Date.now(); };
  /** The instances that did not answer and for which this Run ended a wait; of an earlier Run's only the time of the last one. */
  let silences: readonly EndedFor[] = silencesOf(args);
  /** Those that have not lapsed. The Run keeps them so, or a time to come would be cut to now again and again and never lapse. */
  const held = (): readonly EndedFor[] => silences = heldAt(silences, Date.now());
  /** For how long looks waited by now for instances in their Worker's line, which the next page and the next Run are told, what it was before the present look, and whether that passed anybody over. */
  let lineWait = args.lineWait ?? null;
  let waitBefore = lineWait;
  let passes = false;
  const lineWaitStill = (): LineWait | null => lineWait = lineWaitAt(lineWait, Date.now());
  /** That a thrown Signal passed instances over, of which only the last is named. */
  const passedOver = (over: PassedOver | undefined, awaitedMs = 0): void => {
    if (awaitedMs > (lineWaitStill()?.ms ?? 0)) lineWait = { ms: awaitedMs, atMs: Date.now() };
    if (over === undefined) return;
    passes = true;
    if (over.count > 1) silences = remembered(silences, { workflowId: null, atMs: Date.now(), count: over.count - 1 });
    silences = remembered(silences, { workflowId: over.workflowId, atMs: Date.now() });
  };
  /** The Messages that this Run refused for a silent instance, since it began; never carried (`unanswered-messages.ts`). */
  let refusedFor: readonly UnansweredLine[] = [];
  const beganMs = Date.now();
  /** That `workflowId` runs: it answered, or it came by itself. */
  const heard = (workflowId: string): void => {
    silences = silences.filter((silent) => silent.workflowId !== workflowId);
    refusedFor = withAnswered(refusedFor, workflowId, Date.now());
  };
  /** This Run's deferred hand-offs, in arrival order; never carried (see the module comment). */
  let waiting: readonly EmitReference[] = [];
  /** Accepts the waiting hand-offs that now fit, in order; their chains learn of it when each settles. */
  const admitNow = (): void => {
    if (waiting.length === 0) return;
    const admitted = admitWaiting(admission, state, waiting, (next) => fence.lacks(next, 0, noLoad, "other", admission) === null);
    state = admitted.state;
    waiting = admitted.waiting;
  };
  /**
   * Hands every waiting emit back to its chain, one wake per chain naming its emits. A wake's handler only marks the
   * chain's state, and no chain handler waits on this Run's room, so the wakes wait on no chain's main loop. One that did
   * not take its wake in time offers its emits by itself, only later, and then behind commands that came meanwhile.
   */
  const handBack = async (): Promise<void> => {
    const chains = new Map<string, number[]>();
    for (const reference of waiting) chains.set(reference.workflowId, [...chains.get(reference.workflowId) ?? [], reference.revision]);
    waiting = [];
    await Promise.all([...chains].map(([workflowId, revisions]) =>
      kindly.wakePopulationEmit({ workflowId, wake: { run: workflowInfo().runId, revisions } }).catch((error: unknown) => {
        if (!failedForGood(error)) throw error;
      })));
  };

  /** The judge of everything this Run takes (`population-fence.ts`). */
  const fence = new RunFence(port, frame, state, () => ({ bytes: workflowInfo().historySize, events: workflowInfo().historyLength }));
  const counted = <A, R>(load: (given: unknown) => Load, handler: (given: A) => Promise<R> | R) => (given: A): Promise<R> => {
    const answer = fence.accept(load(given), () => handler(given));
    noteEnd();
    // An Activity of the handler may fill the Run, which then takes nothing more that would tell it.
    answer.then(noteEnd, noteEnd);
    return answer;
  };
  /** Whether the Run completed an action; one that began with an item in flight and did not, is resuming it. */
  let acted = false;
  /**
   * Whether the Run is due to end: the server suggests it, or it takes no Update of another chain any more. A Run rolls
   * over by the override only after one action, so an override below a fresh Run's history still progresses.
   */
  const rolloverDue = (): boolean => workflowInfo().continueAsNewSuggested || fence.spent ||
    (acted && args.rolloverEvents !== null && workflowInfo().historyLength >= args.rolloverEvents);
  /** What that said as something came last that Event History holds, for the condition (`workflow-host.ts`, `mustEnd`). */
  let mustEnd = false;
  const noteEnd = (): void => { mustEnd = rolloverDue(); };
  const resumed = state.current !== null;
  /** The chain the action under way reaches, by its Workflow ID or, for a start, by its instance until it registers. */
  let reaching: { workflowId: string | null; readonly instanceId: string | null } | null = null;
  /** The name of the action under way, which a chain's answer to it repeats (`HandOver`). */
  let performed = 0;
  const reach = (): string => `${workflowInfo().runId}:${String(performed)}`;
  /** The item taken from the queue, and the chains it or a hand-off within it has still to reach that registered meanwhile, which each may once. */
  let early: { readonly item: Queued | null; readonly chains: Set<string> } = { item: null, chains: new Set() };
  const earlyChains = (): Set<string> => {
    const item = itemsInFlight(state).at(-1) ?? null;
    if (early.item !== item) early = { item, chains: new Set() };
    return early.chains;
  };
  const senderOf = (workflowId: string): Sender =>
    allInFlight(state).some(({ routes }) => routes.some(([, held]) => held === workflowId)) && !earlyChains().has(workflowId) ? "receiver" : "other";
  /** Whether the Run takes an Update of `sender` with `load` that leaves `next`, and that the chain being reached does not send. */
  const takes = (next: IngressState<M>, load: Load, sender: Sender = "other"): boolean => opened && !rolling && standsWith() === null &&
    !(resumed && !acted && fence.acceptedUpdates >= updateBudget.resumed) && fence.admits(next, load, sender, admission);

  /**
   * Whether the creation that started the chain opened it (`population-creation.ts`); until then it takes nothing. The
   * Signal's handler stands before every other one, which runs at once for what was there first (`setHandler`, SDK 1.27.0):
   * so an Update that waited beside the Signal finds the ingress open.
   */
  let opened = args.carried !== null;
  setHandler(openPopulationSignal, () => { opened = true; });
  const requireOpened = (): void => {
    if (!opened) throw rejection(populationAbsentCode);
  };

  setHandler(populationResultQuery, (commandId, digest) => opened
    ? populationResult(state, commandId, digest, { standing: standsWith(), stepSinceMs: steppedMs }) : { kind: "absent" });
  setHandler(populationShardQuery, (name) => opened ? shards.opened(name) : null);
  setHandler(populationDeploymentsQuery, () => opened ? registeredDeploymentIds(state) : null);
  setHandler(populationOrdinalsQuery, () => opened ? state.deployments : null);
  setHandler(populationStandingQuery, () => opened ? {
    standing: standings(),
    // A Run about to end does nothing but wait for its handlers, and takes nothing meanwhile.
    stepSinceMs: rolling || state.queue.length > 0 || itemsInFlight(state).length > 0 ? steppedMs : null,
    deploymentSinceMs: [...judging].reduce<number | null>((oldest, { sinceMs }) => oldest === null || sinceMs < oldest ? sinceMs : oldest, deploymentSinceMs),
    waiting: waitingRoom(state), notices: state.notices,
    looksFor: messageInFlight(state), unanswered: { sinceMs: beganMs, messages: toldOf(refusedFor) },
  } : null);
  setHandler(populationBacklogQuery, () => opened ? state.queue.length + itemsInFlight(state).length + waiting.length : null);

  /**
   * What the Worker says of `program`, or the answer of a deployment that is not taken, of which nothing is recorded, so the
   * same request can be made again: its check did not finish, or the Run is about to end or the ingress stands, which wait for none.
   */
  const judged = async (program: JsonValue): Promise<ProgramVerdict | Readonly<{ notTaken: DeploymentAnswer }>> => {
    const scope = new CancellationScope();
    const verdict = await scope.run(() => Promise.race([
      activities.judgeProgram({ program }),
      condition(() => rolling || standsWith() !== null).then(() => ({ notTaken: { refused: standsWith() ?? nextRunCode } })),
    ]));
    scope.cancel();
    return "refused" in verdict && verdict.refused === admissionNoVerdictCode ? { notTaken: { refused: verdict.refused } } : verdict;
  };
  /** The record of the request `deploymentRequestId`, `null` for none. */
  const requestRecord = async (deploymentRequestId: string): Promise<DeploymentRequestRecord | null> =>
    shards.opened({ kind: "keys", shard: keyShardOf("request", deploymentRequestId) })
      ? refusedAt.at(() => activities.findDeploymentRequest({ population: args.population, deploymentRequestId })) : null;
  setHandler(registerDeploymentUpdate, counted(loads.registerDeployment, async (request) => {
    const verdictFirst = async (): Promise<ProgramVerdict | Readonly<{ notTaken: DeploymentAnswer }>> => {
      const check = { sinceMs: Date.now() };
      judging.add(check);
      try {
        // First, so a request that was answered is never judged again, which another release might do otherwise.
        const known = await requestRecord(request.deploymentRequestId);
        // Nothing is computed of a program that nobody judged but what its bytes bound: it is decoded and its names are read.
        return known === null ? await judged(request.program) : { notTaken: requestAnswer(known, request.digest) };
      } finally {
        judging.delete(check);
      }
    };
    const register = async (refused: string | null): Promise<DeploymentAnswer> => {
      // Again, since another sending of the request may have registered meanwhile.
      const known = await requestRecord(request.deploymentRequestId);
      if (known !== null) return requestAnswer(known, request.digest);
      const { assembledFor } = request;
      if (assembledFor !== undefined) {
        // Within the turn, in which nobody else registers (`inTurn`): so every deployment before this one wrote its key records, and
        // what is compared here still holds when this one takes its ordinal, however long the awaits below last. Before the
        // verdict is looked at, since a refusal of a program for another registry is no word on this deployment.
        const newest = await readNewest(refusedAt, args.population, assembledKeys(assembledFor));
        if (overtaken(state, assembledFor, newest)) return { refused: calledOvertakenCode };
      }
      const candidate = refused === null ? deploymentCandidate(port, kernel.decodeProgram(request.program)) : { refused };
      // One instant for both evaluations: Workflow time advances across the Activity's await, and the answer's
      // `deployedAtMs` must be the one the registry records and `deployment` reports.
      const atMs = Date.now();
      const records = "summary" in candidate
        ? await readRegistration(refusedAt, args.population, port.registryReads(candidate.summary)) : noRecords;
      const evaluate = () => registerDeployment(port, frame, state, records, request.deploymentRequestId, request.digest, candidate, atMs);
      // The room is measured for the writes the request leaves whatever the ingress's own room, which other inputs change
      // during the awaits: an evaluation refused for that room before them may be taken after them.
      const measured = deploymentWrites(port, state, records, request.deploymentRequestId, request.digest, candidate, atMs);
      const keysRefusal = await keysRoom(refusedAt, args.population, measured);
      // Only deployments change the key shards' records, the readings and the ordinal, and they are serialized here, so
      // evaluating again after the reads gives the records the shards measured, over the state the ingress holds now.
      const settled = requestAnswered(state, request.digest, evaluate(), null, keysRefusal);
      if (settled.state === state) return settled.answer;
      // Nothing of it was taken yet, so its caller makes it again.
      if (fence.lacks(settled.state, 0, noLoad, "other") !== null) return { refused: nextRunCode };
      let registered = settled;
      if (settled.summary !== null && "deploymentId" in settled.answer) {
        const { deploymentId } = settled.answer;
        admission = holdingRoom(frame, state, settled.state);
        try {
          await activities.startDeployment({ population: args.population, deploymentId, label: request.label, program: request.program, summary: settled.summary });
        } finally {
          admission = frame;
        }
        registered = startedDeployment(port, frame, state, records, request.deploymentRequestId, request.digest, candidate, atMs, deploymentId);
      }
      state = registered.state;
      // The records change once the ingress holds the deployment, before it answers: a command reads them only between
      // deployments, and a repeated request never finds a record the ingress refused.
      const writes = registered.writes;
      if (writes !== null) {
        if (canonicalJson(writes) !== canonicalJson(measured)) throw new TypeError("a deployment applied writes the key shards did not measure");
        // The request's record last: whoever finds it, a repeat refused for the moment included, takes the registration for
        // complete (`PopulationClient.registerDeployment`), which it is once every other shard took its records. That is no
        // all or nothing: the ingress holds the deployment by now, and without its records the next sending would register it
        // a second time. So a write that fails for good is made again, and no deployment behind it begins.
        const parts = writesByShard(writes, keyShardOf);
        const refusals: (string | null)[] = [];
        for (const group of [parts.filter(([, part]) => part.requests.length === 0), parts.filter(([, part]) => part.requests.length > 0)]) {
          if (refusals.some((refusal) => refusal !== null)) break;
          refusals.push(...await Promise.all(group.map(async ([shard, part]) => {
            await open({ kind: "keys", shard });
            return shards.at(() => lasting((calls) => calls.writeShardRecords({ population: args.population, shard, writes: part })));
          })));
        }
        // The shards measured these writes and only serialized deployments write, so a refusal marks a broken invariant:
        // the shard kept its records, and the ingress fails closed rather than hold a deployment whose records are missing.
        const refused = refusals.find((refusal) => refusal !== null);
        if (refused !== undefined) throw new TypeError(`a key shard refused a deployment's measured writes: ${refused}`);
      }
      // A new version frees the Timer start ledger entries of the deployment it supersedes.
      admitNow();
      return registered.answer;
    };
    try {
      // Before the line: a read of a key record waits in it as well, and with that read the main loop, for which a check
      // takes too long. So two deployments under way at once may register in either order.
      const verdict = await verdictFirst();
      return "notTaken" in verdict ? verdict.notTaken : await inTurn(() => register(verdict.refused));
    } catch (error) {
      if (!(error instanceof LostBefore)) throw error;
      // The ingress stands from here on. Its cancellation ends the wait, as it ends everything.
      void returned(error.shard).catch(() => undefined);
      return { refused: shardLostCode };
    }
  }), {
    validator: (request) => {
      requireOpened();
      const conflict = configurationConflict(args.config, request.config);
      if (conflict !== null) throw rejection(conflict);
      if (canonicalBytes(request.program) > chainCapacity.programBytes) throw rejection(capacityCode(CapacityBound.Program));
      if (canonicalBytes(request.label) > chainCapacity.stimulusBytes) throw rejection(capacityCode(CapacityBound.Stimulus));
      const received = readOrRefusal("malformed-program", () => kernel.decodeProgram(request.program));
      if ("refused" in received) throw rejection(received.refused);
      if (!port.publishedWithinBound(received.read)) {
        throw rejection(capacityCode(CapacityBound.ElementIdentifier));
      }
      const stands = standsWith();
      if (stands !== null) throw rejection(stands);
      if (judging.size >= populationCapacity.deploymentsJudged || !takes(state, loads.registerDeployment(request))) throw rejection(nextRunCode);
    },
  });

  /** Registrations at their shards, which may each add a chain to the count, and the address keys they hold. */
  let pending: PendingRegistrations = { registrations: 0, keys: 0 };
  const registerAtShard = async (registration: KeyedRegistration): Promise<RegistrationVerdict> => {
    const refused = registrationRefusal(state, registration);
    if (refused !== null) return { kind: "refused", code: refused };
    // Near either count a registration waits for those at their shards, so concurrent ones never pass a count.
    const keys = registration.addresses.length;
    // Those a finished registration wakes together look again one after another, so the first that proceeds counts.
    while (!registrationProceeds(state, pending, keys)) await condition(() => registrationProceeds(state, pending, keys));
    const admitsNew = admitsNewRegistration(state, pending.registrations);
    const keyRoom = addressKeyRoom(state, pending.keys);
    pending = { registrations: pending.registrations + 1, keys: pending.keys + keys };
    try {
      // Made again here: a registration keeps the first word on it (`RegistrationOrder`), which must not be this failure.
      const shard = registryShardOf(registration.workflowId, registryCapacity.shards);
      await open({ kind: "registry", shard });
      const outcome = await shards.at(() => lasting((calls) => calls.registerAtShard({ population: args.population, shard, registration, admitsNew, keyRoom })));
      state = withRegistered(state, shard, outcome);
      return outcome.verdict;
    } finally {
      pending = { registrations: pending.registrations - 1, keys: pending.keys - keys };
    }
  };
  // Before the handlers that use it: one of them runs at once for an Update that was there first (`setHandler`, SDK 1.27.0).
  const order = new RegistrationOrder(registerAtShard, () => reaching?.workflowId ?? null, populationCapacity.receivers);
  /**
   * The outcome a chain answered. It handed the registration of its waits over with it, so the ingress makes that first and
   * tells the chain of a refusal: no later command misses a wait the outcome opened, though nobody waited for it at the
   * chain. The Run cannot end meanwhile, since the main loop performs the reach.
   */
  const collected = async <O>({ outcome, registration: handedOver }: Handed<O>): Promise<O> => {
    if (handedOver === null) return outcome;
    const { workflowId, revision } = handedOver.registration;
    if (reaching !== null) reaching.workflowId = workflowId;
    const verdict = await order.take(handedOver, true);
    if (verdict.kind === "refused") {
      const { code } = verdict;
      await lasting((calls) => calls.refuseRegistration({ workflowId, refusal: { revision, code } }));
    }
    return outcome;
  };
  type Named = Pick<KeyedRegistration, "workflowId" | "processInstanceId">;
  const isReached = ({ workflowId, processInstanceId }: Named): boolean =>
    reaching !== null && (reaching.workflowId === workflowId || reaching.instanceId === processInstanceId);
  /** Learns the Workflow ID of the chain being started, which registers before it offers an emit. */
  const learn = ({ workflowId, processInstanceId }: Named): void => {
    if (reaching?.instanceId === processInstanceId) reaching.workflowId = workflowId;
  };
  setHandler(populationRegisterUpdate, counted(loads.register, (registration) => {
    learn(registration);
    heard(registration.workflowId);
    if (!isReached(registration) && senderOf(registration.workflowId) === "receiver") earlyChains().add(registration.workflowId);
    const id = currentUpdateInfo()?.id;
    if (id === undefined) throw new TypeError("a registration outside its Update");
    return order.take({ id, registration }, false);
  }), {
    // Its chain's Activity makes it again, except the chain's the fan-out waits for, whose share the Run kept.
    validator: (registration: KeyedRegistration) => {
      if (!isReached(registration) && !takes(state, loads.register(registration), senderOf(registration.workflowId))) throw rollingOver();
    },
  });
  /** Whether the ingress has yet to collect the answer that hands `named` over. */
  const awaited = (named: NamedRegistration): boolean => reaching !== null && named.reach === reach();
  setHandler(registrationVerdictUpdate, counted(loads.registrationVerdict, async (named): Promise<RegistrationVerdict> => {
    learn(named);
    // The chain may ask before the ingress has its answer. It holds one place meanwhile, as one chain is reached at a time.
    if (awaited(named)) await condition(() => order.verdict(named) !== null || !awaited(named));
    const verdict = order.verdict(named);
    if (verdict === null) throw rejection(registrationUnknown);
    return verdict;
  }), {
    validator: (named: NamedRegistration) => {
      if (order.verdict(named) === null && !awaited(named)) throw rejection(registrationUnknown);
      // What the ingress holds of a chain it has from reaching it, and the Run kept that chain's share, this Update included.
      if (!isReached(named) && !takes(state, loads.registrationVerdict(named), "receiver")) throw rollingOver();
    },
  });

  setHandler(populationEmitUpdate, counted(loads.emit, ({ reference }) => {
    heard(reference.workflowId);
    const offered = enqueueEmit(admission, state, reference, waiting);
    if ("state" in offered && (offered.state === state ||
        fence.lacks(offered.state, 0, noLoad, reaching?.workflowId === reference.workflowId ? "receiver" : "other", admission) === null)) {
      state = offered.state;
      return { kind: "accepted" };
    }
    if (!waiting.some((held) => sameEmit(held, reference))) waiting = [...waiting, reference];
    return { kind: "deferred", run: workflowInfo().runId };
  }), {
    // A chain offers its emits one at a time before it registers again, so the one being reached may offer.
    validator: (offer: EmitOffer) => {
      if (reaching?.workflowId !== offer.reference.workflowId && !takes(state, loads.emit(offer))) throw rollingOver();
      if (offer.behind !== null && offer.behind !== workflowInfo().runId) throw rejection(earlierEmitsWait);
    },
  });

  const accept = (request: PopulationCommandRequest): Enqueued<M> =>
    enqueueCommand(admission, state, request.commandId, request.kind, request.command, request.digest, waiting);
  /** The command handlers waiting for their answers, each holding one of the execution's places for Updates. */
  let commandsWaiting = 0;
  setHandler(populationCommandUpdate, counted(loads.command, async (request) => {
    const enqueued = accept(request);
    if ("refused" in enqueued) throw new TypeError(`a command its validator took is refused: ${enqueued.refused}`);
    const { ticket } = enqueued;
    state = enqueued.state;
    if (ticket === null || commandsWaiting >= populationCapacity.commandsWaiting) return { kind: "pending" };
    commandsWaiting += 1;
    try {
      await condition(() => rolling || standsWith() !== null || state.answers.some(([held]) => held === ticket));
    } finally {
      commandsWaiting -= 1;
    }
    const taken = takeAnswer(state, ticket);
    if (taken === null) return { kind: "pending" };
    state = taken[0];
    return { kind: "answered", answer: taken[1] as unknown as CommandAnswer };
  }), {
    validator: (request) => {
      requireOpened();
      const conflict = configurationConflict(args.config, request.config);
      if (conflict !== null) throw rejection(conflict);
      const received = readOrRefusal("malformed-command", () => port.decodeCommand(request.kind, request.command));
      if ("refused" in received) throw rejection(received.refused);
      const stands = standsWith();
      if (stands !== null) throw rejection(stands);
      const judged = accept(request);
      if (rolling || !("refused" in judged) && !takes(judged.state, loads.command(request))) throw rejection(nextRunCode);
      if ("refused" in judged) throw rejection(judged.refused);
    },
  });

  /** Whether the ingress could carry its state now, whose item in flight shrinks or grows as its receivers are reached. */
  const carriable = (): boolean => fence.fits(state);
  /**
   * A driver step, whose settled item the ingress could not carry even with an empty ledger, fails the ingress closed:
   * admission makes that unreachable from admitted inputs, so it marks a broken invariant, never a capacity outcome.
   */
  const closed = <T>(step: () => T): T => {
    try {
      return step();
    } catch (error) {
      if (error instanceof IngressCapacityExceeded) throw ApplicationFailure.create({ message: ingressContinuationCode, nonRetryable: true });
      throw error;
    }
  };
  const scanRun: ScanRun = { room: (bytes, events) => fence.scanHolds(state, bytes, events), holding: (bytes, events, read) => fence.holding({ bytes, events }, read), mayRoll: () => acted && carriable(),
    silent: () => {
      const waited = lineWaitStill();
      return { ...stillSilent(held()), ...waited === null ? {} : { awaitedMs: waited.ms } };
    }, ahead: () => thrownAhead(port, state) };
  /** The action under way needs more than this Run has left, and runs again in the next Run. */
  let rollsFirst = false;
  /** Whether the next Run would hold more than this one, which then is not as good as fresh. */
  const worthRolling = (): boolean => acted || fence.acceptedUpdates > updateBudget.resumed;
  /**
   * The state once the scan `action` answered as `next`, which establishes the fence's invariant. If this Run lacks what
   * the fan-out needs and a fresh one holds more, the ingress rolls over and scans again; if none holds enough, a command is refused, having reached
   * nothing, and a cascade, which nothing may refuse, goes on and stops where the Run's last Updates end. So does a
   * hand-off that goes before a delivery (`interrupts`), which the next Run makes again, as its receiver took nothing.
   */
  const scanned = (action: Action, next: IngressState<M>, interrupts: boolean): IngressState<M> => {
    if (next.current?.phase.kind !== "fanOut" && !interrupts) return next;
    const lacking = fence.lacks(next, 0, noLoad, "receiver", admission);
    if (lacking !== null) {
      rollsFirst = worthRolling() && carriable();
      if (rollsFirst) return state;
      if (action.kind !== "scanSnapshot" && !interrupts) return refuseUnreached(port, state, lacking);
    }
    return next;
  };
  /** When this Run settled each answer no Update has returned, by ticket; a carried one counts from the Run's start. */
  const settledAt = new Map<number, number>();
  const stampSettled = (): void => {
    for (const [ticket] of state.answers) if (!settledAt.has(ticket)) settledAt.set(ticket, Date.now());
  };
  stampSettled();
  /** Whether the driver's last action failed for good and is performed again (`unending`). */
  let stands = false;
  /** What was last taken from the queue, and how long its deliveries paused in this Run (`DeliverRequest`), those it was interrupted for included. */
  let pausing: { readonly item: Queued | undefined; readonly pauses: { paused?: number } } = { item: undefined, pauses: {} };
  for (;;) {
    stepped();
    // An item in flight that the ingress could not carry holds the rollover until it settles; with none, nothing left
    // could shrink the state, which admission should have made impossible, so the ingress fails closed.
    if ((rollsFirst || rolloverDue()) && carriable()) {
      rolling = true;
      await registering;
      await condition(allHandlersFinished);
      // If the state fits now the Run ends, since nothing changes it any more. Only then does it hand its emits back: a
      // chain takes no further deferral from the Run that did, and would offer the emit to one that goes on without a
      // pause. No handler waited for above waits on a chain, so none waits for this.
      if (carriable()) await handBack();
      while (carriable()) {
        const fitted = fittedIngress(port, frame, withUnread(state, settledAt, Date.now() - populationCapacity.answerUnreadMs));
        if (fitted === null) throw ApplicationFailure.create({ message: ingressContinuationCode, nonRetryable: true });
        const staysMs = unreadUntil(fitted, settledAt, populationCapacity.answerUnreadMs) - Date.now();
        if (staysMs <= 0) {
          const { silences: _earlier, lineWait: _waited, ...same } = args;
          return continueAsNew<(next: PopulationIngressArgs) => Promise<void>>({
            ...same, ...carriedSilence(held(), lineWaitStill()), continuationBytes: loweredContinuation(frame), historyBytes: loweredHistory(frame.historyBytes),
            carried: carriedState(port, withoutAnswers(fitted)),
          });
        }
        // Nothing settles while the Run is ending, so it stays at most `answerUnreadMs`.
        await sleep(staysMs);
      }
      // What was under way when the Run began to end, a deployment or registrations, took the room the item in flight
      // needs beside it: the Run goes on until the item left enough again.
      rolling = false;
    }
    rollsFirst = false;
    const [advanced, action] = closed(() => advance(port, frame, state, Date.now()));
    state = advanced;
    stampSettled();
    admitNow();
    if (action === null) {
      noteEnd();
      await condition(() => state.queue.length > 0 || mustEnd);
      continue;
    }
    const reaches = action.kind === "deliver" || action.kind === "start";
    if (reaches && state.current?.phase.kind === "fanOut") {
      rollsFirst = worthRolling() && fence.rollsBefore(state, admission);
      if (rollsFirst) continue;
      const lacking = fence.lacksNext(action, state);
      if (lacking !== null) {
        // The Run holds no further receiver. What the receivers threw may have made the fan-out need more of them than its
        // scan told; if it still cannot be carried it ends here, since a receiver reached now might never be answered.
        rollsFirst = worthRolling() && carriable();
        if (!rollsFirst) state = stopFanOut(port, state, lacking);
        continue;
      }
    }
    reaching = action.kind === "deliver" ? { workflowId: action.workflowId, instanceId: null }
      : action.kind === "start" ? { workflowId: null, instanceId: action.instanceId } : null;
    performed += 1;
    const item = itemsInFlight(state).at(-1);
    if (pausing.item !== item) pausing = { item, pauses: {} };
    // A key record read waits for the deployment under way, which writes the records after the ingress holds it, so
    // the records read agree with the current deployments the ingress holds when it applies them.
    const work = async (): Promise<Answer | null | "failed" | "failed again"> => {
      try {
        return await perform(stands ? unending : activities, shards, args, action, scanRun, stepped, heard, passedOver, reach(), collected, pausing.pauses);
      } catch (error) {
        if (error instanceof ScanUnanswered) {
          silences = remembered(silences, { workflowId: error.workflowId, atMs: Date.now() });
          const sought = messageSought(state);
          if (sought !== null) refusedFor = withRefused(refusedFor, sought, error.workflowId, Date.now());
          return { kind: "unanswered" };
        }
        if (!failedForGood(error)) throw error;
        // Within the turn of the work, so that no deployment behind it begins.
        if (stands) return "failed again";
        standing += 1;
        stands = true;
        return "failed";
      }
    };
    // A scan tells what each of its pages may write (`budgetedScan`).
    const answered = await fence.holding(isScan(action) ? noLoad : fence.actionLoad(action, state), () => action.kind === "readRegistry" ? serialized(work) : work());
    reaching = null;
    if (answered === "failed" || answered === "failed again") {
      if (answered === "failed again") await sleep(standsMs);
      continue;
    }
    if (stands) standing -= 1;
    stands = false;
    // The unanswered action leaves the state as `advance` left it, so the next Run's driver asks for it again.
    if (answered === null) {
      rollsFirst = true;
      continue;
    }
    // Once a look had everybody's answer its line is gone, so it leaves the whole half hour to those behind it.
    if (!passes) lineWait = waitBefore;
    [waitBefore, passes] = [lineWait, false];
    if (action.kind === "deliver") heard(action.workflowId);
    const lookedThrough = answered.kind === "messageScan" ? messageSought(state) : null;
    if (lookedThrough !== null) refusedFor = withLookedThrough(refusedFor, lookedThrough, Date.now());
    const next = closed(() => answer(port, frame, state, answered, populationCapacity.receivers));
    if (reaches && answered.kind === "reached" && (answered.outcome.kind !== "committed" || answered.outcome.intents.length === 0)) {
      fence.reachedNext(state, next, answered.outcome.kind === "committed");
    }
    const interrupts = answered.kind === "owes";
    const scans = action.kind === "scanSignal" || action.kind === "scanConditionalStarts" || action.kind === "scanSnapshot";
    state = scans || interrupts ? closed(() => scanned(action, next, interrupts)) : next;
    if (rollsFirst) continue;
    stampSettled();
    admitNow();
    acted = true;
  }
}

export function createRunDeployment<P, S, I, M>(
  kernel: KernelPort<P, S, I>,
  port: PopulationPort<P, S, M>,
): (args: DeploymentArgs) => Promise<void> {
  return async (args) => {
    const program = kernel.decodeProgram(args.program);
    setHandler(deploymentProgramQuery, (): JsonValue => args.program);
    setHandler(deploymentLabelQuery, () => ({ label: args.label, runId: workflowInfo().runId }));
    setHandler(deploymentSummaryQuery, () => args.summary);
    setHandler(deploymentVersionsQuery, () => port.summaryVersions(args.summary));
    setHandler(deploymentSignalStartsQuery, (address, variables) => ({
      receivers: port.signalStartReceivers(program, args.deploymentId, address, variables),
      refusesVariables: port.refusesSignalVariables(program),
    }));
    setHandler(deploymentMessageStartsQuery, (message) => port.messageStartCandidates(program, message));
    setHandler(deploymentConditionalStartsQuery, () => port.conditionalStarts(program));
    // A deployment is held for good: it answers Queries and never receives an Update, so its history stays one task.
    await condition(() => false);
  };
}

/**
 * What a shard is until the ingress opens it by its first Run (`population-shards.ts`); answers whether it is open. Only an
 * open one continues as new, so a later Run is.
 */
function closedShard(carried: unknown): () => boolean {
  let opened = carried !== null;
  setHandler(openShardUpdate, () => { opened = true; }, { validator: (firstRunId) => {
    if (workflowInfo().firstExecutionRunId !== firstRunId) throw rejection(shardClosed);
  } });
  setHandler(shardOpenedQuery, () => opened);
  return () => opened;
}

/** The key shard Workflow: only deployments write its records, and it continues as new when its history asks. */
export function createRunKeyShard(): (args: KeyShardArgs) => Promise<void> {
  return async (args) => {
    const opened = closedShard(args.carried);
    let state = args.carried ?? emptyKeyShard;
    let rolling = false;
    /** What the server suggested with the last Update that the Run took (`workflow-host.ts`, `mustEnd`). */
    let mustEnd = workflowInfo().continueAsNewSuggested;
    setHandler(keyShardWriteUpdate, (writes) => {
      const [next, refused] = keyShardWrite(state, writes);
      state = next;
      mustEnd = workflowInfo().continueAsNewSuggested;
      return refused;
    }, {
      // An Update reaching a Run continuing as new fails as transport does; its Activity's retry reaches the next Run.
      validator: (_writes: KeyWrites) => {
        if (!opened()) throw rejection(shardClosed);
        if (rolling) throw rollingOver("the key shard");
      },
    });
    setHandler(keyShardReadQuery, (ask) => opened() ? keyShardRead(state, ask) : null);
    setHandler(keyShardNewestQuery, (keys) => opened() ? keyShardNewest(state, keys) : null);
    setHandler(keyShardRoomQuery, (writes) => opened() ? { refused: keyShardRoom(state, writes) } : null);
    setHandler(keyShardRequestQuery, (deploymentRequestId) => opened() ? { record: keyShardRequest(state, deploymentRequestId) } : null);
    await condition(() => opened() && mustEnd);
    rolling = true;
    await condition(allHandlersFinished);
    return continueAsNew<(next: KeyShardArgs) => Promise<void>>({ ...args, carried: state });
  };
}

/** The registry shard Workflow: its Updates change only its own state, and it continues as new when its history asks. */
export function createRunRegistryShard(): (args: RegistryShardArgs) => Promise<void> {
  return async (args) => {
    const frame = { population: args.population, shard: args.shard };
    const opened = closedShard(args.carried);
    let state = args.carried ?? emptyShard;
    let rolling = false;
    /** What the server suggested with the last Update that the Run took (`workflow-host.ts`, `mustEnd`). */
    let mustEnd = workflowInfo().continueAsNewSuggested;
    // An Update reaching a Run continuing as new fails as transport does; its Activity's retry reaches the next Run.
    const validator = (_input: unknown): void => {
      if (!opened()) throw rejection(shardClosed);
      if (rolling) throw rollingOver("the registry shard");
    };
    setHandler(registryRegisterUpdate, ({ registration, admitsNew, keyRoom }) => {
      const [next, outcome] = shardRegister(frame, state, registration, admitsNew, registrationCapacityCode, keyRoom);
      state = next;
      mustEnd = workflowInfo().continueAsNewSuggested;
      return outcome;
    }, { validator });
    setHandler(registryLookupQuery, (lookup, after) => opened() ? shardLookup(state, lookup, after) : null);
    setHandler(registryIdentityLookupQuery, (lookup, after, limit) => opened() ? shardIdentityLookup(state, lookup, after, limit) : null);
    await condition(() => opened() && mustEnd);
    rolling = true;
    await condition(allHandlersFinished);
    return continueAsNew<(next: RegistryShardArgs) => Promise<void>>({ ...args, carried: state });
  };
}
