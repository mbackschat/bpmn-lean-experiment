/**
 * The population Activities: each transports one ingress action to the chains or deployments it names, or one chain's
 * registration or emit to the ingress, and retries transport failures only. A chain or Workflow that no longer exists
 * is an answer (`gone`, `null`), never a retry, once the server itself says so (`not-found.ts`), and a request the service
 * refuses as invalid is a failure of a type of its own, for good where its Workflow says so (`refusableRetry`).
 */
import { ApplicationFailure, CancelledFailure, Context } from "@temporalio/activity";
import {
  QueryRejectedError,
  WithStartWorkflowOperation,
  WorkflowClient,
  WorkflowExecutionAlreadyStartedError,
  WorkflowNotFoundError,
  WorkflowUpdateFailedError,
  isGrpcServiceError,
  type Client,
  type WorkflowExecutionDescription,
  type WorkflowHandle,
} from "@temporalio/client";
import type { QueryDefinition } from "@temporalio/workflow";

import { invalidRequestType } from "./activity-retry.js";
import { programAdmission } from "./admission-service.js";
import { closedForGood, committedBy, settledUnheard, thrownBy, type ClosedRun, type ThrowingRun } from "./closed-chain.js";
import { askDeployment } from "./deployment-read.js";
import { engineQueueOf } from "./handler-queue.js";
import { RunKind, rejectionType, workflowType, type ProcessResult, type RunProcessArgs } from "./host-contract.js";
import { assertNever } from "./host-machine.js";
import { isAbsent, lastRunOf, takesNothing } from "./not-found.js";
import {
  commandRecordWorkflowId,
  deliveryUpdateId,
  deploymentWorkflowId,
  emitUpdateId,
  keyShardWorkflowId,
  keyedLookup,
  keyedRegistration,
  populationIngressWorkflowId,
  processInstanceWorkflowId,
  registrationUpdateId,
  registryShardWorkflowId,
  settledRecordWorkflowId,
  startUpdateId,
  verdictUpdateId,
} from "./population-address.js";
import { AnswerLostError, PopulationClient, readCommandRecord } from "./population-client.js";
import {
  commandRecordWorkflowType,
  deploymentWorkflowType,
  emitWakeMs,
  keyShardWorkflowType,
  registryShardWorkflowType,
  settledRecordWorkflowType,
  type CommandRecordArgs,
  type DeploymentArgs,
  type EmitRequest,
  type HeldIntents,
  type IntentsRequest,
  type KeyShardArgs,
  type PopulationActivities,
  type PopulationIngressArgs,
  type PopulationStartAnswer,
  type RegistryShardArgs,
  type ReceiverUnanswered,
  type Handed,
  type IdentifiedRegistration,
  type RegistrationRequest,
  type OwedEmit,
  type OwesEarlier,
  type ScanRequest,
  type ShardRequest,
  type SettledRecordArgs,
  type Told,
  type SnapshotRequest,
  type TimerFiringRequest,
} from "./population-contract.js";
import { askByShard, keyShardOf, type NewestVersion } from "./population-keys.js";
import { Silences, type Silence, type Silent } from "./population-silent.js";
import { isLost, isOpen, type AtShard, type LostShard, type ShardName } from "./population-shards.js";
import { areRecords, isCount, isRecord, type NotingAttempt } from "./population-attempt.js";
import { firstReceiver, isClosingPlace } from "./population-closing.js";
import { PopulationGoneError } from "./population-gone.js";
import { deploymentLostCode, withLost, type AskedDeployments } from "./population-lost.js";
import { registryCapacity, type IdentityEntry, type RegistryLookup, type WaitAddress } from "./population-registry.js";
import { expandStrings } from "./wire-codec.js";
import { PageFill, type Gathered, type PackedChainSignals, type ScanCursor, type ScanPage } from "./population-scan.js";
import { isSnapshotPlace, snapshotPage, type SnapshotPage, type SnapshotPlace } from "./population-snapshot.js";
import { CapacityBound, capacityCode, instanceTaskTimeout, readPages } from "./capacity.js";
import { answerIn } from "./chain-candidate.js";
import { populationPort, readFailure } from "./population-port.js";
import { TimerVerdictKind, type JsonValue, type ReachOutcome } from "./port.js";
import { populationStartMemo } from "./process-port.js";
import { awaitsRebuild } from "./rebuild-gate.js";
import type { HistoryPlace, ReadPlaces } from "./run-history.js";
import { judgedDeployment } from "./run-verdict.js";
import { timerDates } from "./timer-dates.js";
import { resendingSkipped } from "./skipped-update.js";
import { updatesSpent } from "./transmissions.js";
import {
  deploymentConditionalStartsQuery,
  deploymentMessageStartsQuery,
  deploymentProgramQuery,
  deploymentSignalStartsQuery,
  deploymentSummaryQuery,
  earlierEmitsWait,
  emitSettledSignal,
  emitWakeUpdate,
  keyShardNewestQuery,
  keyShardReadQuery,
  keyShardRequestQuery,
  keyShardRoomQuery,
  keyShardWriteUpdate,
  openShardUpdate,
  pendingIntentsQuery,
  populationDeliverUpdate,
  populationEmitUpdate,
  populationMessageQuery,
  populationRegisterUpdate,
  populationSignalQuery,
  populationStartOutcomeQuery,
  populationStartedUpdate,
  registrationRefusedSignal,
  registrationUnknown,
  registrationVerdictUpdate,
  recordedAnswerQuery,
  registryIdentityLookupQuery,
  registryLookupQuery,
  registryRegisterUpdate,
  DeliveryRefusal,
  deliveryRefusal,
  shardOpenedQuery,
  OnceSpent,
  populationUpdates,
  type PopulationUpdate,
} from "./protocol.js";

type Ingress = (args: PopulationIngressArgs) => Promise<void>;

/**
 * What an Update of the chain or shard `workflowId` answers, or a Query that asks open ones only; `null` when it does not exist
 * or takes nothing any more, as it says itself or the server does (`takesNothing`). Any other failure is transport's, which
 * Temporal retries.
 */
async function unlessGone<T>(client: Client, workflowId: string, call: () => Promise<T>): Promise<T | null> {
  try {
    return await call();
  } catch (error) {
    if (isRejection(error) || await takesNothing(client, workflowId, error)) return null;
    throw error;
  }
}

/**
 * The pauses, in milliseconds, before a delivery is sent again to a Run that is about to go on in the next one (`DeliveryRefusal.GoesOn`),
 * which takes it. The whole population waits meanwhile, since what the Run still waits for, a registration or a hand-off, may
 * not be answered either: 1.75 s at most for one delivery beside the calls, and `goingOnPausedMs` for all of one command. The
 * Runs of its other receivers go on during the same pauses, so a command for many needs few of them.
 */
const goingOnPausesMs: readonly number[] = [250, 500, 1_000];
const goingOnPausedMs = 10_000;

/**
 * What a refusal tells that a delivery came to, or, where this version cannot read it, a failure with the refusal's code. Only
 * what was read is handed on: the ingress records it, and a shape that its Workflow Task fails for would stop everybody.
 */
const refusedOutcome = ({ message, details }: ApplicationFailure): ReachOutcome => {
  const told = details?.[0];
  if (isRecord(told) && told["kind"] === "skipped") return { kind: "skipped" };
  const failure = isRecord(told) && told["kind"] === "failed" ? readFailure(told["failure"]) : null;
  if (failure === null) return { kind: "failed", failure: populationPort.capacityFailure(message) };
  const deploymentId = (told as Readonly<Record<string, unknown>>)["deploymentId"];
  return { kind: "failed", failure, ...isCount(deploymentId) ? { deploymentId } : {} };
};

/** `outcome`, told to the Worker's log where a full instance is its cause. The code there says which mark was passed; a person is told the same of each. */
const logged = (workflowId: string, outcome: ReachOutcome): ReachOutcome => {
  const code = outcome.kind === "failed" ? populationPort.failureCode(outcome.failure) : null;
  if (code !== null && deliveryRefusal(code) === DeliveryRefusal.Full) Context.current().log.warn("a full instance refused a Message or a Signal", { workflowId, code });
  return outcome;
};

/** The hand-off that a refusal names (`DeliveryRefusal.OwesEarlier`), `null` where this version cannot read it. */
const owedEmit = ({ details }: ApplicationFailure): OwedEmit | null => {
  const named = details?.[0];
  if (!isRecord(named)) return null;
  const { revision, commandId, count } = named;
  return isCount(revision) && typeof commandId === "string" && isCount(count) ? { revision, commandId, count } : null;
};

/**
 * What `send`, which sends a chain the Update `update`, answers, or what its sender goes by where the chain's Run had taken
 * its last Update (`populationUpdates`): the server refuses every repeat too, for as long as that Run lasts.
 */
async function unlessSpent<T, U extends PopulationUpdate>(update: U, send: () => Promise<T>): Promise<T | (typeof populationUpdates)[U]> {
  try {
    return await send();
  } catch (error) {
    if (updatesSpent(error)) return populationUpdates[update];
    throw error;
  }
}

/** What `read` tells of the chain `workflowId`, closed or not, `null` only when the server holds none (`isAbsent`). */
async function unlessAbsent<T>(client: Client, workflowId: string, read: () => Promise<T>): Promise<T | null> {
  try {
    return await read();
  } catch (error) {
    if (await isAbsent(client, workflowId, error)) return null;
    throw error;
  }
}

const isRejection = (error: unknown): error is WorkflowUpdateFailedError & { readonly cause: ApplicationFailure } =>
  error instanceof WorkflowUpdateFailedError && error.cause instanceof ApplicationFailure && error.cause.type === rejectionType;

/**
 * Whether `error` is what a Run leaves an Update it accepted and had not finished when it closed, which every repeat of the
 * Update's ID is told as well (Server 1.31.2, `service/history/workflow/update/registry.go` 205-220,
 * `errors_failures.go` 27-35): the server's own failure, or its handler's cancellation. A handler may be cancelled in a Run
 * that goes on, so only a chain shown closed for good makes that one final. Any other failure of an Update is no evidence
 * that its Run closed.
 */
async function closedUnfinished(handle: WorkflowHandle, error: unknown): Promise<boolean> {
  if (!(error instanceof WorkflowUpdateFailedError)) return false;
  if (error.cause instanceof ApplicationFailure) return error.cause.type === "AcceptedUpdateCompletedWorkflow";
  return error.cause instanceof CancelledFailure && closedForGood[(await handle.describe()).status.code];
}

/**
 * Beside each Worker's client the one that asks open chains only, over the same connection and with the same options. The
 * SDK takes the condition for a whole client, and every other read of a chain wants a closed one's history too.
 */
const openChainClients = new WeakMap<WorkflowClient, WorkflowClient>();

function openChains({ workflow }: Client): WorkflowClient {
  const held = openChainClients.get(workflow);
  if (held !== undefined) return held;
  const made = new WorkflowClient({ ...workflow.options, connection: workflow.connection, queryRejectCondition: "NOT_OPEN" });
  openChainClients.set(workflow, made);
  return made;
}

/**
 * A question to the chain or shard `workflowId`, `null` when it is gone or closed: a closed Run takes no delivery, whatever
 * the state it stopped at says of its waits, and the registry holds one that closed from outside for ever. The server
 * judges that before anything else, so it needs no Worker and answers for a Run that closed before its first Workflow
 * Task too, whose Queries fail for good (Server 1.31.2, `service/history/api/queryworkflow/api.go` 91-119). A Run that
 * continued as new between the server's look for the current one and its judgement is asked again by the Activity's retry.
 */
async function askOpenChain<Answer, Args extends unknown[]>(client: Client, workflowId: string, query: QueryDefinition<Answer, Args>,
  ...args: Args): Promise<Answer | null> {
  try {
    return await unlessGone(client, workflowId, () => openChains(client).getHandle(workflowId).query(query, ...args));
  } catch (error) {
    if (error instanceof QueryRejectedError && closedForGood[error.status]) return null;
    throw error;
  }
}

/**
 * The population's ingress. A chain belongs to a population only once its deployment registered there, which started
 * the ingress, so a chain's Update never starts one.
 */
function ingress(client: Client, population: string) {
  return client.workflow.getHandle<Ingress>(populationIngressWorkflowId(population));
}

type ScanAction = ScanRequest["action"];
type RegistryShard = (args: RegistryShardArgs) => Promise<void>;
type KeyShard = (args: KeyShardArgs) => Promise<void>;

const shardWorkflowId = ({ population, kind, shard }: ShardRequest): string =>
  kind === "registry" ? registryShardWorkflowId(population, shard) : keyShardWorkflowId(population, shard);

/**
 * What `call` brings from the shard, or that it is lost: it ended or is missing, which is refused before anything else, or
 * the one there is not open (`population-shards.ts`), whose Queries answer `null`. Any failure of a Query is transport's.
 */
async function atShard<T>(client: Client, workflowId: string, { kind, shard }: ShardName, call: () => Promise<T | null>): Promise<T | LostShard> {
  return await unlessGone(client, workflowId, call) ?? { lostShard: { kind, shard } };
}

/**
 * A shard's answer to `query`, or that it is lost. One that ended would still answer truthfully what it held, but only an
 * open one is asked: a population that went on answering could use up the time in which its operator can bring it back.
 */
function askShard<Answer, Args extends unknown[]>(client: Client, population: string, name: ShardName,
  query: QueryDefinition<Answer | null, Args>, ...args: Args): Promise<Answer | LostShard> {
  const workflowId = shardWorkflowId({ population, ...name });
  return answeredBy(workflowId, () => atShard(client, workflowId, name, () => askOpenChain(client, workflowId, query, ...args)));
}

/**
 * The gRPC statuses of a call that got no answer, which says nothing of the Workflow it asked ([status codes](https://grpc.github.io/grpc/core/md_doc_statuscodes.html)):
 * DEADLINE_EXCEEDED where the server told it, and CANCELLED where the transport of the Worker's own connection was first
 * (tonic, `find_status_in_source_chain`, "Timeout expired"). Core's tests take both (SDK 1.27.0, `client_tests.rs`,
 * `per_call_timeout_respected_one_call`). Nobody cancels a call here: an attempt that ends lets its calls run. CANCELLED also
 * comes of a connection that was closed under the call (GOAWAY), once Core's own retries are over (`client/src/retry.rs`).
 * And RESOURCE_EXHAUSTED: while a Workflow has a Task open the server holds one Query for it and refuses the next one
 * (`ErrConsistentQueryBufferExceeded`), so whoever else reads a slow instance, as an open page does, has the look refused.
 */
const grpcUnanswered: readonly number[] = [1, 4, 8];

/** Whether a call ended with `failure` only because its time was over or the server had no room for it. */
function ranOut(failure: unknown): boolean {
  for (let cause = failure; cause instanceof Error; cause = cause.cause) if (isGrpcServiceError(cause)) return grpcUnanswered.includes(cause.code);
  return false;
}

const registryShard = (shard: number): ShardName => ({ kind: "registry", shard });
const keyShard = (shard: number): ShardName => ({ kind: "keys", shard });

/** Ends a scan at a shard that is lost, wherever its page stands. */
class ShardIsLost extends Error {
  constructor(readonly lost: LostShard) {
    super("a scan met a lost shard");
  }
}

function unlessLost<T>(answer: T | LostShard): T {
  if (isLost(answer)) throw new ShardIsLost(answer);
  return answer;
}

/** What `scan` answers, or the shard it found lost. */
async function lostOr<T>(scan: () => Promise<T>): Promise<AtShard<T>> {
  try {
    return await scan();
  } catch (error) {
    if (error instanceof ShardIsLost) return error.lost;
    throw error;
  }
}

/** Ends a command's scan at an instance that does not answer. */
class NoAnswerInTime extends Error {
  constructor(readonly told: ReceiverUnanswered) {
    super(`${told.unanswered} does not answer`);
  }
}

/** What `scan` answers, or the instance it ended at. */
async function unansweredOr<T>(scan: () => Promise<T>): Promise<T | ReceiverUnanswered> {
  try {
    return await scan();
  } catch (error) {
    if (error instanceof NoAnswerInTime) return error.told;
    throw error;
  }
}

const noAnswerType = "NoAnswer";

/** What `ask` answers; its failure names the Workflow asked, which the SDK's does not and an operator looks for. */
async function answeredBy<T>(workflowId: string, ask: () => Promise<T>): Promise<T> {
  try {
    return await ask();
  } catch (cause) {
    throw ApplicationFailure.create({ message: `${workflowId} did not answer: ${cause instanceof Error ? cause.message : String(cause)}`, type: noAnswerType, ...cause instanceof Error ? { cause } : {} });
  }
}

/**
 * Ends a scan whose attempt was cancelled. The attempt has settled by then (`settlingOnCancellation`), but its loop would
 * ask all the rest beside the next attempt, which begins the page again and needs the same Worker's answers.
 */
function unlessCancelled(): void {
  Context.current().cancellationSignal.throwIfAborted();
}

/** Where an attempt of a scan's page stood: the answers it gathered, the position after them, and the instance there if it did not answer. */
interface ScanPlace extends Gathered, AskedDeployments, Pick<ScanPage, "heard"> {
  readonly at: ScanCursor;
  readonly silence?: Silence;
  /** The silence the attempt before ended at, until this one asked: for whoever looks from outside (`silent-places.ts`), never for the next attempt. */
  readonly before?: Silence;
}

function isScanPlace(left: unknown): left is ScanPlace {
  return isRecord(left) && isCount(left["asked"]) && areRecords(left["chains"]) && areRecords(left["starts"]) &&
    isRecord(left["at"]) && isCount(left["at"]["shard"]) && isCount(left["at"]["deployment"]) &&
    (left["heard"] === undefined || Array.isArray(left["heard"]) && left["heard"].every(isCount)) &&
    (left["silence"] === undefined || isRecord(left["silence"]) && typeof left["silence"]["workflowId"] === "string" && isCount(left["silence"]["seenMs"]));
}

/** What `page` tells of the silent instances that answered. */
const heardBy = ({ silences: { heard } }: Pick<OpenPage, "silences">): Pick<ScanPage, "heard"> => heard.length === 0 ? {} : { heard };

/** A page under way: what it gathered, and how it leaves its place. */
interface OpenPage {
  readonly fill: PageFill;
  readonly chains: unknown[];
  readonly starts: unknown[];
  lost: AskedDeployments;
  readonly stand: (at: ScanCursor) => void;
  readonly silences: Silences;
  /** Leaves word that the instance after `at` did not answer. */
  readonly unheard: (at: ScanCursor, workflowId: string) => void;
}

function openPage({ left, leave, note }: NotingAttempt<ScanPlace>, silent: Silent): OpenPage {
  const [chains, starts] = [[...left?.chains ?? []], [...left?.starts ?? []]];
  const page: OpenPage = {
    fill: new PageFill(left), chains, starts, lost: left?.lost === undefined ? {} : { lost: left.lost },
    stand: (at) => { leave(place(at)); },
    silences: new Silences(silent, left?.heard ?? [], left?.silence ?? null, Context.current().info.currentAttemptScheduledTimestampMs, awaitsRebuild),
    unheard: (at, workflowId) => { note({ ...place(at), silence: page.silences.found(workflowId) }); },
  };
  const place = (at: ScanCursor): ScanPlace => ({ at, asked: page.fill.asked, chains: [...chains], starts: [...starts], ...page.lost, ...heardBy(page) });
  // The silence stands only once this attempt found it too: one that never came to ask the instance says nothing of it.
  if (left?.silence !== undefined) note({ ...place(left.at), before: left.silence });
  return page;
}

/**
 * Adds the answers `read` gives for the chains `lookup` finds from `at` on, shard by shard and in a shard by Workflow ID,
 * while the page takes them and may ask on, and answers the cursor past the last chain before the one the page has no room
 * for or does not ask, `null` when every chain was read. A chain answering `null` reaches nothing and stays out of the
 * page, as the driver reads only the chains a scan reaches; a shard that never opened holds no chain.
 */
async function readChains(client: Client, { population, openShards }: ScanRequest, lookup: RegistryLookup, at: ScanCursor, page: OpenPage,
  read: (workflowId: string) => Promise<unknown>): Promise<ScanCursor | null> {
  const keyed = keyedLookup(lookup);
  for (let shard = at.shard; shard < registryCapacity.shards; shard += 1) {
    if (!isOpen(openShards, shard)) continue;
    let after = shard === at.shard ? at.after : null;
    for (let more = true; more;) {
      if (page.fill.spent) return { shard, after, deployment: 0 };
      unlessCancelled();
      const found = unlessLost(await askShard(client, population, registryShard(shard), registryLookupQuery, keyed, after));
      for (let start = 0; start < found.chains.length;) {
        if (page.fill.spent) return { shard, after, deployment: 0 };
        unlessCancelled();
        const left = found.chains.slice(start);
        const at = { shard, after, deployment: 0 };
        const asked = await page.fill.ask(page.silences.together(left), read, (workflowId) => { page.unheard(at, workflowId); }).catch((error: unknown): never => {
          // A step fails by its first question alone.
          const silence = page.silences.found(left[0]!);
          throw page.silences.refuses(silence) ? new NoAnswerInTime({ unanswered: silence.workflowId, ...heardBy(page) }) : error;
        });
        for (const [workflowId, answer] of asked) {
          page.silences.answered(workflowId);
          if (answer !== null) {
            if (!page.fill.take(answer)) return { shard, after, deployment: 0 };
            page.chains.push(answer);
          }
          after = workflowId;
        }
        start += asked.length;
        // The lookup told whether the shard holds more, and the next attempt has no Workflow left to ask it once the count is reached.
        if (start < found.chains.length || found.more) page.stand({ shard, after, deployment: 0 });
      }
      more = found.more;
    }
    page.stand({ shard: shard + 1, after: null, deployment: 0 });
  }
  return null;
}

/** Adds the answers `read` gives for the named deployments from index `from` on, as `readChains` does chains', and counts those it finds lost. */
async function readDeployments(deployments: readonly number[], from: number, page: OpenPage,
  read: (deploymentId: number) => Promise<unknown>): Promise<ScanCursor | null> {
  const at = (deployment: number): ScanCursor => ({ shard: registryCapacity.shards, after: null, deployment });
  for (let start = from; start < deployments.length;) {
    if (page.fill.spent) return at(start);
    unlessCancelled();
    const asked = await page.fill.ask(deployments.slice(start), read);
    for (const [index, [deploymentId, answer]] of asked.entries()) {
      if (answer === null) page.lost = withLost(page.lost, deploymentId);
      else {
        if (!page.fill.take(answer)) return at(start + index);
        page.starts.push(answer);
      }
    }
    start += asked.length;
    page.stand(at(start));
  }
  return null;
}

type SignalScanAction = Extract<ScanAction, { readonly kind: "scanSignal" }> | SnapshotRequest["action"];

/** A chain's answer to a Signal scan, `null` when it is gone or closed, or reaches no receiver. */
async function chainSignals(client: Client, action: SignalScanAction, workflowId: string): Promise<PackedChainSignals | null> {
  const question = { address: action.address, emitter: action.emitter };
  const answered = await answeredBy(workflowId, () => askOpenChain(client, workflowId, populationSignalQuery, question));
  return answered === null || answered.instanceId === null || answered.receivers.count === 0 ? null : { workflowId, ...answered };
}

/** A deployment's answer to a Signal scan, `null` when it is lost; only a deployment whose starts the Signal reaches is read for the summary a start reads. */
async function deploymentSignals(client: Client, population: string, action: SignalScanAction, deploymentId: number) {
  const asked = await answeredBy(deploymentWorkflowId(population, deploymentId), () => askDeployment(client, population, deploymentId, async (deployment) => {
    const answered = await deployment.query(deploymentSignalStartsQuery, action.address, action.variables);
    return { deploymentId, ...answered, summary: answered.receivers.length === 0 ? null : await deployment.query(deploymentSummaryQuery) };
  }));
  return asked?.answer ?? null;
}

/** How many of the instances passed over at once the log names, each on a line of its own. */
const passedOverNamed = 10;

/**
 * Names the instances that a thrown Signal passes over in the Worker's log, the only place that names more than the last of
 * them, and counts the others. It does not name the Signal: an expression can make that name of an instance's data (CIB-EXT-0041).
 */
function logPassedOver(chains: readonly IdentityEntry[]): void {
  const { log } = Context.current();
  for (const [silentWorkflow, processInstanceId] of chains.slice(0, passedOverNamed)) {
    log.warn("an instance did not answer and was passed over: it may have missed a Signal", { silentWorkflow, processInstanceId });
  }
  const others = chains.length - passedOverNamed;
  if (others > 0) log.warn("more instances did not answer and were passed over with them, not named here", { others });
}

/** A page of a cascade's snapshot, read in the kernel's order through the registry shards' identity-ordered lookups. */
function snapshot(client: Client, request: SnapshotRequest, attempt: NotingAttempt<SnapshotPlace>): Promise<SnapshotPage> {
  const { population, action, openShards, silent = [], lately, awaitedMs } = request;
  const keyed = keyedLookup(action.lookup);
  return snapshotPage({
    shards: registryCapacity.shards,
    lookup: async (shard, after, limit) => {
      unlessCancelled();
      // A shard that never opened holds no chain.
      if (!isOpen(openShards, shard)) return { chains: [], more: false };
      return unlessLost(await askShard(client, population, registryShard(shard), registryIdentityLookupQuery, keyed, after, limit));
    },
    chain: async (workflowId) => {
      unlessCancelled();
      return chainSignals(client, action, workflowId);
    },
    deployment: async (deploymentId) => {
      unlessCancelled();
      return deploymentSignals(client, population, action, deploymentId);
    },
    ranOut,
    passesOver: logPassedOver,
    awaits: awaitsRebuild,
  }, action.deployments, request.from, request.want, attempt,
  { silent, ...lately === undefined ? {} : { lately }, ...awaitedMs === undefined ? {} : { awaitedMs }, nowMs: Context.current().info.currentAttemptScheduledTimestampMs });
}

/** The page of `action`'s answer from `from` on, the first page when `null`: the chains first, then the deployments. */
async function scan(client: Client, request: ScanRequest, attempt: NotingAttempt<ScanPlace>): Promise<ScanPage> {
  const { population, action, from } = request;
  const at = attempt.left?.at ?? from ?? { shard: 0, after: null, deployment: 0 };
  const page = openPage(attempt, request);
  /** What `read` tells of a deployment, with its summary, which a start reads; `null` when it is lost. */
  const starts = async <E extends object>(deploymentId: number, read: (deployment: WorkflowHandle) => Promise<E>) => {
    // One after the other, so that a step puts no more Queries side by side than it asks Workflows (`askedTogether`).
    const asked = await answeredBy(deploymentWorkflowId(population, deploymentId), () => askDeployment(client, population, deploymentId,
      async (deployment) => ({ ...await read(deployment), summary: await deployment.query(deploymentSummaryQuery) })));
    return asked === null ? null : { deploymentId, ...asked.answer };
  };
  const answered = (kind: ScanPage["answer"]["kind"], next: ScanCursor | null): ScanPage => {
    const { chains, starts: found, lost } = page;
    // Each kind's entries are what its own reads below answer.
    return { answer: (kind === "messageScan" ? { kind, chains } : kind === "signalScan" ? { kind, chains, starts: found, ...lost }
      : { kind, starts: found, ...lost }) as ScanPage["answer"], next };
  };
  switch (action.kind) {
    case "scanSignal":
      return answered("signalScan", await readChains(client, request, action.lookup, at, page, (workflowId) => chainSignals(client, action, workflowId)) ??
        await readDeployments(action.deployments, at.deployment, page, (deploymentId) => deploymentSignals(client, population, action, deploymentId)));
    case "scanMessage":
      return answered("messageScan", await readChains(client, request, action.lookup, at, page, async (workflowId) => {
        const scanned = await answeredBy(workflowId, () => askOpenChain(client, workflowId, populationMessageQuery, action.publication));
        return scanned === null || (scanned.kind === "receivers" && scanned.receivers.count === 0) ? null : { workflowId, scan: scanned };
      }));
    case "scanMessageStarts":
      return answered("messageStarts", await readDeployments(action.deployments, at.deployment, page, (deploymentId) =>
        starts(deploymentId, async (deployment) => ({ candidates: await deployment.query(deploymentMessageStartsQuery, action.message) }))));
    case "scanConditionalStarts":
      return answered("conditionalStarts", await readDeployments(action.deployments, at.deployment, page, (deploymentId) =>
        starts(deploymentId, async (deployment) => ({ startEvents: await deployment.query(deploymentConditionalStartsQuery) }))));
  }
}

/** The gRPC status of a request the service will never take ([status codes](https://grpc.github.io/grpc/core/md_doc_statuscodes.html)). */
const grpcInvalidArgument = 3;

/** `error` and its causes by name and message alone. */
const withoutTraces = (error: Error): Error => Object.assign(
  new Error(error.message, error.cause instanceof Error ? { cause: withoutTraces(error.cause) } : {}), { name: error.name, stack: "" });

/** Where `error` arose, without its message, which can quote a value, as that of a `SyntaxError` does. */
const arose = ({ name, message, stack = "" }: Error): readonly string[] =>
  [name, ...stack.replace(message, "").split("\n").filter((line) => /^\s+at /u.test(line)).map((line) => line.trim())];

/**
 * The failure of an Activity as Temporal is to keep it. It keeps 4 KB of one and puts another in place of a longer one, which
 * names nobody: with the traces of its causes that of `answeredBy` had 4.3 to 5.3 KB (2026-12-31). So those stay in the log.
 */
function kept(error: unknown): unknown {
  if (!(error instanceof ApplicationFailure) || error.type !== noAnswerType || !(error.cause instanceof Error)) return error;
  const causes: string[] = [];
  for (let cause: unknown = error.cause; cause instanceof Error; cause = cause.cause) causes.push(...arose(cause));
  Context.current().log.warn("where the causes of the Activity's failure arose", { causes });
  const told = ApplicationFailure.create({ message: error.message, type: noAnswerType, cause: withoutTraces(error.cause) });
  told.stack = error.stack ?? "";
  return told;
}

/**
 * A service failure that no retry cures, as a failure of the type `invalidRequestType`; any other failure unchanged. The
 * failure itself does not forbid a retry: a standing ingress has Temporal repeat it (`population-ingress.ts`). Temporal
 * answers INVALID_ARGUMENT for a request beyond its limits, such as an identifier longer than `limit.maxIDLength`, and
 * `transportRetry` would repeat it without end (Verify 43494317413). A Query so answered is not among them: the SDK's
 * client throws another error of its own for it, a failing Query handler's too (`QueryNotRegisteredError`, client 1.27.0),
 * so it is repeated until the Workflow answers. The client wraps the native connection's failure as the cause of its own,
 * so the whole cause chain is read.
 */
function failingForGood(error: unknown): never {
  for (let cause: unknown = error; cause instanceof Error; cause = cause.cause) {
    if (isGrpcServiceError(cause) && cause.code === grpcInvalidArgument) {
      throw ApplicationFailure.create({ message: cause.details || cause.message, type: invalidRequestType, cause });
    }
  }
  throw kept(error);
}

// What each read of a closed chain finds in the server's records of its last Run, `undefined` when only a replay could tell.

/** Keeps the failure of a Query in the Activity's log although the read of the chain `workflowId` was answered without it. */
const queryReplaced = (workflowId: string) => (error: unknown): void => {
  Context.current().log.warn("a closed chain answered no Query; the server's records of its last Run answer in its place", { workflowId, error });
};

/** The same of the Signals an instance threw, which its history tells whether it runs or not. */
const historyRead = (workflowId: string) => (error: unknown): void => {
  Context.current().log.warn("an instance does not say which Signals it threw; its history is read for them", { workflowId, error });
};

/** What the delivery `deliveryId` did, `null` when no Run took it. */
async function deliveryRecorded({ args, taken }: ClosedRun, deliveryId: string): Promise<ReachOutcome | null | undefined> {
  const earlier = args.kind === RunKind.Continue ? answerIn(args.carry, deliveryId) as ReachOutcome | null : null;
  if (earlier !== null) return earlier;
  const last = await taken(deliveryUpdateId(deliveryId));
  switch (last.kind) {
    case "answered": return (last.answer as Told<ReachOutcome>).outcome;
    case "unanswered": return undefined;
    case "never": return null;
  }
}

/** What the chain's population start did, `null` for a chain no population start made. */
async function startRecorded({ args, tasked, taken, startOutcome }: ClosedRun): Promise<ReachOutcome | null | undefined> {
  switch (args.kind) {
    case RunKind.Start: return null;
    case RunKind.Continue: return args.carry.startOutcome;
    case RunKind.PopulationStart: {
      // One that was handed over and never ran reached nobody, and nobody can start its identity again.
      if (!tasked) return { kind: "skipped" };
      const last = await taken(startUpdateId);
      return last.kind === "answered" ? (last.answer as Told<ReachOutcome>).outcome : startOutcome();
    }
  }
}

/**
 * The Signals the chain owes for its commit at `revision`, `null` for none. The first offer of a commit of the last Run
 * holds them. An earlier Run ended only once each of its offers was answered, so what it still owed stands in the argument. Without
 * either, as when a refused delivery told the ingress of them first (`DeliveryRefusal.OwesEarlier`), only a replay tells.
 */
async function intentsRecorded({ args, tasked, open, handOff }: ThrowingRun, revision: number, places: ReadPlaces): Promise<HeldIntents | null | undefined> {
  const carried = args.kind === RunKind.Continue ? args.carry.emits.find((owed) => owed.revision === revision) : undefined;
  if (args.kind === RunKind.Continue && carried === undefined && revision <= args.cursor.revision) return null;
  const last = await handOff(revision, places);
  if (last === "settled") return null;
  return last ?? carried?.held ?? (tasked || open ? undefined : null);
}

/** How long an attempt goes on without a word: a Worker that is lost takes at most the work since with it. */
const heartbeatMs = 5_000;

/** The type of the failure by which an attempt hands its page on, which an operator sees on a page that takes long. */
export const pageContinues = "PageContinues";

/** Whether the attempt that began at `begun` has only half its time left, of which its next step may take all (`askedTogether`). */
const halfGone = (clock: () => number, begun: number): boolean => clock() - begun >= Context.current().info.startToCloseTimeoutMs / 2;

/** Ends an attempt whose place the next one goes on from. BENIGN keeps it out of the Worker's warnings and failure metrics. */
const goesOnInNext = (): ApplicationFailure => ApplicationFailure.create({
  message: "No fault: the page takes longer than one attempt and goes on in the next where this one stands.",
  type: pageContinues, category: "BENIGN", nextRetryDelay: "100ms" });

/**
 * What `read` answers for a page, over as many attempts as it takes. An attempt ends itself once half its time is gone. One that a question's failure ends leaves its place too. A failure carries the last heartbeat to the server however shortly
 * before it another was sent (`fail_activity_task` in the Core of SDK 1.27.0, `last_heartbeat_details`), while the
 * details of an attempt that times out are those last sent, half a minute old at most.
 */
async function continued<Place, Answer>(clock: () => number, readable: (left: unknown) => left is Place,
  read: (attempt: NotingAttempt<Place>) => Promise<Answer>): Promise<Answer> {
  const context = Context.current();
  const [begun, found] = [clock(), context.info.heartbeatDetails as unknown];
  const left = readable(found) ? found : null;
  let told = -Infinity;
  let stood: Place | null = null;
  try {
    return await read({ left, note: (place) => {
      stood = place;
      if (!context.cancellationSignal.aborted) context.heartbeat(place);
    }, leave: (place) => {
      stood = place;
      unlessCancelled();
      const now = clock();
      const ends = halfGone(clock, begun);
      if (ends || now - told >= heartbeatMs) {
        context.heartbeat(place);
        told = now;
      }
      if (ends) throw goesOnInNext();
    } });
  } catch (error) {
    // A place of the right shape that this version cannot go on from would end every later attempt the same way.
    if (left !== null && error instanceof TypeError) context.heartbeat(null);
    else if (stood !== null && !context.cancellationSignal.aborted) context.heartbeat(stood);
    throw error;
  }
}

/** How far the history of an instance was read for the Signals it threw, and the instance once neither it nor its history told them, for whoever looks from outside (`silent-places.ts`). */
type IntentsPlace = Partial<HistoryPlace> & { readonly workflowId?: string; readonly seenMs?: number };

/**
 * Leaves the chain that is to confirm an input or its start for whoever asks why the ingress stands (`silent-places.ts`), from
 * the second attempt on: the first may still succeed, or have waited for a Worker. No attempt reads it.
 */
function confirming(workflowId: string): void {
  const context = Context.current();
  const { attempt, currentAttemptScheduledTimestampMs: seenMs } = context.info;
  if (attempt > 1) context.heartbeat({ workflowId, seenMs });
}

/** The places the attempts of `readPopulationIntents` leave for the next one in their heartbeats, which the server keeps. Each ends itself as a page's does (`continued`). */
function intentsPlaces(clock: () => number): ReadPlaces & { readonly left: IntentsPlace; readonly unanswered: (workflowId: string) => void } {
  const context = Context.current();
  const begun = clock();
  const { heartbeatDetails, currentAttemptScheduledTimestampMs: seenMs } = context.info;
  const left: IntentsPlace = isRecord(heartbeatDetails) ? heartbeatDetails : {};
  let place = left;
  const note = (more: IntentsPlace): void => { context.heartbeat(place = { ...place, ...more }); };
  return { left, unanswered: (workflowId) => { note({ workflowId, seenMs }); }, leave: (read) => {
    note(read);
    unlessCancelled();
    if (halfGone(clock, begun)) throw goesOnInNext();
  } };
}

function firstRunOf({ workflowId, raw }: WorkflowExecutionDescription): string {
  const firstRunId = raw.workflowExecutionInfo?.firstRunId;
  if (!firstRunId) throw new TypeError(`Temporal does not name the first Run of ${workflowId}`);
  return firstRunId;
}

/**
 * Whether the Signals of a commit are settled though their chain does not say so: it had closed by then, and only the record
 * of the settlement tells, or it closed before its next Workflow Task, and only its history does. Asked after the chain
 * itself, so nothing is missed between the two: a chain still open now was open for every settlement made before it was
 * asked. A chain Temporal removed meanwhile still owes what it told.
 */
async function settledSinceClosed(client: Client, { workflowId, revision }: IntentsRequest): Promise<boolean> {
  const last = await lastRunOf(client, workflowId);
  if (last?.closed !== true) return false;
  return await lastRunOf(client, settledRecordWorkflowId(workflowId, last.firstRunId, revision)) !== null ||
    await settledUnheard(client, workflowId, last.runId, revision);
}

/** What the chain `workflowId`, closed or not, tells of its population start, `null` when none made it. */
function recordedStart(client: Client, workflowId: string): Promise<ReachOutcome | null> {
  const handle = client.workflow.getHandle(workflowId);
  return committedBy(client, workflowId,
    async () => await readPages((from) => handle.query(populationStartOutcomeQuery, from)) as ReachOutcome | null, startRecorded, queryReplaced(workflowId));
}

/**
 * What an earlier attempt of a population start did whose deployment is lost since, so no attempt can start the instance
 * any more: its Update is sent again to the chain that attempt may have started, under the same ID, and never starts one.
 */
async function startedBefore(client: Client, workflowId: string, reach: string): Promise<Handed<PopulationStartAnswer>> {
  const handle = client.workflow.getHandle(workflowId);
  try {
    const told = await unlessSpent("populationStart", () => handle.executeUpdate(populationStartedUpdate, { args: [reach], updateId: startUpdateId }));
    if (told !== OnceSpent.Recorded) return handed(told, reach);
  } catch (error) {
    if (!isRejection(error) && !await takesNothing(client, workflowId, error) && !await closedUnfinished(handle, error)) throw error;
  }
  return ofClosed(await unlessAbsent(client, workflowId, () => recordedStart(client, workflowId)) ?? { kind: "deploymentLost" });
}

const identified = (registration: RegistrationRequest["registration"]): IdentifiedRegistration => {
  const keyed = keyedRegistration({ ...registration, addresses: expandStrings(registration.addresses) as unknown as readonly WaitAddress[] });
  return { id: registrationUpdateId(keyed), registration: keyed };
};
/** The answer to `reach`. What one to an earlier reach handed over was made then, and the chain may have withdrawn it since. */
const handed = <O>({ outcome, handOver }: Told<O>, reach: string): Handed<O> =>
  ({ outcome, registration: handOver?.reach === reach ? identified(handOver.registration) : null });
/** What a closed chain left behind of its answer: no registration, since a chain that closes on its own withdrew it before. */
const ofClosed = <O>(outcome: O): Handed<O> => ({ outcome, registration: null });

/** The Task Queue for the Workflows an Activity starts, whichever its own is. */
const engineQueue = (): string => engineQueueOf(Context.current().info.taskQueue);

/** The population a firing submits to, over the Activity's own client. */
function firingPopulation(request: TimerFiringRequest): PopulationClient {
  return new PopulationClient(Context.current().client, request.population, request.config);
}

const firingCommand = ({ commandId, deploymentId, startEvent, dueMs }: TimerFiringRequest) => ({ commandId, deploymentId, startEvent, dueMs });

/**
 * A population Activity's Update or Query waits for a Workflow task of the engine's Task Queue, which only a polling Worker
 * takes and a draining Worker no longer polls. Every population Activity therefore settles as cancelled once its
 * Worker cancels it, which a shutting-down Worker does at once (`shutdownGraceTime` defaults to 0), and abandons its
 * unanswered call: the native connection takes no abort signal
 * (`@temporalio/worker` 1.27.0 `NativeConnection.sendRequest`), so, as after a Worker crash, the abandoned call may
 * still take effect and the Activity's retry repeats it.
 */
function settlingOnCancellation(activities: PopulationActivities): PopulationActivities {
  const settling = <Request, Result>(activity: (request: Request) => Promise<Result>) =>
    (request: Request): Promise<Result> => Promise.race([activity(request).catch(failingForGood), Context.current().cancelled]);
  return {
    judgeProgram: settling(activities.judgeProgram),
    askReceivers: settling(activities.askReceivers),
    readSnapshot: settling(activities.readSnapshot),
    findFirstReceiver: settling(activities.findFirstReceiver),
    deliverInOrder: settling(activities.deliverInOrder),
    startPopulation: settling(activities.startPopulation),
    refuseRegistration: settling(activities.refuseRegistration),
    readPopulationIntents: settling(activities.readPopulationIntents),
    settlePopulationEmit: settling(activities.settlePopulationEmit),
    registerPopulation: settling(activities.registerPopulation),
    offerEmit: settling(activities.offerEmit),
    wakePopulationEmit: settling(activities.wakePopulationEmit),
    startDeployment: settling(activities.startDeployment),
    fireTimerStart: settling(activities.fireTimerStart),
    readTimerStart: settling(activities.readTimerStart),
    lookForTimerDate: settling(activities.lookForTimerDate),
    askForTimerDate: settling(activities.askForTimerDate),
    readTimerDate: settling(activities.readTimerDate),
    startShard: settling(activities.startShard),
    openShard: settling(activities.openShard),
    findShard: settling(activities.findShard),
    registerAtShard: settling(activities.registerAtShard),
    findDeploymentRequest: settling(activities.findDeploymentRequest),
    readDeployment: settling(activities.readDeployment),
    readShardRecords: settling(activities.readShardRecords),
    readNewestVersions: settling(activities.readNewestVersions),
    measureKeyShard: settling(activities.measureKeyShard),
    writeShardRecords: settling(activities.writeShardRecords),
    readCommandRecord: settling(activities.readCommandRecord),
    writeCommandRecord: settling(activities.writeCommandRecord),
  };
}

/**
 * Until when a wake may ask its chain: a second before Temporal gives the wake up, counted from when it was scheduled, so that
 * the many that no chain takes hold no place that the ingress' next Run needs. A second is left in any case, since the two
 * times are of two clocks, and a chain in memory answers within it.
 */
const wakeDeadlineMs = (scheduledMs: number, nowMs: number): number =>
  nowMs + Math.max(1_000, Math.min(scheduledMs - nowMs, 0) + emitWakeMs - 1_000);

/** The Activities; `clock` tells an attempt its time in milliseconds. */
export function createPopulationActivities(clock: () => number = () => performance.now()): PopulationActivities {
  return settlingOnCancellation({
    judgeProgram: ({ program }) => {
      // Read now: an admission reports from its process's event, where no Activity is the current one.
      const { log } = Context.current();
      return judgedDeployment(program, (given, waitMs, report) => programAdmission.admit(given, waitMs, report), (message, about) => { log.warn(message, about); });
    },
    askReceivers: (request) => unansweredOr(() => lostOr(() => continued(clock, isScanPlace, (attempt) => scan(Context.current().client, request, attempt)))),
    readSnapshot: (request) => lostOr(() => continued(clock, isSnapshotPlace, (attempt) => snapshot(Context.current().client, request, attempt))),
    findFirstReceiver: (request) => lostOr(() => continued(clock, isClosingPlace(request), (attempt) => firstReceiver(request,
      (action, from, told, page) => snapshot(Context.current().client, { population: request.population, action, from, want: 1, openShards: request.openShards, ...told }, page), attempt))),
    deliverInOrder: async (request) => {
      const { client } = Context.current();
      const delivery = { reach: request.reach, deliveryId: request.deliveryId, delivery: request.delivery, performing: request.performing };
      const handle = client.workflow.getHandle(request.workflowId);
      let paused = request.paused ?? 0;
      confirming(request.workflowId);
      // What it came to if the chain's Run takes no Update any more, or refuses it as nobody here knows, and the chain holds no record of it.
      let unrecorded: ReachOutcome = { kind: "failed", failure: populationPort.capacityFailure(capacityCode(CapacityBound.Updates)) };
      const told = await unlessGone(client, request.workflowId, () => unlessSpent("populationDeliver", async () => {
        for (let asked = 0; ; asked += 1) {
          try {
            return await handle.executeUpdate(populationDeliverUpdate, { args: [delivery], updateId: deliveryUpdateId(request.deliveryId) });
          } catch (error) {
            if (!isRejection(error)) {
              if (await closedUnfinished(handle, error)) return null;
              throw error;
            }
            const refusal = deliveryRefusal(error.cause.message);
            switch (refusal) {
              case DeliveryRefusal.OwesEarlier: {
                const emit = owedEmit(error.cause);
                return { outcome: emit === null ? refusedOutcome(error.cause) : { kind: "owes", emit } as const, handOver: null };
              }
              case DeliveryRefusal.GoesOn: {
                const pauseMs = goingOnPausesMs[asked];
                if (pauseMs === undefined || paused + pauseMs > goingOnPausedMs) return { outcome: logged(request.workflowId, refusedOutcome(error.cause)), handOver: null };
                paused += pauseMs;
                await Context.current().sleep(pauseMs);
                break;
              }
              case DeliveryRefusal.Full: return { outcome: logged(request.workflowId, refusedOutcome(error.cause)), handOver: null };
              case DeliveryRefusal.Unknown:
                unrecorded = refusedOutcome(error.cause);
                return OnceSpent.Recorded;
              default: return assertNever(refusal);
            }
          }
        }
      }));
      const pauses = paused === 0 ? {} : { paused };
      if (told !== null && told !== OnceSpent.Recorded) return { ...handed<ReachOutcome | OwesEarlier>(told, request.reach), ...pauses };
      // Temporal answers a repeated Update of a closed chain only from the Run that took it (Server 1.31.2,
      // `service/history/api/updateworkflow/api.go` 118-125; Verify 52050907871); a chain that continued as new since
      // holds the outcome in the ledger it carried, and one that closed before it answered in its last
      // Run's. A read that fails leaves that open, so it is repeated and never read as `gone`.
      const recorded = await unlessAbsent(client, request.workflowId, () => committedBy(client, request.workflowId,
        async () => await readPages((from) => handle.query(recordedAnswerQuery, request.deliveryId, from)) as ReachOutcome | null,
        (run) => deliveryRecorded(run, request.deliveryId), queryReplaced(request.workflowId)));
      return { ...ofClosed(recorded ?? (told === OnceSpent.Recorded ? logged(request.workflowId, unrecorded) : { kind: "gone" })), ...pauses };
    },
    startPopulation: async (request) => {
      const { client } = Context.current();
      const workflowId = processInstanceWorkflowId(request.population, request.instanceId);
      const held = await askDeployment(client, request.population, request.deploymentId, (deployment) => deployment.query(deploymentProgramQuery));
      if (held === null) return startedBefore(client, workflowId, request.reach);
      confirming(workflowId);
      const start = new WithStartWorkflowOperation<(args: RunProcessArgs) => Promise<ProcessResult>>(workflowType, {
        workflowId,
        taskQueue: engineQueue(),
        workflowTaskTimeout: instanceTaskTimeout,
        workflowIdConflictPolicy: "USE_EXISTING",
        workflowIdReusePolicy: "REJECT_DUPLICATE",
        args: [{
          kind: RunKind.PopulationStart, program: held.answer, config: request.config,
          population: { population: request.population, deploymentId: request.deploymentId }, request: request.request,
        }],
        memo: populationStartMemo({
          population: request.population, deploymentId: request.deploymentId, processInstanceId: request.instanceId,
        }),
      });
      try {
        const told = await unlessSpent("populationStart", () => client.workflow.executeUpdateWithStart(populationStartedUpdate,
          { args: [request.reach], startWorkflowOperation: start, updateId: startUpdateId }));
        if (told !== OnceSpent.Recorded) return handed(told, request.reach);
      } catch (error) {
        const handle = client.workflow.getHandle(workflowId);
        if (!(error instanceof WorkflowExecutionAlreadyStartedError) && !isRejection(error) && !await closedUnfinished(handle, error)) throw error;
      }
      // The instance identity started once, and its chain has closed, its Run takes no Update any more or, of a Worker of another
      // version, refuses the question, as it would each repeat (`WayIn.StartQuestion`): its recorded start answers again, and
      // a chain no population start made holds the identity whether it runs or not.
      return ofClosed(await recordedStart(client, workflowId) ?? { kind: "identityInUse" });
    },
    readPopulationIntents: async (request) => {
      const { client, info, log, cancellationSignal } = Context.current();
      const { workflowId, revision } = request;
      const handle = client.workflow.getHandle(workflowId);
      const places = intentsPlaces(clock);
      let silence: unknown;
      try {
        const told = await unlessAbsent(client, workflowId, async () => {
          const held = await thrownBy(client, { workflowId, askedMs: info.scheduledTimestampMs, reading: places.left.runId !== undefined },
            async () => {
              try {
                return await readPages((from) => handle.query(pendingIntentsQuery, revision, from)) as HeldIntents | null;
              } catch (error) {
                silence = error;
                throw error;
              }
            }, (run) => intentsRecorded(run, revision, places), historyRead(workflowId));
          return { owed: held === null || await settledSinceClosed(client, request) ? null : held };
        });
        // Nobody can read them any more, and whoever threw them went on long ago, so only this line tells of it.
        if (told === null) log.warn("Temporal holds an instance no more whose Signals were to be delivered; any not delivered before are lost", { workflowId, revision });
        return told?.owed ?? null;
      } catch (error) {
        // The Query's own failure is thrown only where the history did not tell the Signals either (`thrownBy`), so the instance alone can.
        if (error === silence && !cancellationSignal.aborted) places.unanswered(workflowId);
        throw error;
      }
    },
    settlePopulationEmit: async (request) => {
      const { client } = Context.current();
      const { workflowId, revision } = request;
      try {
        await client.workflow.getHandle(workflowId).signal(emitSettledSignal, revision);
        return;
      } catch (error) {
        if (!(error instanceof WorkflowNotFoundError)) throw error;
        // One Temporal holds no more owes nothing, since nobody can read its Signals again.
        const last = await lastRunOf(client, workflowId);
        if (last === null) return;
        // It runs after all, or got another Run meanwhile, by a Reset, which the repeat of this attempt tells.
        if (!last.closed) throw error;
        try {
          await client.workflow.start<(args: SettledRecordArgs) => Promise<void>>(settledRecordWorkflowType, {
            workflowId: settledRecordWorkflowId(workflowId, last.firstRunId, revision), taskQueue: engineQueue(),
            workflowIdReusePolicy: "REJECT_DUPLICATE", args: [{ workflowId, revision, firstRunId: last.firstRunId }],
          });
        } catch (standing) {
          if (!(standing instanceof WorkflowExecutionAlreadyStartedError)) throw standing;
        }
      }
    },
    registerPopulation: async (request) => {
      const { client } = Context.current();
      const { id, registration } = identified(request.registration);
      const { workflowId, processInstanceId, revision } = registration;
      const handle = ingress(client, request.population);
      if (request.reach !== null) {
        const named = { reach: request.reach, id, workflowId, processInstanceId, revision };
        try {
          return await handle.executeUpdate(registrationVerdictUpdate, { args: [named], updateId: verdictUpdateId(id) });
        } catch (error) {
          if (!isRejection(error) || error.cause.message !== registrationUnknown) throw error;
        }
      }
      return handle.executeUpdate(populationRegisterUpdate, { args: [registration], updateId: id });
    },
    refuseRegistration: async (request) => {
      const { client } = Context.current();
      await unlessGone(client, request.workflowId, () => client.workflow.getHandle(request.workflowId).signal(registrationRefusedSignal, request.refusal));
    },
    // While the ingress continues as new its validator rejects an emit, which fails this attempt as transport does, so
    // the retry reaches the next Run.
    offerEmit: async ({ population, reference, behind, handedBack }) => {
      try {
        return await ingress(Context.current().client, population)
          .executeUpdate(populationEmitUpdate, { args: [{ reference, behind }], updateId: emitUpdateId(reference, handedBack) });
      } catch (error) {
        if (isRejection(error) && error.cause.message === earlierEmitsWait) return { kind: "earlierFirst" };
        throw error;
      }
    },
    wakePopulationEmit: async (request) => {
      const { client, info } = Context.current();
      // Temporal gives it no second attempt (`kindly` in `population-ingress.ts`), which would send a skipped one again.
      await client.withDeadline(wakeDeadlineMs(info.currentAttemptScheduledTimestampMs, Date.now()), () =>
        unlessGone(client, request.workflowId, () => unlessSpent("emitWake", () => resendingSkipped(() => client.workflow.getHandle(request.workflowId)
          .executeUpdate(emitWakeUpdate, { args: [request.wake] })))));
    },
    startDeployment: async (request) => {
      const { client } = Context.current();
      const args: DeploymentArgs = {
        population: request.population, deploymentId: request.deploymentId, label: request.label, program: request.program, summary: request.summary,
      };
      try {
        await client.workflow.start<(args: DeploymentArgs) => Promise<void>>(deploymentWorkflowType, {
          workflowId: deploymentWorkflowId(request.population, request.deploymentId), taskQueue: engineQueue(),
          workflowIdConflictPolicy: "USE_EXISTING", args: [args],
        });
      } catch (error) {
        if (!(error instanceof WorkflowExecutionAlreadyStartedError)) throw error;
      }
    },
    startShard: async (request) => {
      const { client } = Context.current();
      const workflowId = shardWorkflowId(request);
      try {
        await client.workflow.start<RegistryShard | KeyShard>(request.kind === "registry" ? registryShardWorkflowType : keyShardWorkflowType, {
          workflowId, taskQueue: engineQueue(), args: [{ population: request.population, shard: request.shard, carried: null }],
        });
      } catch (error) {
        if (!(error instanceof WorkflowExecutionAlreadyStartedError)) throw error;
      }
      // A start tells the present Run of one that runs already, which may have continued as new.
      return firstRunOf(await client.workflow.getHandle(workflowId).describe());
    },
    openShard: async (request) => {
      const { client } = Context.current();
      const workflowId = shardWorkflowId(request);
      return await unlessGone(client, workflowId, async () => {
        await client.workflow.getHandle(workflowId).executeUpdate(openShardUpdate, { args: [request.firstRunId], updateId: `open:${request.firstRunId}` });
        return true;
      }) ?? false;
    },
    findShard: async (request) => {
      const workflowId = shardWorkflowId(request);
      if (await askOpenChain(Context.current().client, workflowId, shardOpenedQuery) === true) return;
      throw new Error(`the ${request.kind} shard ${String(request.shard)} of population ${request.population} is lost: no Workflow ${workflowId} runs that its ingress opened; ` +
        "one that ended comes back by a Reset to its last Workflow Task that leaves no Update out, but only while Temporal retains it: afterwards the population stands for good");
    },
    registerAtShard: async (request) => {
      const { client } = Context.current();
      const workflowId = registryShardWorkflowId(request.population, request.shard);
      return answeredBy(workflowId, () => atShard(client, workflowId, registryShard(request.shard), () => client.workflow
        .getHandle(workflowId).executeUpdate(registryRegisterUpdate, {
          args: [{ registration: request.registration, admitsNew: request.admitsNew, keyRoom: request.keyRoom }],
          updateId: registrationUpdateId(request.registration),
        })));
    },
    findDeploymentRequest: async (request) => {
      const found = await askShard(Context.current().client, request.population, keyShard(keyShardOf("request", request.deploymentRequestId)),
        keyShardRequestQuery, request.deploymentRequestId);
      return isLost(found) ? found : found.record;
    },
    readDeployment: async (request) => (await answeredBy(deploymentWorkflowId(request.population, request.deploymentId), () =>
      askDeployment(Context.current().client, request.population, request.deploymentId, (deployment) => deployment.query(deploymentSummaryQuery))))?.answer ?? null,
    readShardRecords: async (request) => askShard(Context.current().client, request.population, keyShard(request.shard), keyShardReadQuery, request.ask),
    readNewestVersions: async ({ population, keys }) => {
      const found = await Promise.all(askByShard({ keys, names: [] }, keyShardOf)
        .map(([shard, asked]) => askShard(Context.current().client, population, keyShard(shard), keyShardNewestQuery, asked.keys)));
      return found.find(isLost) ?? (found as readonly (readonly NewestVersion[])[]).flat();
    },
    measureKeyShard: async (request) => {
      const found = await askShard(Context.current().client, request.population, keyShard(request.shard), keyShardRoomQuery, request.writes);
      return isLost(found) ? found : found.refused;
    },
    writeShardRecords: async (request) => {
      const { client } = Context.current();
      const workflowId = keyShardWorkflowId(request.population, request.shard);
      // Boxed, so that `null`, by which the shard took the records, is not read as gone.
      const written = await answeredBy(workflowId, () => atShard(client, workflowId, keyShard(request.shard), async () => ({ refused: await client.workflow
        .getHandle(workflowId).executeUpdate(keyShardWriteUpdate, { args: [request.writes] }) })));
      return isLost(written) ? written : written.refused;
    },
    readCommandRecord: async (request) => readCommandRecord(Context.current().client, request.population, request.commandId),
    writeCommandRecord: async ({ population, record }) => {
      const { client } = Context.current();
      try {
        await client.workflow.start<(args: CommandRecordArgs) => Promise<void>>(commandRecordWorkflowType, {
          workflowId: commandRecordWorkflowId(population, record.answer.commandId), taskQueue: engineQueue(),
          workflowIdReusePolicy: "REJECT_DUPLICATE", args: [{ population, record }],
        });
        return record;
      } catch (error) {
        if (!(error instanceof WorkflowExecutionAlreadyStartedError)) throw error;
      }
      // Whoever wrote it (`PopulationActivities.writeCommandRecord`), it stands.
      const standing = await readCommandRecord(client, population, record.answer.commandId);
      if (standing === null) throw new Error("the command's record was removed since it refused this write");
      return standing;
    },
    fireTimerStart: async (request) => {
      const outcome = await firingPopulation(request).submit("timerStart", firingCommand(request));
      if (!("refused" in outcome)) return outcome;
      // The client throws a refusal that ends by itself (`NotTakenError`), which Temporal retries; this one answers every
      // retry alike.
      throw ApplicationFailure.create({ message: outcome.refused, type: "PopulationRefused", nonRetryable: true });
    },
    readTimerStart: async (request) => {
      try {
        const answer = await firingPopulation(request).answered("timerStart", firingCommand(request), request.reads);
        return answer === null ? { kind: "pending" } : { kind: "answered", answer };
      } catch (error) {
        if (!(error instanceof AnswerLostError)) throw error;
        throw ApplicationFailure.create({ message: error.message, type: "PopulationAnswerLost", nonRetryable: true });
      }
    },
    lookForTimerDate: async ({ look, ...name }) => {
      const read = await answeredBy(deploymentWorkflowId(name.population, name.deploymentId), () =>
        askDeployment(Context.current().client, name.population, name.deploymentId, (deployment) => deployment.query(deploymentSummaryQuery)));
      return read === null ? { lacks: deploymentLostCode } : timerDates(populationPort, read.answer, name, look);
    },
    askForTimerDate: async (request) => {
      const population = firingPopulation(request);
      const outcome = await population.submit("timerStart", firingCommand(request)).catch(async (error: unknown) => {
        if (!(error instanceof PopulationGoneError)) throw error;
        // An attempt before this one may have been answered, whose record outlives the ingress.
        const answer = await population.recordedAnswer("timerStart", firingCommand(request));
        return answer === null ? { gone: error.code } : { kind: "answered" as const, answer };
      });
      if ("gone" in outcome) return { kind: TimerVerdictKind.Gone, code: outcome.gone };
      if ("refused" in outcome) return { kind: TimerVerdictKind.Refused, code: outcome.refused };
      return outcome.kind === "pending" ? outcome : populationPort.timerVerdict(outcome.answer.resolution);
    },
    readTimerDate: async (request) => {
      try {
        const answer = await firingPopulation(request).answered("timerStart", firingCommand(request), request.reads);
        return answer === null ? { kind: "pending" } : populationPort.timerVerdict(answer.resolution);
      } catch (error) {
        if (!(error instanceof AnswerLostError)) throw error;
        return { kind: TimerVerdictKind.AnswerLost };
      }
    },
  });
}
