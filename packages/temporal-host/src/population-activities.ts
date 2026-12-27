/**
 * The population Activities: each transports one ingress action to the chains or deployments it names, or one chain's
 * registration or emit to the ingress, and retries transport failures only. A chain or Workflow that no longer exists
 * is an answer (`gone`, `null`), never a retry, and a request the service refuses as invalid fails for good.
 */
import { ApplicationFailure, Context } from "@temporalio/activity";
import {
  WithStartWorkflowOperation,
  WorkflowExecutionAlreadyStartedError,
  WorkflowNotFoundError,
  WorkflowUpdateFailedError,
  isGrpcServiceError,
  type Client,
} from "@temporalio/client";

import { RunKind, rejectionType, workflowType, type ProcessResult, type RunProcessArgs } from "./host-contract.js";
import {
  correlationKeyDigest,
  deliveryUpdateId,
  deploymentWorkflowId,
  emitUpdateId,
  keyShardWorkflowId,
  keyedLookup,
  keyedRegistration,
  populationIngressWorkflowId,
  processInstanceWorkflowId,
  registrationUpdateId,
  registryShardOf,
  registryShardWorkflowId,
} from "./population-address.js";
import { AnswerLostError, PopulationClient } from "./population-client.js";
import {
  deploymentWorkflowType,
  keyShardWorkflowType,
  registryShardWorkflowType,
  type DeploymentArgs,
  type HeldIntents,
  type KeyShardArgs,
  type PopulationActivities,
  type PopulationIngressArgs,
  type RegistryShardArgs,
  type ScanRequest,
  type SnapshotRequest,
  type TimerFiringRequest,
} from "./population-contract.js";
import { emptyKeyShard, keyShardOf, keyShardRoom, noRecords } from "./population-keys.js";
import { registryCapacity, type RegistryLookup, type WaitAddress } from "./population-registry.js";
import { expandStrings, fromWire } from "./wire-codec.js";
import { PageFill, type PackedChainSignals, type PackedMessageScan, type ScanCursor, type ScanPage } from "./population-scan.js";
import { snapshotPage, type SnapshotPage } from "./population-snapshot.js";
import { readPages } from "./capacity.js";
import type { JsonValue, ReachOutcome } from "./port.js";
import { populationStartMemo } from "./process-port.js";
import {
  deploymentConditionalStartsQuery,
  deploymentMessageStartsQuery,
  deploymentProgramQuery,
  deploymentSignalStartsQuery,
  deploymentSummaryQuery,
  emitSettledUpdate,
  emitWakeUpdate,
  keyShardReadQuery,
  keyShardRequestQuery,
  keyShardRoomQuery,
  keyShardWriteUpdate,
  pendingIntentsQuery,
  populationDeliverUpdate,
  populationEmitUpdate,
  populationMessageQuery,
  populationRegisterUpdate,
  populationSignalQuery,
  populationDeliveryOutcomeQuery,
  populationStartOutcomeQuery,
  populationStartedUpdate,
  registryIdentityLookupQuery,
  registryLookupQuery,
  registryRegisterUpdate,
} from "./protocol.js";

type Ingress = (args: PopulationIngressArgs) => Promise<void>;

/**
 * `null` when the Workflow `read` addresses does not exist or refuses it as closed; any other failure is transport's,
 * which Temporal retries.
 */
async function unlessGone<T>(read: () => Promise<T>): Promise<T | null> {
  try {
    return await read();
  } catch (error) {
    if (error instanceof WorkflowNotFoundError) return null;
    if (error instanceof WorkflowUpdateFailedError && error.cause instanceof ApplicationFailure &&
        error.cause.type === rejectionType) {
      return null;
    }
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

function keyShardHandle(client: Client, population: string, shard: number) {
  return client.workflow.getHandle<KeyShard>(keyShardWorkflowId(population, shard));
}

function shardHandle(client: Client, population: string, shard: number) {
  return client.workflow.getHandle<RegistryShard>(registryShardWorkflowId(population, shard));
}

/** The registry shard `key` spreads to, started if none runs, for an Update. */
function shardStart(client: Client, population: string, key: string, taskQueue: string): WithStartWorkflowOperation<RegistryShard> {
  const shard = registryShardOf(key, registryCapacity.shards);
  return new WithStartWorkflowOperation<RegistryShard>(registryShardWorkflowType, {
    workflowId: registryShardWorkflowId(population, shard), taskQueue, workflowIdConflictPolicy: "USE_EXISTING",
    args: [{ population, shard, carried: null }],
  });
}

/**
 * The answers `read` gives for the chains `lookup` finds from `at` on, shard by shard and in a shard by Workflow ID, while
 * `fill` takes them, and the cursor past the last chain before the one the page has no room for, `null` when every chain
 * joined. A chain answering `null` reaches nothing and stays out of the page, as the driver reads only the chains a scan
 * reaches; a shard that never started holds no chain.
 */
async function chainPage<E>(client: Client, population: string, lookup: RegistryLookup, at: ScanCursor, fill: PageFill,
  read: (workflowId: string) => Promise<E | null>): Promise<readonly [readonly E[], ScanCursor | null]> {
  const entries: E[] = [];
  const keyed = keyedLookup(lookup);
  for (let shard = at.shard; shard < registryCapacity.shards; shard += 1) {
    const handle = shardHandle(client, population, shard);
    let after = shard === at.shard ? at.after : null;
    for (let more = true; more;) {
      const page = await unlessGone(() => handle.query(registryLookupQuery, keyed, after));
      if (page === null) break;
      const answers = await Promise.all(page.chains.map(read));
      for (const [index, answer] of answers.entries()) {
        if (answer !== null) {
          if (!fill.take(answer)) return [entries, { shard, after, deployment: 0 }];
          entries.push(answer);
        }
        after = page.chains[index]!;
      }
      more = page.more;
    }
  }
  return [entries, null];
}

/** The answers `read` gives for the named deployments from index `from` on, as `chainPage` takes chains'. */
async function deploymentPage<E>(deployments: readonly number[], from: number, fill: PageFill,
  read: (deploymentId: number) => Promise<E>): Promise<readonly [readonly E[], ScanCursor | null]> {
  const entries: E[] = [];
  for (let start = from; start < deployments.length; start += registryCapacity.pageEntries) {
    const answers = await Promise.all(deployments.slice(start, start + registryCapacity.pageEntries).map(read));
    for (const [index, answer] of answers.entries()) {
      if (!fill.take(answer)) return [entries, { shard: registryCapacity.shards, after: null, deployment: start + index }];
      entries.push(answer);
    }
  }
  return [entries, null];
}

/**
 * Probe branch: how a Message scan reads. `null` is today's scan. Otherwise the shards the ingress counts as holding
 * somebody are read `shardsAtOnce` at a time, with the publication's key when `filter`, and then the chains found are
 * asked `questionsAtOnce` at a time. Its answer names at most two receivers and one refusal, as the round of the design
 * does: two receivers make the publication ambiguous whoever else answers.
 */
export interface MessageScanVariant {
  readonly filter: boolean;
  readonly shardsAtOnce: number;
  readonly questionsAtOnce: number;
}
export const messageScan: { variant: MessageScanVariant | null } = { variant: null };

/** `work` over `items`, `atOnce` of them under way at a time, the results in the items' order. */
async function pooled<T, R>(items: readonly T[], atOnce: number, work: (item: T) => Promise<R>): Promise<readonly R[]> {
  const results = new Array<R>(items.length);
  let next = 0;
  await Promise.all(Array.from({ length: Math.min(atOnce, items.length) }, async () => {
    while (next < items.length) {
      const at = next++;
      results[at] = await work(items[at]!);
    }
  }));
  return results;
}

/** The digest of the one String a publication's only criterion expects of a process variable, `null` for any other form. */
function carriedKey(publication: JsonValue): string | null {
  const { criteria } = fromWire(publication) as Readonly<{ criteria: readonly Readonly<{
    target: Readonly<{ tag: string; name?: string }>; expected: Readonly<{ tag: string; value?: unknown }> }>[] }>;
  const [only, ...others] = criteria;
  return only === undefined || others.length > 0 || only.target.tag !== "processVariable" || only.target.name === undefined ||
    only.expected.tag !== "string" ? null : correlationKeyDigest({ key: only.target.name, value: String(only.expected.value) });
}

async function variantScan(client: Client, request: ScanRequest, action: Extract<ScanAction, { readonly kind: "scanMessage" }>,
  variant: MessageScanVariant): Promise<ScanPage> {
  const carries = variant.filter ? carriedKey(action.publication) : null;
  const keyed = { ...keyedLookup(action.lookup), ...(carries === null ? {} : { carries }) };
  const lists = await pooled(request.holding ?? [], variant.shardsAtOnce, async (shard) => {
    const handle = shardHandle(client, request.population, shard);
    const chains: string[] = [];
    for (let more = true; more;) {
      const page = await unlessGone(() => handle.query(registryLookupQuery, keyed, chains.at(-1) ?? null));
      if (page === null) throw new Error(`shard ${String(shard)} is counted as holding somebody and does not exist`);
      chains.push(...page.chains);
      more = page.more;
    }
    return chains;
  });
  const answers = await pooled(lists.flat(), variant.questionsAtOnce, async (workflowId) =>
    ({ workflowId, scan: await unlessGone(() => client.workflow.getHandle(workflowId).query(populationMessageQuery, action.publication)) }));
  const chains: { readonly workflowId: string; readonly scan: PackedMessageScan }[] = [];
  let receivers = 0;
  let refusal: { readonly workflowId: string; readonly scan: Extract<PackedMessageScan, { readonly kind: "refused" }> } | null = null;
  for (const { workflowId, scan: answered } of answers) {
    if (answered === null) continue;
    if (answered.kind === "refused") {
      if (refusal === null || answered.refusal.code < refusal.scan.refusal.code) refusal = { workflowId, scan: answered };
    } else if (answered.receivers.count > 0 && receivers < 2) {
      receivers += answered.receivers.count;
      chains.push({ workflowId, scan: answered });
    }
  }
  return { answer: { kind: "messageScan", chains: refusal === null ? chains : [...chains, refusal] }, next: null };
}

type SignalScanAction = Extract<ScanAction, { readonly kind: "scanSignal" }> | SnapshotRequest["action"];

/** A chain's answer to a Signal scan, `null` when it is gone or reaches no receiver. */
async function chainSignals(client: Client, action: SignalScanAction, workflowId: string): Promise<PackedChainSignals | null> {
  const question = { address: action.address, emitter: action.emitter };
  const answered = await unlessGone(() => client.workflow.getHandle(workflowId).query(populationSignalQuery, question));
  return answered === null || answered.instanceId === null || answered.receivers.count === 0 ? null : { workflowId, ...answered };
}

/** A deployment's answer to a Signal scan; only a deployment whose starts the Signal reaches is read for the summary a start reads. */
async function deploymentSignals(client: Client, population: string, action: SignalScanAction, deploymentId: number) {
  const handle = client.workflow.getHandle(deploymentWorkflowId(population, deploymentId));
  const answered = await handle.query(deploymentSignalStartsQuery, action.address, action.variables);
  const summary = answered.receivers.length === 0 ? null : await handle.query(deploymentSummaryQuery);
  return { deploymentId, ...answered, summary };
}

/** A page of a cascade's snapshot, read in the kernel's order through the registry shards' identity-ordered lookups. */
function snapshot(client: Client, request: SnapshotRequest): Promise<SnapshotPage> {
  const { population, action } = request;
  const keyed = keyedLookup(action.lookup);
  return snapshotPage({
    shards: registryCapacity.shards,
    // A shard that never started holds no chain.
    lookup: async (shard, after, limit) =>
      await unlessGone(() => shardHandle(client, population, shard).query(registryIdentityLookupQuery, keyed, after, limit)) ?? { chains: [], more: false },
    chain: (workflowId) => chainSignals(client, action, workflowId),
    deployment: (deploymentId) => deploymentSignals(client, population, action, deploymentId),
  }, action.deployments, request.from, request.want);
}

/** The page of `action`'s answer from `from` on, the first page when `null`: the chains first, then the deployments. */
async function scan(client: Client, population: string, action: ScanAction, from: ScanCursor | null): Promise<ScanPage> {
  const at = from ?? { shard: 0, after: null, deployment: 0 };
  const fill = new PageFill();
  const chain = (workflowId: string) => client.workflow.getHandle(workflowId);
  const deployment = (deploymentId: number) => client.workflow.getHandle(deploymentWorkflowId(population, deploymentId));
  switch (action.kind) {
    case "scanSignal": {
      const [chains, rest] = await chainPage(client, population, action.lookup, at, fill, (workflowId) => chainSignals(client, action, workflowId));
      if (rest !== null) return { answer: { kind: "signalScan", chains, starts: [] }, next: rest };
      const [starts, next] = await deploymentPage(action.deployments, at.deployment, fill,
        (deploymentId) => deploymentSignals(client, population, action, deploymentId));
      return { answer: { kind: "signalScan", chains, starts }, next };
    }
    case "scanMessage": {
      const [chains, next] = await chainPage(client, population, action.lookup, at, fill, async (workflowId) => {
        const scanned = await unlessGone(() => chain(workflowId).query(populationMessageQuery, action.publication));
        return scanned === null || (scanned.kind === "receivers" && scanned.receivers.count === 0) ? null : { workflowId, scan: scanned };
      });
      return { answer: { kind: "messageScan", chains }, next };
    }
    case "scanMessageStarts": {
      const [starts, next] = await deploymentPage(action.deployments, at.deployment, fill, async (deploymentId) => {
        const [candidates, summary] = await Promise.all([
          deployment(deploymentId).query(deploymentMessageStartsQuery, action.message), deployment(deploymentId).query(deploymentSummaryQuery),
        ]);
        return { deploymentId, summary, candidates };
      });
      return { answer: { kind: "messageStarts", starts }, next };
    }
    case "scanConditionalStarts": {
      const [starts, next] = await deploymentPage(action.deployments, at.deployment, fill, async (deploymentId) => {
        const [startEvents, summary] = await Promise.all([
          deployment(deploymentId).query(deploymentConditionalStartsQuery), deployment(deploymentId).query(deploymentSummaryQuery),
        ]);
        return { deploymentId, summary, startEvents };
      });
      return { answer: { kind: "conditionalStarts", starts }, next };
    }
  }
}

/** The gRPC status of a request the service will never take ([status codes](https://grpc.github.io/grpc/core/md_doc_statuscodes.html)). */
const grpcInvalidArgument = 3;

/**
 * A service failure that no retry cures, as a non-retryable failure; any other failure unchanged, for the transport
 * retry. Temporal answers INVALID_ARGUMENT for a request beyond its limits, such as an identifier longer than
 * `limit.maxIDLength`, and the retry would repeat it without end (Verify 43494317413). The client wraps the native
 * connection's failure as the cause of its own, so the whole cause chain is read.
 */
function failingForGood(error: unknown): never {
  for (let cause: unknown = error; cause instanceof Error; cause = cause.cause) {
    if (isGrpcServiceError(cause) && cause.code === grpcInvalidArgument) {
      throw ApplicationFailure.create({ message: cause.details || cause.message, type: "TemporalInvalidArgument", nonRetryable: true, cause });
    }
  }
  throw error;
}

/** The population a firing submits to, over the Activity's own client and Task Queue. */
function firingPopulation(request: TimerFiringRequest): PopulationClient {
  const { client, info } = Context.current();
  return new PopulationClient(client, info.taskQueue, request.population, request.config);
}

const firingCommand = ({ commandId, deploymentId, startEvent, dueMs }: TimerFiringRequest) => ({ commandId, deploymentId, startEvent, dueMs });

/**
 * A population Activity's Update or Query waits for a Workflow task of its own Task Queue, which only a polling Worker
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
    scanPopulation: settling(activities.scanPopulation),
    scanSnapshot: settling(activities.scanSnapshot),
    deliverPopulation: settling(activities.deliverPopulation),
    startPopulation: settling(activities.startPopulation),
    readPopulationIntents: settling(activities.readPopulationIntents),
    settlePopulationEmit: settling(activities.settlePopulationEmit),
    registerPopulation: settling(activities.registerPopulation),
    emitPopulation: settling(activities.emitPopulation),
    wakePopulationEmit: settling(activities.wakePopulationEmit),
    startDeployment: settling(activities.startDeployment),
    fireTimerStart: settling(activities.fireTimerStart),
    readTimerStart: settling(activities.readTimerStart),
    registerInShard: settling(activities.registerInShard),
    readDeploymentRequest: settling(activities.readDeploymentRequest),
    readDeployment: settling(activities.readDeployment),
    readKeyShard: settling(activities.readKeyShard),
    keyShardRoom: settling(activities.keyShardRoom),
    writeKeyShard: settling(activities.writeKeyShard),
  };
}

export function createPopulationActivities(): PopulationActivities {
  return settlingOnCancellation({
    scanPopulation: async (request) => request.action.kind === "scanMessage" && messageScan.variant !== null
      ? variantScan(Context.current().client, request, request.action, messageScan.variant)
      : scan(Context.current().client, request.population, request.action, request.from),
    scanSnapshot: async (request) => snapshot(Context.current().client, request),
    deliverPopulation: async (request) => {
      const { client } = Context.current();
      const delivery = { deliveryId: request.deliveryId, delivery: request.delivery };
      const handle = client.workflow.getHandle(request.workflowId);
      const outcome = await unlessGone(() => handle
        .executeUpdate(populationDeliverUpdate, { args: [delivery], updateId: deliveryUpdateId(request.deliveryId) }));
      if (outcome !== null) return outcome;
      // Temporal answers a repeated Update of a closed chain only from the Run that took it (Server 1.31.2,
      // `service/history/api/updateworkflow/api.go` 118-125; Verify 52050907871); a chain that continued as new since
      // holds the outcome in the ledger it carried.
      const recorded = await unlessGone(async () =>
        await readPages((from) => handle.query(populationDeliveryOutcomeQuery, request.deliveryId, from)) as ReachOutcome | null);
      return recorded ?? { kind: "gone" };
    },
    startPopulation: async (request) => {
      const { client, info } = Context.current();
      const program: JsonValue = await client.workflow
        .getHandle(deploymentWorkflowId(request.population, request.deploymentId)).query(deploymentProgramQuery);
      const workflowId = processInstanceWorkflowId(request.population, request.instanceId);
      const start = new WithStartWorkflowOperation<(args: RunProcessArgs) => Promise<ProcessResult>>(workflowType, {
        workflowId,
        taskQueue: info.taskQueue,
        workflowIdConflictPolicy: "USE_EXISTING",
        workflowIdReusePolicy: "REJECT_DUPLICATE",
        args: [{
          kind: RunKind.PopulationStart, program, config: request.config,
          population: { population: request.population, deploymentId: request.deploymentId }, request: request.request,
        }],
        memo: populationStartMemo({
          population: request.population, deploymentId: request.deploymentId, processInstanceId: request.instanceId,
        }),
      });
      try {
        return await client.workflow.executeUpdateWithStart(populationStartedUpdate, { startWorkflowOperation: start });
      } catch (error) {
        // The instance identity started once and its chain has closed: its recorded start answers again, and a closed
        // chain no population start made holds the identity as a running one does.
        if (!(error instanceof WorkflowExecutionAlreadyStartedError)) throw error;
        const handle = client.workflow.getHandle(workflowId);
        const recorded = await readPages((from) => handle.query(populationStartOutcomeQuery, from)) as ReachOutcome | null;
        return recorded ?? { kind: "identityInUse" };
      }
    },
    readPopulationIntents: async (request) => {
      const { client } = Context.current();
      const handle = client.workflow.getHandle(request.workflowId);
      return unlessGone(async () =>
        await readPages((from) => handle.query(pendingIntentsQuery, request.commandId, from)) as HeldIntents | null);
    },
    settlePopulationEmit: async (request) => {
      const { client } = Context.current();
      await unlessGone(() => client.workflow.getHandle(request.workflowId)
        .executeUpdate(emitSettledUpdate, { args: [request.commandId] }));
    },
    registerPopulation: async (request) => {
      const registration = keyedRegistration({ ...request.registration,
        addresses: expandStrings(request.registration.addresses) as unknown as readonly WaitAddress[] });
      return ingress(Context.current().client, request.population)
        .executeUpdate(populationRegisterUpdate, { args: [registration], updateId: registrationUpdateId(registration) });
    },
    // While the ingress continues as new its validator rejects an emit, which fails this attempt as transport does, so
    // the retry reaches the next Run.
    emitPopulation: async (request) => ingress(Context.current().client, request.population)
      .executeUpdate(populationEmitUpdate, { args: [request.reference], updateId: emitUpdateId(request.reference, request.handedBack) }),
    wakePopulationEmit: async (request) => {
      await unlessGone(() => Context.current().client.workflow.getHandle(request.workflowId)
        .executeUpdate(emitWakeUpdate, { args: [request.wake] }));
    },
    startDeployment: async (request) => {
      const { client, info } = Context.current();
      const args: DeploymentArgs = {
        population: request.population, deploymentId: request.deploymentId, program: request.program, summary: request.summary,
      };
      try {
        await client.workflow.start<(args: DeploymentArgs) => Promise<void>>(deploymentWorkflowType, {
          workflowId: deploymentWorkflowId(request.population, request.deploymentId), taskQueue: info.taskQueue,
          workflowIdConflictPolicy: "USE_EXISTING", args: [args],
        });
      } catch (error) {
        if (!(error instanceof WorkflowExecutionAlreadyStartedError)) throw error;
      }
    },
    registerInShard: async (request) => {
      const { client, info } = Context.current();
      const outcome = await client.workflow.executeUpdateWithStart(registryRegisterUpdate, {
        args: [{ registration: request.registration, admitsNew: request.admitsNew, keyRoom: request.keyRoom }],
        updateId: registrationUpdateId(request.registration),
        startWorkflowOperation: shardStart(client, request.population, request.registration.workflowId, info.taskQueue),
      });
      return { ...outcome, shard: registryShardOf(request.registration.workflowId, registryCapacity.shards) };
    },
    readDeploymentRequest: async (request) => await unlessGone(() =>
      keyShardHandle(Context.current().client, request.population, keyShardOf("request", request.deploymentRequestId))
        .query(keyShardRequestQuery, request.deploymentRequestId)) ?? null,
    readDeployment: async (request) => unlessGone(() => Context.current().client.workflow
      .getHandle(deploymentWorkflowId(request.population, request.deploymentId)).query(deploymentSummaryQuery)),
    readKeyShard: async (request) => await unlessGone(() => keyShardHandle(Context.current().client, request.population, request.shard)
      .query(keyShardReadQuery, request.ask)) ?? noRecords,
    keyShardRoom: async (request) => {
      // A shard that never started is empty; the answer is boxed so its `null`, room found, is not read as gone.
      const found = await unlessGone(async () => ({ room: await keyShardHandle(Context.current().client, request.population, request.shard)
        .query(keyShardRoomQuery, request.writes) }));
      return found === null ? keyShardRoom(emptyKeyShard, request.writes) : found.room;
    },
    writeKeyShard: async (request) => {
      const { client, info } = Context.current();
      return client.workflow.executeUpdateWithStart(keyShardWriteUpdate, {
        args: [request.writes],
        startWorkflowOperation: new WithStartWorkflowOperation<KeyShard>(keyShardWorkflowType, {
          workflowId: keyShardWorkflowId(request.population, request.shard), taskQueue: info.taskQueue,
          workflowIdConflictPolicy: "USE_EXISTING", args: [{ population: request.population, shard: request.shard, carried: null }],
        }),
      });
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
  });
}
