/**
 * The Workflow's public contract, shared by the Workflow, its Worker and its clients: the start and continuation
 * arguments, the Updates that carry inputs, the queries, and the Activities. The data types live in
 * `host-contract.ts`, free of the SDK; this module adds the SDK definitions.
 *
 * Inputs travel as scenario stimuli, decoded by the kernel's own stimulus codec. The host adds one form of its own, which
 * it replaces before the codec reads the stimulus: a User Task's completion may give a name the value `{"kind":"kept"}`,
 * the value that name of the task has when the completion is applied (`host-machine.ts`, `withKeptValues`). A rejected Update is refused by its validator and never enters Event History.
 */
import { defineQuery, defineSignal, defineUpdate } from "@temporalio/workflow";

import type { TextPage } from "./capacity.js";
import type { CommandResult, HoldRelease, ReleaseReceipt } from "./host-contract.js";
import type { EffectRequest, ScriptRequest } from "./host-machine.js";
import type { PublicationPage } from "./publication.js";
import type { EffectResult, JsonValue, OccurrenceId, ReachOutcome, ScriptResult, Wire } from "./port.js";
import type { PackedMessageScan } from "./population-scan.js";
import type { DeploymentRequestRecord, KeyWrites, NewestVersion, RegistryAsk, RegistryRecords } from "./population-keys.js";
import type { DeploymentVersions } from "./population-registration.js";
import type { IdentityAfter, IdentityEntry, KeyedLookup, KeyedRegistration, LookupPage, RegistrationVerdict, ShardRegistered } from "./population-registry.js";
import type { ShardName } from "./population-shards.js";
import type { TimerDriverView, TimerOrder } from "./timer-driver.js";
import type { TimerOrdered } from "./timer-host.js";
import type {
  ChainSignalAnswer,
  DeploymentAnswer,
  DeploymentRequest,
  EmitOffer,
  EmitVerdict,
  EmitWake,
  IngressStanding,
  PopulationActivities,
  PopulationCommandOutcome,
  PopulationCommandRequest,
  PopulationDelivery,
  NamedRegistration,
  PopulationStartAnswer,
  RefusedRegistration,
  ShardRegistrationRequest,
  Told,
  SignalQuestion,
} from "./population-contract.js";

export {
  HoldReason,
  HoldReceived,
  ResultKind,
  RunKind,
  Scheduling,
  malformedEffectResult,
  owedSignals,
  rejectionType,
  snapshotView,
  startNotCommitted,
  unsupportedScriptFormat,
  workflowClosed,
  workflowType,
  workflowUnknown,
  type CommandResult,
  type Halt,
  type HeldStep,
  type HoldRelease,
  type HostConfig,
  type HostSnapshot,
  type ProcessResult,
  type ReleaseReceipt,
  type ProgramVerdict,
  type RunProcessArgs,
} from "./host-contract.js";

export const commandUpdate = defineUpdate<CommandResult, [JsonValue]>("command");
export const deliverUpdate = defineUpdate<CommandResult, [JsonValue]>("deliver");
export const timerFireUpdate = defineUpdate<CommandResult, [JsonValue]>("timerFire");
export const effectResultUpdate = defineUpdate<CommandResult, [JsonValue]>("effectResult");
/** Permits one more attempt of a held step. It is no input: it answers at once and waits for no registration. */
export const releaseHoldUpdate = defineUpdate<ReleaseReceipt, [HoldRelease]>("releaseHold");

/*
 * The chain's snapshot Queries answer pages of their value's canonical JSON from a code-unit offset (`capacity.ts`,
 * `textPage`), so no answer exceeds the Query bound; a reader joins them with `readPages`.
 */
/** The canonical state observation, `null` before a committed start. */
export const observationQuery = defineQuery<TextPage, [from: number]>("observation");
/** The `TaskObservation` of one task and names. */
export const taskObservationQuery = defineQuery<TextPage, [task: OccurrenceId, names: readonly string[], from: number]>("taskObservation");
/** The `HostSnapshot`. */
export const hostViewQuery = defineQuery<TextPage, [from: number]>("hostView");
/**
 * The encoded committed kernel state, `null` before a committed start. Only a scenario runner reads it, so that the
 * kernel, not the host, judges an input the ended chain can no longer receive.
 */
export const stateQuery = defineQuery<TextPage, [from: number]>("state");
export const publicationQuery = defineQuery<PublicationPage, [afterRevision: number, limit: number]>("publication");

/**
 * Resolves once the instance's open waits are registered and the Signals it threw are accepted by its population's
 * ingress, which may first defer them; returns the publication head.
 */
export const settleUpdate = defineUpdate<number>("settle");
/** Opens the ingress whose creation started it (`population-creation.ts`). */
export const openPopulationSignal = defineSignal("openPopulation");
export const registerDeploymentUpdate = defineUpdate<DeploymentAnswer, [DeploymentRequest]>("registerDeployment");
/** A chain's registration. */
export const populationRegisterUpdate = defineUpdate<RegistrationVerdict, [KeyedRegistration]>("register");
/** The refusal of a `registrationVerdict` the ingress cannot answer: the chain registers whole. */
export const registrationUnknown = "registration-unknown";
/**
 * The verdict on a registration the chain handed over in its answer (`HandOver`), asked by its name instead of its addresses.
 * One the ingress does not know is refused by the validator, which leaves nothing in its history (`registrationUnknown`).
 */
export const registrationVerdictUpdate = defineUpdate<RegistrationVerdict, [NamedRegistration]>("registrationVerdict");
export const populationCommandUpdate = defineUpdate<PopulationCommandOutcome, [PopulationCommandRequest]>("command");
/** The validator's refusal of an offer whose chain has emits waiting at another Run (`EmitOffer.behind`); it leaves nothing in the history. */
export const earlierEmitsWait = "earlier-emits-wait";

/**
 * A delivery whose step would throw while the chain still owes an earlier hand-off, which `details` name (`OwedEmit`): the
 * chain took nothing, and the ingress performs that one first. A refusal leaves the delivery's Update ID unused, so the
 * same delivery is made again.
 */
export const earlierEmitOwed = "earlier-emit-owed";
export const populationEmitUpdate = defineUpdate<Exclude<EmitVerdict, { readonly kind: "earlierFirst" }>, [EmitOffer]>("emit");
/** A command's recorded answer, `{kind: "pending"}` while queued or in flight, `{kind: "unknown"}` otherwise; `{kind: "absent"}` of an ingress not opened. */
export const populationResultQuery = defineQuery<JsonValue, [commandId: string, digest: string | null]>("populationResult");
/** The deploy ordinals of the registered deployments, in deploy order; `null` of an ingress not opened. */
export const populationDeploymentsQuery = defineQuery<readonly number[] | null>("deployments");
/** How many deploy ordinals the ingress gave out, refused deployments' included; `null` of an ingress not opened. */
export const populationOrdinalsQuery = defineQuery<number | null>("deployOrdinals");
/** Whether the ingress stands, for a reader that waits for no command; `null` of an ingress not opened. */
export const populationStandingQuery = defineQuery<IngressStanding | null>("populationStanding");
/** How many commands and hand-offs the ingress has queued or in flight; `null` of an ingress not opened. */
export const populationBacklogQuery = defineQuery<number | null>("populationBacklog");

export const deploymentProgramQuery = defineQuery<JsonValue>("program");
/** What the deployment was registered with to be told by (`DeploymentArgs.label`) and its Run, which spares a reader the program. */
export const deploymentLabelQuery = defineQuery<Readonly<{ label: JsonValue; runId: string }>>("label");
/** The deployment's registered summary (`DeploymentArgs.summary`). */
export const deploymentSummaryQuery = defineQuery<Wire>("summary");
/** The version the deployment gave each process of its own document. */
export const deploymentVersionsQuery = defineQuery<DeploymentVersions>("versions");
/** An order to a Timer start's driver, answered at once whether it is taken or not. */
export const timerOrderUpdate = defineUpdate<TimerOrdered, [TimerOrder]>("timerOrder");
export const timerViewQuery = defineQuery<TimerDriverView>("timerView");

/**
 * Opens the shard whose Workflow's first Run is `firstRunId`, again or for the first time; its validator refuses any other
 * (`population-shards.ts`). A shard that is not open refuses its writes as `shardClosed` and answers its reads `null`.
 */
export const openShardUpdate = defineUpdate<void, [firstRunId: string]>("openShard");
export const shardClosed = "shard-closed";
export const shardOpenedQuery = defineQuery<boolean>("shardOpened");
/** Whether the ingress opened the shard; `null` of an ingress not opened itself. */
export const populationShardQuery = defineQuery<boolean | null, [ShardName]>("populationShard");
/** A chain's registration in its registry shard. */
export const registryRegisterUpdate = defineUpdate<ShardRegistered, [Omit<ShardRegistrationRequest, "population" | "shard">]>("registryRegister");
/** One page of the chains a lookup finds in the shard past the Workflow ID `after`, from the first when `null`. */
export const registryLookupQuery = defineQuery<LookupPage | null, [lookup: KeyedLookup, after: string | null]>("registryLookup");
export const registryIdentityLookupQuery = defineQuery<Readonly<{ chains: readonly IdentityEntry[]; more: boolean }> | null,
  [lookup: KeyedLookup, after: IdentityAfter | null, limit: number]>("registryIdentityLookup");
/** The records the key shard holds of an ask; a shard's records fit one answer (`keyShardCapacity.bytes`). */
export const keyShardReadQuery = defineQuery<RegistryRecords | null, [ask: RegistryAsk]>("keyShardRead");
/** The newest version of each key the key shard holds a record of (`keyShardNewest`). */
export const keyShardNewestQuery = defineQuery<readonly NewestVersion[] | null, [keys: readonly string[]]>("keyShardNewest");
/** The refusal the key shard would give `writes`, `null` within the answer when it has room (`keyShardRoom`). */
export const keyShardRoomQuery = defineQuery<Readonly<{ refused: string | null }> | null, [writes: KeyWrites]>("keyShardRoom");
/** The key shard's records replaced by `writes`; writing them again changes nothing. */
export const keyShardWriteUpdate = defineUpdate<string | null, [writes: KeyWrites]>("keyShardWrite");
/** The record of a deployment request the key shard holds, `null` within the answer for none. */
export const keyShardRequestQuery = defineQuery<Readonly<{ record: DeploymentRequestRecord | null }> | null, [deploymentRequestId: string]>("keyShardRequest");
export const deploymentSignalStartsQuery =
  defineQuery<Readonly<{ receivers: readonly Wire[]; refusesVariables: boolean }>, [address: Wire, variables: Wire]>("startReceivers");
export const deploymentMessageStartsQuery = defineQuery<readonly (readonly [string, Wire])[], [message: Wire]>("messageStartCandidates");
export const deploymentConditionalStartsQuery = defineQuery<readonly string[]>("conditionalStarts");

export const populationSignalQuery = defineQuery<ChainSignalAnswer, [SignalQuestion]>("signalReceivers");
export const populationMessageQuery = defineQuery<PackedMessageScan, [publication: Wire]>("messageReceivers");
/** The `HeldIntents` of the commit that reached `revision`, `null` once settled or never held. */
export const pendingIntentsQuery = defineQuery<TextPage, [revision: number, from: number]>("pendingIntents");
export const populationDeliverUpdate = defineUpdate<Told<ReachOutcome>, [PopulationDelivery]>("populationDeliver");
/**
 * That the ingress was refused a registration the chain handed over, which halts the chain as its own refused one does, unless a
 * later one was handed over or stands. A Signal for the reasons of `emitSettledSignal`. The server puts it before every Update and
 * Query sent later, so whoever comes next finds the chain halted.
 */
export const registrationRefusedSignal = defineSignal<[RefusedRegistration]>("registrationRefused");
/**
 * The ingress dealt with every Signal of the chain's commit at `revision`. A Signal, since the server records one without a Worker
 * and outside the count of a Run's Updates: a chain that takes no Update any more, or that no Worker can run, keeps nobody waiting
 * that threw a Signal before.
 */
export const emitSettledSignal = defineSignal<[revision: number]>("emitSettled");
/** The ingress Run's hand-back of a chain's deferred emits as it continues as new. */
export const emitWakeUpdate = defineUpdate<void, [EmitWake]>("emitWake");
/**
 * The outcome of the chain's population start; sent with the start (Update-with-Start). A chain no population start
 * made answers `identityInUse` at once.
 */
export const populationStartedUpdate = defineUpdate<Told<PopulationStartAnswer>, [reach: string]>("populationStart");
/** The refusal of a delivery by a full Run which no Activity holds, so that it goes on in the next one by itself, with what the delivery is answered if it does not. */
export const runGoesOn = "run-goes-on";
/** What a chain's refusal of a delivery in its validator means to the ingress. */
export enum DeliveryRefusal {
  /** The ingress performs the hand-off that `details` name first, and delivers again. */
  OwesEarlier = "owesEarlier",
  /** The ingress delivers again after a pause, a few times, and then takes it as `Full`. */
  GoesOn = "goesOn",
  /** The delivery is over: it came to what `details` say. */
  Full = "full",
  /**
   * The code of a chain that a Worker of another version runs. The delivery is over too, since a repeat without an end known
   * here would keep the whole population waiting. That chain may refuse before it looks whether an earlier Run took the
   * delivery, so its record is read first.
   */
  Unknown = "unknown",
}
/** What a full Run says beside its refusal of a caller's new input. */
export interface FullRunDetail {
  /** Whether the kernel would take the input now and only the service steps under way are in the way: the Run goes on once all of them ended. */
  readonly waitsForService: boolean;
}
/** A code that this version's chain refuses a delivery with. */
export type DeliveryRefusalCode = typeof earlierEmitOwed | typeof runGoesOn | "host.capacity.updates" | "host.capacity.history";
/** Each of them with its meaning; a further one does not compile without a line. */
const deliveryRefusals: Readonly<Record<DeliveryRefusalCode, DeliveryRefusal>> = {
  "earlier-emit-owed": DeliveryRefusal.OwesEarlier,
  "run-goes-on": DeliveryRefusal.GoesOn,
  "host.capacity.updates": DeliveryRefusal.Full,
  "host.capacity.history": DeliveryRefusal.Full,
};
const refusalsByCode: ReadonlyMap<string, DeliveryRefusal> = new Map(Object.entries(deliveryRefusals));
export const deliveryRefusal = (code: string): DeliveryRefusal => refusalsByCode.get(code) ?? DeliveryRefusal.Unknown;
/** What whoever sent a chain an Update goes by once the chain's Run had taken the last one the server lets a Run take (`updatesSpent`). */
export enum OnceSpent {
  /** What the chain recorded: an earlier Run of it may have taken an earlier sending. */
  Recorded = "recorded",
  /** Nothing: the chain gets there by itself. */
  LeftOut = "leftOut",
}
/**
 * The Updates a chain's population sends it, by name, one receiver after another, so that one which is repeated until the
 * chain's Run ends keeps the whole population waiting. What a full Run does with each stands in `populationValidators`
 * (`workflow-host.ts`). Neither table has a default, so that a new Update has to say both.
 */
export const populationUpdates = {
  populationDeliver: OnceSpent.Recorded,
  populationStart: OnceSpent.Recorded,
  /** The chain's own Timer has its hand-offs offered again. */
  emitWake: OnceSpent.LeftOut,
} as const;
export type PopulationUpdate = keyof typeof populationUpdates;
/** The chain's population start outcome, a `ReachOutcome`, `null` for a chain no population start made. */
export const populationStartOutcomeQuery = defineQuery<TextPage, [from: number]>("populationStartOutcome");
/**
 * The first answer the chain's ledgers hold for an input sent again: a `CommandResult` for a caller's, asked by its Update
 * ID, a `ReachOutcome` for a population delivery, asked by its `deliveryId`; `null` for one they do not hold. A closed
 * chain still answers it, where Temporal joins a repeat only to an Update of the Run that closed.
 */
export const recordedAnswerQuery = defineQuery<TextPage, [id: string, from: number]>("recordedAnswer");

export interface HostActivities extends PopulationActivities {
  /** `handlerErrors` is how many errors the handler threw in the same run under Activities before this one (`effect-slots.ts`). */
  readonly executeEffect: (request: EffectRequest, handlerErrors?: number) => Promise<EffectResult>;
  readonly evaluateScript: (request: ScriptRequest) => Promise<ScriptResult>;
}
