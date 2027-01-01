/**
 * The data half of the population ingress's Temporal contract ([population ingress](../../../docs/kernel/ARCHITECTURE-SPEC.md#population-ingress)):
 * the arguments of the ingress and deployment Workflows, their Update payloads and the Activities' requests. It imports
 * nothing from the Temporal SDK; `protocol.ts` adds the SDK definitions.
 */
import type { HostConfig, KeptStart, ProgramVerdict } from "./host-contract.js";
import type { RecordedInput } from "./input-ledger.js";
import type {
  Action,
  Answer,
  EmitReference,
  IngressState,
} from "./population.js";
import type { SignalNotices } from "./signal-notices.js";
import type { ToldMessage, UnansweredMessages } from "./unanswered-messages.js";
import type { AssembledFor, ChainRegistration, DeploymentAnswer, WaitingRoom } from "./population-registration.js";
import type { JsonValue, ReachOutcome, TimerVerdict, Wire } from "./port.js";
import type { DeploymentRequestRecord, KeyShardState, KeyWrites, NewestVersion, RegistryAsk, RegistryRecords } from "./population-keys.js";
import type { CommandAnswer, CommandRecord } from "./population-record.js";
import type { KeyedRegistration, RegistrationRefusalCode, RegistrationVerdict, RegistryLookup, RegistryShardState, ShardRegistered } from "./population-registry.js";
import type { PackedReceivers, ScanCursor, ScanPage } from "./population-scan.js";
import type { AtShard, ShardName } from "./population-shards.js";
import type { ClosingAnswer, ClosingRequest } from "./population-closing.js";
import type { CarriedSilence, Silent } from "./population-silent.js";
import type { SnapshotCursor, SnapshotPage } from "./population-snapshot.js";
import type { TimerDates, TimerDriver, TimerLook, TimerName } from "./timer-driver.js";

/** The Workflow type of the one population ingress of an engine population. */
export const populationIngressWorkflowType = "runPopulationIngress";
/** The Workflow type that holds one registered deployment's program and answers Queries over it. */
export const deploymentWorkflowType = "runDeployment";
/** The Workflow type of one registry shard of a population (`population-registry.ts`). */
export const registryShardWorkflowType = "runRegistryShard";
/** The Workflow type of one key shard of a population (`population-keys.ts`). */
export const keyShardWorkflowType = "runKeyShard";
/** The Workflow type that keeps one command's first answer as its input (`population-record.ts`). */
export const commandRecordWorkflowType = "runCommandRecord";
export const settledRecordWorkflowType = "runSettledRecord";
/** The Workflow type a Timer start's Schedule action starts: it fires one occurrence through the population. */
export const timerFiringWorkflowType = "runTimerStartFiring";
/** The Workflow type of a Timer start's driver, which goes through its due dates (`timer-driver.ts`). */
export const timerDriverWorkflowType = "runTimerDriver";

/** The population a process chain belongs to, and the deployment it runs. */
export interface PopulationScope {
  readonly population: string;
  readonly deploymentId: number;
}

/**
 * `config` is the configuration of the chains the ingress starts; `rolloverEvents` overrides the history length at which
 * it continues as new, so a test can force a rollover; `continuationBytes` lowers the bound its argument stays within,
 * so a test fills the ingress with few inputs, since nothing it holds at rest grows with its inputs' identifiers;
 * `historyBytes` lowers its Event History byte budget (`population-history.ts`), so a test reaches it with small
 * populations; `carried` is its state across Continue-As-New, `null` of the Run its creation starts, which serves nobody
 * until the creation opens it (`population-creation.ts`).
 */
export interface PopulationIngressArgs extends CarriedSilence {
  readonly population: string;
  readonly config: HostConfig;
  readonly rolloverEvents: number | null;
  readonly continuationBytes: number | null;
  readonly historyBytes: number | null;
  readonly carried: IngressState<Wire> | null;
}

/**
 * `label` is what its registrant knows the deployment by, kept and answered as it came (`DeploymentRequest`); `summary` is its
 * registered summary, which the ingress reads from it whenever it needs one.
 */
export interface DeploymentArgs {
  readonly population: string;
  readonly deploymentId: number;
  readonly label: JsonValue;
  readonly program: JsonValue;
  readonly summary: Wire;
}

/** A command record's argument, which is all it is: a reader takes it from the first Event of the Workflow's history. */
export interface CommandRecordArgs {
  readonly population: string;
  readonly record: CommandRecord;
}

/**
 * The argument of the record that the ingress settled the Signals of a commit whose chain had closed, for an operator who
 * looks at it: that the Workflow exists is all a reader asks.
 */
export interface SettledRecordArgs extends IntentsRequest {
  readonly firstRunId: string;
}

/** One key shard's argument; `carried` its state across Continue-As-New, `null` of the Run its start makes, which the ingress has yet to open. */
export interface KeyShardArgs {
  readonly population: string;
  readonly shard: number;
  readonly carried: KeyShardState | null;
}

export interface RegistryShardArgs {
  readonly population: string;
  readonly shard: number;
  readonly carried: RegistryShardState | null;
}


/** A registered deployment: its deploy ordinal and the program it was registered with. */
export interface RegisteredDeployment {
  readonly deploymentId: number;
  readonly program: JsonValue;
}

/**
 * A registered deployment: its deploy ordinal, the label it was registered with, and the Run of its Workflow. A Temporal put back to
 * an older state gives the ordinals it lost out again, each to a new Run. So one still under its Run was never lost, nor any before it.
 */
export interface LabelledDeployment {
  readonly deploymentId: number;
  readonly runId: string;
  readonly label: JsonValue;
}

/**
 * A deployment to register: the caller's request identifier, its definition identity's digest and its program; `config`
 * is the chain configuration the caller expects the ingress to run with (`configurationConflict`). The host reads nothing of
 * `label`: a caller that lost its own records tells by it what it registered, which the digests do not say. A repeated
 * request changes no label. `assembledFor` is absent for a program of one document's processes alone. With it, `digest` is that of the
 * document's own program, since the assembled one differs with what is registered when it is sent, and a repeated request would conflict.
 */
export interface DeploymentRequest {
  readonly config: HostConfig;
  readonly deploymentRequestId: string;
  readonly label: JsonValue;
  readonly digest: string;
  readonly program: JsonValue;
  readonly assembledFor?: AssembledFor;
}

/** What a program that calls processes of other deployments is assembled from: how many ordinals the population gave out, and the newest versions asked for, in no order. */
export interface NewestVersions {
  readonly ordinals: number;
  readonly newest: readonly NewestVersion[];
}

/** A population command in the population scenario contract's form; `digest` is its content's, `config` as above. */
export interface PopulationCommandRequest {
  readonly config: HostConfig;
  readonly commandId: string;
  readonly kind: string;
  readonly command: JsonValue;
  readonly digest: string;
}

/**
 * A command's answer, or `pending` when its Update did not wait for it, since enough others do
 * (`populationCapacity.commandsWaiting`), the ingress continued as new, or an earlier sending of it still waits, whose
 * answer it is: the caller then reads the answer from `populationResult`.
 */
export type PopulationCommandOutcome =
  | { readonly kind: "answered"; readonly answer: CommandAnswer }
  | { readonly kind: "pending" };

export type { Action, Answer, ChainRegistration, CommandAnswer, CommandRecord, DeploymentAnswer, EmitReference, IngressState };

/**
 * A command an ingress took: its recorded answer, or that it is still queued or in flight (`pending`), `standing` the code
 * with which the ingress stands meanwhile (`actionFailedCode`, `shardLostCode`), absent while it goes on. `reached` is present
 * once the command did its own part and waits only for what the Signals of that step reach, as for ten minutes and more where one
 * of their receivers is silent.
 */
export type TakenCommand =
  | { readonly kind: "settled"; readonly answer: CommandAnswer }
  | { readonly kind: "pending"; readonly standing?: string; readonly reached?: OwnPart };

/** What a command did by itself, which nothing changes any more: the members of its later answer without the receivers of its Signals. */
export type OwnPart = Pick<CommandAnswer, "resolution" | "chain">;

/** What became of a command, `unknown` when neither the ingress nor a record holds it. */
export type PopulationResult = TakenCommand | { readonly kind: "unknown" };

/** What is told of a command asked for by its identifier and, as the caller chose, by the digest of its content: `otherContent` where the identifier is known to belong to another one. */
export type CommandReading = PopulationResult | { readonly kind: "otherContent" };

/**
 * What the ingress says of itself: every code with which it stands, and since when it does what it does now and the oldest
 * deployment under way is, one whose program is still judged included, each `null` while there is none. Its reader judges whether that takes too long.
 */
export interface IngressStanding {
  readonly standing: readonly string[];
  readonly stepSinceMs: number | null;
  readonly deploymentSinceMs: number | null;
  readonly waiting: WaitingRoom;
  readonly notices: SignalNotices;
  /** The Message whose receivers it looks for now, or that it delivers or starts an instance with, `null` while it does something else. */
  readonly looksFor: ToldMessage | null;
  readonly unanswered: UnansweredMessages;
}

/**
 * A request the ingress refused before acceptance, with its code: a full queue, a capacity bound, a malformed request
 * or a configuration conflict. It is an answer, never an error, so a caller tells it from a transport failure. It speaks
 * of one sending, which took no effect and recorded nothing. `earlier` is what is known of an earlier sending of the same
 * content, absent when neither the ingress nor a record knows one: such a one may still be on its way. A client that could
 * not find out answers no refusal, but fails with it (`EarlierUnreadError`).
 */
export type PopulationRefusal<Earlier = TakenCommand> = { readonly refused: string; readonly earlier?: Earlier };

/** A deployment as it was registered. */
export type RegisteredAnswer = Extract<DeploymentAnswer, { readonly deploymentId: number }>;

/**
 * What a registration is told: the request's deployment, or a refusal of this sending, `earlier` then the answer the
 * request's record holds, a deployment or the refusal it was recorded with, this sending's own included. Without one an
 * earlier sending may still be registering, or on its way (`registrationRefusedForGood`).
 */
export type RegistrationAnswer = RegisteredAnswer | PopulationRefusal<DeploymentAnswer>;

/**
 * What a chain answers the population, in the Workflow Task that commits: the outcome and, where the registry has yet to
 * acknowledge the addresses due, the registration of them, which the ingress makes itself. So the answer waits for nothing
 * and stands in the Run's history as soon as the commit does.
 */
export interface Told<O> {
  readonly outcome: O;
  readonly handOver: HandOver | null;
}

/**
 * The registration an answer hands to the ingress. `reach` is that of the request answered: Temporal gives a repeated Update
 * the first answer, whose registration may be long withdrawn, and only an answer to the present reach is made.
 */
export interface HandOver {
  readonly reach: string;
  readonly registration: RegistrationRequest["registration"];
}

/** What an Activity hands the ingress of it, the registration as the shards key it. */
export interface Handed<O> {
  readonly outcome: O;
  readonly registration: IdentifiedRegistration | null;
}

/** A registration with its `registrationUpdateId`, which Workflow code cannot compute. */
export interface IdentifiedRegistration {
  readonly id: string;
  readonly registration: KeyedRegistration;
}

/** A chain's registration that the ingress should have from the chain's answer to `reach`, by its `registrationUpdateId`. */
export interface NamedRegistration {
  readonly reach: string;
  readonly id: string;
  readonly workflowId: string;
  readonly processInstanceId: string;
  readonly revision: number;
}

export interface RefusedRegistration {
  readonly revision: number;
  readonly code: RegistrationRefusalCode;
}

export interface RegistrationRefusal {
  readonly workflowId: string;
  readonly refusal: RefusedRegistration;
}

/** One delivery to a chain; `deliveryId` is its Update ID and its key in the chain's delivery ledger, `reach` as in `HandOver`. */
export interface PopulationDelivery {
  readonly reach: string;
  readonly deliveryId: string;
  readonly delivery: Wire;
  /** The newest hand-off of this chain that the ingress is performing, by its revision, `null` for none: the chain owes those after it. */
  readonly performing: number | null;
}

/** The oldest hand-off a chain owes, by the revision its commit reached. */
export interface OwedEmit {
  readonly revision: number;
  readonly commandId: string;
  readonly count: number;
}

/** What a chain answers a delivery it does not take yet, since what its step would throw must come after `emit`. */
export interface OwesEarlier {
  readonly kind: "owes";
  readonly emit: OwedEmit;
}

/** A Signal scan's question to one chain. */
export interface SignalQuestion {
  readonly address: Wire;
  readonly emitter: string | null;
}

/** One chain's answer to a Signal scan. */
/** A chain's Signal answer as its Query gives it, its receivers packed (`PackedReceivers`). */
export interface ChainSignalAnswer {
  readonly instanceId: string | null;
  readonly receivers: PackedReceivers;
  readonly refusesVariables: boolean;
}

/** The intents one committed input left, which the chain holds until the ingress settles their emit. */
export interface HeldIntents {
  readonly instanceId: string;
  readonly intents: readonly Wire[];
}

/** A chain's population start: the start request the ingress made, applied at the chain's own logical time. */
export interface PopulationStartArgs {
  readonly scope: PopulationScope;
  readonly request: Wire;
}

/** A scan's page from `from` on, the first when `null` (`population-scan.ts`), with the instances for which the Run ended waits since they did not answer. */
export interface ScanRequest extends Silent {
  readonly population: string;
  readonly action: Extract<Action, { readonly kind: "scanSignal" | "scanMessage" | "scanMessageStarts" | "scanConditionalStarts" }>;
  readonly from: ScanCursor | null;
  /** The registry shards' bits (`OpenShards`), without which a shard is not asked. */
  readonly openShards: string;
}

/** That a command's scan ended at the instance `unanswered`, which does not answer; `heard` as a page tells it. */
export interface ReceiverUnanswered extends Pick<ScanPage, "heard"> {
  readonly unanswered: string;
}

/** A page of a cascade's snapshot from `from` on, its chains and starts in the kernel's order until they hold `want` receivers. */
export interface SnapshotRequest extends Partial<Silent> {
  readonly population: string;
  readonly action: Extract<Action, { readonly kind: "scanSnapshot" }>;
  readonly from: SnapshotCursor | null;
  readonly want: number;
  readonly openShards: string;
}

export interface DeliverRequest {
  /** One action of one ingress Run, the same for each attempt at it. */
  readonly reach: string;
  readonly workflowId: string;
  readonly deliveryId: string;
  readonly delivery: Wire;
  readonly performing: number | null;
  /** The milliseconds for which the deliveries before it, of the same item from the queue, paused in all for Runs about to go on, absent for none. */
  readonly paused?: number;
}

export interface PopulationStartRequest {
  readonly reach: string;
  readonly population: string;
  readonly config: HostConfig;
  readonly deploymentId: number;
  readonly instanceId: string;
  readonly request: Wire;
}

/**
 * A chain's registration as its Workflow sends it: its distinct addresses, values and all, as `internStrings` writes
 * them, so a name or value its addresses repeat is sent once; the Activity forwards their keys (`keyedRegistration`). It
 * keeps a population start that committed and that nobody had asked about by the Run's first Workflow Task.
 */
export interface RegistrationRequest extends KeptStart {
  readonly population: string;
  readonly registration: Omit<ChainRegistration, "addresses"> & { readonly addresses: JsonValue };
  /** The reach whose answer handed it over (`HandOver`), so that its name should do; `null` for one no answer did. */
  readonly reach: string | null;
}

/** An emit offer; `handedBack` is the ingress Run that last handed the chain's deferred emits back (`emitUpdateId`). */
export interface EmitRequest extends EmitOffer {
  readonly population: string;
  readonly handedBack: string | null;
  /**
   * The Signals themselves in the first offer that the Run which committed them makes, so that its history holds them once
   * no Worker can replay it (`intentsRecorded`); `null` in every other. The ingress is sent the reference alone.
   */
  readonly told: HeldIntents | null;
}

/** An emit as the ingress is offered it; `behind` is the ingress Run at which other emits of the chain wait, `null` for none. */
export interface EmitOffer {
  readonly reference: EmitReference;
  readonly behind: string | null;
}

/**
 * The ingress's answer to an emit: accepted for its queue, or deferred while it holds no room for it (`enqueueEmit`).
 * `run` names the ingress Run that deferred it, which wakes the chain as it ends. `earlierFirst` comes from another Run than
 * the one at which the chain's others wait, whose wake the chain missed: it knows nothing of those, so the chain offers it
 * all of them in commit order, or a later Signal would overtake an earlier one.
 */
export type EmitVerdict = { readonly kind: "accepted" } | { readonly kind: "deferred"; readonly run: string } | { readonly kind: "earlierFirst" };

/**
 * What the ingress tells a chain whose emits it deferred: Run `run` is handing back the deferred emits of `revisions` as it
 * continues as new, so the chain offers them to the next Run. A deferred emit the ingress accepts needs no word: the
 * chain learns of it when the emit settles.
 */
export interface EmitWake {
  readonly run: string;
  readonly revisions: readonly number[];
}

export interface WakeRequest {
  readonly workflowId: string;
  readonly wake: EmitWake;
}

export interface IntentsRequest {
  readonly workflowId: string;
  readonly revision: number;
}

export interface StartDeploymentRequest {
  readonly population: string;
  readonly deploymentId: number;
  readonly label: JsonValue;
  readonly program: JsonValue;
  readonly summary: Wire;
}

/**
 * A registration a shard applies: `admitsNew` whether the population's count takes a new chain, `keyRoom` the address
 * keys the population's count lets it add (`addressKeyRoom`).
 */
export interface ShardRegistrationRequest {
  readonly population: string;
  readonly shard: number;
  readonly registration: KeyedRegistration;
  readonly admitsNew: boolean;
  readonly keyRoom: number;
}

export interface ShardRequest extends ShardName {
  readonly population: string;
}

export interface OpeningRequest extends ShardRequest {
  readonly firstRunId: string;
}

export interface DeploymentRequestRead {
  readonly population: string;
  readonly deploymentRequestId: string;
}

export interface DeploymentRead {
  readonly population: string;
  readonly deploymentId: number;
}

/**
 * One Timer-start occurrence of a registered deployment, named by its due instant, and the chain configuration the
 * population's ingress runs with (`configurationConflict`).
 */
export interface TimerFiringArgs {
  readonly population: string;
  readonly config: HostConfig;
  readonly deploymentId: number;
  readonly startEvent: string;
  readonly dueMs: number;
}

/** A firing's population command; `commandId` is the firing Workflow's own ID. */
export interface TimerFiringRequest extends TimerFiringArgs {
  readonly commandId: string;
}

/** Read number `reads` of a pending firing's answer, counted from 1. */
export interface TimerFiringRead extends TimerFiringRequest {
  readonly reads: number;
}

/** `driver` is its state across Continue-As-New, and at its start what its first order made of it (`beginDriver`). */
export interface TimerDriverArgs extends TimerName {
  readonly config: HostConfig;
  readonly driver: TimerDriver;
}

export interface TimerLookRequest extends TimerName {
  readonly look: TimerLook;
}

/** What came of a driver's date so far. */
export type TimerAsked = TimerVerdict | { readonly kind: "pending" };

export interface CommandRecordRead {
  readonly population: string;
  readonly commandId: string;
}

export interface CommandRecordWrite {
  readonly population: string;
  readonly record: CommandRecord;
}

export interface KeyShardRead {
  readonly population: string;
  readonly shard: number;
  readonly ask: RegistryAsk;
}

export interface NewestVersionsRead {
  readonly population: string;
  readonly keys: readonly string[];
}

export interface KeyShardWrite {
  readonly population: string;
  readonly shard: number;
  readonly writes: KeyWrites;
}

/**
 * The Activities the population ingress and its chains call; each only transports and retries transport failures. That a
 * shard asked or written to is lost is an answer (`LostShard`). One whose request or answer changes gets a new name: under
 * the old one a Worker of another version would answer a pending Activity in a form its Workflow cannot read, and the
 * answer stands in the history, while an Activity a Worker does not know fails and is repeated.
 */
export interface PopulationActivities {
  /** What the kernel's admission says of a program to be registered, or that its check did not finish (`judgedDeployment`). */
  readonly judgeProgram: (request: { readonly program: JsonValue }) => Promise<ProgramVerdict>;
  readonly askReceivers: (request: ScanRequest) => Promise<AtShard<ScanPage> | ReceiverUnanswered>;
  readonly readSnapshot: (request: SnapshotRequest) => Promise<AtShard<SnapshotPage>>;
  /** The first receiver of the Signals a cascade had still to look up, which goes from page to page by itself (`population-closing.ts`). */
  readonly findFirstReceiver: (request: ClosingRequest & Pick<SnapshotRequest, "openShards">) => Promise<AtShard<ClosingAnswer>>;
  readonly deliverInOrder: (request: DeliverRequest) => Promise<Handed<ReachOutcome | OwesEarlier | { readonly kind: "gone" }> & Pick<DeliverRequest, "paused">>;
  readonly startPopulation: (request: PopulationStartRequest) => Promise<Handed<PopulationStartAnswer>>;
  /** Tells a chain that the registration it handed over was refused, which halts it; one that no longer exists needs no word. */
  readonly refuseRegistration: (request: RegistrationRefusal) => Promise<void>;
  /** The Signals a chain still owes for its commit at a revision, `null` once they are settled. */
  readonly readPopulationIntents: (request: IntentsRequest) => Promise<HeldIntents | null>;
  /** Tells a chain that the ingress performed its Signals of a revision; for a closed one, which takes no word, a record keeps it. */
  readonly settlePopulationEmit: (request: IntentsRequest) => Promise<void>;
  readonly registerPopulation: (request: RegistrationRequest) => Promise<RegistrationVerdict>;
  readonly offerEmit: (request: EmitRequest) => Promise<EmitVerdict>;
  /** Hands a chain's deferred emits back; a chain that no longer exists needs no wake. */
  readonly wakePopulationEmit: (request: WakeRequest) => Promise<void>;
  readonly startDeployment: (request: StartDeploymentRequest) => Promise<void>;
  /** Starts a shard's Workflow, which is closed, unless one runs, and tells the first Run of the one there is. */
  readonly startShard: (request: ShardRequest) => Promise<string>;
  /** Opens the shard whose first Run is named; `false` when that one does not run. */
  readonly openShard: (request: OpeningRequest) => Promise<boolean>;
  /** Answers once the shard runs and is open, and fails until then, so that Temporal looks again. */
  readonly findShard: (request: ShardRequest) => Promise<void>;
  /** Applies a chain's registration in its registry shard. */
  readonly registerAtShard: (request: ShardRegistrationRequest) => Promise<AtShard<ShardRegistered>>;
  /** A deployment request's record in its key shard, `null` for none; the deployment's key writes record it. */
  readonly findDeploymentRequest: (request: DeploymentRequestRead) => Promise<AtShard<DeploymentRequestRecord | null>>;
  /** A deployment's registered summary, `null` when its Workflow holds none. */
  readonly readDeployment: (request: DeploymentRead) => Promise<Wire | null>;
  /** The records one key shard holds of an ask. */
  readonly readShardRecords: (request: KeyShardRead) => Promise<AtShard<RegistryRecords>>;
  /** The newest version of each key, read in the key shards they spread to, all in one Activity since a program may call hundreds. */
  readonly readNewestVersions: (request: NewestVersionsRead) => Promise<AtShard<readonly NewestVersion[]>>;
  /** The refusal one key shard would give a deployment's changed records, `null` when it has room (`keyShardRoom`). */
  readonly measureKeyShard: (request: KeyShardWrite) => Promise<AtShard<string | null>>;
  /** One key shard's records replaced by a deployment's changed records; the shard's refusal, `null` when it took them (`keyShardWrite`). */
  readonly writeShardRecords: (request: KeyShardWrite) => Promise<AtShard<string | null>>;
  /** A command's first answer, `null` when none is recorded, or no longer. */
  readonly readCommandRecord: (request: CommandRecordRead) => Promise<CommandRecord | null>;
  /**
   * Records a command's first answer and answers the record that stands. One that exists already is an earlier attempt's,
   * or that of an ingress terminated with its write on the way, which arrived after this one had looked; it stands.
   */
  readonly writeCommandRecord: (request: CommandRecordWrite) => Promise<CommandRecord>;
  /** Submits a firing's `timerStart`; its answer, or `pending` when the firing reads it later (`readTimerStart`). */
  readonly fireTimerStart: (request: TimerFiringRequest) => Promise<PopulationCommandOutcome>;
  /** One read of a pending firing's answer, which fails for good once none can come. */
  readonly readTimerStart: (request: TimerFiringRead) => Promise<PopulationCommandOutcome>;
  /** The next date of a driver, by the kernel. The driver's Workflow computes none, so no release changes what its history says. */
  readonly lookForTimerDate: (request: TimerLookRequest) => Promise<TimerDates>;
  /** `fireTimerStart` for a driver, which goes on whatever the answer is: a refusal is one of its verdicts. */
  readonly askForTimerDate: (request: TimerFiringRequest) => Promise<TimerAsked>;
  /** `readTimerStart` for a driver, to which an answer that can no longer come is a verdict. */
  readonly readTimerDate: (request: TimerFiringRead) => Promise<TimerAsked>;
}

/** How long the ingress' Run waits, as it ends, for the chains to take back their emits, in milliseconds. */
export const emitWakeMs = 10_000;

/**
 * The Activities that send the population ingress an Update, and so wait until it has a place for one and answers. They run
 * on a Task Queue of their own (`waitingQueue`); the ingress schedules none of them.
 */
export type WaitingActivity = Extract<keyof PopulationActivities, "registerPopulation" | "offerEmit" | "fireTimerStart" | "askForTimerDate">;

/** The answer a chain's population start leaves for a repeated start of the same instance identity. */
export type PopulationStartOutcome = ReachOutcome;

/**
 * A population start's answer: its outcome, `identityInUse` when a chain no population start made holds the identity, or
 * `deploymentLost` when nobody can read its deployment any more and no earlier attempt started it.
 */
export type PopulationStartAnswer = ReachOutcome | { readonly kind: "identityInUse" | "deploymentLost" };

/** The Signals one committed non-population input threw, with whether the ingress accepted their emit (`EmitVerdict`). */
export interface UnsettledEmit {
  /** The publication revision the commit reached, the emit's name within its chain (`EmitReference`). */
  readonly revision: number;
  readonly commandId: string;
  readonly held: HeldIntents;
  readonly accepted: boolean;
}

/** What a chain carries across Continue-As-New beside its state; without a population only `inputs` holds anything. */
export interface PopulationCarry {
  readonly registeredAddresses: JsonValue;
  readonly deliveries: readonly (readonly [string, ReachOutcome])[];
  readonly emits: readonly UnsettledEmit[];
  readonly inputs: readonly RecordedInput[];
  readonly startOutcome: PopulationStartOutcome | null;
}
