/**
 * Population: contract, transcribed from `Kernel/Population/Contract.lean`: the data a population run reads and
 * answers: deployments, stimuli, commands, their resolutions and the run's result
 * ([specification](../../../../docs/kernel/semantics/POPULATION-SEMANTICS-SPEC.md)).
 */
import { assertNever, utf8ByteSize, type JobDefinitionKey, type Program, type Value } from "../il/types.js";
import { derivedInstanceId } from "./instance-names.js";
import type {
  Binding,
  CorrelationMatch,
  Input,
  Issuer,
  TransientMark,
  MessageChannel,
  OccurrenceRef,
  RecordedFailure,
  SignalAddress,
  State,
} from "../state.js";
import { type ActivationRole, activationRoleSpelled, spelledRole } from "../state.js";

/** Lean's `Except String α`: a population refusal is a harness error with a stable code. */
export type Refusable<T> = { readonly ok: true; readonly value: T } | { readonly ok: false; readonly error: string };

/** The source overlay a definition was compiled with. */
export interface Overlay {
  readonly id: string;
  readonly sha256: string;
}

/**
 * A scenario definition's source identity: definitions whose local identifiers agree but whose source, overlay or
 * profile differ are distinct (specification, global command).
 */
export interface DeploymentRef {
  readonly sourceId: string;
  readonly sourceSha256: string;
  readonly overlay: Overlay | null;
  readonly profile: string;
}

/**
 * One deploy event of a scenario definition. `deploymentId` is its deploy ordinal across the population, from 1; `key`
 * its root process id; `versions` gives each process key it contains 1 + the number of earlier deployments containing
 * that key.
 */
export interface Deployment {
  readonly deploymentId: number;
  readonly definitionRef: string;
  readonly ref: DeploymentRef;
  readonly key: string;
  readonly versions: readonly (readonly [string, number])[];
  readonly deployedAtMs: number;
  readonly program: Program;
}

export enum DefinitionSelectorTag {
  ProcessKey = "processKey",
  Deployment = "deployment",
}

/** The current deployment of a process key, or one exact deployment. */
export type DefinitionSelector =
  | { readonly tag: DefinitionSelectorTag.ProcessKey; readonly key: string }
  | { readonly tag: DefinitionSelectorTag.Deployment; readonly deploymentId: number };

export enum MessageAddressTag {
  Channel = "channel",
  Name = "name",
}

export type MessageAddress =
  | { readonly tag: MessageAddressTag.Channel; readonly channel: MessageChannel }
  | { readonly tag: MessageAddressTag.Name; readonly name: string };

export enum PublishMode {
  Any = "any",
  ExecutionsOnly = "executionsOnly",
  StartOnly = "startOnly",
}

/** A Message publication; `criteria` are read as the profile's `messageCorrelation` says. */
/** How many receivers a publication correlates: exactly one, or every one it reaches (CIB's `correlateAll`). */
export enum PublicationCardinality {
  ExactlyOne = "exactlyOne",
  All = "all",
}

export enum TenantSelectorTag {
  WithoutTenant = "withoutTenant",
  Tenant = "tenant",
}

/**
 * Lean's `TenantSelector`: which tenants a command reaches (R-N2), `withoutTenant` the definitions and instances without
 * one, `tenant` that tenant's; a command without a selector reaches every tenant's
 * (`MessageCorrelationBuilderImpl.java:214-228`, `SignalEventReceivedBuilderImpl.java:69-84`,
 * `ConditionEvaluationBuilderImpl.java:107-118`). The population has one tenant, so every selector is refused until
 * multi-tenancy lands (CIB-LIM-0033).
 */
export type TenantSelector =
  | { readonly tag: TenantSelectorTag.WithoutTenant }
  | { readonly tag: TenantSelectorTag.Tenant; readonly id: string };

export interface Publication {
  readonly commandId: string;
  readonly definition: DefinitionSelector | null;
  readonly message: MessageAddress;
  readonly criteria: readonly CorrelationMatch[];
  readonly payload: Value | null;
  readonly variables: readonly Binding[];
  readonly businessKey: string | null;
  readonly mode: PublishMode;
  /** The publisher's issuing user (`Input.issuer`), which every delivery and start the publication causes carries. */
  readonly issuer: Issuer | null;
  readonly localVariables: readonly Binding[];
  readonly triggeredScopeVariables: readonly Binding[];
  readonly cardinality: PublicationCardinality;
  /** The variables the publication marks transient (`TransientMark`), rejected until a profile selects them. */
  readonly transients?: readonly TransientMark[];
  /** Absent for every tenant, Lean's `none`. */
  readonly tenant?: TenantSelector;
}

export enum ReceiverTag {
  Occurrence = "occurrence",
  Start = "start",
}

/** A receiver of a fan-out: a waiting occurrence, or a start Event of a deployment. */
export type Receiver =
  | { readonly tag: ReceiverTag.Occurrence; readonly ref: OccurrenceRef }
  | { readonly tag: ReceiverTag.Start; readonly deploymentId: number; readonly startEvent: string };

/** An API Signal broadcast; `order`, when given, is the discovery order its receivers are reached in. */
export interface Broadcast {
  readonly commandId: string;
  readonly address: SignalAddress;
  readonly variables: readonly Binding[];
  readonly order: readonly Receiver[] | null;
  /** The broadcaster's issuing user (`Input.issuer`), which every delivery and start of the broadcast carries. */
  readonly issuer: Issuer | null;
  /** The variables the broadcast marks transient, as `Publication.transients`. */
  readonly transients?: readonly TransientMark[];
  /** As `Publication.tenant`. */
  readonly tenant?: TenantSelector;
}

export interface ConditionEvaluation {
  readonly commandId: string;
  readonly definition: DefinitionSelector | null;
  readonly variables: readonly Binding[];
  readonly businessKey: string | null;
  readonly order: readonly Receiver[] | null;
  /** The evaluator's issuing user (`Input.issuer`), which every start of the evaluation carries. */
  readonly issuer: Issuer | null;
  /** The variables the evaluation marks transient, as `Publication.transients`. */
  readonly transients?: readonly TransientMark[];
  /** As `Publication.tenant`. */
  readonly tenant?: TenantSelector;
}

/** A Timer-start occurrence, named by its due instant; the command's logical time is its firing time. */
export interface TimerStart {
  readonly commandId: string;
  readonly deploymentId: number;
  readonly startEvent: string;
  readonly dueMs: number;
}

/**
 * CIB's overriding priority of a deployment's job definition (`ManagementService.java:1102`, `:1132`, `:1150`):
 * `priority` the decimal text of a Java `long`, `null` clearing the override, and `cascade` setting the definition's
 * existing jobs' priority too. The population answers it `unsupported` (`jobPriorityOverrideCode`) until the kernel
 * evaluates priorities (CIB-LIM-0173); the command fixes the shape a program's `jobPriorityOverrides` is written from.
 */
export interface JobPriorityOverrideCommand {
  readonly commandId: string;
  readonly deploymentId: number;
  readonly definition: JobDefinitionKey;
  readonly priority: string | null;
  readonly cascade: boolean;
}

/**
 * The population's answer to a job definition's overriding priority while priorities are refused, a function so the
 * Temporal host's command view reads the code the route answers.
 */
export function jobPriorityOverrideCode(): string {
  // dynamic-only(extension CIB-LIM-0173): a population command, which no admission sees
  return "job-priority-override";
}

export enum CommandTag {
  Publish = "publish",
  Broadcast = "broadcast",
  EvaluateConditions = "evaluateConditions",
  TimerStart = "timerStart",
  OverrideJobPriority = "overrideJobPriority",
}

export type Command =
  | { readonly tag: CommandTag.Publish; readonly publication: Publication }
  | { readonly tag: CommandTag.Broadcast; readonly broadcast: Broadcast }
  | { readonly tag: CommandTag.EvaluateConditions; readonly evaluation: ConditionEvaluation }
  | { readonly tag: CommandTag.TimerStart; readonly timerStart: TimerStart }
  | { readonly tag: CommandTag.OverrideJobPriority; readonly command: JobPriorityOverrideCommand };

export function commandIdOf(command: Command): string {
  switch (command.tag) {
    case CommandTag.Publish:
      return command.publication.commandId;
    case CommandTag.Broadcast:
      return command.broadcast.commandId;
    case CommandTag.EvaluateConditions:
      return command.evaluation.commandId;
    case CommandTag.TimerStart:
      return command.timerStart.commandId;
    case CommandTag.OverrideJobPriority:
      return command.command.commandId;
  }
  return assertNever(command);
}

export enum FanOutEntryTag {
  Delivered = "delivered",
  Started = "started",
  Skipped = "skipped",
  Failed = "failed",
}

/** One receiver of a fan-out, each its own unit of commitment; `skipped` was gone before its turn. */
export type FanOutEntry =
  | { readonly tag: FanOutEntryTag.Delivered; readonly target: OccurrenceRef }
  | {
      readonly tag: FanOutEntryTag.Started;
      readonly instanceId: string;
      readonly deploymentId: number;
      readonly version: number;
      readonly startEvent: string;
    }
  | { readonly tag: FanOutEntryTag.Skipped; readonly target: OccurrenceRef }
  | { readonly tag: FanOutEntryTag.Failed; readonly target: Receiver; readonly failure: RecordedFailure };

export enum ResolutionTag {
  Committed = "committed",
  Failed = "failed",
  FanOut = "fanOut",
  NoMatch = "noMatch",
  Ambiguous = "ambiguous",
  Rejected = "rejected",
  Unsupported = "unsupported",
}

/** `failed`: the sole candidate refused the delivery; nothing changed. */
export type Resolution =
  /** Delivered to its sole receiver; `cascade` is the fan-out of the intents that step left, delivered after it. */
  | { readonly tag: ResolutionTag.Committed; readonly target: OccurrenceRef; readonly cascade: readonly FanOutEntry[] }
  | { readonly tag: ResolutionTag.Failed; readonly target: OccurrenceRef; readonly failure: RecordedFailure }
  | { readonly tag: ResolutionTag.FanOut; readonly entries: readonly FanOutEntry[] }
  | { readonly tag: ResolutionTag.NoMatch }
  | { readonly tag: ResolutionTag.Ambiguous }
  | { readonly tag: ResolutionTag.Rejected; readonly code: string }
  | { readonly tag: ResolutionTag.Unsupported; readonly code: string };

/** A command's result; `ordinal` numbers the commands in arrival order, from 1. */
export interface StepResult {
  readonly commandId: string;
  readonly ordinal: number;
  readonly atMs: number;
  readonly resolution: Resolution;
}

/**
 * A command the population answered, under the digest of its content
 * (docs/kernel/semantics/POPULATION-SEMANTICS-SPEC.md#message-key-correlation).
 */
export interface LedgerEntry {
  readonly commandId: string;
  readonly digest: string;
  readonly result: StepResult;
}

/** A consumed Timer-start occurrence. */
export interface TimerOccurrence {
  readonly deploymentId: number;
  readonly startEvent: string;
  readonly dueMs: number;
}

export enum DeploymentOutcomeTag {
  Deployed = "deployed",
  Refused = "refused",
}

export type DeploymentOutcome =
  | { readonly tag: DeploymentOutcomeTag.Deployed }
  | { readonly tag: DeploymentOutcomeTag.Refused; readonly code: string };

export interface DeploymentResult {
  readonly deploymentId: number;
  readonly definitionRef: string;
  readonly versions: readonly (readonly [string, number])[];
  readonly outcome: DeploymentOutcome;
}

export enum WithdrawalOutcomeTag {
  Withdrawn = "withdrawn",
  Rejected = "rejected",
  Unsupported = "unsupported",
}

/** What a withdrawal answers: the deployment withdrawn, or why it is refused. */
export type WithdrawalOutcome =
  | { readonly tag: WithdrawalOutcomeTag.Withdrawn }
  | { readonly tag: WithdrawalOutcomeTag.Rejected; readonly code: string }
  | { readonly tag: WithdrawalOutcomeTag.Unsupported; readonly code: string };

export interface WithdrawalResult {
  readonly deploymentId: number;
  readonly atMs: number;
  readonly outcome: WithdrawalOutcome;
}

export interface Instance {
  readonly deployment: Deployment;
  readonly state: State;
}

export enum StimulusTag {
  Deploy = "deploy",
  DeployRefused = "deployRefused",
  Input = "input",
  Command = "command",
  Withdraw = "withdraw",
}

/**
 * One population scenario stimulus, in scenario order: a deployment, an input for the instance of `script`, or a
 * command with its logical time and the digest of its content, which the harness computes.
 */
export type Stimulus =
  | {
      readonly tag: StimulusTag.Deploy;
      readonly definitionRef: string;
      readonly ref: DeploymentRef;
      readonly program: Program;
      readonly atMs: number;
    }
  /** A deployment whose program the reader or the assembly refused with `code`. */
  | {
      readonly tag: StimulusTag.DeployRefused;
      readonly definitionRef: string;
      readonly ref: DeploymentRef;
      readonly code: string;
      readonly atMs: number;
    }
  | {
      readonly tag: StimulusTag.Input;
      readonly instanceId: string;
      readonly definitionRef: string;
      readonly commandId: string;
      readonly input: Input;
    }
  | { readonly tag: StimulusTag.Command; readonly command: Command; readonly atMs: number; readonly digest: string }
  /**
   * The withdrawal of the registered deployment `deploymentId` at `atMs`, CIB's deletion of a deployment
   * (`RepositoryService#deleteDeployment`): the registry then restores the previous deployment of each key it was current
   * for, with its Message, Signal and Conditional starts, a restored Timer start counting from `atMs`, and numbers later
   * versions by the highest remaining one (`AbstractDefinitionDeployer.java:322-328`). Refused until P2 (`population.ts`).
   */
  | { readonly tag: StimulusTag.Withdraw; readonly deploymentId: number; readonly atMs: number };

export interface Result {
  readonly deployments: readonly DeploymentResult[];
  readonly steps: readonly StepResult[];
  /** Ordered by process instance identifier, whatever order they started in. */
  readonly instances: readonly Instance[];
  /** The instance inputs that did not commit, with their failures. */
  readonly inputFailures: readonly (readonly [string, RecordedFailure])[];
  /** The committed instance inputs whose intents reached a receiver, with the fan-out of those intents. */
  readonly inputCascades: readonly (readonly [string, readonly FanOutEntry[]])[];
  /** Every withdrawal in scenario order. */
  readonly withdrawals: readonly WithdrawalResult[];
}

/** `part` after its UTF-8 byte length, `<len>:<part>`, as `calledInstanceId` writes a part. */
const lengthPrefixed = (part: string): string => `${utf8ByteSize(part)}:${part}`;

/**
 * What started the instance a command starts at `startEvent` of a deployment, spelled out:
 * `start:<len>:<commandId>:<len>:<deploymentId>:<len>:<startEvent>`.
 */
const startText = (commandId: string, deploymentId: number, startEvent: string): string =>
  `start:${lengthPrefixed(commandId)}:${lengthPrefixed(String(deploymentId))}:${lengthPrefixed(startEvent)}`;

/** The suffix a body's identity adds to an emitter's key in `emitterText`. */
function roleSuffix(role: ActivationRole): string {
  const spelled = activationRoleSpelled(role);
  return spelled === null ? "" : `:${spelled}`;
}

/**
 * What a throw adds to `startText`: its own occurrence `emitter` as one length-prefixed key
 * `<len>:<processInstanceId>:<len>:<publicElementId>:<activation>`, written as `calledInstanceId` writes an occurrence,
 * and `:multiInstanceBody` after it for a body's identity, as the wire spells the element's own counter by absence.
 */
const emitterText = (emitter: OccurrenceRef): string =>
  `:${lengthPrefixed(`${lengthPrefixed(emitter.processInstanceId)}:${lengthPrefixed(emitter.element)}:${emitter.activation}${roleSuffix(spelledRole(emitter))}`)}`;

/**
 * The identity of the instance a command starts at `startEvent` of a deployment
 * (docs/kernel/semantics/POPULATION-SEMANTICS-SPEC.md#message-key-correlation): `startText`, by its digest when it is long
 * (`derivedInstanceId`), so a command starts at most one instance per deployment and start Event and a retried command can
 * never start a second one.
 */
export function startedInstanceId(commandId: string, deploymentId: number, startEvent: string): string {
  return derivedInstanceId(startText(commandId, deploymentId, startEvent), deploymentId);
}

/**
 * The identity of the instance a thrown Signal's intent starts at `startEvent` of a deployment, in the cascade the
 * command `commandId` began (docs/kernel/semantics/POPULATION-SEMANTICS-SPEC.md#signal-broadcasts): `startText`, then the
 * throw's own occurrence (`emitterText`), so two throws of one cascade never start the same instance; by its digest when
 * it is long (`derivedInstanceId`), so a chain of instances that start one another goes on without end.
 */
export function cascadeInstanceId(commandId: string, deploymentId: number, startEvent: string, emitter: OccurrenceRef): string {
  return derivedInstanceId(startText(commandId, deploymentId, startEvent) + emitterText(emitter), deploymentId);
}
