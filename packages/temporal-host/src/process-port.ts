/**
 * The process and population operations a client of the host uses, as ports: `ProcessClient` and `PopulationClient`
 * realize them over Temporal and the memory host in process. It imports nothing from the Temporal SDK, so its users
 * type-check without the SDK.
 */
import type { FailingChains, FailingReason, PopulationStanding } from "./failing-step.js";
import type { CommandResult, HoldRelease, HostConfig, HostSnapshot, ReleaseReceipt } from "./host-contract.js";
import type { PageKind, PublicationPage } from "./publication.js";
import type {
  CommandAnswer,
  DeploymentRequest,
  PopulationRefusal,
  CommandReading,
  PopulationScope,
  LabelledDeployment,
  NewestVersions,
  RegisteredDeployment,
  RegistrationAnswer,
} from "./population-contract.js";
import type { DeploymentRequestRecord, NameRecord } from "./population-keys.js";
import type { DeploymentVersions } from "./population-registration.js";
import type { JsonValue, OccurrenceId } from "./port.js";
import type { PendingStep } from "./untaken-steps.js";

export interface StartRequest {
  readonly workflowId: string;
  readonly program: JsonValue;
  readonly config: HostConfig;
  /** The start stimulus, in the scenario contract's form. */
  readonly start: JsonValue;
  /**
   * The population the instance registers its Message and Signal waits with, and the deployment it runs; its
   * population's commands reach them. Absent, only an addressed delivery reaches them.
   */
  readonly population?: PopulationScope;
  /**
   * Caller-owned facts about the start, returned verbatim by `describe`; the host never reads them. A start the
   * population makes has no caller and retains `populationStartMemo`.
   */
  readonly memo?: Readonly<Record<string, JsonValue>>;
}

/**
 * The canonical state observation, `null` before a committed start, and `values`, what one task of that same state sees
 * under the names asked for, `null` where it is not open. One answer, since a form's task and values read one after the
 * other could be of two moments.
 */
export interface TaskObservation {
  readonly state: JsonValue;
  readonly values: JsonValue;
}

/**
 * What a chain the population started retains of its start, as a caller's start retains its own memo: such a start has
 * no caller to say what it runs. `null` for a memo of another form.
 */
export interface PopulationStarted extends PopulationScope {
  readonly processInstanceId: string;
}

export function populationStartMemo(started: PopulationStarted): Readonly<Record<string, JsonValue>> {
  const { population, deploymentId, processInstanceId } = started;
  return { populationStart: { population, deploymentId, processInstanceId } };
}

export function populationStarted(memo: Readonly<Record<string, JsonValue>> | null): PopulationStarted | null {
  const started = memo?.["populationStart"] as Partial<Record<keyof PopulationStarted, JsonValue>> | null | undefined;
  if (started === null || typeof started !== "object") return null;
  const { population, deploymentId, processInstanceId } = started;
  return typeof population === "string" && typeof deploymentId === "number" && typeof processInstanceId === "string"
    ? { population, deploymentId, processInstanceId }
    : null;
}

/** How a chain stands on Temporal, which says nothing of the instance: that may have ended or halted in a chain that runs. */
export enum ChainState {
  Running = "running",
  /** It closed by itself, or by a failure, a time limit or a cancellation, whose status does not tell whose doing it was. */
  Ended = "ended",
  /**
   * It was terminated, which the host never does. That need be nobody's act: the server terminates a Run itself once its
   * history passes the hard limit (`enforceHistorySizeCheck`).
   */
  EndedOutside = "endedOutside",
}

/**
 * The chain was terminated (`ChainState.EndedOutside`) and its last Run answers no Query: what a reader has of it is all
 * there is. That lasts unless somebody resets the chain, or a Worker that can run it again answers, so a later reading may
 * succeed.
 */
export class EndedUnreadableError extends Error {
  override readonly name = "EndedUnreadableError";

  constructor(workflowId: string, cause: unknown) {
    super(`the chain ${workflowId} was terminated and answers no Query`, { cause });
  }
}

/** The server had no room for a question to its list, mostly as the Namespace was at its limit of such questions a second. It says nothing of the chains. */
export class ListRefusedError extends Error {
  override readonly name = "ListRefusedError";

  constructor(cause: unknown) {
    super("the server has no room for a question to its list of Workflows at the moment", { cause });
  }
}

/** The member of a chain's memo that holds the mark of its last step (`change-mark.ts`). */
export const changeMarkMember = "changeMark";

/**
 * The mark that the Run `runId` with `memo` shows, `run:number`: another one than before tells that the chain made a step since, or
 * continues in another Run, and the same one that it did not. Within one Run the greater number is the later step; marks of two Runs
 * have no order. A Run that has made no step yet, as a new one for a moment, has the number 0. `null` where the memo is none that a
 * chain leaves.
 */
export function changeMark(runId: string, memo: Readonly<Record<string, JsonValue>> | null): string | null {
  const step = memo === null ? null : memo[changeMarkMember] ?? 0;
  return Number.isSafeInteger(step) && (step as number) >= 0 ? `${runId}:${String(step)}` : null;
}

/** A chain as Temporal retains it. */
export interface ProcessDescription {
  readonly workflowId: string;
  /** The chain's first Run, as its own snapshot names it (`HostSnapshot.firstRunId`). */
  readonly firstRunId: string;
  readonly workflowType: string;
  readonly taskQueue: string;
  readonly chain: ChainState;
  readonly memo: Readonly<Record<string, JsonValue>> | null;
  /** The mark of the chain's last step at this description (`changeMark`), which the server knows at once. */
  readonly mark: string | null;
  /** The Activities of the chain's current Run that do a step's work, for `readUntakenSteps`; `null` where the server's answer lacked something of one. */
  readonly pending: readonly PendingStep[] | null;
  /** How the attempts of the chain's step end once five in a row have failed (`failing-chains.ts`), `null` for every other chain. */
  readonly failing: FailingReason | null;
}

/**
 * What a reader is told of a chain's publication, whichever of its Runs published it. `headRevision` is the head of the
 * whole chain at this reading, also beside what an earlier Run published, and never less than what an earlier reading told.
 *
 * `pending`: an earlier Run holds what was asked for and is being read, so the same request is answered a little later.
 * `paused` says that this Run was not found, or could not be read several times, and is tried again only after a minute or
 * more; how a Run failed is thrown to one caller.
 *
 * A gap is `early` where the Run was gone although the time for which Temporal keeps it had not passed, or was not known.
 */
export type PublicationReading =
  | Extract<PublicationPage, { readonly kind: PageKind.Available }>
  | (Extract<PublicationPage, { readonly kind: PageKind.Gap }> & { readonly headRevision: number; readonly early: boolean })
  | { readonly kind: "pending"; readonly paused: boolean };

/** How many chains one page holds; the server allows 1,000 (`frontend.visibilityMaxPageSize`, Server 1.31.2). */
export const listedChainsAtOnce = 500;

/**
 * A chain as its last Run stands in the list. `startedMs` is the start of that Run, so a chain that began after some time is
 * always among those listed from that time on, while one listed there may have begun long before. `memo` is `null` where the
 * chain has none and where it does not decode, which another client's may not. `mark` is as `ProcessDescription.mark` tells it, but
 * the list is written after the Workflow, so it may still be an earlier one.
 */
export type ListedChain = Readonly<{ workflowId: string; memo: Readonly<Record<string, JsonValue>> | null; startedMs: number; mark: string | null }>;

/** `next` asks for the page behind this one and holds only for the same question; `null` on the last page. */
export type ListedChains = Readonly<{ chains: readonly ListedChain[]; next: string | null }>;

/** What a release is told: its receipt, or the code its chain refused it with, whose hold it left as it was. */
export type ReleaseAnswer = ReleaseReceipt | { readonly kind: "refused"; readonly code: string };

/**
 * The process chains by Workflow ID. A chain's refusal of an input is its `rejected` verdict; an input the chain only had
 * no room for at that moment is thrown as `NotTakenError`, since a verdict is recorded and that input was never judged.
 */
export interface ProcessHost {
  /** Commits only with its answer: a committed start that its chain could not answer for is thrown (`HostSnapshot.startAnswered`). */
  start(request: StartRequest): Promise<CommandResult>;
  /**
   * Submits an input. Under the `updateId` of its content (`inputUpdateId`) it is one input however often it is sent: one
   * that committed is answered as the first time, its instance ended since or not, for as long as the chain remembers it
   * (`input-ledger.ts`). Without one every call is judged on its own.
   *
   * A caller that stops waiting at some moment names it as `sendBeforeEpochMs`. From then on the call sends nothing any
   * more, so it does not take effect behind the back of whoever took the matter over. What it sent before may still arrive.
   * Once a Run accepted the input the call waits on for its answer, beyond that time too (`sendingBefore` ends that wait).
   */
  command(workflowId: string, stimulus: JsonValue, updateId?: string, sendBeforeEpochMs?: number): Promise<CommandResult>;
  /** As `command`. */
  deliver(workflowId: string, stimulus: JsonValue, updateId?: string, sendBeforeEpochMs?: number): Promise<CommandResult>;
  /**
   * Permits one more attempt of a held step (`HostSnapshot.holds`). Named by its content, a release is one however often it
   * is sent, and told its first receipt for as long as the chain remembers that it used its permission. It is sent as an
   * input is: a lost answer is thrown and never told as a refusal. A Run that is closing is asked again while it runs, and
   * the next one only when that Run closed without taking it, to which the hold went with its number. `sendBeforeEpochMs` is
   * as `command` takes it, and stated by every caller: `Infinity` for one that waits however long it takes.
   */
  release(workflowId: string, release: HoldRelease, sendBeforeEpochMs: number): Promise<ReleaseAnswer>;
  observation(workflowId: string): Promise<JsonValue>;
  /** As `observation`, with what the open User Task `task` shows under each of `names`. */
  taskObservation(workflowId: string, task: OccurrenceId, names: readonly string[]): Promise<TaskObservation>;
  hostView(workflowId: string): Promise<HostSnapshot>;
  /**
   * At most `limit` pairs of batches, 100 without one, after `afterRevision`, as far back as Temporal holds the chain's
   * Runs (`earlier-runs.ts`). Throws `EndedUnreadableError` for a chain that was terminated and answers no more.
   */
  publication(workflowId: string, afterRevision: number, limit?: number): Promise<PublicationReading>;
  /** `null` when Temporal retains no chain under the Workflow ID. */
  describe(workflowId: string): Promise<ProcessDescription | null>;
  /**
   * What a start that committed nothing was answered, for a chain that has ended; `null` where the chain does not tell, as one
   * that was terminated or that Temporal removed meanwhile. It takes no Worker, and of a chain that still runs it waits for the end.
   */
  startVerdict(workflowId: string): Promise<CommandResult | null>;
  /**
   * The running chains of the engine on `taskQueue` whose step fails again and again, and beside them the population's own
   * Workflows (`failing-chains.ts`). It takes no Worker.
   */
  failing(taskQueue: string): Promise<FailingChains>;
  /**
   * One page of the chains on `taskQueue` whose last Run began at `sinceMs` or later (`listed-chains.ts`), ended ones included unless only
   * those `running` are asked for. It takes no Worker. Throws `ListRefusedError` where the server has no room for the question.
   */
  instancesSince(taskQueue: string, sinceMs: number | null, page: string | null, running?: boolean): Promise<ListedChains>;
  /**
   * One page of the chains on `taskQueue` that the server closed at `sinceMs` or later, as `instancesSince` lists them, those that somebody ended
   * by hand included. One that somebody reset stands in it though it runs, by the Run that the server closed for that.
   */
  endedSince(taskQueue: string, sinceMs: number, page: string | null): Promise<ListedChains>;
  /** For how long Temporal keeps a Run that ended, `null` where it does not say; it takes no Worker. */
  retentionMs(): Promise<number | null>;
}

/**
 * One population's ingress as its caller uses it, under the chain configuration the caller gave: a registration or
 * command under another configuration than the running ingress's is refused (`host.population.configurationConflict`),
 * as is a command past the stimulus bound. Such a refusal before acceptance is answered as `{ refused }`; a refusal time
 * alone ends, as a full queue's, is thrown as `NotTakenError`, and any other thrown error is the infrastructure's. Either
 * way the caller may make the same request again. A refusal speaks of one sending: one that time alone ends is told only
 * when no earlier sending is known, whose answer it is otherwise, and one for good tells what is known of an earlier one
 * (`PopulationRefusal.earlier`), so nobody records it as the verdict of a request that took effect. Readings take no
 * configuration, as the ingress's Queries do.
 *
 * Nothing here creates a population. Where none was created, or its ingress ended, every call but `registered` fails with
 * `PopulationGoneError`, unless a record still answers it.
 */
/** What the server says of a population's ingress. */
export enum PopulationSightingKind {
  Running = "running",
  /** It holds no such Workflow or no such Namespace. */
  Absent = "absent",
  Ended = "ended",
}

/**
 * `firstRunId` names the population as long as it lives. The pair of `runStartedMs`, the start of the ingress's present Run,
 * and `historyLength`, the Events of that Run, only grows, so a smaller one than before tells an older state of the server.
 */
export type PopulationSighting =
  | Readonly<{ kind: PopulationSightingKind.Running; firstRunId: string; runStartedMs: number; historyLength: number }>
  | Readonly<{ kind: PopulationSightingKind.Absent | PopulationSightingKind.Ended }>;

export interface PopulationHost {
  readonly population: string;
  /**
   * Registers a deployment; the same request identifier answers as before, with another digest it is refused. A refusal
   * before acceptance answers in the same `{ refused }` form, unrecorded; `earlier` beside a refusal is the request's
   * recorded answer.
   */
  registerDeployment(request: Omit<DeploymentRequest, "config">): Promise<RegistrationAnswer>;
  /**
   * The digest a deployment request was registered with and the answer it received, `null` when it was never registered.
   * A caller that holds a program compares the digest: the deployment runs the registered one.
   */
  deployment(deploymentRequestId: string): Promise<DeploymentRequestRecord | null>;
  /**
   * Every registered deployment that Temporal can still tell, with its program, in deploy order. A lost one is left out: its Workflow was deleted, its retention ended, or it closed where nobody can read it.
   */
  deployments(): Promise<readonly RegisteredDeployment[]>;
  /**
   * The deployment that registered as `deploymentId`, with its program; `null` when it is lost. The ordinal must come from a
   * registration's answer: the Workflow alone does not tell a deployment from one refused after its Workflow started.
   */
  registered(deploymentId: number): Promise<RegisteredDeployment | null>;
  /** The version `registered`'s deployment gave each process of its own document, `null` when it is lost. */
  registeredVersions(deploymentId: number): Promise<DeploymentVersions | null>;
  /**
   * How many deploy ordinals the population gave out, refused deployments' included, and the newest version of each of `keys`,
   * none for a key no registered deployment contains. It may be over by the time it is used, which a registration made with it tells
   * (`DeploymentRequest.assembledFor`, refused `calledOvertakenCode`).
   */
  newestVersions(keys: readonly string[]): Promise<NewestVersions>;
  /** The processes whose current deployment begins with a Message of each of `names`, none for a name that no process ever began with. It may be over as soon. */
  messageStarters(names: readonly string[]): Promise<readonly NameRecord[]>;
  /** The ordinals of every registered deployment in deploy order, a lost one included: the ingress alone tells them. */
  deploymentIds(): Promise<readonly number[]>;
  /** As `registered`, with the label in place of the program. */
  labelled(deploymentId: number): Promise<LabelledDeployment | null>;
  /**
   * Submits a command in the population scenario contract's form, `kind` its step kind; its answer once it settled, or
   * the ingress's refusal before acceptance. Refused for good while an earlier sending could not be looked for, it fails
   * with the refusal instead (`EarlierUnreadError`), and so does a registration. Nobody waits for a command that the ingress
   * took and stands with (`PopulationStandsError`): it settles once the ingress goes on, and `result` tells it.
   */
  command(kind: string, command: JsonValue & { readonly commandId: string }): Promise<CommandAnswer | PopulationRefusal>;
  /**
   * A command's recorded answer, from a population that ended as well; `unknown` when never submitted or no longer retained.
   * A settled answer is read from its record and takes no Worker. Any other is the ingress's: while no Worker runs it, nobody
   * can tell whether it holds the command, so the call fails after its client's deadline and never says `unknown`. With
   * `digest` (`populationCommandDigest`) the command of that content alone is meant: another one under the identifier is
   * `unknown` while it is open, and `otherContent` once it settled.
   */
  result(commandId: string, digest?: string): Promise<CommandReading>;
  /**
   * Why the population does not go on, how near it is to taking no further instance that waits, and which Signals did not reach everybody. The ingress answers from what it does now, so a Workflow that
   * cannot be replayed is found by the step that waits for it, once that took fifteen minutes, and one nobody asks is not. An
   * instance that does not answer is named after two minutes, from what the server shows of the ingress.
   * It takes a Worker, and fails after five seconds without an answer.
   */
  standing(): Promise<PopulationStanding>;
  /** Which population the server holds under this name; it takes no Worker, and fails after five seconds without an answer. */
  sighting(): Promise<PopulationSighting>;
  /** How many commands and hand-offs the ingress has queued, in flight or waiting for room. */
  backlog(): Promise<number>;
}
