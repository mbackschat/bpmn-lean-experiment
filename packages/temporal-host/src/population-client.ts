/**
 * A population's client: it registers deployments with the population ingress and submits population commands to it, each
 * by an Update, and starts no ingress (`population-creation.ts`): where none runs that its creation opened, every call
 * fails with `PopulationGoneError`, once no record answers it. Every
 * call names the chain configuration it expects, and an ingress running with another refuses it
 * (`host.population.configurationConflict`). A refusal before acceptance is answered as `{ refused }`, unless time alone
 * ends it: then the ingress did not take the request, which is thrown (`NotTakenError`). A command answered
 * `pending`, since the ingress lets only a few Updates wait for their answers, is read back from `populationResult`.
 *
 * A pending command that the ingress holds no longer has settled, and its first answer stands in its record
 * (`population-record.ts`), which the client then reads; so it does once the ingress closed for good, or ended while the
 * command waited in its Update. Without a record, or with the record of other content, the answer is lost
 * (`AnswerLostError`, or the Update's own failure): the Namespace's retention period removed the record, the ingress
 * closed before it settled the command, or the answer was a refusal of other content. The client never submits it again
 * by itself, since without a record the command would act a second time.
 *
 * A refusal speaks of one sending only: an earlier one of the same content may wait in the queue or have settled, its
 * caller's connection lost since. So before a caller is told that a command or a registration was refused, the client
 * asks for that one, which costs a refused command one Query and one read of its record. Behind a refusal for the moment
 * it waits for that one's answer while it is pending, and answers it. A refusal for good, as of another configuration,
 * stays one, and tells what the look found (`PopulationRefusal.earlier`), never a success, whatever the record holds. If the
 * look cannot tell, the call fails otherwise than by the refusal: once a read saw the command pending and nothing holds its
 * answer any more (`AnswerLostError`), and after a read that failed, or `refusedReads` in a row that the server had no room
 * for, of which none is a sign of an earlier sending; beside a refusal for good that failure names both (`EarlierUnreadError`).
 * Only a sending of which nothing is known, not even a refusal, is answered from the record alone (`Sending`). It cannot see
 * a sending still on its way to the ingress, and a caller that submits and reads by itself (`submit`, `answered`), as a
 * Timer's firing does, is told of the one sending alone.
 *
 * The server's refusal of an Update past the ingress's unfinished ones is no such answer but transport's, which the SDK's
 * client retries (RESOURCE_EXHAUSTED, ten attempts over about forty seconds) before it throws; a call that threw may be
 * made again, since a command's Update ID and a deployment's request identifier name it. An ingress Run that is ending
 * takes nothing either, and one whose fan-out needs what is left of it takes nothing until that fan-out can be carried,
 * which may last minutes (`nextRunCode`): the client asks again for about forty seconds, which covers the end of a Run but
 * not a long fan-out, and then throws.
 */
import {
  ApplicationFailure,
  ServiceError,
  WorkflowNotFoundError,
  WorkflowUpdateFailedError,
  isGrpcServiceError,
  type Client,
  type WorkflowHandle,
} from "@temporalio/client";

import { CapacityBound, Refuser, oversized } from "./capacity.js";
import { askDeployment } from "./deployment-read.js";
import type { HostConfig } from "./host-contract.js";
import { EarlierUnreadError, NotTakenError, inputSkippedCode, unlessNotTaken } from "./not-taken.js";
import {
  commandRecordWorkflowId,
  keyShardWorkflowId,
  populationCommandDigest,
  populationCommandUpdateId,
  populationIngressWorkflowId,
} from "./population-address.js";
import {
  type CommandAnswer,
  type CommandReading,
  type CommandRecordArgs,
  type DeploymentAnswer,
  type DeploymentRequest,
  type NewestVersions,
  type PopulationCommandOutcome,
  type CommandRecord,
  type PopulationIngressArgs,
  type PopulationRefusal,
  type PopulationResult,
  type RegisteredAnswer,
  type LabelledDeployment,
  type RegisteredDeployment,
  type RegistrationAnswer,
  type TakenCommand,
} from "./population-contract.js";
import { PopulationStandCause, type PopulationStand, type PopulationStanding, type RefusedMessage } from "./failing-step.js";
import type { JsonValue } from "./port.js";
import { noNotices } from "./signal-notices.js";
import { noUnanswered, type ToldMessage, type UnansweredMessage } from "./unanswered-messages.js";
import { requireIngress } from "./population-creation.js";
import { PopulationGoneError, PopulationStandsError, populationAbsentCode, populationEndedCode } from "./population-gone.js";
import { readingOf } from "./population-record.js";
import { nextRunCode } from "./population.js";
import { identifierRefusal, requestRefusal, type DeploymentVersions } from "./population-registration.js";
import { shardLostCode } from "./population-shards.js";
import { receiverUnansweredCode, silenceLimit, silenceToldAfterMs } from "./population-silent.js";
import { askByShard, keyShardOf, type DeploymentRequestRecord, type NameRecord } from "./population-keys.js";
import { decodedPayload, runHistoryEvents, workflowInput, type RunHistoryEvent } from "./run-history.js";
import { sendingBefore } from "./send-limit.js";
import { asksInstances, silentIn } from "./silent-places.js";
import { resendingSkipped, updateSkipped } from "./skipped-update.js";
import { isServersNotFound } from "./status-detail.js";
import type { PopulationHost, PopulationSighting } from "./process-port.js";
import { populationSighting } from "./population-sighting.js";
import {
  deploymentLabelQuery,
  deploymentProgramQuery,
  deploymentVersionsQuery,
  keyShardNewestQuery,
  keyShardReadQuery,
  keyShardRequestQuery,
  populationBacklogQuery,
  populationCommandUpdate,
  populationDeploymentsQuery,
  populationOrdinalsQuery,
  populationResultQuery,
  populationShardQuery,
  populationStandingQuery,
  registerDeploymentUpdate,
  rejectionType,
} from "./protocol.js";

type PopulationCommand = JsonValue & { readonly commandId: string };

type Ingress = (args: PopulationIngressArgs) => Promise<void>;

/** `pending` as the ingress tells it, with when its present step began. */
type StepPending = Extract<PopulationResult, { readonly kind: "pending" }> & { readonly stepSinceMs: number };

/**
 * The Update's answer, or the refusal the ingress's validator or handler raised or answered before it took the request,
 * thrown when it ends by itself. A request that a Worker skipped is sent again first (`skipped-update.ts`).
 */
async function refusing<T extends object>(call: () => Promise<T>): Promise<T | PopulationRefusal> {
  return unlessNotTaken<T>(Refuser.Ingress, await resendingSkipped(call).catch((error: unknown): PopulationRefusal => {
    if (error instanceof WorkflowUpdateFailedError && error.cause instanceof ApplicationFailure &&
        error.cause.type === rejectionType) {
      return { refused: error.cause.message };
    }
    if (updateSkipped(error)) throw new NotTakenError(inputSkippedCode);
    throw error;
  }));
}

/**
 * What one request's sending came to: `refused` for good, `notTaken` for the moment, or `uncertain`, when its failure says
 * nothing of the request. A value and not an exception, so that no later failure is taken for the sending's own.
 */
type Sending<T> =
  | { readonly kind: "answered"; readonly answer: T }
  | { readonly kind: "refused"; readonly code: string }
  | { readonly kind: "notTaken"; readonly error: NotTakenError }
  | { readonly kind: "uncertain"; readonly error: unknown };

/**
 * The longest pause between two reads of a pending command's answer: once at it, the 256 commands a queue holds ask for
 * fewer than a hundred Queries a second together. An answer stays readable for `populationCapacity.answerUnreadMs`, so
 * only reads that take or fail longer than that find it in the command's record alone.
 */
const longestPollMs = 5_000;

/** With the pauses `longestPollMs` caps, over 40 s: longer than an ending Run stays for its unread answers. */
const nextRunAttempts = 15;

/** gRPC's RESOURCE_EXHAUSTED ([status codes](https://grpc.github.io/grpc/core/md_doc_statuscodes.html)). */
const grpcResourceExhausted = 8;

/**
 * Whether the server only had no room for a Query: it buffers one for a Workflow whose task is under way and refuses the
 * next (`history.maxBufferedQueryCount`, Temporal Server 1.31.2). It says nothing of the command, so its client asks again.
 */
function queryRefused(error: unknown): boolean {
  for (let cause: unknown = error; cause instanceof Error; cause = cause.cause) {
    if (isGrpcServiceError(cause) && cause.code === grpcResourceExhausted) return true;
  }
  return false;
}

/**
 * After how many reads of a pending command's answer its client asks each time whether the ingress still runs. A closed
 * ingress answers Queries as it stood, `pending` for ever, so the check stays due until one was made: a throttled read or
 * check does not count as it, or a client whose due reads alone are throttled would read on without end.
 */
const readsPerCheck = 8;

/**
 * How many reads in a row the server may have no room for before their caller is told so. The SDK's client made each ten
 * times, over about forty seconds, so the client waits minutes for a look and never without end.
 */
const refusedReads = 4;

/**
 * How long one step of the ingress takes before its callers are told that the population stands, by their own clock against
 * the ingress's: longer than a command is refused after for an instance that does not answer, so that its caller hears that.
 */
const standsAfterMs = (): number => 1.5 * silenceLimit.ms;

/** How long `standing` and `sighting` wait for an answer: no longer than an operator's page may take. */
const operatorMs = 5_000;

/** The pause between two looks of a caller whose command's Update is not answered. */
const unansweredLookMs = 60_000;

/** What the ingress holds of a command, `gone` when there is no ingress to ask. */
type Held = PopulationResult | { readonly kind: "gone"; readonly error: PopulationGoneError };

/** What a read of a command found, or that the server had no room for it, which says nothing of the command. */
type Look = Held | { readonly kind: "unread"; readonly error: unknown };

/** A pending command's answer that can no longer be read; whether the command acted is not known from here. */
export class AnswerLostError extends Error {
  override readonly name = "AnswerLostError";
}

const answerGone = (command: PopulationCommand): AnswerLostError =>
  new AnswerLostError(`neither the ingress nor a record holds the answer of population command ${command.commandId}`);

/**
 * The first answer recorded for the command `commandId` of `population`, `null` when none is, or no longer. It is the
 * input of the record's Workflow, read from the first Event of its history, which takes no Worker and stands for one that
 * ended or was terminated as well.
 */
export async function readCommandRecord(client: Client, population: string, commandId: string): Promise<CommandRecord | null> {
  const workflowId = commandRecordWorkflowId(population, commandId);
  let started: RunHistoryEvent | undefined;
  try {
    ({ value: started = undefined } = await runHistoryEvents(client, workflowId).next());
  } catch (error) {
    if (!isGrpcServiceError(error)) throw error;
    if (isServersNotFound(error)) return null;
    // The service throws the bare failure, which the SDK's own calls wrap.
    throw new ServiceError(`the command record ${workflowId} could not be read`, { cause: error });
  }
  // Read as none, it would let the command act a second time; an operator finds the record by the Workflow ID.
  const args = await workflowInput<Partial<CommandRecordArgs>>(client, workflowId, started).catch((cause: unknown): never => {
    throw new TypeError(`the command record ${workflowId} cannot be decoded`, { cause });
  });
  if (args?.record?.answer?.commandId !== commandId) throw new TypeError(`the command record ${workflowId} holds no answer`);
  return args.record;
}

export class PopulationClient implements PopulationHost {
  /**
   * `config` is the configuration the ingress is expected to start its chains under; `pollMs` is the pause before the
   * second read of a pending answer, each later one half as long again up to `longestPollMs`, so a poll adds at most about
   * half of what the command took.
   */
  constructor(
    private readonly client: Client,
    readonly population: string,
    private readonly config: HostConfig,
    private readonly pollMs = 200,
  ) {}

  /** What `call`, an Update or a Query, answers, or that the ingress is gone instead of the server's word that it found none. */
  private async reached<T>(call: () => Promise<T>): Promise<T> {
    try {
      return await call();
    } catch (error) {
      if (error instanceof WorkflowNotFoundError) await this.requireIngress(error);
      throw error;
    }
  }

  /** Throws `PopulationGoneError` when there is no ingress; when that cannot be read, `failed`, which raised the question. */
  private async requireIngress(failed?: unknown): Promise<void> {
    await requireIngress(this.client, this.population).catch((error: unknown): never => {
      throw failed === undefined || error instanceof PopulationGoneError ? error : failed;
    });
  }

  /** What an ingress that runs answers a Query with, `null` for one not opened; a closed one would answer as it stood. */
  private async asked<T>(query: () => Promise<T | null>): Promise<T> {
    await this.requireIngress();
    const answer = await this.reached(query);
    if (answer === null) throw new PopulationGoneError(populationAbsentCode, this.population);
    return answer;
  }

  /** `refusing` of an Update of the ingress; one that is not opened is gone, whose refusal is none of the request. */
  private async updated<T extends object>(call: () => Promise<T | { readonly refused: string }>): Promise<T | PopulationRefusal> {
    const answer = await refusing(() => this.reached(call));
    if ("refused" in answer && answer.refused === populationAbsentCode) throw new PopulationGoneError(populationAbsentCode, this.population);
    return answer as T | PopulationRefusal;
  }

  /**
   * The refusal with `code` of a command that is too large to send (`oversized`), or that the population is gone. A command's digest
   * covers its content, so no earlier sending of it was ever taken either, and none is looked for.
   */
  private async unsent(code: string): Promise<{ readonly refused: string }> {
    await this.requireIngress();
    return { refused: code };
  }

  /** What `call` came to once a Run of the ingress takes it, asked again while it takes nothing, `nextRunAttempts` times in all. */
  private async sent<T extends object>(call: () => Promise<T | { readonly refused: string }>): Promise<Sending<T>> {
    for (let attempt = 1, pauseMs = this.pollMs; ; attempt += 1, pauseMs = Math.min(longestPollMs, pauseMs * 1.7)) {
      try {
        const answer = await this.updated(call);
        return "refused" in answer ? { kind: "refused", code: answer.refused } : { kind: "answered", answer };
      } catch (error) {
        if (!(error instanceof NotTakenError)) return { kind: "uncertain", error };
        if (error.code !== nextRunCode || attempt === nextRunAttempts) return { kind: "notTaken", error };
      }
      await new Promise((resolve) => setTimeout(resolve, pauseMs));
    }
  }

  /**
   * Registers a deployment. A request's record is written after every other record of its deployment, so one that is found
   * after a refusal shows a complete registration: its answer stands for a refusal for the moment and beside one for good.
   * None shows nothing: an earlier sending may be registering, its deployment visible before its record, or on its way.
   *
   * One that is too large to send is refused without a sending, and may have a record all the same: its digest is that of the
   * version's own program, and neither of its label nor of the processes it was assembled with (`DeploymentRequest`).
   */
  async registerDeployment(request: Omit<DeploymentRequest, "config">): Promise<RegistrationAnswer> {
    const tooLarge = requestRefusal(request);
    if (tooLarge !== null) await this.requireIngress();
    const sending: Sending<RegisteredAnswer> = tooLarge !== null ? { kind: "refused", code: tooLarge }
      : await this.sent<RegisteredAnswer>(() => this.ingress().executeUpdate(registerDeploymentUpdate, {
        args: [{ ...request, config: this.config }],
      }));
    const recorded = async (): Promise<DeploymentAnswer | null> => {
      if (identifierRefusal(request) !== null) return null;
      const record = await this.recordedRequest(request.deploymentRequestId);
      return record?.digest === request.digest ? record.answer : null;
    };
    switch (sending.kind) {
      case "answered": return sending.answer;
      case "uncertain": throw sending.error;
      case "notTaken": {
        const answer = await recorded();
        if (answer === null) throw sending.error;
        return answer;
      }
      case "refused": {
        const answer = await recorded().catch((cause: unknown): never => {
          throw cause instanceof PopulationGoneError ? cause : new EarlierUnreadError(sending.code, cause);
        });
        return answer === null ? { refused: sending.code } : { refused: sending.code, earlier: answer };
      }
    }
  }

  /**
   * What a deployment request's key shard records of it, `null` when it was never registered. The shard outlives an ingress
   * that ended, and a population begun anew has none, so the ingress is asked for first, which takes no Worker.
   */
  async deployment(deploymentRequestId: string): Promise<DeploymentRequestRecord | null> {
    await this.requireIngress();
    return this.recordedRequest(deploymentRequestId);
  }

  /** The request's record, `null` without one. */
  private async recordedRequest(deploymentRequestId: string): Promise<DeploymentRequestRecord | null> {
    return (await this.atKeyShard(keyShardOf("request", deploymentRequestId), (shard) => shard.query(keyShardRequestQuery, deploymentRequestId)))?.record ?? null;
  }

  /**
   * What an open key shard answers, `null` for one that was never opened. Where it is missing or not open the ingress tells
   * whether it ever opened it; one it did may have been opened since the look, and is lost if a second look finds none either.
   */
  private async atKeyShard<T>(shard: number, ask: (shard: WorkflowHandle) => Promise<T | null>): Promise<T | null> {
    const look = () => ask(this.client.workflow.getHandle(keyShardWorkflowId(this.population, shard)))
      .catch((error: unknown) => {
        if (error instanceof WorkflowNotFoundError) return null;
        throw error;
      });
    const first = await look();
    if (first !== null) return first;
    if (!await this.asked(() => this.ingress().query(populationShardQuery, { kind: "keys", shard }))) return null;
    const second = await look();
    if (second === null) throw new NotTakenError(shardLostCode);
    return second;
  }

  /**
   * What a program calling the processes `keys` is assembled from, and its own `keys` numbered from. Another deployment may be
   * registering between the two reads or writing the records they read, so what they tell may not fit together, or be over when
   * it is used: only the registration decides that (`AssembledFor`).
   */
  async newestVersions(keys: readonly string[]): Promise<NewestVersions> {
    const ordinals = await this.asked(() => this.ingress().query(populationOrdinalsQuery));
    const found = await Promise.all(askByShard({ keys, names: [] }, keyShardOf)
      .map(([shard, asked]) => this.atKeyShard(shard, (handle) => handle.query(keyShardNewestQuery, asked.keys))));
    return { ordinals, newest: found.flatMap((newest) => newest ?? []) };
  }

  async messageStarters(names: readonly string[]): Promise<readonly NameRecord[]> {
    await this.requireIngress();
    const found = await Promise.all(askByShard({ keys: [], names }, keyShardOf)
      .map(([shard, asked]) => this.atKeyShard(shard, (handle) => handle.query(keyShardReadQuery, asked))));
    return found.flatMap((records) => records?.names ?? []);
  }

  /**
   * Every registered deployment that Temporal can still tell, with its program, in deploy order: the ingress names the deployments and each deployment's Workflow answers its program. A lost one is left out
   * (`askDeployment`), so one deployment, superseded or not, never fails the reading of the others.
   */
  async deployments(): Promise<readonly RegisteredDeployment[]> {
    const deploymentIds = await this.deploymentIds();
    return (await Promise.all(deploymentIds.map((deploymentId) => this.registered(deploymentId)))).filter((held) => held !== null);
  }

  /** The registered deployment `deploymentId` with its program, `null` when it is lost. */
  async registered(deploymentId: number): Promise<RegisteredDeployment | null> {
    const held = await askDeployment(this.client, this.population, deploymentId, (deployment) => deployment.query(deploymentProgramQuery));
    return held === null ? null : { deploymentId, program: held.answer };
  }

  /** The version the registered deployment `deploymentId` gave each process of its own document, `null` when it is lost. */
  async registeredVersions(deploymentId: number): Promise<DeploymentVersions | null> {
    return (await askDeployment(this.client, this.population, deploymentId, (deployment) => deployment.query(deploymentVersionsQuery)))?.answer ?? null;
  }

  /** The ordinals of every registered deployment in deploy order, a lost one included. */
  async deploymentIds(): Promise<readonly number[]> {
    return this.asked(() => this.ingress().query(populationDeploymentsQuery));
  }

  /** The registered deployment `deploymentId` with its label, `null` when it is lost. */
  async labelled(deploymentId: number): Promise<LabelledDeployment | null> {
    const held = await askDeployment(this.client, this.population, deploymentId, (deployment) => deployment.query(deploymentLabelQuery));
    return held === null ? null : { deploymentId, ...held.answer };
  }

  /**
   * Submit a command in the population scenario contract's form, `kind` its step kind; its answer once it settled. An
   * ingress that ends fails the Updates that wait, a command's too whose record it wrote before, so the record judges a
   * failure of which nothing else is known, and a refusal for the moment is judged by what the ingress holds as well.
   */
  async command(kind: string, command: PopulationCommand): Promise<CommandAnswer | PopulationRefusal> {
    const tooLarge = oversized(CapacityBound.Stimulus, command);
    if (tooLarge !== null) return this.unsent(tooLarge);
    const sending = await this.unlessStanding(kind, command, this.sent<PopulationCommandOutcome>(() => this.update(kind, command)));
    switch (sending.kind) {
      case "answered": return sending.answer.kind === "answered" ? sending.answer.answer : this.awaited(kind, command);
      case "uncertain": return this.recordedOr(kind, command, sending.error);
      case "notTaken": {
        const earlier = await this.fate(kind, command, { taken: false, waits: true });
        if (earlier.kind !== "settled") throw sending.error;
        return earlier.answer;
      }
      case "refused": {
        // The settings a sending names are no part of the command's content, so an earlier answer never stands for their refusal.
        const earlier = await this.earlier(kind, command, sending.code);
        return earlier === null ? { refused: sending.code } : { refused: sending.code, earlier };
      }
    }
  }

  /**
   * What `sending` comes to, or that the ingress stands with the command, which its unanswered Update never tells: a look
   * that fails says nothing, as the Update goes on.
   */
  private async unlessStanding<T>(kind: string, command: PopulationCommand, sending: Promise<T>): Promise<T> {
    const over = sending.then(() => true, () => true);
    for (;;) {
      let looks: ReturnType<typeof setTimeout> | undefined;
      const settled = await Promise.race([over, new Promise<false>((resolve) => { looks = setTimeout(() => { resolve(false); }, unansweredLookMs); })]);
      clearTimeout(looks);
      if (settled) return sending;
      const held = await this.recorded(command.commandId, populationCommandDigest(kind, command)).catch(() => null);
      if (held?.kind === "pending" && held.standing !== undefined) throw new PopulationStandsError(held.standing, this.population);
    }
  }

  /** The answer of a command the ingress took, read once it settled. */
  private async awaited(kind: string, command: PopulationCommand): Promise<CommandAnswer> {
    let fate: PopulationResult;
    try {
      fate = await this.fate(kind, command, { taken: true, waits: true });
    } catch (error) {
      return this.recordedOr(kind, command, error);
    }
    if (fate.kind !== "settled") throw answerGone(command);
    return fate.answer;
  }

  /** The command's recorded answer, and without one, or when it cannot be read, `error`, which left it open whether the command settled. */
  private async recordedOr(kind: string, command: PopulationCommand, error: unknown): Promise<CommandAnswer> {
    const answer = await this.recordedAnswer(kind, command).catch(() => null);
    if (answer === null) throw error;
    return answer;
  }

  /**
   * What is known of an earlier sending of a command refused for good with `code`, `null` when neither the ingress nor a
   * record knows one. Where the ingress could not be asked the record alone may still tell; if it does not, the look says nothing.
   */
  private async earlier(kind: string, command: PopulationCommand, code: string): Promise<TakenCommand | null> {
    try {
      const fate = await this.fate(kind, command, { taken: false, waits: false });
      return fate.kind === "unknown" ? null : fate;
    } catch (cause) {
      const answer = await this.recordedAnswer(kind, command).catch(() => null);
      if (answer === null) throw new EarlierUnreadError(code, cause);
      return { kind: "settled", answer };
    }
  }

  /**
   * What became of a command: `waits` reads on while it is pending, a pause apart. One that was `taken`, or that a read
   * saw pending, is never `unknown` after it: its answer is lost then. `refusedReads` reads in a row that the server had
   * no room for fail as the last of them, since whether an ingress took the command stays open. Nobody waits for one that
   * stands (`PopulationStandsError`).
   */
  private async fate(kind: string, command: PopulationCommand, { taken, waits }: { readonly taken: boolean; readonly waits: boolean }): Promise<PopulationResult> {
    let accepted = taken;
    let unread = 0;
    for (let pauseMs = this.pollMs, unchecked = 1; ; pauseMs = Math.min(longestPollMs, pauseMs * 1.5), unchecked += 1) {
      const due = unchecked >= readsPerCheck;
      const held = await this.look(kind, command, due);
      if (due && held.kind !== "unread") unchecked = 0;
      switch (held.kind) {
        case "settled": return held;
        case "unknown":
          if (accepted) throw answerGone(command);
          return held;
        case "gone":
          throw accepted ? answerGone(command) : held.error;
        case "pending":
          if (!waits) return held;
          if (held.standing !== undefined) throw new PopulationStandsError(held.standing, this.population);
          [accepted, unread] = [true, 0];
          break;
        case "unread":
          unread += 1;
          if (unread === refusedReads) throw held.error;
          break;
      }
      // The commands of one burst turn pending together, so each spreads its reads over the second half of its pause.
      await new Promise((resolve) => setTimeout(resolve, pauseMs * (1 + Math.random()) / 2));
    }
  }

  /** One submission of a command, for a caller that repeats a refused one and reads a pending answer itself (`answered`). */
  async submit(kind: string, command: PopulationCommand): Promise<PopulationCommandOutcome | PopulationRefusal> {
    const tooLarge = oversized(CapacityBound.Stimulus, command);
    return tooLarge !== null ? this.unsent(tooLarge) : this.updated(() => this.update(kind, command));
  }

  /**
   * Read number `reads`, from 1, of the answer of a command that was `pending`; `null` while it still is, or while the
   * server had no room for a read at which no check is due (`readsPerCheck`). At one that is, the read fails, so that its
   * caller, which counts the reads, makes the same one again.
   */
  async answered(kind: string, command: PopulationCommand, reads: number): Promise<CommandAnswer | null> {
    const due = reads % readsPerCheck === 0;
    const held = await this.look(kind, command, due);
    if (due && held.kind === "unread") throw held.error;
    if (held.kind === "unknown" || held.kind === "gone") throw answerGone(command);
    return held.kind === "settled" ? held.answer : null;
  }

  /**
   * One read of what became of a command: `unknown` when neither the ingress nor a record holds it, `gone` when there is no
   * ingress to ask and no record, `unread` when the server had no room for it. When the check is `due`, or the ingress says
   * that it stands, a `pending` answer is told only once the ingress was seen to run, and `unread` says as well that the
   * check was not finished.
   */
  private async look(kind: string, command: PopulationCommand, due: boolean): Promise<Look> {
    const unread = (error: unknown): Look => {
      if (queryRefused(error)) return { kind: "unread", error };
      throw error;
    };
    const read = () => this.recorded(command.commandId, populationCommandDigest(kind, command)).catch(unread);
    let held = await read();
    if (held.kind === "pending") {
      if (!due && held.standing === undefined) return held;
      const closed = await this.closed().catch(unread);
      if (closed === false) return held;
      if (closed !== true) return closed;
      // It may have settled the command and closed since that read.
      held = await read();
    }
    if (held.kind === "settled" || held.kind === "unread") return held;
    // The record is written before the ingress settles the command, so an ingress that holds it no longer left it.
    const answer = await this.recordedAnswer(kind, command);
    if (answer !== null) return { kind: "settled", answer };
    if (held.kind === "pending") throw new AnswerLostError(`the population ingress closed before it answered command ${command.commandId}`);
    return held;
  }

  /** The answer the command's record holds for its content, `null` without a record or with other content's. */
  async recordedAnswer(kind: string, command: PopulationCommand): Promise<CommandAnswer | null> {
    const record = await readCommandRecord(this.client, this.population, command.commandId);
    return record !== null && record.digest === populationCommandDigest(kind, command) ? record.answer : null;
  }

  private update(kind: string, command: PopulationCommand): Promise<PopulationCommandOutcome> {
    const request = {
      commandId: command.commandId, kind, command, digest: populationCommandDigest(kind, command), config: this.config,
    };
    return this.ingress().executeUpdate(populationCommandUpdate, { args: [request], updateId: populationCommandUpdateId(request) });
  }

  /** Whether the ingress ended other than by continuing as new, which it does only when it failed or was ended from outside. */
  private async closed(): Promise<boolean> {
    return requireIngress(this.client, this.population).then(() => false, (error: unknown): boolean => {
      if (error instanceof PopulationGoneError && error.code === populationEndedCode) return true;
      throw error;
    });
  }

  /**
   * The command's first answer from its record, and without one what the ingress holds. The record goes first since it
   * alone stays the same: the ingress says `pending` while a repeat waits, for ever once it closed, and answers with the
   * repeat's ordinal after it. It costs a command not settled yet one read more, and a settled one no Query and so no
   * Worker. An `unknown` command may have settled and been forgotten since the first look, so its record is read again.
   * Without a record an ingress that ended tells nothing, though its last Run still answers, so whether it runs is asked too.
   */
  async result(commandId: string, digest: string | null = null): Promise<CommandReading> {
    const settled = async (): Promise<CommandReading | null> => {
      const record = await readCommandRecord(this.client, this.population, commandId);
      return record === null ? null : readingOf(record, digest);
    };
    const first = await settled();
    if (first !== null) return first;
    const held = await this.recorded(commandId, digest).catch(async (error: unknown): Promise<never> => {
      await this.requireIngress(error);
      throw error;
    });
    const later = held.kind === "settled" || held.kind === "pending" ? null : await settled();
    if (later !== null) return later;
    if (held.kind === "gone") throw held.error;
    if (held.kind !== "settled") await this.requireIngress();
    return held;
  }

  /**
   * What the ingress holds of the command `commandId`, with `digest` of the one with that content only
   * (`populationResult`). One whose present step takes longer than `standsAfterMs` stands.
   */
  private async recorded(commandId: string, digest: string | null): Promise<Held> {
    try {
      const held = await this.reached(() => this.ingress().query(populationResultQuery, commandId, digest)) as PopulationResult | StepPending | { readonly kind: "absent" };
      if (held.kind === "absent") return { kind: "gone", error: new PopulationGoneError(populationAbsentCode, this.population) };
      if (held.kind !== "pending" || !("stepSinceMs" in held)) return held;
      const { stepSinceMs, ...pending } = held;
      return pending.standing === undefined && Date.now() - stepSinceMs >= standsAfterMs() ? { ...pending, standing: receiverUnansweredCode } : pending;
    } catch (error) {
      if (error instanceof PopulationGoneError) return { kind: "gone", error };
      throw error;
    }
  }

  standing(): Promise<PopulationStanding> {
    return sendingBefore(Date.now() + operatorMs, () => this.toldOfItself());
  }

  private async toldOfItself(): Promise<PopulationStanding> {
    try {
      const { standing, stepSinceMs, deploymentSinceMs, waiting, notices, looksFor, unanswered } = await this.asked(() => this.ingress().query(populationStandingQuery));
      const waits = (cause: PopulationStandCause.StepWaits | PopulationStandCause.DeploymentWaits, sinceMs: number | null): readonly PopulationStand[] =>
        sinceMs !== null && Date.now() - sinceMs >= standsAfterMs() ? [{ cause, sinceMs }] : [];
      const codes = standing.map((code): PopulationStand =>
        ({ cause: code === shardLostCode ? PopulationStandCause.ShardLost : PopulationStandCause.ActionFailed, sinceMs: null }));
      // A step may wait for what a code tells or for something else, which nobody could tell apart here.
      const silent = stepSinceMs === null || Date.now() - stepSinceMs < silenceToldAfterMs() ? []
        // Whatever keeps the server from showing it, what the ingress told already matters more than the name.
        : await this.silentInstance(stepSinceMs, looksFor).catch(() => []);
      // An instance that is named says why the step takes so long.
      const step = silent.length > 0 ? [] : waits(PopulationStandCause.StepWaits, stepSinceMs);
      const stands = [...codes, ...silent, ...step, ...waits(PopulationStandCause.DeploymentWaits, deploymentSinceMs)];
      return { stands, waiting, notices, unanswered: { sinceMs: unanswered.sinceMs, messages: await this.withChains(unanswered.messages) } };
    } catch (error) {
      if (error instanceof PopulationGoneError) return { stands: [{ cause: PopulationStandCause.Gone, sinceMs: null }], waiting: null, notices: noNotices, unanswered: noUnanswered };
      throw error;
    }
  }

  /**
   * The instance that the ingress's step, under way since `sinceMs`, waits for, as the server shows its pending Activity; nothing
   * where that names none.
   */
  private async silentInstance(sinceMs: number, message: ToldMessage | null): Promise<readonly PopulationStand[]> {
    const { workflowService, options: { namespace } } = this.client;
    const { pendingActivities } = await workflowService.describeWorkflowExecution({ namespace, execution: { workflowId: populationIngressWorkflowId(this.population) } });
    for (const { activityType, heartbeatDetails } of pendingActivities ?? []) {
      const [payload] = heartbeatDetails?.payloads ?? [];
      if (payload === undefined || !asksInstances(activityType?.name)) continue;
      const left = await decodedPayload<unknown>(this.client, { type: "activity", namespace, isLocal: false }, payload);
      const found = silentIn(activityType.name, left, Date.now());
      if (found === null) continue;
      const { asked, workflowId, others } = found;
      return [{ cause: PopulationStandCause.InstanceSilent, sinceMs, asked, chain: { workflowId, memo: await this.memoOf(workflowId) }, others, message }];
    }
    return [];
  }

  /** `messages` with their instances, each asked for once. */
  private async withChains(messages: readonly UnansweredMessage[]): Promise<readonly RefusedMessage[]> {
    const chains = new Map(await Promise.all([...new Set(messages.map(({ workflowId }) => workflowId))].map(async (workflowId) =>
      [workflowId, { workflowId, memo: await this.memoOf(workflowId) }] as const)));
    return messages.map(({ workflowId, ...message }) => ({ ...message, chain: chains.get(workflowId)! }));
  }

  /** The memo of the chain `workflowId`, `null` where it has none or the server does not show it, so that the chain goes without the name of its instance. */
  private async memoOf(workflowId: string): Promise<Readonly<Record<string, JsonValue>> | null> {
    const { memo } = await this.client.workflow.getHandle(workflowId).describe().catch(() => ({ memo: undefined }));
    return (memo ?? null) as Readonly<Record<string, JsonValue>> | null;
  }

  sighting(): Promise<PopulationSighting> {
    return sendingBefore(Date.now() + operatorMs, () => populationSighting(this.client, this.population));
  }

  backlog(): Promise<number> {
    return this.asked(() => this.ingress().query(populationBacklogQuery));
  }

  private ingress() {
    return this.client.workflow.getHandle<Ingress>(populationIngressWorkflowId(this.population));
  }
}
