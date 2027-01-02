/**
 * An in-process `ProcessHost` for tests of the host's clients: each chain is one kernel state applied through the same
 * pure core the Workflow uses (`applyInput`, the publication log, the host clock rule), with no Temporal server.
 *
 * It realizes only what a client observes: start verdicts under a Workflow ID used once, Update verdicts (a rejection
 * carries no revision, as a refused Update never enters history), queries, populations run by the same driver as the
 * population ingress Workflow (`population-memory.ts`) over the host's own chains, and the retained description. It
 * judges every candidate against the same capacity bounds (`chain-candidate.ts`), halts a chain as the Workflow does when a
 * registration is refused, and holds the step of a host arrival whose wait is open and which does not commit
 * (`held-steps.ts`). A host arrival is built as the Workflow builds it (`arrivalInput`), so it commits under the host's own
 * command identifier. The release of a held step judges a Timer's firing at once, as the Workflow does; an effect's makes
 * its run one that is under way again, whose answer the test brings by `arrive`. An arrival names no
 * run of its work, as a host that runs none has none under way: it is taken for the run now open, so the late answer of an
 * earlier run, which the Workflow drops, cannot be told here. A population runs its driver at the host clock as soon as a command or
 * a chain's committed input gives it work, so a thrown Signal reaches its receivers before the input's caller resumes,
 * unless the ingress deferred its hand-off: the chain then carries it, as the Workflow does, and it is delivered once a
 * later input frees room. The caller resumes without waiting for the ingress's answer, where the Workflow's Update
 * waits for one, a deferral included. It
 * drives no timers or Activities; a test that needs them uses the hosted witnesses. It has no Runs and answers every call
 * before the next, so it never refuses one for the Updates or the Event History of a Run (`host.capacity.updates`,
 * `host.capacity.updatesInFlight`, `host.capacity.history`), nor does it need the Workflow's exception for an input that
 * ends its instance or withdraws an Activity, which it judges by the same bounds as every other. Nor does it join a repeat that a Run of Temporal
 * joins by its Update ID alone: it remembers a committed input only under a name of the form `inputUpdateId` makes of its
 * content, and judges one sent again under any other ID as a new input. A continuation drops the answers of refused
 * deliveries it has no room for; this host never continues, so once a chain answered more than the ledger's 1,024
 * deliveries, most of them refusals, it can hold fewer committed ones than the Workflow and take a larger input. It admits a
 * program itself, as it starts or registers it, and keeps a registration that admission refuses, where the ingress takes any
 * program it can decode and leaves its admission to the sender and the Worker (`run-verdict.ts`).
 */
import { randomUUID } from "node:crypto";

import { admittingPort, type AdmittingPort } from "./admitting-port.js";
import { canonicalJson } from "./canonical-json.js";
import type { FailingChains } from "./failing-step.js";
import { CapacityBound, Refuser, canonicalBytes, capacityCode, chainCapacity, oversized, oversizedStart } from "./capacity.js";
import { InputOrigin, derivedRefusal, judgeCommitted, noCarry, startBound, withDelivery, type ChainFrame, type HeldCarry, type Judged, type Origin } from "./chain-candidate.js";
import {
  Scheduling,
  workflowType,
  type CommandResult,
  type HoldRelease,
  type HostConfig,
  type HostSnapshot,
  owedSignals,
  snapshotView,
  workflowClosed,
  workflowUnknown,
} from "./host-contract.js";
import {
  ArrivalKind, applyInput, arrivalCommandId, arrivalInput, awaited, clockStimulus, decodeRouted, effectKey, hostInstant, hostOwnsLogicalTime, hostScheduled, hostScheduledInput, hostWork, readOrRefusal,
  timerKey, WorkKind, type InputArrival, type ReadOrRefused,
} from "./host-machine.js";
import {
  arrivalCause, changesHeld, heldStepChanged, heldSteps, malformedRelease, noHolds, readsAsRelease, releasedWork, rememberedReceipt, stillHeld, usableAnswer, withHold, withoutHold,
  type HoldCause, type Holds,
} from "./held-steps.js";
import { answeredInput, remembered, type RecordedInput } from "./input-ledger.js";
import { endsByItself, unlessNotTaken } from "./not-taken.js";
import { inputUpdateId, populationCommandDigest, processInstanceWorkflowId } from "./population-address.js";
import { PopulationGoneError, populationAbsentCode } from "./population-gone.js";
import type {
  CommandAnswer,
  DeploymentAnswer,
  PopulationRefusal,
  CommandReading,
  PopulationScope,
  RegisteredAnswer,
  LabelledDeployment,
  NewestVersions,
  RegisteredDeployment,
  UnsettledEmit,
} from "./population-contract.js";
import { continuationBound } from "./population-carry.js";
import { historyBudget } from "./population-history.js";
import type { DeploymentRequestRecord } from "./population-keys.js";
import type { RegistrationRefusalCode } from "./population-registry.js";
import { MemoryPopulation, type PopulationChain, type PopulationChains } from "./population-memory.js";
import { noNotices } from "./signal-notices.js";
import { noUnanswered } from "./unanswered-messages.js";
import { MemoryTimers, type MemoryTimerHost } from "./timer-memory.js";
import { populationPort } from "./population-port.js";
import { configurationConflict, populationCapacity } from "./population.js";
import { registeredDeploymentIds, requestRefusal, waitingRoom } from "./population-registration.js";

export { admittingPort } from "./admitting-port.js";
export { MemoryPopulation, heldChains, type PopulationChain, type PopulationChains } from "./population-memory.js";
export { populationPort } from "./population-port.js";
export type { MemoryTimerHost } from "./timer-memory.js";
import { Route, type DecodedStimulus, type HostView, type JsonValue, type KernelPort, type OccurrenceId, type PopulationPort, type WaitView } from "./port.js";
import { PageKind, initialCursor, openLog, readPage, type PublicationLog } from "./publication.js";
import { ChainState, PopulationSightingKind, listedChainsAtOnce, populationStartMemo, type ListedChains, type PopulationHost, type ProcessDescription, type ProcessHost, type PublicationReading, type ReleaseAnswer, type StartRequest, type TaskObservation } from "./process-port.js";

/** The kernel's status name for an instance that has not ended (`Kernel.InstanceStatus.statusName`). */
const running = "running";

interface Chain<P, S> {
  readonly program: P;
  readonly programBytes: number;
  readonly config: HostConfig;
  readonly population: PopulationScope | null;
  readonly memo: Readonly<Record<string, JsonValue>> | null;
  instance: { readonly state: S; readonly view: HostView } | null;
  log: PublicationLog;
  /** The steps that rest until a person releases them. */
  holds: Holds;
  /** The callers' inputs that committed under a content's name, which the Workflow remembers the same way. */
  inputs: readonly RecordedInput[];
  /** What the chain's last commit left it to carry, whole; its population knows which of the emits are settled since (`#held`). */
  carry: HeldCarry;
  /** How many steps the chain made, each of which moves its mark: what it took, whatever became of it. */
  steps: number;
  /** When it made the last one, by the host clock. */
  steppedMs: number;
}

/** One population of the memory host: its chain configuration, its driver and each registered deployment's wire program, label and Run. */
interface HeldPopulation<P, S, M> {
  readonly config: HostConfig;
  readonly driver: MemoryPopulation<P, S, M>;
  readonly programs: Map<number, { readonly wire: JsonValue; readonly bytes: number; readonly label: JsonValue; readonly runId: string }>;
}

export interface MemoryProcessHostOptions {
  readonly taskQueue: string;
  /** Workflow time in epoch milliseconds, stamped on inputs under durable scheduling. */
  readonly now?: () => number;
  /** Lowers every population ingress's continuation bound, as `PopulationIngressArgs.continuationBytes` does, for tests. */
  readonly populationContinuationBytes?: number;
}

/** A `ProcessHost` whose test can also deliver what the Workflow itself would: a due timer or an effect's result. */
export interface MemoryProcessHost extends ProcessHost {
  /**
   * What the host's own work brings, at the host clock: of a `timerFire` stimulus the Timer of `occurrence` due at
   * `logicalTimeMs`, of an `effectResult` the `outcome` of the run of `occurrence` that is open now. Nothing else of the
   * stimulus is read, its command identifier included, since the host names its arrivals itself (`arrivalCommandId`). One
   * whose wait is gone is answered unread and changes nothing; any other that does not commit holds its step, an outcome
   * the kernel cannot read included, and is answered as `held` with the hold's reason. A stimulus that names no such work,
   * or that of a held step, which is not under way until its release, or states a time of its own, is the
   * test's mistake and throws, as does any for a chain under external scheduling, which has no such arrivals: its caller
   * submits `timerFire` and `effectResult`.
   */
  arrive(workflowId: string, stimulus: JsonValue): Promise<CommandResult>;
  /** A caller's Timer firing, as `ProcessClient.timerFire`: accepted only by a chain started with `Scheduling.External`. */
  timerFire(workflowId: string, stimulus: JsonValue, updateId?: string): Promise<CommandResult>;
  /** A caller's effect result, as `ProcessClient.effectResult`: accepted only by a chain started with `Scheduling.External`. */
  effectResult(workflowId: string, stimulus: JsonValue, updateId?: string): Promise<CommandResult>;
  /** The chain's encoded kernel state, `null` before a committed start, as the Workflow's `state` query answers it. */
  state(workflowId: string): Promise<JsonValue>;
  /** The population `name` over this host's chains, whose chains run under `config`. */
  population(name: string, config: HostConfig): PopulationHost;
  /** `population`, once `name` was created with `config` for its chains; one that is there stays as it is (`population-creation.ts`). */
  createPopulation(name: string, config: HostConfig): PopulationHost;
  /** The drivers of the Timer starts of this host's populations. */
  readonly timers: MemoryTimerHost;
}

export class UnknownWorkflow extends Error {
  override readonly name = "UnknownWorkflow";
}

class MemoryHost<P, S, I, M> implements MemoryProcessHost {
  readonly #chains = new Map<string, Chain<P, S>>();
  /**
   * The memo of each start that left no chain here, whose program the codec could not read or admission refused, or which
   * the population made and nothing committed: its Workflow ID stays taken, as a closed Run holds it.
   */
  readonly #unstarted = new Map<string, Chain<P, S>["memo"]>();
  /** The answer to each start of a caller that committed nothing. */
  readonly #refusedStarts = new Map<string, CommandResult>();
  /** When each Workflow ID was first used, in that order, by the host clock. */
  readonly #startedMs = new Map<string, number>();
  readonly #populations = new Map<string, HeldPopulation<P, S, M>>();
  readonly timers: MemoryTimerHost;

  constructor(
    private readonly port: AdmittingPort<P, S, I>,
    private readonly populationPort: PopulationPort<P, S, M>,
    private readonly taskQueue: string,
    private readonly now: () => number,
    private readonly populationContinuationBytes: number | null,
  ) {
    this.timers = new MemoryTimers(populationPort, (name) => this.population(name, this.#population(name).config),
      ({ population, deploymentId }) => this.#population(population).driver.summaryOf(deploymentId), now);
  }

  async start(request: StartRequest): Promise<CommandResult> {
    if (this.#taken(request.workflowId)) return { outcome: "rejected", code: "workflow-already-started", revision: null };
    const tooLarge = oversizedStart(request);
    if (tooLarge !== null) return { outcome: "rejected", code: tooLarge, revision: null };
    const answer = this.#started(request);
    if (answer.outcome !== "committed") this.#refusedStarts.set(request.workflowId, answer);
    return answer;
  }

  #started(request: StartRequest): CommandResult {
    this.#startedMs.set(request.workflowId, this.now());
    const received = readOrRefusal("malformed-program", () => this.port.decodeProgram(request.program));
    if ("refused" in received) {
      this.#unstarted.set(request.workflowId, request.memo ?? null);
      return { outcome: "unsupported", code: received.refused, revision: null };
    }
    const program = received.read;
    const refusal = this.port.admit(program);
    // As a Run whose program is refused, the ID stays taken and nothing answers for an instance under it.
    if (refusal !== null) {
      this.#unstarted.set(request.workflowId, request.memo ?? null);
      return { outcome: "unsupported", code: refusal, revision: null };
    }
    const chain: Chain<P, S> = {
      program,
      programBytes: canonicalBytes(request.program),
      config: request.config,
      population: request.population ?? null,
      memo: request.memo ?? null,
      instance: null,
      log: openLog(initialCursor),
      holds: noHolds,
      inputs: [],
      carry: noCarry,
      steps: 0,
      steppedMs: this.now(),
    };
    this.#chains.set(request.workflowId, chain);
    const bound = startBound(this.#frame(chain), request.start);
    if (bound !== null) return { outcome: "rejected", code: capacityCode(bound), revision: null };
    this.#stepped(chain);
    const started = this.#apply(request.workflowId, chain, request.start, Route.Start);
    return started.outcome === "committed" ? started : { ...started, revision: null };
  }

  command(workflowId: string, stimulus: JsonValue, updateId?: string): Promise<CommandResult> {
    return this.#submit(workflowId, stimulus, Route.Command, updateId);
  }

  deliver(workflowId: string, stimulus: JsonValue, updateId?: string): Promise<CommandResult> {
    return this.#submit(workflowId, stimulus, Route.Deliver, updateId);
  }

  timerFire(workflowId: string, stimulus: JsonValue, updateId?: string): Promise<CommandResult> {
    return this.#submit(workflowId, stimulus, Route.TimerFire, updateId);
  }

  effectResult(workflowId: string, stimulus: JsonValue, updateId?: string): Promise<CommandResult> {
    return this.#submit(workflowId, stimulus, Route.EffectResult, updateId);
  }

  async arrive(workflowId: string, stimulus: JsonValue): Promise<CommandResult> {
    const chain = this.#chains.get(workflowId);
    if (chain === undefined) return { outcome: "rejected", code: workflowUnknown, revision: null };
    if (chain.instance === null || !this.#open(workflowId, chain)) return { outcome: "rejected", code: workflowClosed, revision: null };
    if (chain.config.scheduling !== Scheduling.Durable) throw new TypeError("only a chain under durable scheduling has host arrivals");
    this.#stepped(chain);
    const { kind, key, wait, outcome } = arrivalOf(chain.instance.view, stimulus);
    // Told before the outcome is read, as the Workflow drops such an arrival unread; the kernel names it by the same codes.
    if (wait === null) {
      return { outcome: "rejected", code: kind === ArrivalKind.Timer ? "unknown-timer" : "unknown-effect", revision: null };
    }
    if (chain.holds.open.some(({ work }) => work.key === key)) throw new TypeError("the work of a held step is not under way until its release");
    if (kind === ArrivalKind.Timer) return this.#settle(workflowId, chain, { kind, key, timer: wait.id, deadlineMs: hostWork(wait)!.dueMs! }, wait);
    const usable = usableAnswer(this.port, outcome, this.port.scriptOf(chain.program, wait) !== null);
    return "cause" in usable ? this.#hold(chain, wait, usable.cause) : this.#settle(workflowId, chain, { kind, key, effect: wait.id, result: usable.result }, wait);
  }

  async release(workflowId: string, release: HoldRelease): Promise<ReleaseAnswer> {
    const chain = this.#chains.get(workflowId);
    if (chain === undefined) return { kind: "refused", code: this.#taken(workflowId) ? workflowClosed : workflowUnknown };
    const updateId = inputUpdateId("releaseHold", release as unknown as JsonValue);
    const { commandId } = release;
    const first = answeredInput(chain.inputs, updateId);
    if (first !== null) return rememberedReceipt(first, commandId);
    if (chain.instance === null || !this.#open(workflowId, chain)) return { kind: "refused", code: workflowClosed };
    const tooLarge = oversized(CapacityBound.Stimulus, release);
    if (tooLarge !== null) return { kind: "refused", code: tooLarge };
    if (!readsAsRelease(release)) return { kind: "refused", code: malformedRelease };
    this.#stepped(chain);
    const permitted = releasedWork(chain.holds, chain.instance.view, workflowId, release);
    if (permitted === null) return { kind: "over", commandId };
    const { work, wait } = permitted;
    chain.holds = withoutHold(chain.holds, release.number);
    const revision = work.kind === WorkKind.Timer
      ? this.#settle(workflowId, chain, { kind: ArrivalKind.Timer, key: work.key, timer: wait.id, deadlineMs: work.dueMs }, wait).revision!
      : chain.log.cursor.revision;
    chain.inputs = remembered(chain.inputs, updateId, revision);
    return { kind: "released", commandId, revision };
  }

  population(name: string, config: HostConfig): PopulationHost {
    const held = (): HeldPopulation<P, S, M> => this.#population(name);
    /**
     * The ingress validator's refusal of a caller under another configuration, beside what is known of an `earlier`
     * sending, `null` for none. It answers as a later Run of the ingress: in the Run that took a command, Temporal joins
     * its repeat to it before the validator compares anything.
     */
    const conflicting = <E>(earlier: () => E | null): PopulationRefusal<E> | null => {
      const conflict = configurationConflict(held().config, config);
      if (conflict === null) return null;
      const known = earlier();
      return { refused: conflict, ...(known === null ? {} : { earlier: known }) };
    };
    return {
      population: name,
      registerDeployment: async (request) => {
        const { driver, programs } = held();
        const recorded = (): DeploymentAnswer | null => {
          const record = driver.requested(request.deploymentRequestId);
          return record?.digest === request.digest ? record.answer : null;
        };
        const besideEarlier = (code: string): PopulationRefusal<DeploymentAnswer> => {
          const known = recorded();
          return { refused: code, ...(known === null ? {} : { earlier: known }) };
        };
        const conflict = conflicting(recorded);
        if (conflict !== null) return conflict;
        const tooLarge = requestRefusal(request);
        if (tooLarge !== null) return besideEarlier(tooLarge);
        const received = readOrRefusal("malformed-program", () => this.port.decodeProgram(request.program));
        if ("refused" in received) return received;
        const program = received.read;
        if (!this.populationPort.publishedWithinBound(program)) {
          return { refused: capacityCode(CapacityBound.ElementIdentifier) };
        }
        const refusal = this.port.admit(program);
        const answer = driver.deploy(request.deploymentRequestId, request.digest,
          refusal === null ? program : { refused: refusal }, this.now(),
          (deploymentId) => { programs.set(deploymentId, { wire: request.program, bytes: canonicalBytes(request.program), label: request.label, runId: randomUUID() }); },
          request.assembledFor ?? null);
        if (!("refused" in answer)) return answer;
        return unlessNotTaken<RegisteredAnswer>(Refuser.Ingress, besideEarlier(answer.refused));
      },
      deployment: async (deploymentRequestId): Promise<DeploymentRequestRecord | null> => {
        // A copy, as a Query answers one: the caller's record is not the registry's.
        return structuredClone(held().driver.requested(deploymentRequestId) ?? null);
      },
      deployments: async (): Promise<readonly RegisteredDeployment[]> => {
        const { driver, programs } = held();
        return registeredDeploymentIds(driver.ingress).map((deploymentId) => ({ deploymentId, program: programs.get(deploymentId)?.wire ?? null }));
      },
      registered: async (deploymentId): Promise<RegisteredDeployment | null> => {
        const program = this.#populations.get(name)?.programs.get(deploymentId);
        return program === undefined ? null : { deploymentId, program: program.wire };
      },
      registeredVersions: async (deploymentId) => this.#populations.get(name)?.driver.versionsOf(deploymentId) ?? null,
      newestVersions: async (keys): Promise<NewestVersions> => {
        const { driver } = held();
        return { ordinals: driver.ingress.deployments, newest: driver.newestVersions(keys) };
      },
      messageStarters: async (names) => held().driver.messageStarters(names),
      deploymentIds: async (): Promise<readonly number[]> => registeredDeploymentIds(held().driver.ingress),
      labelled: async (deploymentId): Promise<LabelledDeployment | null> => {
        const deployment = this.#populations.get(name)?.programs.get(deploymentId);
        return deployment === undefined ? null : { deploymentId, runId: deployment.runId, label: deployment.label };
      },
      command: async (kind, command): Promise<CommandAnswer | PopulationRefusal> => {
        const { driver } = held();
        const digest = populationCommandDigest(kind, command);
        const conflict = conflicting(() => driver.recorded(command.commandId, digest));
        if (conflict !== null) return conflict;
        // The ingress's validator: a command the kernel's codec cannot read is refused before acceptance.
        const received = readOrRefusal("malformed-command", () => this.populationPort.decodeCommand(kind, command));
        if ("refused" in received) return received;
        const answered = driver.command(command.commandId, kind, command, digest, this.now());
        if (!("refused" in answered)) return answered.answer as unknown as CommandAnswer;
        // Behind a refusal for the moment an earlier sending's answer is the command's, as `PopulationClient` gives it.
        const earlier = driver.recorded(command.commandId, digest);
        return earlier?.kind === "settled" && endsByItself(Refuser.Ingress, answered.refused) ? earlier.answer
          : unlessNotTaken<CommandAnswer>(Refuser.Ingress, { refused: answered.refused });
      },
      result: async (commandId, digest): Promise<CommandReading> => {
        return held().driver.result(commandId, digest);
      },
      // It waits for nothing: a step that fails here throws to its caller. Asking creates no population.
      standing: async () => {
        const ingress = this.#populations.get(name)?.driver.ingress ?? null;
        return { stands: [], waiting: ingress === null ? null : waitingRoom(ingress), notices: ingress?.notices ?? noNotices, unanswered: noUnanswered };
      },
      // Its population lives and ends with the process, so one name is enough, and nothing it could lose is told.
      sighting: async () => this.#populations.has(name)
        ? { kind: PopulationSightingKind.Running, firstRunId: `memory:${name}`, runStartedMs: 0, historyLength: 1 }
        : { kind: PopulationSightingKind.Absent },
      backlog: async () => held().driver.backlog(),
    };
  }

  async observation(workflowId: string): Promise<JsonValue> {
    const chain = this.#chain(workflowId);
    return pagedAnswer(chain.instance === null ? null : this.port.observation(chain.program, chain.instance.state));
  }

  async taskObservation(workflowId: string, task: OccurrenceId, names: readonly string[]): Promise<TaskObservation> {
    const { program, instance } = this.#chain(workflowId);
    return pagedAnswer(instance === null ? { state: null, values: null } : {
      state: this.port.observation(program, instance.state), values: this.port.taskValues(program, instance.state, task, names),
    });
  }

  async state(workflowId: string): Promise<JsonValue> {
    const chain = this.#chain(workflowId);
    return pagedAnswer(chain.instance === null ? null : this.port.encodeState(chain.instance.state));
  }

  async hostView(workflowId: string): Promise<HostSnapshot> {
    const chain = this.#chain(workflowId);
    const code = this.#halt(workflowId, chain);
    const halt = code === null ? null : { commandId: "host:population", outcome: "unsupported", code };
    const open = this.#open(workflowId, chain);
    // One start holds a Workflow ID here for good, so the ID names the life, and the population answers within the start.
    return pagedAnswer({ firstRunId: workflowId, startAnswered: chain.instance !== null, revision: chain.log.cursor.revision, view: chain.instance === null ? null : snapshotView(chain.instance.view), halt,
      owed: chain.instance === null || open ? null : owedSignals(this.#held(workflowId, chain)),
      holds: open && chain.instance !== null ? heldSteps(chain.holds, chain.instance.view, (wait) => this.port.scriptOf(chain.program, wait) !== null) : [],
      // It starts no Activity, so no step waits for one.
      slots: { waiting: 0, givenBack: [] } });
  }

  async publication(workflowId: string, afterRevision: number, limit = 100): Promise<PublicationReading> {
    const { log } = this.#chain(workflowId);
    const page = readPage(log, afterRevision, limit);
    return page.kind === PageKind.Gap ? { ...page, headRevision: log.cursor.revision, early: false } : page;
  }

  /** As on Temporal, a chain whose instance is over still runs while the ingress has Signals of it to take. */
  #runs(workflowId: string): boolean {
    const chain = this.#chains.get(workflowId);
    return chain !== undefined && (this.#open(workflowId, chain) || this.#held(workflowId, chain).length > 0);
  }

  async startVerdict(workflowId: string): Promise<CommandResult | null> {
    return this.#refusedStarts.get(workflowId) ?? null;
  }

  async describe(workflowId: string): Promise<ProcessDescription | null> {
    const chain = this.#chains.get(workflowId);
    if (!this.#taken(workflowId)) return null;
    return { workflowId, firstRunId: workflowId, workflowType, taskQueue: this.taskQueue,
      chain: this.#runs(workflowId) ? ChainState.Running : ChainState.Ended,
      memo: chain?.memo ?? this.#unstarted.get(workflowId) ?? null, mark: this.#mark(workflowId),
      // No step waits for a Worker here: whoever drives this host submits the results.
      pending: [], failing: null };
  }

  /** None: a step that fails here throws to its caller. */
  async failing(): Promise<FailingChains> {
    return { chains: [], more: false, population: { parts: [], more: false } };
  }

  async instancesSince(_taskQueue: string, sinceMs: number | null, page: string | null, running = false): Promise<ListedChains> {
    const from = Number(page ?? 0);
    const begun = [...this.#startedMs].filter(([workflowId, startedMs]) => (sinceMs === null || startedMs >= sinceMs) && (!running || this.#runs(workflowId)));
    return this.#pageOf(begun, from);
  }

  async endedSince(_taskQueue: string, sinceMs: number, page: string | null): Promise<ListedChains> {
    const from = Number(page ?? 0);
    const ended = [...this.#startedMs].filter(([workflowId, startedMs]) => !this.#runs(workflowId) && (this.#chains.get(workflowId)?.steppedMs ?? startedMs) >= sinceMs);
    return this.#pageOf(ended, from);
  }

  #pageOf(all: readonly (readonly [string, number])[], from: number): ListedChains {
    const chains = all.slice(from, from + listedChainsAtOnce).map(([workflowId, startedMs]) =>
      ({ workflowId, startedMs, memo: this.#chains.get(workflowId)?.memo ?? this.#unstarted.get(workflowId) ?? null, mark: this.#mark(workflowId) }));
    return { chains, next: from + chains.length < all.length ? String(from + chains.length) : null };
  }

  /** Nothing is ever removed here. */
  async retentionMs(): Promise<null> {
    return null;
  }

  /**
   * The mark of the chain's last step. The population tells a chain that it refused its registration and that it took a Signal it had
   * held back, which are steps of the chain on Temporal; here it keeps both itself, so they stand beside the chain's own steps.
   */
  #mark(workflowId: string): string {
    const chain = this.#chains.get(workflowId);
    return chain === undefined ? `${workflowId}:0`
      : `${workflowId}:${String(chain.steps)}:${this.#halt(workflowId, chain) ?? ""}:${String(this.#held(workflowId, chain).length)}`;
  }

  #stepped(chain: Chain<P, S>): void {
    chain.steps += 1;
    chain.steppedMs = this.now();
  }

  /** Whether a start used the Workflow ID, a refused one included: it names one instance for good. */
  #taken(workflowId: string): boolean {
    return this.#chains.has(workflowId) || this.#unstarted.has(workflowId);
  }

  #chain(workflowId: string): Chain<P, S> {
    const chain = this.#chains.get(workflowId);
    if (chain === undefined) throw new UnknownWorkflow(workflowId);
    return chain;
  }

  /** Whether the instance takes inputs: it started, and neither ended nor halted. */
  #open(workflowId: string, chain: Chain<P, S>): boolean {
    return chain.instance !== null && chain.instance.view.status === running && this.#halt(workflowId, chain) === null;
  }

  /** The Signals the chain threw that its population holds back, which the ingress deferred. */
  #held(workflowId: string, chain: Chain<P, S>): readonly UnsettledEmit[] {
    return chain.population === null ? [] : this.#populations.get(chain.population.population)?.driver.held(workflowId) ?? [];
  }

  /** The code the chain halted with, that of a registration its population refused. */
  #halt(workflowId: string, chain: Chain<P, S>): RegistrationRefusalCode | null {
    const scope = chain.population;
    return scope === null ? null : this.#populations.get(scope.population)?.driver.halts.get(workflowId) ?? null;
  }

  #frame(chain: Pick<Chain<P, S>, "program" | "programBytes" | "config" | "population">): ChainFrame<P, S, I> {
    return { port: this.port, populationPort: this.populationPort, program: chain.program, programBytes: chain.programBytes, config: chain.config, population: chain.population };
  }

  /** `state`, which an input of `origin` left, judged as the Workflow judges it, with the emits the population has not settled. */
  #judge(workflowId: string, chain: Chain<P, S>, origin: Origin, commandId: string, state: S, view: HostView): Judged<S> {
    return judgeCommitted(this.#frame(chain), chain.log, { ...chain.carry, emits: this.#held(workflowId, chain) }, origin, commandId, state, view);
  }

  #population(name: string): HeldPopulation<P, S, M> {
    const held = this.#populations.get(name);
    if (held === undefined) throw new PopulationGoneError(populationAbsentCode, name);
    return held;
  }

  createPopulation(name: string, config: HostConfig): PopulationHost {
    if (!this.#populations.has(name)) this.#populations.set(name, {
      config: JSON.parse(canonicalJson(config)) as HostConfig,
      driver: new MemoryPopulation(this.populationPort, this.port.hostView, populationCapacity.receivers, this.#store(name, config),
        {
          population: name, config, rolloverEvents: null, continuationBytes: continuationBound(this.populationContinuationBytes),
          historyBytes: historyBudget.bytes, queryBytes: chainCapacity.queryBytes,
        },
        (instanceId) => processInstanceWorkflowId(name, instanceId)),
      programs: new Map(),
    });
    return this.population(name, config);
  }

  /** The chains of population `name`, as its driver reads them; a population start makes a chain under `config`. */
  #store(name: string, config: HostConfig): PopulationChains<P, S> {
    /** What a chain of deployment `deploymentId` is made with. */
    const made = (deploymentId: number, program: P) => {
      const registered = this.#population(name).programs.get(deploymentId);
      if (registered === undefined) throw new TypeError(`deployment ${String(deploymentId)} holds no program`);
      return { program, programBytes: registered.bytes, config, population: { population: name, deploymentId } };
    };
    return {
      taken: (workflowId) => this.#taken(workflowId),
      get: (workflowId) => {
        const chain = this.#chains.get(workflowId);
        if (chain === undefined || chain.instance === null || chain.population?.population !== name || !this.#open(workflowId, chain)) return undefined;
        return { deploymentId: chain.population.deploymentId, program: chain.program, state: chain.instance.state };
      },
      set: (workflowId, entry: PopulationChain<P, S>, commandId, origin) => {
        const chain = this.#chains.get(workflowId) ?? {
          ...made(entry.deploymentId, entry.program),
          memo: populationStartMemo({
            population: name, deploymentId: entry.deploymentId, processInstanceId: this.populationPort.instanceIdOf(entry.state),
          }),
          instance: null, log: openLog(initialCursor), holds: noHolds, inputs: [], carry: noCarry, steps: 0, steppedMs: this.now(),
        };
        const judged = this.#judge(workflowId, chain, origin, commandId, entry.state, this.port.hostView(chain.program, entry.state));
        if (!judged.committed) return { kind: "failed", failure: this.populationPort.capacityFailure(judged.code) };
        this.#chains.set(workflowId, chain);
        this.#startedMs.set(workflowId, this.now());
        this.#stepped(chain);
        this.#commit(chain, judged);
        return judged.answer;
      },
      refused: (workflowId, deploymentId, program, origin, input) =>
        derivedRefusal(this.#frame(this.#chains.get(workflowId) ?? made(deploymentId, program)), origin, input),
      unstarted: (workflowId, deploymentId, processInstanceId) => {
        this.#startedMs.set(workflowId, this.now());
        this.#unstarted.set(workflowId, populationStartMemo({ population: name, deploymentId, processInstanceId }));
      },
      answered: (workflowId, deliveryId, outcome) => {
        const chain = this.#chain(workflowId);
        this.#stepped(chain);
        chain.carry = withDelivery(chain.carry, deliveryId, outcome);
      },
      instant: (state, atMs) => hostInstant(this.port, state, atMs),
    };
  }

  async #submit(workflowId: string, stimulus: JsonValue, route: Route, updateId: string | undefined): Promise<CommandResult> {
    const chain = this.#chains.get(workflowId);
    if (chain === undefined) return { outcome: "rejected", code: this.#taken(workflowId) ? workflowClosed : workflowUnknown, revision: null };
    const first = answeredInput(chain.inputs, updateId);
    if (first !== null) return first;
    if (!this.#open(workflowId, chain)) return { outcome: "rejected", code: workflowClosed, revision: null };
    if (hostScheduled(route, chain.config.scheduling)) return { outcome: "rejected", code: hostScheduledInput, revision: null };
    const tooLarge = oversized(CapacityBound.Stimulus, stimulus);
    if (tooLarge !== null) return { outcome: "rejected", code: tooLarge, revision: null };
    this.#stepped(chain);
    const result = this.#apply(workflowId, chain, stimulus, route);
    // The answer's revision: what the input threw may have come back to the chain and committed more by now.
    if (result.revision !== null && result.outcome === "committed") chain.inputs = remembered(chain.inputs, updateId, result.revision);
    return result;
  }

  #commit(chain: Chain<P, S>, judged: Extract<Judged<S>, { committed: true }>): void {
    chain.instance = { state: judged.state, view: judged.view };
    chain.log = judged.log;
    chain.carry = judged.carry;
    chain.holds = stillHeld(chain.holds, judged.view);
  }

  /** Applies `arrival`, whose wait is open, or holds its step. */
  #settle(workflowId: string, chain: Chain<P, S>, arrival: InputArrival, wait: WaitView): CommandResult {
    const input = arrivalInput(this.port, arrival, wait, hostInstant(this.port, chain.instance?.state ?? null, this.now()));
    const judged = this.#take(workflowId, chain, { commandId: arrivalCommandId(arrival), input }, false);
    return judged.committed ? { outcome: "committed", code: null, revision: judged.log.cursor.revision }
      : this.#hold(chain, wait, arrivalCause(arrival, judged, this.port.scriptOf(chain.program, wait) !== null));
  }

  /** Holds the step whose work `wait` asks for. */
  #hold(chain: Chain<P, S>, wait: WaitView, cause: HoldCause): CommandResult {
    chain.holds = withHold(chain.holds, wait, hostWork(wait)!, cause, this.now());
    return { outcome: "held", code: cause.reason, revision: chain.log.cursor.revision };
  }

  /** `stimulus` as the input `route` takes, under durable scheduling at the host's instant. */
  #decoded(chain: Chain<P, S>, stimulus: JsonValue, route: Route): ReadOrRefused<DecodedStimulus<I>> {
    const clocked = chain.config.scheduling === Scheduling.Durable
      ? clockStimulus(stimulus, hostInstant(this.port, chain.instance?.state ?? null, this.now()))
      : stimulus;
    return clocked === null ? { refused: hostOwnsLogicalTime } : decodeRouted(this.port, route, clocked,
      chain.instance === null ? null : { program: chain.program, state: chain.instance.state });
  }

  /** A caller's input. One over a bound is the caller's rejection, as the Workflow's validator refuses it. */
  #apply(workflowId: string, chain: Chain<P, S>, stimulus: JsonValue, route: Route): CommandResult {
    const decoded = this.#decoded(chain, stimulus, route);
    if ("refused" in decoded) return { outcome: "rejected", code: decoded.refused, revision: null };
    const judged = this.#take(workflowId, chain, decoded.read, true);
    if (judged.committed) return { outcome: "committed", code: null, revision: judged.log.cursor.revision };
    if (judged.capacity) return { outcome: "rejected", code: judged.code, revision: null };
    return { outcome: judged.outcome, code: judged.code, revision: judged.rejected ? null : chain.log.cursor.revision };
  }

  /**
   * One of the chain's own inputs through the kernel and its bounds; under a population, what it committed goes there. A
   * caller's that would change the attempt of a held step is refused, whatever it is.
   */
  #take(workflowId: string, chain: Chain<P, S>, { commandId, input }: DecodedStimulus<I>, callers: boolean): Judged<S> {
    const applied = applyInput(this.port, chain.program, chain.instance?.state ?? null, input);
    if (!applied.committed) return applied;
    const judged = this.#judge(workflowId, chain, { kind: InputOrigin.Chain }, commandId, applied.state, applied.view);
    if (!judged.committed) return judged;
    if (callers && changesHeld(chain.holds, judged.view)) return heldStepChanged;
    this.#commit(chain, judged);
    const scope = chain.population;
    if (scope !== null) {
      const population = this.#population(scope.population).driver;
      population.committed(workflowId, scope.deploymentId, chain.program, applied.state, commandId, judged.log.cursor.revision);
      population.run(this.now());
    }
    return judged;
  }
}

/** The work a host arrival's `stimulus` names: its key, its wait in `view`, `null` once that is gone, and the outcome of an effect. */
function arrivalOf(view: HostView, stimulus: JsonValue): {
  readonly kind: InputArrival["kind"]; readonly key: string; readonly wait: WaitView; readonly outcome: JsonValue;
} | { readonly kind: InputArrival["kind"]; readonly key: null; readonly wait: null; readonly outcome: null } {
  const members = stimulus !== null && typeof stimulus === "object" && !Array.isArray(stimulus) ? stimulus as Readonly<Record<string, JsonValue>> : {};
  const { kind, occurrence, logicalTimeMs, outcome } = members;
  if (kind !== Route.TimerFire && kind !== Route.EffectResult) throw new TypeError(`a ${JSON.stringify(kind)} stimulus is no host arrival`);
  if (occurrence === null || typeof occurrence !== "object") throw new TypeError("a host arrival names the occurrence of its work");
  if ("at" in members) throw new TypeError(hostOwnsLogicalTime);
  const id = occurrence as unknown as OccurrenceId;
  if (kind === Route.TimerFire) {
    if (typeof logicalTimeMs !== "number") throw new TypeError("a Timer's arrival names the time it was due");
    const key = timerKey(id, logicalTimeMs);
    const wait = awaited(view, { key });
    return wait === null ? { kind: ArrivalKind.Timer, key: null, wait, outcome: null } : { kind: ArrivalKind.Timer, key, wait, outcome: null };
  }
  for (const wait of view.openWaits) {
    const work = hostWork(wait);
    if (work?.kind === WorkKind.Effect && effectKey(wait.id, 0, null) === effectKey(id, 0, null)) {
      return { kind: ArrivalKind.Effect, key: work.key, wait, outcome: outcome ?? null };
    }
  }
  return { kind: ArrivalKind.Effect, key: null, wait: null, outcome: null };
}

/** A `ProcessHost` bound to the TypeScript kernel. */
export function createMemoryProcessHost(options: MemoryProcessHostOptions): MemoryProcessHost {
  return new MemoryHost(admittingPort, populationPort, options.taskQueue, options.now ?? Date.now, options.populationContinuationBytes ?? null);
}

/**
 * A paged Query answer as the Temporal client reads it back: `textPage` sends canonical JSON, so every object arrives
 * with its keys in code-unit order. Answering in the same form keeps consumers from depending on construction order.
 */
function pagedAnswer<Value>(value: Value): Value {
  return JSON.parse(canonicalJson(value)) as Value;
}
