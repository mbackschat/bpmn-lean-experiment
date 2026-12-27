/**
 * An in-process `ProcessHost` for tests of the host's clients: each chain is one kernel state applied through the same
 * pure core the Workflow uses (`applyInput`, the publication log, the host clock rule), with no Temporal server.
 *
 * It realizes only what a client observes: start verdicts under a Workflow ID used once, Update verdicts (a rejection
 * carries no revision, as a refused Update never enters history), queries, populations run by the same driver as the
 * population ingress Workflow (`population-memory.ts`) over the host's own chains, and the retained description. It
 * judges every candidate against the same capacity bounds (`chain-candidate.ts`) and halts a chain as the Workflow does
 * when a host arrival over a bound or a registration is refused; an arrival the kernel does not commit it only answers, where
 * the Workflow halts unless the arrival is stale; it keeps no delivery ledger, so it measures no ledger entry. A
 * population runs its driver at the host clock as soon as a command or a chain's committed input gives it work, so a
 * thrown Signal reaches its receivers before the input's caller resumes, unless the ingress deferred its hand-off: the
 * chain then carries it, as the Workflow does, and it is delivered once a later input frees room. The caller resumes
 * without waiting for that acceptance, where the Workflow's Update waits. It drives no timers or Activities; a test that
 * needs them uses the hosted witnesses.
 */
import { canonicalJson } from "./canonical-json.js";
import { CapacityBound, Refuser, canonicalBytes, capacityCode, chainCapacity } from "./capacity.js";
import { judgeCommitted, type ChainFrame, type Judged } from "./chain-candidate.js";
import {
  Scheduling,
  workflowType,
  type CommandResult,
  type Halt,
  type HostConfig,
  type HostSnapshot,
  owedSignals,
  snapshotView,
  workflowClosed,
  workflowUnknown,
} from "./host-contract.js";
import { applyInput, assertNever, clockStimulus, decodeRouted, hostInstant, hostOwnsLogicalTime, readOrRefusal } from "./host-machine.js";
import { answeredInput, remembered, type RecordedInput } from "./input-ledger.js";
import { kernelPort } from "./kernel-port.js";
import { unlessNotTaken } from "./not-taken.js";
import { populationCommandDigest, processInstanceWorkflowId } from "./population-address.js";
import type {
  CommandAnswer,
  PopulationRefusal,
  PopulationResult,
  PopulationScope,
  RegisteredDeployment,
  UnsettledEmit,
} from "./population-contract.js";
import { continuationBound } from "./population-carry.js";
import { historyBudget } from "./population-history.js";
import type { DeploymentRequestRecord } from "./population-keys.js";
import { MemoryPopulation, type PopulationChain, type PopulationChains } from "./population-memory.js";
import { distinctAddresses } from "./population-registry.js";
import { populationPort } from "./population-port.js";
import {
  configurationConflict,
  populationCapacity,
  registeredDeploymentIds,
} from "./population.js";

export { MemoryPopulation, heldChains, type PopulationChain, type PopulationChains } from "./population-memory.js";
export { populationPort } from "./population-port.js";
import { Route, type HostView, type JsonValue, type KernelPort, type PopulationPort, type ReachOutcome } from "./port.js";
import { initialCursor, openLog, readPage, type PublicationLog, type PublicationPage } from "./publication.js";
import { populationStartMemo, type PopulationHost, type ProcessDescription, type ProcessHost, type StartRequest } from "./process-port.js";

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
  halt: Halt | null;
  /** The callers' inputs that committed under a content's name, which the Workflow remembers the same way. */
  inputs: readonly RecordedInput[];
  /** What the population start that made the chain was answered, which the Workflow carries for as long as the chain lasts. */
  readonly startOutcome: ReachOutcome | null;
}

/** One population of the memory host: its chain configuration, its driver and each registered deployment's wire program. */
interface HeldPopulation<P, S, M> {
  readonly config: HostConfig;
  readonly driver: MemoryPopulation<P, S, M>;
  readonly programs: Map<number, JsonValue>;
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
  /** Applies a `timerFire` or `effectResult` stimulus as the host's own arrival, at the host clock under durable scheduling. */
  arrive(workflowId: string, stimulus: JsonValue): Promise<CommandResult>;
  /** The chain's encoded kernel state, `null` before a committed start, as the Workflow's `state` query answers it. */
  state(workflowId: string): Promise<JsonValue>;
  /** The population `name` over this host's chains, whose chains run under `config`. */
  population(name: string, config: HostConfig): PopulationHost;
}

export class UnknownWorkflow extends Error {
  override readonly name = "UnknownWorkflow";
}

class MemoryHost<P, S, I, M> implements MemoryProcessHost {
  readonly #chains = new Map<string, Chain<P, S>>();
  /** The memo of each start whose program the codec could not read: its Workflow ID stays taken, as a closed Run holds it. */
  readonly #unread = new Map<string, Chain<P, S>["memo"]>();
  readonly #populations = new Map<string, HeldPopulation<P, S, M>>();

  constructor(
    private readonly port: KernelPort<P, S, I>,
    private readonly populationPort: PopulationPort<P, S, M>,
    private readonly taskQueue: string,
    private readonly now: () => number,
    private readonly populationContinuationBytes: number | null,
  ) {}

  async start(request: StartRequest): Promise<CommandResult> {
    if (this.#taken(request.workflowId)) return { outcome: "rejected", code: "workflow-already-started", revision: null };
    const received = readOrRefusal("malformed-program", () => this.port.decodeProgram(request.program));
    if ("refused" in received) {
      this.#unread.set(request.workflowId, request.memo ?? null);
      return { outcome: "unsupported", code: received.refused, revision: null };
    }
    const program = received.read;
    const chain: Chain<P, S> = {
      program,
      programBytes: canonicalBytes(request.program),
      config: request.config,
      population: request.population ?? null,
      memo: request.memo ?? null,
      instance: null,
      log: openLog(initialCursor),
      halt: null,
      inputs: [],
      startOutcome: null,
    };
    this.#chains.set(request.workflowId, chain);
    const refusal = this.port.admit(program);
    if (refusal !== null) return { outcome: "unsupported", code: refusal, revision: null };
    const oversized = chain.programBytes > chainCapacity.programBytes ? CapacityBound.Program
      : !this.populationPort.publishedWithinBound(program) ? CapacityBound.ElementIdentifier
      : canonicalBytes(request.start) > chainCapacity.startBytes ? CapacityBound.Start : null;
    if (oversized !== null) return { outcome: "rejected", code: capacityCode(oversized), revision: null };
    const started = this.#apply(request.workflowId, chain, request.start, Route.Start);
    return started.outcome === "committed" ? started : { ...started, revision: null };
  }

  command(workflowId: string, stimulus: JsonValue, updateId?: string): Promise<CommandResult> {
    return this.#submit(workflowId, stimulus, Route.Command, updateId);
  }

  deliver(workflowId: string, stimulus: JsonValue, updateId?: string): Promise<CommandResult> {
    return this.#submit(workflowId, stimulus, Route.Deliver, updateId);
  }

  async arrive(workflowId: string, stimulus: JsonValue): Promise<CommandResult> {
    const chain = this.#chains.get(workflowId);
    if (chain === undefined) return { outcome: "rejected", code: workflowUnknown, revision: null };
    if (!this.#open(workflowId, chain)) return { outcome: "rejected", code: workflowClosed, revision: null };
    const route = this.port.route(this.port.decodeStimulus(stimulus).input);
    switch (route) {
      case Route.TimerFire:
      case Route.EffectResult:
        return this.#apply(workflowId, chain, stimulus, route);
      case Route.Start:
      case Route.Command:
      case Route.Deliver:
        throw new TypeError(`a ${route} stimulus is a client's input, not a host arrival`);
    }
    return assertNever(route);
  }

  population(name: string, config: HostConfig): PopulationHost {
    /** The population a request reaches, or the ingress validator's refusal of a caller under another configuration. */
    const checked = (): HeldPopulation<P, S, M> | PopulationRefusal => {
      const held = this.#population(name, config);
      const conflict = configurationConflict(held.config, config);
      return conflict === null ? held : { refused: conflict };
    };
    return {
      population: name,
      registerDeployment: async (request) => {
        const held = checked();
        if ("refused" in held) return held;
        if (canonicalBytes(request.program) > chainCapacity.programBytes) return { refused: capacityCode(CapacityBound.Program) };
        const received = readOrRefusal("malformed-program", () => this.port.decodeProgram(request.program));
        if ("refused" in received) return received;
        const program = received.read;
        if (!this.populationPort.publishedWithinBound(program)) {
          return { refused: capacityCode(CapacityBound.ElementIdentifier) };
        }
        const refusal = this.port.admit(program);
        const answer = held.driver.deploy(request.deploymentRequestId, request.digest,
          refusal === null ? program : { refused: refusal }, this.now());
        if ("deploymentId" in answer) held.programs.set(answer.deploymentId, request.program);
        return unlessNotTaken(Refuser.Ingress, answer);
      },
      deployment: async (deploymentRequestId): Promise<DeploymentRequestRecord | null> => {
        // A copy, as a Query answers one: the caller's record is not the registry's.
        return structuredClone(this.#populations.get(name)?.driver.requested(deploymentRequestId) ?? null);
      },
      deployments: async (): Promise<readonly RegisteredDeployment[]> => {
        const held = this.#populations.get(name);
        return held === undefined ? [] : registeredDeploymentIds(held.driver.ingress).map((deploymentId) =>
          ({ deploymentId, program: held.programs.get(deploymentId) as JsonValue }));
      },
      command: async (kind, command): Promise<CommandAnswer | PopulationRefusal> => {
        const held = checked();
        if ("refused" in held) return held;
        // The ingress's validator: a command the kernel's codec cannot read is refused before acceptance.
        const received = readOrRefusal("malformed-command", () => this.populationPort.decodeCommand(kind, command));
        if ("refused" in received) return received;
        const answered = held.driver.command(command.commandId, kind, command, populationCommandDigest(kind, command), this.now());
        return unlessNotTaken(Refuser.Ingress,
          "refused" in answered ? { refused: answered.refused } : answered.answer as unknown as CommandAnswer);
      },
      result: async (commandId): Promise<PopulationResult> => {
        return this.#populations.get(name)?.driver.result(commandId) ?? { kind: "unknown" };
      },
      backlog: async () => this.#populations.get(name)?.driver.backlog() ?? 0,
    };
  }

  async observation(workflowId: string): Promise<JsonValue> {
    const chain = this.#chain(workflowId);
    return pagedAnswer(chain.instance === null ? null : this.port.observation(chain.program, chain.instance.state));
  }

  async state(workflowId: string): Promise<JsonValue> {
    const chain = this.#chain(workflowId);
    return pagedAnswer(chain.instance === null ? null : this.port.encodeState(chain.instance.state));
  }

  async hostView(workflowId: string): Promise<HostSnapshot> {
    const chain = this.#chain(workflowId);
    const code = this.#halt(workflowId, chain);
    const halt = chain.halt ?? (code === null ? null : { commandId: "host:population", outcome: "unsupported", code });
    // One start holds a Workflow ID here for good, so the ID names the life, and the population answers within the start.
    return pagedAnswer({ firstRunId: workflowId, startAnswered: chain.instance !== null, revision: chain.log.cursor.revision, view: chain.instance === null ? null : snapshotView(chain.instance.view), halt,
      owed: chain.instance === null || this.#open(workflowId, chain) ? null : owedSignals(this.#held(workflowId, chain)) });
  }

  async publication(workflowId: string, afterRevision: number, limit = 100): Promise<PublicationPage> {
    return readPage(this.#chain(workflowId).log, afterRevision, limit);
  }

  async describe(workflowId: string): Promise<ProcessDescription | null> {
    const chain = this.#chains.get(workflowId);
    if (!this.#taken(workflowId)) return null;
    return { workflowId, firstRunId: workflowId, workflowType, taskQueue: this.taskQueue,
      // As on Temporal, a chain whose instance is over still runs while the ingress has Signals of it to take.
      running: chain !== undefined && (this.#open(workflowId, chain) || this.#held(workflowId, chain).length > 0),
      memo: chain?.memo ?? this.#unread.get(workflowId) ?? null };
  }

  /** Whether a start used the Workflow ID, a refused one included: it names one instance for good. */
  #taken(workflowId: string): boolean {
    return this.#chains.has(workflowId) || this.#unread.has(workflowId);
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

  /** The code the chain halted with: a refused host arrival, or a registration its population refused. */
  #halt(workflowId: string, chain: Chain<P, S>): string | null {
    if (chain.halt !== null) return chain.halt.code;
    const scope = chain.population;
    return scope === null ? null : this.#populations.get(scope.population)?.driver.halts.get(workflowId) ?? null;
  }

  #frame(chain: Chain<P, S>): ChainFrame<P, S, I> {
    return { port: this.port, program: chain.program, programBytes: chain.programBytes, config: chain.config, population: chain.population };
  }

  /**
   * `state` judged against the chain's bounds, carrying beside it the emits its population still holds for it, which the
   * ingress deferred, and a Signal it threw, which would wait in the chain's carry until handed off. Those of a population
   * start go back in its answer instead, which is carried too.
   */
  #judge(workflowId: string, chain: Chain<P, S>, commandId: string, state: S, view: HostView): Judged<S> {
    const scope = chain.population;
    const held = this.#held(workflowId, chain);
    return judgeCommitted(this.#frame(chain), chain.log, commandId, state, view, (view, revision) => {
      const answered = chain.instance === null && chain.startOutcome !== null;
      const intents = scope === null || answered ? [] : this.populationPort.intentsOf(chain.program, state);
      return {
        registeredAddresses: scope === null || view.status !== running ? [] : distinctAddresses(view.addresses ?? []) as unknown as JsonValue,
        deliveries: [],
        emits: intents.length === 0 ? held
          : [...held, { revision, commandId, held: { instanceId: this.populationPort.instanceIdOf(state), intents }, accepted: false }],
        startOutcome: chain.startOutcome,
      };
    });
  }

  /** The population `name`, made on first use with `config`, the configuration of the chains it starts. */
  #population(name: string, config: HostConfig): HeldPopulation<P, S, M> {
    const held = this.#populations.get(name);
    if (held !== undefined) return held;
    const made = {
      config: JSON.parse(canonicalJson(config)) as HostConfig,
      driver: new MemoryPopulation(this.populationPort, this.port.hostView, populationCapacity.receivers, this.#store(name, config),
        {
          population: name, config, rolloverEvents: null, continuationBytes: continuationBound(this.populationContinuationBytes),
          historyBytes: historyBudget.bytes, queryBytes: chainCapacity.queryBytes,
        },
        (instanceId) => processInstanceWorkflowId(name, instanceId)),
      programs: new Map<number, JsonValue>(),
    };
    this.#populations.set(name, made);
    return made;
  }

  /** The chains of population `name`, as its driver reads them; a population start makes a chain under `config`. */
  #store(name: string, config: HostConfig): PopulationChains<P, S> {
    return {
      taken: (workflowId) => this.#taken(workflowId),
      get: (workflowId) => {
        const chain = this.#chains.get(workflowId);
        if (chain === undefined || chain.instance === null || chain.population?.population !== name || !this.#open(workflowId, chain)) return undefined;
        return { deploymentId: chain.population.deploymentId, program: chain.program, state: chain.instance.state };
      },
      set: (workflowId, entry: PopulationChain<P, S>, commandId) => {
        const chain = this.#chains.get(workflowId) ?? {
          program: entry.program, programBytes: canonicalBytes(this.#population(name, config).programs.get(entry.deploymentId) ?? null),
          config, population: { population: name, deploymentId: entry.deploymentId },
          memo: populationStartMemo({
            population: name, deploymentId: entry.deploymentId, processInstanceId: this.populationPort.instanceIdOf(entry.state),
          }),
          instance: null, log: openLog(initialCursor), halt: null, inputs: [],
          startOutcome: { kind: "committed", instanceId: this.populationPort.instanceIdOf(entry.state),
            intents: this.populationPort.intentsOf(entry.program, entry.state) },
        };
        const judged = this.#judge(workflowId, chain, commandId, entry.state, this.port.hostView(chain.program, entry.state));
        if (!judged.committed) return judged.code;
        this.#chains.set(workflowId, chain);
        this.#commit(chain, judged);
        return null;
      },
    };
  }

  async #submit(workflowId: string, stimulus: JsonValue, route: Route, updateId: string | undefined): Promise<CommandResult> {
    const chain = this.#chains.get(workflowId);
    if (chain === undefined) return { outcome: "rejected", code: this.#taken(workflowId) ? workflowClosed : workflowUnknown, revision: null };
    const first = answeredInput(chain.inputs, updateId);
    if (first !== null) return first;
    if (!this.#open(workflowId, chain)) return { outcome: "rejected", code: workflowClosed, revision: null };
    if (canonicalBytes(stimulus) > chainCapacity.stimulusBytes) {
      return { outcome: "rejected", code: capacityCode(CapacityBound.Stimulus), revision: null };
    }
    const result = this.#apply(workflowId, chain, stimulus, route);
    if (result.outcome === "committed") chain.inputs = remembered(chain.inputs, updateId, chain.log.cursor.revision);
    return result;
  }

  #commit(chain: Chain<P, S>, judged: Extract<Judged<S>, { committed: true }>): void {
    chain.instance = { state: judged.state, view: judged.view };
    chain.log = judged.log;
  }

  /**
   * One of the chain's own inputs; under a population, its registration and thrown Signals go to the population. A
   * candidate over a bound is a caller's rejection, as the Workflow's validator refuses it; a host arrival's halts the
   * chain.
   */
  #apply(workflowId: string, chain: Chain<P, S>, stimulus: JsonValue, route: Route): CommandResult {
    const clocked = chain.config.scheduling === Scheduling.Durable
      ? clockStimulus(stimulus, hostInstant(this.port, chain.instance?.state ?? null, this.now()))
      : stimulus;
    if (clocked === null) return { outcome: "rejected", code: hostOwnsLogicalTime, revision: null };
    const decoded = decodeRouted(this.port, route, clocked);
    if ("refused" in decoded) return { outcome: "rejected", code: decoded.refused, revision: null };
    const { commandId, input } = decoded.read;
    const arrival = route === Route.TimerFire || route === Route.EffectResult;
    const halted = (code: string): CommandResult => {
      chain.halt = { commandId, outcome: "unsupported", code };
      return { outcome: "unsupported", code, revision: chain.log.cursor.revision };
    };
    if (route === Route.EffectResult && effectResultBytes(clocked) > chainCapacity.effectResultBytes) {
      return halted(capacityCode(CapacityBound.EffectResult));
    }
    const applied = applyInput(this.port, chain.program, chain.instance?.state ?? null, input);
    if (!applied.committed) {
      return { outcome: applied.outcome, code: applied.code, revision: applied.rejected ? null : chain.log.cursor.revision };
    }
    const judged = this.#judge(workflowId, chain, commandId, applied.state, applied.view);
    if (!judged.committed) {
      if (arrival) return halted(judged.code);
      return { outcome: "rejected", code: judged.code, revision: null };
    }
    this.#commit(chain, judged);
    const revision = chain.log.cursor.revision;
    const scope = chain.population;
    if (scope !== null) {
      const population = this.#population(scope.population, chain.config).driver;
      population.committed(workflowId, scope.deploymentId, chain.program, applied.state, commandId, revision);
      population.run(this.now());
    }
    return { outcome: "committed", code: null, revision };
  }
}

/** A `ProcessHost` bound to the TypeScript kernel. */
/**
 * The bytes of an effect-result stimulus's result as the Activity returns it: the scenario form's outcome is the
 * Activity's result, so its own member measures it.
 */
function effectResultBytes(stimulus: JsonValue): number {
  const outcome = stimulus !== null && typeof stimulus === "object" && !Array.isArray(stimulus) ? (stimulus as Readonly<Record<string, JsonValue>>)["outcome"] : undefined;
  return outcome === undefined ? 0 : canonicalBytes(outcome);
}

export function createMemoryProcessHost(options: MemoryProcessHostOptions): MemoryProcessHost {
  return new MemoryHost(kernelPort, populationPort, options.taskQueue, options.now ?? Date.now, options.populationContinuationBytes ?? null);
}

/**
 * A paged Query answer as the Temporal client reads it back: `textPage` sends canonical JSON, so every object arrives
 * with its keys in code-unit order. Answering in the same form keeps consumers from depending on construction order.
 */
function pagedAnswer<Value>(value: Value): Value {
  return JSON.parse(canonicalJson(value)) as Value;
}
