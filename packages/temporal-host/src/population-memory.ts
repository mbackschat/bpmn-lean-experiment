/**
 * An in-process population: the ingress driver (`population.ts`) over process chains and deployments held as kernel
 * values, each action answered directly instead of through Activities, Queries and Updates. The in-memory host and the
 * refinement test against the kernel's population runner use it; the Workflows answer the same actions over Temporal.
 * The chains live in the caller's store (`PopulationChains`), so a host that keeps its own chains shares them.
 *
 * Every receiver steps at the time the caller runs the driver at, or at the later one its holder makes of it (`instant`),
 * the host's choice of receiver time ([population ingress](../../../docs/kernel/ARCHITECTURE-SPEC.md#population-ingress)). Its registry shards and
 * deployment summaries are held here as the shard and deployment Workflows hold them.
 */
import { InputOrigin, type PopulationOrigin } from "./chain-candidate.js";
import {
  admitWaiting,
  advance,
  answer,
  emptyIngress,
  enqueueCommand,
  enqueueEmit,
  itemsInFlight,
  sameEmit,
  type Action,
  type Answer,
  type EmitReference,
  type IngressState,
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
  registrationCapacityCode,
  registrationRefusal,
  requestAnswered,
  withRegistered,
  type AssembledFor,
  type DeploymentAnswer,
  type DeploymentVersions,
} from "./population-registration.js";
import { keyedLookup, keyedRegistration } from "./population-address.js";
import {
  askByShard, emptyKeyShard, keyShardCapacity, keyShardNewest, keyShardOf, keyShardRead, keyShardRequest, keyShardRoom, keyShardWrite, noRecords,
  registrationReads, withRecords, writesByShard, type DeploymentRequestRecord, type KeyShardState, type NameRecord, type NewestVersion, type RecordSpread, type RegistryAsk, type RegistryRecords,
} from "./population-keys.js";
import { populationResult, readingOf, takeAnswer, type CommandRecord } from "./population-record.js";
import {
  emptyShard, registryCapacity, registryShardOf, shardLookupAll, shardRegister, type KeyedRegistration, type RegistrationRefusalCode, type RegistrationVerdict, type RegistryLookup, type RegistryShardState,
} from "./population-registry.js";
import type { IngressFrame } from "./population-carry.js";
import type { CommandReading, PopulationResult, TakenCommand, UnsettledEmit } from "./population-contract.js";
import type { HostView, JsonValue, PopulationPort, ReachOutcome, Wire } from "./port.js";

/** A process chain as the population reads it: the deployment it runs, its program and its committed state. */
export interface PopulationChain<P, S> {
  readonly deploymentId: number;
  readonly program: P;
  readonly state: S;
}

/**
 * Where the chains live. `set` is called only for a population input, a delivery or a start, which committed `state`
 * under the chain's input identifier `commandId`; a chain's own inputs are its holder's, reported through `committed`.
 * It answers as the holder judged the candidate: with the answer it recorded, or with a refusal, which leaves the chain as
 * it was. `null` is the answer of a holder that stores without judging.
 */
export interface PopulationChains<P, S> {
  /** Whether a start used the Workflow ID, one that committed nothing or belongs to no population included. */
  taken(workflowId: string): boolean;
  get(workflowId: string): PopulationChain<P, S> | undefined;
  set(workflowId: string, chain: PopulationChain<P, S>, commandId: string, origin: PopulationOrigin): ReachOutcome | null;
  /** The answer of an `input` of `origin` to the Workflow ID over a bound of the holder, which the kernel then never sees; `null` for none. */
  refused(workflowId: string, deploymentId: number, program: P, origin: PopulationOrigin, input: Wire): ReachOutcome | null;
  /** Notes that a population start of the Workflow ID committed nothing, which uses the ID all the same. */
  unstarted(workflowId: string, deploymentId: number, instanceId: string): void;
  /** Notes that the delivery `deliveryId` to the chain was answered with `outcome`, which committed nothing. */
  answered(workflowId: string, deliveryId: string, outcome: ReachOutcome): void;
  /** The logical time of a delivery to a chain at `state` when the driver runs at `atMs`. */
  instant(state: S, atMs: number): number;
}

/**
 * Chains held in `chains` that no host bound refuses: the kernel's own population runs on them, so a refinement
 * against it, or a test of the driver alone, sees the kernel's verdicts only.
 */
export function heldChains<P, S>(chains: Map<string, PopulationChain<P, S>>): PopulationChains<P, S> {
  return {
    taken: (workflowId) => chains.has(workflowId),
    get: (workflowId) => chains.get(workflowId),
    set: (workflowId, chain) => {
      chains.set(workflowId, chain);
      return null;
    },
    refused: () => null,
    unstarted: () => undefined,
    answered: () => undefined,
    instant: (_, atMs) => atMs,
  };
}

/** The kernel status name of a running instance (`Kernel.InstanceStatus.statusName`). */
const running = "running";

/** The registry shard a Workflow ID spreads to, as the ingress spreads it (`registryShardOf`). */
export type RegistrySpread = (key: string) => number;

export class MemoryPopulation<P, S, M> {
  ingress: IngressState<M> = emptyIngress;
  readonly programs = new Map<number, P>();
  /** Each deployment's registered summary, as its deployment Workflow holds it. */
  private readonly summaries = new Map<number, Wire>();
  /** The registry shards, as their Workflows hold them. */
  readonly shards: RegistryShardState[] = Array.from({ length: registryCapacity.shards }, () => emptyShard);
  /** The key shards, as their Workflows hold them. */
  readonly keyShards: KeyShardState[] = Array.from({ length: keyShardCapacity.shards }, () => emptyKeyShard);
  /** Each command's first answer by its identifier, as the record Workflows hold them, for as long as the population lives. */
  readonly records = new Map<string, CommandRecord>();
  /** Each chain's registration revision, which orders its registrations as a chain's publication revision does. */
  private readonly revisions = new Map<string, number>();
  /** Each population start's outcome by its chain, which a repeated start of the identity answers again. */
  private readonly starts = new Map<string, ReachOutcome>();
  /** What each committed chain input that threw a Signal left, by its chain and revision, until the ingress settles its emit. */
  private readonly unsettled = new Map<string, Omit<UnsettledEmit, "accepted">>();
  /** The emits the ingress deferred, in arrival order, as the Workflow's Run holds them until room frees. */
  private waiting: readonly EmitReference[] = [];
  /** The chains whose registration the ingress refused, with its code: as on Temporal, they halt after that commit. */
  readonly halts = new Map<string, RegistrationRefusalCode>();

  constructor(
    private readonly port: PopulationPort<P, S, M>,
    private readonly hostView: (program: P, state: S) => HostView,
    /** The most receivers one command may reach: the host's capacity, or the kernel's bound to refine the kernel's run. */
    private readonly receivers: number,
    readonly chains: PopulationChains<P, S>,
    /** The ingress's Continue-As-New argument beside its state, which the continuation bound measures with it. */
    private readonly frame: IngressFrame,
    /** The Workflow ID of the chain a population start makes for an instance identity. */
    private readonly startedWorkflowId: (instanceId: string) => string = (instanceId) => instanceId,
    private readonly spread: RegistrySpread = (key) => registryShardOf(key, registryCapacity.shards),
    private readonly keySpread: RecordSpread = keyShardOf,
  ) {}

  /**
   * Register a deployment of `program`, or one admission refused with `refused`, as the ingress's serialized handler
   * does: it reads the key records it needs, its request's key shard answers a repeated request, and the key shards
   * take the records it leaves, its request's record among them. `registered` hears of a new deployment before any
   * instance of it starts, which a deferred emit may do before this answers. A program `assembledFor` another registry than the one
   * it meets is refused before anything else is decided of it, unless its request was answered.
   */
  deploy(deploymentRequestId: string, digest: string, program: P | { readonly refused: string }, atMs: number,
    registered: (deploymentId: number) => void = () => undefined, assembledFor: AssembledFor | null = null): DeploymentAnswer {
    if (assembledFor !== null && this.requested(deploymentRequestId) === null &&
        overtaken(this.ingress, assembledFor, this.newestVersions(assembledKeys(assembledFor)))) return { refused: calledOvertakenCode };
    const candidate = typeof program === "object" && program !== null && "refused" in program
      ? program : deploymentCandidate(this.port, program as P);
    const records = "summary" in candidate ? this.readRegistration(this.port.registryReads(candidate.summary)) : noRecords;
    const measured = deploymentWrites(this.port, this.ingress, records, deploymentRequestId, digest, candidate, atMs);
    const keysRefusal = measured === null ? null : writesByShard(measured, this.keySpread)
      .map(([keyShard, part]) => keyShardRoom(this.keyShards[keyShard]!, part)).find((room) => room !== null) ?? null;
    const evaluated = registerDeployment(this.port, this.frame, this.ingress, records, deploymentRequestId, digest, candidate, atMs);
    const answered = requestAnswered(this.ingress, digest, evaluated, this.requested(deploymentRequestId), keysRefusal);
    this.ingress = answered.state;
    for (const [keyShard, part] of answered.writes === null ? [] : writesByShard(answered.writes, this.keySpread)) {
      const [next, refused] = keyShardWrite(this.keyShards[keyShard]!, part);
      if (refused !== null) throw new TypeError(`a key shard refused a deployment's measured writes: ${refused}`);
      this.keyShards[keyShard] = next;
    }
    const { answer: deployed, summary } = answered;
    if ("deploymentId" in deployed && summary !== null) {
      this.programs.set(deployed.deploymentId, program as P);
      this.summaries.set(deployed.deploymentId, summary);
      registered(deployed.deploymentId);
    }
    // A new version frees the Timer start ledger entries of the deployment it supersedes, which the deferred emits take,
    // as on Temporal.
    if (this.waiting.length > 0) this.run(atMs);
    return deployed;
  }

  /** The newest version of each of `keys`, as the read Activity finds it. */
  newestVersions(keys: readonly string[]): readonly NewestVersion[] {
    return askByShard({ keys, names: [] }, this.keySpread).flatMap(([shard, asked]) => keyShardNewest(this.keyShards[shard]!, asked.keys));
  }

  /** The processes that begin with a Message of each of `names`, as the client reads them of the key shards. */
  messageStarters(names: readonly string[]): readonly NameRecord[] {
    return askByShard({ keys: [], names }, this.keySpread).flatMap(([shard, asked]) => keyShardRead(this.keyShards[shard]!, asked).names);
  }

  /** The version the registered deployment `deploymentId` gave each process of its own document, `null` for none. */
  versionsOf(deploymentId: number): DeploymentVersions | null {
    const summary = this.summaries.get(deploymentId);
    return summary === undefined ? null : this.port.summaryVersions(summary);
  }

  /** The key shards' records of `ask`, as the read Activities find them. */
  private readAsked(ask: RegistryAsk): RegistryRecords {
    return askByShard(ask, this.keySpread).map(([shard, part]) => keyShardRead(this.keyShards[shard]!, part)).reduce(withRecords, noRecords);
  }

  /** Every record a registration reading `wanted` needs, read round by round as the ingress reads them. */
  private readRegistration(wanted: RegistryAsk): RegistryRecords {
    const reads = registrationReads(wanted);
    let step = reads.next();
    while (step.done !== true) step = reads.next(this.readAsked(step.value));
    return step.value;
  }

  /** The commands and hand-offs queued, in flight or waiting, as the ingress's `populationBacklog` Query counts them. */
  backlog(): number {
    return this.ingress.queue.length + itemsInFlight(this.ingress).length + this.waiting.length;
  }

  /** What a deployment request's key shard records of it; `null` for a request never registered. */
  requested(deploymentRequestId: string): DeploymentRequestRecord | null {
    return keyShardRequest(this.keyShards[this.keySpread("request", deploymentRequestId)]!, deploymentRequestId);
  }

  /**
   * A chain's own committed input `commandId` with its new `state`, which its holder stored: its registration follows
   * the state, and the Signals the input threw are handed to the ingress, which reaches them when the driver next runs,
   * or defers them until a later run frees room (`enqueueEmit`). The chain holds them until their emit settles (`held`).
   * `revision` is the publication revision the commit reached; a holder without a publication names none, and the chain's
   * registrations count its commits instead.
   */
  committed(workflowId: string, deploymentId: number, program: P, state: S, commandId: string,
    revision: number = (this.revisions.get(workflowId) ?? 0) + 1): void {
    this.settle(workflowId, deploymentId, program, state);
    const intents = this.port.intentsOf(program, state);
    if (intents.length === 0) return;
    this.unsettled.set(JSON.stringify([workflowId, revision]), { revision, commandId, held: { instanceId: this.port.instanceIdOf(state), intents } });
    const reference = { workflowId, revision, commandId, count: intents.length, digest: "" };
    const offered = enqueueEmit(this.frame, this.ingress, reference, this.waiting);
    if ("state" in offered) this.ingress = offered.state;
    else if (!this.waiting.some((held) => sameEmit(held, reference))) this.waiting = [...this.waiting, reference];
  }

  /**
   * The emits chain `workflowId` holds until they settle, in commit order, each accepted unless the ingress deferred it:
   * what the Workflow carries beside its state (`PopulationCarry.emits`).
   */
  held(workflowId: string): readonly UnsettledEmit[] {
    return [...this.unsettled].flatMap(([key, emit]) => (JSON.parse(key) as [string, number])[0] !== workflowId ? []
      : [{ ...emit, accepted: !this.waiting.some((waiting) => sameEmit(waiting, { workflowId, revision: emit.revision })) }]);
  }

  /** A command's first answer from its record, and without one what the ingress holds, as `PopulationClient.result` reads it. */
  result(commandId: string, digest: string | null = null): CommandReading {
    const record = this.records.get(commandId);
    return record === undefined ? populationResult(this.ingress, commandId, digest) as unknown as PopulationResult : readingOf(record, digest);
  }

  /**
   * What is known of a sending of this content, `null` for nothing, as `PopulationClient` finds it: the answer the
   * ingress still holds, which alone knows that the content was refused under another's identifier, and then the record's.
   */
  recorded(commandId: string, digest: string): TakenCommand | null {
    const held = populationResult(this.ingress, commandId, digest) as unknown as PopulationResult;
    if (held.kind !== "unknown") return held;
    const record = this.records.get(commandId);
    return record?.digest === digest ? { kind: "settled", answer: record.answer } : null;
  }

  /** Submit a population command; its answer once the driver ran it at `atMs`, or the code the ingress refused it with. */
  command(commandId: string, kind: string, json: JsonValue, digest: string, atMs: number):
    { readonly answer: JsonValue } | { readonly refused: string } {
    const enqueued = enqueueCommand(this.frame, this.ingress, commandId, kind, json, digest, this.waiting);
    if ("refused" in enqueued) return { refused: enqueued.refused };
    this.ingress = enqueued.state;
    this.run(atMs);
    // Every command runs within its call, so none waits that another could join.
    const taken = enqueued.ticket === null ? null : takeAnswer(this.ingress, enqueued.ticket);
    if (taken === null) throw new TypeError(`command ${commandId} did not settle`);
    this.ingress = taken[0];
    return { answer: taken[1] };
  }

  /**
   * Run the driver at `atMs` until nothing is queued or in flight, accepting each deferred emit, in order, once the
   * items settled before it leave room, as the Workflow does after each driver step.
   */
  run(atMs: number): void {
    for (;;) {
      const [state, action] = advance(this.port, this.frame, this.ingress, atMs);
      this.ingress = state;
      const taken = this.admitWaiting();
      if (action === null) {
        if (taken === 0) break;
        continue;
      }
      // `perform` may re-register a chain it steps, which writes `this.ingress`, so the answer reads the ingress after it.
      const answered = this.perform(action, atMs);
      this.ingress = answer(this.port, this.frame, this.ingress, answered, this.receivers);
      this.admitWaiting();
    }
  }

  /** Accepts the waiting emits that fit now, in order; answers how many it took. */
  private admitWaiting(): number {
    const admitted = admitWaiting(this.frame, this.ingress, this.waiting);
    this.ingress = admitted.state;
    this.waiting = admitted.waiting;
    return admitted.taken.length;
  }

  private settle(workflowId: string, deploymentId: number, program: P, state: S): void {
    const view = this.hostView(program, state);
    const verdict = this.registerChain(workflowId, deploymentId, state, view.status === running ? view.addresses ?? [] : []);
    // As on Temporal, a refused chain halts after that commit and keeps no wait the population could reach.
    if (verdict.kind === "refused") {
      this.withdraw(workflowId, deploymentId, state);
      this.halts.set(workflowId, verdict.code);
    }
  }

  /** Takes a halted chain's addresses out of the registry: no command reaches it any more. */
  private withdraw(workflowId: string, deploymentId: number, state: S): void {
    this.registerChain(workflowId, deploymentId, state, []);
  }

  private registerChain(workflowId: string, deploymentId: number, state: S, addresses: NonNullable<HostView["addresses"]>): RegistrationVerdict {
    const revision = (this.revisions.get(workflowId) ?? 0) + 1;
    this.revisions.set(workflowId, revision);
    return this.register(keyedRegistration({ workflowId, processInstanceId: this.port.instanceIdOf(state), deploymentId, revision, addresses }));
  }

  /** A chain's registration as the ingress's handler applies it in the chain's shard. */
  private register(registration: KeyedRegistration): RegistrationVerdict {
    const refused = registrationRefusal(this.ingress, registration);
    if (refused !== null) return { kind: "refused", code: refused };
    const shard = this.spread(registration.workflowId);
    const frame = { population: this.frame.population, shard };
    const [next, outcome] = shardRegister(frame, this.shards[shard]!, registration, admitsNewRegistration(this.ingress, 0),
      registrationCapacityCode, addressKeyRoom(this.ingress, 0));
    this.shards[shard] = next;
    this.ingress = withRegistered(this.ingress, shard, outcome);
    return outcome.verdict;
  }

  /** Every chain `lookup` finds across the shards, in shard order, as the scan Activity reads them. */
  private lookup(lookup: RegistryLookup): readonly string[] {
    const keyed = keyedLookup(lookup);
    return this.shards.flatMap((shard) => shardLookupAll(shard, keyed));
  }

  /** The deployment's registered summary, `null` when none registered as `deploymentId`. */
  summaryOf(deploymentId: number): Wire | null {
    return this.summaries.get(deploymentId) ?? null;
  }

  private summary(deploymentId: number): Wire {
    const summary = this.summaries.get(deploymentId);
    if (summary === undefined) throw new TypeError(`deployment ${String(deploymentId)} holds no summary`);
    return summary;
  }

  private deployment(deploymentId: number): P {
    const program = this.programs.get(deploymentId);
    if (program === undefined) throw new TypeError(`deployment ${String(deploymentId)} holds no program`);
    return program;
  }

  private reached(workflowId: string, commandId: string, origin: PopulationOrigin, deploymentId: number, program: P,
    outcome: ReturnType<PopulationPort<P, S, M>["populationStart"]>): ReachOutcome {
    switch (outcome.kind) {
      case "passed":
      case "failed":
        return outcome;
      case "committed": {
        const judged = this.chains.set(workflowId, { deploymentId, program, state: outcome.state }, commandId, origin);
        if (judged?.kind === "failed") return judged;
        this.settle(workflowId, deploymentId, program, outcome.state);
        return judged ?? { kind: "committed", instanceId: this.port.instanceIdOf(outcome.state), intents: this.port.intentsOf(program, outcome.state) };
      }
    }
  }

  private perform(action: Action, atMs: number): Answer {
    const port = this.port;
    switch (action.kind) {
      case "readRecord":
        return { kind: "record", record: this.records.get(action.commandId) ?? null };
      case "writeRecord": {
        const { commandId } = action.record.answer;
        const record = this.records.get(commandId) ?? action.record;
        this.records.set(commandId, record);
        return { kind: "recorded", record };
      }
      case "readIntents": {
        const emit = this.unsettled.get(JSON.stringify([action.workflowId, action.revision]));
        return emit === undefined ? { kind: "intents", instanceId: null, intents: [] } : { kind: "intents", ...emit.held };
      }
      case "settleEmit":
        this.unsettled.delete(JSON.stringify([action.workflowId, action.revision]));
        return { kind: "settled" };
      // The memory population records no Event History, so it reads a cascade's snapshot whole; read whole, a snapshot
      // reaches the receivers its kernel-ordered prefix reaches (`population-snapshot.ts`).
      case "scanSignal":
      case "scanSnapshot":
        return {
          kind: "signalScan",
          chains: this.lookup(action.lookup).map((workflowId) => {
            const chain = this.chains.get(workflowId);
            return chain === undefined
              ? { workflowId, instanceId: null, receivers: [], refusesVariables: false }
              : {
                  workflowId, instanceId: port.instanceIdOf(chain.state), refusesVariables: port.refusesSignalVariables(chain.program),
                  receivers: port.signalReceivers(chain.program, chain.state, action.address, action.emitter),
                };
          }),
          starts: action.deployments.map((deploymentId) => {
            const program = this.deployment(deploymentId);
            const receivers = port.signalStartReceivers(program, deploymentId, action.address, action.variables);
            return {
              deploymentId, refusesVariables: port.refusesSignalVariables(program), receivers,
              summary: receivers.length === 0 ? null : this.summary(deploymentId),
            };
          }),
        };
      case "scanMessage":
        return {
          kind: "messageScan",
          chains: this.lookup(action.lookup).flatMap((workflowId) => {
            const chain = this.chains.get(workflowId);
            return chain === undefined ? [] : [{ workflowId, scan: port.messageReceivers(chain.program, chain.state, action.publication) }];
          }),
        };
      case "scanMessageStarts":
        return {
          kind: "messageStarts",
          starts: action.deployments.map((deploymentId) => ({
            deploymentId, summary: this.summary(deploymentId), candidates: port.messageStartCandidates(this.deployment(deploymentId), action.message),
          })),
        };
      case "scanConditionalStarts":
        return {
          kind: "conditionalStarts",
          starts: action.deployments.map((deploymentId) =>
            ({ deploymentId, summary: this.summary(deploymentId), startEvents: port.conditionalStarts(this.deployment(deploymentId)) })),
        };
      case "readDeployment":
        return { kind: "deployment", summary: this.summaries.get(action.deploymentId) ?? null };
      case "readRegistry":
        return { kind: "registry", records: this.readAsked(action.ask) };
      case "deliver": {
        const chain = this.chains.get(action.workflowId);
        if (chain === undefined) return { kind: "reached", outcome: { kind: "gone" } };
        const { workflowId, deliveryId, delivery } = action;
        const { deploymentId, program, state } = chain;
        const origin = { kind: InputOrigin.Delivery, deliveryId } as const;
        const judged = this.chains.refused(workflowId, deploymentId, program, origin, delivery) ?? (() => {
          const step = port.populationReach(program, state, delivery, this.chains.instant(state, atMs));
          return step.kind === "skipped" ? step : this.reached(workflowId, deliveryId, origin, deploymentId, program, step);
        })();
        const outcome = judged.kind === "failed" ? { ...judged, deploymentId } : judged;
        if (outcome.kind !== "committed") this.chains.answered(workflowId, deliveryId, outcome);
        return { kind: "reached", outcome };
      }
      case "start": {
        const program = this.deployment(action.deploymentId);
        const workflowId = this.startedWorkflowId(action.instanceId);
        const recorded = this.starts.get(workflowId);
        if (recorded !== undefined) return { kind: "reached", outcome: recorded };
        if (this.chains.taken(workflowId)) return { kind: "reached", outcome: { kind: "identityInUse" } };
        const origin = { kind: InputOrigin.PopulationStart } as const;
        const outcome = this.chains.refused(workflowId, action.deploymentId, program, origin, action.request)
          ?? this.reached(workflowId, `population:${workflowId}`, origin, action.deploymentId, program, port.populationStart(program, action.request, atMs));
        this.starts.set(workflowId, outcome);
        if (outcome.kind !== "committed") this.chains.unstarted(workflowId, action.deploymentId, action.instanceId);
        return { kind: "reached", outcome };
      }
    }
  }
}
