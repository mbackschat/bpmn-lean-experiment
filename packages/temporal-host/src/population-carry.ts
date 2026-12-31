/**
 * What the population ingress carries across Continue-As-New, and its measure against the continuation bound
 * ([capacity table](../../../docs/TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#workflow-chain-capacity)): the carried state with
 * its in-flight fan-out machine in wire form, the ledger eviction that keeps it within the bound, and what a Run owes the
 * answers no Update returned. The driver (`population.ts`) measures the state at rest; only a Continue-As-New and the walk
 * the Run's fence makes once a scan encode the machine.
 */
import { CapacityBound, canonicalBytes, capacityCode, chainCapacity, objectBytes } from "./capacity.js";
import { widestNotices } from "./signal-notices.js";
import type { HostConfig } from "./host-contract.js";
import { entryBytes, roomFor, withEntry } from "./population-answer.js";
import { loweredHistory } from "./population-history.js";
import {
  identityFailure, isFanningOut, itemsInFlight, occurrenceKey, populationCapacity, type FanningOut, type InFlight, type IngressState,
  type Phase, type Settled,
} from "./population.js";
import type { ShardCount } from "./population-registration.js";
import type { PopulationPort, ReceiverView, Wire } from "./port.js";
import { registryCapacity } from "./population-registry.js";
import type { LineWait } from "./population-silent.js";

/** The code of a registration, deployment, command or Timer start the ingress could no longer carry across Continue-As-New. */
export const ingressContinuationCode = capacityCode(CapacityBound.Continuation);

/**
 * `state` with its in-flight fan-out machine in wire form, as the ingress carries it across Continue-As-New, and of the
 * summaries the item read those a start it has still to reach needs: a later snapshot reads its own.
 */
export function carriedState<P, S, M>(port: PopulationPort<P, S, M>, state: IngressState<M>): IngressState<Wire> {
  return { ...state, current: state.current === null ? null : carriedItem(port, state.current) };
}

/** The item in flight as `carriedState` holds it. */
export function carriedItem<P, S, M>(port: PopulationPort<P, S, M>, current: InFlight<M>): InFlight<Wire> {
  const phase = current.phase;
  const ahead = phase.kind === "fanOut" && current.summaries.length > 0 ? new Set(startsAhead(port, phase.machine).values()) : null;
  return { ...current, phase: machinePhase(phase, (machine) => port.machineWire(machine)),
    summaries: ahead === null ? current.summaries : current.summaries.filter(([deploymentId]) => ahead.has(deploymentId)),
    resumes: current.resumes === null ? null : carriedItem(port, current.resumes) };
}

/** The deployment of each start the fan-out has still to reach, by the start's position among what is ahead. */
function startsAhead<P, S, M>(port: PopulationPort<P, S, M>, machine: M): ReadonlyMap<number, number> {
  return new Map(port.fanOutAhead(machine).flatMap(({ receiver }, index) => {
    const view = receiver === null ? null : port.receiverView(receiver);
    return view?.kind === "start" ? [[index, view.deploymentId] as const] : [];
  }));
}

/**
 * A carried state with its in-flight fan-out machine as the binding's value again. The commands its ledger carries are
 * held for the Run as well, under a ticket no command has: the Run before may have answered some `pending`, whose
 * clients still read them once this Run's admissions made the ledger yield them.
 */
export function resumedState<P, S, M>(port: PopulationPort<P, S, M>, state: IngressState<Wire>): IngressState<M> {
  // An ingress of a version before shards were opened may have any of them, or have lost one: neither can be told, so it
  // fails its Workflow Task here and begins nothing.
  if (state.shards as unknown === undefined) throw new TypeError("the carried state does not tell which shards are open");
  // Without them the first Signal that is cut or fails would fail the Workflow Task in the middle of its command.
  if (state.notices as unknown === undefined) throw new TypeError("the carried state does not tell which Signals were cut or failed");
  // An entry of a version that listed single dates has no ranges. Read as one it would fail only at the start's next firing,
  // in the middle of a command, so it fails here as well.
  if (state.timers.some(([, , , , ranges]) => ranges as unknown === undefined)) {
    throw new TypeError("the carried state holds Timer start entries of an earlier build");
  }
  const answers = state.ledger.flatMap((entry) => entry.kind === "command" ? [[0, entry] as const] : []);
  return { ...state, answers, current: state.current === null ? null : resumedItem(port, state.current) };
}

function resumedItem<P, S, M>(port: PopulationPort<P, S, M>, current: InFlight<Wire>): InFlight<M> {
  return { ...current, phase: machinePhase(current.phase, port.machineOf), resumes: current.resumes === null ? null : resumedItem(port, current.resumes) };
}

function machinePhase<A, B>(phase: Phase<A>, convert: (machine: A) => B): Phase<B> {
  return phase.kind === "fanOut" ? { ...phase, machine: convert(phase.machine) } : phase;
}

/** `state` as it is carried, without the answers this Run holds beside its ledger. */
export function withoutAnswers<M>(state: IngressState<M>): IngressState<M> {
  return { ...state, answers: [] };
}

/**
 * `state` as a Run continuing as new carries it: the answers no Update returned that settled after `sinceMs` are back in
 * the ledger, which yielded them to admissions keeping room for an answer in flight, room a Continue-As-New does not
 * need. `settledAt` tells when each settled, by ticket.
 */
export function withUnread<M>(state: IngressState<M>, settledAt: ReadonlyMap<number, number>, sinceMs: number): IngressState<M> {
  const held = new Set<Settled>(state.ledger);
  const yielded = state.answers.flatMap(([ticket, entry]) => held.has(entry) || (settledAt.get(ticket) ?? 0) <= sinceMs ? [] : [entry]);
  return yielded.length === 0 ? state : { ...state, ledger: [...yielded, ...state.ledger] };
}

/**
 * The instant until which a Run continuing as new with `fitted` must stay, so that every answer no Update returned was
 * readable for `unreadMs`, or 0 when the carried ledger holds all that are younger. Only answers the carry has no room for
 * ever hold a Run.
 */
export function unreadUntil<M>(fitted: IngressState<M>, settledAt: ReadonlyMap<number, number>, unreadMs: number): number {
  const carried = new Set<Settled>(fitted.ledger);
  return fitted.answers.reduce((until, [ticket, entry]) =>
    carried.has(entry) ? until : Math.max(until, (settledAt.get(ticket) ?? 0) + unreadMs), 0);
}

/**
 * What the driver measures the ingress against: its Continue-As-New argument beside the carried state
 * (`PopulationIngressArgs`), and the bound that argument must stay within, `chainCapacity.continuationBytes` on Temporal.
 */
export interface IngressFrame {
  readonly population: string;
  readonly config: HostConfig;
  readonly rolloverEvents: number | null;
  readonly continuationBytes: number;
  /** The Event History byte budget of each Run (`population-history.ts`): `historyBudget.bytes` on Temporal. */
  readonly historyBytes: number;
  /** The Query bound an answer must fit, `populationResult` being unpaged: `chainCapacity.queryBytes` on Temporal. */
  readonly queryBytes: number;
}

/**
 * The continuation bound under `lowered`, the test-only override of `PopulationIngressArgs.continuationBytes`, which
 * may only lower `chainCapacity.continuationBytes`.
 */
export function continuationBound(lowered: number | null): number {
  return lowered === null ? chainCapacity.continuationBytes : Math.min(lowered, chainCapacity.continuationBytes);
}

/** The override the ingress's argument carries for `frame`'s bound: `null` unless a test lowered it. */
export function loweredContinuation(frame: IngressFrame): number | null {
  return frame.continuationBytes < chainCapacity.continuationBytes ? frame.continuationBytes : null;
}

/**
 * The most an item settling can grow the resting ingress: its ledger entry less the identifiers its queue entry already
 * carried (a command's identifier and digest, an emit's chain and input). A command's entry is its `populationResult`
 * answer, which the Query bound holds, inside `{"kind":"command","commandId":…,"digest":…,"answer":…}` instead of
 * `{"kind":"settled","answer":…}`; the fan-out stops an emit's entries within the same growth (`population.ts`).
 */
export function answerReserve(frame: IngressFrame): number {
  const ledgerShell = canonicalBytes({ kind: "command", commandId: "", digest: "", answer: null }) - 2 * canonicalBytes("") - canonicalBytes(null);
  const settledShell = canonicalBytes({ kind: "settled", answer: null }) - canonicalBytes(null);
  return frame.queryBytes + ledgerShell - settledShell;
}

/**
 * The most the answer of `current` may grow the ingress: the reserve less the hand-offs that go before their turn, which
 * an ingress too full to admit them performs all the same (`interrupted` in `population.ts`).
 */
export function answerRoom<M>(frame: IngressFrame, current: InFlight<M>): number {
  let room = answerReserve(frame);
  for (let each = current; each.resumes !== null; each = each.resumes) room -= canonicalBytes(each.item) + 1;
  return room;
}

/**
 * The ingress could not carry its state across Continue-As-New even with an empty ledger once an item settled: nothing
 * left could shrink it, so the ingress fails closed rather than run on over the bound (`ingressContinuationCode`).
 * Admission makes it unreachable from admitted inputs (`settledFit` in `population.ts`); it guards that invariant.
 */
export class IngressCapacityExceeded extends Error {
  constructor() {
    super(ingressContinuationCode);
    this.name = "IngressCapacityExceeded";
  }
}

function argumentBytes(frame: IngressFrame, carriedBytes: number): number {
  return objectBytes({
    population: canonicalBytes(frame.population),
    config: canonicalBytes(frame.config),
    rolloverEvents: canonicalBytes(frame.rolloverEvents),
    continuationBytes: canonicalBytes(loweredContinuation(frame)),
    historyBytes: canonicalBytes(loweredHistory(frame.historyBytes)),
    // Counted whether or not the Run has one to tell, so that no silence takes the room of what was admitted.
    silentMs: canonicalBytes(Number.MAX_SAFE_INTEGER),
    silentCount: canonicalBytes(Number.MAX_SAFE_INTEGER),
    lineWait: canonicalBytes({ ms: Number.MAX_SAFE_INTEGER, atMs: Number.MAX_SAFE_INTEGER } satisfies LineWait),
    carried: carriedBytes,
  });
}

/**
 * The canonical bytes of the Continue-As-New argument that would carry `state`. It
 * encodes the in-flight fan-out machine, so only a Continue-As-New measures it, never a driver step (`IngressState`).
 */
export function ingressContinuationBytes<P, S, M>(port: PopulationPort<P, S, M>, frame: IngressFrame, state: IngressState<M>): number {
  return argumentBytes(frame, canonicalBytes(carriedState(port, withoutAnswers(state))));
}

/**
 * The bytes of that argument for `state` at rest: what every admission and every settled item must keep within the
 * bound. The item in flight and what it interrupts count as the queue entries they were admitted as, never their fan-out
 * machines: a settled entry replaces that queue entry and grows the ingress by at most the answer reserve, which leaves out the identifiers the
 * entry carried (`answerReserve`), so an admission made while it is in flight must still see them. Its machine is
 * measured only when the ingress would continue as new during it, and holds that rollover until it settles when it
 * does not fit. Two growths happen while the item is in flight and are absorbed by that entry's bytes beyond its
 * identifiers, which `answerReserve` leaves free: a Timer start's ledger growth when the start answers, at most a new
 * start's entry with one range behind a gap, and the ordinal's digit growth when the item is taken (a `timerStart`
 * command carries the occurrence's fields in its entry),
 * and likewise the digit growth of a deployment ordinal a refused started deployment consumes (`startedDeployment`).
 */
export function restingIngressBytes<M>(frame: IngressFrame, state: IngressState<M>): number {
  const queue = [...itemsInFlight(state), ...state.queue];
  return argumentBytes(frame, canonicalBytes({ ...withoutAnswers(state), queue, current: null, registered: registeredAtMost, notices: widestNotices }));
}

/**
 * The shards' counts at their widest, which the at-rest measure counts instead of the held ones: a shard's count changes
 * without an admission (`withRegistered`), so its room is held from the start.
 */
const registeredAtMost = Array.from({ length: registryCapacity.shards },
  () => ({ count: registryCapacity.registrations, keys: Number.MAX_SAFE_INTEGER, version: Number.MAX_SAFE_INTEGER }));

/** `state` carried whole, its item in flight included, with the ledger yielding as in `fittedAtRest`; `null` if impossible. */
export function fittedIngress<P, S, M>(port: PopulationPort<P, S, M>, frame: IngressFrame, state: IngressState<M>): IngressState<M> | null {
  return evicted(state, ingressContinuationBytes(port, frame, state) - frame.continuationBytes, 0);
}

/**
 * `state` at rest with the oldest ledger entries evicted until the ingress could carry it across Continue-As-New, or
 * `null` when it could not without evicting one of its `kept` newest entries. The ledger only remembers settled answers,
 * so it yields first, as it does to its count; an answer just settled is kept.
 */
export function fittedAtRest<M>(frame: IngressFrame, state: IngressState<M>, kept = 0): IngressState<M> | null {
  return evicted(state, restingIngressBytes(frame, state) - frame.continuationBytes, kept);
}

/**
 * `state` admitted at rest: as `fittedAtRest`, with room kept for the answer of the item in flight (`answerReserve`), so
 * a settling answer never takes the ingress past the bound. Every admission measures this way.
 */
export function admittedAtRest<M>(frame: IngressFrame, state: IngressState<M>): IngressState<M> | null {
  return evicted(state, restingIngressBytes(frame, state) + answerReserve(frame) - frame.continuationBytes, 0);
}

/**
 * The item in flight as the ingress would carry it, and how each receiver it has still to reach shrinks it, if the
 * receiver commits and throws nothing. What a receiver throws is known only once it is reached.
 */
export interface FanOutWalk {
  readonly bytes: number;
  /** The bytes gone once the receivers up to and with each one were reached, for as many as the fan-out may reach and its answer has room for. */
  readonly freed: readonly number[];
}

/** The walk of `current`, which holds all it reads: a walk stands while its item does, whatever else the ingress takes. */
export function fanOutWalk<P, S, M>(port: PopulationPort<P, S, M>, frame: IngressFrame, current: InFlight<M>): FanOutWalk {
  const bytes = canonicalBytes(carriedItem(port, current));
  const freed: number[] = [];
  if (!isFanningOut(current)) return { bytes, freed };
  let phase = current.phase;
  const reach = port.fanOutReach(phase.machine);
  const starts = startsAhead(port, phase.machine);
  const lastStart = new Map([...starts].map(([index, deploymentId]) => [deploymentId, index]));
  const summaries = new Map(current.summaries);
  const routes = new Map(current.routes.map((route) => [route[0], route]));
  let sum = 0;
  for (const [index, { receiver, emission, bytes: held }] of port.fanOutAhead(phase.machine).entries()) {
    if (receiver === null) continue;
    // A fan-out that was stopped or reached its most ends before this receiver, and nothing of it is carried.
    if (freed.length >= reach) break;
    const entry = committedEntry(port, current, receiver, emission);
    const rendered = entryBytes(port, entry);
    // So does one without room for the receiver's entry.
    if (!roomFor(phase, rendered, answerRoom(frame, current))) break;
    phase = { ...phase, answer: withEntry(phase.answer, rendered) };
    const view = port.receiverView(receiver);
    const key = view.kind === "occurrence" ? occurrenceKey(view.occurrence) : null;
    const started = starts.get(index);
    sum += held - canonicalBytes(entry);
    const route = key === null ? undefined : routes.get(key);
    if (route !== undefined) sum += canonicalBytes(route) + 1;
    if (started !== undefined && lastStart.get(started) === index) sum += canonicalBytes([started, summaries.get(started) ?? null]) + 1;
    freed.push(sum);
  }
  return { bytes, freed };
}

/** Each registry shard's count at its widest once it took `registrations` more. */
export function widestCounts<M>(state: IngressState<M>, registrations: number): readonly ShardCount[] {
  const version = Math.max(0, ...state.registered.map((shard) => shard.version)) + registrations;
  return Array.from({ length: registryCapacity.shards }, () =>
    ({ count: registryCapacity.registrations, keys: populationCapacity.addressKeys, version }));
}

/**
 * The bytes the ingress would carry beside its item in flight and its ledger, which yields, with `registered` for its shards'
 * counts. What it remembers of thrown Signals counts at its widest: each receiver that fails adds to it, which no input judged
 * before could know.
 */
export function besideFanOutBytes<M>(frame: IngressFrame, state: IngressState<M>, registered: readonly ShardCount[]): number {
  return argumentBytes(frame, canonicalBytes({ ...withoutAnswers(state), ledger: [], current: null, registered, notices: widestNotices })) - canonicalBytes(null);
}

/**
 * What the fan-out records once `receiver`, reached by `emission`, committed, or the failure of a start past the identity
 * bound, which is never made. Every measure of an entry not yet recorded reads it here: a start's identity embeds the
 * command's identifier and, in a cascade, the throw it answers, so no two emissions' entries need be as long. It reads
 * the item in flight alone, so no input the ingress takes meanwhile changes an entry that was judged.
 */
export function committedEntry<P, S, M>(port: PopulationPort<P, S, M>, current: FanningOut<M>, receiver: Wire, emission: Wire | null): Wire {
  const view = port.receiverView(receiver);
  if (view.kind === "occurrence") return port.deliveredEntry(port.receiverTarget(receiver));
  const summary = current.summaries.find(([held]) => held === view.deploymentId)?.[1];
  if (summary === undefined) throw new TypeError(`deployment ${String(view.deploymentId)} is not registered`);
  const instanceId = startIdentity(port, current, emission, view);
  const refused = identityFailure(port, current.phase.identityBytes, instanceId);
  return refused === null ? port.startedEntry(summary, instanceId, view.startEvent) : port.failedEntry(receiver, refused);
}

/** The identity of the instance the fan-out of `current` starts at `start`: `emission`'s, or the command's without one. */
export function startIdentity<P, S, M>(port: PopulationPort<P, S, M>, current: InFlight<M>, emission: Wire | null,
  start: Extract<ReceiverView, { kind: "start" }>): string {
  const commandId = current.item.kind === "command" ? current.item.commandId : current.item.reference.commandId;
  return emission === null ? port.startedInstanceId(commandId, start.deploymentId, start.startEvent)
    : port.emissionStartedId(emission, commandId, start.deploymentId, start.startEvent);
}

/** What a Timer start in flight may add to the state at rest before its queue entry makes up for it, and to spare. */
const inFlightGrowth = 128;

/**
 * `frame` with the room `candidate` takes beyond `state` held back, which every admission measures against while a
 * deployment's Workflow starts: the deployment registers only after it, and must not find its room given away.
 */
export function holdingRoom<M>(frame: IngressFrame, state: IngressState<M>, candidate: IngressState<M>): IngressFrame {
  const grows = restingIngressBytes(frame, { ...candidate, ledger: [] }) - restingIngressBytes(frame, { ...state, ledger: [] });
  return { ...frame, continuationBytes: frame.continuationBytes - Math.max(0, grows) - inFlightGrowth };
}

/** `state` without its oldest ledger entries worth `excess` bytes; a removed entry takes its comma, the last one none. */
function evicted<M>(state: IngressState<M>, excess: number, kept: number): IngressState<M> | null {
  if (excess <= 0) return state;
  let freed = 0;
  let evicted = 0;
  while (freed < excess && evicted < state.ledger.length - kept) {
    freed += canonicalBytes(state.ledger[evicted]) + (evicted + 1 < state.ledger.length ? 1 : 0);
    evicted += 1;
  }
  if (freed < excess) return null;
  return { ...state, ledger: state.ledger.slice(evicted) };
}
