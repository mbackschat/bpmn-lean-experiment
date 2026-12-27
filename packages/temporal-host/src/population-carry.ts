/**
 * What the population ingress carries across Continue-As-New, and its measure against the continuation bound
 * ([capacity table](../../../docs/TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#workflow-chain-capacity)): the carried state with
 * its in-flight fan-out machine in wire form, the ledger eviction that keeps it within the bound, and what a Run owes the
 * answers no Update returned. The driver (`population.ts`) measures the state at rest; only a Continue-As-New encodes the
 * machine.
 */
import { CapacityBound, canonicalBytes, capacityCode, chainCapacity, objectBytes } from "./capacity.js";
import type { HostConfig } from "./host-contract.js";
import { loweredHistory } from "./population-history.js";
import type { IngressState, Phase, Settled } from "./population.js";
import type { PopulationPort, Wire } from "./port.js";
import { registryCapacity } from "./population-registry.js";

/** The code of a registration, deployment, command or Timer start the ingress could no longer carry across Continue-As-New. */
export const ingressContinuationCode = capacityCode(CapacityBound.Continuation);

/** `state` with its in-flight fan-out machine in wire form, as the ingress carries it across Continue-As-New. */
export function carriedState<P, S, M>(port: PopulationPort<P, S, M>, state: IngressState<M>): IngressState<Wire> {
  return { ...state, current: state.current === null ? null
    : { ...state.current, phase: machinePhase(state.current.phase, (machine) => port.machineWire(machine)) } };
}

/**
 * A carried state with its in-flight fan-out machine as the binding's value again. The commands its ledger carries are
 * held for the Run as well, under a ticket no command has: the Run before may have answered some `pending`, whose
 * clients still read them once this Run's admissions made the ledger yield them.
 */
export function resumedState<P, S, M>(port: PopulationPort<P, S, M>, state: IngressState<Wire>): IngressState<M> {
  const answers = state.ledger.flatMap((entry) => entry.kind === "command" ? [[0, entry] as const] : []);
  return { ...state, answers, current: state.current === null ? null : { ...state.current, phase: machinePhase(state.current.phase, port.machineOf) } };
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
 * bound. The item in flight counts as the queue entry it was admitted as, never its fan-out machine: its settled entry
 * replaces that queue entry and grows the ingress by at most the answer reserve, which leaves out the identifiers the
 * entry carried (`answerReserve`), so an admission made while it is in flight must still see them. Its machine is
 * measured only when the ingress would continue as new during it, and holds that rollover until it settles when it
 * does not fit. Two growths happen while the item is in flight and are absorbed by that entry's bytes beyond its
 * identifiers, which `answerReserve` leaves free: a Timer start's ledger growth when the start answers, at most a new
 * start's watermark or one listed occurrence, and the ordinal's digit growth when the item is taken (a `timerStart`
 * command carries the occurrence's fields in its entry),
 * and likewise the digit growth of a deployment ordinal a refused started deployment consumes (`startedDeployment`).
 */
export function restingIngressBytes<M>(frame: IngressFrame, state: IngressState<M>): number {
  const queue = state.current === null ? state.queue : [state.current.item, ...state.queue];
  return argumentBytes(frame, canonicalBytes({ ...withoutAnswers(state), queue, current: null, registered: registeredAtMost }));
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
