/**
 * The bytes a population fan-out's answer takes as it grows ([capacity table](../../../docs/TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#workflow-chain-capacity)):
 * each entry measured once as the driver (`population.ts`) records it, and the room a receiver needs before it is
 * reached, so a fan-out stops by its answer's bytes as it stops at the receiver cap and every answer fits the Query
 * bound within the ingress's answer reserve (`answerReserve`).
 */
import { canonicalBytes, chainCapacity } from "./capacity.js";
import type { OwnPart } from "./population-contract.js";
import { lostDeploymentsBytes, mostLost, type AskedDeployments } from "./population-lost.js";
import { allInFlight, type FanOutPhase, type Finish, type IngressState } from "./population.js";
import type { JsonValue, PopulationPort, ResolutionParts, Wire } from "./port.js";

/**
 * What a fan-out's entries make of its item's settled ledger entry, kept as each is recorded so none is measured twice:
 * `growth` is that entry's bytes were it to settle now, less the identifiers its queue entry carried (`answerReserve`),
 * and
 * `listBytes` what the entry list adds with its first entry (a committed delivery leaves out an empty `cascade`);
 * `stopBytes` is the room kept for how it may end (`fanOutBounds`).
 */
export interface AnswerBytes {
  readonly growth: number;
  readonly entries: number;
  readonly listBytes: number;
  readonly stopBytes: number;
}

/** The bytes a committed delivery's resolution adds with a first cascade entry: `,"cascade":[]` around it. */
const cascadeListBytes = canonicalBytes({ kind: "", cascade: [] }) - canonicalBytes({ kind: "" });

/** The fan-out of `machine` as the answer of `state`'s item in flight begins: measured once, with the entries `finish` already holds. */
export function fanningOut<P, S, M>(port: PopulationPort<P, S, M>, state: IngressState<M>, machine: M, budget: number, finish: Finish): FanOutPhase<M> {
  const current = state.current;
  if (current === null) throw new TypeError("no population item is in flight");
  const item = current.item;
  const { identityBytes, stopBytes } = fanOutBounds(port, state);
  if (finish.kind === "emit") {
    if (item.kind !== "emit") throw new TypeError("only an emit cascades its hand-off");
    const { workflowId, revision } = item.reference;
    const growth = canonicalBytes({ kind: "emit", workflowId, revision, entries: [] }) - canonicalBytes(workflowId) - canonicalBytes(revision);
    return { kind: "fanOut", machine, budget, finish, stop: null, lost: null, identityBytes, answer: { growth, entries: 0, listBytes: 0, stopBytes } };
  }
  if (item.kind !== "command" || current.view === null) throw new TypeError("only a command resolves");
  const answer = { commandId: current.view.commandId, ordinal: current.ordinal, atMs: current.atMs, ...ownPart(port, finish) };
  const growth = canonicalBytes({ kind: "command", commandId: answer.commandId, digest: item.digest, answer }) -
    canonicalBytes(item.commandId) - canonicalBytes(item.digest);
  const entries = finish.kind === "fanOut" ? finish.prefix.length : 0;
  return { kind: "fanOut", machine, budget, finish, stop: null, lost: null, identityBytes,
    answer: { growth, entries, listBytes: finish.kind === "committed" ? cascadeListBytes : 0, stopBytes } };
}

/** What a command's fan-out of Signals ends with, before any of their receivers. */
function ownPart<P, S, M>(port: PopulationPort<P, S, M>, finish: Exclude<Finish, { readonly kind: "emit" }>): OwnPart {
  const parts: ResolutionParts = finish.kind === "fanOut"
    ? { kind: "fanOut", entries: finish.prefix } : { kind: "committed", target: finish.target, cascade: [] };
  return { resolution: port.renderResolution(parts), chain: finish.kind === "committed" ? finish.chain : null };
}

/**
 * What the command `commandId`, with `digest` the one of that content only, did by itself while the Signals it caused are under way,
 * `null` at every other step. A broadcast and an evaluation have no part of their own.
 */
export function reachedAlready<P, S, M>(port: PopulationPort<P, S, M>, state: IngressState<M>, commandId: string, digest: string | null): OwnPart | null {
  for (const { item, phase } of allInFlight(state)) {
    if (item.kind !== "command" || item.commandId !== commandId || (digest !== null && item.digest !== digest) || phase.kind !== "fanOut") continue;
    const { finish } = phase;
    return finish.kind === "emit" || (finish.kind === "fanOut" && finish.prefix.length === 0) ? null : ownPart(port, finish);
  }
  return null;
}

/** `bytes` with one more entry of `entryBytes`. */
export function withEntry(bytes: AnswerBytes, entryBytes: number): AnswerBytes {
  return { ...bytes, growth: bytes.growth + entryBytes + (bytes.entries === 0 ? bytes.listBytes : 1), entries: bytes.entries + 1 };
}

export function entryBytes<P, S, M>(port: PopulationPort<P, S, M>, entry: Wire): number {
  return canonicalBytes((port.renderEntries([entry]) as readonly JsonValue[])[0]);
}

/**
 * What a fan-out holds of the population's bounds from one scan's answer to the next, whatever deployment registers
 * meanwhile, so what was judged of its receivers stays true until they are reached: the longest identity a start gets,
 * and the largest stop entry a later receiver may need. That entry's instance identity is within the population's
 * identity bound, which every registration, population start and Call keeps (OD14), and its element or start event is one
 * of a registered program's (`IngressState.identifierBytes`) or of one a cascade finds later, within
 * `chainCapacity.elementIdentifierBytes`. A fan-out cannot see the registrations the shards hold, so the reserve reads
 * the bound, never the identities registered. The room also holds what the answer says of lost deployments (`lostDeploymentsOf`),
 * which a snapshot may find after any entry.
 */
export function fanOutBounds<P, S, M>(port: PopulationPort<P, S, M>, state: IngressState<M>): { readonly identityBytes: number; readonly stopBytes: number } {
  const identifierBytes = Math.max(state.identifierBytes, chainCapacity.elementIdentifierBytes + canonicalBytes(""));
  return { identityBytes: state.identityBytes, stopBytes: port.stopEntryBytes(identityCanonicalBytes(state.identityBytes), identifierBytes) + lostDeploymentsBytes };
}

/** The fan-out of `phase` going on with `machine`, whose snapshot was answered by `snapshot` in `state`. */
export function snapshotTaken<P, S, M>(port: PopulationPort<P, S, M>, state: IngressState<M>, phase: FanOutPhase<M>, machine: M,
  snapshot: AskedDeployments): FanOutPhase<M> {
  const { identityBytes, stopBytes } = fanOutBounds(port, state);
  return { ...phase, machine, lost: mostLost(phase.lost, snapshot), identityBytes, answer: { ...phase.answer, stopBytes } };
}

/**
 * The most canonical bytes an identity of `utf8Bytes` UTF-8 bytes takes: a control character is one byte that JSON
 * escapes as six (`\u001f`), and no character takes more bytes escaped than that per byte of its UTF-8.
 */
function identityCanonicalBytes(utf8Bytes: number): number {
  return 6 * utf8Bytes + canonicalBytes("");
}

/**
 * Whether the fan-out may record an entry of `bytes` and still stop at any later receiver within `limit`, the most an
 * answer may grow the ingress (`answerReserve`), which keeps a command's `populationResult` within the Query bound.
 */
export function roomFor<M>(phase: FanOutPhase<M>, bytes: number, limit: number): boolean {
  return withEntry(withEntry(phase.answer, bytes), phase.answer.stopBytes).growth <= limit;
}

/** Whether a fan-out just begun could record `entries` and still stop within `limit`; one that could not is refused before its first receiver. */
export function stoppable<P, S, M>(port: PopulationPort<P, S, M>, phase: FanOutPhase<M>, entries: readonly Wire[], limit: number): boolean {
  const recorded = entries.reduce((bytes, entry) => withEntry(bytes, entryBytes(port, entry)), phase.answer);
  return withEntry(recorded, phase.answer.stopBytes).growth <= limit;
}

/** The fan-out with no receiver left to spend, so it stops at the receiver it was about to reach, recording `code`. */
export function spent<P, S, M>(port: PopulationPort<P, S, M>, phase: FanOutPhase<M>, code: string): FanOutPhase<M> {
  return { ...phase, machine: port.fanOutSpent(phase.machine), stop: code };
}

/** The phase with the entry `entry` recorded for the receiver it reached, measured once. */
export function recorded<P, S, M>(port: PopulationPort<P, S, M>, phase: FanOutPhase<M>, entry: Wire, intents: readonly Wire[],
  emitter: string): FanOutPhase<M> {
  return { ...phase, machine: port.fanOutRecord(phase.machine, entry, intents, emitter), answer: withEntry(phase.answer, entryBytes(port, entry)) };
}
