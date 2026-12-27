/**
 * The bytes a population fan-out's answer takes as it grows ([capacity table](../../../docs/TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#workflow-chain-capacity)):
 * each entry measured once as the driver (`population.ts`) records it, and the room a receiver needs before it is
 * reached, so a fan-out stops by its answer's bytes as it stops at the receiver cap and every answer fits the Query
 * bound within the ingress's answer reserve (`answerReserve`).
 */
import { canonicalBytes, chainCapacity } from "./capacity.js";
import type { Finish, InFlight, IngressState, Phase } from "./population.js";
import type { JsonValue, PopulationPort, ResolutionParts, Wire } from "./port.js";

/**
 * What a fan-out's entries make of its item's settled ledger entry, kept as each is recorded so none is measured twice:
 * `growth` is that entry's bytes were it to settle now, less the identifiers its queue entry carried (`answerReserve`),
 * and
 * `listBytes` what the entry list adds with its first entry (a committed delivery leaves out an empty `cascade`).
 */
export interface AnswerBytes {
  readonly growth: number;
  readonly entries: number;
  readonly listBytes: number;
}

/** The bytes a committed delivery's resolution adds with a first cascade entry: `,"cascade":[]` around it. */
const cascadeListBytes = canonicalBytes({ kind: "", cascade: [] }) - canonicalBytes({ kind: "" });

/** The fan-out of `machine` as its item's answer begins: measured once, with the entries `finish` already holds. */
export function fanningOut<P, S, M>(port: PopulationPort<P, S, M>, current: InFlight<M>, machine: M, budget: number, finish: Finish): Phase<M> {
  const item = current.item;
  if (finish.kind === "emit") {
    if (item.kind !== "emit") throw new TypeError("only an emit cascades its hand-off");
    const { workflowId, revision } = item.reference;
    const growth = canonicalBytes({ kind: "emit", workflowId, revision, entries: [] }) - canonicalBytes(workflowId) - canonicalBytes(revision);
    return { kind: "fanOut", machine, budget, finish, stop: null, answer: { growth, entries: 0, listBytes: 0 } };
  }
  if (item.kind !== "command" || current.view === null) throw new TypeError("only a command resolves");
  const parts: ResolutionParts = finish.kind === "fanOut"
    ? { kind: "fanOut", entries: finish.prefix } : { kind: "committed", target: finish.target, cascade: [] };
  const answer = {
    commandId: current.view.commandId, ordinal: current.ordinal, atMs: current.atMs, resolution: port.renderResolution(parts),
    chain: finish.kind === "committed" ? finish.chain : null,
  };
  const growth = canonicalBytes({ kind: "command", commandId: answer.commandId, digest: item.digest, answer }) -
    canonicalBytes(item.commandId) - canonicalBytes(item.digest);
  const entries = finish.kind === "fanOut" ? finish.prefix.length : 0;
  return { kind: "fanOut", machine, budget, finish, stop: null,
    answer: { growth, entries, listBytes: finish.kind === "committed" ? cascadeListBytes : 0 } };
}

/** `bytes` with one more entry of `entryBytes`. */
export function withEntry(bytes: AnswerBytes, entryBytes: number): AnswerBytes {
  return { ...bytes, growth: bytes.growth + entryBytes + (bytes.entries === 0 ? bytes.listBytes : 1), entries: bytes.entries + 1 };
}

export function entryBytes<P, S, M>(port: PopulationPort<P, S, M>, entry: Wire): number {
  return canonicalBytes((port.renderEntries([entry]) as readonly JsonValue[])[0]);
}

/**
 * The largest stop entry a later receiver may need: its instance identity within the population's identity bound,
 * which every registration, population start and Call keeps (OD14), and its element or start event one of a registered
 * program's (`IngressState.identifierBytes`). A fan-out cannot see the registrations the shards hold, so the reserve
 * reads the bound, never the identities registered.
 */
export function stopRoom<P, S, M>(port: PopulationPort<P, S, M>, state: IngressState<M>): number {
  return port.stopEntryBytes(identityCanonicalBytes(state.identityBytes), state.identifierBytes);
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
export function roomFor<P, S, M>(port: PopulationPort<P, S, M>, state: IngressState<M>, phase: Extract<Phase<M>, { kind: "fanOut" }>,
  bytes: number, limit: number): boolean {
  return withEntry(withEntry(phase.answer, bytes), stopRoom(port, state)).growth <= limit;
}

/**
 * Whether a fan-out just begun could record `entries` and still stop within `limit`; one that could not is refused before
 * its first receiver. The stop's room is that of the widest identifier a program may hold, since a deployment registered
 * while the fan-out runs widens the one `roomFor` keeps.
 */
export function stoppable<P, S, M>(port: PopulationPort<P, S, M>, state: IngressState<M>, phase: Phase<M>, entries: readonly Wire[],
  limit: number): boolean {
  if (phase.kind !== "fanOut") return true;
  const identifierBytes = Math.max(state.identifierBytes, chainCapacity.elementIdentifierBytes + canonicalBytes(""));
  const recorded = entries.reduce((bytes, entry) => withEntry(bytes, entryBytes(port, entry)), phase.answer);
  return withEntry(recorded, stopRoom(port, { ...state, identifierBytes })).growth <= limit;
}

/** The fan-out with no receiver left to spend, so it stops at the receiver it was about to reach, recording `code`. */
export function spent<P, S, M>(port: PopulationPort<P, S, M>, phase: Extract<Phase<M>, { kind: "fanOut" }>,
  code: string): Extract<Phase<M>, { kind: "fanOut" }> {
  return { ...phase, machine: port.fanOutSpent(phase.machine), stop: code };
}

/** The phase with the entry `entry` recorded for the receiver it reached, measured once. */
export function recorded<P, S, M>(port: PopulationPort<P, S, M>, phase: Extract<Phase<M>, { kind: "fanOut" }>, entry: Wire,
  intents: readonly Wire[], emitter: string): Phase<M> {
  return { ...phase, machine: port.fanOutRecord(phase.machine, entry, intents, emitter), answer: withEntry(phase.answer, entryBytes(port, entry)) };
}
