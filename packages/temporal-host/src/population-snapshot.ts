/**
 * A cascade snapshot read in the kernel's order ([population ingress](../../../docs/kernel/ARCHITECTURE-SPEC.md#population-ingress),
 * CIB-LIM-0158). A cascade's fan-out reaches the snapshot's receivers in `linearizeReceivers` order, the receivers of
 * each root instance whole, by the root's identity, and then starts by deployment, and reaches at most its remaining
 * reach of them before it stops at the next. The registry keys a chain by that identity, never by a called instance's.
 * So the snapshot is read in that order, merging the registry shards' identity-ordered lookups, and only until it holds
 * one receiver more than the reach: the history it records grows with the cascade's reach, never with the waiting
 * instances its Signal matches beyond them.
 *
 * Equal identities keep the whole read's order, by shard and then by Workflow ID (`linearizeReceivers` sorts stably what
 * the shards answer in that order), so the read is a prefix of the whole read's linearization, ending at a chain's or a
 * deployment's last receiver.
 *
 * An instance that does not answer keeps nobody waiting for good, since nobody can refuse the Signal of a step that
 * committed. Everybody else is asked first and their answers are held beside the page, then the silent ones again in rounds
 * (`Rounds`), until the wait for them ends and the page passes over them and says so. The order stays the kernel's all the
 * same: an answer joins the page only once every chain before it answered or was passed over.
 */
import { compareStrings } from "@bpmn-lean/kernel";

import { canonicalBytes } from "./capacity.js";
import { answeredFirst, areRecords, askedTogether, isCount, isRecord, unhurried, type NotingAttempt } from "./population-attempt.js";
import { withLost, type AskedDeployments } from "./population-lost.js";
import type { IdentityAfter, IdentityEntry } from "./population-registry.js";
import { PageFill, type PackedChainSignals, type PackedScanAnswer, type ScanPage } from "./population-scan.js";
import { Rounds, bothPassed, type AskedInstances, type RoundsLeft, type Silent } from "./population-silent.js";

/** Where a snapshot's next page starts: past the chain `workflowId` of `instanceId` in `shard`, or at the `index`th start. */
export type SnapshotCursor =
  | { readonly kind: "chains"; readonly instanceId: string; readonly shard: number; readonly workflowId: string }
  | { readonly kind: "starts"; readonly index: number };

export type SnapshotStarts = Extract<PackedScanAnswer, { readonly kind: "signalScan" }>["starts"];

export interface SnapshotPage extends Pick<ScanPage, "heard">, Pick<Silent, "awaitedMs"> {
  readonly answer: Extract<PackedScanAnswer, { readonly kind: "signalScan" }>;
  readonly next: SnapshotCursor | null;
}

/** What a snapshot page reads: a shard's identity-ordered lookup, a chain's and a deployment's Signal answer. */
export interface SnapshotReaders {
  readonly shards: number;
  readonly lookup: (shard: number, after: IdentityAfter | null, limit: number) => Promise<Readonly<{ chains: readonly IdentityEntry[]; more: boolean }>>;
  /** `null` for a chain that is gone or reaches no receiver. */
  readonly chain: (workflowId: string) => Promise<PackedChainSignals | null>;
  /** `null` for a lost deployment, which the page counts and passes over. */
  readonly deployment: (deploymentId: number) => Promise<SnapshotStarts[number] | null>;
  /** Whether `failure`, with which `chain` ended, says only that the call got no answer. */
  readonly ranOut: (failure: unknown) => boolean;
  /** Told of the chains the page passes over at the end of a round, some of them again where an attempt is lost before it told how far it came. */
  readonly passesOver: (chains: readonly IdentityEntry[]) => void;
  /** Whether the chain only waits for its turn to be rebuilt, as far as this process knows. Then nobody is passed over yet (`Rounds.over`). */
  readonly awaits: (workflowId: string) => boolean;
}

/** The chains a shard's lookup answers at a time, and the shards asked and the chains whose answers one step reads together. */
export const snapshotLookahead = askedTogether;

/**
 * The most canonical bytes of chains the merge holds, which an attempt leaves beside the page's own entries: together with
 * `scanPageBytes` they stay below the 2 MB Temporal takes in a heartbeat. 256 chains of digest Workflow IDs and
 * identities of 1,024 bytes fit twice.
 */
const mergeBytes = 524_288;

/** A chain the merge holds, of `shard`, and how far it was asked. */
interface Merged {
  readonly shard: number;
  readonly entry: IdentityEntry;
  /** Its answer, while a chain before it gave none; `null` where the page takes nothing of it, as when it was passed over. */
  readonly chain?: PackedChainSignals | null;
  /** The rounds in which it did not answer, and how often it was asked in vain; left out for none. */
  readonly rounds?: number;
  readonly tries?: number;
  /** Set once it failed by itself, and not because a call got no answer. */
  readonly failed?: true;
}

/**
 * How far the shards' lookups are merged: the first `shards` of them were asked, those in `open` answered a full
 * lookahead whose last chain is still held, so they have to be asked for what follows it, and `least` holds the chains
 * that come first in the merged order. Once every shard was asked and none is open, no chain up to the last of them is
 * missing; `cut` says that others follow.
 *
 * Invariant: nothing is held that comes after a chain that was dropped, else the page would pass the dropped one and
 * never ask it. So from the first drop on the merge holds no more chains than it then did: those come before every
 * dropped chain, so one that comes after a dropped chain comes after all of them and is not among the first so many. The
 * bytes alone would let it in, since a narrow chain fits where a wide one did not.
 */
interface Merge {
  readonly shards: number;
  readonly open: readonly number[];
  readonly least: readonly Merged[];
  readonly cut: boolean;
  /** Set once the answers held beside the page fill it, so that it ends behind them. */
  readonly full?: true;
}

const unmerged: Merge = { shards: 0, open: [], least: [], cut: false };

/** Where an attempt of a page stood: the chains and starts it gathered, and the position after them. */
export interface SnapshotPlace {
  readonly at: SnapshotCursor | null;
  readonly asked: number;
  readonly answer: SnapshotPage["answer"];
  readonly merge: Merge;
  readonly silence?: RoundsLeft;
}

/** Whether `left` has the shape of such a place, which one that another version of the Worker left may lack. Its content is trusted, as the Event History is. */
export function isSnapshotPlace(left: unknown): left is SnapshotPlace {
  if (!isRecord(left) || !isCount(left["asked"])) return false;
  const { at, answer, merge } = left;
  return (at === null || (isRecord(at) && (at["kind"] === "chains" ? isCount(at["shard"]) : at["kind"] === "starts" && isCount(at["index"])))) &&
    isRecord(answer) && answer["kind"] === "signalScan" && areRecords(answer["chains"]) && areRecords(answer["starts"]) &&
    isRecord(merge) && isCount(merge["shards"]) && Array.isArray(merge["open"]) && merge["open"].every(isCount) && areRecords(merge["least"]) &&
    typeof merge["cut"] === "boolean" && (left["silence"] === undefined || isRoundsLeft(left["silence"]));
}

const isRoundsLeft = (left: unknown): boolean =>
  isRecord(left) && (left["sinceMs"] === null || isCount(left["sinceMs"])) && isCount(left["seenMs"]) && Array.isArray(left["heard"]) && left["heard"].every(isCount) &&
  isCount(left["awaitedMs"]) && typeof left["awaits"] === "boolean";

/** The position of `shard`'s entries past the merged read's `from`: equal identities follow by shard, then Workflow ID. */
function shardAfter(from: Extract<SnapshotCursor, { kind: "chains" }> | null, shard: number): IdentityAfter | null {
  if (from === null) return null;
  if (shard < from.shard) return { instanceId: from.instanceId, ties: { kind: "all" } };
  if (shard > from.shard) return { instanceId: from.instanceId, ties: { kind: "none" } };
  return { instanceId: from.instanceId, ties: { kind: "through", workflowId: from.workflowId } };
}

/** The merged order: by identity, equal ones by shard, and within a shard by Workflow ID. */
const inOrder = (left: Merged, right: Merged): number => compareStrings(left.entry[1], right.entry[1]) || left.shard - right.shard ||
  compareStrings(left.entry[0], right.entry[0]);

/** The first of `chains`, which are in order, that the merge holds: at most `room`, and their bytes within `mergeBytes`, but one always. */
function heldOf(chains: readonly Merged[], room: number): number {
  let [held, bytes] = [0, 0];
  while (held < chains.length && held < room) {
    bytes += canonicalBytes(chains[held]!) + 1;
    if (held > 0 && bytes > mergeBytes) break;
    held += 1;
  }
  return held;
}

/** `merge` one step further, the shards asked for their chains past the position `at`, for a page that takes at most `room` more. */
async function mergedOn(read: SnapshotReaders, at: Extract<SnapshotCursor, { kind: "chains" }> | null, merge: Merge, room: number): Promise<Merge> {
  const again = merge.open.slice(0, snapshotLookahead);
  const further = Math.min(snapshotLookahead - again.length, read.shards - merge.shards);
  const questions = [
    ...again.map((shard) => {
      const [workflowId, instanceId] = merge.least.findLast((held) => held.shard === shard)!.entry;
      return [shard, { instanceId, ties: { kind: "through", workflowId } }] as const;
    }),
    ...Array.from({ length: further }, (_, index) => [merge.shards + index, shardAfter(at, merge.shards + index)] as const),
  ];
  const found = (await answeredFirst(questions, ([shard, after]) => read.lookup(shard, after, snapshotLookahead)))
    .map(([[shard], page]) => ({ shard, ...page }));
  const answeredAgain = Math.min(again.length, found.length);
  const chains = [...merge.least, ...found.flatMap((page) => page.chains.map((entry) => ({ shard: page.shard, entry })))].sort(inOrder);
  const held = heldOf(chains, merge.cut ? merge.least.length : room);
  // A shard that lost its last chain here has nothing before those held.
  const past = new Set(chains.slice(held).map(({ shard }) => shard));
  const open = [...merge.open.slice(answeredAgain), ...found.filter(({ more }) => more).map(({ shard }) => shard)].filter((shard) => !past.has(shard));
  return { shards: merge.shards + found.length - answeredAgain, open, least: chains.slice(0, held), cut: merge.cut || past.size > 0 };
}

const isAsked = ({ chain }: Merged): boolean => chain !== undefined;
const roundsOf = ({ rounds = 0 }: Merged): number => rounds;

/**
 * The chains that do not answer an attempt which stood at a place, and when the last attempt that asked anybody was scheduled;
 * `null` before one did. One that only got no answer in the first round is none of them: a Worker that has to replay
 * hundreds of healthy ones leaves many of them unanswered then.
 */
export function unansweredIn({ merge, silence }: SnapshotPlace): Readonly<{ workflowIds: readonly string[]; seenMs: number }> | null {
  return silence === undefined ? null : {
    workflowIds: merge.least.flatMap((chain) => !isAsked(chain) && (chain.failed === true || roundsOf(chain) > 1) ? [chain.entry[0]] : []), seenMs: silence.seenMs,
  };
}

/**
 * The chains of `least` to ask side by side in the round `round`: those not asked in vain in it yet go first, and in the first
 * round one that is known to be silent goes last. Every other round asks from the other end, since a Worker that spends all
 * the time a call has on one chain fails those behind it as well.
 */
function toAsk(least: readonly Merged[], round: number, silences: Rounds): readonly Merged[] {
  const waiting = least.filter((chain) => !isAsked(chain) && roundsOf(chain) === round);
  const unsuspected = round > 0 ? [] : waiting.filter(({ entry: [workflowId] }) => !silences.isKnown(workflowId));
  const group = unsuspected.length > 0 ? unsuspected : waiting;
  return (round % 2 === 0 ? [...group] : [...group].reverse()).sort((one, other) => (one.tries ?? 0) - (other.tries ?? 0)).slice(0, askedTogether);
}

/** `least` once the chains of `toAsk` answered or not, and the failures of these by Workflow ID. */
async function askedOn(read: SnapshotReaders, least: readonly Merged[], round: number, silences: Rounds): Promise<readonly [readonly Merged[], ReadonlyMap<string, unknown>]> {
  const group = toAsk(least, round, silences);
  const outcomes = await Promise.allSettled(group.map(({ entry: [workflowId] }) => read.chain(workflowId)));
  const nobodyAnswered = outcomes.every(({ status }) => status === "rejected");
  const someFailedThemselves = outcomes.some((outcome) => outcome.status === "rejected" && !read.ranOut(outcome.reason));
  /**
   * Whether the round is over for one that failed with `reason`. In a later round not beside one that answered, nor for a call
   * that only ran out of time beside one that failed by itself, as at the end of a replay: either may have taken the Worker's
   * time. The look ends all the same, since the round is over for at least one of every group: for those that answered, else
   * for those that failed by themselves, else for all. Where one replay takes more than half a call's time, a whole group can
   * run out behind the replay before it, and healthy ones count.
   */
  const counts = (reason: unknown): boolean => round === 0 || nobodyAnswered && (!someFailedThemselves || !read.ranOut(reason));
  const told = new Map(group.map((chain, index) => [chain, outcomes[index]!] as const));
  const failures = new Map<string, unknown>();
  const asked = least.map((chain): Merged => {
    const outcome = told.get(chain);
    if (outcome === undefined) return chain;
    const { shard, entry, tries = 0 } = chain;
    if (outcome.status === "fulfilled") {
      silences.answered(entry[0]);
      return { shard, entry, chain: outcome.value };
    }
    failures.set(entry[0], outcome.reason);
    const failed = chain.failed === true || !read.ranOut(outcome.reason);
    return { shard, entry, rounds: counts(outcome.reason) ? round + 1 : round, tries: tries + 1, ...(failed ? { failed } : {}) };
  });
  return [asked, failures];
}

/** `merge` without the chains behind the one that fills the page or brings the last of the `wanted` receivers, whatever those before it still answer. */
function neededOf(fill: PageFill, merge: Merge, wanted: number): Merge {
  const { least } = merge;
  const joining = fill.joining(least.map(({ chain }) => chain ?? null));
  let receivers = 0;
  const last = least.slice(0, joining).findIndex(({ chain }) => (receivers += chain?.receivers.count ?? 0) >= wanted);
  if (last >= 0) return { ...merge, least: least.slice(0, last + 1) };
  return joining === least.length ? merge : { ...merge, least: least.slice(0, joining), cut: true, full: true };
}

/** What a snapshot's look is told of silent instances, and when its attempt was scheduled. */
export interface SnapshotLook extends Silent {
  readonly nowMs: number;
}

/**
 * The page of the snapshot from `from` on, in the kernel's order, holding the chains and then the starts of `deployments`
 * (ascending, as `linearizeReceivers` orders them) until it holds `want` receivers, or its page is full or asked its
 * count of Workflows; `next` is `null` once it holds them or nothing is left. However many
 * attempts it took, it is the page one attempt would have read, as far as the registrations and the answers stayed the same
 * meanwhile: a later attempt looks up anew what follows its place, as a further page does. The failure that ends an attempt
 * after a round names one that gave no answer, for whoever looks at the Activity.
 */
export async function snapshotPage(read: SnapshotReaders, deployments: readonly number[], from: SnapshotCursor | null,
  want: number, { left, leave, note }: NotingAttempt<SnapshotPlace> = unhurried(), { nowMs, ...told }: SnapshotLook = { silent: [], nowMs: 0 }): Promise<SnapshotPage> {
  const [chains, starts] = [[...left?.answer.chains ?? []], [...left?.answer.starts ?? []]];
  const fill = new PageFill(left === null ? null : { asked: left.asked, chains, starts });
  let at = left === null ? from : left.at;
  let merge = left?.merge ?? unmerged;
  let lost: AskedDeployments = left?.answer.lost === undefined ? {} : { lost: left.answer.lost };
  let passed: AskedInstances = left?.answer.passedOver === undefined ? {} : { passedOver: left.answer.passedOver };
  const silences = new Rounds(told, nowMs, left?.silence ?? null);
  let registryAnswered = false;
  let receivers = chains.reduce((total, chain) => total + chain.receivers.count, 0) + starts.reduce((total, start) => total + start.receivers.length, 0);
  const answer = (): SnapshotPage["answer"] => ({ kind: "signalScan", chains: [...chains], starts: [...starts], ...lost, ...passed });
  const page = (next: SnapshotCursor | null): SnapshotPage => {
    const { heard, awaitedMs } = silences.left;
    return { answer: answer(), next, ...(heard.length === 0 ? {} : { heard }), ...(awaitedMs === 0 ? {} : { awaitedMs }) };
  };
  const place = (): SnapshotPlace => ({ at, asked: fill.asked, answer: answer(), merge, silence: silences.left });
  const stand = (): void => { leave(place()); };
  while (at?.kind !== "starts") {
    if (fill.spent) return page(at);
    if (merge.shards < read.shards || merge.open.length > 0) {
      merge = await mergedOn(read, at, merge, fill.left);
      stand();
      continue;
    }
    const [first] = merge.least;
    if (first === undefined) {
      if (merge.full === true) return page(at);
      // What follows a cut is merged anew from the last chain on.
      if (merge.cut) merge = unmerged;
      else at = { kind: "starts", index: 0 };
      continue;
    }
    if (first.chain !== undefined) {
      const { shard, entry: [workflowId, instanceId], chain } = first;
      if (chain !== null) {
        if (!fill.take(chain)) return page(at);
        chains.push(chain);
        receivers += chain.receivers.count;
      }
      fill.asked += 1;
      at = { kind: "chains", instanceId, shard, workflowId };
      if (receivers >= want) return page(null);
      merge = { ...merge, least: merge.least.slice(1) };
      continue;
    }
    if (silences.interrupted) merge = { ...merge, least: merge.least.map(({ rounds: _rounds, tries: _tries, failed: _failed, ...chain }) => chain) };
    const round = Math.min(...merge.least.filter((chain) => !isAsked(chain)).map(roundsOf));
    // A silence is told from a Worker or a server that is away by a registry shard that answers in the same attempt.
    if (round > 0 && !registryAnswered) await read.lookup(first.shard, null, 1);
    registryAnswered = true;
    silences.asks(round);
    const [asked, failures] = await askedOn(read, merge.least, round, silences);
    merge = neededOf(fill, { ...merge, least: asked }, want - receivers);
    const silent = merge.least.filter((chain) => !isAsked(chain));
    if (silent.length > 0 && silent.every((chain) => roundsOf(chain) > round)) {
      if (!silences.over(silent.length, passed.passedOver?.count ?? 0, silent.some(({ entry: [workflowId] }) => read.awaits(workflowId)))) {
        const [unanswered] = silent[0]!.entry;
        note(place());
        throw failures.get(unanswered) ?? new Error(`${unanswered} did not answer: an attempt before this one asked it`);
      }
      read.passesOver(silent.map(({ entry }) => entry));
      passed = silent.reduce<AskedInstances>((held, { entry: [workflowId, instanceId] }) => bothPassed(held, { passedOver: { count: 1, workflowId, instanceId } }), passed);
      merge = { ...merge, least: merge.least.map((chain) => isAsked(chain) ? chain : { shard: chain.shard, entry: chain.entry, chain: null }) };
    }
    stand();
  }
  const ordered = [...deployments].sort((one, other) => one - other);
  for (let { index } = at; index < ordered.length; index += 1) {
    at = { kind: "starts", index };
    if (fill.spent) return page(at);
    const [[, answered]] = await fill.ask([ordered[index]!], read.deployment) as readonly [readonly [number, SnapshotStarts[number] | null]];
    if (answered === null) lost = withLost(lost, ordered[index]!);
    else if (answered.receivers.length > 0) {
      if (!fill.take(answered)) return page(at);
      starts.push(answered);
      receivers += answered.receivers.length;
      if (receivers >= want) return page(null);
    }
    at = { kind: "starts", index: index + 1 };
    stand();
  }
  return page(null);
}
