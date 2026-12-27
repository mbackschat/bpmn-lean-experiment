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
 */
import { compareStrings } from "@bpmn-lean/kernel";

import { canonicalBytes } from "./capacity.js";
import { answeredFirst, areRecords, askedTogether, isCount, isRecord, unhurried, type Attempt } from "./population-attempt.js";
import { withLost, type AskedDeployments } from "./population-lost.js";
import type { IdentityAfter, IdentityEntry } from "./population-registry.js";
import { PageFill, type PackedChainSignals, type PackedScanAnswer } from "./population-scan.js";

/** Where a snapshot's next page starts: past the chain `workflowId` of `instanceId` in `shard`, or at the `index`th start. */
export type SnapshotCursor =
  | { readonly kind: "chains"; readonly instanceId: string; readonly shard: number; readonly workflowId: string }
  | { readonly kind: "starts"; readonly index: number };

export type SnapshotStarts = Extract<PackedScanAnswer, { readonly kind: "signalScan" }>["starts"];

export interface SnapshotPage {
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
}

/** The chains a shard's lookup answers at a time, and the shards asked and the chains whose answers one step reads together. */
export const snapshotLookahead = askedTogether;

/**
 * The most canonical bytes of chains the merge holds, which an attempt leaves beside the page's own entries: together with
 * `scanPageBytes` they stay below the 2 MB Temporal takes in a heartbeat. 256 chains of digest Workflow IDs and
 * identities of 1,024 bytes fit twice.
 */
const mergeBytes = 524_288;

/** A chain the merge holds, of `shard`. */
interface Merged {
  readonly shard: number;
  readonly entry: IdentityEntry;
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
}

const unmerged: Merge = { shards: 0, open: [], least: [], cut: false };

/** Where an attempt of a page stood: the chains and starts it gathered, and the position after them. */
export interface SnapshotPlace {
  readonly at: SnapshotCursor | null;
  readonly asked: number;
  readonly answer: SnapshotPage["answer"];
  readonly merge: Merge;
}

/** Whether `left` has the shape of such a place, which one that another version of the Worker left may lack. Its content is trusted, as the Event History is. */
export function isSnapshotPlace(left: unknown): left is SnapshotPlace {
  if (!isRecord(left) || !isCount(left["asked"])) return false;
  const { at, answer, merge } = left;
  return (at === null || (isRecord(at) && (at["kind"] === "chains" ? isCount(at["shard"]) : at["kind"] === "starts" && isCount(at["index"])))) &&
    isRecord(answer) && answer["kind"] === "signalScan" && areRecords(answer["chains"]) && areRecords(answer["starts"]) &&
    isRecord(merge) && isCount(merge["shards"]) && Array.isArray(merge["open"]) && merge["open"].every(isCount) && areRecords(merge["least"]) &&
    typeof merge["cut"] === "boolean";
}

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

/**
 * The page of the snapshot from `from` on, in the kernel's order, holding the chains and then the starts of `deployments`
 * (ascending, as `linearizeReceivers` orders them) until it holds `want` receivers, or its page is full or asked its
 * count of Workflows; `next` is `null` once it holds them or nothing is left. However many
 * attempts it took, it is the page one attempt would have read, as far as the registrations and the answers stayed the same
 * meanwhile: a later attempt looks up anew what follows its place, as a further page does.
 */
export async function snapshotPage(read: SnapshotReaders, deployments: readonly number[], from: SnapshotCursor | null,
  want: number, { left, leave }: Attempt<SnapshotPlace> = unhurried()): Promise<SnapshotPage> {
  const [chains, starts] = [[...left?.answer.chains ?? []], [...left?.answer.starts ?? []]];
  const fill = new PageFill(left === null ? null : { asked: left.asked, chains, starts });
  let at = left === null ? from : left.at;
  let merge = left?.merge ?? unmerged;
  let lost: AskedDeployments = left?.answer.lost === undefined ? {} : { lost: left.answer.lost };
  let receivers = chains.reduce((total, chain) => total + chain.receivers.count, 0) + starts.reduce((total, start) => total + start.receivers.length, 0);
  const answer = (): SnapshotPage["answer"] => ({ kind: "signalScan", chains: [...chains], starts: [...starts], ...lost });
  const page = (next: SnapshotCursor | null): SnapshotPage => ({ answer: answer(), next });
  const stand = (): void => { leave({ at, asked: fill.asked, answer: answer(), merge }); };
  while (at?.kind !== "starts") {
    if (fill.spent) return page(at);
    if (merge.shards < read.shards || merge.open.length > 0) {
      merge = await mergedOn(read, at, merge, fill.left);
      stand();
      continue;
    }
    if (merge.least.length === 0) {
      // What follows a cut is merged anew from the last chain on.
      if (merge.cut) merge = unmerged;
      else at = { kind: "starts", index: 0 };
      continue;
    }
    const batch = await fill.ask(merge.least, ({ entry: [workflowId] }) => read.chain(workflowId));
    for (const [{ shard, entry: [workflowId, instanceId] }, chain] of batch) {
      if (chain !== null) {
        if (!fill.take(chain)) return page(at);
        chains.push(chain);
        receivers += chain.receivers.count;
      }
      at = { kind: "chains", instanceId, shard, workflowId };
      if (receivers >= want) return page(null);
    }
    merge = { ...merge, least: merge.least.slice(batch.length) };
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
