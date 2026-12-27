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

/** The chains a shard's lookup answers at a time, and the chains whose answers one step reads together. */
export const snapshotLookahead = 16;

/** The position of `shard`'s entries past the merged read's `from`: equal identities follow by shard, then Workflow ID. */
function shardAfter(from: Extract<SnapshotCursor, { kind: "chains" }> | null, shard: number): IdentityAfter | null {
  if (from === null) return null;
  if (shard < from.shard) return { instanceId: from.instanceId, ties: { kind: "all" } };
  if (shard > from.shard) return { instanceId: from.instanceId, ties: { kind: "none" } };
  return { instanceId: from.instanceId, ties: { kind: "through", workflowId: from.workflowId } };
}

interface Head {
  readonly shard: number;
  entries: IdentityEntry[];
  more: boolean;
}

/** The shard whose next chain comes first in the merged order; `undefined` once every shard is read. */
function first(heads: readonly Head[]): Head | undefined {
  let least: Head | undefined;
  for (const head of heads) {
    const entry = head.entries[0];
    if (entry === undefined) continue;
    const held = least?.entries[0];
    if (least === undefined || held === undefined || compareStrings(entry[1], held[1]) < 0) least = head;
  }
  return least;
}

/**
 * The next `count` chains in the merged order, each with its shard, refilling a shard's lookahead once it is used up.
 * Heads are scanned in shard order and a later shard replaces the least only on a lesser identity, so equal identities
 * come by shard, and within a shard by Workflow ID.
 */
async function nextChains(read: SnapshotReaders, heads: readonly Head[], count: number): Promise<readonly (readonly [Head["shard"], IdentityEntry])[]> {
  const taken: (readonly [number, IdentityEntry])[] = [];
  while (taken.length < count) {
    const head = first(heads);
    const entry = head?.entries.shift();
    if (head === undefined || entry === undefined) break;
    taken.push([head.shard, entry]);
    if (head.entries.length === 0 && head.more) {
      const page = await read.lookup(head.shard, { instanceId: entry[1], ties: { kind: "through", workflowId: entry[0] } }, snapshotLookahead);
      head.entries = [...page.chains];
      head.more = page.more;
    }
  }
  return taken;
}

/**
 * The page of the snapshot from `from` on, in the kernel's order, holding the chains and then the starts of `deployments`
 * (ascending, as `linearizeReceivers` orders them) until it holds `want` receivers, or its page is full or asked its
 * count of Workflows; `next` is `null` once it holds them or nothing is left.
 */
export async function snapshotPage(read: SnapshotReaders, deployments: readonly number[], from: SnapshotCursor | null,
  want: number): Promise<SnapshotPage> {
  const fill = new PageFill();
  const chains: PackedChainSignals[] = [];
  const starts: SnapshotStarts[number][] = [];
  let receivers = 0;
  let lost: AskedDeployments = {};
  const page = (next: SnapshotCursor | null): SnapshotPage => ({ answer: { kind: "signalScan", chains, starts, ...lost }, next });
  if (from === null || from.kind === "chains") {
    const heads: Head[] = await Promise.all(Array.from({ length: read.shards }, async (_, shard) => {
      const found = await read.lookup(shard, shardAfter(from, shard), snapshotLookahead);
      return { shard, entries: [...found.chains], more: found.more };
    }));
    let position: SnapshotCursor | null = from;
    for (;;) {
      if (fill.spent) return page(position);
      const batch = fill.ask(await nextChains(read, heads, snapshotLookahead));
      if (batch.length === 0) break;
      const answers = await Promise.all(batch.map(([, [workflowId]]) => read.chain(workflowId)));
      for (const [index, answer] of answers.entries()) {
        const [shard, [workflowId, instanceId]] = batch[index]!;
        if (answer !== null) {
          if (!fill.take(answer)) return page(position);
          chains.push(answer);
          receivers += answer.receivers.count;
        }
        position = { kind: "chains", instanceId, shard, workflowId };
        if (receivers >= want) return page(null);
      }
    }
  }
  const ordered = [...deployments].sort((left, right) => left - right);
  for (let index = from?.kind === "starts" ? from.index : 0; index < ordered.length; index += 1) {
    if (fill.spent) return page({ kind: "starts", index });
    const [deploymentId] = fill.ask([ordered[index]!]);
    const answered = await read.deployment(deploymentId!);
    if (answered === null) {
      lost = withLost(lost, ordered[index]!);
      continue;
    }
    if (answered.receivers.length === 0) continue;
    if (!fill.take(answered)) return page({ kind: "starts", index });
    starts.push(answered);
    receivers += answered.receivers.length;
    if (receivers >= want) return page(null);
  }
  return page(null);
}
