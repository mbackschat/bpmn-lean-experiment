/**
 * Which instance the ingress waits for, as its pending Activity tells whoever describes the ingress
 * ([population ingress](../../../docs/kernel/ARCHITECTURE-SPEC.md#population-ingress)): a look leaves in its heartbeats who did
 * not answer yet, for its next attempt (`population-attempt.ts`), as does the question which Signals an instance threw, and the
 * server shows them. So asking for the name takes no Worker and leaves no Event, and the ingress carries nothing for it.
 */
import { isCount, isRecord } from "./population-attempt.js";
import type { PopulationActivities } from "./population-contract.js";
import { silenceGapMs } from "./population-silent.js";
import { isSnapshotPlace, unansweredIn } from "./population-snapshot.js";

/** One chain that did not answer what is asked, and how many more the Activity that asks knows of. */
export interface SilentChains {
  readonly workflowId: string;
  readonly others: number;
}

/** The chains a place names, and when the last attempt that asked them was scheduled. */
type Unanswered = Readonly<{ workflowIds: readonly string[]; seenMs: number }>;

const inSnapshot = (left: unknown): Unanswered | null => isSnapshotPlace(left) ? unansweredIn(left) : null;

/** The silence of a command's look (`ScanPlace`), or the one that its present attempt has not come to confirm yet, from the second attempt in a row on: the first may have waited for a Worker. */
function inScan(left: Readonly<Record<string, unknown>>): Unanswered | null {
  const silence = left["silence"] ?? left["before"];
  return isRecord(silence) && isCount(silence["sinceMs"]) && typeof silence["workflowId"] === "string" && isCount(silence["seenMs"]) ? { workflowIds: [silence["workflowId"]], seenMs: silence["seenMs"] } : null;
}

/** The instance that did not say which Signals it threw, once its history did not either. */
const inHandOff = (left: Readonly<Record<string, unknown>>): Unanswered | null =>
  typeof left["workflowId"] === "string" && isCount(left["seenMs"]) ? { workflowIds: [left["workflowId"]], seenMs: left["seenMs"] } : null;

/** The Activities that ask instances whether they wait for something, or what they threw, by what their places tell. */
const asking = {
  askReceivers: inScan,
  readSnapshot: inSnapshot,
  findFirstReceiver: (left) => inSnapshot(left["page"]),
  readPopulationIntents: inHandOff,
} satisfies Partial<Record<keyof PopulationActivities, (left: Readonly<Record<string, unknown>>) => Unanswered | null>>;

export const asksInstances = (activity: string | null | undefined): activity is keyof typeof asking => activity != null && Object.hasOwn(asking, activity);

/**
 * Who did not answer the Activity `activity` that left `left`, `null` for nobody, for a place of another version of the Worker, and
 * where nobody asked for so long before `nowMs` that it says nothing of the instance.
 */
export function silentIn(activity: keyof typeof asking, left: unknown, nowMs: number): SilentChains | null {
  const found = isRecord(left) ? asking[activity](left) : null;
  const [workflowId, ...others] = found?.workflowIds ?? [];
  return found === null || workflowId === undefined || nowMs - found.seenMs > silenceGapMs ? null : { workflowId, others: others.length };
}
