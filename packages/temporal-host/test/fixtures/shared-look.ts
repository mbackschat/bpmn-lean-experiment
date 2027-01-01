/**
 * A look for the receivers of several Messages at once, for a measurement (`measure/one-look.temporal-test.ts`): the
 * Activities of the population, of which the one that looks asks each instance for the Messages in the line too and keeps the
 * answers in this process. The ingress is the engine's own and knows nothing of it: it still orders a look for each Message,
 * which is answered from what was kept where the rules allow it.
 *
 * What was kept is used only for a Message that was sent before the look began, while it is not older than the look took,
 * and where exactly one instance was found. Each instance that took a delivery or registered since is asked again, and the one
 * found is always asked once more. Anything else makes the Message look for itself, and that look takes the line along.
 */
import type { PopulationActivities, ScanRequest } from "../../src/population-contract.ts";
import type { ScanPage } from "../../src/population-scan.ts";
import type { JsonValue } from "../../src/port.ts";
import type { Listed } from "./shared-look-port.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../../dist/${module}.js`, import.meta.url).href);
const { packMessageScan } = await load("population-scan") as typeof import("../../src/population-scan.ts");
const { keyedLookup } = await load("population-address") as typeof import("../../src/population-address.ts");
const { canonicalJson } = await load("canonical-json") as typeof import("../../src/canonical-json.ts");
const { expandStrings } = await load("wire-codec") as typeof import("../../src/wire-codec.ts");

type Publication = { readonly [member: string]: JsonValue };
type MessageAction = Extract<ScanRequest["action"], { readonly kind: "scanMessage" }>;
type Packed = ReturnType<typeof packMessageScan>;
type Receiver = readonly [target: JsonValue, channel: JsonValue];
interface Found {
  readonly workflowId: string;
  readonly receiver: Receiver;
}

/** How an answer came about, for the readings. */
export const Way = { Look: "look", Kept: "kept" } as const;

interface Look {
  readonly leader: string;
  readonly ids: readonly string[];
  readonly question: Listed;
  readonly beganMs: number;
  readonly found: Found[][];
}

interface Kept {
  readonly beganMs: number;
  readonly endedMs: number;
  readonly found: readonly Found[];
}

/** What the looking Activity needs of the one that runs it. */
export interface Reach {
  /** Whether this attempt goes on where an earlier one of the same Activity stopped. */
  readonly again: () => boolean;
  /** What one instance says to one Message, `null` when it is gone or closed. */
  readonly ask: (workflowId: string, publication: JsonValue) => Promise<Packed | null>;
  readonly now: () => number;
}

const askedTogether = 16;
const withoutCriteria = ({ criteria: _criteria, commandId: _commandId, ...rest }: Publication): Publication => rest;
const receiversOf = (packed: Packed, workflowId: string): readonly Receiver[] => {
  if (packed.kind === "refused") throw new Error(`${workflowId} refused a Message of the trial: ${JSON.stringify(packed.refusal)}`);
  return expandStrings(packed.receivers.packed) as unknown as readonly Receiver[];
};
const pageOf = (found: readonly Found[]): ScanPage["answer"] => ({ kind: "messageScan", chains: [...new Set(found.map(({ workflowId }) => workflowId))].map((workflowId) =>
  ({ workflowId, scan: packMessageScan({ kind: "receivers", receivers: found.filter((one) => one.workflowId === workflowId).map(({ receiver }) => receiver) }) })) });

export class SharedLook {
  /** The Messages one look takes at most, its own included; 0 looks as the engine does. */
  atMost = 0;
  /** The Messages sent and not yet looked for, in the order they were sent. */
  readonly line = new Map<string, Readonly<{ publication: Publication; sentMs: number }>>();
  /** How each look asked of this process was answered, and why one that had been prepared was not used. */
  readonly ways: { readonly commandId: string; readonly way: (typeof Way)[keyof typeof Way]; readonly messages: number; readonly because?: string }[] = [];
  /** The bytes of the newest question. */
  questionBytes = 0;
  #look: Look | null = null;
  readonly #kept = new Map<string, Kept>();
  /** When an instance last took a delivery or registered, and what it is registered for since. */
  readonly #touched = new Map<string, Readonly<{ atMs: number; channels: readonly string[] | null }>>();

  /** The engine's `activities`, those changed that this needs. */
  around<A extends Pick<PopulationActivities, "askReceivers" | "deliverInOrder" | "registerAtShard">>(activities: A, reach: Reach): A {
    return {
      ...activities,
      askReceivers: async (request: ScanRequest) => {
        const { action } = request;
        if (action.kind !== "scanMessage" || this.atMost === 0) return activities.askReceivers(request);
        const publication = action.publication as Publication;
        const commandId = publication["commandId"] as string;
        if (request.from === null && !(reach.again() && this.#look?.leader === commandId)) {
          const kept = await this.#fromKept(commandId, action, reach);
          this.line.delete(commandId);
          if (typeof kept !== "string") return { answer: pageOf(kept), next: null };
          this.#begin(commandId, publication, reach.now(), kept);
        }
        const look = this.#look;
        if (look?.leader !== commandId) throw new Error("another look began before this one was over");
        const page = await activities.askReceivers({ ...request, action: { ...action, publication: look.question } });
        if (!("answer" in page) || page.answer.kind !== "messageScan") return page;
        const own: Found[] = [];
        for (const { workflowId, scan } of page.answer.chains) {
          for (const [placed, channel] of receiversOf(scan, workflowId)) {
            const [place, target] = placed as unknown as readonly [number, JsonValue];
            const one: Found = { workflowId, receiver: [target, channel] };
            if (place === 0) own.push(one);
            else look.found[place]!.push(one);
          }
        }
        if (page.next === null) {
          const endedMs = reach.now();
          for (const [place, id] of look.ids.entries()) if (place > 0) this.#kept.set(id, { beganMs: look.beganMs, endedMs, found: look.found[place]! });
          this.#look = null;
        }
        return { ...page, answer: pageOf(own) };
      },
      deliverInOrder: async (request: Parameters<A["deliverInOrder"]>[0]) => {
        this.#touched.set(request.workflowId, { atMs: reach.now(), channels: null });
        return activities.deliverInOrder(request);
      },
      registerAtShard: async (request: Parameters<A["registerAtShard"]>[0]) => {
        const { workflowId, addresses } = request.registration;
        const done = await activities.registerAtShard(request);
        this.#touched.set(workflowId, { atMs: reach.now(), channels: addresses.flatMap(({ message }) => message === undefined ? [] : [message.channel]) });
        return done;
      },
    };
  }

  #begin(commandId: string, publication: Publication, beganMs: number, because: string): void {
    const same = canonicalJson(withoutCriteria(publication));
    const others = [...this.line].filter(([, { publication: other, sentMs }]) => sentMs < beganMs && canonicalJson(withoutCriteria(other)) === same).slice(0, this.atMost - 1);
    const question: Listed = { of: { ...publication, criteria: [], payload: null, variables: [] },
      criteria: [publication["criteria"]!, ...others.map(([, { publication: other }]) => other["criteria"]!)] };
    this.questionBytes = JSON.stringify(question).length;
    this.#look = { leader: commandId, ids: [commandId, ...others.map(([id]) => id)], question, beganMs, found: [[], ...others.map(() => [])] };
    this.ways.push({ commandId, way: Way.Look, messages: 1 + others.length, because });
  }

  /** The one receiver that an earlier look found for the Message, or why it has to look for itself. */
  async #fromKept(commandId: string, action: MessageAction, { ask, now }: Reach): Promise<readonly Found[] | string> {
    const kept = this.#kept.get(commandId);
    if (kept === undefined) return "no look took it along";
    this.#kept.delete(commandId);
    const { beganMs, endedMs, found } = kept;
    if (now() - endedMs > endedMs - beganMs) return "too old";
    const lookup = keyedLookup(action.lookup);
    if (lookup.kind !== "message" || lookup.channel === null) return "no channel";
    const { channel } = lookup;
    const asked = new Set(found.map(({ workflowId }) => workflowId));
    for (const [workflowId, { atMs, channels }] of this.#touched) {
      if (atMs < beganMs) continue;
      if (channels === null || channels.includes(channel)) asked.add(workflowId);
      // Its registration says that it waits for this Message no more, and the ingress holds that before it goes on.
      else asked.delete(workflowId);
    }
    const ids = [...asked];
    const still: Found[] = [];
    for (let start = 0; start < ids.length; start += askedTogether) {
      const answers = await Promise.all(ids.slice(start, start + askedTogether).map(async (workflowId) => [workflowId, await ask(workflowId, action.publication)] as const));
      for (const [workflowId, answer] of answers) {
        if (answer !== null) still.push(...receiversOf(answer, workflowId).map((receiver) => ({ workflowId, receiver })));
      }
    }
    if (still.length !== 1) return still.length === 0 ? "nobody" : "several";
    this.ways.push({ commandId, way: Way.Kept, messages: 1 });
    return still;
  }
}
