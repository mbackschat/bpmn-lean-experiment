/**
 * What the population remembers of thrown Signals that did not do what they were sent for, pure: those that one command had
 * no receivers left for (CIB-LIM-0144), and those whose receiver failed. Nobody can refuse such a Signal, because its step
 * committed, its thrower gets no answer, and a receiver that committed nothing or was not reached at all keeps no record. So
 * the ingress remembers the newest ones for whoever asks what it stands with. A broadcast from outside is not among them: its
 * answer tells its caller.
 */
import { canonicalBytes } from "./capacity.js";
import type { JsonValue } from "./port.js";

/** The Signals of one instance that a fan-out stopped before: whose they were and how many receivers the fan-out reached. */
export interface CutSignal {
  /** The started instance whose step threw it, which stays known here when the instance is gone; `null` for a name longer than one takes here. */
  readonly processInstanceId: string | null;
  readonly atMs: number;
  /** By the whole fan-out, so with those that the Signals before this one reached. How many were left out, nobody counted. */
  readonly reached: number;
}

/**
 * Who a Signal was for: an instance, which waits on, by the name it was started under, also where one of its called
 * Processes waits; or a Process, by its key, that was not started; or a Process that may have had to start, since its lost
 * version could not be asked whether the Signal starts it; or an instance that may have waited, since it gave no answer
 * (`population-silent.ts`).
 */
export type FailedReceiver =
  | { readonly kind: "waits" | "mayWait"; readonly processInstanceId: string | null }
  | { readonly kind: "start"; readonly processId: string | null }
  | { readonly kind: "mayStart" };

/** A cause for which Signals failed: the Event of a deployment at which they arrived, and the code its receivers failed with. */
export interface FailedSignal {
  /** `null` only where the instance that failed did not tell it, as one that does not answer; of several lost versions the lowest. */
  readonly deploymentId: number | null;
  /** The catching or the start Event, `null` for a lost version and for an instance that does not answer alone, whose Events nobody knows. */
  readonly elementId: string | null;
  readonly code: string;
  readonly count: number;
  readonly firstMs: number;
  readonly lastMs: number;
  /** The newest receiver, and the instance that threw it that Signal. */
  readonly receiver: FailedReceiver;
  readonly senderId: string | null;
}

/** Each list with its newest last. */
export interface SignalNotices {
  readonly cut: readonly CutSignal[];
  readonly failed: readonly FailedSignal[];
}

export const noNotices: SignalNotices = { cut: [], failed: [] };

/** How many of each kind the ingress remembers at most: enough to show that it happens repeatedly. */
export const noticesKept = 8;

/**
 * The canonical bytes of both lists together at most, which the ingress holds back at rest from the start: a Signal fails or
 * is cut while a fan-out settles, and takes no room that its answer was promised. What it leaves at rest for the largest
 * command has a margin, which `population-capacity.test.ts` guards.
 */
export const noticeBytes = 7_168;

/** What the measure at rest counts instead of the lists held: as many bytes as they take at most. */
export const widestNotices: JsonValue = "x".repeat(noticeBytes - canonicalBytes(""));

/** The canonical bytes of the longest name that is remembered: the default bound's 1,024 bytes, unless JSON escapes some. */
const nameBytes = 1_024 + canonicalBytes("");
const remembered = (name: string): string | null => canonicalBytes(name) > nameBytes ? null : name;

/**
 * `notices` with no more than is kept of each, and within their room: the list with more lines gives its oldest one, and of
 * two equal ones that of the cut Signals, since each line of the other stands for every failure of its cause.
 */
function kept(notices: SignalNotices): SignalNotices {
  let [cut, failed] = [notices.cut.slice(-noticesKept), notices.failed.slice(-noticesKept)];
  while (canonicalBytes({ cut, failed }) > noticeBytes) {
    if (failed.length > cut.length) failed = failed.slice(1);
    else cut = cut.slice(1);
  }
  return { cut, failed };
}

/**
 * `held` with the Signals of the instances `throwers`, the one at which their fan-out stopped first; `rendered` is what the
 * fan-out did, its stop last.
 */
export function withCutSignals(held: SignalNotices, throwers: readonly string[], atMs: number, rendered: JsonValue): SignalNotices {
  const reached = (rendered as readonly { readonly kind: string }[]).filter(({ kind }) => kind === "delivered" || kind === "started").length;
  const cut = throwers.map((thrower): CutSignal => ({ processInstanceId: remembered(thrower), atMs, reached }));
  return kept({ ...held, cut: [...held.cut, ...cut.reverse()] });
}

/** One receiver of the Signal of `senderId` that failed with `code` at `atMs`, or `times` of them that failed alike, `receiver` the last. */
export interface SignalFailure extends Pick<FailedSignal, "deploymentId" | "elementId" | "code"> {
  readonly atMs: number;
  readonly senderId: string;
  readonly receiver: { readonly kind: "waits" | "mayWait"; readonly processInstanceId: string } | { readonly kind: "start"; readonly processId: string } | { readonly kind: "mayStart" };
  readonly times?: number;
}

/**
 * `held` with one failure more, or several of one kind: their cause, counted on, is the newest line. Its last time never
 * falls behind an earlier one, although the clock may: a step can run under another server's, and any clock can be set back.
 */
export function withFailedSignal(held: SignalNotices, { deploymentId, elementId, code, atMs, senderId, receiver, times = 1 }: SignalFailure): SignalNotices {
  const known = held.failed.find((line) => line.deploymentId === deploymentId && line.elementId === elementId && line.code === code);
  return kept({ ...held, failed: [...held.failed.filter((line) => line !== known), {
    deploymentId, elementId, code, count: (known?.count ?? 0) + times, firstMs: known?.firstMs ?? atMs, lastMs: Math.max(atMs, known?.lastMs ?? atMs),
    senderId: remembered(senderId), receiver: rememberedReceiver(receiver),
  }] });
}

function rememberedReceiver(receiver: SignalFailure["receiver"]): FailedReceiver {
  switch (receiver.kind) {
    case "waits":
    case "mayWait": return { kind: receiver.kind, processInstanceId: remembered(receiver.processInstanceId) };
    case "start": return { kind: "start", processId: remembered(receiver.processId) };
    case "mayStart": return receiver;
  }
}
