/**
 * The steps of an instance whose own work the host could not commit: a Timer's or a job's firing, or an effect's result. Such
 * a step alone rests, under a number no other hold of the instance's life has, and its instance goes on; a person permits one
 * more attempt of it by releasing that number (`HoldRelease`). A hold belongs to the attempt that failed, named by the key
 * and the due time of its work (`hostWork`), and ends with it: by a release, or by a commit that leaves no such work.
 *
 * The next Run is handed the holds with the state (`CarriedHolds`). A row names its work by its place among all the work
 * the state's host view asks for, sorted by key, since a key embeds identifiers of any length and the row's bytes are kept
 * free by every admission (`holdReserveBytes`). The view follows from the state alone, so the next Run finds the same places;
 * a digest of the keys fails the Workflow Task if it ever does not, and nothing is lost.
 */
import { nestsTooDeep } from "@bpmn-lean/kernel";

import { canonicalBytes, CapacityBound, capacityCode, chainCapacity, digestOf, utf8Bytes } from "./capacity.js";
import { HoldReason, HoldReceived, type CarriedHolds, type CommandResult, type HeldStep, type HoldRelease, type ReleaseReceipt, type ToldHeldStep } from "./host-contract.js";
import type { Line } from "./effect-slots.js";
import { ArrivalKind, assertNever, awaited, hostWork, type HostWork, type InputArrival, type WorkKind } from "./host-machine.js";
import { canonicalJson, jsonText } from "./canonical-json.js";
import { EffectResultKind, type HostView, type JsonValue, type KernelPort, type ScriptResult, type StepRefusal, type WaitView } from "./port.js";
import { scriptHoldCause } from "./script-ends.js";

/** Why a step is held, and what its attempt had brought. */
export type HoldCause = Pick<HeldStep, "reason" | "received">;

/** A hold with the attempt it belongs to. */
export interface Hold extends HeldStep {
  readonly work: Readonly<{ kind: WorkKind; key: string; dueMs: number | null }>;
}

/** An instance's open holds, and how many it was ever given. */
export interface Holds {
  readonly issued: number;
  readonly open: readonly Hold[];
}

export const noHolds: Holds = { issued: 0, open: [] };

const scriptRequestCode = capacityCode(CapacityBound.ScriptRequest);

/** The kernel's codes for a wait whose correlation key has no value, an empty one or no text, in this order. */
export const keyUnusableCodes = ["correlation-key-unbound", "correlation-key-empty", "correlation-key-type"] as const;

/** Why a step that `refusal` refused is held; `kernels` is the reason where the kernel gave a code without one of its own. */
function refusedReason({ capacity, code }: Pick<StepRefusal, "capacity" | "code">, kernels: HoldReason): HoldReason {
  if (capacity) return code === scriptRequestCode ? HoldReason.TooMuchForScript : HoldReason.LimitReached;
  return keyUnusableCodes.some((unusable) => unusable === code) ? HoldReason.KeyUnusable : kernels;
}

/** The host's code of the way a Script ended without a result, `null` where `result` has none. */
function scriptEnd(result: ScriptResult): string | null {
  if (result.kind === EffectResultKind.Unsupported) return result.code;
  return "scriptFailure" in result ? result.scriptFailure : null;
}

/**
 * The cause that `arrival` leaves when it does not commit: a bound of the chain refused it (`refusal.capacity`), or the kernel did. A
 * Script's (`ofScript`) is the way it ended, if it gave no result; a handler may write the same code and means nothing by it.
 */
export function arrivalCause(arrival: InputArrival, refusal: Pick<StepRefusal, "capacity" | "code">, ofScript: boolean): HoldCause {
  switch (arrival.kind) {
    case ArrivalKind.Timer:
      return { reason: refusedReason(refusal, HoldReason.StepFailed), received: HoldReceived.None };
    case ArrivalKind.Effect: {
      const code = ofScript && !refusal.capacity ? scriptEnd(arrival.result) : null;
      const ended = code === null ? null : scriptHoldCause(code);
      return ended ?? { reason: refusedReason(refusal, HoldReason.AnswerRefused),
        received: arrival.result.kind === EffectResultKind.TechnicalFailure ? HoldReceived.Failure : HoldReceived.Answer };
    }
  }
  return assertNever(arrival);
}

/**
 * The effect result that `answer` is, a Script's if `ofScript`, or why its step is held. The Activity checked what a handler or a Script returned, but
 * whoever reaches the server may complete an Activity with anything, so the host asks again before the kernel reads it. The
 * size comes first, so that nothing beyond the bound is read; bytes are never written as JSON, which has no form for them.
 */
export function usableAnswer<P, S, I>(port: KernelPort<P, S, I>, answer: unknown, ofScript: boolean): { readonly result: ScriptResult } | { readonly cause: HoldCause } {
  const text = ArrayBuffer.isView(answer) ? null : jsonText(answer);
  if (text !== null && utf8Bytes(text) > chainCapacity.effectResultBytes) {
    return { cause: { reason: HoldReason.AnswerTooLarge, received: HoldReceived.Answer } };
  }
  const read = text === null ? null : port.readEffectResult(answer, ofScript);
  return read !== null && "result" in read ? read : { cause: { reason: HoldReason.AnswerUnreadable, received: HoldReceived.Answer } };
}

/** `holds` with one more for the attempt that `work` names. */
export function withHold(holds: Holds, { id }: Pick<WaitView, "id">, { kind, key, dueMs }: HostWork, cause: HoldCause, atMs: number): Holds {
  const number = holds.issued + 1;
  return { issued: number, open: [...holds.open, { number, atMs, ...cause, occurrence: id, work: { kind, key, dueMs } }] };
}

export function withoutHold(holds: Holds, number: number): Holds {
  return { ...holds, open: holds.open.filter((hold) => hold.number !== number) };
}

/** Whether `wait` asks the host for the very attempt `hold` belongs to. */
function asksFor(hold: Hold, wait: WaitView): boolean {
  const work = hostWork(wait);
  return work !== null && work.key === hold.work.key && work.dueMs === hold.work.dueMs;
}

/** The holds whose attempt `view` still asks for. */
export function stillHeld(holds: Holds, view: HostView): Holds {
  const open = holds.open.filter((hold) => view.openWaits.some((wait) => asksFor(hold, wait)));
  return open.length === holds.open.length ? holds : { ...holds, open };
}

/** The refusal of a caller's input that would leave a held step open and change its attempt, which its release names (`changesHeld`). */
export const heldStepChanged = { committed: false, rejected: true, outcome: "rejected", code: "held-step-changed", capacity: false } as const;

/** Whether `view` leaves the occurrence of a hold open and asks for another attempt of it, another time or another way to end it. */
export function changesHeld(holds: Holds, view: HostView): boolean {
  return holds.open.some((hold) => view.openWaits.some((wait) => sameOccurrence(hold.occurrence, wait.id) && !asksFor(hold, wait)));
}

export function sameOccurrence(one: HeldStep["occurrence"], other: HeldStep["occurrence"]): boolean {
  return canonicalJson(one as unknown as JsonValue) === canonicalJson(other as unknown as JsonValue);
}

/** The refusal of a release that is none (`readsAsRelease`). */
export const malformedRelease = "malformed-release";

/** Whether what arrived as a release has a release's members and no more levels than `canonicalJson` can follow, so that judging it can only find a hold or none. */
export function readsAsRelease(release: Readonly<Record<keyof HoldRelease, unknown>> | null): boolean {
  return typeof release === "object" && release !== null && typeof release.life === "string" && Number.isSafeInteger(release.number) &&
    typeof release.commandId === "string" && typeof release.occurrence === "object" && release.occurrence !== null &&
    !nestsTooDeep(release);
}

/** The receipt of the release `commandId`, which used its permission before, as `first` says that its chain remembers (`input-ledger.ts`). */
export function rememberedReceipt({ revision }: CommandResult, commandId: string): ReleaseReceipt {
  if (revision === null) throw new TypeError(`the release ${commandId} is remembered without a revision`);
  return { kind: "released", commandId, revision };
}

/** The open work of `view` that `release` permits one more attempt of, `null` when no such hold stands in the instance's life `life`. */
export function releasedWork(holds: Holds, view: HostView, life: string, release: HoldRelease): { readonly work: HostWork; readonly wait: WaitView } | null {
  const hold = holds.open.find(({ number }) => number === release.number);
  const wait = hold === undefined ? null : awaited(view, hold.work);
  const work = wait === null ? null : hostWork(wait);
  return wait === null || work === null || release.life !== life || !sameOccurrence(wait.id, release.occurrence) ? null : { work, wait };
}

/** The holds as a caller sees them, whose attempts `view` asks for; `isScript` tells the waits of Scripts. */
export function heldSteps(holds: Holds, view: HostView, isScript: (wait: WaitView) => boolean): readonly ToldHeldStep[] {
  return holds.open.map(({ work, ...step }) => {
    const wait = awaited(view, work);
    return wait !== null && isScript(wait) ? { ...step, script: true } : step;
  });
}

/** The waits of `view` that ask the host for work, by the keys of it in order. */
function workedWaits(view: HostView): readonly (readonly [work: HostWork, wait: WaitView])[] {
  return view.openWaits.flatMap((wait) => {
    const work = hostWork(wait);
    return work === null ? [] : [[work, wait] as const];
  }).sort(([{ key: one }], [{ key: other }]) => one < other ? -1 : one > other ? 1 : 0);
}

const keysDigest = (worked: ReturnType<typeof workedWaits>): string => digestOf(JSON.stringify(worked.map(([{ key }]) => key)));

/** `holds`, whose attempts `view` asks for, and `line`, as the next Run is handed them. */
export function carriedHolds(holds: Holds, line: Line, view: HostView): CarriedHolds {
  const worked = workedWaits(view);
  return { issued: holds.issued, keys: keysDigest(worked), open: holds.open.map((hold) => {
    const place = worked.findIndex(([{ key }]) => key === hold.work.key);
    if (place < 0) throw new TypeError(`the held step ${String(hold.number)} has no open work`);
    return [place, hold.number, hold.atMs, hold.reason, hold.received] as const;
  }), line: worked.flatMap(([{ key }], place) => {
    const standing = line.get(key);
    return standing === undefined ? [] : [[place, standing.atMs, standing.back?.sinceMs ?? null, standing.back?.handlerErrors ?? null] as const];
  }) };
}

/** The holds a Run was handed with the state whose host view is `view`. */
export function openedHolds({ issued, keys, open }: Omit<CarriedHolds, "line">, view: HostView): Holds {
  const worked = workedWaits(view);
  if (keysDigest(worked) !== keys) throw new TypeError("the held steps were handed over with another state");
  return { issued, open: open.map(([place, number, atMs, reason, received]) => {
    const entry = worked[place];
    if (entry === undefined) throw new TypeError(`the held step ${String(number)} names no open work`);
    const [{ kind, key, dueMs }, { id }] = entry;
    return { number, atMs, reason, received, occurrence: id, work: { kind, key, dueMs } };
  }) };
}

/** The line as the Run before left it, from holds that `openedHolds` took with the same `view`. */
export function openedLine({ line }: CarriedHolds, view: HostView): Line {
  const worked = workedWaits(view);
  return new Map(line.map(([place, atMs, sinceMs, handlerErrors]) => {
    const entry = worked[place];
    if (entry === undefined) throw new TypeError("an effect in the line names no open work");
    return [entry[0].key, { atMs, back: sinceMs === null && handlerErrors === null ? null : { sinceMs, handlerErrors } }];
  }));
}

const widest = <T extends string>(names: Readonly<Record<string, T>>): T =>
  Object.values(names).reduce((longest, name) => canonicalBytes(name) > canonicalBytes(longest) ? name : longest);
/** The latest instant a Date holds. */
const latestMs = 8_640_000_000_000_000;
const widestFrame = canonicalBytes({ issued: Number.MAX_SAFE_INTEGER, keys: "00000000", open: [], line: [] } satisfies CarriedHolds);
// No state asks for as much work as it has bytes.
const widestRow = canonicalBytes([chainCapacity.stateBytes, Number.MAX_SAFE_INTEGER, latestMs,
  widest(HoldReason), widest(HoldReceived)] satisfies CarriedHolds["open"][number]) + 1;

/**
 * The bytes the carried holds take at most when each of `works`, the work a state asks its host for, is held. One that waits
 * for a slot is not held, and its row is the shorter.
 */
export function holdReserveBytes(works: number): number {
  return widestFrame + works * widestRow;
}
