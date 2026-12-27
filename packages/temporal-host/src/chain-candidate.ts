/**
 * A process chain's capacity check, shared by the Workflow and the memory host: the candidate the kernel's step
 * produced, measured as the host would hand it to Temporal (its encoded state, its publication batches, the Activities
 * and Timers its open waits need, and the Continue-As-New argument that would carry it), before anything is committed,
 * published or started. A candidate over a bound is refused whole (`capacity.ts`). What the chain carries once the
 * candidate commits is composed here alone (`carryAfter`) and comes with the verdict, so a host holds what was judged.
 */
import { CapacityBound, canonicalBytes, capacityCode, chainCapacity, chainRefusal, objectBytes, textWithin } from "./capacity.js";
import { RunKind, Scheduling, type CarriedHolds, type CommandResult, type Halt, type HostConfig } from "./host-contract.js";
import { handlerKeyRefusal } from "./handler-queue.js";
import { planHost } from "./host-machine.js";
import { holdReserveBytes } from "./held-steps.js";
import { answeredInput, carriedInputs, inputLedgerReserveBytes, type RecordedInput } from "./input-ledger.js";
import type { PopulationCarry, PopulationScope } from "./population-contract.js";
import { distinctAddresses } from "./population-registry.js";
import type { HostView, JsonValue, KernelPort, PopulationPort, ReachOutcome } from "./port.js";
import { appendJournal, lastBatchBytes, type PublicationCursor, type PublicationLog } from "./publication.js";

/** What every candidate of one Run shares; `programBytes` is the wire program's, measured once. */
export interface ChainFrame<P, S, I> {
  readonly port: KernelPort<P, S, I>;
  readonly populationPort: Pick<PopulationPort<P, S, never>, "intentsOf" | "instanceIdOf" | "publishedWithinBound" | "capacityFailure">;
  readonly program: P;
  readonly programBytes: number;
  readonly config: HostConfig;
  readonly population: PopulationScope | null;
}

/** The kernel's status name for an instance that has not ended (`Kernel.InstanceStatus.statusName`). */
const running = "running";

/** The bytes every admission counts for a halt beside the `null` it replaces: it comes unjudged and may still have to be carried. */
export const haltReserveBytes = 4_096;

/** How many population deliveries a chain remembers, so a delivery retried across Continue-As-New applies once. */
const deliveryLedgerCapacity = 1_024;

/**
 * What a chain holds beside its state that its commits change, whole: a host keeps it as one value and takes the next one
 * from the verdict. The input ledger is apart, as no candidate is judged by it, and so are the registered addresses,
 * which follow from the view.
 */
export type HeldCarry = Omit<PopulationCarry, "inputs" | "registeredAddresses">;

/** What a chain that was handed `carry` holds. */
export function heldOf({ inputs: _inputs, registeredAddresses: _addresses, ...held }: PopulationCarry): HeldCarry {
  return held;
}

export const noCarry: HeldCarry = { deliveries: [], emits: [], startOutcome: null };

export enum InputOrigin {
  /** A caller or the host itself: the Signals its commit throws are handed to the population ingress. */
  Chain = "chain",
  /** The population's start, which is told its Signals in its answer; the chain keeps that for as long as it lasts. */
  PopulationStart = "populationStart",
  /** The population's delivery `deliveryId`, told likewise; the chain's ledger keeps the answer. */
  Delivery = "delivery",
}
/** An input the population derived. */
export type PopulationOrigin =
  | { readonly kind: InputOrigin.PopulationStart }
  | { readonly kind: InputOrigin.Delivery; readonly deliveryId: string };
export type Origin = { readonly kind: InputOrigin.Chain } | PopulationOrigin;

/** A candidate the host may commit with its view, appended log and carry, or why not; `capacity` marks a host refusal. */
export type Judged<S> =
  | { readonly committed: true; readonly state: S; readonly view: HostView; readonly log: PublicationLog; readonly carry: HeldCarry }
  | { readonly committed: false; readonly rejected: boolean; readonly outcome: string; readonly code: string; readonly capacity: boolean };

/** A capacity refusal: no kernel verdict, so `unsupported`; a caller's Update is refused with it in its validator. */
export function capacityRefusal(bound: CapacityBound): Judged<never> {
  return { committed: false, rejected: false, outcome: "unsupported", code: capacityCode(bound), capacity: true };
}

/** The bytes of the Continue-As-New argument that would carry a state of `stateBytes` with `cursor`, `carry` and holds of `holdBytes`, and no halt. */
export function continuationBytes<P, S, I>(frame: ChainFrame<P, S, I>, stateBytes: number, cursor: PublicationCursor,
  carry: PopulationCarry, holdBytes: number): number {
  return objectBytes({
    kind: canonicalBytes(RunKind.Continue),
    program: frame.programBytes,
    config: canonicalBytes(frame.config),
    population: canonicalBytes(frame.population),
    state: stateBytes,
    cursor: canonicalBytes(cursor),
    holds: holdBytes,
    carry: canonicalBytes(carry),
    halt: canonicalBytes(null),
  });
}

/** `held` once the delivery `deliveryId` was answered with `outcome`, whether that committed or not. */
export function withDelivery(held: HeldCarry, deliveryId: string, outcome: ReachOutcome): HeldCarry {
  return { ...held, deliveries: [...held.deliveries, [deliveryId, outcome] as const].slice(-deliveryLedgerCapacity) };
}

/**
 * The first answer `carry` holds for an input sent again: a population delivery's by its `deliveryId`, a caller's input's
 * by its Update ID, `null` for one it does not hold (`recordedAnswerQuery`).
 */
export function answerIn({ deliveries, inputs }: Pick<PopulationCarry, "deliveries" | "inputs">, id: string): ReachOutcome | CommandResult | null {
  return deliveries.find(([known]) => known === id)?.[1] ?? answeredInput(inputs, id);
}

/** What the population is told of its input that left `state`: the Signals it threw, which its fan-out goes on with. */
export function committedOutcome<P, S, I>(frame: ChainFrame<P, S, I>, state: S): ReachOutcome {
  return { kind: "committed", instanceId: frame.populationPort.instanceIdOf(state), intents: frame.populationPort.intentsOf(frame.program, state) };
}

/** What a chain that held `held` holds once the input `commandId` of `origin` left `state` at `revision`. */
function carryAfter<P, S, I>(frame: ChainFrame<P, S, I>, held: HeldCarry, origin: Origin, commandId: string, state: S, revision: number): HeldCarry {
  switch (origin.kind) {
    case InputOrigin.Chain: {
      const intents = frame.population === null ? [] : frame.populationPort.intentsOf(frame.program, state);
      return intents.length === 0 ? held : { ...held,
        emits: [...held.emits, { revision, commandId, held: { instanceId: frame.populationPort.instanceIdOf(state), intents }, accepted: false }] };
    }
    case InputOrigin.PopulationStart:
      return { ...held, startOutcome: committedOutcome(frame, state) };
    case InputOrigin.Delivery:
      return withDelivery(held, origin.deliveryId, committedOutcome(frame, state));
  }
}

/** The bound that `start` or the program it starts breaks, before the kernel sees either; `null` for none. */
export function startBound<P, S, I>(frame: ChainFrame<P, S, I>, start: JsonValue): CapacityBound | null {
  return frame.programBytes > chainCapacity.programBytes ? CapacityBound.Program
    : !frame.populationPort.publishedWithinBound(frame.program) ? CapacityBound.ElementIdentifier
    : canonicalBytes(start) > chainCapacity.startBytes ? CapacityBound.Start : null;
}

/**
 * The answer of an input of `origin` that breaks a bound before the kernel sees it, `null` for none. The population derived
 * it from a command within the command's own bound, but adds a target or an identity, so it can still be too long.
 */
export function derivedRefusal<P, S, I>(frame: ChainFrame<P, S, I>, origin: PopulationOrigin, input: JsonValue): ReachOutcome | null {
  const bound = origin.kind === InputOrigin.PopulationStart ? startBound(frame, input)
    : canonicalBytes(input) > chainCapacity.stimulusBytes ? CapacityBound.Stimulus : null;
  return bound === null ? null : { kind: "failed", failure: frame.populationPort.capacityFailure(capacityCode(bound)) };
}

/** What admission counts of `carry`: a delivery that committed nothing was never judged, so its answer takes only room that is left. */
function judgedPart(carry: Omit<PopulationCarry, "inputs">): PopulationCarry {
  return { ...carry, deliveries: carry.deliveries.filter(([, outcome]) => outcome.kind === "committed"), inputs: [] };
}

/** What a text that was cut ends with, so that nobody takes the rest for the whole identifier or code. */
const cutMark = "… [cut]";

/** `text`, or as much of it as `bytes` hold inside a JSON string with the mark that it was cut. */
function cutTo(text: string, bytes: number): string {
  return textBytes(text) <= bytes ? text : textWithin(text, bytes - textBytes(cutMark)) + cutMark;
}

/** The bytes `text` takes inside a JSON string. */
function textBytes(text: string): number {
  return canonicalBytes(text) - canonicalBytes("");
}

/**
 * `halt` within `room` bytes, its texts cut where it takes more: a handler wrote its code, and its identifier holds the
 * instance's. Each text has half the room, and what one does not need the other has too.
 */
function haltWithin(halt: Halt, room: number): Halt {
  const texts = room - canonicalBytes({ ...halt, commandId: "", code: "" });
  const commandId = cutTo(halt.commandId, Math.max(Math.floor(texts / 2), texts - textBytes(halt.code)));
  return { ...halt, commandId, code: cutTo(halt.code, texts - textBytes(commandId)) };
}

/**
 * What the next Run is given beside a state of `stateBytes`: everything admission judged, whole; then, each as far as the
 * Continue-As-New argument has room, the halt, the newest answers of deliveries that committed nothing, and the newest
 * inputs. The halt has at least `haltReserveBytes` and the inputs `inputLedgerReserveBytes`. What was judged always fits,
 * so an argument that does not is a defect: it fails the Workflow Task, which keeps the instance.
 */
export function successorCarry<P, S, I>(frame: ChainFrame<P, S, I>, stateBytes: number, cursor: PublicationCursor,
  carry: Omit<PopulationCarry, "inputs">, holds: CarriedHolds, halt: Halt | null, inputs: readonly RecordedInput[]):
  { readonly carry: PopulationCarry; readonly halt: Halt | null } {
  const judged = judgedPart(carry);
  const noHalt = canonicalBytes(null);
  let room = chainCapacity.continuationBytes - (continuationBytes(frame, stateBytes, cursor, judged, canonicalBytes(holds)) - noHalt);
  const carriedHalt = halt === null ? null : haltWithin(halt, Math.max(haltReserveBytes + noHalt, room - inputLedgerReserveBytes));
  room -= canonicalBytes(carriedHalt);
  if (room < 0) throw new TypeError("the chain owes more than a Continue-As-New argument holds");
  const kept = new Set(judged.deliveries);
  for (const entry of [...carry.deliveries].reverse()) {
    if (kept.has(entry)) continue;
    const bytes = canonicalBytes(entry) + 1;
    if (bytes > room - inputLedgerReserveBytes) break;
    room -= bytes;
    kept.add(entry);
  }
  return { carry: { ...judged, deliveries: carry.deliveries.filter((entry) => kept.has(entry)), inputs: carriedInputs(inputs, room) }, halt: carriedHalt };
}

/**
 * The committed `state` of input `commandId` of `origin`, whose host view is `view`, judged against every chain bound by
 * what the chain, which holds `held`, would then carry beside the state. The input ledger is left out: it counts at a
 * constant width, so no input is refused for what the chain remembers (`input-ledger.ts`), and so does the halt that may
 * follow (`haltReserveBytes`). Each work the host does for the state counts as held, since a hold comes unjudged as well
 * (`holdReserveBytes`). Activities and Timers count only under durable scheduling, the only one that starts them.
 * The caller passes the view it took when the step committed (`applyInput`): a view renders the whole input's journal, and
 * taking it again here was a long closure's second largest host cost (`automatic-loop-tail-at-closure-bound`, 2026-11-29).
 */
export function judgeCommitted<P, S, I>(frame: ChainFrame<P, S, I>, log: PublicationLog, held: HeldCarry, origin: Origin,
  commandId: string, state: S, view: HostView): Judged<S> {
  const next = appendJournal(log, commandId, view.journal);
  const carry = carryAfter(frame, held, origin, commandId, state, next.cursor.revision);
  const registeredAddresses = frame.population === null || view.status !== running ? []
    : distinctAddresses(view.addresses ?? []) as unknown as JsonValue;
  const stateBytes = canonicalBytes(frame.port.encodeState(state));
  const plan = frame.config.scheduling === Scheduling.Durable
    // Every effect counts as the Activity it needs, one whose run is due later included.
    ? planHost(view, { timers: new Set(), effects: new Set() }, (wait) => frame.port.scriptOf(frame.program, wait), true, Infinity)
    : null;
  const probe = (globalThis as { readonly holdProbe?: (seen: JsonValue) => void }).holdProbe;
  if (probe !== undefined) {
    // Every state counts as one of durable scheduling, whatever its scenario runs on.
    const would = planHost(view, { timers: new Set(), effects: new Set() }, (wait) => frame.port.scriptOf(frame.program, wait), true, Infinity);
    const requests = [...would.startEffects, ...would.evaluateScripts].map(canonicalBytes);
    const works = requests.length + would.armTimers.length;
    const judged = judgedPart({ ...carry, registeredAddresses });
    const bytes = (holds: number): number => continuationBytes(frame, stateBytes, next.cursor, judged, holds) + inputLedgerReserveBytes + haltReserveBytes;
    // Without the member `holds`: its name, colon and comma too.
    const before = bytes(0) - canonicalBytes("holds") - 2;
    const after = bytes(holdReserveBytes(works));
    const refusal = (continuation: number) => chainRefusal({ stateBytes, batchBytes: lastBatchBytes(log, next), activityRequestBytes: requests,
      unservableHandlers: would.startEffects.filter((request) => handlerKeyRefusal(request) !== null).length, timers: would.armTimers.length, continuationBytes: continuation });
    probe({ commandId, works, before, after, refusedBefore: refusal(before), refusedAfter: refusal(after) });
  }
  const activityRequestBytes = plan === null ? [] : [...plan.startEffects, ...plan.evaluateScripts].map(canonicalBytes);
  const timers = plan?.armTimers.length ?? 0;
  const refused = chainRefusal({
    stateBytes,
    batchBytes: lastBatchBytes(log, next),
    activityRequestBytes,
    unservableHandlers: (plan?.startEffects ?? []).filter((request) => handlerKeyRefusal(request) !== null).length,
    timers,
    continuationBytes: continuationBytes(frame, stateBytes, next.cursor, judgedPart({ ...carry, registeredAddresses }),
      holdReserveBytes(activityRequestBytes.length + timers)) +
      inputLedgerReserveBytes + haltReserveBytes,
  });
  return refused === null ? { committed: true, state, view, log: next, carry } : capacityRefusal(refused);
}
