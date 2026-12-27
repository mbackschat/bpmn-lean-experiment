/**
 * A process chain's capacity check, shared by the Workflow and the memory host: the candidate the kernel's step
 * produced, measured as the host would hand it to Temporal (its encoded state, its publication batches, the Activities
 * and Timers its open waits need, and the Continue-As-New argument that would carry it), before anything is committed,
 * published or started. A candidate over a bound is refused whole (`capacity.ts`).
 */
import { CapacityBound, canonicalBytes, capacityCode, chainCapacity, chainRefusal, objectBytes, textWithin } from "./capacity.js";
import { RunKind, Scheduling, type Halt, type HostConfig } from "./host-contract.js";
import { planHost } from "./host-machine.js";
import { carriedInputs, inputLedgerReserveBytes, type RecordedInput } from "./input-ledger.js";
import type { PopulationCarry, PopulationScope } from "./population-contract.js";
import type { HostView, KernelPort } from "./port.js";
import { appendJournal, lastBatchBytes, type PublicationCursor, type PublicationLog } from "./publication.js";

/** What every candidate of one Run shares; `programBytes` is the wire program's, measured once. */
export interface ChainFrame<P, S, I> {
  readonly port: KernelPort<P, S, I>;
  readonly program: P;
  readonly programBytes: number;
  readonly config: HostConfig;
  readonly population: PopulationScope | null;
}

/** The bytes every admission counts for a halt, which comes unjudged and may still have to be carried. */
export const haltReserveBytes = 4_096;

/** A candidate the host may commit with its view and appended log, or why not; `capacity` marks a host refusal. */
export type Judged<S> =
  | { readonly committed: true; readonly state: S; readonly view: HostView; readonly log: PublicationLog }
  | { readonly committed: false; readonly rejected: boolean; readonly outcome: string; readonly code: string; readonly capacity: boolean };

/** A capacity refusal: no kernel verdict, so `unsupported`; a caller's Update is refused with it in its validator. */
export function capacityRefusal(bound: CapacityBound): Judged<never> {
  return { committed: false, rejected: false, outcome: "unsupported", code: capacityCode(bound), capacity: true };
}

/** The bytes of the Continue-As-New argument that would carry a state of `stateBytes` with `cursor` and `carry`, and no halt. */
export function continuationBytes<P, S, I>(frame: ChainFrame<P, S, I>, stateBytes: number, cursor: PublicationCursor,
  carry: PopulationCarry): number {
  return objectBytes({
    kind: canonicalBytes(RunKind.Continue),
    program: frame.programBytes,
    config: canonicalBytes(frame.config),
    population: canonicalBytes(frame.population),
    state: stateBytes,
    cursor: canonicalBytes(cursor),
    carry: canonicalBytes(carry),
    halt: canonicalBytes(null),
  });
}

/** What admission counts of `carry`: a delivery that committed nothing was never judged, so its answer takes only room that is left. */
function judgedPart(carry: Omit<PopulationCarry, "inputs">): PopulationCarry {
  return { ...carry, deliveries: carry.deliveries.filter(([, outcome]) => outcome.kind === "committed"), inputs: [] };
}

/** `halt` within `room` bytes, its texts cut where it takes more: a handler wrote its code, and its identifier holds the instance's. */
function haltWithin(halt: Halt, room: number): Halt {
  if (canonicalBytes(halt) <= room) return halt;
  const texts = room - canonicalBytes({ ...halt, commandId: "", code: "" });
  const commandId = textWithin(halt.commandId, Math.floor(texts / 2));
  return { ...halt, commandId, code: textWithin(halt.code, texts - (canonicalBytes(commandId) - 2)) };
}

/**
 * What the next Run is given beside a state of `stateBytes`: everything admission judged, whole; then, each as far as the
 * Continue-As-New argument has room, the halt, the newest answers of deliveries that committed nothing, and the newest
 * inputs. The halt has at least `haltReserveBytes` and the inputs `inputLedgerReserveBytes`. What was judged always fits,
 * so an argument that does not is a defect: it fails the Workflow Task, which keeps the instance.
 */
export function successorCarry<P, S, I>(frame: ChainFrame<P, S, I>, stateBytes: number, cursor: PublicationCursor,
  carry: Omit<PopulationCarry, "inputs">, halt: Halt | null, inputs: readonly RecordedInput[]):
  { readonly carry: PopulationCarry; readonly halt: Halt | null } {
  const judged = judgedPart(carry);
  let room = chainCapacity.continuationBytes - continuationBytes(frame, stateBytes, cursor, judged);
  const carriedHalt = halt === null ? null : haltWithin(halt, Math.max(haltReserveBytes, room - inputLedgerReserveBytes));
  if (carriedHalt !== null) room -= canonicalBytes(carriedHalt);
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
 * The committed `state` of input `commandId`, whose host view is `view`, judged against every chain bound. `carryOf` is
 * what the chain would carry beside the state once the candidate committed, given its view and the revision it reaches,
 * its input ledger left out: that one counts at a constant width, so no input is refused for what the chain remembers
 * (`input-ledger.ts`), and so does the halt that may follow (`haltReserveBytes`). Activities and Timers count only under durable scheduling, the only one that starts them. The
 * caller passes the view it took when the step committed (`applyInput`): a view renders the whole input's journal, and
 * taking it again here was a long closure's second largest host cost (`automatic-loop-tail-at-closure-bound`, 2026-11-29).
 */
export function judgeCommitted<P, S, I>(frame: ChainFrame<P, S, I>, log: PublicationLog, commandId: string, state: S,
  view: HostView, carryOf: (view: HostView, revision: number) => Omit<PopulationCarry, "inputs">): Judged<S> {
  const next = appendJournal(log, commandId, view.journal);
  const stateBytes = canonicalBytes(frame.port.encodeState(state));
  const plan = frame.config.scheduling === Scheduling.Durable
    // Every effect counts as the Activity it needs, one whose run is due later included.
    ? planHost(view, { timers: new Set(), effects: new Set() }, (wait) => frame.port.scriptOf(frame.program, wait), true, Infinity)
    : null;
  const refused = chainRefusal({
    stateBytes,
    batchBytes: lastBatchBytes(log, next),
    activityRequestBytes: plan === null ? [] : [...plan.startEffects, ...plan.evaluateScripts].map(canonicalBytes),
    timers: plan?.armTimers.length ?? 0,
    continuationBytes: continuationBytes(frame, stateBytes, next.cursor, judgedPart(carryOf(view, next.cursor.revision))) +
      inputLedgerReserveBytes + haltReserveBytes,
  });
  return refused === null ? { committed: true, state, view, log: next } : capacityRefusal(refused);
}
