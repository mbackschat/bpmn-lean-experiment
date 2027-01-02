/**
 * ENGINEERING-POLICY's stable-state check over a run's host views: a final `running` state either lists an open wait,
 * or what it has left is a reviewed stable leftover, never progress lost silently. The leftover is every occurrence a
 * journal started and none ended, folded over all host views because each view's journal covers one input only. A
 * leftover is stable when it is Ready (PD2's held occurrence, waiting for its InputSet), an arrival parked at a
 * Parallel or Inclusive join, or a container (a Sub-Process, Transaction, Call or Multi-Instance body) that statically
 * encloses one of those. The journal names no enclosing occurrence, so enclosure is read by element through the
 * program's parent links and, across a Call, through the called instance's identifier; two activations of one container
 * are not told apart.
 *
 * Accepted limits: a parked arrival is not shown to be unable to fire (a join reach defect, the class DC3 and DC19 fixed,
 * would pass), and a Ready occurrence counts as stable although BPMN re-evaluates an InputSet once its sources become
 * available, which a variable write can do today (#200). A wait that no input of a host can end is told apart by
 * `unnamedFirings`. Cancellation is never a resumption. The interpretation is the
 * K2 review of 2026-12-06 recorded in PLAN's K2 closure.
 */
import { Buffer } from "node:buffer";

type OccurrenceJson = Readonly<{ processInstanceId: string; elementId: string; activation: number; role: string }>;
type JournalEntry = Readonly<{
  started: ReadonlyArray<Readonly<{ occurrence: OccurrenceJson; sourceType: string }>>;
  ended: ReadonlyArray<Readonly<{ occurrence: OccurrenceJson }>>;
  ready?: ReadonlyArray<OccurrenceJson>;
}>;
export type HostViewJson = Readonly<{ status: string; openWaits: ReadonlyArray<unknown>; journal: ReadonlyArray<JournalEntry> }>;
/** An element's enclosing element, `null` at a process's top level. */
export type ParentOf = (element: string) => string | null;

export const FinalState = Object.freeze({ Ended: "ended", Waiting: "waiting", Leftover: "leftover", Unstable: "unstable" } as const);
export type FinalState = typeof FinalState[keyof typeof FinalState];
export type FinalStateClass =
  | Readonly<{ kind: Exclude<FinalState, typeof FinalState.Unstable> }>
  | Readonly<{ kind: typeof FinalState.Unstable; reason: string }>;

const joins = new Set(["parallelGateway", "inclusiveGateway"]);
const containers = new Set(["subProcess", "transaction", "callActivity"]);
const keyOf = (occurrence: OccurrenceJson): string =>
  `${occurrence.processInstanceId}/${occurrence.elementId}#${String(occurrence.activation)}/${occurrence.role}`;
const placeOf = (instance: string, element: string): string => `${instance}/${element}`;

/** The caller instance and Call element a called instance's identifier names (`calledInstanceId`), or `null`. */
function callerOf(instance: string): readonly [string, string] | null {
  const bytes = Buffer.from(instance, "utf8");
  if (!instance.startsWith("call:")) return null;
  let at = 5;
  const part = (): string | null => {
    const colon = bytes.indexOf(":", at);
    if (colon < 0) return null;
    const size = Number(bytes.subarray(at, colon).toString("utf8"));
    const value = bytes.subarray(colon + 1, colon + 1 + size).toString("utf8");
    at = colon + 2 + size;
    return value;
  };
  const caller = part();
  const call = part();
  return caller === null || call === null ? null : [caller, call];
}

/** Every instance-and-element place enclosing an occurrence, itself included (a Multi-Instance body encloses its element). */
function enclosingPlaces(occurrence: OccurrenceJson, parentOf: ParentOf): ReadonlySet<string> {
  const places = new Set<string>();
  let instance: string | null = occurrence.processInstanceId;
  let element: string | null = occurrence.elementId;
  while (instance !== null && element !== null) {
    places.add(placeOf(instance, element));
    const parent = parentOf(element);
    if (parent !== null) { element = parent; continue; }
    const caller = callerOf(instance);
    [instance, element] = caller ?? [null, null];
  }
  return places;
}

/** Whether the run's final state ended, waits, holds only a stable leftover, or is unstable and why. */
export function classifyFinalState(views: ReadonlyArray<HostViewJson>, parentOf: ParentOf): FinalStateClass {
  const last = views.at(-1);
  // No committed input, so no instance began.
  if (last === undefined) return { kind: FinalState.Ended };
  if (typeof last.status !== "string" || !Array.isArray(last.openWaits) || !Array.isArray(last.journal)) {
    return { kind: FinalState.Unstable, reason: "no readable final host view" };
  }
  if (last.status !== "running") return { kind: FinalState.Ended };
  if (last.openWaits.length > 0) return { kind: FinalState.Waiting };
  const open = new Map<string, Readonly<{ occurrence: OccurrenceJson; sourceType: string }>>();
  const ready = new Set<string>();
  for (const entry of views.flatMap((view) => view.journal)) {
    for (const fact of entry.started) open.set(keyOf(fact.occurrence), fact);
    for (const { occurrence } of entry.ended) open.delete(keyOf(occurrence));
    for (const occurrence of entry.ready ?? []) ready.add(keyOf(occurrence));
  }
  if (open.size === 0) return { kind: FinalState.Unstable, reason: "running with no open wait and nothing started left" };
  const container = ({ occurrence, sourceType }: Readonly<{ occurrence: OccurrenceJson; sourceType: string }>): boolean =>
    containers.has(sourceType) || occurrence.role === "multiInstanceBody";
  const held = [...open].filter(([key, fact]) => !container(fact) && (ready.has(key) || joins.has(fact.sourceType)));
  const enclosed = new Set(held.flatMap(([, fact]) => [...enclosingPlaces(fact.occurrence, parentOf)]));
  const stranded = [...open].filter(([key, fact]) => container(fact)
    ? !enclosed.has(placeOf(fact.occurrence.processInstanceId, fact.occurrence.elementId))
    : !held.some(([heldKey]) => heldKey === key));
  if (stranded.length === 0) return { kind: FinalState.Leftover };
  return { kind: FinalState.Unstable, reason: `running with no open wait, leaving ${stranded.map(([key, { sourceType }]) => `${key} (${sourceType})`).join(", ")}` };
}

/**
 * The waits of `views` that only a `timerFire` input ends and that name no due time, each by its element and role: that input
 * must name the time, so no host can ever fire such a wait, and its instance stands still for good. It holds of every kind of
 * wait, whatever its phase, so a kind that forgets its due time is told by the first scenario that opens one.
 */
export function unnamedFirings(views: ReadonlyArray<Readonly<{ openWaits: ReadonlyArray<unknown> }>>): readonly string[] {
  return [...new Set(views.flatMap(({ openWaits }) => (openWaits as ReadonlyArray<FiredWait>).flatMap(({ id, ends }) =>
    ends?.input === "timerFire" && !Number.isSafeInteger(ends.dueMs) ? [`${id.elementId} (${id.role ?? "element"}) names no due time`] : [])))];
}
type FiredWait = Readonly<{ id: Readonly<{ elementId: string; role?: string }>; ends?: Readonly<{ input?: string; dueMs?: number; effect?: Readonly<{ dueMs?: number | null }> }> }>;

/**
 * The waits of `run` its program did not declare to its host (`hostRequirements`), each by its element and role: a deployment
 * that serves no timers starts a program that asks for none, and its instance would then wait for a firing that never comes.
 * It holds of a wait only a `timerFire` input ends, of an effect whose next run is due at a time, and of any wait at all in a
 * program that declares it can hold none. It cannot see the other error, a service asked for that no wait ever needs, for
 * which a deployment refuses a program it could run: no journal tells a wait that never opens from one a case left out.
 */
export function undeclaredWaits({ hostRequirements: { timers, maxConcurrentWaits }, hostViews }: Readonly<{
  hostRequirements: Readonly<{ timers: boolean; maxConcurrentWaits: number | null }>;
  hostViews: ReadonlyArray<Readonly<{ openWaits: ReadonlyArray<unknown> }>>;
}>): readonly string[] {
  return [...new Set(hostViews.flatMap(({ openWaits }) => (openWaits as ReadonlyArray<FiredWait>).flatMap(({ id, ends }) => {
    const wait = `${id.elementId} (${id.role ?? "element"})`;
    return [
      ...(!timers && (ends?.input === "timerFire" || typeof ends?.effect?.dueMs === "number") ? [`${wait} waits for a time, and the program asks for no timers`] : []),
      ...(maxConcurrentWaits === 0 ? [`${wait} is open, and the program declares no wait`] : []),
    ];
  })))];
}

/** A population's process states, each of which ends or waits: the population result carries no journal to classify a leftover by. */
export function unstablePopulationStates(processStates: ReadonlyArray<unknown>): readonly string[] {
  return processStates.flatMap((state) => {
    const fields = state as Readonly<{ instanceId?: unknown; status?: unknown; openWaits?: unknown }>;
    const waits = Array.isArray(fields.openWaits) ? fields.openWaits.length : -1;
    return typeof fields.status === "string" && (fields.status !== "running" || waits > 0) ? []
      : [`${String(fields.instanceId)}: ${String(fields.status)} with ${waits < 0 ? "no readable" : "no"} open wait`];
  });
}
