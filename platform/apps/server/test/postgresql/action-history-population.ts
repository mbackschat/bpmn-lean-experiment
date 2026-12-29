/** The recorded actions of an installation that has been used for long, made without a database. It belongs to one measurement and never to the main branch. */
import type { IncidentAuditEvent, WorkAuditEvent } from "@bpmn-lean/platform-contracts";

export type Recorded<Event> = Readonly<{ ordinal: number; event: Event }>;

export const people = 200;
/** Whoever does more work has the lower number: person k does a share proportional to 1 / k, so the first does 17 of 100 tasks and the last 1 of 1,000. */
export const person = (rank: number): string => `person-${String(rank).padStart(3, "0")}@example.org`;
export const operators = 5;
export const operator = (rank: number): string => `operator-${String(rank)}@example.org`;

/** How many instances are open at a time, so that the events of one instance lie apart. */
const openInstances = 200;
/** One task in so many is given back once before somebody completes it. */
const tasksPerRelease = 500;
/** One operator action in so many ends the instance; the others try a failed step again. */
export const actionsPerCancellation = 100;

const startedAtMs = Date.UTC(2027, 0, 4, 8);

type Task = Readonly<{ instance: string; element: string }>;
type Turn = Readonly<{ task: Task; actor: string; kind: "claim" | "release" | "completion" }>;

/**
 * Task actions in the order in which they are recorded. An instance has two User Tasks, one after the other. Each is claimed,
 * which records one event, and completed, which records two; its events have identities of the lengths that the product gives.
 */
export function* workEvents(): Generator<Recorded<WorkAuditEvent>, never> {
  const random = numbers(1);
  const shares = sharesOfWork();
  const open = Array.from({ length: openInstances }, () => turnsOfInstance(random, shares));
  for (let ordinal = 1; ;) {
    const place = Math.floor(random() * openInstances);
    const turn = open[place]!.shift();
    if (turn === undefined) {
      open[place] = turnsOfInstance(random, shares);
      continue;
    }
    const actionId = uuid(random);
    for (const outcome of turn.kind === "claim" ? ["claimed"] as const : turn.kind === "release" ? ["released"] as const : ["reserved", "committed"] as const) {
      yield { ordinal, event: {
        eventId: uuid(random),
        actorId: turn.actor,
        recordedAt: new Date(startedAtMs + ordinal * 1_000).toISOString(),
        hostingProcessInstanceId: turn.task.instance,
        taskId: { processInstanceId: turn.task.instance, elementId: turn.task.element, activation: 1 },
        action: { kind: turn.kind, actionId, outcome } as WorkAuditEvent["action"],
      } };
      ordinal += 1;
    }
  }
}

/** Operator actions: each on an instance of its own, recorded when it is accepted and when it is done. */
export function* incidentEvents(): Generator<Recorded<IncidentAuditEvent>, never> {
  const random = numbers(2);
  for (let action = 1; ; action += 1) {
    const instance = startedInstance(random);
    const [actionId, actorId] = [uuid(random), operator(1 + Math.floor(random() * operators))];
    for (const [index, outcome] of (["reserved", "committed"] as const).entries()) {
      const ordinal = 2 * action - 1 + index;
      yield { ordinal, event: {
        eventId: uuid(random),
        actorId,
        recordedAt: new Date(startedAtMs + ordinal * 50_000).toISOString(),
        hostingProcessInstanceId: instance,
        incidentId: { effectId: { processInstanceId: instance, elementId: "Activity_BookInvoice", activation: 1 }, generation: 1 },
        actionId,
        actionKind: action % actionsPerCancellation === 0 ? "cancelIncidentProcess" : "retryIncident",
        outcome,
      } };
    }
  }
}

function turnsOfInstance(random: () => number, shares: readonly number[]): Turn[] {
  const instance = startedInstance(random);
  return ["Activity_CheckInvoice", "Activity_ApproveInvoice"].flatMap((element): Turn[] => {
    const task = { instance, element };
    const actor = person(rankAt(random(), shares));
    const done: Turn[] = [{ task, actor, kind: "claim" }, { task, actor, kind: "completion" }];
    return random() < 1 / tasksPerRelease ? [{ task, actor, kind: "claim" }, { task, actor, kind: "release" }, ...done] : done;
  });
}

/** An identity as `startedInstanceId` makes it. */
function startedInstance(random: () => number): string {
  return `start:36:${uuid(random)}:2:17:18:StartEvent_Invoice`;
}

/** The part of all work that the people up to each rank do together. */
function sharesOfWork(): readonly number[] {
  const weights = Array.from({ length: people }, (_, index) => 1 / (index + 1));
  const total = weights.reduce((sum, weight) => sum + weight, 0);
  let sum = 0;
  return weights.map((weight) => { sum += weight / total; return sum; });
}

function rankAt(value: number, shares: readonly number[]): number {
  const index = shares.findIndex((share) => value < share);
  return index < 0 ? people : index + 1;
}

/** The same numbers in every run (mulberry32). */
function numbers(seed: number): () => number {
  let state = seed;
  return () => {
    state = (state + 0x6d2b79f5) | 0;
    let mixed = Math.imul(state ^ (state >>> 15), 1 | state);
    mixed = (mixed + Math.imul(mixed ^ (mixed >>> 7), 61 | mixed)) ^ mixed;
    return ((mixed ^ (mixed >>> 14)) >>> 0) / 4_294_967_296;
  };
}

function uuid(random: () => number): string {
  const word = () => Math.floor(random() * 4_294_967_296).toString(16).padStart(8, "0");
  const hex = word() + word() + word() + word();
  return `${hex.slice(0, 8)}-${hex.slice(8, 12)}-4${hex.slice(13, 16)}-8${hex.slice(17, 20)}-${hex.slice(20)}`;
}
