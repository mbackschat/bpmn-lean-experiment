/**
 * What the interleaving test sends (`host-interleavings.ts`): every population scenario of the corpus the host runs, and a
 * few populations of its own for what the corpus is too small to reach. A workload is input only; the kernel's runner says
 * what is right (`interleaving-oracle.ts`), so a new scenario, wait or command takes part without an entry here.
 */
import type { JsonValue } from "@bpmn-lean/temporal-host/host";

import { boundarySequence, wireProgram } from "../../temporal-host/test/fixtures/boundary-sequence.ts";
import { Order, orderInstances, orderProgram, orderPublication, recall } from "../../temporal-host/test/fixtures/order-burst.ts";
import { grouped, isDeploy, isInstance, numbers, smallRegistry, type Json, type RegistryBounds, type Workload } from "./host-interleavings.ts";
import { populationPrograms } from "./population-programs.ts";
import { DiscoveredKind, discoverScenarios, type PopulationScenarioDocument } from "./scenario-discovery.ts";

/**
 * Whether the host runs what the kernel runs of `sources`: a source the reader refused never reaches it, and a Call bound
 * to another deployment's process is not hosted (docs/kernel/ARCHITECTURE-SPEC.md, "Hosting gap").
 */
const hosted = (sources: readonly unknown[]): boolean => sources.every((source) => !Object.hasOwn(source as object, "refused") &&
  (source as { readonly processes: readonly { readonly definition: Json }[] }).processes.every(({ definition }) => (definition["deployment"] ?? null) === null));

/** Their Signals go round for ever, and the host stops at `populationCapacity.receivers`, the kernel at its own bound. */
const boundless: ReadonlySet<string> = new Set(["conditional-start-population-kernel-cascade-bound", "signal-broadcast-population-kernel-cascade-bound"]);

/** Every population scenario the host runs, no step grouped. */
export async function corpusWorkloads(): Promise<readonly Workload[]> {
  const found: Workload[] = [];
  for (const scenario of await discoverScenarios()) {
    if (scenario.kind !== DiscoveredKind.PopulationScenario || boundless.has(scenario.document.id)) continue;
    const sources = await populationPrograms(scenario.relativePath, scenario.document);
    if (!hosted(sources)) continue;
    found.push(grouped({ id: scenario.document.id, document: scenario.document, sources, continuationBytes: null, registry: smallRegistry, callers: null }, 0, 0));
  }
  return found;
}

/** At most this many steps are sent at once, since the oracle may try each of their orders. */
const groupSteps = 5;

/** Few shards and short pages, as `random` says. */
const anyRegistry = (random: () => number): RegistryBounds => ({ shards: random() < 0.7 ? 1 : 2, pageEntries: random() < 0.8 ? 1 : 2 });

/** Every step its own caller, or two or three callers for all of them. */
function anyCallers(steps: number, random: () => number): readonly number[] | null {
  if (random() < 0.5) return null;
  const callers = 2 + Math.floor(random() * 2);
  return Array.from({ length: steps }, () => Math.floor(random() * callers));
}

/** `workload` with two to `groupSteps` steps that follow one another sent at once, `null` when it has no such steps. */
export function overlapping(workload: Workload, random: () => number): Workload | null {
  const steps = workload.document.steps as readonly Json[];
  if (steps.length < 2) return null;
  const from = Math.floor(random() * (steps.length - 1));
  const size = 2 + Math.floor(random() * (Math.min(groupSteps, steps.length - from) - 1));
  let to = from;
  const deploying = new Set<unknown>();
  // An instance starts only from a deployment its caller knows to be registered.
  while (to < from + size && !(isInstance(steps[to]!) && deploying.has(steps[to]!["definitionRef"]))) {
    if (isDeploy(steps[to]!)) deploying.add(steps[to]!["definitionRef"]);
    to += 1;
  }
  return to - from < 2 ? null : grouped({ ...workload, registry: anyRegistry(random), callers: anyCallers(steps.length, random) }, from, to);
}

/** A workload of `programs`, by definition, with `steps`, those from `from` up to `to` sent at once. */
export function ownWorkload(id: string, programs: Readonly<Record<string, JsonValue>>, steps: readonly Json[], from: number, to: number,
  { continuationBytes = null, registry = smallRegistry, callers = null }: Partial<Pick<Workload, "continuationBytes" | "registry" | "callers">> = {}): Workload {
  const identity = (program: JsonValue) => (program as { readonly identity: { readonly sourceSha256: string; readonly profile: string } }).identity;
  const document: PopulationScenarioDocument = { kind: DiscoveredKind.PopulationScenario, id, profile: identity(Object.values(programs)[0]!).profile, steps,
    definitions: Object.entries(programs).map(([definitionRef, program]) =>
      ({ definitionRef, bpmn: { id: definitionRef, relativePath: definitionRef, sha256: identity(program).sourceSha256, sourceOverlay: null } })) };
  return grouped({ id, document, sources: Object.values(programs), continuationBytes, registry, callers }, from, to);
}

export const start = (definitionRef: string, instanceId: string, variables: readonly unknown[] = []): Json =>
  ({ kind: "instance", definitionRef, instanceId, stimulus: { kind: "start", commandId: `start ${instanceId}`, instanceId, variables } });
export const complete = (definitionRef: string, instanceId: string, elementId: string, commandId = `complete ${elementId} of ${instanceId}`): Json =>
  ({ kind: "instance", definitionRef, instanceId, stimulus: { kind: "command", commandId,
    occurrence: { processInstanceId: instanceId, elementId, activation: 1 }, action: { kind: "completeUserTask", values: [] } } });
export const cancel = (definitionRef: string, instanceId: string, commandId: string): Json =>
  ({ kind: "instance", definitionRef, instanceId, stimulus: { kind: "cancelInstance", commandId, processInstanceId: instanceId, externallyTerminated: true } });
export const publish = (commandId: string, name = "M"): Json =>
  ({ kind: "publish", commandId, address: { name }, criteria: [], variables: [], mode: "executionsOnly" });
export const broadcast = (commandId: string): Json => ({ kind: "broadcast", commandId, address: { name: "M" }, variables: [] });

/**
 * Two or three instances at any of their tasks, every other of which waits for the event `M`. A caller for each takes it up
 * to three tasks on, the one the event leads to among them, while another sends the event: what a fan-out finds changes
 * under it, and instances leave the registry, return to it and close. Where the event does not interrupt the task, a
 * receiver found twice takes it twice.
 */
async function moving(random: () => number): Promise<Workload> {
  const below = (count: number): number => Math.floor(random() * count);
  const event = random() < 0.5 ? "message" : "signal";
  const interrupting = random() < 0.5;
  const names = ["One", "Two", "Three", "Four", "Five", "Six"];
  const instances = Array.from({ length: 2 + below(2) }, () => names.splice(below(names.length), 1)[0]!);
  const send = (number: number): Json => (event === "message" ? publish : broadcast)(`send ${String(number)}`);
  const at = instances.map(() => below(movingTasks.length));
  const before = [
    ...instances.map((instanceId) => start("moving", instanceId)),
    ...instances.flatMap((instanceId, index) => movingTasks.slice(0, at[index]).map(([task]) => complete("moving", instanceId, task))),
    ...(random() < 0.25 ? [send(0)] : []),
  ];
  const together = instances.flatMap((instanceId, caller) => {
    const steps: (readonly [Json, number])[] = [];
    let next = at[caller]!;
    for (let left = below(4); left > 0 && next < movingTasks.length; left -= 1) {
      const [task, waits] = movingTasks[next]!;
      const led = waits.length > 0 && random() < 0.4;
      // Under its own identifier when the caller takes the same step again: under the first's it would be the first, sent again.
      const [element, taken] = [led ? `On${task}M` : task, steps.length];
      steps.push([complete("moving", instanceId, element, `complete ${element} of ${instanceId}${taken > 0 && led ? `, step ${String(taken + 1)}` : ""}`), caller]);
      if (!led) next += 1;
      else if (interrupting) next = movingTasks.length;
    }
    return steps;
  });
  const sends = Math.max(1 + below(2), 2 - together.length);
  for (let sent = 1; sent <= sends; sent += 1) together.push([send(sent), instances.length]);
  // Else each goes to any of them, so two may move one instance at once, and who was answered for it sends the event next.
  const mixed = random() < 0.5;
  const callers = [...before.map(() => 0), ...together.map(([, caller]) => mixed ? below(2) : caller), instances.length];
  return ownWorkload(`moving instances, ${event}${interrupting ? "" : " beside the task"}`, { moving: await movingPrograms.get(`${event} ${String(interrupting)}`)! },
    [...before, ...together.map(([step]) => step), send(9)], before.length, before.length + together.length, { registry: anyRegistry(random), callers });
}
const movingTasks = [["H1", ["M"]], ["H2", []], ["H3", ["M"]], ["H4", []]] as const;
const movingPrograms = new Map((["message", "signal"] as const).flatMap((event) => [true, false].map((interrupting) =>
  [`${event} ${String(interrupting)}`, boundarySequence(event, interrupting, ...movingTasks)])));

/** More commands at once than the server admits unfinished Updates; the ingress numbers them, so one order is left to try. */
async function burst(random: () => number): Promise<Workload> {
  const orders = orderInstances(11 + Math.floor(random() * 4), 2);
  const starts = orders.map(({ order, instanceId, start: stimulus }): Json => ({ kind: "instance", definitionRef: order, instanceId, stimulus }));
  const commands = [...orders.flatMap(({ order }, index) => order === Order.Recalled ? [] : [{ kind: "publish", ...orderPublication(index) }]),
    { kind: "broadcast", ...recall }];
  return ownWorkload("a burst of commands", { [Order.GoesOn]: await orders3.goesOn, [Order.Ends]: await orders3.ends, [Order.Recalled]: await orders3.recalled },
    [...starts, ...commands], starts.length, starts.length + commands.length, { registry: anyRegistry(random) });
}
const orders3 = { goesOn: orderProgram(Order.GoesOn), ends: orderProgram(Order.Ends), recalled: orderProgram(Order.Recalled) };

/**
 * The workload of `corpus` that `draw`, in [0, 1), falls on: the one its own identifier gives the highest number for this
 * draw. So a scenario that is added takes over the draws that now fall on it, and every other draw stays where it was.
 */
export function drawn(corpus: readonly Workload[], draw: number): Workload {
  const drawing = Math.floor(draw * 4_294_967_296);
  const weightOf = ({ id }: Workload): number => {
    // FNV-1a
    let hash = 0x811c9dc5;
    for (let index = 0; index < id.length; index += 1) hash = Math.imul(hash ^ id.charCodeAt(index), 0x01000193);
    return numbers(hash ^ drawing)();
  };
  return corpus.map((workload) => [weightOf(workload), workload] as const).reduce((most, next) => next[0] > most[0] ? next : most)[1];
}

/** A workload `random` decides: mostly a scenario of `corpus`, else one of the populations above. */
export async function anyWorkload(corpus: readonly Workload[], random: () => number): Promise<Workload> {
  const kind = random();
  if (kind < 0.45) return moving(random);
  if (kind < 0.5) return burst(random);
  for (;;) {
    const workload = overlapping(drawn(corpus, random()), random);
    if (workload !== null) return workload;
  }
}

const signalEvent = (kind: string, id: string, name: string): string =>
  `<bpmn:${kind} id="${id}"><bpmn:signalEventDefinition id="${id}D" signalRef="${name}"/></bpmn:${kind}>`;
const caught = (id: string, name: string): string => signalEvent("intermediateCatchEvent", id, name);
const thrown = (id: string, name: string): string => signalEvent("intermediateThrowEvent", id, name);
const task = (id: string): string => `<bpmn:userTask id="${id}"/>`;
/** A Process of `nodes`, one after the other, each its identifier and its element, over the Signals `names`. */
const inLine = (names: readonly string[], ...nodes: readonly (readonly [string, string])[]): Promise<JsonValue> => {
  const ids = ["Start", ...nodes.map(([id]) => id), "End"];
  return wireProgram("signal", names, `${nodes.map(([, element]) => element).join("")}${ids.slice(1).map((to, index) =>
    `<bpmn:sequenceFlow id="F${String(index)}" sourceRef="${ids[index]!}" targetRef="${to}"/>`).join("")}`);
};

/** A Process that waits for the Signal `M` and then throws `Z`, and one whose task `W` waits for `Z`. */
export async function relaying(): Promise<Readonly<Record<string, JsonValue>>> {
  const relay = await inLine(["M", "Z"], ["Catch", caught("Catch", "M")], ["Throw", thrown("Throw", "Z")]);
  return { relay, waits: await boundarySequence("signal", true, ["W", ["Z"]]) };
}

/**
 * Two Processes that each throw after their task, wait for what the other brings about and throw again, and one that waits
 * for the Signals of each in their order: a delivery to `one` waits for its `A1`, whose delivery to `other` waits for `B1`.
 */
export async function answeringEachOther(): Promise<Readonly<Record<string, JsonValue>>> {
  const names = ["A1", "A2", "B1", "B2", "M"];
  const hears = (first: string, second: string) => inLine(names, ["C1", caught("C1", first)], ["C2", caught("C2", second)], ["Done", task("Done")]);
  return {
    one: await inLine(names, ["T", task("T")], ["E1", thrown("E1", "A1")], ["C", caught("C", "M")], ["E2", thrown("E2", "A2")], ["W", caught("W", "B2")], ["Done", task("Done")]),
    other: await inLine(names, ["T", task("T")], ["E1", thrown("E1", "B1")], ["C", caught("C", "A1")], ["E2", thrown("E2", "B2")], ["W", caught("W", "A2")], ["Done", task("Done")]),
    hearsOne: await hears("A1", "A2"),
    hearsOther: await hears("B1", "B2"),
  };
}

/** Two Processes that each throw a Signal after their task and wait for the other's, from then on or, `beside` the task, from the start. */
export async function throwingToEachOther(beside = false): Promise<Readonly<Record<string, JsonValue>>> {
  const flow = (from: string, to: string): string => `<bpmn:sequenceFlow id="${from}To${to}" sourceRef="${from}" targetRef="${to}"/>`;
  const process = (throws: string, waits: string) => beside
    ? wireProgram("signal", ["S", "R"], [`<bpmn:parallelGateway id="Fork"/><bpmn:parallelGateway id="Join"/>`, task("T"), thrown("E", throws), caught("C", waits), task("Done"),
      flow("Start", "Fork"), flow("Fork", "T"), flow("T", "E"), flow("E", "Join"), flow("Fork", "C"), flow("C", "Join"), flow("Join", "Done"), flow("Done", "End")].join(""))
    : inLine(["S", "R"], ["T", task("T")], ["E", thrown("E", throws)], ["C", caught("C", waits)], ["Done", task("Done")]);
  return { one: await process("S", "R"), other: await process("R", "S") };
}

/** A Process that throws `First` after its task and `Second` after `M`, and one that waits for the two in that order. */
export async function throwingInOrder(): Promise<Readonly<Record<string, JsonValue>>> {
  return {
    throws: await inLine(["First", "M", "Second"], ["T", task("T")], ["E1", thrown("E1", "First")], ["C", caught("C", "M")], ["E2", thrown("E2", "Second")]),
    waits: await inLine(["First", "Second"], ["C1", caught("C1", "First")], ["C2", caught("C2", "Second")], ["Done", task("Done")]),
  };
}

/**
 * A Process that throws `S` after its task and then waits at `W` for the Message `M`, upon which it throws `N`, or for the
 * Signal `R`, and one that answers `S` with `R`: what the first threw brings about that it no longer waits for the Message.
 */
export async function answeredAway(): Promise<Readonly<Record<string, JsonValue>>> {
  const flow = (id: string, from: string, to: string): string => `<bpmn:sequenceFlow id="${id}" sourceRef="${from}" targetRef="${to}"/>`;
  const boundary = (id: string, event: string, name: string, then: string): string =>
    `<bpmn:boundaryEvent id="${id}" attachedToRef="W"><bpmn:${event}EventDefinition id="${id}D" ${event}Ref="${name}"/></bpmn:boundaryEvent>${then}`;
  return {
    throws: await wireProgram("signal", ["S", "N", "R"], [task("T"), thrown("E1", "S"), task("W"), flow("F0", "Start", "T"), flow("F1", "T", "E1"), flow("F2", "E1", "W"), flow("F3", "W", "End"),
      boundary("ByM", "message", "M", thrown("E2", "N")), flow("F4", "ByM", "E2"), flow("F5", "E2", "End"),
      boundary("ByR", "signal", "R", task("Left")), flow("F6", "ByR", "Left"), flow("F7", "Left", "End")].join(""), null, { beside: `<bpmn:message id="M" name="M"/>` }),
    answers: await inLine(["S", "R"], ["C", caught("C", "S")], ["E", thrown("E", "R")]),
  };
}

/**
 * A Process that throws `S1`, `S2` and `S3` after a task each and beside them answers `R1` and `R2`, each with a Signal of its
 * own, and those that `S1` and `S2` make throw these: it is reached inside its first hand-off while it owes the other two, and
 * inside its second while it owes the third. The others hear `S1` twice, `S2` twice, and `S2` and then `S3`.
 */
export async function reachedWithinItsOwn(): Promise<Readonly<Record<string, JsonValue>>> {
  const names = ["S1", "S2", "S3", "R1", "R2", "N1", "N2"];
  const branches = [
    ["T1", task("T1"), "E1", thrown("E1", "S1"), "T2", task("T2"), "E2", thrown("E2", "S2"), "T3", task("T3"), "E3", thrown("E3", "S3")],
    ["C1", caught("C1", "R1"), "E4", thrown("E4", "N1")], ["C2", caught("C2", "R2"), "E5", thrown("E5", "N2")],
  ];
  const line = (nodes: readonly string[], index: number): string => {
    const ids = ["Fork", ...nodes.filter((_, at) => at % 2 === 0), "Join"];
    return `${nodes.filter((_, at) => at % 2 === 1).join("")}${ids.slice(1).map((to, at) => `<bpmn:sequenceFlow id="F${String(index)}${String(at)}" sourceRef="${ids[at]!}" targetRef="${to}"/>`).join("")}`;
  };
  const hears = (first: string, second: string) => inLine(names, ["C1", caught("C1", first)], ["C2", caught("C2", second)], ["Done", task("Done")]);
  const answers = (heard: string, answer: string) => inLine(names, ["C", caught("C", heard)], ["E", thrown("E", answer)]);
  return {
    throws: await wireProgram("signal", names, `<bpmn:parallelGateway id="Fork"/><bpmn:parallelGateway id="Join"/>${branches.map(line).join("")}
      <bpmn:sequenceFlow id="In" sourceRef="Start" targetRef="Fork"/><bpmn:sequenceFlow id="Out" sourceRef="Join" targetRef="End"/>`),
    hearsFirst: await hears("S1", "S1"), hearsSecond: await hears("S2", "S2"), hearsInOrder: await hears("S2", "S3"),
    answersFirst: await answers("S1", "R1"), answersSecond: await answers("S2", "R2"),
  };
}
