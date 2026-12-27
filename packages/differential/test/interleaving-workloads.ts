/**
 * What the interleaving test sends (`host-interleavings.ts`): every population scenario of the corpus the host runs, and a
 * few populations of its own for what the corpus is too small to reach. A workload is input only; the kernel's runner says
 * what is right (`interleaving-oracle.ts`), so a new scenario, wait or command takes part without an entry here.
 */
import type { JsonValue } from "@bpmn-lean/temporal-host/host";

import { boundarySequence, wireProgram } from "../../temporal-host/test/fixtures/boundary-sequence.ts";
import { Order, orderInstances, orderProgram, orderPublication, recall } from "../../temporal-host/test/fixtures/order-burst.ts";
import { grouped, isDeploy, isInstance, type Json, type Workload } from "./host-interleavings.ts";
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
    found.push(grouped({ id: scenario.document.id, document: scenario.document, sources, continuationBytes: null }, 0, 0));
  }
  return found;
}

/** At most this many steps are sent at once, since the oracle may try each of their orders. */
const groupSteps = 5;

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
  return to - from < 2 ? null : grouped(workload, from, to);
}

/** A workload of `programs`, by definition, with `steps`, those from `from` up to `to` sent at once. */
export function ownWorkload(id: string, programs: Readonly<Record<string, JsonValue>>, steps: readonly Json[], from: number, to: number,
  continuationBytes: number | null = null): Workload {
  const identity = (program: JsonValue) => (program as { readonly identity: { readonly sourceSha256: string; readonly profile: string } }).identity;
  const document: PopulationScenarioDocument = { kind: DiscoveredKind.PopulationScenario, id, profile: identity(Object.values(programs)[0]!).profile, steps,
    definitions: Object.entries(programs).map(([definitionRef, program]) =>
      ({ definitionRef, bpmn: { id: definitionRef, relativePath: definitionRef, sha256: identity(program).sourceSha256, sourceOverlay: null } })) };
  return grouped({ id, document, sources: Object.values(programs), continuationBytes }, from, to);
}

export const start = (definitionRef: string, instanceId: string, variables: readonly unknown[] = []): Json =>
  ({ kind: "instance", definitionRef, instanceId, stimulus: { kind: "start", commandId: `start ${instanceId}`, instanceId, variables } });
export const complete = (definitionRef: string, instanceId: string, elementId: string, commandId = `complete ${elementId} of ${instanceId}`): Json =>
  ({ kind: "instance", definitionRef, instanceId, stimulus: { kind: "command", commandId,
    occurrence: { processInstanceId: instanceId, elementId, activation: 1 }, action: { kind: "completeUserTask", values: [] } } });
export const publish = (commandId: string, name = "M"): Json =>
  ({ kind: "publish", commandId, address: { name }, criteria: [], variables: [], mode: "executionsOnly" });
const broadcast = (commandId: string): Json => ({ kind: "broadcast", commandId, address: { name: "M" }, variables: [] });

/**
 * Instances that go from task to task, every other of which waits for the event `M`, while it is sent: what a fan-out
 * finds changes under it, and each instance leaves the registry and returns to it.
 */
async function moving(random: () => number): Promise<Workload> {
  const event = random() < 0.5 ? "message" : "signal";
  const tasks = ["H1", "H2", "H3", "H4"];
  const programs = { moving: await sequences.get(event)! };
  const instances = ["One", "Two", "Three"].slice(0, 2 + Math.floor(random() * 2));
  const at = instances.map(() => 0);
  let sent = 0;
  const any = (): Json => {
    const which = Math.floor(random() * (instances.length + 1));
    if (which === instances.length || at[which]! >= tasks.length) return (event === "message" ? publish : broadcast)(`send ${String(sent += 1)}`);
    return complete("moving", instances[which]!, tasks[at[which]!++]!);
  };
  const before = [...instances.map((instanceId) => start("moving", instanceId)), ...Array.from({ length: Math.floor(random() * 3) }, any)];
  const together = Array.from({ length: 2 + Math.floor(random() * (groupSteps - 1)) }, any);
  return ownWorkload(`moving instances, ${event}`, programs, [...before, ...together, any()], before.length, before.length + together.length);
}
const sequences = new Map((["message", "signal"] as const).map((event) =>
  [event, boundarySequence(event, true, ["H1", ["M"]], ["H2", []], ["H3", ["M"]], ["H4", []])]));

/** More commands at once than the server admits unfinished Updates; the ingress numbers them, so one order is left to try. */
async function burst(random: () => number): Promise<Workload> {
  const orders = orderInstances(11 + Math.floor(random() * 4), 2);
  const starts = orders.map(({ order, instanceId, start: stimulus }): Json => ({ kind: "instance", definitionRef: order, instanceId, stimulus }));
  const commands = [...orders.flatMap(({ order }, index) => order === Order.Recalled ? [] : [{ kind: "publish", ...orderPublication(index) }]),
    { kind: "broadcast", ...recall }];
  return ownWorkload("a burst of commands", { [Order.GoesOn]: await orders3.goesOn, [Order.Ends]: await orders3.ends, [Order.Recalled]: await orders3.recalled },
    [...starts, ...commands], starts.length, starts.length + commands.length);
}
const orders3 = { goesOn: orderProgram(Order.GoesOn), ends: orderProgram(Order.Ends), recalled: orderProgram(Order.Recalled) };

/** A workload `random` decides: mostly a scenario of `corpus`, else one of the populations above. */
export async function anyWorkload(corpus: readonly Workload[], random: () => number): Promise<Workload> {
  const kind = random();
  if (kind < 0.25) return moving(random);
  if (kind < 0.3) return burst(random);
  for (;;) {
    const workload = overlapping(corpus[Math.floor(random() * corpus.length)]!, random);
    if (workload !== null) return workload;
  }
}

/** A Process that throws the Signal `Z` after each of its User Tasks `T1` and `T2`, and one `Z` starts. */
export async function throwingTwice(): Promise<Readonly<Record<string, JsonValue>>> {
  const flow = (id: string, source: string, target: string): string => `<bpmn:sequenceFlow id="${id}" sourceRef="${source}" targetRef="${target}"/>`;
  const throws = (id: string): string =>
    `<bpmn:intermediateThrowEvent id="${id}"><bpmn:signalEventDefinition id="${id}D" signalRef="Z"/></bpmn:intermediateThrowEvent>`;
  const twice = await wireProgram("signal", ["Z"], `<bpmn:userTask id="T1"/><bpmn:userTask id="T2"/>${throws("Z1")}${throws("Z2")}${
    [["Start", "T1"], ["T1", "Z1"], ["Z1", "T2"], ["T2", "Z2"], ["Z2", "End"]].map(([from, to], index) => flow(`F${String(index)}`, from!, to!)).join("")}`);
  return { twice, waits: await boundarySequence("signal", false, ["W", ["Z"]]) };
}
