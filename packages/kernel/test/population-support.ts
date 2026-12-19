/**
 * The population harness the Signal, Conditional and capacity tests share: models of named processes, a deploy-and-run
 * driver through `lean-paired.ts`, and the steps and resolutions those tests read.
 */
import { runPopulation } from "./lean-paired.ts";

import {
  activity, append, base, catchEvent, end, flow, gateway, juel, qName, replace, signal, start, text, userWork, withFlows, withOptions, wired,
} from "./admission-refusal-support.ts";

export type Json = Record<string, unknown>;

export const throwOf = (localName: string): Json => ({
  signal: {
    payload: { signalRef: qName(localName), name: text(localName), payload: [], businessKey: null, asynchronous: false },
  },
});

/** `key`'s process with `elements` and `flows` under `options`, every flow list rebuilt from the flows. */
export const model = (key: string, elements: Json[], flows: Json[], options: Json = {}): Json => {
  const shaped = wired(withOptions({ ...base(), elements, flows }, options));
  return { ...shaped, identity: { ...(shaped.identity as Json), processId: key, sourceSha256: `${key}-sha` } };
};

/**
 * Catches `Sig` at `C`, throws `Sig` at `Th` and waits at `C` again, so two instances relay one Signal forever; the
 * Exclusive Gateway `G` between them always routes on to `Th` over `relayCondition`, its default to the End `E` the
 * level needs (`start.withoutEnd`) never taken.
 */
export const echo = (key: string, relayCondition: Json, options: Json = {}): Json => {
  const header = { id: "Th", origin: { definition: null, sourceId: "Th" }, sourceType: "intermediateThrowEvent", parent: null };
  const role = { throw: { record: throwOf("Sig") } };
  const rethrow = { event: { header, payload: { role, placement: "intermediate", incoming: [], outgoing: [], alternativeThrows: [], definitionRefs: [], envelope: { asyncBefore: false, asyncAfter: false, exclusive: null, retryCycles: [], inputs: [], outputs: [], priorities: { job: null, task: null }, listeners: [] } } } };
  return model(key, [start("S"), catchEvent("C", signal()), gateway("G", { exclusive: { candidates: ["g1"], default: "gd" } }), rethrow, end("E")],
    [flow("f1", "S", "C"), flow("f2", "C", "G"), flow("g1", "G", "Th", relayCondition), flow("gd", "G", "E"), flow("f3", "Th", "C")], options);
};

export const definition = (definitionRef: string, program: Json): Json => ({
  definitionRef,
  bpmn: { id: definitionRef, relativePath: `scenarios/${definitionRef}.bpmn`, sha256: (program.identity as Json).sourceSha256, sourceOverlay: null },
});

/** A driver that deploys `programs` in order at 0 as `d1`, `d2`, … and runs `steps`, each step's digest its JSON text. */
export const populator = (scenarioId: string) => (programs: readonly Json[], steps: readonly Json[]): Json => {
  const definitions = programs.map((program, index) => definition(`d${String(index + 1)}`, program));
  const scenario = { kind: "populationScenario", id: scenarioId, profile: "bpmn-2.0.2", definitions, steps };
  return runPopulation(programs, scenario, steps.map((step) => JSON.stringify(step))) as Json;
};

export const resolutions = (result: Json): unknown[] => (result.steps as Json[]).map((step) => step.resolution);

export const begin = (definitionRef: string, instanceId: string): Json =>
  ({ kind: "instance", definitionRef, instanceId, stimulus: { kind: "start", commandId: `start-${instanceId}`, instanceId, variables: [] } });
const sig = { signalRef: { id: "Sig" } };
export const send = (commandId: string, over: Json = {}): Json => ({ kind: "broadcast", commandId, address: sig, variables: [], at: 100, ...over });
export const occurrence = (processInstanceId: string, elementId: string): Json => ({ processInstanceId, elementId, activation: 1 });
export const delivered = (processInstanceId: string, elementId: string): Json => ({ kind: "delivered", target: occurrence(processInstanceId, elementId) });

export const conditional = { conditionalStart: "submittedContext", evaluator: "juel", conditionalRetrigger: "eachWrite" };

/** A Conditional trigger on `${<name> >= 1000}`, or on `${<name>}` alone when `threshold` is false. */
export const condition = (name: string, threshold = true): Json => {
  const read = { identifier: { name } };
  const predicate = threshold
    ? juel(read, { integer: { digits: "1000" } }, { binary: { payload: { op: "ge", left: 0, right: 1 } } })
    : juel(read);
  return { condition: { payload: { condition: predicate, variableName: null, variableEvents: [] } } };
};

/**
 * `key`'s process: root starts `starts` (identifier and trigger, the first replacing `S` and taking its flow `f1`), each
 * leading to a User Task.
 */
export const processModel = (key: string, starts: readonly (readonly [string, Json | null])[]): Json => {
  const [first, ...rest] = starts;
  const firstId = first?.[0] ?? "S";
  const replaced = replace(replace(base(), "S", start(firstId, first?.[1] ?? null)), "T", activity("T", userWork()));
  let program = withOptions({ ...replaced, flows: (replaced.flows as Json[]).map((entry) => (entry.id === "f1" ? { ...entry, source: firstId } : entry)) },
    conditional);
  for (const [index, [id, trigger]] of rest.entries()) program = withFlows(append(program, start(id, trigger)), flow(`g${String(index)}`, id, "T"));
  const shaped = wired(program);
  return { ...shaped, identity: { ...(shaped.identity as Json), processId: key, sourceSha256: `${key}-sha` } };
};

export const integer = (value: number): Json => ({ kind: "integer", value });
export const evaluate = (commandId: string, variables: readonly Json[], over: Json = {}): Json =>
  ({ kind: "evaluateConditions", commandId, variables, at: 5_000, ...over });
export const amount = (value: number): Json[] => [{ name: "amount", value: integer(value) }];
/** The `started` entry of a Conditional start that `commandId` evaluated true. */
export const conditionStarted = (commandId: string, deploymentId: number, startEvent: string): Json => ({
  kind: "started", instanceId: `start:${String(commandId.length)}:${commandId}:1:${String(deploymentId)}:${String(startEvent.length)}:${startEvent}`,
  deploymentId, version: 1, startEvent,
});
