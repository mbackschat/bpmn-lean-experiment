/**
 * A population on the stand-in for Temporal (`temporal-stand-in.ts`), its compiled Workflows, Activities and clients, with
 * two instances whose Workflows a test closes, breaks or holds up: `R`, which throws a Signal at each step, and `L`, which
 * listens to it (`closed-receiver.ts`).
 */
import assert from "node:assert/strict";

import type { HostConfig } from "../../src/host-contract.ts";
import type { CommandAnswer, PopulationRefusal } from "../../src/population-contract.ts";
import type { KeyedRegistration, RegistrationRefusalCode, RegistrationVerdict } from "../../src/population-registry.ts";
import type { JsonValue } from "../../src/port.ts";
import { TemporalStandIn, inOrder, type Move } from "../temporal-stand-in.ts";
import { startedBy } from "./boundary-sequence.ts";
import { listener, receiver } from "./closed-receiver.ts";
import { createdIngress } from "./created-ingress.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../../dist/${module}.js`, import.meta.url).href);
const workflows = { ...await load("workflows") as object } as ConstructorParameters<typeof TemporalStandIn>[0]["workflows"];
const { createHostActivities } = await load("activities") as typeof import("../../src/activities.ts");
const { ProcessClient, PopulationClient } = await load("client") as typeof import("../../src/client.ts");
const { inputUpdateId, processInstanceWorkflowId } = await load("population-address") as typeof import("../../src/population-address.ts");

const external: HostConfig = { scheduling: "external" as HostConfig["scheduling"], historyEventBudget: null };

/** The Process an instance runs: `receiver` or `listener`. */
export type Role = "R" | "L";

export const chainOf = (instanceId: string): string => processInstanceWorkflowId("P", instanceId);

/** A registration as a registry shard answered it: its chain, its revision, how many addresses it held and the verdict. */
type AtShard = readonly [workflowId: string, revision: number, addresses: number, verdict: RegistrationVerdict];

/**
 * A population with the instance `R` of `asReceiver` and `L` of `listener`; `registering` stands for what `R`'s registration
 * does from now on, `refusing` for the refusal a shard gives one, or for how long it takes, and what `held` names happens only once nothing else can.
 * `atShard` tells of every registration the ingress brought to a shard. Under a durable `config` service steps run, those
 * on the Task Queues `unserved` without a Worker.
 */
export async function hosted(asReceiver: JsonValue = receiver, { config = external, unserved = [] }: { readonly config?: HostConfig; readonly unserved?: readonly string[] } = {}) {
  let registering: ((make: () => Promise<RegistrationVerdict>) => Promise<RegistrationVerdict>) | null = null;
  let refusing: (registration: KeyedRegistration) => RegistrationRefusalCode | null | Promise<RegistrationRefusalCode | null> = () => null;
  const atShard: AtShard[] = [];
  let rolling: string | null = null;
  let held: (move: Move) => boolean = () => false;
  let lost: (move: Move) => boolean = () => false;
  const pick = (open: readonly Move[]): number => {
    const free = open.findIndex((move) => !move.timer && !held(move));
    const timer = open.findIndex((move) => move.timer);
    // A caller looks after its command for ever, so its own pauses pass only once nothing is held any more.
    return free >= 0 ? free : timer < 0 || open.length > 1 && open[timer]!.actor === "a client" ? 0 : timer;
  };
  const real = createHostActivities({ effects: async () => { throw new Error("no effect runs"); }, scriptTimeoutMs: 1_000 });
  const temporal = new TemporalStandIn({ workflows, scheduler: { ...inOrder, pick, loses: (move) => lost(move), suggests: ({ actor }) => actor === rolling }, activities: { ...real,
    registerPopulation: (request: Parameters<typeof real.registerPopulation>[0]) =>
      registering !== null && request.registration.workflowId === chainOf("R") ? registering(() => real.registerPopulation(request)) : real.registerPopulation(request),
    registerAtShard: async (request: Parameters<typeof real.registerAtShard>[0]) => {
      const { registration } = request;
      const refused = await refusing(registration);
      const outcome = refused === null ? await real.registerAtShard(request) : { count: 0, keys: 0, version: 0, verdict: { kind: "refused", code: refused } as const };
      if ("verdict" in outcome) atShard.push([registration.workflowId, registration.revision, registration.addresses.length, outcome.verdict]);
      return outcome;
    } } });
  for (const queue of unserved) temporal.stopPolling(queue);
  const processes = new ProcessClient(temporal.client(), "q");
  const population = new PopulationClient(temporal.client(), "P", config);
  createdIngress(temporal, config);
  const calling = <T>(call: () => Promise<T>) => {
    const told: { answer?: T; error?: unknown } = {};
    void temporal.as("a client", call).then((answer) => { told.answer = answer; }, (error: unknown) => { told.error = error; });
    return told;
  };
  /** What `call` answers within the moves an ordinary command makes, far fewer than an Activity repeated without end. */
  const answer = async <T>(told: ReturnType<typeof calling<T>>): Promise<T> => {
    await temporal.settle(() => told.answer !== undefined || told.error !== undefined, { limit: 2_000 });
    if (told.error !== undefined) throw told.error;
    return told.answer ?? assert.fail("no answer");
  };
  /** The logical time of an input, which only a caller under external scheduling states. */
  const at = (ms: number) => config.scheduling === external.scheduling ? { at: ms } : {};
  const programs = { R: [1, asReceiver], L: [2, listener] } as const;
  const starting = (instanceId: string, role: Role) => {
    const [deploymentId, program] = programs[role];
    const start = { kind: "start", commandId: "start", instanceId, ...at(1), variables: [] };
    return calling(() => processes.start({ workflowId: chainOf(instanceId), program, config, population: { population: "P", deploymentId }, start }));
  };
  const start = async (instanceId: string, role: Role) => {
    assert.equal((await answer(starting(instanceId, role))).outcome, "committed");
  };
  for (const role of ["R", "L"] as const) {
    const [deploymentId, program] = programs[role];
    const deployed = await answer(calling(() => population.registerDeployment({ deploymentRequestId: role, label: null, digest: role, program })));
    assert.equal("deploymentId" in deployed && deployed.deploymentId, deploymentId);
    await start(role, role);
  }
  /** Brings the chain of `instanceId` by what `next` causes to its second Run, before that Run's first Workflow Task. */
  const rollOver = async (instanceId: string, next: () => unknown) => {
    const chain = chainOf(instanceId);
    rolling = `task ${chain}`;
    next();
    assert.ok(await temporal.settle(() => temporal.run(chain)?.ordinal === 2, { limit: 2_000 }));
    rolling = null;
    assert.equal(temporal.run(chain)?.tasked, false);
  };
  const closeUntasked = async (instanceId: string, next: () => unknown) => {
    await rollOver(instanceId, next);
    temporal.terminate(chainOf(instanceId));
  };
  /** Starts an instance that is registered and whose chain closed before the first Workflow Task of its second Run. */
  const startUntasked = (instanceId: string, role: Role) => closeUntasked(instanceId, () => starting(instanceId, role));
  /** An Update that changes nothing, whose Workflow Task lets the chain of `instanceId` roll over. */
  const touch = (instanceId: string) => calling(() => temporal.client().workflow.getHandle(chainOf(instanceId)).executeUpdate("settle", {}));
  const publish = (commandId: string, name: string, mode = "executionsOnly", variables: readonly JsonValue[] = []) =>
    calling(() => population.command("publish", { commandId, address: { name }, criteria: [], variables, mode }));
  const broadcast = (commandId: string, name: string) =>
    calling(() => population.command("broadcast", { commandId, address: { name }, variables: [] }));
  /** A caller's delivery under the name of its content, the same at every call. */
  const deliver = (instanceId: string, elementId: string, messageId: string) => {
    const stimulus = { kind: "deliver", commandId: `deliver-${elementId}`, ...at(2_000_000), occurrence: { processInstanceId: instanceId, elementId, activation: 1 },
      trigger: { kind: "message", channel: { kind: "directMessage", messageId } } };
    return calling(() => processes.deliver(chainOf(instanceId), stimulus, inputUpdateId("deliver", stimulus)));
  };
  /** Deploys a Process that the Message `N` starts. */
  const deployStarted = async (program?: JsonValue) => {
    program ??= await startedBy("message", "N");
    const deployed = await answer(calling(() => population.registerDeployment({ deploymentRequestId: "D", label: null, digest: "D", program })));
    assert.equal("deploymentId" in deployed ? deployed.deploymentId : deployed.refused, 3);
  };
  return { atShard, temporal, population, calling, publish, broadcast, deliver, answer, start, startUntasked, closeUntasked, rollOver, touch, deployStarted,
    refuses: (by: typeof refusing) => { refusing = by; }, rolls: (actor: string | null) => { rolling = actor; },
    registers: (as: typeof registering) => { registering = as; }, holds: (moves: typeof held) => { held = moves; },
    loses: (moves: typeof lost) => { lost = moves; } };
}

export const resolutionOf = (answer: CommandAnswer | PopulationRefusal): JsonValue => "refused" in answer ? assert.fail(answer.refused) : answer.resolution;
/** What a publication did: the instance it reached, and those its Signals reached. */
export const reached = (answer: CommandAnswer | PopulationRefusal): unknown => {
  type Entry = { readonly kind: string; readonly target?: { readonly processInstanceId: string } };
  const { kind, target, cascade } = resolutionOf(answer) as Entry & { readonly cascade?: readonly Entry[] };
  return [kind, target?.processInstanceId, cascade?.map((entry) => [entry.kind, entry.target?.processInstanceId])];
};
export const waitsAt = (temporal: TemporalStandIn, instanceId: string, elementId: string): boolean => {
  const page = temporal.peek(chainOf(instanceId), "hostView", 0) as { readonly text: string } | undefined;
  return page !== undefined && (JSON.parse(page.text) as { readonly view: { readonly openWaits: readonly { readonly id: { readonly elementId: string } }[] } | null })
    .view?.openWaits.some((wait) => wait.id.elementId === elementId) === true;
};
