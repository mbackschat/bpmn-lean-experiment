/**
 * A population on the stand-in for Temporal one of whose Activities fails for good when a test says so, and one instance of
 * it, for the tests of an ingress that stands.
 */
import assert from "node:assert/strict";

import { ApplicationFailure } from "@temporalio/activity";

import type { HostConfig } from "../../src/host-contract.ts";
import type { PopulationActivities } from "../../src/population-contract.ts";
import type { JsonValue } from "../../src/port.ts";
import { TemporalStandIn, inOrder } from "../temporal-stand-in.ts";
import { boundarySequence } from "./boundary-sequence.ts";
import { createdIngress } from "./created-ingress.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../../dist/${module}.js`, import.meta.url).href);
const workflows = { ...await load("workflows") as object } as ConstructorParameters<typeof TemporalStandIn>[0]["workflows"];
const { createHostActivities } = await load("activities") as typeof import("../../src/activities.ts");
// PROBE: an instance stands in the parts of the names it waits for, and no longer in the registry.
const { createIntakeActivities, createIntakeLocalActivities } = await load("intake-activities") as typeof import("../../src/intake-activities.ts");
const { PopulationClient, ProcessClient } = await load("client") as typeof import("../../src/client.ts");
const { populationIngressWorkflowId } = await load("population-address") as typeof import("../../src/population-address.ts");
const { registryCapacity } = await load("population-registry") as typeof import("../../src/population-registry.ts");
// A scan reads every registry shard, one after another; one is enough for one instance.
Object.assign(registryCapacity, { shards: 1 });

export const config: HostConfig = { scheduling: "external" as HostConfig["scheduling"], historyEventBudget: null };
export const ingressId = populationIngressWorkflowId("P");
/** Takes the Message `M` at its task `H1` any number of times, and opens a task `OnH1M` for each. */
export const program = await boundarySequence("message", false, ["H1", ["M"]]);

type Name = keyof PopulationActivities;

/** What an Activity makes of a request the service refuses as invalid (`failingForGood`, `temporal-identifiers.test.ts`). */
const invalid = () => ApplicationFailure.create({ message: "broken", type: "TemporalInvalidArgument" });

/** The host on the stand-in, whose Activity `name` fails for good from `breaks(name)` until `mends()`, `late` once it did its work. */
export async function hosted() {
  let broken: { readonly name: Name; readonly late: boolean } | null = null;
  let failures = 0;
  let lastFailure = "";
  const timed = new Set<Name>();
  /** `attempt` of the Activity `name`, which the server ends after its minute if `name` is `timed`; the stand-in ends none (`temporal-stand-in.ts`). */
  const withinItsTime = async <T>(name: string, attempt: Promise<T>): Promise<T> => {
    if (!timed.has(name as Name)) return await attempt;
    let over = (): void => undefined;
    const ended = new Promise<never>((_, reject) => { over = temporal.after(60_000, name, `the time of ${name} is over`, () => { reject(new Error("the attempt's time is over")); }); });
    return await Promise.race([attempt, ended]).finally(() => { over(); });
  };
  const before = new Map<string, (request: unknown) => void>();
  const real = createHostActivities({ effects: async () => { throw new Error("no effect runs"); }, scriptTimeoutMs: 1_000 });
  const breakable = Object.fromEntries(Object.entries(real).map(([name, activity]) => [name, async (...given: unknown[]) => {
    const first = before.get(name);
    before.delete(name);
    first?.(given[0]);
    const answered = broken?.name === name && !broken.late ? undefined : await withinItsTime(name, (activity as (...args: unknown[]) => Promise<unknown>)(...given))
      .catch((error: unknown) => { lastFailure = `${name}: ${error instanceof Error ? error.message : String(error)}`; throw error; });
    if (broken?.name !== name) return answered;
    failures += 1;
    throw invalid();
  }]));
  const temporal = new TemporalStandIn({ workflows, scheduler: inOrder, activities: { ...createIntakeActivities(undefined, false), ...createIntakeLocalActivities(), ...breakable } as unknown as ConstructorParameters<typeof TemporalStandIn>[0]["activities"] });
  const [processes, population] = [new ProcessClient(temporal.client(), "q"), new PopulationClient(temporal.client(), "P", config)];
  createdIngress(temporal, config);
  const calling = <T>(call: () => Promise<T>) => {
    const told: { answer?: T; error?: unknown; settled: boolean } = { settled: false };
    void temporal.as("a client", call).then((answer) => { Object.assign(told, { answer, settled: true }); },
      (error: unknown) => { Object.assign(told, { error, settled: true }); });
    return told;
  };
  /** What a call is told while no time passes but what `patient` lets pass. */
  const settled = async <T>(told: ReturnType<typeof calling<T>>, patient = false): Promise<T> => {
    assert.ok(await temporal.settle(() => told.settled, { patient, limit: 5_000 }), `no answer: ${temporal.history.slice(-3).join("; ")}`);
    if (told.error !== undefined) throw told.error;
    return told.answer as T;
  };
  const deploying = (request: string, deployed = program) => calling(() => population.registerDeployment({ deploymentRequestId: request, label: null, digest: request, program: deployed }));
  const publishing = (commandId: string, name = "M") => calling(() => population.command("publish", { commandId, address: { name }, criteria: [], variables: [], mode: "any" }));
  const starting = (workflowId = "One", started = program, deploymentId = 1) => calling(() => processes.start({ workflowId, program: started, config, population: { population: "P", deploymentId },
    start: { kind: "start", commandId: "start", instanceId: workflowId, variables: [] } }));
  return {
    temporal, population, settled, calling, deploying, publishing, starting, failures: () => failures,
    /** How the last attempt ended that failed by itself, as an operator reads it at a pending Activity. */
    lastFailure: () => lastFailure,
    breaks: (name: Name, late = false) => { broken = { name, late }; },
    mends: () => { broken = null; },
    /** Ends each further attempt of the Activity `name` after a minute, as the server does. */
    ends: (name: Name) => { timed.add(name); },
    /** Has `happens` happen right before the next attempt of the Activity `name`. */
    before: (name: Name, happens: (request: unknown) => void) => { before.set(name, happens); },
    /** Lets time pass until the Activity has failed `count` times in all, and everything that needs no time after it. */
    failed: async (count: number) => {
      assert.ok(await temporal.settle(() => failures >= count, { limit: 5_000 }));
      await temporal.settle(() => false, { patient: false });
    },
    run: () => temporal.run(ingressId)!,
    /** How many Messages the instance took. */
    took: () => (JSON.parse((temporal.peek("One", "hostView", 0) as { readonly text: string }).text) as
      { readonly view: { readonly openWaits: readonly { readonly id: { readonly elementId: string } }[] } }).view.openWaits.filter(({ id }) => id.elementId === "OnH1M").length,
  };
}

/** The host with one instance, which waits at `H1`. */
export async function withInstance() {
  const host = await hosted();
  assert.ok("deploymentId" in await host.settled(host.deploying("first"), true));
  assert.equal((await host.settled(host.starting(), true)).outcome, "committed");
  return host;
}
