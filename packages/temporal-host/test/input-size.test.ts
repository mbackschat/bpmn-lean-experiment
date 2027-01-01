/**
 * What a caller sends is measured twice by one rule (`oversized`): by its client before anything is sent, and by the Workflow
 * before it reads it. Temporal Server 1.31.2 ends a Workflow whose Worker's answer passes 4 MiB, and that answer repeats
 * every Update that came with the Task, a refused one too; so an input too large must not arrive at all. The compiled Workflows
 * and clients run on the stand-in for Temporal, past whose client each Workflow is asked as well.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { ApplicationFailure, WorkflowUpdateFailedError } from "@temporalio/client";

import type { HoldRelease, HostConfig } from "../src/host-contract.ts";
import type { JsonValue } from "../src/port.ts";
import { boundarySequence } from "./fixtures/boundary-sequence.ts";
import { createdIngress } from "./fixtures/created-ingress.ts";
import { TemporalStandIn, inOrder } from "./temporal-stand-in.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const workflows = { ...await load("workflows") as object } as ConstructorParameters<typeof TemporalStandIn>[0]["workflows"];
const { createHostActivities } = await load("activities") as typeof import("../src/activities.ts");
const { PopulationClient, ProcessClient } = await load("client") as typeof import("../src/client.ts");
const { PopulationGoneError } = await load("population-gone") as typeof import("../src/population-gone.ts");
const { canonicalBytes, chainCapacity } = await load("capacity") as typeof import("../src/capacity.ts");
const { createMemoryProcessHost } = await load("memory-host") as typeof import("../src/memory-host.ts");
const { registrationRefusedForGood } = await load("not-taken") as typeof import("../src/not-taken.ts");
const { populationCapacity } = await load("population") as typeof import("../src/population.ts");
const { populationIngressWorkflowId } = await load("population-address") as typeof import("../src/population-address.ts");

const program = await boundarySequence("message", true, ["T1", []], ["T2", []]);
const external: HostConfig = { scheduling: "external" as HostConfig["scheduling"], historyEventBudget: null };
const start = { kind: "start", commandId: "start", instanceId: "W", variables: [] };
const request = { workflowId: "W", program, config: external, start };
const ingressId = populationIngressWorkflowId("P");

/** The instance `W` and the population `P`, neither of which is there when `bare`. */
async function hosted({ bare = false } = {}) {
  const temporal = new TemporalStandIn({ workflows, scheduler: inOrder,
    activities: createHostActivities({ effects: async () => { throw new Error("no effect runs"); }, scriptTimeoutMs: 1_000 }) as unknown as ConstructorParameters<typeof TemporalStandIn>[0]["activities"] });
  let callers = 0;
  const ask = async <T>(call: () => Promise<T>): Promise<T> => {
    callers += 1;
    const asked = temporal.as(`client ${String(callers)}`, call);
    let settled = false;
    void asked.then(() => { settled = true; }, () => { settled = true; });
    await temporal.settle(() => settled, { limit: 2_000 });
    return asked;
  };
  const instances = new ProcessClient(temporal.client(), "q");
  const population = new PopulationClient(temporal.client(), "P", external);
  if (!bare) {
    createdIngress(temporal, external);
    assert.equal((await ask(() => instances.start(request))).outcome, "committed");
    await temporal.settle();
  }
  /** The code with which the Workflow itself refuses the Update `name`, sent past the client; `null` when it took it. */
  const refusedThere = (workflowId: string, name: string, argument: unknown): Promise<string | null> =>
    ask(() => temporal.client().workflow.getHandle(workflowId).executeUpdate(name, { args: [argument] })).then(
      (answer) => (answer as { readonly refused?: string } | null)?.refused ?? null, (error: unknown) => {
        if (error instanceof WorkflowUpdateFailedError && error.cause instanceof ApplicationFailure) return error.cause.message;
        throw error;
      });
  /**
   * What `call` is answered, and whether anything but a look at a Workflow was sent for it: its description, or the Queries whether a
   * deployment request of that identifier is recorded, which carry nothing else of the request.
   */
  const watched = async <T>(call: () => Promise<T>) => {
    const before = temporal.history.length;
    const answer = await ask(call);
    return { answer, sent: temporal.history.slice(before).filter((label) => !/^(?:answer of )?(?:describe|keyShardRequest\?|populationShard\?)/u.test(label)) };
  };
  return { temporal, ask, instances, population, refusedThere, watched };
}

/** `make` of a text that brings `measured` of it to exactly `bytes`; each character of `fill` takes `width` bytes in JSON. */
function sized<T>(bytes: number, make: (text: string) => T, measured: (made: T) => unknown, fill = "x", width = 1): T {
  const room = bytes - canonicalBytes(measured(make("")));
  const made = make(fill.repeat(Math.floor(room / width)) + "x".repeat(room % width));
  assert.equal(canonicalBytes(measured(made)), bytes);
  return made;
}
const whole = <T>(value: T): T => value;

const stimulus = (text: string) => ({ kind: "command", commandId: "c", text });
const release = (text: string): HoldRelease => ({ life: text, number: 1, occurrence: { processInstanceId: "W", elementId: "T1", activation: 1 }, commandId: "r" });
const broadcast = (text: string) => ({ kind: "broadcast", commandId: "b", address: { kind: "named", name: "S" }, variables: [], text });
const deployment = { deploymentRequestId: "d", label: null as JsonValue, digest: "d", program: {} as JsonValue };
type Hosted = Awaited<ReturnType<typeof hosted>>;
const codeOf = (answer: object): unknown => "refused" in answer ? answer.refused : "code" in answer ? answer.code : null;

/** Each call of a client that carries a caller's content: the part that is measured, its bound and code, and the same content sent past the client. */
const operations = ([
  ...(["command", "deliver", "timerFire", "effectResult"] as const).map((operation) => ({
    name: `an instance's ${operation}`, bytes: chainCapacity.stimulusBytes, code: "host.capacity.stimulus", make: stimulus, measured: whole,
    call: ({ instances }: Hosted, value: never) => instances[operation]("W", value), update: ["W", operation] as const, argument: whole,
  })),
  { name: "a release", bytes: chainCapacity.stimulusBytes, code: "host.capacity.stimulus", make: release, measured: whole,
    call: ({ instances }, value) => instances.release("W", value, Infinity), update: ["W", "releaseHold"], argument: whole },
  { name: "a population command", bytes: chainCapacity.stimulusBytes, code: "host.capacity.stimulus", make: broadcast, measured: whole,
    call: ({ population }, value) => population.command("broadcast", value), update: [ingressId, "command"],
    argument: (command: object) => ({ config: external, commandId: "b", kind: "broadcast", command, digest: "b" }) },
  { name: "a command submitted once", bytes: chainCapacity.stimulusBytes, code: "host.capacity.stimulus", make: broadcast, measured: whole,
    call: ({ population }, value) => population.submit("broadcast", value), update: null, argument: whole },
  { name: "a deployment's program", bytes: chainCapacity.programBytes, code: "host.capacity.program",
    make: (text: string) => ({ ...deployment, program: text }), measured: ({ program: sent }: { readonly program: unknown }) => sent,
    call: ({ population }, value) => population.registerDeployment(value), update: [ingressId, "registerDeployment"],
    argument: (sent: object) => ({ ...sent, config: external }) },
  { name: "a deployment's label", bytes: chainCapacity.stimulusBytes, code: "host.capacity.stimulus",
    make: (text: string) => ({ ...deployment, label: text }), measured: ({ label }: { readonly label: unknown }) => label,
    call: ({ population }, value) => population.registerDeployment(value), update: [ingressId, "registerDeployment"],
    argument: (sent: object) => ({ ...sent, config: external }) },
  { name: "a deployment's label with what its program was assembled for", bytes: chainCapacity.stimulusBytes, code: "host.capacity.stimulus",
    make: (text: string) => ({ ...deployment, assembledFor: { deploymentId: 1, versions: [], called: [[text, 1]] } }),
    measured: ({ label, assembledFor }: { readonly label: unknown; readonly assembledFor: unknown }) => ({ label, assembledFor }),
    call: ({ population }, value) => population.registerDeployment(value), update: [ingressId, "registerDeployment"],
    argument: (sent: object) => ({ ...sent, config: external }) },
] as const satisfies readonly Operation[]) as readonly Operation[];
interface Operation {
  readonly name: string;
  readonly bytes: number;
  readonly code: string;
  readonly make: (text: string) => object;
  readonly measured: (made: never) => unknown;
  readonly call: (host: Hosted, value: never) => Promise<object>;
  /** The Workflow and the Update that the client sends the content as, `null` for one that stands in the list already. */
  readonly update: readonly [workflowId: string, name: string] | null;
  readonly argument: (made: never) => unknown;
}

for (const { name, bytes, code, make, measured, call, update, argument } of operations) {
  test(`${name} a byte over its bound is refused before it is sent, as its Workflow refuses it, and one at the bound is sent`, async () => {
    const host = await hosted();
    // A control character is one in the text and six bytes in JSON, which is what travels.
    for (const [fill, width] of [["x", 1], ["\u0001", 6], ["é", 2]] as const) {
      const over = sized(bytes + 1, make, measured as (made: object) => unknown, fill, width) as never;
      const { answer, sent } = await host.watched(() => call(host, over));
      assert.equal(codeOf(answer), code);
      assert.deepEqual(sent, [], "nothing was sent");
      if (update?.[1] === "registerDeployment") assert.ok(registrationRefusedForGood(code), "no repeat of the registration is taken");
      if (update !== null) assert.equal(await host.refusedThere(...update, argument(over)), code, "the Workflow says the same");
      const fits = sized(bytes, make, measured as (made: object) => unknown, fill, width) as never;
      const taken = await host.watched(() => call(host, fits));
      assert.notEqual(codeOf(taken.answer), code);
      assert.ok(taken.sent.length > 0, "one at the bound is sent");
      if (update !== null) assert.notEqual(await host.refusedThere(...update, argument(fits)), code);
    }
  });
}

test("a deployment whose identifier or digest is over its bound is refused before it is sent, as its ingress refuses it", async () => {
  const host = await hosted();
  for (const [over, code] of [
    [{ deploymentRequestId: "d".repeat(populationCapacity.deploymentRequestIdBytes + 1) }, "host.population.deploymentRequestIdBound"],
    [{ digest: "d".repeat(populationCapacity.deploymentDigestBytes + 1) }, "host.population.deploymentDigestBound"],
  ] as const) {
    const { answer, sent } = await host.watched(() => host.population.registerDeployment({ ...deployment, ...over }));
    assert.deepEqual([answer, sent], [{ refused: code }, []]);
    assert.ok(registrationRefusedForGood(code));
    assert.equal(await host.refusedThere(ingressId, "registerDeployment", { ...deployment, ...over, config: external }), code);
  }
});

// The digest is that of the version's own program, so the same version can come again with a larger label or a called process that grew.
test("a deployment that is registered is told so beside the refusal of a repeat over its bound, over Temporal as in memory", async () => {
  const { population, watched, ask, temporal } = await hosted();
  const memory = createMemoryProcessHost({ taskQueue: "q", now: () => 0 }).createPopulation("P", external);
  const registered = { ...deployment, program };
  const first = await ask(() => population.registerDeployment(registered));
  assert.ok("deploymentId" in first, JSON.stringify(first));
  const inMemory = await memory.registerDeployment(registered);
  for (const [over, code] of [
    [{ label: "x".repeat(chainCapacity.stimulusBytes) }, "host.capacity.stimulus"],
    [{ program: "x".repeat(chainCapacity.programBytes) }, "host.capacity.program"],
  ] as const) {
    const { answer, sent } = await watched(() => population.registerDeployment({ ...registered, ...over }));
    assert.deepEqual(answer, { refused: code, earlier: first });
    assert.ok(!sent.some((label) => label.includes("registerDeployment")), sent.join("; "));
    assert.deepEqual(await memory.registerDeployment({ ...registered, ...over }), { refused: code, earlier: inMemory });
    for (const other of [{ digest: "another" }, { deploymentRequestId: "new" }]) {
      assert.deepEqual(await ask(() => population.registerDeployment({ ...registered, ...over, ...other })), { refused: code });
      assert.deepEqual(await memory.registerDeployment({ ...registered, ...over, ...other }), { refused: code });
    }
  }
  // Its key shard outlives the ingress, and answers for no population that ended.
  temporal.terminate(ingressId);
  await assert.rejects(ask(() => population.registerDeployment({ ...registered, label: "x".repeat(chainCapacity.stimulusBytes) })), PopulationGoneError);
});

test("a start whose stimulus or program is over its bound is refused before it is sent and takes no Workflow ID, and one under a taken ID hears that", async () => {
  const { instances, watched, ask } = await hosted({ bare: true });
  const memory = createMemoryProcessHost({ taskQueue: "q", now: () => 0 });
  for (const [over, code] of [
    [{ start: sized(chainCapacity.startBytes + 1, (text) => ({ ...start, text }), whole) }, "host.capacity.start"],
    [{ program: "x".repeat(chainCapacity.programBytes - 1) }, "host.capacity.program"],
  ] as const) {
    assert.deepEqual(await memory.start({ ...request, ...over }), { outcome: "rejected", code, revision: null });
    const { answer, sent } = await watched(() => instances.start({ ...request, ...over }));
    assert.deepEqual([answer, sent], [{ outcome: "rejected", code, revision: null }, []]);
  }
  assert.equal((await ask(() => instances.start(request))).outcome, "committed", "the ID is free");
  assert.equal((await memory.start(request)).outcome, "committed", "and so it is in memory");
  assert.equal((await memory.start({ ...request, program: "x".repeat(chainCapacity.programBytes) })).code, "workflow-already-started");
  const again = await watched(() => instances.start({ ...request, program: "x".repeat(chainCapacity.programBytes) }));
  assert.equal(again.answer.code, "workflow-already-started");
});

test("an input over its bound hears first that its instance is closed or unknown, or that its population is gone", async () => {
  const over = sized(chainCapacity.stimulusBytes + 1, stimulus, whole);
  const { instances, ask } = await hosted();
  const cancelled = { kind: "cancelInstance", commandId: "cancel", processInstanceId: "W", externallyTerminated: true };
  assert.equal((await ask(() => instances.command("W", cancelled))).outcome, "committed");
  assert.equal((await ask(() => instances.command("W", over))).code, "workflow-closed");
  assert.equal((await ask(() => instances.command("nobody", over))).code, "workflow-unknown");
  const bare = await hosted({ bare: true });
  await assert.rejects(bare.ask(() => bare.population.command("broadcast", sized(chainCapacity.stimulusBytes + 1, broadcast, whole))), PopulationGoneError);
  await assert.rejects(bare.ask(() => bare.population.registerDeployment({ ...deployment, program: "x".repeat(chainCapacity.programBytes) })), PopulationGoneError);
});
