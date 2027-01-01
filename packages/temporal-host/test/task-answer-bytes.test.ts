/**
 * What the answer of one Workflow Task may hold, added up from the table of limits for each Workflow that others send to. Temporal
 * Server 1.31.2 takes 4 MiB of it and ends the Workflow beyond (TD-014 in the defects ledger), so whoever raises a limit
 * sees here whether the sum still fits. The answer repeats every Update that came with the Task, a
 * refused one too, and the server lets ten stand unfinished; beside them stand the requests of the Activities that the Task starts,
 * the argument of the next Run and the answer to the one Query that may wait for a Task.
 *
 * Who adds an Update to the host's protocol turns this red until it is counted at its receiver. A new field of a deployment or of a
 * population command stops the compilation of this test (`Fields`), though not its run; any other input is measured whole before it
 * is taken.
 *
 * **It cannot notice** an Activity that a Workflow starts anew, or more of one at the same time: only the Workflow's code tells which
 * leave in one Task, so whoever adds one adds it to the sums by hand. Nor does it notice an Activity's input that grows by something
 * that no limit here names. The wakes of an ingress that ends with many hand-offs waiting (`handBack`) are not in the sums, since no
 * limit of the table names how many chains wait.
 */
import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { test } from "node:test";

import { programOf } from "./fixtures/programs.ts";
import { serverPlaces } from "./temporal-stand-in.ts";
import type { HostConfig } from "../src/host-contract.ts";
import type { DeploymentRequest, PopulationCommandRequest, StartDeploymentRequest } from "../src/population-contract.ts";

const load = async <Module>(name: string): Promise<Module> => await import(new URL(`../dist/${name}.js`, import.meta.url).href) as Module;
const { canonicalBytes, chainCapacity } = await load<typeof import("../src/capacity.ts")>("capacity");
const { populationCapacity } = await load<typeof import("../src/population.ts")>("population");
const { distinctAddresses } = await load<typeof import("../src/population-registry.ts")>("population-registry");
const { addressKeyBytes, deploymentKeyRecordBytes } = await load<typeof import("../src/population-fence.ts")>("population-fence");
const protocol = await load<typeof import("../src/protocol.ts")>("protocol");
const { createMemoryProcessHost } = await load<typeof import("../src/memory-host.ts")>("memory-host");

const KiB = 1_024;
const taken = 4 * KiB * KiB;
/** What an Update or an Activity takes beside its content: names, identifiers, timeouts and the payload's metadata. */
const frame = 1 * KiB;
const framed = (bytes: number): number => bytes + frame;
const { programBytes, stimulusBytes, continuationBytes, queryBytes, effectRequestBytes, pendingActivities, cancellationPublicationBytes, stateBytes } = chainCapacity;

/** The most that each field of `T` takes, none forgotten. */
type Fields<T> = { readonly [Field in keyof Required<T>]: number };
const together = <T>(fields: Fields<T>): number => framed(Object.values<number>(fields).reduce((sum, bytes) => sum + bytes, 0));
/** `characters` of a text, each of which JSON may write as six bytes. */
const text = (characters: number): number => 6 * characters;
const configBytes = 128;
/** What holds identifiers and numbers alone: an instance's and a command's identifier of 1,024 characters, and Workflow IDs of 1,000 bytes. */
const namesBytes = 16 * KiB;

const requestNames = { deploymentRequestId: text(populationCapacity.deploymentRequestIdBytes), digest: text(populationCapacity.deploymentDigestBytes), config: configBytes };
/** The label has one limit with what the program was assembled for. */
const deploymentBytes = together<DeploymentRequest>({ ...requestNames, program: programBytes, label: stimulusBytes, assembledFor: 0 });
const commandBytes = together<PopulationCommandRequest>({ command: stimulusBytes, commandId: text(KiB), kind: 64, digest: 128, config: configBytes });
/** The program's summary is no longer than the program. */
const startDeploymentBytes = together<StartDeploymentRequest>({ population: 128, deploymentId: 16, label: stimulusBytes, program: programBytes, summary: programBytes });
/** The most one registration may take, so that one in its Update and in its shard's Activity takes no more than a deployment's request. */
const registrationBytes = Math.floor((deploymentBytes - 2 * frame) / 2);
/** A registration without an address, at the widest identifiers: Temporal's 1,000 bytes and 1,024 control characters. */
const unaddressedBytes = canonicalBytes({ workflowId: "w".repeat(1_000), processInstanceId: "\u0001".repeat(1_024),
  deploymentId: populationCapacity.deployments, revision: Number.MAX_SAFE_INTEGER, addresses: [] });

/**
 * What each Update of the protocol brings its receiver at most. A delivery is judged by its receiver and adds a target to a command
 * within its limit, but only one is under way to an instance, and the sums have room for that.
 */
const updates = {
  ingress: { registerDeploymentUpdate: deploymentBytes, populationCommandUpdate: commandBytes, registrationVerdictUpdate: framed(namesBytes),
    populationEmitUpdate: framed(namesBytes), /** With the Activity that hands it to its shard. */ populationRegisterUpdate: 2 * framed(registrationBytes) },
  instance: { commandUpdate: framed(stimulusBytes), deliverUpdate: framed(stimulusBytes), timerFireUpdate: framed(stimulusBytes),
    effectResultUpdate: framed(stimulusBytes), releaseHoldUpdate: framed(stimulusBytes), populationDeliverUpdate: framed(stimulusBytes),
    settleUpdate: frame, populationStartedUpdate: framed(namesBytes),
    /** The revisions of hand-offs that stand in the carried argument, each there in many more bytes. */ emitWakeUpdate: framed(stimulusBytes) },
  registryShard: { registryRegisterUpdate: framed(registrationBytes), openShardUpdate: framed(namesBytes) },
  keyShard: { keyShardWriteUpdate: framed(deploymentKeyRecordBytes), openShardUpdate: framed(namesBytes) },
  timerDriver: { timerOrderUpdate: framed(namesBytes) },
} as const;
test("every Update of the host's protocol is counted at its receiver", () => {
  const defined = Object.entries<unknown>(protocol).filter(([, exported]) => (exported as { readonly type?: unknown }).type === "update").map(([name]) => name);
  assert.ok(defined.length > 0);
  assert.deepEqual([...new Set(Object.values(updates).flatMap((receiver) => Object.keys(receiver)))].sort(), defined.sort());
});
/** What the Updates in all the places of `receiver` take, whoever sent them. */
const arrived = (receiver: keyof typeof updates, places = serverPlaces): number => places * Math.max(...Object.values<number>(updates[receiver]));

const sums = {
  /**
   * Two of its Updates are deployments whose programs it has judged at once, one is a deployment that it starts, with the summary of
   * the program, which is no longer than that. Its main loop does one thing at a time, of which recording an answer takes most.
   */
  "the ingress that deploys": arrived("ingress", serverPlaces - 1) + populationCapacity.deploymentsJudged * framed(programBytes) +
    startDeploymentBytes + framed(queryBytes) + queryBytes,
  "the ingress that continues as new": arrived("ingress") + framed(continuationBytes) + queryBytes,
  /** What an answer hands the population, its Signals and its waits, stands in the carried argument too, and so do the waits an Activity registers. */
  "an instance that starts all its service work": arrived("instance") + pendingActivities * framed(effectRequestBytes) +
    2 * framed(continuationBytes) + queryBytes,
  "an instance that continues as new": arrived("instance") + 2 * framed(continuationBytes) + queryBytes,
  /** It starts no service work any more. */
  "an instance that was cancelled": arrived("instance") + 2 * framed(continuationBytes) + cancellationPublicationBytes,
  "a registry shard": arrived("registryShard") + framed(continuationBytes) + queryBytes,
  "a key shard": arrived("keyShard") + framed(continuationBytes) + queryBytes,
  "a Timer's driver": arrived("timerDriver") + framed(continuationBytes) + queryBytes,
};

for (const [receiver, bytes] of Object.entries(sums)) {
  test(`all that one Workflow Task of ${receiver} may send stays within 4 MiB`, () => {
    assert.ok(bytes <= taken, `${String(Math.ceil(bytes / KiB))} KiB of ${String(taken / KiB)}`);
  });
}

const { relationships } = (JSON.parse(await readFile(new URL("../../../profiles/cibseven-2.2.0/profile.json", import.meta.url), "utf8")) as
  { readonly bpmn: { readonly relationships: readonly string[] } }).bpmn;
const config: HostConfig = { scheduling: "external" as HostConfig["scheduling"], historyEventBudget: null };
type Kind = "message" | "signal";
const defined = (kind: Kind, id: string): string => `<${kind}EventDefinition id="e${id}" ${kind}Ref="m${id}"/>`;
const flow = (id: string, from: string, to: string): string => `<sequenceFlow id="${id}" sourceRef="${from}" targetRef="${to}"/>`;
const atTask = `${flow("f", "S", "T")}<userTask id="T"/>`;
/** Each way in which an instance waits for a Message or a Signal: what stands once, what stands for each wait, and the kinds that wait so. */
const ways: Readonly<Record<string, readonly [once: string, each: (kind: Kind, id: string) => string, kinds?: readonly Kind[]]>> = {
  "after an event-based gateway": [`${flow("f", "S", "G")}<eventBasedGateway id="G"/>`,
    (kind, id) => `${flow(`g${id}`, "G", `C${id}`)}<intermediateCatchEvent id="C${id}">${defined(kind, id)}</intermediateCatchEvent>`],
  "at the boundary of a task": [atTask, (kind, id) => `<boundaryEvent id="C${id}" attachedToRef="T">${defined(kind, id)}</boundaryEvent>`],
  "at the start of an event sub-process": [atTask,
    (kind, id) => `<subProcess id="X${id}" triggeredByEvent="true"><startEvent id="C${id}">${defined(kind, id)}</startEvent></subProcess>`],
  "at a catch event": ["", (kind, id) => `${flow(`f${id}`, "S", `C${id}`)}<intermediateCatchEvent id="C${id}">${defined(kind, id)}</intermediateCatchEvent>`],
  "at a receive task": ["", (_kind, id) => `${flow(`f${id}`, "S", `C${id}`)}<receiveTask id="C${id}" messageRef="m${id}"/>`, ["message"]],
};

/** The bytes of state of an instance that waits in `way` for `count` Messages or Signals, every name as short as it can be. */
async function waiting([once, each]: (typeof ways)[string], kind: Kind, count: number): Promise<number> {
  const ids = Array.from({ length: count }, (_, index) => index.toString(36));
  const program = await programOf(new TextEncoder().encode('<?xml version="1.0" encoding="UTF-8"?><definitions xmlns="http://www.omg.org/spec/BPMN/20100524/MODEL" id="D" targetNamespace="u">' +
    ids.map((id) => `<${kind} id="m${id}" name="n${id}"/>`).join("") +
    `<process id="P" isExecutable="true"><startEvent id="S"/>${once}${ids.map((id) => each(kind, id)).join("")}</process></definitions>`), relationships);
  const host = createMemoryProcessHost({ taskQueue: "q", now: () => 0 });
  const started = await host.start({ workflowId: "W", program, config, start: { kind: "start", commandId: "s", instanceId: "W", variables: [] } });
  assert.deepEqual([started.outcome, started.code], ["committed", null]);
  assert.equal(distinctAddresses((await host.hostView("W")).view?.addresses ?? []).length, count, "each wait has an address of its own");
  return canonicalBytes(await host.state("W"));
}

/**
 * No limit counts the waits of an instance. Each stands in its state with its own record, though, and the state has a limit, so a
 * registration keeps within the sums above while no wait takes less of the state than this. The test
 * asks for what the sums need and no more: the least there is was 483 bytes, of an event sub-process with a Signal start (measured
 * 2027-01-01), which makes the widest registration about 62 KB.
 */
const leastWaitBytes = Math.ceil(stateBytes * addressKeyBytes / (registrationBytes - unaddressedBytes));
test(`a wait for a Message or a Signal takes at least ${String(leastWaitBytes)} bytes of its instance's state, wherever it stands`, async () => {
  for (const [name, way] of Object.entries(ways)) {
    for (const kind of way[2] ?? ["message", "signal"]) {
      const each = (await waiting(way, kind, 30) - await waiting(way, kind, 10)) / 20;
      assert.ok(each >= leastWaitBytes, `a ${kind} ${name} takes ${String(each)} bytes`);
    }
  }
});
