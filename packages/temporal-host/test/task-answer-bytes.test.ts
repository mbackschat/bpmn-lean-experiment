/**
 * What the answer of one Workflow Task may hold, added up from the table of limits for each Workflow that others send to. Temporal
 * Server 1.31.2 takes 4 MiB of it and ends the Workflow beyond (TD-014 in the defects ledger), so whoever raises a limit, or adds
 * something that a Task sends, sees here whether the sum still fits. The answer repeats every Update that came with the Task, a
 * refused one too, and the server lets ten stand unfinished; beside them stand the requests of the Activities that the Task starts,
 * the argument of the next Run and the answer to the one Query that may wait for a Task.
 *
 * The wakes of an ingress that ends with many hand-offs waiting (`handBack`) are not in the sum, since no limit of the table names
 * how many chains wait.
 */
import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { test } from "node:test";

import { programOf } from "./fixtures/programs.ts";
import { serverPlaces } from "./temporal-stand-in.ts";
import type { HostConfig } from "../src/host-contract.ts";

const load = async <Module>(name: string): Promise<Module> => await import(new URL(`../dist/${name}.js`, import.meta.url).href) as Module;
const { canonicalBytes, chainCapacity } = await load<typeof import("../src/capacity.ts")>("capacity");
const { populationCapacity } = await load<typeof import("../src/population.ts")>("population");
const { distinctAddresses } = await load<typeof import("../src/population-registry.ts")>("population-registry");
const { addressKeyBytes, deploymentKeyRecordBytes } = await load<typeof import("../src/population-fence.ts")>("population-fence");
const { createMemoryProcessHost } = await load<typeof import("../src/memory-host.ts")>("memory-host");

const KiB = 1_024;
const taken = 4 * KiB * KiB;
/** What an Update or an Activity takes beside its content: names, identifiers, timeouts and the payload's metadata. */
const frame = 1 * KiB;
const framed = (bytes: number): number => bytes + frame;
const { programBytes, startBytes, stimulusBytes, continuationBytes, queryBytes, effectRequestBytes, pendingActivities, cancellationPublicationBytes, stateBytes } = chainCapacity;

/** A deployment's request: the program, its label with what it was assembled for, its identifier and digest. */
const deploymentBytes = framed(programBytes + stimulusBytes);
/** The most one registration may take, so that one in its Update and in its shard's Activity takes no more than a deployment's request. */
const registrationBytes = Math.floor((deploymentBytes - 2 * frame) / 2);
/** A registration without an address, at the widest identifiers: Temporal's 1,000 bytes and 1,024 control characters. */
const unaddressedBytes = canonicalBytes({ workflowId: "w".repeat(1_000), processInstanceId: "\u0001".repeat(1_024),
  deploymentId: populationCapacity.deployments, revision: Number.MAX_SAFE_INTEGER, addresses: [] });

/** What each place of the ingress may hold at most, whoever sent the Update in it. */
const ingressPlace = Math.max(deploymentBytes, 2 * framed(registrationBytes), framed(stimulusBytes), framed(startBytes));
const sums = {
  /**
   * Two of its Updates are deployments whose programs it has judged at once, one is a deployment that it starts, with the summary of
   * the program, which is no longer than that. Its main loop does one thing at a time, of which recording an answer takes most.
   */
  "the ingress that deploys": (serverPlaces - 1) * ingressPlace + populationCapacity.deploymentsJudged * framed(programBytes) +
    framed(2 * programBytes + stimulusBytes) + framed(queryBytes) + queryBytes,
  "the ingress that continues as new": serverPlaces * ingressPlace + framed(continuationBytes) + queryBytes,
  /** What an answer hands the population, its Signals and its waits, stands in the carried argument too, and so do the waits an Activity registers. */
  "an instance that starts all its service work": serverPlaces * framed(stimulusBytes) + pendingActivities * framed(effectRequestBytes) +
    2 * framed(continuationBytes) + queryBytes,
  "an instance that continues as new": serverPlaces * framed(stimulusBytes) + 2 * framed(continuationBytes) + queryBytes,
  /** It starts no service work any more. */
  "an instance that was cancelled": serverPlaces * framed(stimulusBytes) + 2 * framed(continuationBytes) + cancellationPublicationBytes,
  "a registry shard": serverPlaces * framed(registrationBytes) + framed(continuationBytes) + queryBytes,
  "a key shard": serverPlaces * framed(deploymentKeyRecordBytes) + framed(continuationBytes) + queryBytes,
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
/** Each way in which an instance waits for a Message or a Signal: what stands once, and what stands for each wait. */
const ways: Readonly<Record<string, readonly [once: string, each: (kind: Kind, id: string) => string]>> = {
  "after an event-based gateway": [`${flow("f", "S", "G")}<eventBasedGateway id="G"/>`,
    (kind, id) => `${flow(`g${id}`, "G", `C${id}`)}<intermediateCatchEvent id="C${id}">${defined(kind, id)}</intermediateCatchEvent>`],
  "at the boundary of a task": [atTask, (kind, id) => `<boundaryEvent id="C${id}" attachedToRef="T">${defined(kind, id)}</boundaryEvent>`],
  "at the start of an event sub-process": [atTask,
    (kind, id) => `<subProcess id="X${id}" triggeredByEvent="true"><startEvent id="C${id}">${defined(kind, id)}</startEvent></subProcess>`],
  "at a catch event": ["", (kind, id) => `${flow(`f${id}`, "S", `C${id}`)}<intermediateCatchEvent id="C${id}">${defined(kind, id)}</intermediateCatchEvent>`],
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
 * registration keeps within the sums above while no wait takes less of the state than this. The least is 483 bytes, of an event
 * sub-process with a Signal start (measured 2027-01-01), which makes the widest registration about 62 KB.
 */
const leastWaitBytes = Math.ceil(stateBytes * addressKeyBytes / (registrationBytes - unaddressedBytes));
test(`a wait for a Message or a Signal takes at least ${String(leastWaitBytes)} bytes of its instance's state, wherever it stands`, async () => {
  for (const [name, way] of Object.entries(ways)) {
    for (const kind of ["message", "signal"] as const) {
      const each = (await waiting(way, kind, 30) - await waiting(way, kind, 10)) / 20;
      assert.ok(each >= leastWaitBytes, `a ${kind} ${name} takes ${String(each)} bytes`);
    }
  }
});
