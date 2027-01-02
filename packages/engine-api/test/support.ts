/** Fixtures for the engine API's tests: retained scenario models read as exact bytes, and profiles as data. */
import { readFile } from "node:fs/promises";

import {
  EngineDeploymentStatus,
  registerEngineDeployment,
  type EngineDeploymentRequest,
  type EngineHost,
  type EngineProfile,
  type EngineServedRequirements,
} from "@bpmn-lean/engine-api";
import { createMemoryEngineHost, servesEverything, type MemoryEngineHost } from "@bpmn-lean/engine-api/testing";
import { ChainState, type ProcessHost } from "@bpmn-lean/temporal-host/host";

export { firingWorkflowId, pendingSchedule, servesEverything } from "@bpmn-lean/engine-api/testing";

export const limits = { maxBytes: 1_048_576 } as const;

/** The standards reading: no CIB relation selected. */
export const standardProfile: EngineProfile = { id: "test-standard", relations: [] };

/**
 * A technical failure raises an incident, after CIB's three runs (CIB-CFG-0022), that Retry or Cancel resolves
 * (CIB-EXT-0013, CIB-OP-0009), under CIB's fixed schedule (CIB-OP-0016), which admission needs beside an incident.
 */
export const incidentProfile: EngineProfile = { id: "test-incident", relations: ["CIB-CFG-0022", "CIB-EXT-0013", "CIB-OP-0009", "CIB-OP-0016"] };

/** The CIB Seven 2.2.0 cumulative profile as the catalog holds it: its identity and its selected relations. */
export async function cibProfile(): Promise<EngineProfile> {
  const document = JSON.parse(await readFile(new URL("../../../profiles/cibseven-2.2.0/profile.json", import.meta.url), "utf8")) as
    Readonly<{ id: string; bpmn: Readonly<{ relationships: readonly string[] }> }>;
  return { id: document.id, relations: document.bpmn.relationships };
}

export async function scenarioBytes(relativePath: string): Promise<Uint8Array> {
  return new Uint8Array(await readFile(new URL(`../../../scenarios/${relativePath}`, import.meta.url)));
}

export async function sha256(bytes: Uint8Array): Promise<string> {
  const digest = await globalThis.crypto.subtle.digest("SHA-256", Uint8Array.from(bytes));
  return Array.from(new Uint8Array(digest), (byte) => byte.toString(16).padStart(2, "0")).join("");
}

export type TestHost = MemoryEngineHost;

/** The population every `testHost` serves, named by its Task Queue; it scopes process-instance addresses. */
export const testPopulation = "engine-test";

/** A memory host whose Workflow time is `now`, 1,000 ms unless a test moves it. */
export function testHost(served: EngineServedRequirements = servesEverything, now: () => number = () => 1_000): TestHost {
  return createMemoryEngineHost({ served, taskQueue: testPopulation, now });
}

/** `request` once the definition version it names is registered with its host's population, as Product 2 deploys. */
export async function deployed<R extends EngineDeploymentRequest>(request: R): Promise<R> {
  const result = await registerEngineDeployment(request);
  if (result.status !== EngineDeploymentStatus.Registered) throw new Error(`deployment not registered: ${JSON.stringify(result)}`);
  return request;
}

/** `host` whose instances continue as new after each input they took: a Run has more than one Event from its beginning. */
export const rolling = (host: EngineHost): EngineHost => {
  const { processes } = host;
  const bound: ProcessHost = {
    start: (request) => processes.start({ ...request, config: { ...request.config, historyEventBudget: 1 } }),
    command: (...given) => processes.command(...given), deliver: (...given) => processes.deliver(...given),
    release: (...given) => processes.release(...given), observation: (id) => processes.observation(id),
    taskObservation: (...given) => processes.taskObservation(...given), hostView: (id) => processes.hostView(id), publication: (...given) => processes.publication(...given),
    describe: (id) => processes.describe(id), failing: (queue) => processes.failing(queue), instancesSince: (...given) => processes.instancesSince(...given), endedSince: (...given) => processes.endedSince(...given), startVerdict: (workflowId) => processes.startVerdict(workflowId), retentionMs: () => processes.retentionMs(),
  };
  return { ...host, processes: bound };
};

/** What the held start answers once released: the kernel's commit, or its refusal, the chain then ending `NotStarted`. */
export type HeldStartVerdict = "commits" | "refuses";

/**
 * `host` with its one start held undecided as Temporal shows it while the start's first Workflow task runs: the chain
 * and its memo are retained, the chain runs, and no committed view exists yet. Released, the start commits, or the
 * kernel refuses it and the chain ends with no committed view.
 */
export function heldStart(host: TestHost): Readonly<{
  host: EngineHost; reached: Promise<void>; release: (verdict: HeldStartVerdict) => void;
}> {
  let decide!: (verdict: HeldStartVerdict) => void;
  let reach!: () => void;
  const decided = new Promise<HeldStartVerdict>((resolve) => { decide = resolve; });
  const reached = new Promise<void>((resolve) => { reach = resolve; });
  let phase: "inFlight" | HeldStartVerdict | null = null;
  const hidden = (): boolean => phase === "inFlight" || phase === "refuses";
  const processes: ProcessHost = {
    start: async (request) => {
      const result = await host.processes.start(request);
      if (phase !== null) return result;
      phase = "inFlight";
      reach();
      phase = await decided;
      return phase === "commits" ? result : { outcome: "rejected", code: "held-start-refused", revision: null };
    },
    command: (...given) => host.processes.command(...given),
    deliver: (...given) => host.processes.deliver(...given),
    release: (...given) => host.processes.release(...given),
    observation: (workflowId) => host.processes.observation(workflowId),
    taskObservation: (...given) => host.processes.taskObservation(...given),
    hostView: async (workflowId) => {
      const snapshot = await host.processes.hostView(workflowId);
      return hidden() ? { ...snapshot, view: null } : snapshot;
    },
    publication: (workflowId, afterRevision, limit) => host.processes.publication(workflowId, afterRevision, limit),
    failing: (taskQueue) => host.processes.failing(taskQueue),
    instancesSince: (...given) => host.processes.instancesSince(...given), endedSince: (...given) => host.processes.endedSince(...given),
    startVerdict: (workflowId) => host.processes.startVerdict(workflowId),
    retentionMs: () => host.processes.retentionMs(),
    describe: async (workflowId) => {
      const described = await host.processes.describe(workflowId);
      return described === null || !hidden() ? described : { ...described, chain: phase === "inFlight" ? ChainState.Running : ChainState.Ended };
    },
  };
  return { host: { ...host, processes }, reached, release: decide };
}
