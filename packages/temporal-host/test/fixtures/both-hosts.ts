/** Both hosts of an engine with a population, asked alike: in memory, and the Workflows over the stand-in for Temporal. */
import assert from "node:assert/strict";

import type { HostConfig } from "../../src/host-contract.ts";
import type { MemoryProcessHost } from "../../src/memory-host.ts";
import type { EffectResult } from "../../src/port.ts";
import type { PopulationHost, ProcessHost } from "../../src/process-port.ts";
import { TemporalStandIn } from "../temporal-stand-in.ts";
import { createdIngress } from "./created-ingress.ts";
import { UnmovedMarks } from "./unmoved-marks.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../../dist/${module}.js`, import.meta.url).href);
const workflows = { ...await load("workflows") as object } as ConstructorParameters<typeof TemporalStandIn>[0]["workflows"];
const { createHostActivities } = await load("activities") as typeof import("../../src/activities.ts");
const { PopulationClient, ProcessClient } = await load("client") as typeof import("../../src/client.ts");
const { createMemoryProcessHost } = await load("memory-host") as typeof import("../../src/memory-host.ts");
const { EffectResultKind } = await load("port") as typeof import("../../src/port.ts");

export interface Hosts {
  readonly processes: ProcessHost;
  readonly population: PopulationHost;
  readonly ask: <T>(call: () => Promise<T>) => Promise<T>;
  /** Lets everything happen that needs no time to pass. */
  readonly settled: () => Promise<void>;
}
/** The state holds the time of each input, so both hosts are read at times of one width: the stand-in's clock begins here. */
const now = new TemporalStandIn({ workflows, activities: {} }).now;

/** After each call every chain is looked at, those that the population reached for it included. */
export function inMemory(config: HostConfig): Hosts & { readonly processes: MemoryProcessHost } {
  const processes = createMemoryProcessHost({ taskQueue: "q", now: () => now });
  const marks = new UnmovedMarks(processes);
  return { processes, population: processes.createPopulation("P", config), ask: async (call) => {
    try {
      return await call();
    } finally {
      for (const { workflowId } of (await processes.instancesSince("q", null, null)).chains) await marks.look(workflowId);
    }
  }, settled: () => Promise.resolve() };
}

/** `effects` answers every Service Task. */
export function overTemporal(config: HostConfig, effects: () => EffectResult = () => ({ kind: EffectResultKind.TechnicalFailure })):
  Hosts & { readonly pass: (ms: number) => Promise<void> } {
  const temporal = new TemporalStandIn({ workflows, activities: createHostActivities({
    effects: async () => effects(), scriptTimeoutMs: 1_000,
  }) as unknown as ConstructorParameters<typeof TemporalStandIn>[0]["activities"] });
  createdIngress(temporal, config);
  const settled = async (): Promise<void> => { await temporal.settle(undefined, { patient: false }); };
  return { processes: new ProcessClient(temporal.client(), "q"), population: new PopulationClient(temporal.client(), "P", config),
    ask: async (call) => {
      const answered = temporal.as("a client", call);
      let done = false;
      void answered.then(() => { done = true; }, () => { done = true; });
      assert.ok(await temporal.settle(() => done, { limit: 3_000 }), "the call has an answer");
      return answered;
    },
    settled,
    /** Lets `ms` of the server's time pass, and then everything happen that needs none. */
    pass: async (ms) => {
      let over = false;
      temporal.after(ms, "the test", "the test waited", () => { over = true; });
      assert.ok(await temporal.settle(() => over));
      await settled();
    } };
}
