/** The ingress of a population on the stand-in for Temporal, for tests that begin once it was created. */
import type { Client } from "@temporalio/client";

import type { HostConfig } from "../../src/host-contract.ts";
import type { IngressLimits } from "../../src/population-creation.ts";
// Evaluated before the import below, whose modules it gives its own `@temporalio/workflow`.
import "../temporal-stand-in.ts";
import type { Run, TemporalStandIn } from "../temporal-stand-in.ts";

const { createPopulation } = await import("@bpmn-lean/temporal-host/testing");
const load = (module: string): Promise<unknown> => import(new URL(`../../dist/${module}.js`, import.meta.url).href);
const { chainCapacity } = await load("capacity") as typeof import("../../src/capacity.ts");
const { emptyIngress } = await load("population") as typeof import("../../src/population.ts");
const { answerReserve, restingIngressBytes } = await load("population-carry") as typeof import("../../src/population-carry.ts");

/**
 * A continuation bound that leaves an ingress without deployments `bytes` beside the answer in flight. It follows what the
 * ingress holds back at rest: under a fixed number the next thing held back would refuse the first deployment.
 */
export function boundWith(bytes: number, config: HostConfig, population = "P"): number {
  const frame = { population, config, rolloverEvents: null, continuationBytes: 0, historyBytes: 0, queryBytes: chainCapacity.queryBytes };
  return restingIngressBytes(frame, emptyIngress) + answerReserve(frame) + bytes;
}

/** What `createPopulation` leaves, without a move: its start is made at once, and its Signal before anything else happens. */
export function createdIngress(temporal: TemporalStandIn, config: HostConfig, limits: IngressLimits = {}, population = "P"): Run {
  let run: Run | undefined;
  const client = { workflow: {
    start: async (type: string, options: Readonly<Record<string, unknown>>) => {
      run = temporal.begin(type, options, null);
      return { firstExecutionRunId: run.info.runId };
    },
    getHandle: () => ({ signal: async ({ name }: { readonly name: string }) => { temporal.signal(run!, name); } }),
  } } as unknown as Client;
  void createPopulation(client, "q", population, config, limits);
  return run!;
}
