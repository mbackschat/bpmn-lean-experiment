/** The ingress of a population on the stand-in for Temporal, for tests that begin once it was created. */
import type { Client } from "@temporalio/client";

import type { HostConfig } from "../../src/host-contract.ts";
import type { IngressLimits } from "../../src/population-creation.ts";
// Evaluated before the import below, whose modules it gives its own `@temporalio/workflow`.
import "../temporal-stand-in.ts";
import type { Run, TemporalStandIn } from "../temporal-stand-in.ts";

const { boundWith, createPopulation } = await import("@bpmn-lean/temporal-host/testing");
export { boundWith };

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
