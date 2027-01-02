/** Requests to the population Activities, for tests that look at each. */
import type { PopulationActivities } from "../../src/population-contract.ts";

/** The bits of registry shards that are all open. */
export const openShards = "_".repeat(43);

/** A request for each population Activity, as far as it gets before Temporal answers its first call. */
export const requests: { readonly [Name in keyof PopulationActivities]: Parameters<PopulationActivities[Name]>[0] } = {
  judgeProgram: { program: {} },
  askReceivers: { population: "p", action: { kind: "scanConditionalStarts", deployments: [1] }, from: null, openShards, silent: [] } as never,
  readSnapshot: { population: "p", action: { kind: "scanSnapshot", lookup: { kind: "signal", address: {} }, deployments: [1], address: {},
    variables: [], emitter: null, reach: 0 }, from: null, want: 1, openShards } as never,
  findFirstReceiver: { population: "p", deployments: [1], signals: [{ lookup: { kind: "signal", address: {} }, address: {}, variables: [], emitter: null }], openShards } as never,
  deliverInOrder: { reach: "present", workflowId: "chain", deliveryId: "delivery", delivery: {} } as never,
  startPopulation: { reach: "present", population: "p", config: {}, deploymentId: 1, instanceId: "instance", request: {} } as never,
  readPopulationIntents: { workflowId: "chain", revision: 1 },
  settlePopulationEmit: { workflowId: "chain", revision: 1 },
  registerPopulation: { population: "p", registration: { workflowId: "chain", processInstanceId: "i", deploymentId: 1, revision: 1,
    addresses: { strings: [], body: [] } }, reach: "present", populationStart: null },
  refuseRegistration: { workflowId: "chain", refusal: { revision: 1, code: "host.population.registryShardFull" } },
  offerEmit: { population: "p", reference: {}, behind: null, handedBack: null, told: null } as never,
  wakePopulationEmit: { workflowId: "chain", wake: { run: "run", revisions: [1] } },
  startDeployment: { population: "p", deploymentId: 1, label: null, program: {}, summary: null },
  fireTimerStart: { population: "p", config: {}, deploymentId: 1, startEvent: "Start", dueMs: 0, commandId: "firing" } as never,
  readCommandRecord: { population: "p", commandId: "command" },
  writeCommandRecord: { population: "p", record: { digest: "d", answer: { commandId: "command", ordinal: 1, atMs: 0, resolution: null, chain: null } } },
  readTimerStart: { population: "p", config: {}, deploymentId: 1, startEvent: "Start", dueMs: 0, commandId: "firing", reads: 1 } as never,
  lookForTimerDate: { population: "p", deploymentId: 1, startEvent: "Start", look: { afterMs: null, leftOut: [] } },
  askForTimerDate: { population: "p", config: {}, deploymentId: 1, startEvent: "Start", dueMs: 0, commandId: "date" } as never,
  readTimerDate: { population: "p", config: {}, deploymentId: 1, startEvent: "Start", dueMs: 0, commandId: "date", reads: 1 } as never,
  startShard: { population: "p", kind: "keys", shard: 0 },
  openShard: { population: "p", kind: "keys", shard: 0, firstRunId: "first" },
  findShard: { population: "p", kind: "keys", shard: 0 },
  registerAtShard: { population: "p", shard: 0, registration: { workflowId: "chain" }, admitsNew: true, keyRoom: 0 } as never,
  findDeploymentRequest: { population: "p", deploymentRequestId: "request" },
  readDeployment: { population: "p", deploymentId: 1 },
  readShardRecords: { population: "p", shard: 0, ask: { keys: ["k"], names: [] } },
  readNewestVersions: { population: "p", keys: ["k"] },
  measureKeyShard: { population: "p", shard: 0, writes: { ordinal: 4_096, records: { keys: [], names: [] }, requests: [] } },
  writeShardRecords: { population: "p", shard: 0, writes: { ordinal: 4_096, records: { keys: [], names: [] },
    requests: [{ deploymentRequestId: "request", digest: "d", answer: { refused: "x" } }] } },
};
