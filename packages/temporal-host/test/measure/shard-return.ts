/**
 * Whether one of today's registry shards comes back after its Worker died, with a small share of a processor and nothing else to do; the limits were written
 * before, in `INTAKE-13-COLLAPSE.md`. The shard is the engine's own Workflow, begun as its second Run would be, and its history grows by the engine's own Update,
 * one after the other. Never merged.
 */
import { each, resultLine, until } from "./intake-entries.ts";
import { World, reading, secondsLeft } from "./intake-world.ts";
import type { StepEvent } from "./step-record.ts";
import { returnOf, shardWord, type Try } from "./step-verdicts.ts";
import { kindOf, sleep } from "./throughput-load.ts";
import { prepared, useOf } from "./throughput-parts.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../../dist/${module}.js`, import.meta.url).href);
const { registryRegisterUpdate } = await load("protocol") as typeof import("../../src/protocol.ts");
const { emptyShard } = await load("population-registry") as typeof import("../../src/population-registry.ts");

/** So long a shard may take to come back: ten steps of 10 s. */
const patienceS = 100;
/** A try with a whole processor first: if that does not come back at once, no later number means anything. */
const plan = [{ events: 1_000, share: 1, tries: 1 }, { events: 1_000, share: 1 / 3, tries: 1 }, { events: 1_000, share: 1 / 8, tries: 1 }, { events: 2_000, share: 1 / 3, tries: 1 },
  { events: 2_000, share: 1 / 8, tries: 1 }, { events: 3_850, share: 1 / 3, tries: 2 }, { events: 3_850, share: 1 / 8, tries: 3 }] as const;

async function returns(): Promise<void> {
  const world = await World.open("shard", "plain", 1, 1);
  try {
    const { workflow } = world.client;
    const workflowId = `shard-return:${world.name}`;
    await workflow.start("runRegistryShard", { workflowId, taskQueue: world.name, args: [{ population: world.name, shard: 0, carried: emptyShard }] });
    const shard = workflow.getHandle(workflowId);
    const { raw } = await shard.describe();
    const taskS = Number(raw.executionConfig?.defaultWorkflowTaskTimeout?.seconds ?? 0);
    if (taskS !== 10) throw new Error(`a step of the shard has ${String(taskS)} s and not 10`);
    const { runId } = await shard.describe();
    let revision = 0;
    /** A hundred chains in turn, so what the shard holds stays small and its history alone grows. */
    const grows = async (events: number): Promise<void> => {
      for (;;) {
        const missing = events - (await shard.describe()).historyLength;
        if (missing <= 0) return;
        await each(Array.from({ length: Math.ceil(missing / 5) }, (_, at) => at), 1, async (at) => {
          revision += 1;
          await shard.executeUpdate(registryRegisterUpdate, { args: [{ registration: { workflowId: `chain-${String(at % 100)}`, processInstanceId: `chain-${String(at % 100)}`, deploymentId: 1, revision,
            addresses: [{ message: { channel: "channel", name: `name-${String(at % 20)}` } }] }, admitsNew: true, keyRoom: 65_536 }] });
        });
      }
    };
    const tries: Try[] = [];
    for (const { events, share, tries: count } of plan) for (let at = 0; at < count; at += 1) {
      if (secondsLeft() < patienceS + 120) { reading("C 5:", `a try with ${String(events)} Events DID NOT RUN, ${String(secondsLeft())} s were left`); continue; }
      await grows(events);
      await world.workers.halt(["worker-1"], "kill");
      await world.workers.again(["worker-1"]);
      // Behind its start the Worker has its small share; the shard is then asked for the first time.
      await world.workers.limit(share);
      await sleep(3_000);
      const before = (await shard.describe()).historyLength;
      const from = await world.sample();
      await shard.signal("nobodyHearsThis");
      const isUp = await until(patienceS, async () => (await shard.describe()).raw.pendingWorkflowTask == null, 250);
      const use = useOf(from, await world.sample(), share);
      const attempt = isUp ? 0 : (await shard.describe()).raw.pendingWorkflowTask?.attempt ?? 0;
      const told = returnOf(((await shard.fetchHistory()).events ?? []) as unknown as readonly StepEvent[], attempt);
      const one: Try = { events: before, share, ...told };
      tries.push(one);
      resultLine(`C 5, a shard with ${String(before)} Events and ${String(Math.round(share * 1_000) / 1_000)} of a processor:`, { ...one, workerS: use.workerSeconds[0], ofItsSharePercent: use.workersOfTheirSharePercent[0], machinePercent: use.machinePercent });
      await world.workers.limit(1);
      if (!await until(120, async () => (await shard.describe()).raw.pendingWorkflowTask == null)) throw new Error("the shard does not come back with a whole processor either");
      if ((await shard.describe()).runId !== runId) throw new Error("the shard has begun anew");
      if (share === 1 && (!told.isUp || told.tooLate > 0)) throw new Error("the shard did not come back at once with a whole processor");
    }
    resultLine("C 5 by its limits:", shardWord(tries));
  } finally { await world.close(); }
}

await prepared().then(returns).catch((error: unknown) => { resultLine("C 5: FAILED", kindOf(error)); process.exitCode = 1; });
process.exit();
