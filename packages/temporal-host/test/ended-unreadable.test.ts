/**
 * When the host says of a chain that it was terminated and answers no Query any more, so that what a reader kept of it is
 * the last there is: only for the chain's last Run, and only by Temporal's own word on that Run. The compiled Workflows and
 * clients run on the stand-in for Temporal (`temporal-stand-in.ts`).
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { chainOf, hosted } from "./fixtures/hosted-population.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const { ProcessClient } = await load("client") as typeof import("../src/client.ts");
const { EndedUnreadableError } = await load("process-port") as typeof import("../src/process-port.ts");

type World = Awaited<ReturnType<typeof hosted>>;
const chain = chainOf("R");

/** Asks for `R`'s publication, and what came of it: a page, that the chain ended unreadable, or that the reading failed. */
function reading({ temporal }: World) {
  const told: { verdict?: "page" | "endedUnreadable" | "failed" } = {};
  const processes = new ProcessClient(temporal.client(), "q");
  void temporal.as("a reader", () => processes.publication(chain, 0)).then(
    () => { told.verdict = "page"; },
    (error: unknown) => { told.verdict = error instanceof EndedUnreadableError ? "endedUnreadable" : "failed"; });
  return told;
}

async function verdict(world: World) {
  const told = reading(world);
  await world.temporal.settle(() => told.verdict !== undefined, { limit: 2_000 });
  return told.verdict;
}

/** Fails the Workflow Task of `R`'s chain for good, as a Worker does that cannot replay it. */
async function failTask({ temporal, touch }: World) {
  temporal.breaks(chain);
  touch("R");
  assert.ok(await temporal.settle(() => temporal.run(chain)!.taskFailure !== null));
}

/** Starts the Process again under `R`'s Workflow ID, as a Reset gives the chain another Run. */
function replace({ temporal }: World) {
  const { type, args, memo } = temporal.run(chain)!;
  temporal.begin(type, { workflowId: chain, args: [args], memo }, null);
}

const endings: readonly (readonly [string, (world: World) => Promise<void> | void])[] = [
  ["whose replay fails", ({ temporal }) => { temporal.breaks(chain); temporal.terminate(chain); }],
  ["whose Workflow Task kept failing", async (world) => { await failTask(world); world.temporal.terminate(chain); }],
];

for (const [how, end] of endings) {
  test(`a terminated chain ${how} is told as ended unreadable, and answers again once a Worker can run it`, async () => {
    const world = await hosted();
    await end(world);
    assert.equal(await verdict(world), "endedUnreadable");
    if (world.temporal.run(chain)!.taskFailure !== null) return;
    world.temporal.mends(chain);
    assert.equal(await verdict(world), "page");
  });

  for (const [then, change] of [
    ["was given another Run", replace],
    ["was given another Run that was terminated too", (world: World) => { replace(world); world.temporal.terminate(chain); }],
  ] as const) {
    test(`a terminated chain ${how} that ${then} after it was described and refused the Query is not told as ended`, async () => {
      const world = await hosted();
      await end(world);
      const secondDescription = `describe ${chain} #2`;
      world.holds(({ label }) => label === secondDescription);
      const told = reading(world);
      assert.ok(await world.temporal.settle(() => world.temporal.waits(secondDescription), { limit: 2_000 }), "it is described again after the refusal");
      assert.equal(told.verdict, undefined);
      change(world);
      await world.temporal.settle(() => told.verdict !== undefined, { limit: 2_000 });
      assert.equal(told.verdict, "failed");
    });
  }
}

test("a terminated chain whose last Run completed no Workflow Task is told as ended unreadable", async () => {
  const world = await hosted();
  await world.closeUntasked("R", () => world.touch("R"));
  assert.equal(await verdict(world), "endedUnreadable");
});

test("a chain that runs, or that closed in another way, is not told as ended however its Query is refused", async () => {
  const running = await hosted();
  await failTask(running);
  assert.equal(await verdict(running), "failed");
  const cancelled = await hosted();
  cancelled.temporal.cancel(chain);
  assert.ok(await cancelled.temporal.settle(() => cancelled.temporal.run(chain)?.status === "CANCELLED"));
  cancelled.temporal.breaks(chain);
  assert.equal(await verdict(cancelled), "failed", "it may have ended normally");
});

test("a terminated chain whose Query fails for the moment, or that answers it, is not told as ended", async () => {
  const world = await hosted();
  world.temporal.terminate(chain);
  assert.equal(await verdict(world), "page");
  world.loses(({ label }) => label.startsWith(`answer of publication? ${chain}`));
  assert.equal(await verdict(world), "failed");
});
