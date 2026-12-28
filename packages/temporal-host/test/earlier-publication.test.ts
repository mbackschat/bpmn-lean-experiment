/**
 * What a reader is told of a chain that went on in further Runs, from its first revision on: the compiled Workflows and the
 * client run on the stand-in for Temporal (`temporal-stand-in.ts`), whose Runs name the ones they continued as the server's do.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { PublicationReading } from "../src/process-port.ts";
import type { Batch } from "../src/publication.ts";
import { chainOf, hosted } from "./fixtures/hosted-population.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const { ProcessClient } = await load("client") as typeof import("../src/client.ts");

const { EndedUnreadableError } = await load("process-port") as typeof import("../src/process-port.ts");
const { PageKind } = await load("publication") as typeof import("../src/publication.ts");

type World = Awaited<ReturnType<typeof hosted>>;
const chain = chainOf("R");

/** `R`'s chain in four Runs: its start, nothing at all, the Message `First` waited for, and a last Run that published nothing. */
async function fourRuns(): Promise<World> {
  const world = await hosted();
  const { temporal, answer } = world;
  const isIn = async (ordinal: number) => {
    assert.ok(await temporal.settle(() => temporal.run(chain)?.ordinal === ordinal && temporal.run(chain)?.tasked === true, { limit: 2_000 }), `Run ${String(ordinal)}`);
  };
  const task = temporal.name(chain);
  world.rolls(`task ${task}`);
  await answer(world.touch("R"));
  await isIn(2);
  await answer(world.touch("R"));
  await isIn(3);
  assert.equal((await answer(world.deliver("R", "First", "N"))).outcome, "committed");
  await isIn(4);
  world.rolls(null);
  return world;
}

/** Reads `R`'s publication from its beginning, `limit` inputs a page, asking again as long as an earlier Run is being read. */
async function readAll(world: World, limit = 100) {
  const processes = new ProcessClient(world.temporal.client(), "q");
  const batches: Batch<unknown>[] = [];
  const occurrences: Batch<unknown>[] = [];
  const heads = new Set<number>();
  let after = 0;
  for (let asked = 0; asked < 40; asked += 1) {
    const told: { page?: PublicationReading; error?: unknown } = {};
    void world.temporal.as("a reader", () => processes.publication(chain, after, limit)).then((page) => { told.page = page; }, (error: unknown) => { told.error = error; });
    assert.ok(await world.temporal.settle(() => told.page !== undefined || told.error !== undefined, { limit: 2_000 }));
    if (told.error !== undefined) throw told.error;
    const page = told.page!;
    if (page.kind === "pending") {
      await world.temporal.settle(() => false, { patient: false });
      continue;
    }
    heads.add(page.headRevision);
    if (page.kind === PageKind.Gap) return { gapAt: page.retainedAfterRevision, batches, occurrences, heads };
    assert.ok(page.execution.length <= limit);
    batches.push(...page.execution);
    occurrences.push(...page.occurrences);
    after = page.execution.at(-1)?.throughRevision ?? after;
    if (after === page.headRevision) return { gapAt: null, batches, occurrences, heads };
  }
  throw new Error(`the reader stands at ${String(after)}`);
}

test("a reader that begins at revision 0 is told what every Run of the chain published, each page with the chain's head", async () => {
  const world = await fourRuns();
  const published = world.temporal.executions.get(chain)!.map((_, index) => index + 1);
  assert.deepEqual(published, [1, 2, 3, 4]);
  for (const limit of [1, 100]) {
    const { gapAt, batches, occurrences, heads } = await readAll(world, limit);
    assert.equal(gapAt, null);
    assert.deepEqual(batches.map(({ commandId }) => commandId), ["start", "deliver-First"]);
    assert.deepEqual(batches.map(({ fromRevision }) => fromRevision), [0, batches[0]!.throughRevision]);
    assert.deepEqual(occurrences.map(({ throughRevision }) => throughRevision), batches.map(({ throughRevision }) => throughRevision));
    assert.deepEqual([...heads], [batches[1]!.throughRevision]);
  }
});

test("a terminated chain whose last Run answers is read through its earlier Runs too", async () => {
  const world = await fourRuns();
  world.temporal.terminate(chain);
  assert.deepEqual((await readAll(world)).batches.map(({ commandId }) => commandId), ["start", "deliver-First"]);
});

test("a terminated chain is not told as ended unreadable where only an earlier Run answers no Query", async () => {
  const world = await fourRuns();
  world.temporal.terminate(chain);
  world.temporal.executions.get(chain)![0]!.taskFailure = new Error("the Worker cannot run it");
  await assert.rejects(readAll(world), (error: unknown) => !(error instanceof EndedUnreadableError) && /Workflow Task in failed state/u.test(String(error)));
});
