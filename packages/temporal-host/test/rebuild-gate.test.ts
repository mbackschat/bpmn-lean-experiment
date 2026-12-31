/** The order and the ends of the turns in which a Worker rebuilds Runs (`rebuild-gate.ts`). */
import assert from "node:assert/strict";
import { test, type TestContext } from "node:test";

const { GivenBack, RebuildGate } = await import(new URL("../dist/rebuild-gate.js", import.meta.url).href) as typeof import("../src/rebuild-gate.ts");

const turnMs = 30_000;
const settled = async (): Promise<void> => { for (let turn = 0; turn < 20; turn += 1) await Promise.resolve(); };

/** A gate and what happens at it; `attempts` holds the attempt that the server has under way for each Run. */
function gate(context: TestContext) {
  context.mock.timers.enable({ apis: ["setTimeout"] });
  const stopping = new AbortController();
  const log: string[] = [];
  const attempts = new Map<string, string | null>();
  const leaves = new Map<string, () => void>();
  const at = new RebuildGate(stopping.signal, (event, runId) => { log.push(`${runId} ${event}`); });
  const attemptOf = (runId: string) => (): Promise<string | null> => {
    const attempt = attempts.get(runId)!;
    return attempt === "fails" ? Promise.reject(new Error("no answer")) : Promise.resolve(attempt);
  };
  const come = async (runId: string): Promise<void> => {
    if (!attempts.has(runId)) attempts.set(runId, "1");
    at.enter({ runId, turnMs, attempt: attemptOf(runId) }).then(
      (leave) => { leaves.set(runId, leave); },
      (error: unknown) => { log.push(`${runId} ${error instanceof GivenBack ? "fails as given back" : "fails"}`); });
    await settled();
  };
  const leave = async (runId: string): Promise<void> => { leaves.get(runId)!(); await settled(); };
  const heard = (): readonly string[] => log.splice(0);
  return { stopping, attempts, come, leave, heard, tick: async (ms: number) => { context.mock.timers.tick(ms); await settled(); } };
}

test("one passes at a time, in the order in which they came", async (context) => {
  const { come, leave, heard } = gate(context);
  for (const runId of ["a", "b", "c"]) await come(runId);
  assert.deepEqual(heard(), ["a passed", "b waits", "c waits"]);
  await leave("a");
  await leave("a");
  assert.deepEqual(heard(), ["a left", "b passed"], "a turn ends once");
  await leave("b");
  await leave("c");
  await come("d");
  assert.deepEqual(heard(), ["b left", "c passed", "c left", "d passed"]);
});

test("one whose attempt is over goes back without a turn, and its next attempt stands where it stood", async (context) => {
  const { attempts, come, leave, heard } = gate(context);
  for (const runId of ["a", "b", "c", "d", "e"]) await come(runId);
  for (const runId of ["b", "c"]) attempts.set(runId, "2");
  heard();
  await leave("a");
  assert.deepEqual(heard(), ["a left", "b given back", "b fails as given back", "c given back", "c fails as given back", "d passed"]);
  await come("c");
  await come("b");
  await leave("d");
  assert.deepEqual(heard(), ["c waits", "b waits", "d left", "b passed"], "in the order in which they came first");
});

test("a Run for which the server has no attempt, or does not say, keeps its turn", async (context) => {
  const { attempts, come, leave, heard } = gate(context);
  attempts.set("b", null);
  attempts.set("c", "fails");
  for (const runId of ["a", "b", "c", "d"]) await come(runId);
  attempts.set("b", "1");
  attempts.set("c", "1");
  attempts.set("d", "fails");
  heard();
  await leave("a");
  await leave("b");
  await leave("c");
  assert.deepEqual(heard(), ["a left", "b passed", "b left", "c passed", "c left", "d passed"]);
});

test("a Run whose turns are in vain goes behind all that had fewer, so it keeps nobody from ending", async (context) => {
  const { attempts, come, leave, heard, tick } = gate(context);
  for (const runId of ["never", "a", "b", "c"]) await come(runId);
  heard();
  await tick(turnMs);
  assert.deepEqual(heard(), ["never opened over it", "a passed"], "its turn lasts as long as a Task at most, and it works on beside the others");
  // It ends too late, and the core brings its next attempt.
  attempts.set("never", "2");
  await leave("never");
  await come("never");
  await leave("a");
  await leave("b");
  await come("later");
  await leave("c");
  await leave("later");
  assert.deepEqual(heard(), ["never left", "never waits", "a left", "b passed", "b left", "c passed", "later waits", "c left", "later passed", "later left", "never passed"]);
});

test("a Worker that stops turns the line away at once and lets nobody in", async (context) => {
  const { stopping, come, leave, heard } = gate(context);
  for (const runId of ["a", "b", "c"]) await come(runId);
  heard();
  stopping.abort();
  await settled();
  assert.deepEqual(heard(), ["b turned away", "c turned away", "b fails", "c fails"]);
  await come("d");
  await leave("a");
  assert.deepEqual(heard(), ["d turned away", "d fails", "a left"]);
});
