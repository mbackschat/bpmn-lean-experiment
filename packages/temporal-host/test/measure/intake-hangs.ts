/**
 * How long a question to an instance that does not answer takes at a real server, since an instance's room asks with a place of its Worker;
 * the limits were written before, in `INTAKE-6-FIRST.md`. Never merged.
 */
import { Client, Connection } from "@temporalio/client";

import { each, proves, resultLine, runs } from "./intake-entries.ts";
import { World, mode, reading, rounded } from "./intake-world.ts";
import { hangWord, type Hung } from "./hang-rows.ts";
import { kindOf, sleep } from "./throughput-load.ts";
import { modelsOfIntake, paid } from "./throughput-model.ts";
import { address, namespace, prepared, processorsOf } from "./throughput-parts.ts";
import { spread } from "./throughput-statistics.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../../dist/${module}.js`, import.meta.url).href);
const { asksQuery, trialNumberSignal, trialSeenQuery } = await load("intake") as typeof import("../../src/intake.ts");

const crowd = 150;
/** One question without the library's own repeats, and what became of it: `answer` or the code of its refusal. */
async function ask(client: Client, workflowId: string, query: "instance" | "receiver", deadlineMs: number): Promise<Hung> {
  const from = Date.now();
  const word = await client.withDeadline(from + deadlineMs, async () => { const handle = client.workflow.getHandle(workflowId); await (query === "instance" ? handle.query(asksQuery, []) : handle.query(trialSeenQuery)); })
    .then(() => "answer", (error: unknown) => { const code = [error, (error as Error).cause].map((one) => (one as { readonly code?: unknown } | undefined)?.code).find((value) => typeof value === "number"); return code === undefined ? kindOf(error) : `code ${String(code)}`; });
  return { ms: Date.now() - from, word, deadlineMs };
}
const told = (hung: readonly Hung[]) => ({ questions: hung.length, words: hung.reduce<Record<string, number>>((all, { word }) => ({ ...all, [word]: (all[word] ?? 0) + 1 }), {}), ms: spread(hung.map(({ ms }) => ms)) });

async function hangs(): Promise<void> {
  await proves("hangs", "HOW LONG A QUESTION HANGS AT AN INSTANCE THAT DOES NOT ANSWER", async () => {
    const client = new Client({ connection: await Connection.connect({ address, interceptors: [] }), namespace });
    const world = await World.open("hangs", "plain", 1, 1, { people: "patient", isCured: true, sharesAsks: true });
    let isOver = false;
    try {
      const [worker] = world.workers.names as [string];
      const waits = await world.deploy("waits", await modelsOfIntake.waits());
      const ids = await each(Array.from({ length: 2 * crowd }, (_, at) => `I-${String(at)}`), 6, async (id) => await world.start(waits, id));
      const control = await each(ids.slice(0, 50), 1, async (id) => await ask(client, id, "instance", 5_000));
      reading("HANGS, in the Worker's memory and nothing due:", told(control));

      // The Worker is new and has a tenth of a processor, so that the rebuild of all takes far longer than one question may.
      const coldRound = async (isDue: boolean, those: readonly string[]): Promise<readonly Hung[]> => {
        await world.workers.halt([worker], "kill");
        // The queue of the Worker that is gone counts as served for ten seconds more.
        await sleep(15_000);
        await world.workers.again([worker]);
        await world.workers.limit(0.1);
        reading("HANGS, processors of the new Worker:", String(await processorsOf(worker)));
        if (isDue) await each(those, 50, async (id) => { await client.workflow.getHandle(id).signal(trialNumberSignal, 1); });
        const hung: Hung[] = [];
        // As the rooms ask: each instance one question, and the next after a pause, for a minute.
        const endMs = Date.now() + 60_000;
        await Promise.all(those.map(async (id) => { for (let pauseMs = 1_000; Date.now() < endMs; pauseMs = Math.min(30_000, 2 * pauseMs)) { hung.push(await ask(client, id, "instance", 5_000)); if (hung.at(-1)!.word === "answer") return; await sleep(pauseMs); } }));
        await world.workers.limit(1);
        return hung;
      };
      const [cold, due] = [await coldRound(false, ids.slice(0, crowd)), await coldRound(true, ids.slice(crowd))];
      reading(`HANGS, ${String(crowd)} wait for their rebuild, nothing due:`, told(cold));
      reading(`HANGS, ${String(crowd)} wait for their rebuild, a Task due:`, told(due));

      // Workers that hang, and ones whose step fails at once; each with its attempts beside.
      const course = async (what: string, answers: boolean): Promise<readonly (Hung & { readonly s: number; readonly attempt: number })[]> => {
        const [workflowId, queue] = [`${what}-${world.name}`, `${what}-queue-${world.name}`];
        await client.workflow.start("runTrialReceiver", { workflowId, taskQueue: queue, workflowTaskTimeout: "30s" });
        void (async () => {
          while (!isOver) await client.withDeadline(Date.now() + 65_000, async () => {
            const { taskToken } = await client.workflowService.pollWorkflowTaskQueue({ namespace, taskQueue: { name: queue, kind: 1 }, identity: what });
            // `temporal.api.enums.v1`: WORKFLOW_TASK_FAILED_CAUSE_WORKFLOW_WORKER_UNHANDLED_FAILURE.
            if (answers && taskToken?.length) await client.workflowService.respondWorkflowTaskFailed({ namespace, taskToken, identity: what, cause: 24, failure: { message: "fails at once" } });
          }).catch(() => sleep(1_000));
        })();
        const fromMs = Date.now();
        const seen: (Hung & { readonly s: number; readonly attempt: number })[] = [];
        for (; Date.now() < fromMs + 180_000; await sleep(3_000)) {
          const attempt = (await client.workflow.getHandle(workflowId).describe()).raw.pendingWorkflowTask?.attempt ?? 0;
          seen.push({ s: rounded((Date.now() - fromMs) / 1_000, 0), attempt, ...await ask(client, workflowId, "receiver", 5_000) });
        }
        return seen;
      };
      const served = `served-${world.name}`;
      await client.workflow.start("runTrialReceiver", { workflowId: served, taskQueue: world.name });
      await sleep(3_000);
      const never = `never-${world.name}`;
      await client.workflow.start("runTrialReceiver", { workflowId: never, taskQueue: `never-queue-${world.name}` });
      const second = (async () => { await sleep(1_000); const id = `second-${world.name}`; await client.workflow.start("runTrialReceiver", { workflowId: id, taskQueue: `second-queue-${world.name}` }); const first = ask(client, id, "receiver", 5_000); await sleep(500); return [await ask(client, id, "receiver", 5_000), await first] as const; })();
      const [hanging, failing, unserved, [beside, before]] = await Promise.all([course("hangs", false), course("fails", true), each([1, 2, 3], 1, async () => await ask(client, never, "receiver", 5_000)), second]);
      for (const [what, rows] of [["its Worker takes each Task and never answers", hanging], ["its step fails at once", failing]] as const) {
        reading(`HANGS, ${what}:`, { ...told(rows), byAttempt: Object.fromEntries([...new Set(rows.map(({ attempt }) => attempt))].map((attempt) => [attempt, told(rows.filter((row) => row.attempt === attempt))])) });
        reading(`HANGS, ${what}, in order [s, attempt, ms, word]:`, rows.map(({ s, attempt, ms, word }) => [s, attempt, ms, word]));
      }
      reading("HANGS, no Worker ever:", told(unserved));
      reading("HANGS, a second question while the first one hangs, and the first:", [beside, before]);
      await world.workers.halt([worker], "kill");
      const gone: (readonly [s: number, ms: number, word: string])[] = [];
      for (const fromMs = Date.now(); Date.now() < fromMs + 40_000; await sleep(1_000)) { const s = rounded((Date.now() - fromMs) / 1_000, 0); const { ms, word } = await ask(client, served, "receiver", 5_000); gone.push([s, ms, word]); }
      reading("HANGS, its Worker is gone and nothing is due [s, ms, word]:", gone);
      resultLine("A QUESTION TO AN INSTANCE THAT WAITS FOR ITS REBUILD:", hangWord(due));
      resultLine("THE SAME, NOTHING DUE:", hangWord(cold));
      resultLine("A QUESTION TO AN INSTANCE WHOSE STEP HANGS, from its third attempt on:", hangWord(hanging.filter(({ attempt }) => attempt >= 3), 5));
      resultLine("A QUESTION TO AN INSTANCE WHOSE STEP FAILS AT ONCE, from its third attempt on:", hangWord(failing.filter(({ attempt }) => attempt >= 3), 5));
      if (control.some(({ word }) => word !== "answer")) throw new Error("an instance in memory did not answer, so no number of the others means anything");
    } finally {
      isOver = true;
      await world.close();
    }
  });
}

await runs({ hangs }, mode, prepared);
