/**
 * How long today's ingress stands still after its Worker was stopped and started, with an eighth of a processor (`INTAKE-3-CAUSES.md`, C). It runs on the
 * code of the mainline, with nothing of the intake: this file reads only what both have. `small` tries the arrangement with one short restart in each arm,
 * and the others begin only if it came through. Never merged.
 */
import { randomUUID } from "node:crypto";

import { Client, Connection } from "@temporalio/client";

import { PopulationClient, ProcessClient, Scheduling, processInstanceWorkflowId, setUpEnginePopulation } from "@bpmn-lean/temporal-host/client";

import { End, gapsOf, runOf, type Run } from "./task-rows.ts";
import { kindOf, sleep } from "./throughput-load.ts";
import { keyOf, keyedPublicationOf, paid, standing as model, startOf } from "./throughput-model.ts";
import { Workers, address, docker, namespace, output, prepared } from "./throughput-parts.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../../dist/${module}.js`, import.meta.url).href);
const { engineConfig } = await load("host-contract") as typeof import("../../src/host-contract.ts");
const { populationIngressWorkflowId } = await load("population-address") as typeof import("../../src/population-address.ts");
const { populationIngressWorkflowType } = await load("population-contract") as typeof import("../../src/population-contract.ts");
const { openPopulationSignal } = await load("protocol") as typeof import("../../src/protocol.ts");

const endMs = Date.now() + Number(process.env["SECONDS_LEFT"] ?? "1200") * 1_000;
const secondsLeft = (): number => Math.round((endMs - Date.now()) / 1_000);
const isSmall = process.argv[2] === "small";
const eighth = 0.125;
const { leastEvents, validEvents, restarts, needsS, spare } = isSmall ? { leastEvents: 300, validEvents: 300, restarts: 1, needsS: 120, spare: 40 } : { leastEvents: 3_400, validEvents: 3_000, restarts: 2, needsS: 330, spare: 100 };
/** The facts about the arrangement that the small round finds wrong; they alone hold the long jobs back. */
const faults: string[] = [];
const tell = (word: "READING" | "RESULT", what: string, told: unknown): void => { console.log(`${isSmall ? "READING SMALL ROUND, NOT A RESULT," : word} ${what} ${typeof told === "string" ? told : JSON.stringify(told)}`); };
const seconds = (ms: number | null): number | null => ms === null ? null : Math.round(ms / 100) / 10;

interface Row { readonly taskS: number; readonly word: string; readonly lost: number; readonly readyToMessageS: number | null }
const rows: Row[] = [];

async function arm(wantedS: number): Promise<void> {
  const name = `ingress-${String(wantedS)}-${randomUUID().slice(0, 8)}`;
  const client = new Client({ connection: await Connection.connect({ address }), namespace });
  const ingress = client.workflow.getHandle(populationIngressWorkflowId(name));
  if (wantedS !== 10) {
    // As `createPopulation` starts it, but for the time of a Task; that one then finds it and goes on.
    const { firstExecutionRunId } = await client.workflow.start(populationIngressWorkflowType, { workflowId: ingress.workflowId, taskQueue: name, workflowIdReusePolicy: "REJECT_DUPLICATE", workflowTaskTimeout: wantedS * 1_000,
      args: [{ population: name, config: engineConfig, rolloverEvents: null, continuationBytes: null, historyBytes: null, carried: null }] });
    await client.workflow.getHandle(ingress.workflowId, firstExecutionRunId).signal(openPopulationSignal);
  }
  await setUpEnginePopulation(client, name);
  const config = { scheduling: Scheduling.Durable, historyEventBudget: null };
  const [population, processes, workers] = [new PopulationClient(client, name, config), new ProcessClient(client, name), new Workers(process.env["WORKER_IMAGE"] ?? "")];
  try {
    await workers.start(name, 1);
    const program = await model();
    const deployed = await population.registerDeployment({ deploymentRequestId: "waits", label: null, digest: "waits", program });
    if (!("deploymentId" in deployed)) throw new Error(`the engine refuses the model: ${JSON.stringify(deployed)}`);
    const start = async (id: string): Promise<void> => {
      const { outcome, code } = await processes.start({ workflowId: processInstanceWorkflowId(name, id), program, config, population: { population: name, deploymentId: deployed.deploymentId }, start: startOf(id) });
      if (outcome !== "committed" && code !== "workflow-already-started") throw new Error(`start ${outcome} ${String(code)}`);
      // A start whose first answer was lost is there, but counts only once its waits are registered.
      if (outcome !== "committed" && !(await processes.hostView(processInstanceWorkflowId(name, id))).startAnswered) throw new Error("the start is not answered yet");
    };
    /** A refusal for the moment is no answer. */
    const publish = async (command: ReturnType<typeof keyedPublicationOf>): Promise<string> => {
      const answer = await population.command("publish", command);
      if (!("resolution" in answer)) throw new Error(`refused: ${JSON.stringify(answer).slice(0, 80)}`);
      return String((answer.resolution as { readonly kind?: string }).kind);
    };
    /** Sends until there is an answer, as the platform does, and counts why there was none yet. */
    const answered = async (call: () => Promise<unknown>, over: () => boolean, failed: (kind: string) => void): Promise<boolean> => {
      while (!over()) { try { await call(); return true; } catch (error) { failed(kindOf(error)); await sleep(500); } }
      return false;
    };
    const standing = async (): Promise<{ readonly runId: string; readonly events: number }> => { const { runId, historyLength } = await ingress.describe(); return { runId, events: historyLength }; };

    for (let restart = 1; restart <= restarts; restart += 1) {
      const what = `C, ${String(wantedS)} s for a Task, restart ${String(restart)}`;
      if (secondsLeft() < needsS) { tell("RESULT", `${what}:`, `DID NOT RUN, ${String(secondsLeft())} s were left`); rows.push({ taskS: wantedS, word: "SAYS NOTHING", lost: 0, readyToMessageS: null }); continue; }
      await docker("update", "--cpu-period", "100000", "--cpu-quota", "-1", workers.names[0]!);
      // Instances that wait, each for one of the Messages below, before the Run is filled: each start adds Events to it.
      const free: string[] = [];
      const left = Array.from({ length: spare }, (_, at) => `s${String(restart)}-${String(at)}`);
      await Promise.all(Array.from({ length: 6 }, async () => { for (let id = left.pop(); id !== undefined; id = left.pop()) { const own = id; await start(own).then(() => { free.push(own); }, () => undefined); } }));
      let [isFull, count] = [false, 0];
      const fillMs = Date.now();
      const kinds = new Map<string, number>();
      const filling = Promise.all(Array.from({ length: 6 }, async () => {
        while (!isFull) {
          const id = `f${String(restart)}-${String(count += 1)}`;
          await start(id).catch((error: unknown) => { const kind = kindOf(error); kinds.set(kind, (kinds.get(kind) ?? 0) + 1); });
          for (const command of [keyedPublicationOf(`to-${id}`, paid, keyOf(id)), keyedPublicationOf(`none-${id}`, paid, keyOf("nobody"))]) {
            const kind = `${command.commandId.slice(0, 4)}: ${await publish(command).catch(kindOf)}`;
            kinds.set(kind, (kinds.get(kind) ?? 0) + 1);
          }
        }
      }));
      const began = (await standing()).runId;
      let held = await standing();
      // From the second restart on the Run has to end first and the next one to fill.
      while ((held.events < leastEvents || (restart > 1 && held.runId === began && held.events > 3_700)) && Date.now() - fillMs < 200_000) { await sleep(400); held = await standing(); }
      isFull = true;
      await filling;
      held = await standing();
      tell("READING", `${what}: filled`, { ...held, messages: 2 * count, seconds: seconds(Date.now() - fillMs), outcomes: Object.fromEntries(kinds) });

      const failures = new Map<string, number>();
      let isOver = false;
      const answers: { readonly kind: "message" | "start"; readonly sentMs: number; readonly atMs: number }[] = [];
      const probing = (async () => {
        const open = new Set<Promise<void>>();
        for (let at = 0; !isOver; at += 1) {
          for (const kind of ["message", "start"] as const) {
            const [id, sentMs, target] = [`p${String(restart)}-${kind}-${String(at)}`, Date.now(), kind === "message" ? free.shift() : undefined];
            if (kind === "message" && target === undefined) continue;
            const failed = (why: string): void => { failures.set(`${kind}: ${why}`, (failures.get(`${kind}: ${why}`) ?? 0) + 1); };
            const done = answered(() => target === undefined ? start(id) : publish(keyedPublicationOf(id, paid, keyOf(target))), () => isOver, failed).then((isAnswered) => { if (isAnswered) { answers.push({ kind, sentMs, atMs: Date.now() }); if (kind === "start") free.push(id); } }).finally(() => { open.delete(done); });
            open.add(done);
          }
          await sleep(3_000);
        }
      })();
      const isAnswered = (kind: "message" | "start"): boolean => answers.some((each) => each.kind === kind);
      for (const end = Date.now() + 30_000; Date.now() < end && !(isAnswered("message") && isAnswered("start"));) await sleep(200);
      await sleep(4_000);
      const stopMs = Date.now();
      await docker("stop", "-t", "30", workers.names[0]!);
      const stopped = await standing();
      const stoppedMs = Date.now();
      await docker("rm", "--force", workers.names[0]!);
      workers.names.length = 0;
      await workers.start(name, 1, () => ({}), eighth);
      const readyMs = Date.now();
      const firstAfter = (kind: "message" | "start"): number | null => answers.filter((each) => each.kind === kind && each.atMs > readyMs).reduce<number | null>((least, { atMs }) => Math.min(least ?? Infinity, atMs), null);
      while ((firstAfter("message") === null || firstAfter("start") === null) && Date.now() - readyMs < 180_000) await sleep(250);
      await sleep(10_000);
      isOver = true;
      await probing;
      const read = { attempt: (await ingress.describe()).raw.pendingWorkflowTask?.attempt ?? 0, atMs: Date.now() };
      const runs: Run[] = [];
      for (let runId: string | null = stopped.runId; runId !== null;) {
        const events: NonNullable<Awaited<ReturnType<typeof ingress.fetchHistory>>["events"]> = (await client.workflow.getHandle(ingress.workflowId, runId).fetchHistory()).events ?? [];
        runs.push(runOf(runId, events));
        runId = events.at(-1)?.workflowExecutionContinuedAsNewEventAttributes?.newExecutionRunId ?? null;
      }
      const [run, gaps] = [runs[0]!, gapsOf(runs, read)];
      const gap = gaps.filter(({ fromMs, ms }) => fromMs + ms > readyMs || fromMs > stopMs).reduce((most, each) => each.ms > most.ms ? each : most, { run: 0, event: 0, fromMs: stopMs, ms: 0, crosses: false, refused: 0, late: 0, notFetched: 0, failed: 0, hidden: 0, isOpen: false });
      const firstTask = runs.flatMap(({ tasks }) => tasks).find(({ end, endMs }) => end === End.Completed && endMs !== null && endMs > readyMs)?.endMs ?? null;
      // Every attempt between the stop and the first completed Task, by its Events and by the number of the one that succeeded.
      const after = gaps.filter(({ fromMs, ms }) => fromMs + ms > stopMs);
      const [late, hidden] = [after.reduce((sum, each) => sum + each.late, 0), after.reduce((sum, each) => sum + each.hidden, 0)];
      const lost = firstTask === null ? Math.max(1, late + hidden) : late + hidden;
      const nothing = [...(stopped.events < validEvents ? [`only ${String(stopped.events)} Events`] : []), ...(run.taskS !== wantedS ? [`a Task had ${String(run.taskS)} s`] : [])];
      const message = firstAfter("message");
      const row: Row = { taskS: wantedS, word: nothing.length > 0 ? "SAYS NOTHING" : firstTask === null ? "NO TASK IN THREE MINUTES" : lost > 0 ? "LOST TASKS" : "LOST NONE", lost, readyToMessageS: message === null ? null : seconds(message - readyMs) };
      rows.push(row);
      const startAnswer = firstAfter("start");
      if (isSmall) {
        const [reached, nobody] = ["to-f", "none"].map((way) => [...kinds].filter(([kind]) => kind.startsWith(way)));
        const most = (found: readonly (readonly [string, number])[] | undefined): string => [...found ?? []].sort(([, left], [, right]) => right - left)[0]?.[0] ?? "none sent";
        const before = (kind: "message" | "start"): number => answers.filter((each) => each.kind === kind && each.atMs < stopMs).length;
        const wrong = [...nothing, ...(before("message") === 0 || before("start") === 0 ? ["no Message or no start answered before the stop"] : []),
          ...(most(reached).endsWith(": committed") ? [] : [`Messages to an instance: ${most(reached)}`]), ...(most(nobody).endsWith(": noMatch") ? [] : [`Messages to nobody: ${most(nobody)}`])];
        faults.push(...wrong.map((each) => `${what}: ${each}`));
      }
      tell("RESULT", `${what}:`, { word: row.word, why: nothing, eventsToRebuild: stopped.events, stopS: seconds(stoppedMs - stopMs), stopToReadyS: seconds(readyMs - stopMs), readyToFirstTaskS: firstTask === null ? "none" : seconds(firstTask - readyMs), readyToFirstMessageS: row.readyToMessageS ?? "none within three minutes",
        readyToFirstStartS: startAnswer === null ? "none within three minutes" : seconds(startAnswer - readyMs), longestMessageS: seconds(Math.max(0, ...answers.filter(({ kind }) => kind === "message").map(({ sentMs, atMs }) => atMs - sentMs))),
        longestStartS: seconds(Math.max(0, ...answers.filter(({ kind }) => kind === "start").map(({ sentMs, atMs }) => atMs - sentMs))), lostTasks: lost, lateInHistory: late, withoutEvents: hidden, notFetched: gap.notFetched, noTaskCompletedForS: seconds(gap.ms), ...gap.isOpen ? { thatStandstillStillLasts: true } : {}, changesOfRun: runs.length - 1, sendersFailedBy: Object.fromEntries([...failures].sort(([, left], [, right]) => right - left).slice(0, 8)) });
    }
  } finally {
    await workers.stop();
  }
}

await prepared();
for (const wantedS of (process.env["ORDER"] ?? "10,30").split(",").map(Number)) {
  await arm(wantedS).catch((error: unknown) => { tell("RESULT", `C, ${String(wantedS)} s: FAILED`, error instanceof Error ? error.message.slice(0, 900) : String(error)); faults.push(`${String(wantedS)} s: failed`); process.exitCode = 1; });
}
const of = (taskS: number) => { const valid = rows.filter((row) => row.taskS === taskS && row.word !== "SAYS NOTHING"); return { valid: valid.length, thatLostTasks: valid.filter(({ lost }) => lost > 0).length, lost: valid.map(({ lost }) => lost), readyToFirstMessageS: valid.map(({ readyToMessageS }) => readyToMessageS) }; };
if (isSmall) {
  if (rows.length < 2) faults.push("an arm is missing");
  console.log(`RESULT SMALL ROUND OF C: ${faults.length === 0 ? "WHOLE, C may begin" : `NOT WHOLE, C DOES NOT RUN: ${JSON.stringify(faults)}`}`);
  output("whole_c", String(faults.length === 0));
} else tell("RESULT", "C, this job's half (the word needs both jobs):", { "10 s": of(10), "30 s": of(30) });
process.exit();
