/**
 * An instance that threw a Signal and that no Worker can replay from then on, on the pinned server: the ingress takes the hand-off,
 * is given no answer, reads the Signal in the instance's history, and goes on. Nor does it wait where it tells such an instance
 * that a registration was refused. Its rules in detail are simulated
 * (`silent-sender.test.ts`, `population-activities.test.ts`).
 *
 * One hand-off it cannot read there: one that a refused delivery named before any offer told it. For that it waits without an
 * end, and the backup guide tells an operator to delete the instance. Its commands are run here as they are printed.
 */
import assert from "node:assert/strict";
import { spawn } from "node:child_process";
import { randomUUID } from "node:crypto";
import { mkdtemp, readFile, rm, symlink } from "node:fs/promises";
import os from "node:os";
import path from "node:path";
import { after, before, test } from "node:test";
import { fileURLToPath } from "node:url";

import { Client } from "@temporalio/client";
import { MockActivityEnvironment, type TestWorkflowEnvironment } from "@temporalio/testing";
import { DefaultLogger, Runtime, Worker, type LogEntry } from "@temporalio/worker";

import { ProcessClient, Scheduling, inputUpdateId } from "@bpmn-lean/temporal-host/client";
import { PopulationStandCause } from "@bpmn-lean/temporal-host/host";
import { createCachedLocalEnvironment, temporalCliVersion } from "@bpmn-lean/temporal-host/testing";
import { loadWorkflowBundle, workerParts } from "@bpmn-lean/temporal-host/worker";

import type { PopulationActivities } from "../../src/population-contract.ts";
import { startedBy, wireProgram } from "../fixtures/boundary-sequence.ts";
import { completeTask, instanceId } from "../fixtures/capacity-journey.ts";
import { createdPopulation } from "../fixtures/created-population.ts";
import { hasUserTask, servedBy, until } from "../fixtures/live-instance.ts";
import { bundleOfRelease } from "../fixtures/other-release.ts";
import { flows, user } from "../fixtures/service-tasks.ts";

const { EngineWorker } = await import(new URL("../../dist/engine-worker.js", import.meta.url).href) as typeof import("../../src/engine-worker.ts");
const { createPopulationActivities } = await import(new URL("../../dist/population-activities.js", import.meta.url).href) as typeof import("../../src/population-activities.ts");
const { silenceLimit } = await import(new URL("../../dist/population-silent.js", import.meta.url).href) as typeof import("../../src/population-silent.ts");

const temporalCli = fileURLToPath(new URL("../../../../.cache/temporal-cli/", import.meta.url));
const config = { scheduling: Scheduling.Durable, historyEventBudget: null };
const signal = (element: "intermediateCatchEvent" | "intermediateThrowEvent", id: string): string =>
  `<bpmn:${element} id="${id}"><bpmn:signalEventDefinition id="${id}D" signalRef="S"/></bpmn:${element}>`;
const listening = await wireProgram("signal", ["S"], [signal("intermediateCatchEvent", "Heard"), user("Next"),
  flows(["Start", "Heard"], ["Heard", "Next"], ["Next", "End"])].join(""));
const throwing = await wireProgram("signal", ["S"], [user("Before"), signal("intermediateThrowEvent", "Throw"), user("Next"),
  flows(["Start", "Before"], ["Before", "Throw"], ["Throw", "Next"], ["Next", "End"])].join(""));

let environment: TestWorkflowEnvironment;
/** What the Workers of this file wrote into their log, from a warning on. */
const logged: LogEntry[] = [];

before(async () => {
  Runtime.install({ logger: new DefaultLogger("WARN", (entry) => {
    logged.push(entry);
    process.stderr.write(`${entry.level} ${entry.message}\n`);
  }) });
  environment = await createCachedLocalEnvironment({ identity: "silent-sender", downloadDirectory: temporalCli });
}, { timeout: 60_000 });
after(async () => { await environment.teardown(); }, { timeout: 60_000 });

/** Completes `task`, whose answer may come long after its commit or, without the Worker that owes it, not at all. */
async function completing(processes: ProcessClient, workflowId: string, task: string): Promise<void> {
  const stimulus = completeTask(`complete-${task}`, task, 1);
  const answer = await processes.command(workflowId, stimulus, inputUpdateId("command", stimulus));
  assert.equal(answer.outcome, "committed", JSON.stringify(answer));
}
/** What `seen` shows of what `sending` does. A sending that fails first ends the test with its reason, in place of a wait for what cannot come. */
const effectOf = <T>(sending: Promise<unknown>, seen: Promise<T>): Promise<T> => Promise.race([seen, sending.then(() => seen)]);

test("the Signal of an instance that no Worker can replay once it offered it reaches its receiver, and the population goes on", { timeout: 170_000 }, async (context) => {
  const id = randomUUID();
  // The release that breaks the thrower knows it by `silent` in its name, and serves it alone.
  const [queue, throwersQueue, thrower, listener] = [`sender-${id}`, `sender-${id}-throws`, `sender-silent-${id}`, `sender-hears-${id}`];
  const { nativeConnection: connection, client } = environment;
  const [processes, throwers] = [new ProcessClient(client, queue), new ProcessClient(client, throwersQueue)];
  const population = await createdPopulation(client, queue, queue, config);
  const chain = client.workflow.getHandle(thrower);
  const start = { kind: "start", commandId: "start", variables: [] };
  // One limit for all waits together, before the test's own, so that a wait that ends says for what.
  const over = Date.now() + 155_000;
  const reached: typeof until = (label, read, done) => until(label, read, done, over - Date.now());

  await servedBy(connection, queue, [], () => servedBy(connection, throwersQueue, [], async () => {
    for (const [index, program] of [listening, throwing, await startedBy("message", "M")].entries()) {
      const deployed = await population.registerDeployment({ deploymentRequestId: String(index), label: null, digest: String(index), program });
      assert.equal("deploymentId" in deployed && deployed.deploymentId, index + 1);
    }
    assert.equal((await processes.start({ workflowId: listener, program: listening, config, population: { population: queue, deploymentId: 1 },
      start: { ...start, instanceId: "listener" } })).outcome, "committed");
    assert.equal((await throwers.start({ workflowId: thrower, program: throwing, config, population: { population: queue, deploymentId: 2 },
      start: { ...start, instanceId } })).outcome, "committed");
    await reached("the listener in the registry", () => population.standing(), ({ waiting }) => waiting?.instances.held === 1);
  }));

  // Nobody serves the ingress while the Signal is thrown, so it stands in the instance's offer alone.
  await servedBy(connection, throwersQueue, [], async () => {
    // Its answer waits for the ingress to take the offer, and who sent it may hear that its Worker went. The offer proves the commit.
    await effectOf(completing(throwers, thrower, "Before"),
      reached("the offer", async () => (await chain.describe()).raw.pendingActivities ?? [], (pending) => pending.some(({ activityType }) => activityType?.name === "offerEmit")));
  });

  const { engine, waiting } = workerParts({ taskQueue: throwersQueue, effects: [], scriptTimeoutMs: 1_000 });
  const breaking = await EngineWorker.create({ connection, ...engine, workflowBundle: await bundleOfRelease("unreplayable-workflows"), maxCachedWorkflows: 0 });
  const answering = await Worker.create({ connection, ...waiting });
  await breaking.runUntil(answering.runUntil(async () => {
    await assert.rejects(throwers.hostView(thrower), "no Worker can replay it");
    await servedBy(connection, queue, [], async () => {
      const began = performance.now();
      const after = (): string => `after ${String(Math.round(performance.now() - began))} ms`;
      await reached("the listener went on", () => processes.hostView(listener), hasUserTask("Next"));
      context.diagnostic(`the Signal arrived ${after()}`);
      // Sent only now, since one sent before the offer came again could go first. Its caller may hear that the population stands; its record tells what became of it.
      population.command("publish", { commandId: "behind", address: { name: "M" }, criteria: [], variables: [], mode: "any" }).catch(() => undefined);
      const told = await reached("the Message behind it", () => population.result("behind"), ({ kind }) => kind === "settled");
      context.diagnostic(`the Message behind it was answered ${after()}`);
      assert.ok(told.kind === "settled" && "resolution" in told.answer, JSON.stringify(told));
      assert.equal((told.answer.resolution as { readonly kind?: string }).kind, "fanOut");
      // As the ingress does it, of a revision that the instance never handed over, so that it changes nothing there.
      const workersClient = new Client({ connection, namespace: client.options.namespace });
      await new MockActivityEnvironment(undefined, { client: workersClient }).run(createPopulationActivities().refuseRegistration,
        { workflowId: thrower, refusal: { revision: 1_000, code: "host.population.registryShardFull" } });
      // The server writes a Signal only once no Workflow Task is under way, and each failing one of the thrower's is until its 30 s are over.
      const signals = await reached("both Signals in the thrower's history", async () => (await chain.fetchHistory()).events?.flatMap(
        ({ workflowExecutionSignaledEventAttributes: told }) => told?.signalName ?? []) ?? [], (names) => names.includes("registrationRefused"));
      assert.deepEqual(signals, ["emitSettled", "registrationRefused"], "it is told once that its Signal is dealt with");
      context.diagnostic(`the thrower's history held both Signals ${after()}`);
    });
  }));
  assert.equal((await chain.describe()).status.name, "RUNNING", "it goes on once a Worker can replay it");
});

/** Waits for the event `definition` at `id`. */
const catching = (id: string, definition: string): string => `<bpmn:intermediateCatchEvent id="${id}">${definition}</bpmn:intermediateCatchEvent>`;
const asksFor = (event: "message" | "signal", name: string) => wireProgram(event, [name],
  [catching("Heard", `<bpmn:${event}EventDefinition id="HeardD" ${event}Ref="${name}"/>`), user("Next"), flows(["Start", "Heard"], ["Heard", "Next"], ["Next", "End"])].join(""));
/** Throws `S` after its task `Before` and `T` after `Middle`. Beside these it waits for the Message `M`, upon which it throws too, so that it refuses `M` while it owes a hand-off. */
const throwingTwice = await wireProgram("message", ["M"], [`<bpmn:parallelGateway id="Fork"/>`, catching("Asked", `<bpmn:messageEventDefinition id="AskedD" messageRef="M"/>`),
  signal("intermediateThrowEvent", "Third"), user("Before"), signal("intermediateThrowEvent", "First"), user("Middle"),
  signal("intermediateThrowEvent", "Second").replace(`signalRef="S"`, `signalRef="T"`), user("Next"),
  flows(["Start", "Fork"], ["Fork", "Asked"], ["Asked", "Third"], ["Third", "End"], ["Fork", "Before"], ["Before", "First"], ["First", "Middle"], ["Middle", "Second"], ["Second", "Next"], ["Next", "End"])].join(""),
  "S", { beside: `<bpmn:signal id="T" name="T"/>` });

/** The commands that the backup guide prints for such an instance, in their order: the deletion, and by which one sees that it is over. */
async function guidesCommands(): Promise<readonly [string, string]> {
  const guide = await readFile(new URL("../../../../docs/BACKUP-AND-RESTORE-GUIDE.md", import.meta.url), "utf8");
  const section = guide.split("\n## ").find((text) => text.startsWith("If the engine waits for one instance without an end\n")) ?? "";
  const [deletes, looks, ...others] = [...section.matchAll(/^ *```sh\n(?<text>.*?)\n *```$/gmsu)].map((block) => block.groups!["text"]!);
  assert.ok(deletes !== undefined && looks !== undefined && others.length === 0, "it prints two commands");
  const ahead = section.slice(0, section.indexOf("```sh"));
  for (const told of ["the instance with its open tasks and its history in Temporal", "the Signals that it still owes", "The command asks once, `Delete Workflow \"…\"? y/N`", "Without a `y` nothing is deleted"]) {
    assert.ok(ahead.includes(told), `the guide says before the command what is lost and what it asks: ${told}`);
  }
  return [deletes, looks];
}

/** What `command` says and how it ends when a person pastes it with their own values and then types `typed`. */
async function pasted(command: string, programs: string, values: Readonly<Record<string, string>>, typed = ""): Promise<Readonly<{ status: number | null; output: string }>> {
  const text = Object.entries(values).reduce((all, [name, value]) => {
    assert.ok(all.includes(name), `the command has a place for ${name}`);
    return all.replace(name, value);
  }, command);
  const child = spawn("bash", ["-c", text], { stdio: ["pipe", "pipe", "pipe"], timeout: 30_000, env: { ...process.env, PATH: `${programs}${path.delimiter}${process.env["PATH"] ?? ""}` } });
  // A command that ends before it reads leaves nobody to type to; how it ended tells why.
  child.stdin.on("error", () => undefined).end(typed);
  let output = "";
  for (const stream of [child.stdout, child.stderr]) stream.setEncoding("utf8").on("data", (part: string) => { output += part; });
  return new Promise((resolve, reject) => {
    child.once("error", reject);
    child.once("close", (status) => { resolve({ status, output }); });
  });
}

// Whether a release changes just between a refusal and the question behind it is chance, so the test holds that one question back
// until it did. The refusal, the owed Signal, both failed readings and the waiting are the product's own.
test("the guide's deletion ends the wait for a Signal that neither a Query nor the history tells, and loses that instance and that Signal alone (the question held back until the release changed)", { timeout: 175_000 }, async (context) => {
  const [deletes, looks] = await guidesCommands();
  const id = randomUUID();
  const [queue, throwersQueue, thrower] = [`owing-${id}`, `owing-${id}-throws`, `owing-silent-${id}`];
  const { nativeConnection: connection, client } = environment;
  const [processes, throwers] = [new ProcessClient(client, queue), new ProcessClient(client, throwersQueue)];
  const population = await createdPopulation(client, queue, queue, config);
  const chain = client.workflow.getHandle(thrower);
  const over = Date.now() + 165_000;
  const reached: typeof until = (label, read, done) => until(label, read, done, over - Date.now());
  const programs = [await asksFor("signal", "S"), await asksFor("signal", "T"), await asksFor("message", "B"), throwingTwice];
  const [hearsS, hearsT, hearsB] = ["S", "T", "B"].map((name) => `owing-hears-${name}-${id}`) as [string, string, string];
  const atRest = (workflowId: string) => reached(`${workflowId} at rest`, async () => (await client.workflow.getHandle(workflowId).describe()).raw,
    ({ pendingWorkflowTask, pendingActivities }) => pendingWorkflowTask == null && (pendingActivities ?? []).length === 0);

  await servedBy(connection, queue, [], () => servedBy(connection, throwersQueue, [], async () => {
    for (const [index, program] of programs.entries()) {
      const deployed = await population.registerDeployment({ deploymentRequestId: String(index), label: null, digest: String(index), program });
      assert.equal("deploymentId" in deployed && deployed.deploymentId, index + 1);
    }
    for (const [index, [workflowId, name, by]] of ([[hearsS, "S", processes], [hearsT, "T", processes], [hearsB, "B", processes], [thrower, instanceId, throwers]] as const).entries()) {
      const { outcome } = await by.start({ workflowId, program: programs[index]!, config, population: { population: queue, deploymentId: index + 1 },
        start: { kind: "start", commandId: "start", instanceId: name, variables: [] } });
      assert.equal(outcome, "committed");
    }
    await reached("all four in the registry", () => population.standing(), ({ waiting }) => waiting?.instances.held === 4);
    for (const workflowId of [hearsS, hearsT, hearsB, thrower]) await atRest(workflowId);
  }));

  const { engine, waiting } = workerParts({ taskQueue: throwersQueue, effects: [], scriptTimeoutMs: 1_000 });
  const offers = async (): Promise<number> => (await chain.fetchHistory()).events?.filter(({ activityTaskScheduledEventAttributes: asked }) => asked?.activityType?.name === "offerEmit").length ?? 0;
  const ingress = workerParts({ taskQueue: queue, effects: [], scriptTimeoutMs: 1_000 });
  const [asked, changed] = [Promise.withResolvers<number>(), Promise.withResolvers<void>()];
  let first: number | null = null;
  const { readPopulationIntents } = ingress.engine.activities as PopulationActivities;
  const holding = { ...ingress.engine.activities, readPopulationIntents: async (request: Parameters<typeof readPopulationIntents>[0]) => {
    first ??= request.revision;
    if (request.revision !== first) {
      asked.resolve(request.revision);
      await changed.promise;
    }
    return readPopulationIntents(request);
  } };
  // The held attempt has a minute, so the other release is made before it begins.
  const [workflowBundle, unreplayable] = [await loadWorkflowBundle(), await bundleOfRelease("unreplayable-workflows")];
  const usual = silenceLimit.ms;
  const folder = await mkdtemp(path.join(os.tmpdir(), "bpmn-lean-temporal-"));
  try {
    await symlink(path.join(temporalCli, `temporal-${temporalCliVersion}`), path.join(folder, "temporal"));
    // Its offers have no Worker, so the first one goes on waiting and the second Signal is never offered.
    const present = await EngineWorker.create({ connection, ...engine, workflowBundle });
    const serving = await EngineWorker.create({ connection, ...ingress.engine, activities: holding, workflowBundle });
    const answering = await Worker.create({ connection, ...ingress.waiting });
    // A Worker ends only with its Activities, so whatever fails lets the held question go first.
    const letGo = (work: () => Promise<void>) => () => work().finally(() => { changed.resolve(); });
    await serving.runUntil(answering.runUntil(letGo(async () => {
      const owed = await present.runUntil(async () => {
        for (const [done, next] of [["Before", "Middle"], ["Middle", "Next"]] as const) {
          await effectOf(completing(throwers, thrower, done), reached(`the commit of ${done}`, () => throwers.hostView(thrower), hasUserTask(next)));
        }
        const naming = population.command("publish", { commandId: "names-it", address: { name: "M" }, criteria: [], variables: [], mode: "any" });
        return Promise.race([effectOf(naming, asked.promise), new Promise<never>((_resolve, reject) => { setTimeout(() => { reject(new Error("the ingress never asked for the second hand-off")); }, 60_000).unref(); })]);
      });
      assert.equal(await offers(), 1, "the history holds the offer of the first Signal alone");
      await reached("the receiver of the first Signal went on", () => processes.hostView(hearsS), hasUserTask("Next"));

      silenceLimit.ms = 10_000;
      const breaking = await EngineWorker.create({ connection, ...engine, workflowBundle: unreplayable, maxCachedWorkflows: 0 });
      const offering = await Worker.create({ connection, ...waiting });
      await breaking.runUntil(offering.runUntil(async () => {
        await assert.rejects(throwers.hostView(thrower), "no Worker can replay it");
        changed.resolve();
        const named = await reached("the page's word on whom the engine waits for", async () => (await population.standing()).stands, (stands) => stands.some(({ cause }) => cause === PopulationStandCause.InstanceSilent));
        assert.deepEqual(named.flatMap((stand) => stand.cause === PopulationStandCause.InstanceSilent ? [[stand.chain.workflowId, stand.others]] : []), [[thrower, 0]]);
        const line = (says: string) => logged.find(({ message, meta }) => message.startsWith(says) && meta?.["workflowId"] === thrower);
        assert.ok(line("an instance does not say which Signals it threw") !== undefined, "the log names the Workflow, by which the guide has it deleted");
        population.command("publish", { commandId: "behind", address: { name: "B" }, criteria: [], variables: [], mode: "any" }).catch(() => undefined);
        await reached("the Message behind it", () => population.result("behind"), ({ kind }) => kind === "pending");

        const values = { ADDRESS: environment.address, NAMESPACE: client.options.namespace, "WORKFLOW ID": thrower };
        const began = performance.now();
        const after = (): string => `after ${String(Math.round(performance.now() - began))} ms`;
        const question = `Delete Workflow "${thrower}"? y/N`;
        for (const typed of ["n\n", "\n"]) {
          const kept = await pasted(deletes, folder, values, typed);
          assert.ok(kept.status !== 0 && kept.output.includes(question), `after ${JSON.stringify(typed)}: ${kept.output}`);
          // A running one would be terminated first.
          assert.equal((await chain.describe()).status.name, "RUNNING", `${JSON.stringify(typed)} deletes nothing`);
        }
        const deleted = await pasted(deletes, folder, values, "y\n");
        context.diagnostic(`the deletion ended with ${String(deleted.status)} ${after()}: ${deleted.output.trim()}`);
        assert.equal(deleted.status, 0, deleted.output);
        assert.ok(deleted.output.includes(question), "it asks with the Workflow ID, as the guide says");
        const gone = await reached("the end of the deletion", () => pasted(looks, folder, values), ({ status }) => status !== 0);
        context.diagnostic(`Temporal holds it no more ${after()}: ${gone.output.trim()}`);
        assert.match(gone.output, /not found/iu);

        await reached("the receiver of the Message behind it went on", () => processes.hostView(hearsB), hasUserTask("Next"));
        context.diagnostic(`the population went on ${after()}`);
        assert.equal(line("Temporal holds an instance no more whose Signals were to be delivered")?.meta?.["revision"], owed);
        assert.deepEqual((await reached("the end of the standing", () => population.standing(), ({ stands }) => stands.length === 0)).stands, []);
        const answered = await reached("the answer of the Message that named it", () => population.result("names-it"), ({ kind }) => kind === "settled");
        context.diagnostic(`the Message that the deleted instance waited for: ${JSON.stringify(answered)}`);
        assert.ok(hasUserTask("Next")(await processes.hostView(hearsS)), "the Signal that was delivered before stays delivered");
        assert.deepEqual((await processes.hostView(hearsT)).view?.openWaits.map(({ id: wait }) => wait.elementId), ["Heard"], "whoever waits for the lost Signal goes on waiting");
      }));
    })));
  } finally {
    silenceLimit.ms = usual;
    await rm(folder, { recursive: true, force: true });
  }
});
