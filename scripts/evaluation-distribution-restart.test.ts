import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { existsSync } from "node:fs";
import { chmod, mkdir, mkdtemp, readFile, rm, writeFile } from "node:fs/promises";
import os from "node:os";
import path from "node:path";
import test from "node:test";

import { backupGuideCommands, blocksMissingFrom, everyPrintedBlock, guide, headingsRunWithCompose, printedBlocks } from "./backup-guide-commands.ts";
import { HangingService, hangCommands, hangCompose, proveMessageOutlastsHang, proveRecoveryWorkerWorksAgain, proveRestartPreservesWork, restartCommands, restoreCommand } from "./evaluation-distribution-restart.ts";
import type { RestartProofHost } from "./evaluation-distribution-restart.ts";

type FetchInput = Parameters<typeof fetch>[0];
type FetchInit = Parameters<typeof fetch>[1];

type Recorded = Readonly<{ method: string; path: string; contentType: string | null; body: unknown }>;

/**
 * The slice of the platform's public API the proof uses, over in-memory state, with the shape the platform's
 * contracts publish (`platform/contracts/src`): deployment, start, the task inbox, claim and completion. `onRestart`
 * says what a restart does to the work, which is the whole variable of the proof.
 */
class FakePlatform {
  readonly requests: Recorded[] = [];
  readonly onRestart: "keepsWork" | "losesWork" | "dropsClaim";
  /** Reads before the inbox lists a started instance's task, like the background projection refresh. */
  projectionLag = 2;
  /** Requests that fail with a connection error, like the API while its stack is coming back. */
  outage = 0;
  #instance: string | undefined;
  #claim: { actorId: string; generation: number } | null = null;
  #completed = false;

  constructor(onRestart: FakePlatform["onRestart"]) {
    this.onRestart = onRestart;
  }

  restart(): void {
    this.requests.push({ method: "RESTART", path: "", contentType: null, body: null });
    this.outage = 3;
    this.projectionLag = 1;
    if (this.onRestart === "losesWork") this.#instance = undefined;
    if (this.onRestart === "dropsClaim") this.#claim = null;
  }

  readonly fetch = async (input: FetchInput, init?: FetchInit): Promise<Response> => {
    const url = new URL(String(input));
    const method = init?.method ?? "GET";
    const body = typeof init?.body === "string" ? JSON.parse(init.body) as unknown : init?.body;
    this.requests.push({ method, path: `${url.pathname}${url.search}`, contentType: new Headers(init?.headers).get("content-type"), body });
    if (this.outage > 0) {
      this.outage -= 1;
      throw new TypeError("fetch failed");
    }
    const json = (status: number, value: unknown) => new Response(JSON.stringify(value), { status, headers: { "content-type": "application/json" } });
    const definition = { processId: "Process_UserTaskMetadata", version: 1 };
    const task = { processInstanceId: "I-1", elementId: "UserTask_Approve", activation: 1 };
    if (method === "POST" && url.pathname === "/api/v1/definitions") return json(201, { status: "deployed", definition, notices: [] });
    if (method === "GET" && url.pathname === "/api/v1/definitions") return json(200, { definitions: [definition] });
    if (method === "PUT" && url.pathname.startsWith("/api/v1/definitions/Process_UserTaskMetadata/versions/1/starts/")) {
      this.#instance = "I-1";
      return json(201, { status: "started", contentCompared: true, instance: { processInstanceId: "I-1", definition } });
    }
    if (method === "GET" && url.pathname === "/api/v1/work-tasks") {
      if (this.projectionLag > 0) {
        this.projectionLag -= 1;
        return json(200, { tasks: [] });
      }
      const open = this.#instance !== undefined && !this.#completed;
      return json(200, { tasks: open ? [{
        task: { id: task, name: "Approve", state: "active" },
        hostingInstance: { processInstanceId: "I-1", definition },
        claimGeneration: this.#claim?.generation ?? 0,
        claim: this.#claim,
        claimableByCurrentActor: true,
      }] : [] });
    }
    if (method === "PUT" && url.pathname === "/api/v1/work-tasks/I-1/UserTask_Approve/1/claim") {
      this.#claim = { actorId: "demo-user", generation: 1 };
      return json(200, { taskId: task, claim: this.#claim });
    }
    const completion = /^\/api\/v1\/work-task-completions\/(?<action>.+)$/u.exec(url.pathname);
    if (method === "PUT" && completion?.groups?.["action"] !== undefined) {
      this.#completed = true;
      return json(200, { state: "committed", actionId: decodeURIComponent(completion.groups["action"]), taskId: task });
    }
    return json(404, { error: "unrouted" });
  };
}

function host(platform: FakePlatform, overrides: Partial<RestartProofHost> = {}): { host: RestartProofHost; events: string[] } {
  const events: string[] = [];
  let clock = 0;
  return {
    events,
    host: {
      origin: "http://127.0.0.1:3000",
      fetch: platform.fetch,
      restart: async () => {
        events.push("restart");
        platform.restart();
      },
      sleep: async (ms) => {
        clock += ms;
      },
      now: () => clock,
      source: new TextEncoder().encode("<definitions/>"),
      token: "t",
      log: () => undefined,
      ...overrides,
    },
  };
}

test("work created before the restart is claimed, still open after it, and completes", async () => {
  const platform = new FakePlatform("keepsWork");
  const { host: proof, events } = host(platform);
  const report = await proveRestartPreservesWork(proof);
  assert.deepEqual(report, { processId: "Process_UserTaskMetadata", version: 1, processInstanceId: "I-1", claimGeneration: 1 });
  assert.deepEqual(events, ["restart"]);
  const at = (matches: (request: Recorded) => boolean): number => platform.requests.findIndex(matches);
  const restart = at((request) => request.method === "RESTART");
  const claim = at((request) => request.path.endsWith("/claim"));
  const completion = at((request) => request.path.startsWith("/api/v1/work-task-completions/"));
  assert.ok(0 < claim && claim < restart && restart < completion, "deploy, start and claim come before the restart, the completion after it");
  assert.match(platform.requests[0]!.path, /^\/api\/v1\/definitions\?sourceId=restart-proof-t\.bpmn&semanticProfile=cibseven-2\.2\.0$/u);
  const deployment = platform.requests[0]!;
  assert.equal(deployment.contentType, "application/bpmn+xml");
  assert.deepEqual(platform.requests[completion]!.body, {
    taskId: { processInstanceId: "I-1", elementId: "UserTask_Approve", activation: 1 },
    expectedClaimGeneration: 1,
    submittedValues: [{ key: "approved", value: { kind: "boolean", value: true } }],
  });
});

test("a restart that loses the Process instance fails the proof", async () => {
  const platform = new FakePlatform("losesWork");
  await assert.rejects(proveRestartPreservesWork(host(platform).host), /User Task after the restart was not observed within 180000 ms/u);
  assert.equal(platform.requests.some((request) => request.path.startsWith("/api/v1/work-task-completions/")), false);
});

test("a restart that drops the claim fails the proof before anything is completed", async () => {
  const platform = new FakePlatform("dropsClaim");
  await assert.rejects(proveRestartPreservesWork(host(platform).host), /claim changed across the restart/u);
  assert.equal(platform.requests.some((request) => request.path.startsWith("/api/v1/work-task-completions/")), false);
});

test("a task nobody can claim fails the proof instead of waiting", async () => {
  const platform = new FakePlatform("keepsWork");
  const fetchTasks = platform.fetch;
  const unclaimable = async (input: FetchInput, init?: FetchInit): Promise<Response> => {
    const response = await fetchTasks(input, init);
    if (new URL(String(input)).pathname !== "/api/v1/work-tasks") return response;
    const value = await response.json() as { tasks: Array<Record<string, unknown>> };
    return new Response(JSON.stringify({ tasks: value.tasks.map((task) => ({ ...task, claimableByCurrentActor: false })) }), {
      status: 200, headers: { "content-type": "application/json" },
    });
  };
  await assert.rejects(proveRestartPreservesWork(host(platform, { fetch: unclaimable }).host), /cannot claim the proof task/u);
});

test("a rejected completion fails the proof at once", async () => {
  const platform = new FakePlatform("keepsWork");
  const fetchAll = platform.fetch;
  const rejecting = async (input: FetchInput, init?: FetchInit): Promise<Response> =>
    new URL(String(input)).pathname.startsWith("/api/v1/work-task-completions/")
      ? new Response(JSON.stringify({ state: "rejected" }), { status: 200, headers: { "content-type": "application/json" } })
      : fetchAll(input, init);
  await assert.rejects(proveRestartPreservesWork(host(platform, { fetch: rejecting }).host), /"state":"rejected"/u);
});

test("both stacks restart from what they already have, and never build or pull", () => {
  const source = restartCommands("source");
  assert.deepEqual(source, [
    ["docker", "compose", "down", "--remove-orphans"],
    ["docker", "compose", "up", "--no-build", "--pull", "never", "--wait"],
  ]);
  assert.equal(source.flat().includes("--volumes"), false, "a restart keeps the named volumes");
  assert.deepEqual(restartCommands("published", "deploy/evaluation/demo"), [
    ["deploy/evaluation/demo", "stop"],
    ["deploy/evaluation/demo", "start"],
  ]);
  assert.throws(() => restartCommands("published"), /launcher/u);
});

test("a Message sent while the Worker hangs is sent again until the engine took it, and a refusal ends the proof at once", async () => {
  const messageStart = { startEventId: "Start" };
  for (const [last, pending] of [["accepted", 3], ["refused", 0]] as const) {
    const events: string[] = [];
    let left: number = pending;
    const { host: proof } = host(new FakePlatform("keepsWork"), { fetch: async (input, init) => {
      const { pathname } = new URL(String(input));
      const json = (status: number, value: unknown) => new Response(JSON.stringify(value), { status });
      if (pathname === "/api/v1/definitions") return json(201, { status: "deployed", definition: { processId: "P", version: 2, startCapabilities: { messageStarts: [messageStart], timerStarts: [] } } });
      assert.equal(pathname, "/api/v1/message-start-publications/hang-proof-t");
      assert.deepEqual(JSON.parse(String(init?.body)), { definition: { processId: "P", version: 2 }, messageStart });
      events.push("sent");
      left -= 1;
      return left === 0 ? json(503, { error: { code: "startUndecided" } }) : left > 0 ? json(202, { status: "pending" }) : json(last === "refused" ? 422 : 201, { status: last });
    } });
    const sent = proveMessageOutlastsHang(proof, new Uint8Array(), async () => { events.push("hangs"); });
    if (last === "refused") await assert.rejects(sent, /"status":"refused"/u);
    else assert.equal(await sent, 3_000);
    assert.deepEqual(events, ["hangs", ...Array.from({ length: pending + 1 }, () => "sent")]);
  }
});

test("the restarted recovery Worker is proven by the task of an instance that was started while it hung", async () => {
  const seen: string[] = [];
  const platform = new FakePlatform("keepsWork");
  const { host: proof } = host(platform);
  const mark = (event: string) => async () => { seen.push(`${event} after ${platform.requests.map(({ method }) => method).join(" ")}`); };
  await proveRecoveryWorkerWorksAgain(proof, mark("hangs"), mark("ended"));
  assert.deepEqual(seen, ["hangs after POST", "ended after POST PUT"]);
  assert.deepEqual(platform.requests.slice(2).map(({ path: asked }) => asked), Array.from({ length: 3 }, () => "/api/v1/work-tasks"));

  const unread = new FakePlatform("keepsWork");
  unread.projectionLag = Number.POSITIVE_INFINITY;
  await assert.rejects(proveRecoveryWorkerWorksAgain(host(unread).host, async () => undefined, async () => undefined),
    /User Task of the instance started while the recovery Worker hung was not observed within 90000 ms/u);
});

test("a Worker counts as healthy again only once its container runs", () => {
  assert.match(hangCommands("/tmp/hang.compose.yaml", HangingService.Recovery).healthy.at(-1)!,
    /^tries=90; until test "\$\(docker inspect --format '\{\{\.State\.Status\}\} \{\{\.State\.Health\.Status\}\}' .+ = "running healthy"; do .+ sleep 1; done$/u);
});

test("the file that makes a Worker hang does so in the Worker's program alone, once, and a shell can read the commands of the proof", async () => {
  const options = [...hangCompose.matchAll(/^ {2}(?<service>\S+):\n {4}environment:\n {6}NODE_OPTIONS: "(?<option>[^"]+)"$/gmu)].map(({ groups }) => groups!);
  assert.deepEqual(options.map(({ service }) => service), Object.values(HangingService));
  const [option, ...others] = new Set(options.map((each) => each["option"]));
  assert.deepEqual(others, []);
  assert.doesNotMatch(option!, /[\s$]/u, "Node splits at blanks and Compose replaces what follows a dollar");
  const folder = await mkdtemp(path.join(os.tmpdir(), "hang-hook-"));
  try {
    const hangs = path.join(folder, "hang");
    const hook = option!.replaceAll(encodeURIComponent("/tmp/hang"), encodeURIComponent(hangs));
    await mkdir(path.join(folder, "platform-recovery-worker/dist"), { recursive: true });
    // A Worker's program under its name stands once the file is there, which it takes away first; any other goes on to its end.
    for (const [name, stands] of [["main.js", false], ["evaluation-worker-main.js", true], ["platform-recovery-worker/dist/main.js", true]] as const) {
      await writeFile(path.join(folder, name), "setTimeout(() => process.exit(0), 1_000);");
      await writeFile(hangs, "");
      const { status, signal } = spawnSync(process.execPath, [hook, path.join(folder, name)], { timeout: 5_000, killSignal: "SIGKILL" });
      assert.deepEqual([status, signal], stands ? [null, "SIGKILL"] : [0, null], name);
      assert.equal(existsSync(hangs), !stands, name);
    }
  } finally {
    await rm(folder, { recursive: true, force: true });
  }
  for (const command of Object.values(HangingService).flatMap((service) => Object.values(hangCommands("/tmp/a folder/hang.compose.yaml", service)))) {
    const { status, stderr } = spawnSync(command[0]!, ["-n", "-c", command.at(-1)!], { encoding: "utf8" });
    assert.deepEqual([status, stderr], [0, ""], command.at(-1));
  }
});

// The lanes that run the guide's commands start seldom or late, so what can be known of them without a server is held here.
test("a shell can read every command that the backup guide prints, and the walk through those for Compose", async () => {
  const [shell, ...args] = await restoreCommand();
  const printed = (await everyPrintedBlock(guide)).filter(({ language }) => language === "sh").map(({ text }) => text);
  assert.ok(printed.length > 0);
  for (const script of [args.at(-1)!, ...printed]) {
    const { status, stderr } = spawnSync(shell!, ["-n", "-c", script], { encoding: "utf8" });
    assert.deepEqual([status, stderr], [0, ""], script);
  }
  // The walk joins the last commands by && to read what they print.
  assert.deepEqual(await blocksMissingFrom([args.at(-1)!, args.at(-1)!.replaceAll(" && ", "\n")], guide, headingsRunWithCompose), []);
  await assert.rejects(printedBlocks(guide, "Local mode", "sql"), /prints no command/u);
  await assert.rejects(backupGuideCommands("No such heading"), /has no heading/u);
});

test("a block of the guide pasted into a shell that goes on after an error stops at the first one and never says that it worked", async () => {
  const folder = await mkdtemp(path.join(os.tmpdir(), "bpmn-lean-pasted-"));
  try {
    const [BACKUPS, bin, log] = [path.join(folder, "backup"), path.join(folder, "bin"), path.join(folder, "log")];
    await Promise.all([mkdir(BACKUPS), mkdir(bin)]);
    // Stands for Docker: writes down what it is asked and fails at the words in REFUSED.
    await writeFile(path.join(bin, "docker"), '#!/bin/sh\nprintf \'%s\\n\' "$*" >> "$LOG"\ncase "$*" in *"$REFUSED"*) echo refused >&2; exit 1;; esac\n');
    await chmod(path.join(bin, "docker"), 0o755);
    /** What the paste prints and what Docker was asked; the shell itself goes on to the end. */
    const paste = async (block: string, REFUSED: string): Promise<Readonly<{ output: string; asked: string }>> => {
      await writeFile(log, "");
      const { stdout, stderr } = spawnSync("bash", [], {
        input: `${block}\necho "the shell goes on"\n`, encoding: "utf8",
        env: { PATH: `${bin}${path.delimiter}${process.env["PATH"] ?? ""}`, LOG: log, REFUSED, BACKUPS, BEFORE: "before_20261231_102619", COPY: path.join(BACKUPS, "platform.dump") },
      });
      assert.match(stdout, /^the shell goes on$/mu, stderr);
      return { output: stdout + stderr, asked: await readFile(log, "utf8") };
    };
    const [keep, putBack] = await printedBlocks(guide, "Putting back Product 2's database with Compose");

    const missing = await paste(keep!, "nothing");
    assert.equal(missing.asked, "", "nothing is touched while the backup is not there");
    assert.doesNotMatch(missing.output, /is kept/u);
    await writeFile(path.join(BACKUPS, "platform.dump"), "");
    assert.equal((await paste(keep!, "nothing")).asked, "", "nor while it is empty");
    await writeFile(path.join(BACKUPS, "platform.dump"), "a backup");

    const renaming = await paste(keep!, "RENAME TO");
    assert.match(renaming.asked, /RENAME TO bpmn_platform_before_20261231_102619\n$/u);
    assert.doesNotMatch(renaming.output, /is kept/u);
    assert.match((await paste(keep!, "nothing")).output, /^The database that was there is kept\.$/mu);

    const filling = await paste(putBack!, "pg_restore");
    assert.doesNotMatch(filling.asked, /ANALYZE/u);
    assert.doesNotMatch(filling.output, /is put back/u);

    const [keepTemporal] = await printedBlocks(guide, "Putting back Temporal with Compose");
    const temporal = await paste(keepTemporal!, "nothing");
    assert.equal(temporal.asked, "", "the engine's state stays where it is while its backup is not there");
    assert.doesNotMatch(temporal.output, /is kept/u);

    const checkout = path.join(folder, "checkout");
    await mkdir(checkout);
    const [shell, ...args] = await restoreCommand();
    const walk = spawnSync(shell!, args, { cwd: checkout, encoding: "utf8", env: { PATH: `${bin}${path.delimiter}${process.env["PATH"] ?? ""}`, LOG: log, REFUSED: "pg_dump" } });
    assert.notEqual(walk.status, 0);
    assert.match(walk.stderr, /^The walk stopped in: the backup$/mu);
  } finally {
    await rm(folder, { recursive: true, force: true });
  }
});
