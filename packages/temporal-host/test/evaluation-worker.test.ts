/**
 * The evaluation Worker's contract without a Temporal server: its configuration is complete or refused, a handler is
 * bound by effect descriptor alone, and startup stops on a bad configuration before it connects. The Compose file's
 * own `bpmn-worker` environment is the oracle for the shipped configuration.
 */
import assert from "node:assert/strict";
import { execFile } from "node:child_process";
import { readFile, readdir } from "node:fs/promises";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

const { ConfiguredResultKind, configuredEffectHandlers, decodeConfiguredEffects, parseConfiguredEffects } = await import(
  new URL("../dist/configured-effects.js", import.meta.url).href
) as typeof import("../src/configured-effects.ts");
const { loadEvaluationWorkerConfig } = await import(
  new URL("../dist/evaluation-worker-config.js", import.meta.url).href
) as typeof import("../src/evaluation-worker-config.ts");
const { evaluationHealthStatus, runEvaluationWorkerCommand } = await import(
  new URL("../dist/evaluation-worker.js", import.meta.url).href
) as typeof import("../src/evaluation-worker.ts");
const { EffectResultKind } = await import(new URL("../dist/port.js", import.meta.url).href) as typeof import("../src/port.ts");

type Dependencies = Parameters<typeof runEvaluationWorkerCommand>[2];
type Runtime = Awaited<ReturnType<NonNullable<Dependencies>["connect"]>>;

const protocol = "urn:bpmn-lean:effect-protocol:activity-v1";
const probe = "urn:bpmn-lean:effect-operation:probe-v1";
const other = "urn:bpmn-lean:effect-operation:other-v1";
const patch = [{ name: "receipt", value: { kind: "string", value: "r-1" } }];

const environment: Record<string, string> = {
  BPMN_TEMPORAL_ADDRESS: "temporal:7233",
  BPMN_TEMPORAL_TLS: "off",
  BPMN_TEMPORAL_NAMESPACE: "evaluation",
  BPMN_TEMPORAL_TASK_QUEUE: "bpmn-semantic",
  BPMN_WORKER_IDENTITY: "evaluation-bpmn-worker",
  BPMN_WORKER_HEALTH_PORT: "8080",
  BPMN_WORKER_SCRIPT_TIMEOUT_MS: "5000",
  BPMN_WORKER_EFFECTS_JSON: JSON.stringify([{ protocol, operation: probe, result: { kind: "success", localPatch: [] } }]),
};

/** The handler of the one descriptor `effects` declares. */
function onlyHandler(effects: Parameters<typeof configuredEffectHandlers>[0]) {
  const [only, ...rest] = configuredEffectHandlers(effects);
  assert.ok(only !== undefined && rest.length === 0);
  return only.handler;
}

function request(operation: string, failures = 0, elementId = "Task") {
  return {
    key: `effect:${elementId}:${String(failures)}`,
    occurrence: { processInstanceId: "I", elementId, activation: 1 },
    protocol,
    operation,
    arguments: [],
    failures,
  };
}

const context = { idempotencyKey: "k", cancellationSignal: new AbortController().signal, heartbeatDetails: undefined, heartbeat: (): void => undefined };

test("a complete environment is the configuration, and other variables are not read", () => {
  const config = loadEvaluationWorkerConfig({ ...environment, PATH: "/bin", BPMN_EVALUATION_NAMESPACE: "ignored" });
  assert.equal(config.address, "temporal:7233");
  assert.equal(config.tls, null);
  assert.deepEqual(loadEvaluationWorkerConfig({ ...environment, BPMN_TEMPORAL_TLS: "on", BPMN_TEMPORAL_TLS_SERVER_NAME: "t" }).tls, { serverName: "t" });
  assert.equal(config.namespace, "evaluation");
  assert.equal(config.taskQueue, "bpmn-semantic");
  assert.equal(config.identity, "evaluation-bpmn-worker");
  assert.equal(config.healthPort, 8080);
  assert.equal(config.scriptTimeoutMs, 5000);
  assert.deepEqual(config.effects, [
    { protocol, operation: probe, technicalFailures: 0, result: { kind: ConfiguredResultKind.Success, localPatch: [] } },
  ]);
});

test("each missing variable is refused by name", () => {
  for (const name of Object.keys(environment)) {
    const { [name]: _removed, ...rest } = environment;
    assert.throws(() => loadEvaluationWorkerConfig(rest), new RegExp(name, "u"), name);
  }
});

test("a variable of the Worker's namespaces that the contract does not declare is refused", () => {
  assert.throws(() => loadEvaluationWorkerConfig({ ...environment, BPMN_WORKER_EFFECT_JSON: "[]" }), /BPMN_WORKER_EFFECT_JSON/u);
  assert.throws(() => loadEvaluationWorkerConfig({ ...environment, BPMN_TEMPORAL_RETRIES: "3" }), /BPMN_TEMPORAL_RETRIES/u);
  assert.throws(() => loadEvaluationWorkerConfig({ ...environment, BPMN_TEMPORAL_API_KEY: "k" }), /BPMN_TEMPORAL_API_KEY is no setting/u);
});

test("a malformed scalar is refused by name", () => {
  const bad: ReadonlyArray<readonly [string, string]> = [
    ["BPMN_TEMPORAL_TLS", "yes"], ["BPMN_TEMPORAL_ADDRESS", ""], ["BPMN_TEMPORAL_NAMESPACE", " padded "], ["BPMN_TEMPORAL_TASK_QUEUE", "\ud800"],
    ["BPMN_TEMPORAL_TASK_QUEUE", "q".repeat(256)], ["BPMN_TEMPORAL_TASK_QUEUE", '["bpmn-lean-effect","q","p","o"]'],
    ["BPMN_WORKER_HEALTH_PORT", "0"], ["BPMN_WORKER_HEALTH_PORT", "65536"], ["BPMN_WORKER_HEALTH_PORT", "80.5"],
    ["BPMN_WORKER_SCRIPT_TIMEOUT_MS", "-1"], ["BPMN_WORKER_SCRIPT_TIMEOUT_MS", "55001"],
  ];
  for (const [name, value] of bad) {
    assert.throws(() => loadEvaluationWorkerConfig({ ...environment, [name]: value }), new RegExp(name, "u"), `${name}=${value}`);
  }
});

test("a handler list deviating from the wire form is refused whole", () => {
  const success = { kind: "success", localPatch: [] };
  const entry = { protocol, operation: probe, result: success };
  const bad: ReadonlyArray<readonly [string, unknown]> = [
    ["not an array", { protocol }],
    ["a non-object entry", ["probe"]],
    ["an unknown entry field", [{ ...entry, model: "expense" }]],
    ["a missing result", [{ protocol, operation: probe }]],
    ["an empty operation", [{ ...entry, operation: "" }]],
    ["an unknown result kind", [{ ...entry, result: { kind: "retry" } }]],
    ["an unknown result field", [{ ...entry, result: { ...success, extra: 1 } }]],
    ["a technical failure carrying a patch", [{ ...entry, result: { kind: "technicalFailure", localPatch: [] } }]],
    ["a negative failure count", [{ ...entry, technicalFailures: -1 }]],
    ["a fractional failure count", [{ ...entry, technicalFailures: 0.5 }]],
    ["an untyped patch value", [{ ...entry, result: { kind: "success", localPatch: [{ name: "a", value: 1 }] } }]],
    ["a repeated patch name", [{ ...entry, result: { kind: "success", localPatch: [patch[0], patch[0]] } }]],
    ["a patch out of canonical order", [{ ...entry, result: { kind: "success", localPatch: [
      { name: "b", value: { kind: "null" } }, { name: "a", value: { kind: "null" } }] } }]],
    ["a BPMN Error without a code", [{ ...entry, result: { kind: "bpmnError", message: null, localPatch: [] } }]],
    ["a repeated descriptor", [entry, entry]],
  ];
  for (const [name, value] of bad) assert.throws(() => parseConfiguredEffects(JSON.stringify(value), "effects"), /effects/u, name);
  assert.throws(() => parseConfiguredEffects("[", "effects"), /valid JSON/u);
});

test("each declared descriptor has a handler of its own that answers its configured result, and no other has one", async () => {
  const handlers = configuredEffectHandlers(parseConfiguredEffects(JSON.stringify([
    { protocol, operation: probe, result: { kind: "success", localPatch: patch } },
    { protocol, operation: other, result: { kind: "bpmnError", code: "REFUSED", message: "no", localPatch: [] } },
  ]), "effects"));
  assert.deepEqual(handlers.map((each) => [each.protocol, each.operation]), [[protocol, probe], [protocol, other]]);
  const [first, second] = handlers;
  assert.deepEqual(await first?.handler(request(probe), context), { kind: EffectResultKind.Success, outputs: patch });
  assert.deepEqual(await second?.handler(request(other), context), {
    kind: EffectResultKind.BusinessFailure, code: "REFUSED", message: "no", outputs: [],
  });
});

test("a handler never reads the model, element or Process, so a second model reaches the same configuration", async () => {
  const handler = onlyHandler(parseConfiguredEffects(JSON.stringify([
    { protocol, operation: probe, result: { kind: "success", localPatch: patch } },
  ]), "effects"));
  const expected = { kind: EffectResultKind.Success, outputs: patch };
  for (const elementId of ["Task", "Another_Model_Task", "Activity_0x"]) {
    assert.deepEqual(await handler(request(probe, 0, elementId), context), expected, elementId);
  }
});

test("technicalFailures reports that many incidents per occurrence and then the result, from the request alone", async () => {
  const handler = onlyHandler(parseConfiguredEffects(JSON.stringify([
    { protocol, operation: probe, technicalFailures: 2, result: { kind: "success", localPatch: [] } },
  ]), "effects"));
  const kinds = await Promise.all([0, 1, 2, 3].map(async (failures) => (await handler(request(probe, failures), context)).kind));
  assert.deepEqual(kinds, [
    EffectResultKind.TechnicalFailure, EffectResultKind.TechnicalFailure, EffectResultKind.Success, EffectResultKind.Success,
  ]);
  // Asking again for an earlier count gives the same answer: a transport retry or a restarted Worker changes nothing.
  assert.equal((await handler(request(probe, 0), context)).kind, EffectResultKind.TechnicalFailure);
});

test("every neutral configuration's effectHandlers is a declaration this module accepts, so the showcases and the distribution share one wire form", async () => {
  const directory = new URL("../../../examples/temporal-mvp/", import.meta.url);
  let declaring = 0;
  for (const name of (await readdir(directory)).filter((entry) => entry.endsWith(".json")).sort()) {
    const configuration = JSON.parse(await readFile(new URL(name, directory), "utf8")) as { effectHandlers?: unknown };
    if (configuration.effectHandlers === undefined) continue;
    declaring += 1;
    decodeConfiguredEffects(configuration.effectHandlers, name);
  }
  assert.ok(declaring >= 10, "the directory must be read");
});

test("the Compose file's bpmn-worker environment is a complete configuration whose handlers include the incident walkthrough", async () => {
  const compose = await readFile(new URL("../../../compose.yaml", import.meta.url), "utf8");
  const block = /^ {2}bpmn-worker:\n(?<body>(?: {4}.*\n|\n)*)/mu.exec(compose)?.groups?.["body"];
  assert.ok(block !== undefined, "compose.yaml must define bpmn-worker");
  const shipped: Record<string, string> = {};
  for (const [, name, raw] of block.matchAll(/^ {6}(BPMN_[A-Z_]+): (.+)$/gmu)) {
    shipped[name ?? ""] = (raw ?? "").replace(/^(["'])(.*)\1$/u, "$2").replace(/\$\{[A-Z_]+:-([^}]*)\}/gu, "$1");
  }
  const config = loadEvaluationWorkerConfig(shipped);
  // The browser walkthrough's incident section starts `scenarios/service-task-effect`, whose Service Task binds the
  // probe operation: it must report one incident, and then succeed once an operator retries it.
  assert.deepEqual(
    config.effects.filter((effect) => effect.operation === probe),
    [{ protocol, operation: probe, technicalFailures: 1, result: { kind: ConfiguredResultKind.Success, localPatch: [] } }],
  );
});

function dependencies(log: string[], overrides: Partial<NonNullable<Dependencies>> = {}): NonNullable<Dependencies> {
  return {
    connect: async () => {
      log.push("connect");
      return runtime(log, Promise.resolve());
    },
    initializeFreshNamespace: async (_config, retentionSeconds) => {
      log.push(`initialize ${String(retentionSeconds)}`);
    },
    createPopulation: async (config) => {
      log.push(`create ${config.taskQueue}`);
    },
    startHealthServer: async (port) => {
      log.push(`health ${String(port)}`);
      return { close: async () => void log.push("health closed") };
    },
    watch: () => void log.push("watch"),
    writeLine: (line) => void log.push(line),
    ...overrides,
  };
}

function runtime(log: string[], finished: Promise<void>): Runtime {
  finished.catch(() => undefined);
  return {
    finished,
    assertHealthy: () => undefined,
    assertNamespace: async () => undefined,
    assertScripts: () => undefined,
    shutdown: async () => void log.push("shutdown"),
  };
}

const initialize = ["initialize-fresh-namespace", "--retention-seconds", "86400"] as const;

test("a bad configuration stops the command before it connects", async () => {
  const log: string[] = [];
  const { BPMN_WORKER_EFFECTS_JSON: _effects, ...incomplete } = environment;
  await assert.rejects(runEvaluationWorkerCommand(incomplete, [], dependencies(log)), /BPMN_WORKER_EFFECTS_JSON/u);
  await assert.rejects(
    runEvaluationWorkerCommand({ ...environment, BPMN_WORKER_EFFECTS_JSON: "[{}]" }, [], dependencies(log)), /effects|BPMN_WORKER_EFFECTS_JSON/u);
  await assert.rejects(
    runEvaluationWorkerCommand(incomplete, initialize, dependencies(log)), /BPMN_WORKER_EFFECTS_JSON/u);
  assert.deepEqual(log, []);
});

test("an unknown command or malformed initialization refuses without touching Temporal", async () => {
  const log: string[] = [];
  const [command, retention] = initialize;
  for (const args of [["serve"], [command], [command, retention, "0"], [command, retention, "1d"], [command, "--days", "1"],
    [...initialize, "extra"], ["create-population", "extra"], ["create-population", "--effect-start-to-close-ms", "30000"]]) {
    await assert.rejects(runEvaluationWorkerCommand(environment, args, dependencies(log)), TypeError, args.join(" "));
  }
  assert.deepEqual(log, []);
});

test("each command sets up what it names, once, with the settings given", async () => {
  const log: string[] = [];
  await runEvaluationWorkerCommand(environment, initialize, dependencies(log));
  await runEvaluationWorkerCommand(environment, ["create-population"], dependencies(log));
  assert.deepEqual(log, ["initialize 86400", "create bpmn-semantic"]);
});

const unknownRelease = '{"event":"starting","program":"engineWorker","revision":null}\n';

test("the Worker tells the release its image was built from before it connects", async () => {
  const log: string[] = [];
  const revision = "0123456789abcdef0123456789abcdef01234567";
  await runEvaluationWorkerCommand({ ...environment, BPMN_RELEASE_REVISION: revision }, [], dependencies(log));
  assert.deepEqual(log.slice(0, 2), [unknownRelease.replace("null", `"${revision}"`), "connect"]);
});

test("the Worker serves health until it stops, then closes the health endpoint before the runtime", async () => {
  const log: string[] = [];
  await runEvaluationWorkerCommand(environment, [], dependencies(log));
  assert.deepEqual(log, [unknownRelease, "connect", "health 8080", "watch", "health closed", "shutdown"]);
});

test("a poller failure is reported after the Worker closes down", async () => {
  const log: string[] = [];
  const failure = new Error("poller failed");
  await assert.rejects(
    runEvaluationWorkerCommand(environment, [], dependencies(log, { connect: async () => {
      log.push("connect");
      return runtime(log, Promise.reject(failure));
    } })),
    (error) => error === failure,
  );
  assert.deepEqual(log, [unknownRelease, "connect", "health 8080", "watch", "health closed", "shutdown"]);
});

test("the process of a Worker that failed ends, though something of the SDK still keeps it alive", async () => {
  const kept = "data:text/javascript,setInterval(() => undefined, 1_000)";
  const main = fileURLToPath(new URL("../dist/evaluation-worker-main.js", import.meta.url));
  const ended = await new Promise<{ readonly code: unknown; readonly stderr: string }>((resolve) => {
    execFile(process.execPath, ["--import", kept, main], { env: {}, timeout: 10_000 }, (error, _stdout, stderr) => { resolve({ code: error?.code, stderr }); });
  });
  assert.equal(ended.code, 1);
  assert.match(ended.stderr, /^Evaluation BPMN Worker failed: /u);
});

test("a health endpoint that cannot start still shuts the runtime down", async () => {
  const log: string[] = [];
  const failure = new Error("port in use");
  await assert.rejects(
    runEvaluationWorkerCommand(environment, [], dependencies(log, { startHealthServer: async () => { throw failure; } })),
    (error) => error === failure,
  );
  assert.deepEqual(log, [unknownRelease, "connect", "shutdown"]);
});

test("liveness needs a polling Worker, readiness also its Namespace and a process for Scripts, and nothing else is served", async () => {
  const healthy = { assertHealthy: () => undefined, assertNamespace: async () => undefined, assertScripts: () => undefined };
  const stopped = { ...healthy, assertHealthy: () => { throw new Error("the Worker is STOPPED"); } };
  const unregistered = { ...healthy, assertNamespace: async () => { throw new Error("NOT_FOUND"); } };
  assert.equal(await evaluationHealthStatus("GET", "/healthz", healthy), 204);
  assert.equal(await evaluationHealthStatus("GET", "/readyz", healthy), 204);
  assert.equal(await evaluationHealthStatus("GET", "/healthz", stopped), 503);
  assert.equal(await evaluationHealthStatus("GET", "/readyz", stopped), 503);
  assert.equal(await evaluationHealthStatus("GET", "/healthz", unregistered), 204);
  assert.equal(await evaluationHealthStatus("GET", "/readyz", unregistered), 503);
  const scriptless = { ...healthy, assertScripts: () => { throw new Error("no process for Scripts can be started here: EAGAIN"); } };
  assert.equal(await evaluationHealthStatus("GET", "/healthz", scriptless), 204, "a restart would not cure it, and the Worker does all else");
  assert.equal(await evaluationHealthStatus("GET", "/readyz", scriptless), 503);
  assert.equal(await evaluationHealthStatus("POST", "/healthz", healthy), 404);
  assert.equal(await evaluationHealthStatus("GET", "/metrics", healthy), 404);
  assert.equal(await evaluationHealthStatus(undefined, undefined, healthy), 404);
});
