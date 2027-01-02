import assert from "node:assert/strict";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";

import {
  PlatformStorageMode,
  readPlatformServerConfig,
} from "@bpmn-lean/platform-server";

const { snapshotPlatformServerConfig } = await import(new URL("../dist/config.js", import.meta.url).href) as typeof import("../src/config.ts");

const engineDeployment = {
  profiles: { standard: [] },
  servedRequirements: { timers: true, messages: true, effects: true, userTasks: true, calls: true },
};
const PLATFORM_ENGINE_DEPLOYMENT_JSON = JSON.stringify(engineDeployment);

test("provides bounded local-MVP defaults", () => {
  assert.deepEqual(readPlatformServerConfig({ PLATFORM_ENGINE_DEPLOYMENT_JSON }), {
    storageMode: PlatformStorageMode.Local,
    postgresqlRuntimeUrl: null,
    projectionMaxAgeMs: null,
    webAssetDirectory: null,
    host: "127.0.0.1",
    port: 3000,
    publicOrigin: "http://127.0.0.1:3000",
    dataDirectory: ".data/platform",
    maxSourceBytes: 1024 * 1024,
    temporalAddress: "127.0.0.1:7233",
    temporalTls: null,
    temporalNamespace: "default",
    temporalTaskQueue: "bpmn-semantic",
    temporalConnectTimeoutMs: 5000,
    fakeActorId: "demo-user",
    fakeActorGroups: ["reviewers", "operators"],
    gateway: null,
    operationsGroupId: "operators",
    maxWorkProcesses: 100,
    maxWorkTasks: 500,
    timerStartDefault: "active",
    engineDeployment,
  });
});

test("snapshots explicit environment configuration", () => {
  const environment: NodeJS.ProcessEnv = {
    PLATFORM_HOST: "localhost",
    PLATFORM_PORT: "004321",
    PLATFORM_PUBLIC_ORIGIN: "https://process.example",
    PLATFORM_DATA_DIRECTORY: "/tmp/platform-data",
    PLATFORM_WEB_ASSET_DIRECTORY: "/tmp/platform-web",
    PLATFORM_MAX_SOURCE_BYTES: "2097152",
    PLATFORM_TEMPORAL_ADDRESS: "temporal.internal:7233",
    PLATFORM_TEMPORAL_TLS: "on",
    PLATFORM_TEMPORAL_TLS_SERVER_NAME: "temporal.example",
    PLATFORM_TEMPORAL_NAMESPACE: "processes",
    PLATFORM_TEMPORAL_TASK_QUEUE: "platform-processes",
    PLATFORM_TEMPORAL_CONNECT_TIMEOUT_MS: "4000",
    PLATFORM_FAKE_ACTOR_ID: "reviewer-1",
    PLATFORM_FAKE_ACTOR_GROUPS_JSON: '["reviewers","managers"]',
    PLATFORM_OPERATIONS_GROUP_ID: "process-operators",
    PLATFORM_MAX_WORK_PROCESSES: "40",
    PLATFORM_MAX_WORK_TASKS: "250",
    PLATFORM_TIMER_START_DEFAULT: "held",
    PLATFORM_ENGINE_DEPLOYMENT_JSON,
  };
  const config = readPlatformServerConfig(environment);
  environment.PLATFORM_HOST = "attacker.invalid";
  assert.deepEqual(config, {
    storageMode: PlatformStorageMode.Local,
    postgresqlRuntimeUrl: null,
    projectionMaxAgeMs: null,
    webAssetDirectory: "/tmp/platform-web",
    host: "localhost",
    port: 4321,
    publicOrigin: "https://process.example",
    dataDirectory: "/tmp/platform-data",
    maxSourceBytes: 2097152,
    temporalAddress: "temporal.internal:7233",
    temporalTls: { serverName: "temporal.example" },
    temporalNamespace: "processes",
    temporalTaskQueue: "platform-processes",
    temporalConnectTimeoutMs: 4000,
    fakeActorId: "reviewer-1",
    fakeActorGroups: ["reviewers", "managers"],
    gateway: null,
    operationsGroupId: "process-operators",
    maxWorkProcesses: 40,
    maxWorkTasks: 250,
    timerStartDefault: "held",
    engineDeployment,
  });
});

test("an IPv6 host stands in brackets in the address that is made of it", () => {
  for (const [PLATFORM_HOST, publicOrigin] of [["::1", "http://[::1]:3000"], ["127.0.0.1", "http://127.0.0.1:3000"]] as const) {
    assert.equal(readPlatformServerConfig({ PLATFORM_ENGINE_DEPLOYMENT_JSON, PLATFORM_HOST }).publicOrigin, publicOrigin);
  }
});

test("refuses a setting for new timers that is neither active nor held", () => {
  for (const PLATFORM_TIMER_START_DEFAULT of ["", "on", "replaced"]) {
    assert.throws(() => readPlatformServerConfig({ PLATFORM_ENGINE_DEPLOYMENT_JSON, PLATFORM_TIMER_START_DEFAULT }), /PLATFORM_TIMER_START_DEFAULT must be active or held/u);
  }
  assert.throws(() => snapshotPlatformServerConfig({ ...readPlatformServerConfig({ PLATFORM_ENGINE_DEPLOYMENT_JSON }), timerStartDefault: "paused" as never }), /timerStartDefault/u);
});

test("requires the engine deployment: no profile catalog, served requirement or effect bound is defaulted", () => {
  assert.throws(() => readPlatformServerConfig({}), /PLATFORM_ENGINE_DEPLOYMENT_JSON is required/u);
  assert.throws(
    () => readPlatformServerConfig({ PLATFORM_ENGINE_DEPLOYMENT_JSON: JSON.stringify({ ...engineDeployment, profiles: [] }) }),
    /profiles must be a JSON object/u,
  );
});

test("requires an explicit runtime credential and freshness age in shared mode", () => {
  assert.deepEqual(readPlatformServerConfig({
    PLATFORM_STORAGE_MODE: "shared",
    PLATFORM_POSTGRESQL_RUNTIME_URL: "postgresql://runtime@localhost/platform",
    PLATFORM_PROJECTION_MAX_AGE_MS: "2500",
    PLATFORM_IDENTITY: "singleUser",
    PLATFORM_ENGINE_DEPLOYMENT_JSON,
  }), {
    storageMode: PlatformStorageMode.Shared,
    postgresqlRuntimeUrl: "postgresql://runtime@localhost/platform",
    projectionMaxAgeMs: 2500,
    webAssetDirectory: null,
    host: "127.0.0.1",
    port: 3000,
    publicOrigin: "http://127.0.0.1:3000",
    dataDirectory: ".data/platform",
    maxSourceBytes: 1024 * 1024,
    temporalAddress: "127.0.0.1:7233",
    temporalTls: null,
    temporalNamespace: "default",
    temporalTaskQueue: "bpmn-semantic",
    temporalConnectTimeoutMs: 5000,
    fakeActorId: "demo-user",
    fakeActorGroups: ["reviewers", "operators"],
    gateway: null,
    operationsGroupId: "operators",
    maxWorkProcesses: 100,
    maxWorkTasks: 500,
    timerStartDefault: "active",
    engineDeployment,
  });

  for (const environment of [
    { PLATFORM_STORAGE_MODE: "shared" },
    {
      PLATFORM_STORAGE_MODE: "shared",
      PLATFORM_POSTGRESQL_MIGRATION_URL: "postgresql://migration@localhost/platform",
      PLATFORM_PROJECTION_MAX_AGE_MS: "2500",
    },
    {
      PLATFORM_STORAGE_MODE: "shared",
      PLATFORM_POSTGRESQL_RUNTIME_URL: "postgresql://runtime@localhost/platform",
    },
  ]) {
    assert.throws(
      () => readPlatformServerConfig(environment),
      /PLATFORM_POSTGRESQL_RUNTIME_URL|PLATFORM_PROJECTION_MAX_AGE_MS/u,
    );
  }
});

test("rejects empty strings and malformed, unsafe, or out-of-range integers", () => {
  for (const name of [
    "PLATFORM_HOST",
    "PLATFORM_PUBLIC_ORIGIN",
    "PLATFORM_DATA_DIRECTORY",
    "PLATFORM_WEB_ASSET_DIRECTORY",
    "PLATFORM_TEMPORAL_ADDRESS",
    "PLATFORM_TEMPORAL_NAMESPACE",
    "PLATFORM_TEMPORAL_TASK_QUEUE",
    "PLATFORM_FAKE_ACTOR_ID",
    "PLATFORM_OPERATIONS_GROUP_ID",
    "PLATFORM_POSTGRESQL_RUNTIME_URL",
  ]) {
    assert.throws(
      () => readPlatformServerConfig({ [name]: "" }),
      new RegExp(name, "u"),
    );
  }

  assert.throws(
    () => readPlatformServerConfig({ PLATFORM_OPERATIONS_GROUP_ID: "\uD800" }),
    /PLATFORM_OPERATIONS_GROUP_ID/u,
  );

  for (const name of [
    "PLATFORM_PORT",
    "PLATFORM_MAX_SOURCE_BYTES",
    "PLATFORM_TEMPORAL_CONNECT_TIMEOUT_MS",
    "PLATFORM_MAX_WORK_PROCESSES",
    "PLATFORM_MAX_WORK_TASKS",
    "PLATFORM_PROJECTION_MAX_AGE_MS",
  ]) {
    for (const value of ["0", "-1", "1.5", "1e3", "abc", "9007199254740992"]) {
      assert.throws(
        () => readPlatformServerConfig({ [name]: value }),
        new RegExp(name, "u"),
      );
    }
  }
  assert.throws(
    () => readPlatformServerConfig({ PLATFORM_STORAGE_MODE: "postgresql" }),
    /PLATFORM_STORAGE_MODE/u,
  );
  assert.throws(
    () => readPlatformServerConfig({ PLATFORM_PORT: "65536" }),
    /PLATFORM_PORT/u,
  );

  for (const value of [
    "not-json",
    "{}",
    "[]",
    '["reviewers",""]',
    '["reviewers","reviewers"]',
    '["reviewers",1]',
    '["reviewers"] trailing',
  ]) {
    assert.throws(
      () => readPlatformServerConfig({ PLATFORM_FAKE_ACTOR_GROUPS_JSON: value }),
      /PLATFORM_FAKE_ACTOR_GROUPS_JSON/u,
    );
  }
});

const shared = {
  PLATFORM_STORAGE_MODE: "shared", PLATFORM_POSTGRESQL_RUNTIME_URL: "postgresql://runtime@localhost/platform", PLATFORM_PROJECTION_MAX_AGE_MS: "2500", PLATFORM_ENGINE_DEPLOYMENT_JSON,
};
const [secret, nextSecret] = ["first-secret-0123456789-abcdefghijk", "second-secret-0123456789-abcdefghij"];

/** The settings of a shared server behind a gateway, whose secret's file holds `content`. */
function behindGateway(content: string, run: (environment: NodeJS.ProcessEnv) => void): void {
  const directory = mkdtempSync(join(tmpdir(), "bpmn-platform-config-"));
  try {
    const file = join(directory, "secret");
    writeFileSync(file, content);
    run({
      ...shared, PLATFORM_IDENTITY: "gateway", PLATFORM_PUBLIC_ORIGIN: "https://process.example", PLATFORM_OPERATIONS_GROUP_ID: "process-operators",
      PLATFORM_GATEWAY_SECRET_FILE: file, PLATFORM_GATEWAY_GROUPS_FORMAT: "json",
    });
  } finally {
    rmSync(directory, { recursive: true, force: true });
  }
}

test("reads the settings of a gateway in shared mode, with its secret from the file", () => {
  behindGateway(`${secret}\n`, (environment) => {
    const { gateway, operationsGroupId, publicOrigin } = readPlatformServerConfig(environment);
    assert.deepEqual({ gateway, operationsGroupId, publicOrigin }, {
      gateway: { secrets: [secret], groupsFormat: "json", personHeader: "Bpmn-Gateway-Person", groupsHeader: "Bpmn-Gateway-Groups", signOutUrl: null },
      operationsGroupId: "process-operators", publicOrigin: "https://process.example",
    });
  });
  behindGateway(`${secret}\r\n${nextSecret}`, (environment) => {
    for (const PLATFORM_GATEWAY_SIGN_OUT_URL of ["/oauth2/sign_out?rd=%2F", "https://login.example/logout"]) for (const PLATFORM_GATEWAY_GROUPS_FORMAT of [",", ";", "|"]) {
      assert.deepEqual(readPlatformServerConfig({
        ...environment, PLATFORM_GATEWAY_GROUPS_FORMAT, PLATFORM_GATEWAY_PERSON_HEADER: "X-Forwarded-User", PLATFORM_GATEWAY_GROUPS_HEADER: "X-Forwarded-Groups", PLATFORM_GATEWAY_SIGN_OUT_URL,
      }).gateway, {
        secrets: [secret, nextSecret], groupsFormat: PLATFORM_GATEWAY_GROUPS_FORMAT, personHeader: "X-Forwarded-User", groupsHeader: "X-Forwarded-Groups", signOutUrl: PLATFORM_GATEWAY_SIGN_OUT_URL,
      });
    }
  });
});

for (const [name, changed, sentence] of [
  ["without the file of the secret", { PLATFORM_GATEWAY_SECRET_FILE: undefined }, /^PLATFORM_GATEWAY_SECRET_FILE is required/u],
  ["with a file that is not there", { PLATFORM_GATEWAY_SECRET_FILE: "/nowhere/PRIVATE204" }, /^PLATFORM_GATEWAY_SECRET_FILE must name a file that the server can read$/u],
  ["without the format of the groups", { PLATFORM_GATEWAY_GROUPS_FORMAT: undefined }, /^PLATFORM_GATEWAY_GROUPS_FORMAT is required/u],
  ["with a format of its own", { PLATFORM_GATEWAY_GROUPS_FORMAT: ", " }, /^PLATFORM_GATEWAY_GROUPS_FORMAT must be/u],
  ["without the group of the operators", { PLATFORM_OPERATIONS_GROUP_ID: undefined }, /^PLATFORM_OPERATIONS_GROUP_ID is required/u],
  ["without the address that people use", { PLATFORM_PUBLIC_ORIGIN: undefined }, /^PLATFORM_PUBLIC_ORIGIN is required/u],
  ["with the single user beside it", { PLATFORM_FAKE_ACTOR_ID: "ada" }, /^PLATFORM_FAKE_ACTOR_ID is not available with PLATFORM_IDENTITY gateway$/u],
  ["with the single user's groups beside it", { PLATFORM_FAKE_ACTOR_GROUPS_JSON: '["a"]' }, /^PLATFORM_FAKE_ACTOR_GROUPS_JSON is not available with PLATFORM_IDENTITY gateway$/u],
  ["with one header for both", { PLATFORM_GATEWAY_PERSON_HEADER: "X-Who", PLATFORM_GATEWAY_GROUPS_HEADER: "x-who" }, /^PLATFORM_GATEWAY_GROUPS_HEADER must name another header/u],
  ["with a header that is no name", { PLATFORM_GATEWAY_PERSON_HEADER: "X Who" }, /^PLATFORM_GATEWAY_PERSON_HEADER must be the name/u],
  ["with the secret's header for the groups", { PLATFORM_GATEWAY_GROUPS_HEADER: "bpmn-gateway-secret" }, /^PLATFORM_GATEWAY_GROUPS_HEADER must name a header without/u],
  ["with a header of HTTP for the person", { PLATFORM_GATEWAY_PERSON_HEADER: "Host" }, /^PLATFORM_GATEWAY_PERSON_HEADER must name a header without/u],
  ["with a script as the end of the sign-in", { PLATFORM_GATEWAY_SIGN_OUT_URL: "javascript:alert(1)" }, /^PLATFORM_GATEWAY_SIGN_OUT_URL must be/u],
  ["with another host as the path to end it", { PLATFORM_GATEWAY_SIGN_OUT_URL: "//elsewhere.example/" }, /^PLATFORM_GATEWAY_SIGN_OUT_URL must be/u],
  ["with an empty address to end it", { PLATFORM_GATEWAY_SIGN_OUT_URL: "" }, /^PLATFORM_GATEWAY_SIGN_OUT_URL must be/u],
  ["in local mode", { PLATFORM_STORAGE_MODE: undefined, PLATFORM_POSTGRESQL_RUNTIME_URL: undefined, PLATFORM_PROJECTION_MAX_AGE_MS: undefined }, /^PLATFORM_IDENTITY gateway is available only in shared storage mode$/u],
] as const) {
  test(`refuses a gateway ${name}`, () => {
    behindGateway(secret, (environment) => {
      assert.throws(() => readPlatformServerConfig({ ...environment, ...changed }), (error: Error) => {
        assert.match(error.message, sentence);
        return error.name === "PlatformConfigurationError";
      });
    });
  });
}

test("refuses a secret that is short, has a space, is missing, or is the third", () => {
  for (const content of ["", "\n", "x".repeat(31), `${secret} `, `${secret} x`, `${secret}\n\n`, `\n${secret}`, `${secret}\n${nextSecret}\n${secret}`, "ü".repeat(40)]) {
    behindGateway(content, (environment) => {
      assert.throws(() => readPlatformServerConfig(environment), /^PlatformConfigurationError: PLATFORM_GATEWAY_SECRET_FILE must hold one or two lines/u, JSON.stringify(content));
    });
  }
});

test("shared mode says who people are, and the single user has no setting of a gateway", () => {
  assert.throws(() => readPlatformServerConfig(shared), /PLATFORM_IDENTITY is required in shared storage mode/u);
  for (const PLATFORM_IDENTITY of ["", "Gateway", "single"]) for (const environment of [shared, { PLATFORM_ENGINE_DEPLOYMENT_JSON }]) {
    assert.throws(() => readPlatformServerConfig({ ...environment, PLATFORM_IDENTITY }), /PLATFORM_IDENTITY must be singleUser or gateway$/u);
  }
  assert.equal(readPlatformServerConfig({ PLATFORM_ENGINE_DEPLOYMENT_JSON, PLATFORM_IDENTITY: "singleUser" }).gateway, null);
  for (const name of ["SECRET_FILE", "GROUPS_FORMAT", "PERSON_HEADER", "GROUPS_HEADER", "SIGN_OUT_URL"].map((each) => `PLATFORM_GATEWAY_${each}`)) {
    for (const environment of [{ ...shared, PLATFORM_IDENTITY: "singleUser" }, { PLATFORM_ENGINE_DEPLOYMENT_JSON }]) {
      assert.throws(() => readPlatformServerConfig({ ...environment, [name]: "json" }), new RegExp(`${name} is not available with PLATFORM_IDENTITY singleUser`, "u"));
    }
  }
});

test("a configuration made in code is checked like the one of the environment", () => {
  behindGateway(secret, (environment) => {
    const config = readPlatformServerConfig(environment);
    assert.deepEqual(snapshotPlatformServerConfig(config).gateway, config.gateway);
    assert.throws(() => snapshotPlatformServerConfig({ ...config, gateway: { ...config.gateway!, secrets: ["short"] } }), /PLATFORM_GATEWAY_SECRET_FILE/u);
    assert.throws(() => snapshotPlatformServerConfig({ ...readPlatformServerConfig({ PLATFORM_ENGINE_DEPLOYMENT_JSON }), gateway: config.gateway! }), /available only in shared storage mode/u);
  });
});
