import { isIPv6 } from "node:net";

import {
  decodeEngineDeployment,
  EngineDeploymentError,
  readEngineDeploymentEnvironment,
  readTemporalTls,
  TemporalSettingsError,
  type EngineDeployment,
  type TemporalTls,
} from "@bpmn-lean/platform-engine-gateway";

import { currentListSizes, TimerStartWish } from "@bpmn-lean/platform-contracts";

import { PlatformConfigurationError } from "./configuration-error.js";
import { gatewaySettingNames, readGatewaySettings, snapshotGatewaySettings } from "./gateway-settings.js";
import type { GatewaySettings } from "./gateway-settings.js";
import {
  validatePublicOrigin,
} from "./public-origin.js";
import type { ValidatedPublicOrigin } from "./public-origin.js";

const defaultHost = "127.0.0.1";
const defaultPort = 3_000;
const defaultDataDirectory = ".data/platform";
const defaultMaxSourceBytes = 1024 * 1024;
const defaultTemporalAddress = "127.0.0.1:7233";
const defaultTemporalNamespace = "default";
const defaultTemporalTaskQueue = "bpmn-semantic";
const defaultTemporalConnectTimeoutMs = 5_000;
const defaultFakeActorId = "demo-user";
const defaultFakeActorGroups = ["reviewers", "operators"] as const;
const defaultOperationsGroupId = "operators";

export const PlatformStorageMode = Object.freeze({
  Local: "local",
  Shared: "shared",
} as const);

export type PlatformStorageMode =
  typeof PlatformStorageMode[keyof typeof PlatformStorageMode];

export type PlatformServerConfig = Readonly<{
  storageMode?: PlatformStorageMode;
  postgresqlRuntimeUrl?: string | null;
  projectionMaxAgeMs?: number | null;
  webAssetDirectory?: string | null;
  host: string;
  port: number;
  publicOrigin: string;
  dataDirectory: string;
  maxSourceBytes: number;
  temporalAddress: string;
  /** `null` for a connection in the clear. */
  temporalTls: TemporalTls | null;
  temporalNamespace: string;
  temporalTaskQueue: string;
  temporalConnectTimeoutMs: number;
  /** Required: the profile catalog, served requirements and effect bound have no safe default. */
  engineDeployment: EngineDeployment;
  /** The one person everybody is where no gateway says who sends a request. */
  fakeActorId: string;
  fakeActorGroups: readonly string[];
  /** What says who sends a request, in shared mode only; `null` or absent where everybody is the one person. */
  gateway?: GatewaySettings | null;
  operationsGroupId: string;
  /** How many instances one look at the task list asks the engine for in local mode; in shared mode recovery asks them. */
  maxWorkProcesses: number;
  /** How many tasks the list shows; the rest are counted. */
  maxWorkTasks: number;
  /** What the timer of a process deployed for the first time does where the deployment does not say; `active` when absent. */
  timerStartDefault?: TimerStartWish;
}>;

export type ValidatedPlatformServerConfig = Readonly<
  Omit<
    PlatformServerConfig,
    | "publicOrigin"
    | "storageMode"
    | "postgresqlRuntimeUrl"
    | "projectionMaxAgeMs"
    | "webAssetDirectory"
    | "timerStartDefault"
    | "gateway"
  > & {
    publicOrigin: ValidatedPublicOrigin;
    storageMode: PlatformStorageMode;
    postgresqlRuntimeUrl: string | null;
    projectionMaxAgeMs: number | null;
    webAssetDirectory: string | null;
    timerStartDefault: TimerStartWish;
    gateway: GatewaySettings | null;
  }
>;

/** Reads local-server configuration without retaining the caller's mutable environment object. */
export function readPlatformServerConfig(
  environment: NodeJS.ProcessEnv = process.env,
): PlatformServerConfig {
  const storage = readStorageConfig(environment);
  const gateway = readIdentity(environment, storage.storageMode === PlatformStorageMode.Shared);
  const host = readNonemptyString(environment, "PLATFORM_HOST", defaultHost);
  const port = readPort(environment, "PLATFORM_PORT", defaultPort);
  return {
    ...storage,
    webAssetDirectory: readOptionalNonemptyString(
      environment,
      "PLATFORM_WEB_ASSET_DIRECTORY",
    ),
    host,
    port,
    publicOrigin: readNonemptyString(
      environment,
      "PLATFORM_PUBLIC_ORIGIN",
      `http://${isIPv6(host) ? `[${host}]` : host}:${port}`,
    ),
    dataDirectory: readNonemptyString(
      environment,
      "PLATFORM_DATA_DIRECTORY",
      defaultDataDirectory,
    ),
    maxSourceBytes: readPositiveSafeInteger(
      environment,
      "PLATFORM_MAX_SOURCE_BYTES",
      defaultMaxSourceBytes,
    ),
    temporalAddress: readNonemptyString(
      environment,
      "PLATFORM_TEMPORAL_ADDRESS",
      defaultTemporalAddress,
    ),
    temporalTls: toldAsSetting(() => readTemporalTls(environment, "PLATFORM_TEMPORAL_")),
    temporalNamespace: readNonemptyString(
      environment,
      "PLATFORM_TEMPORAL_NAMESPACE",
      defaultTemporalNamespace,
    ),
    temporalTaskQueue: readNonemptyString(
      environment,
      "PLATFORM_TEMPORAL_TASK_QUEUE",
      defaultTemporalTaskQueue,
    ),
    temporalConnectTimeoutMs: readPositiveSafeInteger(
      environment,
      "PLATFORM_TEMPORAL_CONNECT_TIMEOUT_MS",
      defaultTemporalConnectTimeoutMs,
    ),
    fakeActorId: readNonemptyString(
      environment,
      "PLATFORM_FAKE_ACTOR_ID",
      defaultFakeActorId,
    ),
    fakeActorGroups: readFakeActorGroups(environment),
    gateway,
    operationsGroupId: readIdentifier(
      environment,
      "PLATFORM_OPERATIONS_GROUP_ID",
      defaultOperationsGroupId,
    ),
    maxWorkProcesses: readPositiveSafeInteger(
      environment,
      "PLATFORM_MAX_WORK_PROCESSES",
      currentListSizes.askedInstances,
    ),
    maxWorkTasks: readPositiveSafeInteger(
      environment,
      "PLATFORM_MAX_WORK_TASKS",
      currentListSizes.shownEntries,
    ),
    timerStartDefault: requireTimerStartDefault(environment.PLATFORM_TIMER_START_DEFAULT ?? TimerStartWish.Active, "PLATFORM_TIMER_START_DEFAULT"),
    // Read last, so a malformed ordinary setting is reported before a missing deployment.
    engineDeployment: toldAsSetting(() => readEngineDeploymentEnvironment(environment)),
  };
}

export function snapshotPlatformServerConfig(
  config: PlatformServerConfig,
): ValidatedPlatformServerConfig {
  const normalized = {
    ...config,
    storageMode: config.storageMode ?? PlatformStorageMode.Local,
    postgresqlRuntimeUrl: config.postgresqlRuntimeUrl ?? null,
    projectionMaxAgeMs: config.projectionMaxAgeMs ?? null,
    webAssetDirectory: config.webAssetDirectory ?? null,
    timerStartDefault: requireTimerStartDefault(config.timerStartDefault ?? TimerStartWish.Active, "timerStartDefault"),
    gateway: config.gateway == null ? null : snapshotGatewaySettings(config.gateway),
  };
  validateStorageConfig(normalized);
  requireSharedForGateway(normalized.gateway !== null, normalized.storageMode === PlatformStorageMode.Shared);
  if (normalized.webAssetDirectory !== null) {
    requireNonempty(normalized.webAssetDirectory, "webAssetDirectory");
  }
  requireNonempty(config.host, "host");
  requirePort(config.port, "port");
  const publicOrigin = validatePublicOrigin(config.publicOrigin);
  requireNonempty(config.dataDirectory, "dataDirectory");
  requirePositiveSafeInteger(config.maxSourceBytes, "maxSourceBytes");
  requireNonempty(config.temporalAddress, "temporalAddress");
  requireNonempty(config.temporalNamespace, "temporalNamespace");
  requireNonempty(config.temporalTaskQueue, "temporalTaskQueue");
  requirePositiveSafeInteger(
    config.temporalConnectTimeoutMs,
    "temporalConnectTimeoutMs",
  );
  const engineDeployment = toldAsSetting(() => decodeEngineDeployment(structuredClone(config.engineDeployment)));
  requireNonempty(config.fakeActorId, "fakeActorId");
  const fakeActorGroups = snapshotFakeActorGroups(config.fakeActorGroups);
  requireIdentifier(config.operationsGroupId, "operationsGroupId");
  requirePositiveSafeInteger(config.maxWorkProcesses, "maxWorkProcesses");
  requirePositiveSafeInteger(config.maxWorkTasks, "maxWorkTasks");
  return { ...normalized, temporalTls: structuredClone(config.temporalTls), publicOrigin, engineDeployment, fakeActorGroups };
}

function requireTimerStartDefault(value: string, label: string): TimerStartWish {
  if (value !== TimerStartWish.Active && value !== TimerStartWish.Held) throw new PlatformConfigurationError(`${label} must be active or held`);
  return value;
}

/** Only the gateway's own refusals are a setting's sentence: any other error's text may quote what it could not read. */
function toldAsSetting<T>(read: () => T): T {
  try {
    return read();
  } catch (error: unknown) {
    if (!(error instanceof EngineDeploymentError || error instanceof TemporalSettingsError)) throw error;
    throw new PlatformConfigurationError(error.message, { cause: error });
  }
}

const PlatformIdentity = Object.freeze({
  SingleUser: "singleUser",
  Gateway: "gateway",
} as const);

/** The gateway that says who sends a request, `null` where everybody is the one person. Shared mode, which others reach, must say which. */
function readIdentity(environment: NodeJS.ProcessEnv, isShared: boolean): GatewaySettings | null {
  const identity = environment.PLATFORM_IDENTITY;
  if (identity === undefined && isShared) {
    throw new PlatformConfigurationError("PLATFORM_IDENTITY is required in shared storage mode: with gateway people work under their own names, with singleUser everybody who reaches the server acts as the same person");
  }
  switch (identity) {
    case undefined:
    case PlatformIdentity.SingleUser:
      for (const name of gatewaySettingNames) requireAbsent(environment, name, "not available with PLATFORM_IDENTITY singleUser");
      return null;
    case PlatformIdentity.Gateway:
      requireSharedForGateway(true, isShared);
      for (const name of ["PLATFORM_FAKE_ACTOR_ID", "PLATFORM_FAKE_ACTOR_GROUPS_JSON"]) requireAbsent(environment, name, "not available with PLATFORM_IDENTITY gateway");
      // Their defaults fit one person at one computer: every change from a browser would be refused, or a group of the customer's that happens to have that name would rule.
      for (const name of ["PLATFORM_PUBLIC_ORIGIN", "PLATFORM_OPERATIONS_GROUP_ID"]) {
        if (environment[name] === undefined) throw new PlatformConfigurationError(`${name} is required with PLATFORM_IDENTITY gateway`);
      }
      return readGatewaySettings(environment);
    default:
      throw new PlatformConfigurationError("PLATFORM_IDENTITY must be singleUser or gateway");
  }
}

function requireSharedForGateway(hasGateway: boolean, isShared: boolean): void {
  if (hasGateway && !isShared) throw new PlatformConfigurationError("PLATFORM_IDENTITY gateway is available only in shared storage mode");
}

function readStorageConfig(environment: NodeJS.ProcessEnv): Pick<
  PlatformServerConfig,
  "storageMode" | "postgresqlRuntimeUrl" | "projectionMaxAgeMs"
> {
  const storageMode = environment.PLATFORM_STORAGE_MODE ?? PlatformStorageMode.Local;
  switch (storageMode) {
    case PlatformStorageMode.Local:
      requireAbsent(environment, "PLATFORM_POSTGRESQL_RUNTIME_URL", "available only in shared storage mode");
      requireAbsent(environment, "PLATFORM_PROJECTION_MAX_AGE_MS", "available only in shared storage mode");
      return { storageMode, postgresqlRuntimeUrl: null, projectionMaxAgeMs: null };
    case PlatformStorageMode.Shared:
      return {
        storageMode,
        postgresqlRuntimeUrl: readRequiredNonemptyString(
          environment,
          "PLATFORM_POSTGRESQL_RUNTIME_URL",
        ),
        projectionMaxAgeMs: readRequiredPositiveSafeInteger(
          environment,
          "PLATFORM_PROJECTION_MAX_AGE_MS",
        ),
      };
    default:
      throw new PlatformConfigurationError("PLATFORM_STORAGE_MODE must be local or shared");
  }
}

function validateStorageConfig(config: Readonly<{
  storageMode: PlatformStorageMode;
  postgresqlRuntimeUrl: string | null;
  projectionMaxAgeMs: number | null;
}>): void {
  switch (config.storageMode) {
    case PlatformStorageMode.Local:
      if (config.postgresqlRuntimeUrl !== null || config.projectionMaxAgeMs !== null) {
        throw new PlatformConfigurationError("local storage mode cannot carry shared storage configuration");
      }
      return;
    case PlatformStorageMode.Shared:
      if (config.postgresqlRuntimeUrl === null || config.projectionMaxAgeMs === null) {
        throw new PlatformConfigurationError("shared storage mode requires PostgreSQL and freshness configuration");
      }
      requireNonempty(config.postgresqlRuntimeUrl, "postgresqlRuntimeUrl");
      requirePositiveSafeInteger(config.projectionMaxAgeMs, "projectionMaxAgeMs");
      return;
  }
}

function readFakeActorGroups(environment: NodeJS.ProcessEnv): readonly string[] {
  const encoded = environment.PLATFORM_FAKE_ACTOR_GROUPS_JSON;
  if (encoded === undefined) return [...defaultFakeActorGroups];
  let parsed: unknown;
  try {
    parsed = JSON.parse(encoded);
  } catch {
    throw new PlatformConfigurationError("PLATFORM_FAKE_ACTOR_GROUPS_JSON must be a strict JSON array");
  }
  try {
    return snapshotFakeActorGroups(parsed);
  } catch (error: unknown) {
    throw new PlatformConfigurationError("PLATFORM_FAKE_ACTOR_GROUPS_JSON is invalid", { cause: error });
  }
}

function snapshotFakeActorGroups(value: unknown): readonly string[] {
  if (!Array.isArray(value) || value.length === 0) {
    throw new PlatformConfigurationError("fake actor groups must be a nonempty array");
  }
  const groups = value.map((group) => {
    if (typeof group !== "string" || group.length === 0 || !group.isWellFormed()) {
      throw new PlatformConfigurationError("fake actor group must be nonempty well-formed Unicode");
    }
    return group;
  });
  if (new Set(groups).size !== groups.length) {
    throw new PlatformConfigurationError("fake actor groups must be unique");
  }
  return Object.freeze(groups);
}

function readNonemptyString(
  environment: NodeJS.ProcessEnv,
  name: string,
  defaultValue: string,
): string {
  const value = environment[name];
  if (value === undefined) {
    return defaultValue;
  }
  requireNonempty(value, name);
  return value;
}

function readRequiredNonemptyString(
  environment: NodeJS.ProcessEnv,
  name: string,
): string {
  const value = environment[name];
  if (value === undefined) throw new PlatformConfigurationError(`${name} is required`);
  requireNonempty(value, name);
  return value;
}

function readOptionalNonemptyString(
  environment: NodeJS.ProcessEnv,
  name: string,
): string | null {
  const value = environment[name];
  if (value === undefined) return null;
  requireNonempty(value, name);
  return value;
}

function readIdentifier(
  environment: NodeJS.ProcessEnv,
  name: string,
  defaultValue: string,
): string {
  const value = environment[name] ?? defaultValue;
  requireIdentifier(value, name);
  return value;
}

function readPort(
  environment: NodeJS.ProcessEnv,
  name: string,
  defaultValue: number,
): number {
  const value = environment[name];
  if (value === undefined) {
    return defaultValue;
  }
  if (!/^(?:0*[1-9][0-9]*)$/u.test(value)) {
    throw new PlatformConfigurationError(`${name} must be a positive safe integer`);
  }
  const decoded = Number(value);
  requirePort(decoded, name);
  return decoded;
}

function readPositiveSafeInteger(
  environment: NodeJS.ProcessEnv,
  name: string,
  defaultValue: number,
): number {
  const value = environment[name];
  if (value === undefined) {
    return defaultValue;
  }
  if (!/^(?:0*[1-9][0-9]*)$/u.test(value)) {
    throw new PlatformConfigurationError(`${name} must be a positive safe integer`);
  }
  const decoded = Number(value);
  requirePositiveSafeInteger(decoded, name);
  return decoded;
}

function readRequiredPositiveSafeInteger(
  environment: NodeJS.ProcessEnv,
  name: string,
): number {
  const value = environment[name];
  if (value === undefined) throw new PlatformConfigurationError(`${name} is required`);
  if (!/^(?:0*[1-9][0-9]*)$/u.test(value)) {
    throw new PlatformConfigurationError(`${name} must be a positive safe integer`);
  }
  const decoded = Number(value);
  requirePositiveSafeInteger(decoded, name);
  return decoded;
}

function requireAbsent(environment: NodeJS.ProcessEnv, name: string, why: string): void {
  if (environment[name] !== undefined) throw new PlatformConfigurationError(`${name} is ${why}`);
}

function requireNonempty(value: string, name: string): void {
  if (typeof value !== "string" || value.trim().length === 0) {
    throw new PlatformConfigurationError(`${name} must not be blank`);
  }
}

function requireIdentifier(value: string, name: string): void {
  if (
    typeof value !== "string" ||
    value.length === 0 ||
    !value.isWellFormed()
  ) {
    throw new PlatformConfigurationError(`${name} must be nonempty well-formed Unicode`);
  }
}

function requirePort(value: number, name: string): void {
  requirePositiveSafeInteger(value, name);
  if (value > 65_535) {
    throw new PlatformConfigurationError(`${name} must not exceed 65535`);
  }
}

function requirePositiveSafeInteger(value: number, name: string): void {
  if (!Number.isSafeInteger(value) || value <= 0) {
    throw new PlatformConfigurationError(`${name} must be a positive safe integer`);
  }
}
