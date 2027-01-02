/**
 * What one deployment's engine is: its profile catalog and the capabilities its Workers serve. Neither has a safe default,
 * so the value is required and decoded exactly; the server and the recovery worker read the same environment variable and
 * therefore agree on it.
 */
import { engineHostRefusalCodes, type EngineHostCapability, type EngineServedRequirements } from "@bpmn-lean/engine-api";

import type { ProfileRelations } from "./gateway-context.js";

export type EngineDeployment = Readonly<{
  /** Profile identifier to the relation identifiers it selects; `[]` is the standards reading. */
  profiles: Readonly<Record<string, readonly string[]>>;
  servedRequirements: EngineServedRequirements;
}>;

export const engineDeploymentEnvironmentVariable = "PLATFORM_ENGINE_DEPLOYMENT_JSON";

const capabilities = Object.keys(engineHostRefusalCodes) as EngineHostCapability[];

/** The members a refusal can name, each with the setting that holds it, so that an operator finds the line to correct. */
type DeploymentMember =
  | typeof engineDeploymentEnvironmentVariable
  | "PLATFORM_ENGINE_DEPLOYMENT_JSON.profiles"
  | "PLATFORM_ENGINE_DEPLOYMENT_JSON.servedRequirements"
  | `PLATFORM_ENGINE_DEPLOYMENT_JSON.servedRequirements.${EngineHostCapability}`
  | DeploymentProfile;

/** A profile by its place in the catalog, counted from 1 in JavaScript's member order, because its key is a value. */
type DeploymentProfile = `profile ${number} of PLATFORM_ENGINE_DEPLOYMENT_JSON.profiles`;

type DeploymentRule =
  | "is required"
  | "must be strict JSON"
  | "must be a JSON object"
  | "must be a boolean"
  | "must have a nonempty well-formed identifier"
  | "must be an array of nonempty well-formed relation identifiers"
  | "must not repeat a relation"
  | `must have exactly the members ${string}`;

/** A deployment that cannot be read. Its message names the member at fault and quotes nothing the deployment holds, so it may be shown. */
export class EngineDeploymentError extends TypeError {
  constructor(member: DeploymentMember, rule: DeploymentRule) {
    super(`${member} ${rule}`);
    this.name = "EngineDeploymentError";
  }
}

function requireRecord(value: unknown, member: DeploymentMember): Record<string, unknown> {
  if (value === null || typeof value !== "object" || Array.isArray(value)) {
    throw new EngineDeploymentError(member, "must be a JSON object");
  }
  return value as Record<string, unknown>;
}

function requireKeys(value: Record<string, unknown>, member: DeploymentMember, keys: readonly string[]): void {
  const actual = Object.keys(value).sort();
  const expected = [...keys].sort();
  if (actual.length !== expected.length || actual.some((key, index) => key !== expected[index])) {
    throw new EngineDeploymentError(member, `must have exactly the members ${JSON.stringify(expected)}`);
  }
}

function isIdentifier(value: unknown): value is string {
  return typeof value === "string" && value.length > 0 && value.isWellFormed();
}

export function decodeEngineDeployment(value: unknown): EngineDeployment {
  const record = requireRecord(value, "PLATFORM_ENGINE_DEPLOYMENT_JSON");
  requireKeys(record, "PLATFORM_ENGINE_DEPLOYMENT_JSON", ["profiles", "servedRequirements"]);
  const profiles = requireRecord(record.profiles, "PLATFORM_ENGINE_DEPLOYMENT_JSON.profiles");
  const catalog: [string, readonly string[]][] = [];
  for (const [index, [profileId, relations]] of Object.entries(profiles).entries()) {
    const member: DeploymentProfile = `profile ${index + 1} of PLATFORM_ENGINE_DEPLOYMENT_JSON.profiles`;
    if (!isIdentifier(profileId)) throw new EngineDeploymentError(member, "must have a nonempty well-formed identifier");
    if (!Array.isArray(relations) || !Array.from(relations).every(isIdentifier)) {
      throw new EngineDeploymentError(member, "must be an array of nonempty well-formed relation identifiers");
    }
    if (new Set(relations).size !== relations.length) throw new EngineDeploymentError(member, "must not repeat a relation");
    catalog.push([profileId, [...relations]]);
  }
  const served = requireRecord(record.servedRequirements, "PLATFORM_ENGINE_DEPLOYMENT_JSON.servedRequirements");
  requireKeys(served, "PLATFORM_ENGINE_DEPLOYMENT_JSON.servedRequirements", capabilities);
  for (const capability of capabilities) {
    if (typeof served[capability] !== "boolean") {
      throw new EngineDeploymentError(`PLATFORM_ENGINE_DEPLOYMENT_JSON.servedRequirements.${capability}`, "must be a boolean");
    }
  }
  return {
    // An assignment to `__proto__` would set the catalog's prototype instead of the profile.
    profiles: Object.fromEntries(catalog),
    servedRequirements: Object.fromEntries(capabilities.map((capability) => [capability, served[capability]])) as
      EngineServedRequirements,
  };
}

export function readEngineDeploymentEnvironment(environment: Readonly<Record<string, string | undefined>>): EngineDeployment {
  const encoded = environment[engineDeploymentEnvironmentVariable];
  if (encoded === undefined) throw new EngineDeploymentError(engineDeploymentEnvironmentVariable, "is required");
  let parsed: unknown;
  try {
    parsed = JSON.parse(encoded);
  } catch {
    throw new EngineDeploymentError(engineDeploymentEnvironmentVariable, "must be strict JSON");
  }
  return decodeEngineDeployment(parsed);
}

/** The gateway runtime options a deployment determines. */
export function engineDeploymentRuntimeOptions(deployment: EngineDeployment): Readonly<{
  profileRelations: ProfileRelations;
  servedRequirements: EngineServedRequirements;
}> {
  const catalog = new Map(Object.entries(deployment.profiles));
  return {
    profileRelations: (profileId) => catalog.get(profileId) ?? null,
    servedRequirements: { ...deployment.servedRequirements },
  };
}
