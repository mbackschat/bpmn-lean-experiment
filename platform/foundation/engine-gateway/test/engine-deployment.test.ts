/** The engine deployment value both Product 2 processes read from one environment variable. */
import assert from "node:assert/strict";
import { test } from "node:test";

import {
  decodeEngineDeployment,
  engineDeploymentRuntimeOptions,
  EngineDeploymentError,
  readEngineDeploymentEnvironment,
} from "@bpmn-lean/platform-engine-gateway";

const served = { timers: true, messages: true, effects: false, userTasks: true, calls: false } as const;
const deployment = {
  profiles: { standard: [], incidents: ["CIB-EXT-0013", "CIB-OP-0009"] },
  servedRequirements: served,
  effectStartToCloseMs: 30_000,
} as const;

test("a deployment decodes into its profile catalog, served requirements and effect bound", () => {
  const decoded = decodeEngineDeployment(structuredClone(deployment));
  assert.deepEqual(decoded, deployment);
  const options = engineDeploymentRuntimeOptions(decoded);
  assert.deepEqual(options.profileRelations("incidents"), ["CIB-EXT-0013", "CIB-OP-0009"]);
  assert.deepEqual(options.profileRelations("standard"), []);
  assert.equal(options.profileRelations("absent"), null);
  // An inherited member is not a catalog entry.
  assert.equal(options.profileRelations("toString"), null);
  assert.deepEqual(options.servedRequirements, served);
  assert.equal(options.effectStartToCloseMs, 30_000);
});

test("a profile keeps its relations whatever its identifier is", () => {
  const encoded = JSON.stringify(deployment).replace('"standard"', '"__proto__"');
  const decoded = readEngineDeploymentEnvironment({ PLATFORM_ENGINE_DEPLOYMENT_JSON: encoded });
  assert.deepEqual(Object.keys(decoded.profiles), ["__proto__", "incidents"]);
  const { profileRelations } = engineDeploymentRuntimeOptions(decodeEngineDeployment(structuredClone(decoded)));
  assert.deepEqual(profileRelations("__proto__"), []);
  assert.deepEqual(profileRelations("incidents"), ["CIB-EXT-0013", "CIB-OP-0009"]);
});

test("the environment variable is required and strict JSON", () => {
  assert.deepEqual(
    readEngineDeploymentEnvironment({ PLATFORM_ENGINE_DEPLOYMENT_JSON: JSON.stringify(deployment) }),
    deployment,
  );
  assert.throws(() => readEngineDeploymentEnvironment({}), /PLATFORM_ENGINE_DEPLOYMENT_JSON is required/u);
  assert.throws(() => readEngineDeploymentEnvironment({ PLATFORM_ENGINE_DEPLOYMENT_JSON: "{" }), /strict JSON/u);
});

test("every member is exact: no unknown, missing or loosely typed field is defaulted", () => {
  const { effectStartToCloseMs: _bound, ...withoutBound } = deployment;
  for (const candidate of [
    null,
    [],
    withoutBound,
    { ...deployment, extra: true },
    { ...deployment, profiles: [] },
    { ...deployment, profiles: { "": [] } },
    { ...deployment, profiles: { standard: ["CIB-OP-0009", "CIB-OP-0009"] } },
    { ...deployment, profiles: { standard: [""] } },
    { ...deployment, profiles: { standard: "CIB-OP-0009" } },
    { ...deployment, profiles: { standard: new Array(1) } },
    { ...deployment, servedRequirements: { ...served, timers: "yes" } },
    { ...deployment, servedRequirements: { ...served, compensation: true } },
    { ...deployment, servedRequirements: { timers: true } },
    { ...deployment, effectStartToCloseMs: 0 },
    { ...deployment, effectStartToCloseMs: 1.5 },
  ]) {
    assert.throws(() => decodeEngineDeployment(candidate), EngineDeploymentError);
  }
});

test("a refusal names the member at fault, a profile by its place, and quotes nothing the deployment holds", () => {
  const marker = "PRIVATE204\nsecond";
  for (const [candidate, message] of [
    [{ ...deployment, [marker]: true }, 'engine deployment must have exactly the members ["effectStartToCloseMs","profiles","servedRequirements"]'],
    [{ ...deployment, profiles: { standard: [], [marker]: false } }, "profile 2 of engine deployment.profiles must be an array of nonempty well-formed relation identifiers"],
    [{ ...deployment, profiles: { [marker]: [marker, 7] } }, "profile 1 of engine deployment.profiles must be an array of nonempty well-formed relation identifiers"],
    [{ ...deployment, profiles: { [marker]: [marker, marker] } }, "profile 1 of engine deployment.profiles must not repeat a relation"],
    [{ ...deployment, profiles: { [`${marker}\ud800`]: [] } }, "profile 1 of engine deployment.profiles must have a nonempty well-formed identifier"],
    [{ ...deployment, servedRequirements: { ...served, timers: marker } }, "engine deployment.servedRequirements.timers must be a boolean"],
    [{ ...deployment, effectStartToCloseMs: marker }, "engine deployment.effectStartToCloseMs must be a positive safe integer"],
  ] as const) {
    assert.throws(() => decodeEngineDeployment(candidate), { name: "EngineDeploymentError", message });
  }
});
