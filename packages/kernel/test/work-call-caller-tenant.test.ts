/**
 * A Call binds within its caller's tenant (R-N2, `Program.caller`): CIB looks a callee up by key and the caller
 * definition's tenant (`CallableElementUtil.java:46-50`, `:79-99`). Admission refuses every tenant until multi-tenancy's
 * behaviour lands (`process.definition.binding`), so the step runs an unadmitted program: the root `T` of deployment 1
 * calls `Called` under the latest binding, carried as version 1 of tenant `a` (`CS → CU → CE`) and version 2 of tenant
 * `b` (`DS → DU → DE`), both stamped by deployment 1.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { decodeProgram, step, stimulusFromJson } from "./lean-paired.ts";

import {
  activity, append, base, callWork, definitionRef, end, flow, start, task, userWork, withFlows, withOptions, wired,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";

const cibKey = { calledElementResolution: "cibKey" };

function waitsIn(rootTenant: string | null): string[] {
  const caller = append(task(activity("T", callWork()))(base()), start("CS"), activity("CU", userWork()), end("CE"), start("DS"),
    activity("DU", userWork()), end("DE"));
  const called = (version: number, tenant: string, children: string[]): Json => ({
    definition: definitionRef("Called", { version, deployment: 1, tenant }), children, variables: [], executable: true, declarations: [],
    priorities: { job: null, task: null }, listeners: [],
  });
  const program = withFlows({
    ...caller, identity: { ...(caller.identity as Json), deployment: 1, tenant: rootTenant },
    processes: [called(1, "a", ["CS", "CU", "CE"]), called(2, "b", ["DS", "DU", "DE"])],
  }, flow("c1", "CS", "CU"), flow("c2", "CU", "CE"), flow("d1", "DS", "DU"), flow("d2", "DU", "DE"));
  const decoded = decodeProgram(wired(withOptions(program, cibKey)));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  const stimulus = stimulusFromJson({ commandId: "c", kind: "start", instanceId: "I", variables: [] });
  assert.ok(stimulus.ok, stimulus.ok ? "" : stimulus.refusal);
  const outcome = step(decoded.value, null, stimulus.value[1]);
  assert.ok(outcome.ok);
  const text = JSON.stringify(outcome.value);
  return ["CU", "DU"].filter((id) => text.includes(`"${id}"`));
}

test("a Call binds the latest version of its caller's tenant, not a later version of another tenant", () => {
  assert.deepEqual(waitsIn("a"), ["CU"]);
  assert.deepEqual(waitsIn("b"), ["DU"]);
});
