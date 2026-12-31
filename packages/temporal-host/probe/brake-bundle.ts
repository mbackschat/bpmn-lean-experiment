/** Part of a measurement, never merged: the product's Workflow bundle with `brake.ts` in it, made once, for each plan it is given. */
import { fileURLToPath } from "node:url";

import type {} from "./brake.ts";
import { DefaultLogger, bundleWorkflowCode, type WorkflowBundleWithSourceMap } from "@temporalio/worker";

const { bindBuiltIns, concatenateModules, workflowInterceptorModules } = await import(new URL("../dist/worker.js", import.meta.url).href) as typeof import("../src/worker.ts");
const placeholder = "__BRAKE_PLAN__";
let made: Promise<WorkflowBundleWithSourceMap> | undefined;

/** `plan` gives the loops for each replayed activation, or `fails`, by the Workflow ID; `*` stands for every other Run. */
export async function brakedBundle(plan: Readonly<Record<string, number | "fails">>): Promise<WorkflowBundleWithSourceMap> {
  made ??= bundleWorkflowCode({ workflowsPath: fileURLToPath(new URL("../dist/workflows.js", import.meta.url)), logger: new DefaultLogger("ERROR"), webpackConfigHook: concatenateModules,
    workflowInterceptorModules: [...workflowInterceptorModules, fileURLToPath(new URL("./brake.ts", import.meta.url))] }).then(bindBuiltIns);
  const bundle = await made;
  if (bundle.code.split(`"${placeholder}"`).length !== 2) throw new Error("the bundle names the plan of the brake not exactly once");
  const text = Object.entries(plan).map(([id, loops]) => `${id}=${String(loops)}`).join(";");
  return { ...bundle, code: bundle.code.replace(`"${placeholder}"`, () => JSON.stringify(text)) };
}
