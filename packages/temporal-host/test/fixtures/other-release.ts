/** The bundle of a release whose Workflows are the engine's own but for what a fixture changes in them. */
import { fileURLToPath } from "node:url";

import { DefaultLogger, bundleWorkflowCode, type WorkflowBundleWithSourceMap } from "@temporalio/worker";

const { workflowInterceptorModules } = await import(new URL("../../dist/worker.js", import.meta.url).href) as typeof import("../../src/worker.ts");

/**
 * With the engine's interceptors: a bundle without them leaves no mark, and so cannot replay any instance that the engine served,
 * whatever the fixture changes (2026-12-31).
 */
export function bundleOfRelease(fixture: "admitting-workflows" | "failing-step" | "quick-loans" | "unreplayable-workflows"): Promise<WorkflowBundleWithSourceMap> {
  return bundleWorkflowCode({ workflowsPath: fileURLToPath(new URL(`${fixture}.ts`, import.meta.url)),
    workflowInterceptorModules: [...workflowInterceptorModules], logger: new DefaultLogger("ERROR") });
}
