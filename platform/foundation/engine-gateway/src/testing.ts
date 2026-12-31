/**
 * Test support for Product 2's compositions: an engine host runtime whose processes, population and Schedules run
 * in-process on the kernel (`@bpmn-lean/engine-api/testing`), so a composition deploys and starts definitions without a
 * Temporal server; and the tables that say what Product 2 does with each published fact, for the test that holds them to the
 * engine's schema.
 */
import { createMemoryEngineHost, type MemoryEngineHost, type MemoryEngineHostOptions } from "@bpmn-lean/engine-api/testing";

import { compileCaller } from "@bpmn-lean/engine-api/testing";

import type { EngineHostRuntime } from "@bpmn-lean/engine-api";

export { ChainState, EndedUnreadableError, EngineFailingReason, EnginePart, EngineSightingKind, EngineStandCause } from "@bpmn-lean/engine-api/testing";
import { BpmnEngineGateway } from "./index.js";

export { FactUse, formFieldFacts, incidentEffectFacts, incidentFacts, userTaskFacts } from "./entry-facts.js";

/** The gateway for an engine that takes a file which calls processes of other files, which `compileDefinitionForDeployment` refuses. */
export class CallerGateway extends BpmnEngineGateway {
  protected override compileForDeployment(request: Parameters<typeof compileCaller>[0]): ReturnType<typeof compileCaller> {
    return compileCaller(request);
  }
}

/** An in-process engine host runtime; it opens no connection, so `ensureConnected` and `close` do nothing. */
export function createMemoryEngineHostRuntime(options: MemoryEngineHostOptions = {}): EngineHostRuntime & Readonly<{ host: MemoryEngineHost }> {
  return {
    host: createMemoryEngineHost(options),
    ensureConnected: async () => undefined,
    close: async () => undefined,
  };
}
