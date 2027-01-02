/** The engine's compilation answer in Product 2's terms: what it accepted or refused, under Product 2's identity. */
import { EngineDefinitionCompilationStatus, type EngineDeployableCompilation } from "@bpmn-lean/engine-api";
import type { ExactPublicSourceIdentity } from "@bpmn-lean/platform-contracts";

import { contentNotices, mapDefinitionStartCapabilities } from "./definition-capabilities.js";
import { platformIdentity, platformSource } from "./gateway-context.js";
import type { DefinitionCompilationResult, DefinitionDiagnostic } from "./index.js";
import { timerStartSchedule } from "./timer-start-gateway.js";
import { definitionUserTask } from "./user-task-gateway.js";

/**
 * An accepted answer keeps the engine's notices unchanged, with those of the starts that Product 2 cannot serve behind them; one whose start capabilities Product 2 cannot publish
 * becomes a refusal.
 */
export function platformCompilationResult(result: EngineDeployableCompilation): DefinitionCompilationResult {
  switch (result.status) {
    case EngineDefinitionCompilationStatus.Accepted: {
      const mapped = mapDefinitionStartCapabilities(result.capabilities);
      if (mapped.kind === "refused") {
        return rejectedCompilation(platformSource(result.source),
          { code: mapped.code, element: mapped.element, evidence: mapped.evidence });
      }
      return {
        status: EngineDefinitionCompilationStatus.Accepted,
        source: platformSource(result.source),
        diagnostics: [],
        notices: [...result.notices, ...contentNotices(result)],
        historyDays: result.historyTimeToLive,
        definition: platformIdentity(result.definition),
        startCapabilities: mapped.capabilities,
        timerStartSchedule: timerStartSchedule(result.capabilities),
        resources: result.resources,
        userTasks: result.userTasks.map(definitionUserTask),
        ...result.declaredProcesses.length === 1 && result.calledElsewhere.length === 0 ? {}
          : { processes: { declared: result.declaredProcesses, called: result.calledElsewhere, unbound: result.unbound } },
      };
    }
    case EngineDefinitionCompilationStatus.Rejected:
      return {
        status: result.status,
        source: platformSource(result.source),
        diagnostics: result.diagnostics,
        definition: undefined,
      };
  }
}

export function rejectedCompilation(source: ExactPublicSourceIdentity, diagnostic: DefinitionDiagnostic):
  DefinitionCompilationResult {
  return { status: EngineDefinitionCompilationStatus.Rejected, source, diagnostics: [diagnostic], definition: undefined };
}
