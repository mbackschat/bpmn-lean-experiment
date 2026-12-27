import { createFailureReporter } from "@bpmn-lean/platform-failure-log";
import type { FailureReporter } from "@bpmn-lean/platform-failure-log";

/** The services that answer a request although the engine failed them, so that no HTTP boundary reports the failure. */
export const ServiceFailureFamily = Object.freeze({
  DirectStart: "directStart",
  MessageStart: "messageStart",
  DefinitionSchedule: "definitionSchedule",
  IncidentAction: "incidentAction",
  WorkCompletion: "workCompletion",
} as const);

export type ServiceFailureFamily = typeof ServiceFailureFamily[keyof typeof ServiceFailureFamily];

export type ServiceFailureReporter = FailureReporter<ServiceFailureFamily>;

/** Tells each such failure as a JSON line on stderr, and the same one at most once in five minutes. */
export function createStderrServiceFailureReporter(): ServiceFailureReporter {
  return createFailureReporter<ServiceFailureFamily>("serviceFailure");
}
