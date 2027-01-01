import { createFailureReporter } from "@bpmn-lean/platform-failure-log";
import type { FailureReporter } from "@bpmn-lean/platform-failure-log";

/** What answers a request although the engine failed it, so that no HTTP boundary tells why: the services, and the engine's own reads.
 * A wish for a new reading fails beside a request, whose answer it does not change. */
export const ServiceFailureFamily = Object.freeze({
  DirectStart: "directStart",
  MessageStart: "messageStart",
  DefinitionSchedule: "definitionSchedule",
  TimerStart: "timerStart",
  IncidentAction: "incidentAction",
  WorkCompletion: "workCompletion",
  ReadingWish: "readingWish",
  Engine: "engine",
  /** A list that goes on without the instances whose record cannot be read. */
  InstanceList: "instanceList",
  /** A look at the action history that shows damaged entries marked. */
  ActionHistory: "actionHistory",
} as const);

export type ServiceFailureFamily = typeof ServiceFailureFamily[keyof typeof ServiceFailureFamily];

export type ServiceFailureReporter = FailureReporter<ServiceFailureFamily>;

/** Tells each such failure as a JSON line on stderr, and the same one at most once in five minutes. */
export function createStderrServiceFailureReporter(): ServiceFailureReporter {
  return createFailureReporter<ServiceFailureFamily>("serviceFailure");
}
