import { createFailureReporter } from "@bpmn-lean/platform-failure-log";
import type { FailureReporter } from "@bpmn-lean/platform-failure-log";

/** What answers a request although the engine failed it, so that no HTTP boundary tells why: the services, and the engine's own reads.
 * A wish for a new reading fails beside a request, whose answer it does not change. */
export const ServiceFailureFamily = Object.freeze({
  DirectStart: "directStart",
  MessageStart: "messageStart",
  DefinitionSchedule: "definitionSchedule",
  /** A Message sent by its name whose answer the engine did not give, or the platform could not store. */
  SentMessage: "sentMessage",
  /** The same of a Signal. */
  SentSignal: "sentSignal",
  TimerStart: "timerStart",
  IncidentAction: "incidentAction",
  WorkCompletion: "workCompletion",
  ReadingWish: "readingWish",
  Engine: "engine",
  /** A list that goes on without the instances whose record cannot be read. */
  InstanceList: "instanceList",
  /** A look at the action history that shows damaged entries marked. */
  ActionHistory: "actionHistory",
  /** A question for the health of the server that its database did not answer. Whoever watches asks every few seconds. */
  Readiness: "readiness",
  /** A request whose sender the gateway does not name so that it can be believed. */
  SignIn: "signIn",
  /** A request that is refused before any route sees it, since its method or its address cannot be read. Anybody can send many. */
  UnreadableRequest: "unreadableRequest",
} as const);

export type ServiceFailureFamily = typeof ServiceFailureFamily[keyof typeof ServiceFailureFamily];

export type ServiceFailureReporter = FailureReporter<ServiceFailureFamily>;

/** Tells each such failure as a JSON line on stderr, and the same one at most once in five minutes. */
export function createStderrServiceFailureReporter(): ServiceFailureReporter {
  return createFailureReporter<ServiceFailureFamily>("serviceFailure");
}
