/** Every route of the server that changes something, with who may use it. */
import {
  definitionCorrelatedMessagePublicationPath,
  definitionSchedulePath,
  definitionTimerStartDonePath,
  definitionTimerStartPath,
  definitionVersionStartPath,
  definitionsCollectionPath,
  freedClaimPath,
  historyDeletionChangePath,
  incidentActionPath,
  instanceReleasePath,
  messageStartPublicationPath,
  sentMessagePath,
  sentSignalPath,
  workTaskClaimPath,
  workTaskCompletionPath,
  workTaskReleasePath,
} from "@bpmn-lean/platform-contracts";

export type ChangingRoute = Readonly<{
  /** The source file that answers it, from `platform/` on. */
  file: string;
  method: "DELETE" | "POST" | "PUT";
  path: string;
  body?: string;
  mayUse: "operationsGroup" | "everybody" | "whoeverTheTaskIsFor";
}>;

const definitions = "modules/definitions/src";
const work = "modules/work/src/work-http-routes.ts";
const taskId = { processInstanceId: "p", elementId: "Review", activation: 1 };

export const changingRoutes: readonly ChangingRoute[] = [
  // Without its parameters, so that a member of the group gets no further than to hear so.
  { file: `${definitions}/http-routes.ts`, method: "POST", path: definitionsCollectionPath(), body: "<definitions/>", mayUse: "operationsGroup" },
  { file: `${definitions}/http-routes.ts`, method: "PUT", path: definitionVersionStartPath("P", 1, "s"), mayUse: "everybody" },
  { file: `${definitions}/message-start-publication-http-routes.ts`, method: "PUT", path: messageStartPublicationPath("m"), mayUse: "everybody" },
  { file: `${definitions}/definition-correlated-message-http-routes.ts`, method: "PUT", path: definitionCorrelatedMessagePublicationPath("P", 1, "m"), mayUse: "operationsGroup" },
  { file: `${definitions}/definition-schedule-http-routes.ts`, method: "PUT", path: definitionSchedulePath("P", 1, "s"), mayUse: "operationsGroup" },
  { file: `${definitions}/definition-schedule-http-routes.ts`, method: "DELETE", path: definitionSchedulePath("P", 1, "s"), mayUse: "operationsGroup" },
  { file: `${definitions}/definition-timer-start-http-routes.ts`, method: "PUT", path: definitionTimerStartPath("P", 1), mayUse: "operationsGroup" },
  { file: `${definitions}/definition-timer-start-http-routes.ts`, method: "POST", path: definitionTimerStartDonePath("P", 1), mayUse: "operationsGroup" },
  { file: "modules/operate/src/incident-http-routes.ts", method: "PUT", path: incidentActionPath("a"), mayUse: "operationsGroup" },
  { file: "modules/operate/src/instance-release-http-routes.ts", method: "PUT", path: instanceReleasePath("3f0c1b52-6a5e-4a55-9a51-0d9c7f1f2b10"), mayUse: "operationsGroup" },
  { file: "modules/operate/src/history-deletion-http-routes.ts", method: "PUT", path: historyDeletionChangePath(1), body: JSON.stringify({ isOn: true, defaultDays: null }), mayUse: "operationsGroup" },
  // Whoever may begin a process may do so by a Message too. What reaches an instance that waits is the group's.
  { file: "modules/operate/src/sent-command-http-routes.ts", method: "PUT", path: sentMessagePath("sent-1"), body: JSON.stringify({ name: "M", receivers: "waiting" }), mayUse: "operationsGroup" },
  { file: "modules/operate/src/sent-command-http-routes.ts", method: "PUT", path: sentMessagePath("sent-2"), body: JSON.stringify({ name: "M", receivers: "waitingOrStart" }), mayUse: "operationsGroup" },
  { file: "modules/operate/src/sent-command-http-routes.ts", method: "PUT", path: sentMessagePath("sent-3"), body: JSON.stringify({ name: "M", receivers: "start" }), mayUse: "everybody" },
  { file: "modules/operate/src/sent-command-http-routes.ts", method: "PUT", path: sentSignalPath("sent-1"), body: JSON.stringify({ name: "S" }), mayUse: "operationsGroup" },
  { file: work, method: "PUT", path: workTaskClaimPath(taskId), mayUse: "whoeverTheTaskIsFor" },
  { file: work, method: "DELETE", path: workTaskReleasePath(taskId, { actionId: "a", generation: 1 }), mayUse: "whoeverTheTaskIsFor" },
  { file: work, method: "PUT", path: workTaskCompletionPath("a"), mayUse: "whoeverTheTaskIsFor" },
  { file: work, method: "PUT", path: freedClaimPath("a"), body: JSON.stringify({ taskId, heldBy: "demo-user", generation: 1 }), mayUse: "operationsGroup" },
];

/**
 * How often each source file names a changing method. A new route names one once more, unless it shares the line of another one, as a further
 * kind of route would, or only asks whether the method is another than GET: such a one must be put into the table above by hand.
 */
export const namedMethods: Readonly<Record<string, Readonly<Partial<Record<string, number>>>>> = {
  [`${definitions}/definition-correlated-message-http-routes.ts`]: { PUT: 3 },
  [`${definitions}/definition-schedule-http-routes.ts`]: { DELETE: 1, PUT: 1 },
  [`${definitions}/definition-timer-start-http-routes.ts`]: { POST: 1, PUT: 1 },
  [`${definitions}/http-routes.ts`]: { POST: 1, PUT: 3 },
  [`${definitions}/message-start-publication-http-routes.ts`]: { PUT: 2 },
  "modules/operate/src/history-deletion-http-routes.ts": { PUT: 1 },
  "modules/operate/src/incident-http-routes.ts": { PUT: 3 },
  "modules/operate/src/instance-release-http-routes.ts": { PUT: 1 },
  "modules/operate/src/sent-command-http-routes.ts": { PUT: 1 },
  [work]: { DELETE: 2, PUT: 6 },
};
