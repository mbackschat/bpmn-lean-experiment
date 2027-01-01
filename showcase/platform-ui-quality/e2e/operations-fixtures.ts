import { createHash } from "node:crypto";

import type { Page, Route } from "@playwright/test";

import {
  installPublicApiFixtures,
} from "./fixtures.ts";

export enum FixtureIncidentCollectionState {
  Normal = "normal",
  Empty = "empty",
  Loading = "loading",
  Error = "error",
  Unavailable = "unavailable",
  Unsupported = "unsupported",
  Held = "held",
  Untaken = "untaken",
  Waiting = "waiting",
  Incomplete = "incomplete",
  NewInstance = "newInstance",
  /** Somebody acted on an instance after it was read, so that whatever is left of it may be over. */
  ActedOn = "actedOn",
  Aged = "aged",
  AgedForNow = "agedForNow",
  /** One step, in a called process of another file, with the ID of a step that the caller's own file has too. */
  Called = "called",
}

export enum FixtureIncidentActionState {
  Stable = "stable",
  RetryResponseLoss = "retryResponseLoss",
  OutcomeUnknown = "outcomeUnknown",
  Pending = "pending",
}

export enum FixtureIncidentAuditState {
  Normal = "normal",
  Empty = "empty",
  Loading = "loading",
  Error = "error",
}

export type OperationsFixtureOptions = Readonly<{
  actions?: FixtureIncidentActionState;
  audit?: FixtureIncidentAuditState;
  incidents?: FixtureIncidentCollectionState;
}>;

export type CapturedIncidentAction = Readonly<{
  body: string;
  url: string;
}>;

export type OperationsFixtureCapture = Readonly<{
  actions: CapturedIncidentAction[];
}>;

const sourceSha256 = "c".repeat(64);
const presentationGeneratorSha256 = "d".repeat(64);
const processId = "Process_Enterprise_Incident_Recovery_And_Regulatory_Cancellation";
const secondProcessId = "Process_Incident_Retry_Only";

const definition = definitionVersion(processId, "cibseven-2.2.0");
const retryOnlyDefinition = definitionVersion(secondProcessId, "cibseven-2.2.0");

export const operationsFixtureLabels = {
  actor: "operator-responsible-for-european-regulatory-incident-recovery-2026",
  element: "ServiceTask_Transmit_Validated_Customer_Onboarding_To_Regulated_Core_Banking_System",
  process: "incident-process-instance-eu-central-regulated-onboarding-2026-08-14-000001",
  processModel: processId,
  secondElement: "ServiceTask_Retry_External_Compliance_Check",
  secondProcess: "incident-process-instance-eu-central-regulated-onboarding-2026-08-14-000002",
} as const;

const primaryIncident = incident(
  operationsFixtureLabels.process,
  operationsFixtureLabels.element,
  definition,
  true,
  1,
);
const secondaryIncident = incident(
  operationsFixtureLabels.secondProcess,
  operationsFixtureLabels.secondElement,
  retryOnlyDefinition,
  false,
  2,
);

const calledFile = { processId: "Payment", version: 4, sourceSha256: "e".repeat(64) } as const;
const paymentVersion = definitionVersion(calledFile.processId, "cibseven-2.2.0");
/** The upload has another number than the engine gave the called version. */
const calledDefinition = { ...paymentVersion, version: 2, source: { ...paymentVersion.source, sha256: calledFile.sourceSha256 } } as const;
const effectOfCalled = { ...primaryIncident.incident.effect.id, processInstanceId: "called-payment-1" } as const;
const calledIncident = {
  ...primaryIncident,
  incident: {
    ...primaryIncident.incident, id: { effectId: effectOfCalled, generation: 1 }, effect: { ...primaryIncident.incident.effect, id: effectOfCalled }, calledProcess: calledFile,
  },
  availableInteractions: [{ kind: "retryIncident", incidentId: { effectId: effectOfCalled, generation: 1 } }],
} as const;

export async function installOperationsApiFixtures(
  page: Page,
  options: OperationsFixtureOptions = {},
): Promise<OperationsFixtureCapture> {
  await installPublicApiFixtures(page);
  const actions: CapturedIncidentAction[] = [];
  const actionAttempts = new Map<string, number>();
  let newUntil: number | undefined;
  await page.route("**/api/v1/**", async (route) => {
    const request = route.request();
    const url = new URL(request.url());
    const path = url.pathname;
    if (request.method() === "GET" && path === "/api/v1/incidents") {
      const find = new URL(request.url()).searchParams.get("find");
      if (find !== null) {
        return json(route, { incidents: [primaryIncident, secondaryIncident].filter(({ incident: { id } }) => id.effectId.elementId.includes(find)) });
      }
      return fulfillIncidentCollection(
        route,
        options.incidents ?? FixtureIncidentCollectionState.Normal,
        () => Date.now() < (newUntil ??= Date.now() + 3_000),
      );
    }
    if (request.method() === "GET" && path.startsWith("/api/v1/incidents/")) {
      const current = incidentFromDetailPath(path);
      return current === undefined
        ? json(route, apiError("The current incident was not found."), 404)
        : json(route, current);
    }
    if (request.method() === "PUT" && path.startsWith("/api/v1/incident-actions/")) {
      const body = request.postData() ?? "";
      actions.push({ body, url: request.url() });
      const attempt = (actionAttempts.get(path) ?? 0) + 1;
      actionAttempts.set(path, attempt);
      return fulfillIncidentAction(
        route,
        body,
        options.actions ?? FixtureIncidentActionState.Stable,
        attempt,
      );
    }
    if (request.method() === "GET" && path === "/api/v1/incident-audit") {
      return fulfillIncidentAudit(
        route,
        options.audit ?? FixtureIncidentAuditState.Normal,
        url,
      );
    }
    if (
      request.method() === "GET" &&
      path.includes(`/api/v1/definitions/${encodeURIComponent(processId)}/`) &&
      path.endsWith("/presentation")
    ) {
      return json(route, incidentDiagramPresentation());
    }
    if (request.method() === "GET" && path === `/api/v1/definitions/${processId}/versions/1/calls/${calledFile.processId}/${calledFile.version}/${calledFile.sourceSha256}`) {
      return json(route, { called: calledFile, definition: calledDefinition });
    }
    if (request.method() === "GET" && path === `/api/v1/definitions/${calledFile.processId}/versions/2/presentation`) {
      return json(route, incidentDiagramPresentation(calledDefinition));
    }
    return route.fallback();
  });
  return { actions };
}

function definitionVersion(
  exactProcessId: string,
  semanticProfile: string,
) {
  return {
    processId: exactProcessId,
    version: 1,
    source: {
      kind: "bpmnSource",
      id: `${exactProcessId}.bpmn`,
      sha256: sourceSha256,
      byteLength: 1_024,
      declaredEncoding: "UTF-8",
      decodedAs: "UTF-8",
    },
    semanticProfile,
    sourceOverlay: null,
    startCapabilities: { messageStarts: [], timerStarts: [] },
  } as const;
}

function incident(
  processInstanceId: string,
  elementId: string,
  exactDefinition: ReturnType<typeof definitionVersion>,
  cancellable: boolean,
  generation: number,
) {
  const effectId = { processInstanceId, elementId, activation: 1 } as const;
  const incidentId = { effectId, generation } as const;
  const retry = { kind: "retryIncident", incidentId } as const;
  const cancel = {
    kind: "cancelIncidentProcess",
    processInstanceId,
    incidentId,
  } as const;
  return {
    hostingInstance: { processInstanceId, definition: exactDefinition },
    incident: {
      kind: "effectExecutionFailed",
      id: incidentId,
      effect: {
        id: effectId,
        descriptor: {
          protocol: "cibDelegate",
          operation: "transmitValidatedCustomerOnboarding",
        },
        withheldInputs: 0,
      },
    },
    availableInteractions: cancellable ? [retry, cancel] : [retry],
  } as const;
}

async function fulfillIncidentCollection(
  route: Route,
  state: FixtureIncidentCollectionState,
  isNew: () => boolean,
): Promise<void> {
  switch (state) {
    case FixtureIncidentCollectionState.Called:
      return json(route, { incidents: [calledIncident] });
    case FixtureIncidentCollectionState.NewInstance:
      return json(route, !isNew() ? { incidents: [primaryIncident, secondaryIncident] }
        : { incidents: [secondaryIncident], unread: { causes: [{ cause: "notReadYet", processInstances: 1, sinceEpochMs: 1_798_372_800_000 }] } });
    case FixtureIncidentCollectionState.ActedOn: {
      const { hostingInstance, incident: { id: { effectId }, effect: { descriptor } } } = primaryIncident;
      const { processId, version } = hostingInstance.definition;
      return json(route, {
        incidents: [{ ...primaryIncident, mayBeOver: true }, secondaryIncident],
        heldSteps: [{ hostingInstance, mayBeOver: true, heldStep: {
          id: { life: "life-000001", number: 1, occurrence: effectId }, heldAt: "2026-12-28T00:00:00.000Z", reason: "answerTooLarge", received: "answer",
        } }],
        untakenSteps: { moreHandlers: 0, unknownInstances: 0, handlers: [{
          handler: descriptor, reason: "notTaken", steps: 4, instances: 2, mayBeOverInstances: 1, since: "2026-12-28T00:00:00.000Z",
          places: [{ processId, version, calledProcessId: null, elementId: effectId.elementId, among: false }], morePlaces: 0, example: hostingInstance,
        }] },
        unread: { causes: [{ cause: "notReadYet", processInstances: 1, sinceEpochMs: 1_798_372_800_000 }] },
      });
    }
    case FixtureIncidentCollectionState.Normal:
      return json(route, { incidents: [primaryIncident, secondaryIncident] });
    case FixtureIncidentCollectionState.Empty:
      return json(route, { incidents: [] });
    case FixtureIncidentCollectionState.Unsupported: {
      const { hostingInstance, incident: { id: { effectId: { processInstanceId, elementId } } } } = primaryIncident;
      return json(route, { incidents: [], unsupportedIncidents: [{ hostingInstance, entry: { processInstanceId, elementId, reason: "timer" } }] });
    }
    case FixtureIncidentCollectionState.Held: {
      const { hostingInstance, incident: { id: { effectId } } } = primaryIncident;
      return json(route, { incidents: [], heldSteps: [{ hostingInstance, heldStep: {
        id: { life: "life-000001", number: 1, occurrence: effectId },
        heldAt: "2026-12-28T00:00:00.000Z", reason: "answerTooLarge", received: "answer",
      } }] });
    }
    case FixtureIncidentCollectionState.Untaken: {
      const { hostingInstance, incident: { id: { effectId: { elementId } }, effect: { descriptor } } } = primaryIncident;
      const { processId, version } = hostingInstance.definition;
      return json(route, { incidents: [], untakenSteps: { moreHandlers: 0, unknownInstances: 1, handlers: [{
        handler: descriptor, reason: "notTaken", steps: 4, instances: 2, since: "2026-12-28T00:00:00.000Z",
        places: [{ processId, version, calledProcessId: "Delivery", elementId, among: false }], morePlaces: 0, example: hostingInstance,
      }, {
        handler: descriptor, reason: "unanswered", steps: 1, instances: 1, since: "2026-12-28T01:00:00.000Z",
        places: [{ processId, version, calledProcessId: null, elementId, among: false }], morePlaces: 0, example: hostingInstance,
      }, {
        handler: descriptor, reason: "workerLost", steps: 1, instances: 1, since: "2026-12-28T02:00:00.000Z",
        places: [{ processId, version, calledProcessId: null, elementId, among: false }], morePlaces: 0, example: hostingInstance,
      }] } });
    }
    case FixtureIncidentCollectionState.Waiting: {
      const { hostingInstance, incident: { id: { effectId } } } = primaryIncident;
      const awaited = { ...effectId, elementId: operationsFixtureLabels.secondElement };
      return json(route, { incidents: [], waitingSteps: {
        moreInstances: 3, moreNotKnown: 0, notKnown: [{ ...hostingInstance, processInstanceId: operationsFixtureLabels.secondProcess }],
        instances: [{
          cause: "calls", hostingInstance, occurrence: effectId, stepName: "Transmit validated onboarding", dueAt: "2026-12-28T00:00:00.000Z", moreSteps: 2,
          awaitedSteps: [{ occurrence: awaited }], moreAwaitedCalls: 41,
        }, {
          cause: "earlierSignals", hostingInstance: { ...hostingInstance, processInstanceId: "waits-for-its-signals" }, occurrence: effectId,
          stepName: "Remind onboarding owner", dueAt: "2026-12-28T00:05:00.000Z", moreSteps: 0,
        }, {
          cause: "earlierDates", hostingInstance: { ...hostingInstance, processInstanceId: "waits-for-its-dates" }, occurrence: effectId,
          stepName: "Close onboarding", dueAt: "2026-12-28T00:10:00.000Z", moreSteps: 0, follows: { occurrence: awaited, stepName: "Remind onboarding owner" },
        }],
      } });
    }
    case FixtureIncidentCollectionState.Incomplete: {
      const sinceEpochMs = 1_798_372_800_000;
      const unread = {
        causes: [{ cause: "unreadable", processInstances: 1, sinceEpochMs }],
        instances: [{ hostingInstance: primaryIncident.hostingInstance, cause: "unreadable", sinceEpochMs }],
      };
      return json(route, { incidents: [], unread });
    }
    case FixtureIncidentCollectionState.Loading:
      await delay(500);
      return json(route, { incidents: [primaryIncident, secondaryIncident] });
    case FixtureIncidentCollectionState.Error:
      return json(route, apiError("The incident request could not be completed.", "internalFailure"), 500);
    case FixtureIncidentCollectionState.Unavailable:
      return json(route, apiError(
        "The current incident snapshot is unavailable.",
        "incidentSnapshotUnavailable",
      ), 503);
    case FixtureIncidentCollectionState.AgedForNow:
      return json(route, !isNew() ? { incidents: [primaryIncident, secondaryIncident] } : {
        incidents: [secondaryIncident],
        aged: { processInstances: 1, ofProcessInstances: 1, oldestEpochMs: 1_798_372_800_000, nothingReadSinceEpochMs: 1_798_372_800_000 },
      });
    case FixtureIncidentCollectionState.Aged:
      return json(route, {
        incidents: [primaryIncident, secondaryIncident], omittedIncidents: 40,
        aged: { processInstances: 1, ofProcessInstances: 512, oldestEpochMs: 1_798_372_800_000, nothingReadSinceEpochMs: null },
      });
  }
}

async function fulfillIncidentAction(
  route: Route,
  body: string,
  state: FixtureIncidentActionState,
  attempt: number,
): Promise<void> {
  const request = JSON.parse(body) as Readonly<{
    kind: "cancelIncidentProcess" | "releaseHeldStep" | "retryIncident";
  }>;
  const actionId = decodeURIComponent(
    new URL(route.request().url()).pathname.slice("/api/v1/incident-actions/".length),
  );
  if (request.kind === "cancelIncidentProcess") {
    return json(route, {
      state: "rejected",
      actionId,
      interaction: request,
      engineResult: { kind: "processClosed", status: "cancelled" },
    });
  }
  switch (state) {
    case FixtureIncidentActionState.Stable:
      return json(route, {
        state: "committed",
        actionId,
        interaction: request,
      });
    case FixtureIncidentActionState.Pending:
      await delay(500);
      return json(route, {
        state: "committed",
        actionId,
        interaction: request,
      });
    case FixtureIncidentActionState.RetryResponseLoss:
      switch (attempt) {
        case 1:
          return route.abort("connectionfailed");
        case 2:
          return json(route, {
            state: "indeterminate",
            actionId,
            interaction: request,
          }, 202);
        default:
          return json(route, {
            state: "committed",
            actionId,
            interaction: request,
          });
      }
    case FixtureIncidentActionState.OutcomeUnknown:
      return attempt === 1
        ? route.abort("connectionfailed")
        : json(route, { state: "outcomeUnknown", actionId, interaction: request });
  }
}

async function fulfillIncidentAudit(
  route: Route,
  state: FixtureIncidentAuditState,
  url: URL,
): Promise<void> {
  switch (state) {
    case FixtureIncidentAuditState.Loading:
      await delay(500);
      return json(route, auditPage(url));
    case FixtureIncidentAuditState.Error:
      return json(route, apiError("Incident audit is unavailable.", "internalFailure"), 500);
    case FixtureIncidentAuditState.Empty:
      return json(route, { events: [], nextCursor: null, ...wholeHistory });
    case FixtureIncidentAuditState.Normal:
      return json(route, auditPage(url));
  }
}

const wholeHistory = { marks: [], completeness: { comparison: "compared", damaged: 0, missing: 0, notCopied: 0 } };

function auditPage(url: URL) {
  const secondPage = url.searchParams.has("cursor");
  return {
    events: [auditEvent(secondPage ? "audit-event-000003" : "audit-event-000001", secondPage
      ? "committed"
      : "reserved")],
    nextCursor: secondPage ? null : "v1.cGFnZS0y",
    ...wholeHistory,
  };
}

function auditEvent(eventId: string, outcome: "committed" | "reserved") {
  return {
    eventId,
    actorId: operationsFixtureLabels.actor,
    recordedAt: outcome === "reserved"
      ? "2026-08-14T08:00:00.000Z"
      : "2026-08-14T08:00:01.000Z",
    hostingProcessInstanceId: operationsFixtureLabels.process,
    incidentId: primaryIncident.incident.id,
    actionId: "incident-action-retry-regulated-onboarding-000001",
    actionKind: "retryIncident",
    outcome,
  } as const;
}

function incidentFromDetailPath(path: string) {
  const candidates = [primaryIncident, secondaryIncident, calledIncident] as const;
  return candidates.find((candidate) => {
    const id = candidate.incident.id;
    return path === `/api/v1/incidents/${encodeURIComponent(id.effectId.processInstanceId)}/${encodeURIComponent(id.effectId.elementId)}/${id.effectId.activation}/generations/${id.generation}`;
  });
}

function incidentDiagramPresentation(of: typeof definition | typeof calledDefinition = definition) {
  const presentationBpmnXml = incidentDiagrammedBpmnXml(of.processId);
  return {
    schemaEpoch: 1,
    definition: of,
    sourceSha256: of.source.sha256,
    presentationSha256: createHash("sha256").update(presentationBpmnXml, "utf8").digest("hex"),
    provenance: {
      kind: "generated",
      generatorId: "bpmn-auto-layout",
      generatorVersion: "1.3.0",
      effectiveGeneratorSha256: presentationGeneratorSha256,
    },
    presentationBpmnXml,
  };
}

function incidentDiagrammedBpmnXml(drawnProcessId: string): string {
  return `<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:bpmndi="http://www.omg.org/spec/BPMN/20100524/DI" xmlns:dc="http://www.omg.org/spec/DD/20100524/DC" xmlns:di="http://www.omg.org/spec/DD/20100524/DI" id="Definitions_Incident_UI_Quality" targetNamespace="https://bpmn-lean.local/incident-ui-quality">
  <bpmn:process id="${drawnProcessId}" isExecutable="true">
    <bpmn:startEvent id="StartEvent_Incident"><bpmn:outgoing>Flow_Incident_1</bpmn:outgoing></bpmn:startEvent>
    <bpmn:serviceTask id="${operationsFixtureLabels.element}" name="Transmit validated onboarding"><bpmn:incoming>Flow_Incident_1</bpmn:incoming><bpmn:outgoing>Flow_Incident_2</bpmn:outgoing></bpmn:serviceTask>
    <bpmn:endEvent id="EndEvent_Incident"><bpmn:incoming>Flow_Incident_2</bpmn:incoming></bpmn:endEvent>
    <bpmn:sequenceFlow id="Flow_Incident_1" sourceRef="StartEvent_Incident" targetRef="${operationsFixtureLabels.element}"/>
    <bpmn:sequenceFlow id="Flow_Incident_2" sourceRef="${operationsFixtureLabels.element}" targetRef="EndEvent_Incident"/>
  </bpmn:process>
  <bpmndi:BPMNDiagram id="Diagram_Incident"><bpmndi:BPMNPlane id="Plane_Incident" bpmnElement="${drawnProcessId}">
    <bpmndi:BPMNShape id="StartEvent_Incident_di" bpmnElement="StartEvent_Incident"><dc:Bounds x="140" y="122" width="36" height="36"/></bpmndi:BPMNShape>
    <bpmndi:BPMNShape id="ServiceTask_Incident_di" bpmnElement="${operationsFixtureLabels.element}"><dc:Bounds x="240" y="100" width="180" height="80"/></bpmndi:BPMNShape>
    <bpmndi:BPMNShape id="EndEvent_Incident_di" bpmnElement="EndEvent_Incident"><dc:Bounds x="490" y="122" width="36" height="36"/></bpmndi:BPMNShape>
    <bpmndi:BPMNEdge id="Flow_Incident_1_di" bpmnElement="Flow_Incident_1"><di:waypoint x="176" y="140"/><di:waypoint x="240" y="140"/></bpmndi:BPMNEdge>
    <bpmndi:BPMNEdge id="Flow_Incident_2_di" bpmnElement="Flow_Incident_2"><di:waypoint x="420" y="140"/><di:waypoint x="490" y="140"/></bpmndi:BPMNEdge>
  </bpmndi:BPMNPlane></bpmndi:BPMNDiagram>
</bpmn:definitions>`;
}

function apiError(message: string, code = "notFound") {
  return { error: { code, message } };
}

async function json(route: Route, body: unknown, status = 200): Promise<void> {
  await route.fulfill({
    status,
    contentType: "application/json",
    body: JSON.stringify(body),
  });
}

async function delay(milliseconds: number): Promise<void> {
  await new Promise<void>((resolve) => setTimeout(resolve, milliseconds));
}
