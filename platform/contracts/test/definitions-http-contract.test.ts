import assert from "node:assert/strict";
import test from "node:test";

import {
  DefinitionDeployApiErrorCodes,
  decodeDefinitionDeployResult,
  decodeDefinitionNoticesResponse,
  decodeDefinitionListResponse,
  decodeDefinitionVersionListResponse,
  decodePublicApiErrorResponse,
  definitionVersionSourcePath,
  definitionVersionStartPath,
  definitionVersionsPath,
  definitionsCollectionPath,
  DefinitionScheduleApiErrorCodes,
  DefinitionStartApiErrorCodes,
  MessageStartApiErrorCodes,
  PublicApiErrorCode,
} from "@bpmn-lean/platform-contracts";
import type {
  DeployedDefinitionVersion,
  ExactPublicSourceIdentity,
  PublicApiErrorCatalogCode,
} from "@bpmn-lean/platform-contracts";

const source = {
  kind: "bpmnSource",
  id: "customer-order.bpmn",
  sha256: "c".repeat(64),
  byteLength: 3072,
  declaredEncoding: "UTF-8",
  decodedAs: "UTF-8",
} as const satisfies ExactPublicSourceIdentity;

const legacyErrorCodes = [
  PublicApiErrorCode.InvalidRequest,
  PublicApiErrorCode.MethodNotAllowed,
  PublicApiErrorCode.UnsupportedMediaType,
  PublicApiErrorCode.PayloadTooLarge,
  PublicApiErrorCode.NotFound,
  PublicApiErrorCode.InternalFailure,
  PublicApiErrorCode.Conflict,
] as const;

const deployedDefinition = {
  processId: "order/process alpha",
  version: 2,
  source,
  semanticProfile: "cib-seven-2.2.0:sequential-user-task",
  startCapabilities: {
    messageStarts: [],
    timerStarts: [{ startEventId: "TimerStart_1", durationMs: 1000 }],
  },
  sourceOverlay: null,
} as const satisfies DeployedDefinitionVersion;

test("decodes an exact deployed-definition result", () => {
  const input = {
    status: "deployed",
    definition: deployedDefinition,
    notices: [],
    historyDays: { kind: "none" },
    timerStart: null,
  };

  assert.deepEqual(decodeDefinitionDeployResult(input), input);
});

test("a deployment tells the callers of an older version only where there are any, or that they could not be counted", () => {
  const deployed = { status: "deployed", definition: deployedDefinition, notices: [], historyDays: { kind: "none" }, timerStart: null };
  for (const told of [{}, { callersBehind: 3 }, { callersBehind: null }]) {
    assert.deepEqual(decodeDefinitionDeployResult({ ...deployed, ...told }), { ...deployed, ...told });
  }
  for (const callersBehind of [0, 1.5, "3", undefined]) assert.throws(() => decodeDefinitionDeployResult({ ...deployed, callersBehind }), /callersBehind/u);
});

test("the days of history are a number, none or not understood in a deployment's answer, and of a stored version perhaps not read", () => {
  const deployed = { status: "deployed", definition: deployedDefinition, notices: [], timerStart: null };
  const stored = { processId: "P", version: 1, notices: null };
  for (const historyDays of [{ kind: "days", days: 0 }, { kind: "days", days: 2_147_483_647 }, { kind: "none" }, { kind: "notUnderstood", text: "" }]) {
    assert.deepEqual(decodeDefinitionDeployResult({ ...deployed, historyDays }), { ...deployed, historyDays });
    assert.deepEqual(decodeDefinitionNoticesResponse({ ...stored, historyDays }), { ...stored, historyDays });
  }
  assert.deepEqual(decodeDefinitionNoticesResponse({ ...stored, historyDays: { kind: "notRead" } }), { ...stored, historyDays: { kind: "notRead" } });
  assert.throws(() => decodeDefinitionDeployResult({ ...deployed, historyDays: { kind: "notRead" } }), /historyDays\.kind is unknown/u, "the engine has just read the file");
  for (const historyDays of [{ kind: "days" }, { kind: "days", days: -1 }, { kind: "days", days: 1.5 }, { kind: "none", days: 3 }, { kind: "notUnderstood" }, { kind: "never" }, null]) {
    assert.throws(() => decodeDefinitionNoticesResponse({ ...stored, historyDays }), /historyDays/u, JSON.stringify(historyDays));
  }
  for (const decode of [() => decodeDefinitionDeployResult(deployed), () => decodeDefinitionNoticesResponse(stored)]) assert.throws(decode, /exactly its public fields/u);
});

const notice = { code: "reader.dataArrowIgnored", element: "Task_1", detail: "DataObjectReference_1" };

test("decodes a deployment's notices in order, without interpreting their codes", () => {
  const input = {
    status: "deployed",
    definition: deployedDefinition,
    notices: [notice, { code: "reader.futureNotice", element: "Task_2", detail: "Flow_9" }],
    historyDays: { kind: "none" },
    timerStart: null,
  };

  assert.deepEqual(decodeDefinitionDeployResult(input), input);
});

test("refuses a deployed result whose notice list is missing, open or incomplete", () => {
  const deployed = { status: "deployed", definition: deployedDefinition, historyDays: { kind: "none" }, timerStart: null };
  assert.throws(() => decodeDefinitionDeployResult(deployed), /deployment result must contain exactly its public fields/u);
  assert.throws(() => decodeDefinitionDeployResult({ ...deployed, notices: notice }), /notices must be an array/u);
  assert.throws(
    () => decodeDefinitionDeployResult({ ...deployed, notices: [{ ...notice, severity: "info" }] }),
    /notices\[0\] must contain exactly its public fields/u,
  );
  assert.throws(
    () => decodeDefinitionDeployResult({ ...deployed, notices: [notice, { code: notice.code, element: "Task_1" }] }),
    /notices\[1\] must contain exactly its public fields/u,
  );
  for (const field of ["code", "element", "detail"]) {
    assert.throws(
      () => decodeDefinitionDeployResult({ ...deployed, notices: [{ ...notice, [field]: "" }] }),
      new RegExp(`notices\\[0\\]\\.${field} must not be empty`, "u"),
    );
  }
});

test("rejects a naive-cast deployed result with private engine state and a string version", () => {
  const unsafeWireValue = {
    status: "deployed",
    notices: [],
    historyDays: { kind: "none" },
    timerStart: null,
    definition: {
      ...deployedDefinition,
      version: "2",
      semanticProcess: { nodes: [] },
    },
  };

  assert.throws(
    () => decodeDefinitionDeployResult(unsafeWireValue),
    /definition must contain exactly its public fields/u,
  );
});

test("rejects a malformed digest nested inside a deployed definition", () => {
  assert.throws(
    () => decodeDefinitionDeployResult({
      status: "deployed",
      notices: [],
      historyDays: { kind: "none" },
      timerStart: null,
      definition: {
        ...deployedDefinition,
        source: { ...source, sha256: "ABC123" },
      },
    }),
    /source\.sha256 must be a lowercase SHA-256 digest/u,
  );
});

test("decodes rejection diagnostics naming a BPMN element id or none, without interpreting engine codes", () => {
  const input = {
    status: "rejected",
    source,
    semanticProfile: "cib-seven-2.2.0:sequential-user-task",
    diagnostics: [{
      code: "futureEngineDiagnostic",
      evidence: "ScriptTask_1 requires a future capability.",
      element: "ScriptTask_1",
    }, {
      code: "parserFailure",
      evidence: "Malformed XML.",
      element: null,
    }],
  };

  assert.deepEqual(decodeDefinitionDeployResult(input), input);
});

test("refuses a diagnostic element that is not a nonempty element id", () => {
  const diagnostic = { code: "futureEngineDiagnostic", evidence: "Unsupported.", element: "ScriptTask_1" };
  const retiredLocation = {
    id: "ScriptTask_1",
    type: "bpmn:ScriptTask",
    containmentPath: "definitions/rootElements[0]/flowElements[3]",
    subject: null,
    requiredCapability: "executeElementType",
  };
  for (const element of [retiredLocation, "", 7, undefined, ["ScriptTask_1"]]) {
    assert.throws(
      () => decodeDefinitionDeployResult({
        status: "rejected",
        source,
        semanticProfile: "profile",
        diagnostics: [{ ...diagnostic, element }],
      }),
      /diagnostics\[0\]\.element must be a string|must not be empty/u,
      JSON.stringify(element),
    );
  }
});

test("requires every rejection diagnostic to state its nullable element field", () => {
  assert.throws(
    () => decodeDefinitionDeployResult({
      status: "rejected",
      source,
      semanticProfile: "profile",
      diagnostics: [{ code: "parserFailure", evidence: "Malformed XML." }],
    }),
    /diagnostic must contain exactly its public fields/u,
  );
});

test("decodes closed definition and per-process version lists", () => {
  const definitions = { definitions: [deployedDefinition] };
  const versions = {
    processId: deployedDefinition.processId,
    versions: [deployedDefinition],
  };

  assert.deepEqual(decodeDefinitionListResponse(definitions), definitions);
  assert.deepEqual(decodeDefinitionVersionListResponse(versions), versions);
  assert.throws(
    () => decodeDefinitionListResponse({ ...definitions, cursor: "private" }),
    /definition list must contain exactly its public fields/u,
  );
  assert.throws(
    () => decodeDefinitionVersionListResponse({
      processId: "another-process",
      versions: [deployedDefinition],
    }),
    /versions\[0\]\.processId must equal processId/u,
  );
});

test("constructs versioned public definition routes and encodes process identifiers", () => {
  assert.equal(definitionsCollectionPath(), "/api/v1/definitions");
  assert.equal(
    definitionVersionsPath("order/process alpha"),
    "/api/v1/definitions/order%2Fprocess%20alpha/versions",
  );
  assert.equal(
    definitionVersionSourcePath("order/process alpha", 2),
    "/api/v1/definitions/order%2Fprocess%20alpha/versions/2/source",
  );
  assert.equal(
    definitionVersionStartPath("order/process alpha", 2, "start/one"),
    "/api/v1/definitions/order%2Fprocess%20alpha/versions/2/starts/start%2Fone",
  );
});

test("rejects empty process identifiers and unsafe definition versions", () => {
  assert.throws(() => definitionVersionsPath(""), /processId must not be empty/u);
  assert.throws(
    () => definitionVersionsPath("\uD800"),
    /processId must contain well-formed Unicode/u,
  );
  assert.throws(() => definitionVersionSourcePath("process", 0), /positive safe integer/u);
  assert.throws(() => definitionVersionStartPath("process", 1.5, "start"), /positive safe integer/u);
  assert.throws(() => definitionVersionStartPath("process", 1, ""), /startId must not be empty/u);
  assert.throws(() => definitionVersionStartPath("process", 1, "\ud800"), /startId must contain well-formed Unicode/u);
  assert.throws(
    () => definitionVersionStartPath("process", Number.MAX_SAFE_INTEGER + 1, "start"),
    /positive safe integer/u,
  );
});

test("preserves legacy public API error order and appends route-specific codes", () => {
  assert.equal(PublicApiErrorCode.MethodNotAllowed, "methodNotAllowed");
  assert.deepEqual(Object.values(PublicApiErrorCode), [
    "invalidRequest",
    "methodNotAllowed",
    "unsupportedMediaType",
    "payloadTooLarge",
    "notFound",
    "internalFailure",
    "conflict",
    "forbidden",
    "formValidationFailed",
    "formValueIncompatible",
    "workSnapshotUnavailable",
    "incidentSnapshotUnavailable",
    "executionPublicationUnavailable",
    "flowNodeMetricsUnavailable",
    "operatorAuditUnavailable",
    "correlationUnavailable",
    "startFailing",
    "versionNotRestorable",
    "engineVersionsUnavailable",
    "engineDeploymentsFull",
    "versionPending",
    "engineUnanswered",
    "startUndecided",
    "operatorNeeded",
    "completionUnderway",
    "cancelUnderway",
    "scheduleIdTaken",
    "scheduleNotInForce",
    "noDiagram",
    "deletionNotAvailable",
    "instanceDeleted",
    "notSignedIn",
    "personChanged",
    "personNotNamed",
  ]);
});

test("decodes every code in one exact route-owned public API error set", () => {
  for (const code of legacyErrorCodes) {
    const input = { error: { code, message: `${code} response` } };
    assert.deepEqual(decodePublicApiErrorResponse(input, legacyErrorCodes), input);
  }
});

test("legacy Definition, Schedule, and Search sets reject every later route code", () => {
  const legacyRoutes = ["Definition", "Schedule", "Search"];
  const laterRouteCodes = [
    PublicApiErrorCode.Forbidden,
    PublicApiErrorCode.FormValidationFailed,
    PublicApiErrorCode.FormValueIncompatible,
    PublicApiErrorCode.WorkSnapshotUnavailable,
    PublicApiErrorCode.IncidentSnapshotUnavailable,
    PublicApiErrorCode.ExecutionPublicationUnavailable,
    PublicApiErrorCode.FlowNodeMetricsUnavailable,
    PublicApiErrorCode.OperatorAuditUnavailable,
    PublicApiErrorCode.CorrelationUnavailable,
    PublicApiErrorCode.VersionNotRestorable,
    PublicApiErrorCode.EngineVersionsUnavailable,
    PublicApiErrorCode.EngineDeploymentsFull,
    PublicApiErrorCode.VersionPending,
    PublicApiErrorCode.StartFailing,
    PublicApiErrorCode.StartUndecided,
    PublicApiErrorCode.OperatorNeeded,
    PublicApiErrorCode.CompletionUnderway,
    PublicApiErrorCode.CancelUnderway,
    PublicApiErrorCode.ScheduleIdTaken,
    PublicApiErrorCode.ScheduleNotInForce,
    PublicApiErrorCode.NoDiagram,
    PublicApiErrorCode.InstanceDeleted,
  ];
  for (const route of legacyRoutes) {
    for (const code of laterRouteCodes) {
      assert.throws(
        () => decodePublicApiErrorResponse(
          { error: { code, message: `${route} must reject this code` } },
          legacyErrorCodes,
        ),
        /not allowed by this route/u,
      );
    }
  }
});

test("a pending version is named beside the message, and in the list of versions", () => {
  const error = { code: PublicApiErrorCode.VersionPending, message: "Version 2 of `Order` is saved." };
  const decode = (value: unknown) => decodePublicApiErrorResponse({ error: value }, DefinitionDeployApiErrorCodes);
  const named = { ...error, definition: { processId: "Order", version: 2 } };
  assert.deepEqual(decode(named), { error: named });
  for (const wrong of [error, { ...named, definition: { processId: "Order", version: 0 } }, { ...named, definition: { ...named.definition, deployment: 7 } }, { ...named, code: PublicApiErrorCode.Conflict }]) {
    assert.throws(() => decode(wrong), TypeError);
  }
  const versions = decodeDefinitionVersionListResponse({ processId: "Order", versions: [] });
  assert.equal("pending" in versions, false);
  for (const pending of [[], [3]]) assert.throws(() => decodeDefinitionVersionListResponse({ processId: "Order", versions: [], pending }), TypeError);
});

test("a start tells besides that its outcome is open, that the engine keeps failing at it, that it waits for an operator, or that its instance was deleted, and a planned date tells the last", () => {
  const { StartFailing, StartUndecided, OperatorNeeded, InstanceDeleted } = PublicApiErrorCode;
  assert.deepEqual(DefinitionStartApiErrorCodes, [...legacyErrorCodes, StartFailing, StartUndecided, OperatorNeeded, InstanceDeleted]);
  assert.deepEqual(MessageStartApiErrorCodes, [...legacyErrorCodes, StartUndecided, OperatorNeeded, InstanceDeleted]);
  assert.deepEqual(DefinitionScheduleApiErrorCodes, [...legacyErrorCodes, PublicApiErrorCode.Forbidden, OperatorNeeded, PublicApiErrorCode.ScheduleIdTaken, PublicApiErrorCode.ScheduleNotInForce,
    PublicApiErrorCode.EngineUnanswered, StartUndecided]);
  for (const code of [StartFailing, StartUndecided, OperatorNeeded, InstanceDeleted]) {
    const answer = { error: { code, message: "The outcome is open." } };
    assert.deepEqual(decodePublicApiErrorResponse(answer, DefinitionStartApiErrorCodes), answer);
  }
});

test("a deployment and a planned date can be refused to a person, and a start never is", () => {
  const answer = { error: { code: PublicApiErrorCode.Forbidden, message: "Only members can." } };
  for (const codes of [DefinitionDeployApiErrorCodes, DefinitionScheduleApiErrorCodes]) assert.deepEqual(decodePublicApiErrorResponse<PublicApiErrorCatalogCode>(answer, codes), answer);
  for (const codes of [DefinitionStartApiErrorCodes, MessageStartApiErrorCodes]) {
    assert.throws(() => decodePublicApiErrorResponse<PublicApiErrorCatalogCode>(answer, codes), /not allowed by this route/u);
  }
});

test("rejects unknown, empty, and private API error fields", () => {
  assert.throws(
    () => decodePublicApiErrorResponse(
      { error: { code: "privateError", message: "not public" } },
      legacyErrorCodes,
    ),
    /not allowed by this route/u,
  );
  assert.throws(
    () => decodePublicApiErrorResponse(
      { error: { code: PublicApiErrorCode.InvalidRequest, message: "" } },
      legacyErrorCodes,
    ),
    /message must not be empty/u,
  );
  assert.throws(
    () => decodePublicApiErrorResponse(
      {
        error: {
          code: PublicApiErrorCode.InternalFailure,
          message: "generic",
          privateStack: "must not cross",
        },
      },
      legacyErrorCodes,
    ),
    /API error must contain exactly its public fields/u,
  );
});
