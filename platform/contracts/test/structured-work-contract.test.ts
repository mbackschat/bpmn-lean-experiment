import assert from "node:assert/strict";
import test from "node:test";

import {
  decodePublicFormValue,
  decodePublicTaskDetail,
  decodeWorkApiErrorResponse,
  decodeWorkCompletionRequest,
  parseStrictJson,
} from "@bpmn-lean/platform-contracts";

const definition = {
  processId: "ExpenseReview",
  version: 2,
  source: {
    kind: "bpmnSource",
    id: "expense.bpmn",
    sha256: "a".repeat(64),
    byteLength: 400,
    declaredEncoding: null,
    decodedAs: "UTF-8",
  },
  semanticProfile: "bpmn-2.0.2",
  startCapabilities: { messageStarts: [], timerStarts: [] },
  sourceOverlay: null,
} as const;

const taskDefinition = {
  elementId: "ReviewExpense",
  description: "Review the exception.",
  worklistPriority: 80,
  form: {
    schemaVersion: "bpmn-lean-structured-form/v1",
    fields: [{
      key: "riskFlags",
      label: "Risk flags",
      helpText: null,
      defaultValue: null,
      visibleForActions: "all",
      requiredForActions: [],
      kind: "multipleChoice",
      options: [{ value: "high", label: "High" }, { value: "low", label: "Low" }],
      maxItems: 2,
    }],
    actions: [{
      id: "approve",
      label: "Approve",
      intent: "primary",
      resolutionValue: "approved",
    }, {
      id: "abort",
      label: "Abort",
      intent: "destructive",
      resolutionValue: "aborted",
    }],
    resolutionVariable: "resolution",
  },
} as const;

const workTask = {
  task: {
    id: { processInstanceId: "expense-1", elementId: "ReviewExpense", activation: 1 },
    name: "Review expense",
    state: "active",
    metadata: {
      assignment: { candidates: [{ kind: "group", id: "reviewers" }] },
    },
  },
  hostingInstance: { processInstanceId: "host-1", definition },
  claimGeneration: 1,
  claim: { actorId: "demo-user", generation: 1 },
  claimableByCurrentActor: false,
  catalogPresentation: { worklistPriority: 80 },
} as const;

test("decodes the structured request arm while preserving the exact legacy arm", () => {
  const legacy = {
    taskId: workTask.task.id,
    expectedClaimGeneration: 1,
    submittedValues: [{ key: "approved", value: { kind: "boolean", value: true } }],
  } as const;
  assert.deepEqual(decodeWorkCompletionRequest(legacy), legacy);
  assert.equal(
    JSON.stringify(decodeWorkCompletionRequest(legacy)),
    JSON.stringify(legacy),
  );

  const structured = {
    schemaVersion: "bpmn-lean-structured-work-completion/v1",
    taskId: workTask.task.id,
    expectedClaimGeneration: 1,
    resolutionActionId: "abort",
    fields: { riskFlags: ["low", "high"] },
  } as const;
  assert.deepEqual(decodeWorkCompletionRequest(structured), structured);
  assert.throws(
    () => decodeWorkCompletionRequest({ ...structured, privateLocator: "forbidden" }),
    /public fields/u,
  );
});

test("strict JSON rejects duplicate structured field keys before request decoding", () => {
  const bytes = new TextEncoder().encode(
    `{"schemaVersion":"bpmn-lean-structured-work-completion/v1","taskId":{"processInstanceId":"expense-1","elementId":"ReviewExpense","activation":1},"expectedClaimGeneration":1,"resolutionActionId":"approve","fields":{"riskFlags":["low"],"riskFlags":["high"]}}`,
  );
  assert.throws(() => decodeWorkCompletionRequest(parseStrictJson(bytes)), SyntaxError);
});

test("a completion request carries the versions of at most every field a form can have", () => {
  const request = {
    schemaVersion: "bpmn-lean-structured-work-completion/v1", taskId: { processInstanceId: "expense-1", elementId: "ReviewExpense", activation: 1 },
    expectedClaimGeneration: 1, resolutionActionId: "approve", fields: {},
  };
  const versions = (count: number) => Array<string>(count).fill("RBNvo1WzZ4oRRq0W9-hkng");
  for (const accepted of [request, { ...request, shownVersions: versions(32) }]) assert.deepEqual(decodeWorkCompletionRequest(accepted), accepted);
  for (const shownVersions of [versions(33), ["another"], null]) {
    assert.throws(() => decodeWorkCompletionRequest({ ...request, shownVersions }), TypeError);
  }
});

test("structured request decoding preserves __proto__ as an inert own field", () => {
  const bytes = new TextEncoder().encode(
    `{"schemaVersion":"bpmn-lean-structured-work-completion/v1","taskId":{"processInstanceId":"expense-1","elementId":"ReviewExpense","activation":1},"expectedClaimGeneration":1,"resolutionActionId":"approve","fields":{"__proto__":"declared value"}}`,
  );
  const decoded = decodeWorkCompletionRequest(parseStrictJson(bytes));
  assert.ok("fields" in decoded);
  assert.equal(Object.getPrototypeOf(decoded.fields), Object.prototype);
  assert.equal(Object.hasOwn(decoded.fields, "__proto__"), true);
  assert.deepEqual(Object.keys(decoded.fields), ["__proto__"]);
  assert.equal(decoded.fields.__proto__, "declared value");
});

test("decodes detached integer and string-list values with generic wire bounds", () => {
  const source = { kind: "stringList", value: ["high", "high"] };
  const decoded = decodePublicFormValue(source);
  source.value[0] = "changed";
  assert.deepEqual(decoded, { kind: "stringList", value: ["high", "high"] });
  assert.deepEqual(decodePublicFormValue({ kind: "integer", value: 0 }), {
    kind: "integer",
    value: 0,
  });
  assert.deepEqual(decodePublicFormValue({ kind: "integer", value: -Number.MAX_SAFE_INTEGER }), {
    kind: "integer",
    value: -Number.MAX_SAFE_INTEGER,
  });
  assert.throws(() => decodePublicFormValue({ kind: "integer", value: -Number.MAX_SAFE_INTEGER - 1 }), /safe integer/u);
  assert.throws(() => decodePublicFormValue({ kind: "integer", value: -0 }), /negative zero/u);
  assert.throws(
    () => decodePublicFormValue({ kind: "stringList", value: Array(33).fill("x") }),
    /at most 32/u,
  );
  assert.throws(() => decodePublicFormValue({ kind: "stringList", value: ["ä".repeat(4_097)] }), /at most 8192/u);
  assert.throws(
    () => decodePublicFormValue({ kind: "stringList", value: Array(2).fill("x".repeat(8_192)) }),
    /16384 canonical bytes/u,
  );
  assert.throws(() => decodePublicFormValue({ kind: "unsupported", value: "125" }), /exactly/u);
});

test("decodes exact source-bound structured detail and refuses identity drift", () => {
  const detail = {
    workTask,
    form: {
      schemaVersion: "bpmn-lean-structured-task-form/v1",
      catalogIdentity: {
        processId: definition.processId,
        version: definition.version,
        sourceSha256: definition.source.sha256,
        semanticProfile: definition.semanticProfile,
      },
      taskDefinition,
      fields: [{
        key: "riskFlags",
        currentValue: { kind: "stringList", value: ["high", "low"] },
        compatibility: "compatible",
      }],
      valueVersions: ["RBNvo1WzZ4oRRq0W9-hkng"],
    },
  } as const;
  assert.deepEqual(decodePublicTaskDetail(detail), detail);
  const { metadata: _, ...withoutGroup } = workTask.task;
  const ofNoGroup = { ...detail, workTask: { ...workTask, task: withoutGroup } };
  assert.deepEqual(decodePublicTaskDetail(ofNoGroup), ofNoGroup, "a form in the catalog needs no group");
  const twoForms = { ...detail, workTask: { ...workTask, task: { ...withoutGroup, metadata: { form: { fields: [{ key: "approved", type: "boolean" }] } } } } };
  assert.throws(() => decodePublicTaskDetail(twoForms), /a form of its own/u);
  assert.throws(() => decodePublicTaskDetail({
    ...detail,
    form: {
      ...detail.form,
      catalogIdentity: { ...detail.form.catalogIdentity, sourceSha256: "b".repeat(64) },
    },
  }), /exact catalog binding/u);
});

test("a called task's form is bound to the file that the engine names with the task, by its checksum", () => {
  const calledProcess = { processId: "Check", version: 3, sourceSha256: "c".repeat(64) };
  const called = { ...workTask, task: { ...workTask.task, id: { ...workTask.task.id, processInstanceId: "called-1" }, calledProcess } };
  const detail = {
    workTask: called,
    form: {
      schemaVersion: "bpmn-lean-structured-task-form/v1", catalogIdentity: { processId: "Check", version: 2, sourceSha256: "c".repeat(64), semanticProfile: "other" }, taskDefinition,
      fields: [{ key: "riskFlags", currentValue: { kind: "absent" }, compatibility: "compatible" }], valueVersions: ["RBNvo1WzZ4oRRq0W9-hkng"],
    },
  };
  assert.deepEqual(decodePublicTaskDetail(detail), detail);
  const ofTheCaller = { processId: definition.processId, version: definition.version, sourceSha256: definition.source.sha256, semanticProfile: definition.semanticProfile };
  assert.throws(() => decodePublicTaskDetail({ ...detail, form: { ...detail.form, catalogIdentity: ofTheCaller } }), /exact catalog binding/u);
  assert.throws(() => decodePublicTaskDetail({ ...detail, workTask: { ...called, task: { ...called.task, calledProcess: { ...calledProcess, deployment: 7 } } } }), /exactly/u);
  const unknown = { workTask: called, form: null, emptyCompletion: { kind: "calledVersionUnknown" } };
  assert.deepEqual(decodePublicTaskDetail(unknown), unknown);
});

test("an Integer outside its field's range is of the field's type, and only another type is incompatible", () => {
  const amount = {
    key: "amount", label: "Amount", helpText: null, defaultValue: null, visibleForActions: "all", requiredForActions: [],
    kind: "integer", minimum: 0, maximum: 100,
  } as const;
  const detail = (currentValue: object, compatibility: string) => ({
    workTask,
    form: {
      schemaVersion: "bpmn-lean-structured-task-form/v1",
      catalogIdentity: {
        processId: definition.processId, version: definition.version, sourceSha256: definition.source.sha256,
        semanticProfile: definition.semanticProfile,
      },
      taskDefinition: { ...taskDefinition, form: { ...taskDefinition.form, fields: [amount] } },
      fields: [{ key: "amount", currentValue, compatibility }],
      valueVersions: ["RBNvo1WzZ4oRRq0W9-hkng"],
    },
  });
  for (const value of [-3, 101]) {
    const outside = detail({ kind: "integer", value }, "compatible");
    assert.deepEqual(decodePublicTaskDetail(outside), outside);
    assert.throws(() => decodePublicTaskDetail(detail({ kind: "integer", value }, "incompatible")));
  }
  for (const other of [{ kind: "string", value: "-3" }, { kind: "unsupported" }]) {
    const incompatible = detail(other, "incompatible");
    assert.deepEqual(decodePublicTaskDetail(incompatible), incompatible);
    assert.throws(() => decodePublicTaskDetail(detail(other, "compatible")), /compatibility/u);
  }
});

test("decodes only the issue-first form validation error envelope", () => {
  const response = {
    error: {
      code: "formValidationFailed",
      message: "The structured Work form submission is invalid.",
      issues: [{
        code: "requiredFieldMissing",
        target: { kind: "field", key: "resolutionReason" },
      }],
    },
  } as const;
  assert.deepEqual(decodeWorkApiErrorResponse(response), response);
  assert.throws(() => decodeWorkApiErrorResponse({
    error: {
      ...response.error,
      issues: [{ ...response.error.issues[0], value: "secret" }],
    },
  }), /exactly its public fields/u);
  assert.throws(() => decodeWorkApiErrorResponse({
    error: {
      ...response.error,
      issues: [{ code: "computedPatchTooLarge", target: { kind: "field", key: "secret" }, excessCharacters: 1 }],
    },
  }), /does not match its issue code/u);
  const tooLarge = { code: "computedPatchTooLarge", target: { kind: "form" }, excessCharacters: 12 };
  const withIssue = (issue: unknown) => ({ error: { ...response.error, issues: [issue] } });
  assert.deepEqual(decodeWorkApiErrorResponse(withIssue(tooLarge)), withIssue(tooLarge));
  for (const issue of [{ code: tooLarge.code, target: tooLarge.target }, { ...tooLarge, excessCharacters: 0 }, { ...tooLarge, excessCharacters: "12" },
    { ...response.error.issues[0], excessCharacters: 12 }]) assert.throws(() => decodeWorkApiErrorResponse(withIssue(issue)), /excessCharacters|exactly its public fields/u);
});
