import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readFile } from "node:fs/promises";
import test from "node:test";

import { projectHumanTaskCatalog } from "../dist/index.js";

const sourcePath = new URL(
  "../../../../scenarios/expense-exception-review/process.bpmn",
  import.meta.url,
);
const semanticProfile = "bpmn-2.0.2";

function sha256(value: string): string {
  return createHash("sha256").update(value, "utf8").digest("hex");
}

async function project(sourceXml: string) {
  return projectHumanTaskCatalog(sourceXml, {
    processId: "Process_ExpenseExceptionReview",
    semanticProfile,
    sourceSha256: sha256(sourceXml),
  });
}

test("projects the exact supported Rendering into a source-bound Human Task catalog", async () => {
  const sourceXml = await readFile(sourcePath, "utf8");

  const result = await project(sourceXml);

  assert.equal(result.kind, "catalog");
  if (result.kind !== "catalog") return;
  assert.equal(result.catalog.processId, "Process_ExpenseExceptionReview");
  assert.equal(result.catalog.semanticProfile, semanticProfile);
  assert.equal(result.catalog.sourceSha256, sha256(sourceXml));
  assert.deepEqual(result.catalog.tasks.map(({ elementId }) => elementId), [
    "ReviewException",
  ]);
  assert.equal(result.catalog.tasks[0]?.description, "Review the expense exception and choose a resolution.");
  assert.equal(result.catalog.tasks[0]?.worklistPriority, 80);
  assert.equal(result.provenance.kind, "exactBpmnSource");
});

test("takes a form's Integer bounds below zero and no priority below zero", async () => {
  const sourceXml = await readFile(sourcePath, "utf8");
  const signed = await project(sourceXml.replace('"minimum":0,', '"minimum":-10,'));

  assert.ok(signed.kind === "catalog");
  assert.ok(signed.catalog.tasks[0]?.form.fields.some((field) => field.kind === "integer" && field.minimum === -10));
  assert.equal((await project(sourceXml.replace('"worklistPriority":80', '"worklistPriority":-80'))).kind, "invalid");
});

test("rejects duplicate JSON keys without accepting JSON.parse last-write behavior", async () => {
  const sourceXml = await readFile(sourcePath, "utf8");
  const mutations = [
    sourceXml.replace(
      '"worklistPriority":80',
      '"worklistPriority":80,"worklistPriority":50',
    ),
    sourceXml.replace(
      '"worklistPriority":80',
      '"worklistPriority":80,"remoteForm":"https://example.invalid/form"',
    ),
  ];

  for (const mutation of mutations) {
    assert.equal((await project(mutation)).kind, "invalid");
  }
});

test("rejects project form child content and wrong Documentation shape", async () => {
  const sourceXml = await readFile(sourcePath, "utf8");
  const mutations = [
    sourceXml.replace(
      "</bpmnLean:structuredForm>",
      "<bpmnLean:child/></bpmnLean:structuredForm>",
    ),
    sourceXml.replace(
      "<bpmn:documentation>",
      '<bpmn:documentation textFormat="text/html">',
    ),
    sourceXml.replace(
      "</bpmn:documentation>",
      "<bpmn:text>child</bpmn:text></bpmn:documentation>",
    ),
  ];

  for (const mutation of mutations) {
    assert.equal((await project(mutation)).kind, "invalid");
  }
});

test("defaults priority to 50 and preserves structured User Tasks in source order", async () => {
  const sourceXml = await readFile(sourcePath, "utf8");
  const originalTask = sourceXml.match(/    <bpmn:userTask id="ReviewException"[\s\S]*?    <\/bpmn:userTask>/u)?.[0];
  assert.ok(originalTask);
  // BPMN identifiers are document-unique and each form key names its own Data Output, so the copy renames both.
  const secondTask = originalTask
    .replaceAll(/ id="([^"]+)"/gu, ' id="$1Second"')
    .replaceAll(/>([^<]+)<\/bpmn:(dataOutputRefs|sourceRef)>/gu, ">$1Second</bpmn:$2>")
    .replaceAll(/"(key|resolutionVariable)":"([^"]+)"/gu, '"$1":"$2Second"')
    .replace('"worklistPriority":80,', "");
  const mutation = sourceXml.replace(originalTask, `${originalTask}\n${secondTask}`);

  const result = await project(mutation);

  assert.equal(result.kind, "catalog");
  if (result.kind !== "catalog") return;
  assert.deepEqual(
    result.catalog.tasks.map(({ elementId, worklistPriority }) => ({ elementId, worklistPriority })),
    [
      { elementId: "ReviewException", worklistPriority: 80 },
      { elementId: "ReviewExceptionSecond", worklistPriority: 50 },
    ],
  );
});

test("fails closed on wrong source bindings and duplicate UserTask IDs", async () => {
  const sourceXml = await readFile(sourcePath, "utf8");
  const digest = sha256(sourceXml);
  const bindings = [
    { processId: "WrongProcess", semanticProfile, sourceSha256: digest },
    { processId: "Process_ExpenseExceptionReview", semanticProfile: "wrong-profile", sourceSha256: digest },
    { processId: "Process_ExpenseExceptionReview", semanticProfile, sourceSha256: "0".repeat(64) },
  ];
  for (const binding of bindings) {
    assert.equal((await projectHumanTaskCatalog(sourceXml, binding)).kind, "invalid");
  }

  const originalTask = sourceXml.match(/    <bpmn:userTask id="ReviewException"[\s\S]*?    <\/bpmn:userTask>/u)?.[0];
  assert.ok(originalTask);
  const duplicate = sourceXml.replace(originalTask, `${originalTask}\n${originalTask}`);
  assert.equal((await project(duplicate)).kind, "invalid");
});

test("does not accept misplaced forms, attributes, arbitrary descendants, or CIB formData", async () => {
  const sourceXml = await readFile(sourcePath, "utf8");
  const projectElement = sourceXml.match(/          <bpmnLean:structuredForm>[\s\S]*?<\/bpmnLean:structuredForm>/u)?.[0];
  assert.ok(projectElement);
  const mutations = [
    sourceXml.replace("<bpmnLean:structuredForm>", '<bpmnLean:structuredForm mode="remote">'),
    sourceXml.replace(
      "</bpmnLean:structuredForm>",
      "</bpmnLean:structuredForm><bpmnLean:unknown/>",
    ),
    sourceXml
      .replace(projectElement, "")
      .replace(
        "<bpmn:documentation>",
        `<bpmn:extensionElements>${projectElement.trim()}</bpmn:extensionElements>\n      <bpmn:documentation>`,
      ),
  ];
  for (const mutation of mutations) {
    assert.equal((await project(mutation)).kind, "invalid");
  }

  const cibOnly = sourceXml.replace(
    projectElement,
    '<c7:formData><c7:formField id="legacy" type="string"/></c7:formData>',
  );
  assert.equal((await project(cibOnly)).kind, "absent");
});

test("refuses a structured form whose User Task lacks the Data Outputs it submits", async () => {
  const sourceXml = await readFile(sourcePath, "utf8");
  const withoutOutputs = sourceXml
    .replace(/\s*<bpmn:ioSpecification[\s\S]*?<\/bpmn:ioSpecification>/u, "")
    .replaceAll(/\s*<bpmn:dataOutputAssociation[\s\S]*?<\/bpmn:dataOutputAssociation>/gu, "");

  assert.deepEqual(await project(withoutOutputs), { kind: "invalid", evidence: "outputContract" });
});

test("refuses a structured form whose submitted names differ from its OutputSet", async () => {
  const sourceXml = await readFile(sourcePath, "utf8");
  const renamedOutput = sourceXml
    .replace('<bpmn:dataOutput id="resolutionReason"/>', '<bpmn:dataOutput id="reason"/>')
    .replace("<bpmn:dataOutputRefs>resolutionReason</bpmn:dataOutputRefs>", "<bpmn:dataOutputRefs>reason</bpmn:dataOutputRefs>")
    .replace("<bpmn:sourceRef>resolutionReason</bpmn:sourceRef>", "<bpmn:sourceRef>reason</bpmn:sourceRef>");
  const extraOutput = sourceXml
    .replace('<bpmn:dataOutput id="resolution"/>', '<bpmn:dataOutput id="resolution"/>\n        <bpmn:dataOutput id="auditNote"/>')
    .replace(
      "<bpmn:dataOutputRefs>resolution</bpmn:dataOutputRefs>",
      "<bpmn:dataOutputRefs>resolution</bpmn:dataOutputRefs>\n          <bpmn:dataOutputRefs>auditNote</bpmn:dataOutputRefs>",
    );
  assert.notEqual(renamedOutput, sourceXml);
  assert.notEqual(extraOutput, sourceXml);

  for (const mutation of [renamedOutput, extraOutput]) {
    assert.deepEqual(await project(mutation), { kind: "invalid", evidence: "outputContract" });
  }
});

test("names a field that an action hides where no item is that field's alone", async () => {
  const sourceXml = await readFile(sourcePath, "utf8");
  const copy = (output: string, target: string) => sourceXml.replace("<bpmn:rendering ",
    `<bpmn:dataOutputAssociation id="Another"><bpmn:sourceRef>${output}</bpmn:sourceRef><bpmn:targetRef>${target}</bpmn:targetRef></bpmn:dataOutputAssociation>
      <bpmn:rendering `);
  const refused = (field: string) => ({ kind: "hiddenFieldWithoutItem", elementId: "ReviewException", field });

  assert.deepEqual(await project(copy("approvedAmount", "Property_CostCenter")), refused("approvedAmount"), "copied to two items");
  assert.deepEqual(await project(copy("costCenter", "Property_ApprovedAmount")), refused("approvedAmount"), "its item has a second writer");
  assert.equal((await project(copy("costCenter", "Property_RiskFlags"))).kind, "catalog",
    "no action hides these fields; that the first one is lost is told by the engine, which knows every output of the task");
  assert.equal((await project(copy("approvedAmount", "Property_CostCenter")
    .replace('"visibleForActions":["approve"]', '"visibleForActions":["approve","request-changes","abort"]'))).kind, "catalog", "every action shows it");
});

test("refuses a form on a repeated User Task, also where its two names are the repetition's item and collection", async () => {
  const sourceXml = await readFile(sourcePath, "utf8");
  const refused = { kind: "formOnRepeatedTask", elementId: "ReviewException" };
  const loop = (content: string) => `<bpmn:multiInstanceLoopCharacteristics isSequential="true">${content}</bpmn:multiInstanceLoopCharacteristics>`;
  const repeated = sourceXml.replace("    </bpmn:userTask>", `${loop("<bpmn:loopCardinality>2</bpmn:loopCardinality>")}</bpmn:userTask>`);
  assert.notEqual(repeated, sourceXml);
  assert.deepEqual(await project(repeated), refused);

  // The engine deploys this one, and every completion of the form is `undeclared-output`.
  const reason = sourceXml.match(/\{"key":"resolutionReason".*?\}(?=[,\]])/u)?.[0];
  assert.ok(reason);
  const itemAndCollection = repeated
    .replaceAll(/\s*<bpmn:dataOutput id="(?!resolution")[^"]+"\/>/gu, (output) => output.includes('"resolutionReason"') ? output : "")
    .replaceAll(/\s*<bpmn:dataOutputRefs>(?!resolution(?:Reason)?<)[^<]+<\/bpmn:dataOutputRefs>/gu, "")
    .replaceAll(/\s*<bpmn:dataOutputAssociation [^>]*>\s*<bpmn:sourceRef>(?!resolution(?:Reason)?<)[^]*?<\/bpmn:dataOutputAssociation>/gu, "")
    .replace(/"fields":\[.*?\],"actions"/su, `"fields":[${reason}],"actions"`)
    .replace(loop("<bpmn:loopCardinality>2</bpmn:loopCardinality>"), loop(`<bpmn:loopDataOutputRef>resolutionReason</bpmn:loopDataOutputRef><bpmn:outputDataItem id="Item"/>`))
    .replace("<bpmn:targetRef>Property_Resolution</bpmn:targetRef>", "<bpmn:targetRef>Item</bpmn:targetRef>");
  assert.deepEqual(await project(itemAndCollection), refused);
});

test("names the User Task and its process where a form stands in another process of the file", async () => {
  const sourceXml = await readFile(sourcePath, "utf8");
  const task = sourceXml.match(/    <bpmn:userTask id="ReviewException"[\s\S]*?    <\/bpmn:userTask>/u)?.[0];
  assert.ok(task);
  const copy = task
    .replaceAll(/ id="([^"]+)"/gu, ' id="$1Called"')
    .replaceAll(/>([^<]+)<\/bpmn:(dataOutputRefs|sourceRef)>/gu, ">$1Called</bpmn:$2>")
    .replaceAll(/<bpmn:(incoming|outgoing)>[^<]*<\/bpmn:\1>/gu, "");
  const withProcess = (content: string) =>
    sourceXml.replace("</bpmn:process>", `</bpmn:process>\n<bpmn:process id="CalledReview">${content}</bpmn:process>`);
  const expected = { kind: "formInOtherProcess", processId: "CalledReview", elementId: "ReviewExceptionCalled" };

  assert.deepEqual(await project(withProcess(copy)), expected);
  assert.deepEqual(await project(withProcess(`<bpmn:subProcess id="Inner">${copy}</bpmn:subProcess>`)), expected);
  assert.equal((await project(withProcess('<bpmn:userTask id="WithoutForm"/>'))).kind, "catalog");
});

test("finds no catalog in a source whose Conversation names its Message Flows (BPMN 2.0.2 messageFlowRef)", async () => {
  const sourceXml = await readFile(new URL("../../../../scenarios/message-key-correlation/process.bpmn", import.meta.url), "utf8");
  const result = await projectHumanTaskCatalog(sourceXml, {
    processId: "Process_SettlementCorrelation", semanticProfile, sourceSha256: sha256(sourceXml),
  });
  assert.equal(result.kind, "absent");
});
