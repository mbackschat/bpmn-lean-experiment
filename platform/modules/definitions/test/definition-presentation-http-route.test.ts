import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { test } from "node:test";

import { BpmnAutoLayoutPresentationAdapter } from "@bpmn-lean/platform-bpmn-definition-projection";
import {
  DefinitionHttpRoutes,
  DefinitionPresentationService,
} from "@bpmn-lean/platform-definitions";
import type { InternalFailureReporter } from "@bpmn-lean/platform-contracts";
import type {
  DefinitionDeploymentService,
  DefinitionPresentationResolver,
  DefinitionRepository,
  DefinitionStartService,
} from "@bpmn-lean/platform-definitions";
import {
  recordingInternalFailures,
  unexpectedInternalFailure,
} from "@bpmn-lean/platform-contracts/testing";
import { DefinitionPresentationApiErrorCodes, decodePublicApiErrorResponse } from "@bpmn-lean/platform-contracts";
import { withTakenErrors } from "../../../contracts/test/support/taken-errors.ts";

const definition = {
  processId: "Process/Review",
  version: 7,
  source: {
    kind: "bpmnSource" as const,
    id: "review.bpmn",
    sha256: "a".repeat(64),
    byteLength: 42,
    declaredEncoding: null,
    decodedAs: "UTF-8" as const,
  },
  semanticProfile: "profile/review",
  startCapabilities: { messageStarts: [], timerStarts: [] },
  sourceOverlay: null,
};

test("returns one exact resolved definition presentation", async () => {
  const references: unknown[] = [];
  const presentation = {
    schemaEpoch: 1 as const,
    definition,
    sourceSha256: definition.source.sha256,
    presentationSha256: "b".repeat(64),
    provenance: { kind: "source" as const },
    presentationBpmnXml: "<bpmn:definitions />",
  };
  const routes = createRoutes({
    resolve: async (reference) => {
      references.push(reference);
      return presentation;
    },
  });

  const response = await routes.handle(new Request(
    "http://platform.test/api/v1/definitions/Process%2FReview/versions/7/presentation",
  ));

  assert.equal(response?.status, 200);
  assert.deepEqual(await response?.json(), presentation);
  assert.deepEqual(references, [{ processId: "Process/Review", version: 7 }]);
});

test("presentation route rejects query, wrong method, and missing version", async () => {
  const missing = createRoutes({ resolve: async () => null });
  const responses = await Promise.all([
    missing.handle(new Request(
      "http://platform.test/api/v1/definitions/Process/versions/1/presentation?extra=1",
    )),
    missing.handle(new Request(
      "http://platform.test/api/v1/definitions/Process/versions/1/presentation",
      { method: "POST" },
    )),
    missing.handle(new Request(
      "http://platform.test/api/v1/definitions/Process/versions/1/presentation",
    )),
  ]);
  assert.deepEqual(responses.map((response) => response?.status), [400, 405, 404]);
});

/** What the platform with its real adapter answers for the presentation of `P0`, whose file has `content`. */
async function presentationOf(content: string) {
  const bytes = new TextEncoder().encode(`<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:bpmndi="http://www.omg.org/spec/BPMN/20100524/DI" xmlns:dc="http://www.omg.org/spec/DD/20100524/DC" id="D" targetNamespace="t">${content}</bpmn:definitions>`);
  const sha256 = createHash("sha256").update(bytes).digest("hex");
  const stored = { ...definition, processId: "P0", source: { ...definition.source, sha256, byteLength: bytes.byteLength } };
  const unused = async (): Promise<never> => { throw new Error("nothing is stored for a file that cannot be drawn"); };
  const routes = createRoutes(new DefinitionPresentationService({
    definitions: { get: async () => stored } as unknown as DefinitionRepository,
    artifacts: { get: async () => bytes, put: unused },
    presentations: { get: async () => null, insertOrCompare: unused },
    adapter: new BpmnAutoLayoutPresentationAdapter(), maxSourceBytes: 10_000, generationDeadlineMs: 1_000,
  }));
  const response = await routes.handle(new Request("http://platform.test/api/v1/definitions/P0/versions/7/presentation"));
  return [response?.status, await response?.json()];
}

test("a file whose drawing leaves a part of the process out, or all of it, is told as that and is no failure for the operator", async () => {
  const steps = '<bpmn:startEvent id="S"/><bpmn:sequenceFlow id="F" sourceRef="S" targetRef="E"/><bpmn:endEvent id="E"/>';
  const shape = '<bpmndi:BPMNShape id="S_di" bpmnElement="S"><dc:Bounds x="1" y="1" width="36" height="36"/></bpmndi:BPMNShape>';
  const drawn = (plane: string, shapes: string) =>
    `<bpmn:process id="P0" isExecutable="true">${steps}</bpmn:process><bpmn:process id="Called" isExecutable="true"><bpmn:startEvent id="C"/></bpmn:process>
    <bpmndi:BPMNDiagram id="G"><bpmndi:BPMNPlane id="L" bpmnElement="${plane}">${shapes}</bpmndi:BPMNPlane></bpmndi:BPMNDiagram>`;
  for (const content of [drawn("P0", shape), drawn("P0", ""), drawn("Called", shape.replaceAll('"S', '"C'))]) {
    assert.deepEqual(await presentationOf(content), [404, { error: { code: "noDiagram",
      message: "The file of P0, version 7, contains a drawing that cannot be shown: it leaves out a part of this process or all of it, draws a part twice, or is not valid. That changes nothing in how the version runs. To see a diagram, complete the drawing in a BPMN editor and deploy the file as a new version." } }]);
  }
});

test("a file without a drawing that the platform cannot draw is told as that, for every such file, and is no failure for the operator", async () => {
  const processes = (...contents: string[]) => contents.map((content, index) =>
    `<bpmn:process id="P${String(index)}" isExecutable="true"><bpmn:startEvent id="S${String(index)}"/>${content}</bpmn:process>`).join("");
  const files = [
    [processes("", ""), "has more than one process"],
    [`${processes("")}<bpmn:collaboration id="C"><bpmn:participant id="Pool" processRef="P0"/></bpmn:collaboration>`, "has pools"],
    [processes('<bpmn:callActivity id="A" calledElement="Other"/>'), "has a call activity"],
    [processes('<bpmn:dataStoreReference id="A"/>'), "has a data store"],
    [processes('<bpmn:group id="A"/>'), "has a group"],
    [processes('<bpmn:subProcess id="B"><bpmn:textAnnotation id="A"/><bpmn:association id="L" sourceRef="S0" targetRef="A"/></bpmn:subProcess>'), "has a text annotation"],
    [processes('<bpmn:association id="A" sourceRef="S0" targetRef="P0"/>'), "has an association without two drawn ends"],
    [processes(`<bpmn:dataObjectReference id="D1"/><bpmn:dataObjectReference id="D2"/><bpmn:task id="T"><bpmn:dataInputAssociation id="A">
      <bpmn:sourceRef>D1</bpmn:sourceRef><bpmn:sourceRef>D2</bpmn:sourceRef></bpmn:dataInputAssociation></bpmn:task>`), "has a data association with several sources"],
  ] as const;
  for (const [content, why] of files) {
    assert.deepEqual(await presentationOf(content), [404, { error: { code: "noDiagram",
      message: `The file of P0, version 7, contains no drawing, and the platform cannot draw it because the file ${why}. That changes nothing in how the version runs. To see a diagram, draw the file in a BPMN editor and deploy it as a new version.` } }]);
  }
});

test("presentation failures return a generic response without private evidence", async () => {
  const failure = new Error("private generated sidecar corruption at /host/path");
  const recorded = recordingInternalFailures();
  const routes = createRoutes({
    resolve: async () => {
      throw failure;
    },
  }, recorded.reporter);

  const response = await routes.handle(new Request(
    "http://platform.test/api/v1/definitions/Process/versions/1/presentation",
  ));

  assert.equal(response?.status, 500);
  assert.doesNotMatch(await response!.text(), /sidecar|host\/path/u);
  assert.deepEqual(recorded.reports, [{
    route: "DefinitionHttpRoutes",
    method: "GET",
    path: "/api/v1/definitions/Process/versions/1/presentation",
    error: failure,
  }]);
});

function createRoutes(
  presentation: DefinitionPresentationResolver,
  reportInternalFailure: InternalFailureReporter = unexpectedInternalFailure,
): DefinitionHttpRoutes {
  return withTakenErrors(new DefinitionHttpRoutes(
    {} as DefinitionDeploymentService,
    {} as DefinitionStartService,
    { operator: () => ({ actorId: "olga" }), maxSourceBytes: 1024, reportInternalFailure },
    presentation,
  ), () => (body) => decodePublicApiErrorResponse(body, DefinitionPresentationApiErrorCodes));
}
