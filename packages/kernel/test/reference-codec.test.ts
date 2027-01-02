/**
 * The wire forms of references between definitions and of Signal addresses: a program carrying a QName on a Call and on
 * a Signal, a namespaced and deployed identity and definition, a `variables="all"` copy entry, every profile option at its
 * non-default value, a retained extension attribute and a literal Double and Date (the largest bit pattern, a negative
 * epoch) encodes back to the JSON it decoded from; a stimulus addresses a Signal by exactly one of `name` and
 * `signalRef`.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { decodeProgram, encodeProgram, fixture, stimulusFromJson } from "./lean-paired.ts";

import {
  activity, append, base, callWork, catchEvent, definitionRef, end, literalValue, mapping, qName, start, text, withOptions, wired,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";

const namespace = "urn:example:called";

const signalTrigger: Json = { signal: { payload: { signalRef: qName("Sig", namespace), name: text("S") } } };
const signalThrow: Json = {
  signal: {
    payload: {
      signalRef: qName("Sig", namespace), name: null, payload: [{ allVariables: { scopeLocal: false } }], businessKey: null,
      asynchronous: false,
    },
  },
};

/**
 * Every profile option, each away from the base program's value, so a codec that drops or defaults one fails the
 * round trip.
 */
const everyOption: Json = {
  relations: ["CIB-EXT-0063"], evaluator: "juel", submission: "installsVariables", scopeChainSubmissionBytes: 4096,
  bounds: {
    containerLevels: 5, containerMembers: 33, valueNodes: 257, canonicalBytes: 16385, textBytes: 1025, keyBytes: 1025,
    instanceIdentityBytes: 1025, scriptAnswers: 65, listenerAnswers: 65, scriptOperations: 65, closureSteps: 100001, closureWork: 10000001,
  },
  undeclaredWrite: "atInstanceRoot", errorPathOutputs: "mapped", raisedCallOutputs: "atCalledRoot",
  technicalFailure: "incident", incidentProcessCancellation: true, continuationFailure: "incident",
  conditionOrder: "beforeOutputs", messageCorrelation: "apiCriteria", deliveryVariables: "installs",
  multiInstanceFinalBody: "modeSpecific", multiInstanceOutputs: "none", compensationOrder: "allAtOnce",
  compensationHandlerFailure: { selected: { code: "E1" } }, implicitCompensation: "everySubProcess",
  errorExitCompensation: "compensatesContained", multiInstanceCompensation: "perInstance",
  cancelledInstanceCompensation: "compensable",
  transactionMethods: "compatibilityAsCompensate", compensationReferenceScope: "eventSubProcessParent",
  abnormalScopeEnd: "completesNormally",
  interruptedScopeEnd: "completed", unhandledError: "endsThrowingPath", rootOutputsRerun: "rollsBack",
  errorCatchVariables: "eventScope",
  callBindingTime: "invocation", timerZone: "Europe/Berlin", multiInstanceBinding: "loopReferences",
  localValues: "activityLocals", outputContext: "activityScope", multiInstanceCounters: "cibLocals",
  multiInstanceInputFailure: "rollback", multiInstanceCount: "javaInt", multiInstanceCollection: "sequentialReread",
  businessRuleTask: "decisionTable", scriptTask: "javascript", configuredTask: "refused",
  inclusiveJoinReach: "outgoingOnly", branchSchedule: "declarationDepthFirst", conditionalRetrigger: "eachWrite",
  overtakenFiring: "refused",
  malformedTimer: "rollsBackArming", messageNames: "addresses", scopeStart: "required", signalNames: "addresses",
  signalPayload: "variables", signalDelivery: "occurrenceTargeted", conditionalStart: "submittedContext",
  calledElementResolution: "cibKey", messageThrowForms: "cibForms", deploymentErrors: "cibDeployment",
  handlerEscalation: "reentersHandler", taskDescription: "published", soleConditionalOutflow: "evaluated",
  eventOutflow: "endsPath", levelEnd: "implicit", linkCatchInflow: "passesOn", gatewayFlows: "passThrough",
  implementationKeys: "opaque", calledBusinessKey: "evaluated", startForm: "initialMetadata",
  initiator: "installsActor", structuredParameters: "built", taskOperations: "taskService", defaultRetryCycle: "R3/PT5M", defaultJobRetries: 5,
  inertExtensions: [
    { name: qName("historyTimeToLive", "http://camunda.org/schema/1.0/bpmn"), form: "attribute", readOn: ["bpmn:ServiceTask"] },
  ],
};

/** The base program with every new field away from its default. */
function referencing(): Json {
  const program = withOptions(base(), everyOption);
  const called = append(program, start("CS"), catchEvent("CC", signalTrigger), end("CE", signalThrow),
    activity("CT", callWork({ calledQName: qName("Called", namespace) }), { incoming: [], outgoing: [], inputs: [
      mapping("x", literalValue({ kind: "list", value: [{ kind: "double", bits: "9221120237041090560" }, { kind: "date", epochMs: "-1" }] })),
    ] }));
  return wired({
    ...called,
    identity: { ...(called.identity as Json), namespace: "urn:example:root", deployment: 3 },
    retainedExtensions: [{
      name: qName("historyTimeToLive", "http://camunda.org/schema/1.0/bpmn"), elementType: "bpmn:Process", element: "P", form: "attribute",
    }],
    processes: [{
      definition: definitionRef("Called", { namespace, deployment: 2 }), children: ["CS", "CC", "CE", "CT"], variables: [],
      executable: true,
      declarations: [],
      priorities: { job: null, task: null }, listeners: [],
    }],
  });
}

test("a program's QNames, namespaces, deploy ordinals, copy entries and new options encode back unchanged", () => {
  const program = referencing();
  const decoded = decodeProgram(program);
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  assert.deepEqual(encodeProgram(decoded.value), program);
});

test("the round trip sets every profile option the base program carries away from its value there", () => {
  // The strict codec requires every option, so the base program's options are the codec's whole option set.
  const baseOptions = base().options as Json;
  assert.deepEqual(Object.keys(everyOption).sort(), Object.keys(baseOptions).sort());
  for (const [name, value] of Object.entries(everyOption)) assert.notDeepEqual(value, baseOptions[name], name);
});

test("a definition's namespace and deploy ordinal are required members", () => {
  const program = referencing();
  const processes = program.processes as Json[];
  const { deployment: _, ...withoutDeployment } = (processes[0] as Json).definition as Json;
  const decoded = decodeProgram({ ...program, processes: [{ ...processes[0], definition: withoutDeployment }] });
  assert.ok(!decoded.ok);
  assert.match(decoded.refusal, /^codec\.missingField: .*definition\.deployment$/);
});

const startSignal = (address: Json): Json =>
  ({ kind: "start", commandId: "s", instanceId: "I", variables: [], trigger: { kind: "signal", variables: [], ...address } });
const deliverSignal = (address: Json, extra: Json = {}): Json => ({
  kind: "deliver", commandId: "d", occurrence: { processInstanceId: "I", elementId: "C", activation: 1 },
  trigger: { kind: "signal", ...address }, ...extra,
});

/** The Signal address codec's round trip (the `signalAddress` kernel fixture), which a start and a delivery decode with. */
const roundTrip = (address: Json): unknown => fixture("signalAddress", [], { address });

test("a Signal start addresses its Signal by name or by signalRef, with or without a namespace", () => {
  for (const address of [{ name: "S" }, { signalRef: { id: "Sig" } }, { signalRef: { namespace, id: "Sig" } }]) {
    const decoded = stimulusFromJson(startSignal(address));
    assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
    assert.deepEqual(roundTrip(address), address);
  }
});

test("a Signal delivery carries its address and optional variables", () => {
  const decoded = stimulusFromJson(deliverSignal({ signalRef: { namespace, id: "Sig" } }, { variables: [{ name: "x", value: { kind: "string", value: "y" } }] }));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  const input = decoded.value[1];
  assert.ok(input.tag === "deliver" && input.payload.trigger.tag === "signal");
  assert.deepEqual(roundTrip({ signalRef: { namespace, id: "Sig" } }), { signalRef: { namespace, id: "Sig" } });
  assert.equal(input.payload.variables.length, 1);
});

test("a Signal address with both or neither of name and signalRef is refused", () => {
  const refusal = (json: Json): string => {
    const decoded = stimulusFromJson(json);
    assert.ok(!decoded.ok);
    return decoded.refusal.split(":")[0] ?? decoded.refusal;
  };
  const both = { name: "S", signalRef: { id: "Sig" } };
  assert.equal(refusal(startSignal(both)), "codec.malformed");
  assert.equal(refusal(deliverSignal(both)), "codec.malformed");
  assert.equal(refusal(startSignal({})), "codec.missingField");
  assert.equal(refusal(deliverSignal({})), "codec.missingField");
  assert.equal(refusal(startSignal({ signalRef: { id: "Sig", local: "x" } })), "codec.unknownField");
});
