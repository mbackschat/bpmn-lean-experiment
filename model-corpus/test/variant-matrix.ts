/**
 * The variant matrix (A1, AD7): every event definition in every event position BPMN 2.0.2 Tables 10.84 to 10.90 name,
 * the flow shapes BPMN constrains around them, and the forms BPMN allows that CIB refuses deploying, each written as a
 * minimal model and read and admitted under every shipped profile. A variant records whether the tables allow it and, per profile, the catalog capabilities its admitted
 * program claims (`programCapabilities`) or the code that refuses it. `variant-matrix.test.ts` holds the committed
 * `model-corpus/variant-matrix.json` to this generator's output, so a variant whose outcome changes shows in review, and
 * checks that a form BPMN forbids is admitted exactly where a profile selects the register relation the variant names
 * (`verdictFindings`), that every admitted variant is classified and that every refusal is a vocabulary code.
 *
 * Run it after `./scripts/pnpm.sh run build:differential` as `node model-corpus/test/variant-matrix.ts --write`.
 *
 * Rule 2 declaration: scope is exactly `model-corpus/variant-matrix.json`, never any other file; the effect is at most
 * that file rewritten, none when generation fails, and the file left untouched when it is already current.
 */
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import { readFile, writeFile } from "node:fs/promises";
import path from "node:path";
import { fileURLToPath } from "node:url";

import { programCapabilities } from "../../packages/differential/test/kernel-capabilities.ts";
import { kernelAdmittedProgram, readCaseSource } from "../../packages/differential/test/kernel-program.ts";

export const variantMatrixPath = fileURLToPath(new URL("../variant-matrix.json", import.meta.url));

/** The shipped profiles, each reading the same structural variant. */
export const matrixProfiles = ["bpmn-2.0.2", "cibseven-2.2.0", "cibseven-2.2.0-scope-chain"] as const;
type ProfileId = typeof matrixProfiles[number];

/** Whether BPMN 2.0.2 allows the form: the event tables and the MUST clauses the variant cites. */
export type Bpmn = "allowed" | "forbidden";

export type Outcome =
  | Readonly<{ admitted: readonly string[] }>
  | Readonly<{ refused: string }>
  | Readonly<{ unclassified: string }>;

/**
 * One variant's verdicts. `admittedBy` names the register relation under which a profile admits a form BPMN forbids
 * (a CIB extension the profile selects); a forbidden form without it is refused under every profile.
 */
export type MatrixEntry = Readonly<{ id: string; bpmn: Bpmn; admittedBy?: string; outcomes: Readonly<Record<ProfileId, Outcome>> }>;

/** The expression flavor a profile reads: the standards profile's Simple Boolean language, or CIB's JUEL. */
type Flavor = Readonly<{ standard: boolean }>;

/**
 * `body` is the content of the process `Process_Variant`; `roots`, written before it, are further root elements and
 * `after`, written after it, the Definitions' diagrams.
 */
type Variant = Readonly<{
  id: string;
  bpmn: Bpmn;
  admittedBy?: string;
  body: (flavor: Flavor) => string;
  roots?: string;
  after?: string;
}>;

const definitions = [
  "none", "message", "timer", "error", "escalation", "cancel", "compensation", "conditional", "link", "signal", "terminate",
  "multiple", "parallelMultiple",
] as const;
type Definition = typeof definitions[number];

const positions = [
  "processStart", "subProcessStart", "eventSubProcessStart", "eventSubProcessStartNonInterrupting", "intermediateCatch",
  "intermediateThrow", "boundary", "boundaryNonInterrupting", "end",
] as const;
type Position = typeof positions[number];

/**
 * The definitions each position allows: Table 10.84 (process start), 10.85 (Sub-Process start), 10.86 (Event
 * Sub-Process start; an Error start always interrupts), 10.89 (intermediate, catch and throw), 10.90 with Table 10.92
 * (boundary; Error and Cancel only interrupt, Compensation takes no `cancelActivity`), 10.88 (end).
 */
const allowed: Readonly<Record<Position, readonly Definition[]>> = {
  processStart: ["none", "message", "timer", "conditional", "signal", "multiple", "parallelMultiple"],
  subProcessStart: ["none"],
  eventSubProcessStart: ["message", "timer", "escalation", "error", "compensation", "conditional", "signal", "multiple", "parallelMultiple"],
  eventSubProcessStartNonInterrupting: ["message", "timer", "escalation", "compensation", "conditional", "signal", "multiple", "parallelMultiple"],
  intermediateCatch: ["message", "timer", "conditional", "link", "signal", "multiple", "parallelMultiple"],
  intermediateThrow: ["none", "message", "escalation", "compensation", "link", "signal", "multiple"],
  boundary: ["message", "timer", "escalation", "error", "cancel", "compensation", "conditional", "signal", "multiple", "parallelMultiple"],
  boundaryNonInterrupting: ["message", "timer", "escalation", "compensation", "conditional", "signal", "multiple", "parallelMultiple"],
  end: ["none", "message", "error", "escalation", "cancel", "compensation", "signal", "terminate", "multiple"],
};

/** Throw positions, whose events have no `parallelMultiple` attribute (BPMN 2.0.2 XSD `tCatchEvent`). */
const throwing: readonly Position[] = ["intermediateThrow", "end"];

const condition = (flavor: Flavor): string =>
  `<bpmn:condition xsi:type="bpmn:tFormalExpression">${flavor.standard ? "true" : "${true}"}</bpmn:condition>`;

/** The event definitions written for `definition`, a Multiple one as a Message and a Signal definition. */
function definitionXml(definition: Definition, flavor: Flavor): string {
  switch (definition) {
    case "none": return "";
    case "message": return `<bpmn:messageEventDefinition messageRef="Message_M"/>`;
    case "timer": return `<bpmn:timerEventDefinition><bpmn:timeDuration xsi:type="bpmn:tFormalExpression">PT1H</bpmn:timeDuration></bpmn:timerEventDefinition>`;
    case "error": return `<bpmn:errorEventDefinition errorRef="Error_E"/>`;
    case "escalation": return `<bpmn:escalationEventDefinition escalationRef="Escalation_C"/>`;
    case "cancel": return `<bpmn:cancelEventDefinition/>`;
    case "compensation": return `<bpmn:compensateEventDefinition/>`;
    case "conditional": return `<bpmn:conditionalEventDefinition>${condition(flavor)}</bpmn:conditionalEventDefinition>`;
    case "link": return `<bpmn:linkEventDefinition name="L"/>`;
    case "signal": return `<bpmn:signalEventDefinition signalRef="Signal_S"/>`;
    case "terminate": return `<bpmn:terminateEventDefinition/>`;
    case "multiple":
    case "parallelMultiple":
      return `${definitionXml("message", flavor)}${definitionXml("signal", flavor)}`;
  }
}

const parallel = (definition: Definition): string => (definition === "parallelMultiple" ? ` parallelMultiple="true"` : "");
const flowXml = (id: string, source: string, target: string, inner = ""): string =>
  `<bpmn:sequenceFlow id="${id}" sourceRef="${source}" targetRef="${target}">${inner}</bpmn:sequenceFlow>`;
const flowsXml = (...chain: string[]): string =>
  chain.slice(1).map((target, index) => flowXml(`Flow_${chain[index]!}_${target}`, chain[index]!, target)).join("");
const task = (id: string, extra = ""): string => `<bpmn:userTask id="${id}"${extra}/>`;
const end = (id: string, inner = ""): string => `<bpmn:endEvent id="${id}">${inner}</bpmn:endEvent>`;
const start = (id: string, inner = "", extra = ""): string => `<bpmn:startEvent id="${id}"${extra}>${inner}</bpmn:startEvent>`;
const transaction = (id: string, inner: string): string => `<bpmn:transaction id="${id}">${inner}</bpmn:transaction>`;

/** The process body placing `definition` at `position`, inside a Transaction where `inTransaction`. */
function placed(position: Position, definition: Definition, inTransaction: boolean, flavor: Flavor): string {
  const defs = definitionXml(definition, flavor);
  const linkPair = definition === "link";
  switch (position) {
    case "processStart":
      return start("Start", defs, parallel(definition)) + task("Task") + end("End") + flowsXml("Start", "Task", "End");
    case "subProcessStart":
      return start("Start") + `<bpmn:subProcess id="Sub">${start("SubStart", defs, parallel(definition))}${end("SubEnd")}` +
        `${flowsXml("SubStart", "SubEnd")}</bpmn:subProcess>` + end("End") + flowsXml("Start", "Sub", "End");
    case "eventSubProcessStart":
    case "eventSubProcessStartNonInterrupting": {
      const interrupting = position === "eventSubProcessStart" ? "" : ` isInterrupting="false"`;
      return start("Start") + task("Task") + end("End") + flowsXml("Start", "Task", "End") +
        `<bpmn:subProcess id="Handler" triggeredByEvent="true">${start("HandlerStart", defs, `${interrupting}${parallel(definition)}`)}` +
        `${end("HandlerEnd")}${flowsXml("HandlerStart", "HandlerEnd")}</bpmn:subProcess>`;
    }
    case "intermediateCatch":
      if (linkPair) {
        return start("Start") + `<bpmn:intermediateThrowEvent id="Throw">${defs}</bpmn:intermediateThrowEvent>` +
          `<bpmn:intermediateCatchEvent id="Event">${defs}</bpmn:intermediateCatchEvent>` + end("End") +
          flowsXml("Start", "Throw") + flowsXml("Event", "End");
      }
      return start("Start") + `<bpmn:intermediateCatchEvent id="Event"${parallel(definition)}>${defs}</bpmn:intermediateCatchEvent>` +
        end("End") + flowsXml("Start", "Event", "End");
    case "intermediateThrow": {
      const thrown = `<bpmn:intermediateThrowEvent id="Event">${defs}</bpmn:intermediateThrowEvent>`;
      if (linkPair) {
        return start("Start") + thrown + `<bpmn:intermediateCatchEvent id="Catch">${defs}</bpmn:intermediateCatchEvent>` +
          end("End") + flowsXml("Start", "Event") + flowsXml("Catch", "End");
      }
      if (inTransaction) {
        return start("Start") + transaction("Tx", start("TxStart") + thrown + end("TxEnd") + flowsXml("TxStart", "Event", "TxEnd")) +
          `<bpmn:boundaryEvent id="TxCancel" attachedToRef="Tx"><bpmn:cancelEventDefinition/></bpmn:boundaryEvent>` +
          end("End") + end("Cancelled") + flowsXml("Start", "Tx", "End") + flowsXml("TxCancel", "Cancelled");
      }
      return start("Start") + thrown + end("End") + flowsXml("Start", "Event", "End");
    }
    case "boundary":
    case "boundaryNonInterrupting": {
      const cancel = position === "boundary" ? "" : ` cancelActivity="false"`;
      const host = inTransaction
        ? transaction("Host", start("TxStart") + end("TxEnd", definitionXml("cancel", flavor)) + flowsXml("TxStart", "TxEnd"))
        : task("Host");
      const boundaryEvent = `<bpmn:boundaryEvent id="Event" attachedToRef="Host"${cancel}${parallel(definition)}>${defs}</bpmn:boundaryEvent>`;
      if (definition === "compensation") {
        return start("Start") + host + boundaryEvent + task("Handler", ` isForCompensation="true"`) + end("End") +
          flowsXml("Start", "Host", "End") +
          `<bpmn:association id="Association_Handler" associationDirection="One" sourceRef="Event" targetRef="Handler"/>`;
      }
      return start("Start") + host + boundaryEvent + end("End") + end("Caught") + flowsXml("Start", "Host", "End") +
        flowsXml("Event", "Caught");
    }
    case "end":
      if (inTransaction) {
        return start("Start") + transaction("Tx", start("TxStart") + end("Event", defs) + flowsXml("TxStart", "Event")) +
          `<bpmn:boundaryEvent id="TxCancel" attachedToRef="Tx"><bpmn:cancelEventDefinition/></bpmn:boundaryEvent>` +
          end("End") + end("Cancelled") + flowsXml("Start", "Tx", "End") + flowsXml("TxCancel", "Cancelled");
      }
      return start("Start") + task("Task") + end("Event", defs) + flowsXml("Start", "Task", "Event");
  }
}

/** Every position with every definition it can be written with, a Cancel also inside a Transaction where it may sit. */
function eventVariants(): Variant[] {
  const variants: Variant[] = [];
  for (const position of positions) {
    for (const definition of definitions) {
      if (definition === "parallelMultiple" && throwing.includes(position)) continue;
      const bpmn: Bpmn = allowed[position].includes(definition) ? "allowed" : "forbidden";
      // §10.5.5: a Cancel End or boundary belongs to a Transaction; outside one it is forbidden whatever the table says.
      const outside: Bpmn = definition === "cancel" ? "forbidden" : bpmn;
      variants.push({ id: `${position}.${definition}`, bpmn: outside, body: (flavor) => placed(position, definition, false, flavor) });
      if (definition === "cancel" && ["end", "boundary", "boundaryNonInterrupting", "intermediateThrow"].includes(position)) {
        variants.push({ id: `${position}.cancel.inTransaction`, bpmn, body: (flavor) => placed(position, definition, true, flavor) });
      }
    }
  }
  return variants;
}

const timerCatch = (id: string): string => `<bpmn:intermediateCatchEvent id="${id}">${definitionXml("timer", { standard: true })}</bpmn:intermediateCatchEvent>`;
const messageCatch = (id: string): string => `<bpmn:intermediateCatchEvent id="${id}">${definitionXml("message", { standard: true })}</bpmn:intermediateCatchEvent>`;
const conditionExpression = (flavor: Flavor): string =>
  `<bpmn:conditionExpression xsi:type="bpmn:tFormalExpression">${flavor.standard ? "true" : "${true}"}</bpmn:conditionExpression>`;
const handler = `<bpmn:subProcess id="Handler" triggeredByEvent="true">${start("HandlerStart", definitionXml("signal", { standard: true }), ` isInterrupting="false"`)}` +
  `${end("HandlerEnd")}${flowsXml("HandlerStart", "HandlerEnd")}</bpmn:subProcess>`;

/** The flow shapes BPMN constrains around events and gateways (design R12), each citing the clause that decides it. */
const flowVariants: readonly Variant[] = [
  // §10.6.6 (:8899): an Event Gateway MUST have two or more outgoing Sequence Flows.
  { id: "flow.eventBasedGateway.oneArm", bpmn: "forbidden", body: () =>
    start("Start") + `<bpmn:eventBasedGateway id="Gate"/>` + timerCatch("Arm") + end("End") + flowsXml("Start", "Gate", "Arm", "End") },
  // §10.6.6 (:8919): target elements in an Event Gateway configuration MUST NOT have any additional incoming flow.
  { id: "flow.eventBasedGateway.sharedTarget", bpmn: "forbidden", body: () =>
    start("Start") + `<bpmn:eventBasedGateway id="Gate"/>` + timerCatch("Arm") + messageCatch("Other") + end("End") +
    flowsXml("Start", "Gate", "Arm", "End") + flowsXml("Gate", "Other", "Arm") },
  { id: "flow.eventBasedGateway.twoArms", bpmn: "allowed", body: () =>
    start("Start") + `<bpmn:eventBasedGateway id="Gate"/>` + timerCatch("Arm") + messageCatch("Other") + end("End") + end("OtherEnd") +
    flowsXml("Start", "Gate", "Arm", "End") + flowsXml("Gate", "Other", "OtherEnd") },
  // §8.4.13 (:3025): a conditional Sequence Flow from an Activity MUST have another outgoing flow beside it. CIB
  // evaluates the sole condition and rolls back when it is false (CIB-EXT-0053), as the kernel does under that relation
  // with `activity-no-outgoing-flow`.
  { id: "flow.activity.onlyConditionalOutflow", bpmn: "forbidden", admittedBy: "CIB-EXT-0053", body: (flavor) =>
    start("Start") + task("Task") + end("End") + flowsXml("Start", "Task") + flowXml("Flow_Task_End", "Task", "End", conditionExpression(flavor)) },
  // §10.5.2 (:7430): a Start Event MUST be a source for a Sequence Flow; CIB ends the path at once (CIB-EXT-0054). The
  // Message start's path holds the level's End Event, so only the missing outflow decides.
  { id: "flow.startEvent.withoutOutgoing", bpmn: "forbidden", admittedBy: "CIB-EXT-0054", body: (flavor) =>
    start("Start") + start("Other", definitionXml("message", flavor)) + task("Task") + end("End") + flowsXml("Other", "Task", "End") },
  // §10.5.4 (:7707, :7729): a boundary Event and an intermediate Event in normal flow MUST be a source for a Sequence
  // Flow; CIB ends the path at once (CIB-EXT-0054).
  { id: "flow.boundaryEvent.withoutOutgoing", bpmn: "forbidden", admittedBy: "CIB-EXT-0054", body: (flavor) =>
    start("Start") + task("Task") + `<bpmn:boundaryEvent id="Caught" attachedToRef="Task">${definitionXml("message", flavor)}</bpmn:boundaryEvent>` +
    end("End") + flowsXml("Start", "Task", "End") },
  // §10.5.4 (:7705): an Event attached to a boundary MUST NOT be a target for a Sequence Flow.
  { id: "flow.boundaryEvent.withIncoming", bpmn: "forbidden", body: () =>
    start("Start") + task("Task") + `<bpmn:boundaryEvent id="Caught" attachedToRef="Task">${definitionXml("message", { standard: true })}</bpmn:boundaryEvent>` +
    end("End") + flowsXml("Start", "Task", "End") + flowsXml("Start", "Caught", "End") },
  { id: "flow.intermediateEvent.withoutOutgoing", bpmn: "forbidden", admittedBy: "CIB-EXT-0054", body: () =>
    start("Start") + task("Task") + timerCatch("Wait") + end("End") + flowsXml("Start", "Task", "End") + flowsXml("Task", "Wait") },
  // §10.5.3 (:7490): if there is a Start Event, there MUST be at least one End Event; CIB ends each path where no flow
  // leaves (CIB-EXT-0055).
  { id: "flow.level.withoutEnd", bpmn: "forbidden", admittedBy: "CIB-EXT-0055", body: () =>
    start("Start") + task("Task") + flowsXml("Start", "Task") },
  // §10.5.3 (:7532) and §10.5.4 (:7721): an End Event and an intermediate Event in normal flow MUST be a target for a
  // Sequence Flow; CIB deploys one and never runs it, which no profile admits (CIB-LIM-0062).
  { id: "flow.endEvent.withoutIncoming", bpmn: "forbidden", body: () =>
    start("Start") + task("Task") + end("End") + end("Unentered") + flowsXml("Start", "Task", "End") },
  { id: "flow.intermediateEvent.withoutIncoming", bpmn: "forbidden", body: () =>
    start("Start") + task("Task") + timerCatch("Wait") + end("End") + flowsXml("Start", "Task", "End") + flowsXml("Wait", "End") },
  // §10.5.3 (:7538): an End Event MUST NOT be a source of a Sequence Flow.
  { id: "flow.endEvent.withOutgoing", bpmn: "forbidden", body: () =>
    start("Start") + end("Early") + task("Task") + end("End") + flowsXml("Start", "Early", "Task", "End") },
  // §10.5.2 (:7424): a Start Event MUST NOT be a target for Sequence Flows.
  { id: "flow.startEvent.withIncoming", bpmn: "forbidden", body: () =>
    start("Start") + task("Task") + start("Late") + end("End") + flowsXml("Start", "Task", "Late") + flowsXml("Late", "End") },
  // §10.5.2 (:7312): a catching Link is not allowed incoming Sequence Flows; §10.5.4 (:7739): a Link MUST NOT be both
  // target and source of one. CIB passes the token on (CIB-EXT-0056).
  { id: "flow.linkCatch.withIncoming", bpmn: "forbidden", admittedBy: "CIB-EXT-0056", body: () =>
    start("Start") + `<bpmn:intermediateCatchEvent id="Catch">${definitionXml("link", { standard: true })}</bpmn:intermediateCatchEvent>` +
    end("End") + flowsXml("Start", "Catch", "End") },
  // §10.5.4 (:7721, :7739): a throwing Link is a flow's target, so a flow leaving it makes it both target and source.
  { id: "flow.linkThrow.withOutgoing", bpmn: "forbidden", body: () =>
    start("Start") + `<bpmn:intermediateThrowEvent id="Throw">${definitionXml("link", { standard: true })}</bpmn:intermediateThrowEvent>` +
    end("After") + `<bpmn:intermediateCatchEvent id="Catch">${definitionXml("link", { standard: true })}</bpmn:intermediateCatchEvent>` +
    end("End") + flowsXml("Start", "Throw", "After") + flowsXml("Catch", "End") },
  // §10.3.5: an Event Sub-Process MUST NOT have any incoming or outgoing Sequence Flow.
  { id: "flow.eventSubProcess.incoming", bpmn: "forbidden", body: () =>
    start("Start") + task("Task") + end("End") + flowsXml("Start", "Task", "End") + handler + flowXml("Flow_Task_Handler", "Task", "Handler") },
  { id: "flow.eventSubProcess.outgoing", bpmn: "forbidden", body: () =>
    start("Start") + task("Task") + end("End") + end("After") + flowsXml("Start", "Task", "End") + handler +
    flowXml("Flow_Handler_After", "Handler", "After") },
  // §10.5.2 (:7302): a process with an End Event MUST have a start Event.
  { id: "flow.process.withoutStart", bpmn: "forbidden", body: () => task("Task") + end("End") + flowsXml("Task", "End") },
  // §10.5.2 (:7302, per level by :7294): an embedded Sub-Process or Transaction with an End Event MUST have a start Event.
  { id: "flow.subProcess.endWithoutStart", bpmn: "forbidden", body: () =>
    start("Start") + `<bpmn:subProcess id="Sub">${task("Inner")}${end("InnerEnd")}${flowsXml("Inner", "InnerEnd")}</bpmn:subProcess>` +
    end("End") + flowsXml("Start", "Sub", "End") },
  { id: "flow.transaction.endWithoutStart", bpmn: "forbidden", body: () =>
    start("Start") + transaction("Sub", task("Inner") + end("InnerEnd") + flowsXml("Inner", "InnerEnd")) + end("End") +
    flowsXml("Start", "Sub", "End") },
  // §10.6.1 (:8723): a Gateway MUST merge or split, whatever its direction; CIB runs one that does neither by its kind
  // (CIB-EXT-0057).
  { id: "flow.gateway.unspecified", bpmn: "forbidden", admittedBy: "CIB-EXT-0057", body: () =>
    start("Start") + `<bpmn:exclusiveGateway id="Gate" gatewayDirection="Unspecified"/>` + end("End") + flowsXml("Start", "Gate", "End") },
  // §10.6.1 (:8729): a Mixed Gateway MUST have multiple incoming and multiple outgoing flows; CIB never reads the
  // direction (CIB-LIM-0069), so the form is refused under every profile.
  { id: "flow.gateway.mixed", bpmn: "forbidden", body: () =>
    start("Start") + `<bpmn:parallelGateway id="Gate" gatewayDirection="Mixed"/>` + end("End") + end("Other") +
    flowsXml("Start", "Gate", "End") + flowsXml("Gate", "Other") },
  // Table 8.46 (:2878): a Diverging Gateway MUST have no more than one incoming flow.
  { id: "flow.gateway.divergingTwoIncoming", bpmn: "forbidden", body: () =>
    start("Start") + `<bpmn:parallelGateway id="Fork"/>` + `<bpmn:parallelGateway id="Gate" gatewayDirection="Diverging"/>` + end("End") +
    flowsXml("Start", "Fork") + flowXml("Flow_A", "Fork", "Gate") + flowXml("Flow_B", "Fork", "Gate") + flowsXml("Gate", "End") },
  // Table 8.46 (:2878): a Converging Gateway MUST have no more than one outgoing flow.
  { id: "flow.gateway.convergingTwoOutgoing", bpmn: "forbidden", body: () =>
    start("Start") + `<bpmn:parallelGateway id="Gate" gatewayDirection="Converging"/>` + end("End") + end("Other") +
    flowsXml("Start", "Gate", "End") + flowsXml("Gate", "Other") },
  // §10.9 (:9254): executable Processes cannot have a false value for a Sequence Flow's isImmediate.
  { id: "flow.sequenceFlow.isImmediateFalse", bpmn: "forbidden", body: () =>
    start("Start") + task("Task") + end("End") + `<bpmn:sequenceFlow id="Flow_Start_Task" sourceRef="Start" targetRef="Task" isImmediate="false"/>` +
    flowsXml("Task", "End") },
];

const userTask = (id: string, extensions: string): string =>
  `<bpmn:userTask id="${id}"><bpmn:extensionElements>${extensions}</bpmn:extensionElements></bpmn:userTask>`;
const taskWith = (extensions: string): string => start("Start") + userTask("Task", extensions) + end("End") + flowsXml("Start", "Task", "End");
const plain = (): string => start("Start") + task("Task") + end("End") + flowsXml("Start", "Task", "End");
const calledProcess = `<bpmn:process id="Process_Called" isExecutable="true">${start("CalledStart")}${end("CalledEnd")}` +
  `${flowsXml("CalledStart", "CalledEnd")}</bpmn:process>`;
const callWith = (extensions: string): string => start("Start") +
  `<bpmn:callActivity id="Call" calledElement="Process_Called"><bpmn:extensionElements>${extensions}</bpmn:extensionElements></bpmn:callActivity>` +
  end("End") + flowsXml("Start", "Call", "End");
const formField = (constraint: string): string =>
  `<camunda:formData><camunda:formField id="Field" type="string"><camunda:validation>${constraint}</camunda:validation></camunda:formField></camunda:formData>`;
const fieldWith = (attributes: string): string =>
  `<camunda:formData><camunda:formField id="Field" ${attributes}/></camunda:formData>`;
const diagram = (plane: string, shown: string): string =>
  `<bpmndi:BPMNDiagram id="Diagram"><bpmndi:BPMNPlane id="Plane"${plane}>${shown}</bpmndi:BPMNPlane></bpmndi:BPMNDiagram>`;
const collaboration = (id: string): string =>
  `<bpmn:collaboration id="${id}"><bpmn:participant id="${id}_Participant" processRef="Process_Variant"/></bpmn:collaboration>`;
const eventSubProcessWith = (extensions: string): string => plain() +
  `<bpmn:subProcess id="Handler" triggeredByEvent="true"><bpmn:extensionElements>${extensions}</bpmn:extensionElements>` +
  `${start("HandlerStart", definitionXml("signal", { standard: true }), ` isInterrupting="false"`)}${end("HandlerEnd")}` +
  `${flowsXml("HandlerStart", "HandlerEnd")}</bpmn:subProcess>`;

/**
 * Forms BPMN 2.0.2 allows, the Camunda extension schema's included, that CIB Seven refuses deploying (AD7): each is
 * refused under the CIB profiles through `DeploymentErrors.cibDeployment` (CIB-LIM-0075 and the entries it lists), or
 * under every profile where no profile gives it a meaning (CIB-LIM-0074's copy without a source and parameter without a
 * name).
 */
const deploymentVariants: readonly Variant[] = [
  { id: "deployment.signal.nameRepeated", bpmn: "allowed", body: plain,
    roots: `<bpmn:signal id="Signal_A" name="S"/><bpmn:signal id="Signal_B" name="S"/>` },
  { id: "deployment.signal.withoutId", bpmn: "allowed", body: plain, roots: `<bpmn:signal name="S"/>` },
  { id: "deployment.signal.withoutName", bpmn: "allowed", body: plain, roots: `<bpmn:signal id="Signal_S"/>` },
  { id: "deployment.error.withoutId", bpmn: "allowed", body: plain, roots: `<bpmn:error errorCode="E1"/>` },
  { id: "deployment.escalation.withoutId", bpmn: "allowed", body: plain, roots: `<bpmn:escalation escalationCode="C1"/>` },
  { id: "deployment.message.nameUnparsed", bpmn: "allowed", body: plain, roots: `<bpmn:message id="Message_M" name="\${a +}"/>` },
  { id: "deployment.signal.nameUnparsed", bpmn: "allowed", body: plain, roots: `<bpmn:signal id="Signal_S" name="\${a +}"/>` },
  { id: "deployment.collaboration.repeated", bpmn: "allowed", body: plain, roots: collaboration("Collaboration_A") + collaboration("Collaboration_B") },
  { id: "deployment.diagram.planeWithoutElement", bpmn: "allowed", body: plain, after: diagram("", "") },
  { id: "deployment.diagram.shapeWithoutElement", bpmn: "allowed", body: plain,
    after: diagram(` bpmnElement="Process_Variant"`, `<bpmndi:BPMNShape id="Shape"><dc:Bounds x="0" y="0" width="10" height="10"/></bpmndi:BPMNShape>`) },
  { id: "deployment.diagram.edgeWithoutElement", bpmn: "allowed", body: plain,
    after: diagram(` bpmnElement="Process_Variant"`, `<bpmndi:BPMNEdge id="Edge"><di:waypoint x="0" y="0"/><di:waypoint x="1" y="0"/></bpmndi:BPMNEdge>`) },
  { id: "deployment.inputOutput.repeated", bpmn: "allowed", body: () => taskWith(`<camunda:inputOutput/><camunda:inputOutput/>`) },
  { id: "deployment.inputOutput.eventSubProcess", bpmn: "allowed", body: () => eventSubProcessWith(`<camunda:inputOutput/>`) },
  { id: "deployment.formData.repeated", bpmn: "allowed", body: () => taskWith(`<camunda:formData/><camunda:formData/>`) },
  { id: "deployment.formField.validatorWithoutConfig", bpmn: "allowed", body: () => taskWith(formField(`<camunda:constraint name="validator"/>`)) },
  { id: "deployment.formField.constraintUnregistered", bpmn: "allowed", body: () => taskWith(formField(`<camunda:constraint name="pattern" config="x"/>`)) },
  { id: "deployment.formField.labelSyntax", bpmn: "allowed", body: () => taskWith(fieldWith(`type="string" label="\${missing"`)) },
  { id: "deployment.formField.defaultValueSyntax", bpmn: "allowed", body: () => taskWith(fieldWith(`type="long" defaultValue="\${1 +}"`)) },
  { id: "deployment.formField.datePattern", bpmn: "allowed", body: () => taskWith(fieldWith(`type="date" datePattern="yyyy-qq"`)) },
  { id: "deployment.copy.emptySource", bpmn: "allowed", body: () => callWith(`<camunda:in source="" target="x"/>`), roots: calledProcess },
  { id: "deployment.copy.emptySourceExpression", bpmn: "allowed", body: () => callWith(`<camunda:in sourceExpression="" target="x"/>`), roots: calledProcess },
  { id: "deployment.copy.emptyTarget", bpmn: "allowed", body: () => callWith(`<camunda:in source="x" target=""/>`), roots: calledProcess },
  { id: "deployment.copy.withoutSource", bpmn: "allowed", body: () => callWith(`<camunda:in target="x"/>`), roots: calledProcess },
  { id: "deployment.parameter.withoutName", bpmn: "allowed",
    body: () => taskWith(`<camunda:inputOutput><camunda:inputParameter>1</camunda:inputParameter></camunda:inputOutput>`) },
  // Table 13.2 tries an Exclusive Gateway's flows in order, an unconditioned one holding (CIB-LIM-0080).
  { id: "deployment.exclusive.unconditionedFlows", bpmn: "allowed", body: () =>
    start("Start") + `<bpmn:exclusiveGateway id="Gate"/>` + end("A") + end("B") + flowsXml("Start", "Gate", "A") + flowsXml("Gate", "B") },
  { id: "deployment.exclusive.unconditionedBesideDefault", bpmn: "allowed", body: () =>
    start("Start") + `<bpmn:exclusiveGateway id="Gate" default="Flow_Gate_B"/>` + end("A") + end("B") + flowsXml("Start", "Gate", "A") +
    flowsXml("Gate", "B") },
  // A merging Exclusive Gateway whose one outgoing flow is conditioned rolls back when it is false (CIB-LIM-0080).
  { id: "deployment.exclusive.soleConditionWithoutDefault", bpmn: "allowed", body: (flavor) =>
    start("Start") + `<bpmn:parallelGateway id="Fork"/>` + `<bpmn:exclusiveGateway id="Gate"/>` + end("End") + flowsXml("Start", "Fork") +
    flowXml("Flow_Fork_Gate_1", "Fork", "Gate") + flowXml("Flow_Fork_Gate_2", "Fork", "Gate") +
    flowXml("Flow_Gate_End", "Gate", "End", conditionExpression(flavor)) },
  // §10.5.4 attaches an Escalation boundary to any Activity; on a Task it never fires (CIB-LIM-0080).
  { id: "deployment.escalationBoundary.taskHost", bpmn: "allowed", body: () =>
    start("Start") + `<bpmn:task id="Task"/>` + end("End") + flowsXml("Start", "Task", "End") +
    `<bpmn:boundaryEvent id="Caught" attachedToRef="Task">${definitionXml("escalation", { standard: true })}</bpmn:boundaryEvent>` +
    end("Escalated") + flowsXml("Caught", "Escalated") },
];

/** Every variant of the matrix in a stable order. */
export const variants = (): readonly Variant[] => [...eventVariants(), ...flowVariants, ...deploymentVariants];

/** The declarations a body refers to, so a variant declares nothing it does not use. */
function rootDeclarations(body: string): string {
  return [
    body.includes(`"Message_M"`) ? `<bpmn:message id="Message_M" name="M"/>` : "",
    body.includes(`"Signal_S"`) ? `<bpmn:signal id="Signal_S" name="S"/>` : "",
    body.includes(`"Error_E"`) ? `<bpmn:error id="Error_E" errorCode="E1"/>` : "",
    body.includes(`"Escalation_C"`) ? `<bpmn:escalation id="Escalation_C" escalationCode="C1"/>` : "",
  ].join("");
}

/** The namespace declarations of the prefixes beyond `bpmn:` and `xsi:` that `text` uses, so other documents keep their bytes. */
function extensionNamespaces(text: string): string {
  return [
    ["camunda", "http://camunda.org/schema/1.0/bpmn"],
    ["bpmndi", "http://www.omg.org/spec/BPMN/20100524/DI"],
    ["dc", "http://www.omg.org/spec/DD/20100524/DC"],
    ["di", "http://www.omg.org/spec/DD/20100524/DI"],
  ].filter(([prefix]) => text.includes(`<${prefix!}:`)).map(([prefix, uri]) => `xmlns:${prefix!}="${uri!}" `).join("");
}

/** The whole document of `variant` in `flavor`. */
export function variantDocument(variant: Variant, flavor: Flavor): string {
  const body = variant.body(flavor);
  const roots = variant.roots ?? "";
  const after = variant.after ?? "";
  const language = flavor.standard ? ` expressionLanguage="urn:bpmn-lean:expression:simple-boolean:v1"` : "";
  return `<?xml version="1.0" encoding="UTF-8"?>\n<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" ` +
    `${extensionNamespaces(roots + body + after)}xmlns:xsi="http://www.w3.org/2001/XMLSchema-instance" id="Definitions_Variant" ` +
    `targetNamespace="https://bpmn-lean.local/variant-matrix"${language}>${rootDeclarations(body)}${roots}` +
    `<bpmn:process id="Process_Variant" isExecutable="true">${body}</bpmn:process>${after}</bpmn:definitions>\n`;
}

/** The kernel's reading and admission of one variant under one profile. */
async function outcome(variant: Variant, profile: ProfileId): Promise<Outcome> {
  const bytes = new TextEncoder().encode(variantDocument(variant, { standard: profile === "bpmn-2.0.2" }));
  const sha256 = createHash("sha256").update(bytes).digest("hex");
  const read = await readCaseSource({ relativePath: `variant-matrix/${variant.id}.bpmn`, bytes, sha256, overlay: null }, profile);
  const admitted = kernelAdmittedProgram(read);
  if (admitted.status === "rejected") return { refused: admitted.refusal };
  try {
    return { admitted: programCapabilities(admitted.program) };
  } catch (error) {
    return { unclassified: error instanceof Error ? error.message : String(error) };
  }
}

/** The matrix as the generator computes it. */
export async function computeVariantMatrix(): Promise<readonly MatrixEntry[]> {
  const entries: MatrixEntry[] = [];
  for (const variant of variants()) {
    const outcomes = {} as Record<ProfileId, Outcome>;
    for (const profile of matrixProfiles) outcomes[profile] = await outcome(variant, profile);
    entries.push({ id: variant.id, bpmn: variant.bpmn, ...(variant.admittedBy === undefined ? {} : { admittedBy: variant.admittedBy }), outcomes });
  }
  return entries;
}

/** The register relations each matrix profile selects, read from its `profile.json`. */
export function matrixRelations(): Readonly<Record<ProfileId, readonly string[]>> {
  const read = (profile: ProfileId): readonly string[] => (JSON.parse(readFileSync(
    new URL(`../../profiles/${profile}/profile.json`, import.meta.url), "utf8")) as { bpmn?: { relationships?: string[] } }).bpmn?.relationships ?? [];
  return Object.fromEntries(matrixProfiles.map((profile) => [profile, read(profile)])) as Record<ProfileId, readonly string[]>;
}

/**
 * The guard's findings over `entries`: a form BPMN forbids that a profile admits without selecting the relation the
 * variant names, or that a profile selecting that relation refuses, and a relation named on a form BPMN allows.
 */
export function verdictFindings(entries: readonly MatrixEntry[], relations: Readonly<Record<ProfileId, readonly string[]>>): string[] {
  return entries.flatMap(({ id, bpmn, admittedBy, outcomes }) => {
    if (bpmn === "allowed") return admittedBy === undefined ? [] : [`${id}: allowed by BPMN, yet admitted only by ${admittedBy}`];
    return matrixProfiles.flatMap((profile) => {
      const admitted = admittedBy !== undefined && relations[profile].includes(admittedBy);
      const refused = "refused" in outcomes[profile];
      if (admitted === !refused) return [];
      return [`${profile} ${id}: ${admitted ? `refused although the profile selects ${admittedBy!}` : "admitted although BPMN forbids it"}`];
    });
  });
}

/** The committed file's text for `entries`. */
export const renderVariantMatrix = (entries: readonly MatrixEntry[]): string =>
  `${JSON.stringify({
    $comment: "Generated by model-corpus/test/variant-matrix.ts --write; never edited by hand.",
    variants: entries,
  }, null, 2)}\n`;

const invokedPath = process.argv[1] && path.resolve(process.argv[1]);
if (invokedPath === fileURLToPath(import.meta.url)) {
  const rendered = renderVariantMatrix(await computeVariantMatrix());
  if (process.argv.includes("--write")) {
    if (rendered === (await readFile(variantMatrixPath, "utf8").catch(() => null))) process.stdout.write("variant-matrix.json is current\n");
    else {
      await writeFile(variantMatrixPath, rendered, "utf8");
      process.stdout.write("rewrote variant-matrix.json\n");
    }
  } else process.stdout.write(rendered);
}
