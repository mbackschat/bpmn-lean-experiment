/**
 * The models of the cost witnesses (`cost-witness.test.ts`). Each holds an `Add` that, completed, grows one family by `n`
 * members in one closure and opens another `Add`, so the family reaches any size in commands whose closures stay within
 * the closure bounds. Most members hold no open item (a held or parked occurrence), because a command finds its open item by
 * listing every one (`itemDetailOf`) and an item per member would add a term linear in N to every probe; the witnesses of
 * the open-item families (`subtree`, `attached`) take that term, one item per member. One `Cell` beside the members has
 * their shape and a task to complete, and the probe completes it: its closure reads and removes from the families the
 * members fill while creating and removing O(1) entries of its own. `Warm` is a task that does nothing, which the setup
 * completes before each probe (see `cost-witness-run.ts`).
 */

const bpmn = (id: string, body: string): string => `<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:xsi="http://www.w3.org/2001/XMLSchema-instance" xmlns:camunda="http://camunda.org/schema/1.0/bpmn" id="Definitions_CostWitness${id}" targetNamespace="urn:bpmn-lean:test:cost-witness:${id}">
${body}</bpmn:definitions>
`;
const flow = (id: string, from: string, to: string): string => `<bpmn:sequenceFlow id="${id}" sourceRef="${from}" targetRef="${to}" />`;
const never = (id: string, from: string, to: string): string =>
  `<bpmn:sequenceFlow id="${id}" sourceRef="${from}" targetRef="${to}"><bpmn:conditionExpression xsi:type="bpmn:tFormalExpression">\${false}</bpmn:conditionExpression></bpmn:sequenceFlow>`;
/** The cardinality expression of a family's Multi-Instance element: the process variable `n`. */
const members = "${n}";
const parallel = (card: string): string =>
  `<bpmn:multiInstanceLoopCharacteristics isSequential="false"><bpmn:loopCardinality>${card}</bpmn:loopCardinality></bpmn:multiInstanceLoopCharacteristics>`;

/** A User Task whose InputSet is unavailable (its Data Input reads a Property no step writes): its occurrence is held, with no open item. */
const held = (id: string): string => `<bpmn:userTask id="${id}">
        <bpmn:ioSpecification id="${id}Io">
          <bpmn:dataInput id="${id}Di" name="Ctx" />
          <bpmn:inputSet id="${id}Is"><bpmn:dataInputRefs>${id}Di</bpmn:dataInputRefs></bpmn:inputSet>
          <bpmn:outputSet id="${id}Os" />
        </bpmn:ioSpecification>
        <bpmn:dataInputAssociation id="${id}Dia"><bpmn:sourceRef>Property_Ctx</bpmn:sourceRef><bpmn:targetRef>${id}Di</bpmn:targetRef></bpmn:dataInputAssociation>
      </bpmn:userTask>`;

/** What a member or the cell can hold, each part adding its elements and a branch from the fork (identifiers led by `p`). */
export type Part = "held" | "record" | "parked" | "work";

/**
 * The inside of a member and of the cell, element identifiers led by `p`: the parts a witness needs. `held` is a User Task
 * whose InputSet is unavailable (a held occurrence, no open item); `record` a Multi-Instance Sub-Process of one instance holding
 * another such task (a run record, a nested scope occurrence); `parked` an Exclusive Gateway whose default flow reaches a
 * Parallel join that its other flow, never taken, would also reach (a parked arrival, no open item); `work` a User Task (an
 * open item). `extra` adds the cell's `CKill`, which ends the cell in a terminate End Event.
 */
const inside = (p: string, parts: readonly Part[], extra: string): string => {
  const branch = (to: string, flowId: string): string => flow(`${p}${flowId}`, `${p}Fork`, `${p}${to}`);
  const pieces: Record<Part, string> = {
    held: `${held(`${p}Review`)}
      <bpmn:endEvent id="${p}ReviewEnd" />
      ${branch("Review", "b1")}
      ${flow(`${p}b2`, `${p}Review`, `${p}ReviewEnd`)}`,
    record: `<bpmn:subProcess id="${p}Rec">
        ${parallel("1")}
        <bpmn:startEvent id="${p}RcStart" />
        ${held(`${p}RcHeld`)}
        <bpmn:endEvent id="${p}RcEnd" />
        ${flow(`${p}r0`, `${p}RcStart`, `${p}RcHeld`)}
        ${flow(`${p}r1`, `${p}RcHeld`, `${p}RcEnd`)}
      </bpmn:subProcess>
      <bpmn:endEvent id="${p}RecEnd" />
      ${branch("Rec", "b3")}
      ${flow(`${p}b4`, `${p}Rec`, `${p}RecEnd`)}`,
    parked: `<bpmn:exclusiveGateway id="${p}Gate" default="${p}gd" />
      <bpmn:parallelGateway id="${p}Join" />
      <bpmn:endEvent id="${p}JoinEnd" />
      ${branch("Gate", "b5")}
      ${flow(`${p}gd`, `${p}Gate`, `${p}Join`)}
      ${never(`${p}gx`, `${p}Gate`, `${p}Join`)}
      ${flow(`${p}b6`, `${p}Join`, `${p}JoinEnd`)}`,
    work: `<bpmn:userTask id="${p}Work" />
      <bpmn:endEvent id="${p}WorkEnd" />
      ${branch("Work", "b7")}
      ${flow(`${p}b8`, `${p}Work`, `${p}WorkEnd`)}`,
  };
  return `<bpmn:startEvent id="${p}Start" />
      <bpmn:parallelGateway id="${p}Fork" />
      ${flow(`${p}b0`, `${p}Start`, `${p}Fork`)}
      ${parts.map((part) => pieces[part]).join("\n      ")}
      ${extra}`;
};

/** The cell's `CKill`: a User Task that ends the cell in a terminate End Event, so completing it removes the cell's subtree. */
const killing = `<bpmn:userTask id="CKill" />
      <bpmn:endEvent id="CTerm"><bpmn:terminateEventDefinition /></bpmn:endEvent>
      ${flow("ck0", "CFork", "CKill")}
      ${flow("ck1", "CKill", "CTerm")}`;

/**
 * The process around a family: `Add` grows it by `n` members through `Spawn`, `Cell` is the probe's, and `Warm` does
 * nothing. Every one of them stands in the process root, so each `Add` enters one more Multi-Instance run there, beside
 * the cell's. `cellTail` is what follows `Cell`: an End Event unless the witness reads what the cell's completion reaches.
 */
const growing = (id: string, spawn: string, cell: string, more = "", cellTail = `<bpmn:endEvent id="CellEnd" />
    ${flow("g4", "Cell", "CellEnd")}`): string => bpmn(id, `  <bpmn:process id="Process_${id}" isExecutable="true">
    <bpmn:property id="Property_Ctx" />
    <bpmn:startEvent id="Start" />
    <bpmn:parallelGateway id="Split" />
    <bpmn:userTask id="Add" />
    <bpmn:parallelGateway id="Fork" />
    ${spawn}
    <bpmn:endEvent id="SpawnEnd" />
    ${flow("a1", "Add", "Fork")}
    ${flow("a2", "Fork", "Add")}
    ${flow("a3", "Fork", "Spawn")}
    ${flow("a4", "Spawn", "SpawnEnd")}
    ${cell}
    ${cellTail}
    <bpmn:userTask id="Warm" />
    ${flow("g0", "Start", "Split")}
    ${flow("g1", "Split", "Add")}
    ${flow("g3", "Split", "Cell")}
    ${flow("g5", "Split", "Warm")}
    ${flow("g6", "Warm", "Warm")}
  </bpmn:process>
${more}`);

/**
 * A witness whose members are Parallel Multi-Instance Sub-Process instances holding `parts`, and whose cell, a Sub-Process
 * (of one Multi-Instance instance when `multiInstanceCell`, so its probe reaches the run index) holding the same parts and
 * `CKill`, is removed by completing `CKill`: one subtree among the members', cleared from every keyed family.
 */
const subtree = (id: string, parts: readonly Part[], multiInstanceCell: boolean): string => growing(id,
  `<bpmn:subProcess id="Spawn">
      ${parallel(members)}
      ${inside("S", parts, "")}
    </bpmn:subProcess>`,
  `<bpmn:subProcess id="Cell">
      ${multiInstanceCell ? parallel("1") : ""}
      ${inside("C", parts, killing)}
    </bpmn:subProcess>`);

export const subtreeModel = subtree("Subtree", ["work"], false);

/**
 * Members: Parallel Multi-Instance Sub-Process instances, each waiting at `SWork`, run under `orderInvariant`. Completing
 * one runs three Tasks that complete at once, three activations the commit numbers whose occurrences are gone by then,
 * so asking which instance each belongs to finds none: under a pass, each would visit every occurrence.
 */
export const orderedModel = growing("Ordered",
  `<bpmn:subProcess id="Spawn">
      ${parallel(members)}
      <bpmn:startEvent id="SStart" />
      <bpmn:userTask id="SWork" />
      <bpmn:task id="SPass1" />
      <bpmn:task id="SPass2" />
      <bpmn:task id="SPass3" />
      <bpmn:endEvent id="SEnd" />
      ${flow("s0", "SStart", "SWork")}
      ${flow("s1", "SWork", "SPass1")}
      ${flow("s2", "SPass1", "SPass2")}
      ${flow("s3", "SPass2", "SPass3")}
      ${flow("s4", "SPass3", "SEnd")}
    </bpmn:subProcess>`,
  `<bpmn:userTask id="Cell" />`);

/**
 * Members: Parallel Multi-Instance Sub-Process instances, each holding a User Task, as `subtreeModel`'s; the cell is a
 * Sub-Process holding a held User Task and `CWork`, so writing the property its InputSet reads releases one held
 * occurrence beside N scope occurrences.
 */
export const releaseModel = growing("Release",
  `<bpmn:subProcess id="Spawn">
      ${parallel(members)}
      ${inside("S", ["work"], "")}
    </bpmn:subProcess>`,
  `<bpmn:subProcess id="Cell">
      ${inside("C", ["held", "work"], "")}
    </bpmn:subProcess>`);
export const heldModel = subtree("Held", ["held"], false);
export const parkedModel = subtree("Parked", ["parked"], false);
export const recordModel = subtree("Record", ["record"], true);

/** Members: Parallel Multi-Instance Call Activity instances of a process that parks at a join; the cell calls one that waits at `Sign`. */
export const calledModel = growing("Called",
  `<bpmn:callActivity id="Spawn" calledElement="Process_Parker">${parallel(members)}</bpmn:callActivity>`,
  `<bpmn:callActivity id="Cell" calledElement="Process_Prober" />`,
  `  <bpmn:process id="Process_Parker" isExecutable="true">
    <bpmn:startEvent id="PStart" />
    <bpmn:exclusiveGateway id="PGate" default="Pgd" />
    <bpmn:parallelGateway id="PJoin" />
    <bpmn:endEvent id="PEnd" />
    ${flow("Pg0", "PStart", "PGate")}
    ${flow("Pgd", "PGate", "PJoin")}
    ${never("Pgx", "PGate", "PJoin")}
    ${flow("Pg1", "PJoin", "PEnd")}
  </bpmn:process>
  <bpmn:process id="Process_Prober" isExecutable="true">
    <bpmn:startEvent id="QStart" />
    <bpmn:userTask id="Sign" />
    <bpmn:endEvent id="QEnd" />
    ${flow("Qg0", "QStart", "Sign")}
    ${flow("Qg1", "Sign", "QEnd")}
  </bpmn:process>
`);

/**
 * Members: Parallel Multi-Instance Call Activity instances of a process that parks at a join, as `calledModel`'s; the cell
 * is a Sub-Process whose `CKill` ends it in a terminate End Event, so its probe clears one subtree beside N called
 * instances, which the clearing reads only under the scope occurrences it removes.
 */
export const clearedModel = growing("Cleared",
  `<bpmn:callActivity id="Spawn" calledElement="Process_Parker">${parallel(members)}</bpmn:callActivity>`,
  `<bpmn:subProcess id="Cell">
      ${inside("C", ["work"], killing)}
    </bpmn:subProcess>`,
  `  <bpmn:process id="Process_Parker" isExecutable="true">
    <bpmn:startEvent id="PStart" />
    <bpmn:exclusiveGateway id="PGate" default="Pgd" />
    <bpmn:parallelGateway id="PJoin" />
    <bpmn:endEvent id="PEnd" />
    ${flow("Pg0", "PStart", "PGate")}
    ${flow("Pgd", "PGate", "PJoin")}
    ${never("Pgx", "PGate", "PJoin")}
    ${flow("Pg1", "PJoin", "PEnd")}
  </bpmn:process>
`);

/**
 * Members: Parallel Multi-Instance Sub-Process instances, each holding a Sub-Process `Host` with a boundary Timer, which
 * keeps the instance's content parked at a join: one subscription item attached to each host occurrence. The cell's `Host`
 * ends when its `Work` completes, which disarms its boundary.
 */
const hosted = (p: string, work: string): string => `<bpmn:startEvent id="${p}Start" />
      <bpmn:subProcess id="${p}Host">
        <bpmn:startEvent id="${p}HStart" />
        ${work}
        <bpmn:endEvent id="${p}HEnd" />
      </bpmn:subProcess>
      <bpmn:boundaryEvent id="${p}Late" attachedToRef="${p}Host"><bpmn:timerEventDefinition><bpmn:timeDuration>PT1H</bpmn:timeDuration></bpmn:timerEventDefinition></bpmn:boundaryEvent>
      <bpmn:endEvent id="${p}End" />
      <bpmn:endEvent id="${p}LateEnd" />
      ${flow(`${p}h0`, `${p}Start`, `${p}Host`)}
      ${flow(`${p}h1`, `${p}Host`, `${p}End`)}
      ${flow(`${p}h2`, `${p}Late`, `${p}LateEnd`)}`;
/** What a member's host holds: a join its default flow reaches and its other flow, never taken, would also reach. */
const parkedHost = (p: string): string => `<bpmn:exclusiveGateway id="${p}Gate" default="${p}gd" />
        <bpmn:parallelGateway id="${p}Join" />
        ${flow(`${p}gs`, `${p}HStart`, `${p}Gate`)}
        ${flow(`${p}gd`, `${p}Gate`, `${p}Join`)}
        ${never(`${p}gx`, `${p}Gate`, `${p}Join`)}
        ${flow(`${p}gj`, `${p}Join`, `${p}HEnd`)}`;
export const attachedModel = growing("Attached",
  `<bpmn:subProcess id="Spawn">
      ${parallel(members)}
      ${hosted("S", parkedHost("S"))}
    </bpmn:subProcess>`,
  `<bpmn:subProcess id="Cell">
      ${hosted("C", `<bpmn:userTask id="Work" />
        ${flow("cw0", "CHStart", "Work")}
        ${flow("cw1", "Work", "CHEnd")}`)}
    </bpmn:subProcess>`);

/**
 * A Parallel Gateway with `n` outgoing flows to one End Event: the start command's closure queues `n` tokens in one
 * micro-step and runs `n` more, so the token queue holds up to `n` entries while each micro-step reads and writes it.
 */
export const queueModel = (n: number): string => bpmn("Queue", `  <bpmn:process id="Process_Queue" isExecutable="true">
    <bpmn:startEvent id="Start" />
    <bpmn:parallelGateway id="Fork" />
    <bpmn:endEvent id="End" />
    ${flow("q0", "Start", "Fork")}
    ${Array.from({ length: n }, (_, at) => flow(`q${String(at + 1)}`, "Fork", "End")).join("\n    ")}
  </bpmn:process>
`);

/**
 * Members: occurrences of the User Task `Spawn`, one per `Add`, each with its open item; the probe completes the first
 * member, so its command resolves one of N open items of one element by the reference it names.
 */
export const itemsModel = growing("Items", `<bpmn:userTask id="Spawn" />`, `<bpmn:userTask id="Cell" />`);

/**
 * Members: occurrences of the User Task `Spawn`, one per `Add`, each with an input parameter and so a frame, a scope
 * occurrence that holds nothing busy while the task waits and that no idle check completes.
 */
export const framesModel = growing("Frames", `<bpmn:userTask id="Spawn">
      <bpmn:extensionElements><camunda:inputOutput><camunda:inputParameter name="held">1</camunda:inputParameter></camunda:inputOutput></bpmn:extensionElements>
    </bpmn:userTask>`, `<bpmn:userTask id="Cell" />`);

/**
 * Members: Parallel Multi-Instance Sub-Process instances, each holding a Conditional Intermediate Catch Event on the
 * instance's own Property that never becomes true, so the one element `SWait` has an open item in each instance's scope
 * occurrence. The probe writes the Property from the first member's catch: the Sub-Process declares it, so the write
 * belongs to that instance's scope occurrence, whose one item the element index's key range for it finds among the N of
 * the element.
 */
export const elementsModel = growing("Elements",
  `<bpmn:subProcess id="Spawn">
      <bpmn:property id="Property_Own" />
      ${parallel(members)}
      <bpmn:startEvent id="SStart" />
      <bpmn:intermediateCatchEvent id="SWait">
        <bpmn:conditionalEventDefinition camunda:variableName="Property_Own">
          <bpmn:condition xsi:type="bpmn:tFormalExpression">\${Property_Own == 1000}</bpmn:condition>
        </bpmn:conditionalEventDefinition>
      </bpmn:intermediateCatchEvent>
      <bpmn:endEvent id="SEnd" />
      ${flow("s0", "SStart", "SWait")}
      ${flow("s1", "SWait", "SEnd")}
    </bpmn:subProcess>`,
  `<bpmn:userTask id="Cell" />`);

/**
 * Members: occurrences of the User Task `Spawn`, one per `Add`, each with its open item, as `itemsModel`'s; the cell is a
 * Service Task whose effect the probe fails, so its item becomes an incident beside N open items of other occurrences.
 */
export const rekindModel = growing("Rekind", `<bpmn:userTask id="Spawn" />`,
  `<bpmn:serviceTask id="Cell" implementation="urn:bpmn-lean:effect:probe-v1" camunda:delegateExpression="\${bpmnLeanEffectHandler}" />`);

/**
 * Members: occurrences of the User Task `Spawn`, one per `Add`, each with its open item, as `itemsModel`'s, so the process
 * root holds N positions of one element. The cell's completion reaches an Inclusive Gateway whose other incoming flow
 * leaves the User Task `Rival`, which stays open: the join reads the root's positions to find whether one can still reach
 * that flow, and N positions are two keys of the reach index.
 */
export const reachModel = growing("Reach", `<bpmn:userTask id="Spawn" />`, `<bpmn:userTask id="Cell" />`, "",
  `<bpmn:inclusiveGateway id="Join" />
    <bpmn:endEvent id="CellEnd" />
    <bpmn:userTask id="Rival" />
    ${flow("g4", "Cell", "Join")}
    ${flow("g7", "Split", "Rival")}
    ${flow("g8", "Rival", "Join")}
    ${flow("g9", "Join", "CellEnd")}`);

/**
 * Members: compensation records retained in the process root, one per `Add`, each of a completed Sub-Process `Spawn`
 * holding a compensable Task whose handler never runs (a Sub-Process, as an association must follow its flow elements). The cell is a Sub-Process waiting at `CWork`; the probe completes it, so the cell
 * completes and is left: the completion reads the records retained in the cell (`completed`) and the clearing and the
 * leaving drop them (`FeatureSlots.clear`, `State.leaveScope`), each by the retained-record index, among N records of
 * the root.
 */
export const retainedModel = growing("Retained",
  `<bpmn:subProcess id="Spawn">
      <bpmn:startEvent id="SStart" />
      <bpmn:task id="SDo" />
      <bpmn:endEvent id="SEnd" />
      <bpmn:boundaryEvent id="SDoUndo" attachedToRef="SDo"><bpmn:compensateEventDefinition /></bpmn:boundaryEvent>
      <bpmn:task id="SUndo" isForCompensation="true" />
      ${flow("s0", "SStart", "SDo")}
      ${flow("s1", "SDo", "SEnd")}
      <bpmn:association id="SDoHandler" associationDirection="One" sourceRef="SDoUndo" targetRef="SUndo" />
    </bpmn:subProcess>`,
  `<bpmn:subProcess id="Cell">
      <bpmn:startEvent id="CStart" />
      <bpmn:userTask id="CWork" />
      <bpmn:endEvent id="CEnd" />
      ${flow("c0", "CStart", "CWork")}
      ${flow("c1", "CWork", "CEnd")}
    </bpmn:subProcess>`);
