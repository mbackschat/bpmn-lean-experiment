/**
 * A Data Association end the reader carries is an item the program declares. A Data Store persists beyond the Process
 * (BPMN 2.0.2 §10.4.2, `BPMN-2.0.2.md:6397-6399`), so no end of an association may reach the instance's variables by the
 * id of a Data Store or of a Data Store Reference: an end the program does not declare passes admission
 * (`Kernel.Admission.Data.itemReference` admits an undeclared name), and the kernel would run the association as a
 * variable of that name. Every such end is declared with the Data Store it stands for (`ItemDecl.dataStore`), the root
 * Data Store's identifier or none for a reference that names none, which admission refuses (`data.store`).
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { kernelProfileOptions, readKernelProgram } from "@bpmn-lean/bpmn-source";
import type { KernelRead } from "@bpmn-lean/bpmn-source";

type Json = Record<string, any>;

const definitions = (roots: string, body: string): string => `<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" id="D" targetNamespace="urn:t">
${roots}<bpmn:process id="P" isExecutable="true">${body}</bpmn:process></bpmn:definitions>`;

/** `S -> W -> R -> E`: `W` writes `end` through a Data Output Association and `R` reads it through a Data Input Association. */
const through = (roots: string, declaration: string, end: string): string => definitions(roots, `${declaration}
  <bpmn:startEvent id="S"/>
  <bpmn:userTask id="W"><bpmn:ioSpecification><bpmn:dataOutput id="WOut"/><bpmn:inputSet/>
    <bpmn:outputSet><bpmn:dataOutputRefs>WOut</bpmn:dataOutputRefs></bpmn:outputSet></bpmn:ioSpecification>
    <bpmn:dataOutputAssociation><bpmn:sourceRef>WOut</bpmn:sourceRef><bpmn:targetRef>${end}</bpmn:targetRef></bpmn:dataOutputAssociation></bpmn:userTask>
  <bpmn:userTask id="R"><bpmn:ioSpecification><bpmn:dataInput id="RIn"/><bpmn:inputSet><bpmn:dataInputRefs>RIn</bpmn:dataInputRefs></bpmn:inputSet><bpmn:outputSet/></bpmn:ioSpecification>
    <bpmn:dataInputAssociation><bpmn:sourceRef>${end}</bpmn:sourceRef><bpmn:targetRef>RIn</bpmn:targetRef></bpmn:dataInputAssociation></bpmn:userTask>
  <bpmn:endEvent id="E"/>
  <bpmn:sequenceFlow id="f1" sourceRef="S" targetRef="W"/><bpmn:sequenceFlow id="f2" sourceRef="W" targetRef="R"/>
  <bpmn:sequenceFlow id="f3" sourceRef="R" targetRef="E"/>`);

const read = (xml: string): Promise<KernelRead> => readKernelProgram({
  bytes: new TextEncoder().encode(xml),
  overlay: null,
  profile: "any-profile",
  limits: { maxBytes: 1 << 20, parserDeadlineMs: 2_000 },
}, kernelProfileOptions([]));

/** Every name the program's Data Associations end at, the Data Inputs and Outputs of the tasks excluded. */
function associationEnds(program: Json): string[] {
  const names = new Set<string>();
  for (const entry of program.elements) {
    const envelope = (Object.values(entry)[0] as Json).payload?.envelope as Json | undefined;
    for (const mapping of [...(envelope?.inputs ?? []), ...(envelope?.outputs ?? [])] as Json[]) {
      if (mapping.dialect !== "dataAssociation") continue;
      for (const name of [mapping.target, ...mapping.sources] as string[]) if (!/^(WOut|RIn)$/.test(name)) names.add(name);
    }
  }
  return [...names];
}

const stores: ReadonlyArray<readonly [string, string, string, string | null]> = [
  ["a Data Store Reference that references no Data Store", "", `<bpmn:dataStoreReference id="Store"/>`, null],
  ["a Data Store Reference that references a Data Store", `<bpmn:dataStore id="Db"/>`,
    `<bpmn:dataStoreReference id="Store" dataStoreRef="Db"/>`, "Db"],
  ["a Data Store", `<bpmn:dataStore id="Store"/>`, "", "Store"],
];

for (const [description, roots, declaration, store] of stores) {
  test(`a Data Association ending at ${description} is read with its end declared as that Data Store`, async () => {
    const result = await read(through(roots, declaration, "Store"));
    assert.equal(result.kind, "read", JSON.stringify(result));
    const program = (result as Extract<KernelRead, { kind: "read" }>).program as Json;
    assert.deepEqual(associationEnds(program), ["Store"]);
    const declared = (program.declarations as Json[]).find((decl) => decl.id === "Store");
    assert.deepEqual(declared?.dataStore, { store },
      `Store is read as a variable name the program does not declare as a Data Store: ${JSON.stringify(declared)}`);
  });
}

const controls: ReadonlyArray<readonly [string, string, boolean]> = [
  ["a Data Object", `<bpmn:dataObject id="Obj"/><bpmn:dataObjectReference id="Ref" dataObjectRef="Obj"/>`, false],
  ["a Data Object Reference that references no Data Object", `<bpmn:dataObjectReference id="Ref"/>`, true],
];

for (const [description, declaration, unbound] of controls) {
  test(`a Data Association ending at ${description} is read with its end declared`, async () => {
    const result = await read(through("", declaration, "Ref"));
    assert.equal(result.kind, "read", JSON.stringify(result));
    const program = (result as Extract<KernelRead, { kind: "read" }>).program as Json;
    const [end] = associationEnds(program);
    const declared = (program.declarations as Json[]).find((decl) => decl.id === (unbound ? "Ref" : "Obj"));
    assert.equal(end, unbound ? "Ref" : "Obj");
    assert.equal(declared?.unboundReference, unbound);
    assert.equal(declared?.dataStore, null);
  });
}

test("a Data Store Reference to a Data Store that no Data Association or loop names declares nothing", async () => {
  const result = await read(definitions(`<bpmn:dataStore id="Db"/>`, `<bpmn:dataStoreReference id="Store" dataStoreRef="Db"/>
  <bpmn:startEvent id="S"/><bpmn:endEvent id="E"/><bpmn:sequenceFlow id="f1" sourceRef="S" targetRef="E"/>`));
  assert.equal(result.kind, "read", JSON.stringify(result));
  assert.deepEqual(((result as Extract<KernelRead, { kind: "read" }>).program as Json).declarations, []);
});
