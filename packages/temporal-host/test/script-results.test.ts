/**
 * The differential's recorded Script results (`withScriptResults`): each Script effect a committed input opens is
 * evaluated once over its committed arguments and answered by an `effectResult` input right after that input, so a
 * result that opens the next Script is answered in turn, and a run that opens no Script keeps its inputs. The
 * profile writes an undeclared result variable at the instance root (CIB-EXT-0007) and runs the fixed schedule
 * (CIB-OP-0016), as the cibseven profiles do.
 */
import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { test } from "node:test";

import { assembleProgram, kernelProfileOptions, readKernelProgram, type KernelJson } from "@bpmn-lean/bpmn-source";

const { withScriptResults } = await import(new URL("../dist/script-results.js", import.meta.url).href) as
  typeof import("../src/script-results.ts");

const options = { timeoutMs: 200 };

async function program(body: string, relationships: readonly string[] = ["CIB-EXT-0007", "CIB-OP-0016"]): Promise<never> {
  const xml = `<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:camunda="http://camunda.org/schema/1.0/bpmn" id="D" targetNamespace="urn:t">
  <bpmn:process id="P" isExecutable="true">${body}</bpmn:process>
</bpmn:definitions>`;
  const read = await readKernelProgram({
    bytes: new TextEncoder().encode(xml), overlay: null, profile: "cibseven-2.2.0", limits: { maxBytes: 1024 * 1024, parserDeadlineMs: 1_000 },
  }, { ...kernelProfileOptions([...relationships]), scriptTask: "javascript" });
  assert.equal(read.kind, "read");
  return JSON.parse(JSON.stringify(read.kind === "read" ? read.program : null)) as never;
}

const script = (id: string, source: string, result: string) =>
  `<bpmn:scriptTask id="${id}" scriptFormat="javascript" camunda:resultVariable="${result}"><bpmn:script>${source}</bpmn:script></bpmn:scriptTask>`;
const flow = (id: string, source: string, target: string) => `<bpmn:sequenceFlow id="${id}" sourceRef="${source}" targetRef="${target}"/>`;
const start = { kind: "start", commandId: "start", instanceId: "I", variables: [{ name: "price", value: { kind: "string", value: "6" } }] };
const at = (elementId: string) => ({ processInstanceId: "I", elementId, activation: 1 });

test("each Script a committed input reaches is answered right after it, in turn", async () => {
  const json = await program(`<bpmn:startEvent id="S"/>${script("A", "parseInt(price, 10) * 2", "doubled")}${script("B", "doubled + 1", "next")}
    <bpmn:userTask id="W"/><bpmn:endEvent id="E"/>${flow("f1", "S", "A")}${flow("f2", "A", "B")}${flow("f3", "B", "W")}${flow("f4", "W", "E")}`);
  assert.deepEqual((withScriptResults(json, { stimuli: [start] } as never, options) as { stimuli: unknown[] }).stimuli, [
    start,
    { kind: "effectResult", commandId: "script-result:A:1:0:null", occurrence: at("A"),
      outcome: { kind: "success", outputs: [{ name: "doubled", value: { kind: "integer", value: 12 } }] } },
    { kind: "effectResult", commandId: "script-result:B:1:0:null", occurrence: at("B"),
      outcome: { kind: "success", outputs: [{ name: "next", value: { kind: "integer", value: 13 } }] } },
  ]);
});

test("a Script's failed run is answered again for each run its job has left, until its incident opens", async () => {
  // CIB-EXT-0013 opens an incident on a technical failure, after the three runs CIB-CFG-0022 gives the effect's job.
  const json = await program(`<bpmn:startEvent id="S"/>${script("A", "missing()", "doubled")}<bpmn:endEvent id="E"/>
    ${flow("f1", "S", "A")}${flow("f2", "A", "E")}`, ["CIB-CFG-0022", "CIB-EXT-0007", "CIB-EXT-0013", "CIB-OP-0016"]);
  const stimuli = (withScriptResults(json, { stimuli: [start] } as never, options) as { stimuli: { commandId: string }[] }).stimuli;
  assert.deepEqual(stimuli.map((stimulus) => stimulus.commandId),
    ["start", "script-result:A:1:0:null", "script-result:A:1:0:2", "script-result:A:1:0:1"]);
  assert.deepEqual((stimuli.at(-1) as unknown as { outcome: unknown }).outcome, { kind: "technicalFailure", message: "script-error-thrown" },
    "as the host tells the kernel, or its incident would differ between the two");
});

test("a promise that a Script rejects and nobody handles is no error of the process that records the results", async (context) => {
  const json = await program(`<bpmn:startEvent id="S"/>${script("A", "Promise.reject(1); 2", "r")}<bpmn:endEvent id="E"/>${flow("f1", "S", "A")}${flow("f2", "A", "E")}`);
  const errors: unknown[] = [];
  const found = (error: unknown): void => { errors.push(error); };
  process.on("unhandledRejection", found);
  context.after(() => { process.off("unhandledRejection", found); });
  const { stimuli } = withScriptResults(json, { stimuli: [start] } as never, options) as { stimuli: { outcome: unknown }[] };
  assert.deepEqual(stimuli.at(-1)?.outcome, { kind: "success", outputs: [{ name: "r", value: { kind: "integer", value: 2 } }] });
  await new Promise((resolve) => setImmediate(resolve));
  assert.deepEqual(errors, []);
});

// Above one request's bound the host hands a Script the values it names alone (SCRIPT-SEMANTICS-SPEC item 4), so a result
// recorded over every value would be compared with CIB's although no host gives it.
test("a Script beside more text than one request takes is recorded over what the host hands to it", async () => {
  const texts = Array.from({ length: 9 }, (_, index) => ({ name: `t${String(index + 1)}`, value: { kind: "string", value: "x".repeat(8_000) } }));
  const outcome = async (source: string, variables: readonly unknown[]) => {
    const json = await program(`<bpmn:startEvent id="S"/>${script("A", source, "r")}<bpmn:endEvent id="E"/>${flow("f1", "S", "A")}${flow("f2", "A", "E")}`);
    return (withScriptResults(json, { stimuli: [{ ...start, variables }] } as never, options) as { stimuli: { outcome: unknown }[] }).stimuli.at(-1)?.outcome;
  };
  const length = { kind: "success", outputs: [{ name: "r", value: { kind: "integer", value: 8_000 } }] };
  const detour = "var o = Object.prototype; o.__defineGetter__('g', o.valueOf); g['t' + '1'].length";
  assert.deepEqual(await outcome("t1.length", texts), length);
  assert.deepEqual(await outcome(detour, texts.slice(0, 3)), length);
  assert.deepEqual(await outcome(detour, texts), { kind: "unsupported", code: "script-variable-unnamed" });
});

test("a run that opens no Script keeps its inputs", async () => {
  const json = await program(`<bpmn:startEvent id="S"/><bpmn:userTask id="W"/><bpmn:endEvent id="E"/>${flow("f1", "S", "W")}${flow("f2", "W", "E")}`);
  const scenario = { stimuli: [start, { kind: "command", commandId: "done", occurrence: at("W"), action: { kind: "completeUserTask", values: [] } }] };
  assert.deepEqual(withScriptResults(json, scenario as never, options), scenario);
});

// SCRIPT-SEMANTICS-SPEC item 3: one author's identifier names a Script Task in the caller and in each version of the
// called definition the program carries, and the definition the wait runs in tells them apart, also inside a Sub-Process.
test("a Script Task runs its own source in the root and in each called version that uses its identifier", async () => {
  const { bpmn } = JSON.parse(await readFile(new URL("../../../profiles/cibseven-2.2.0/profile.json", import.meta.url), "utf8")) as
    { readonly bpmn: { readonly relationships: Parameters<typeof kernelProfileOptions>[0] } };
  const process = async (attributes: string, body: string): Promise<KernelJson> => {
    const xml = `<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:camunda="http://camunda.org/schema/1.0/bpmn" id="D" targetNamespace="urn:t">
  <bpmn:process ${attributes} isExecutable="true" camunda:historyTimeToLive="P1D">${body}</bpmn:process>
</bpmn:definitions>`;
    const read = await readKernelProgram({
      bytes: new TextEncoder().encode(xml), overlay: null, profile: "cibseven-2.2.0", limits: { maxBytes: 1024 * 1024, parserDeadlineMs: 1_000 },
    }, kernelProfileOptions(bpmn.relationships));
    return read.kind === "read" ? JSON.parse(JSON.stringify(read.program)) as KernelJson : assert.fail(read.code);
  };
  const own = (source: string) => `<bpmn:startEvent id="S"/>${script("T", source, "r")}<bpmn:endEvent id="E"/>${flow("f1", "S", "T")}${flow("f2", "T", "E")}`;
  const call = (id: string, tag: string) =>
    `<bpmn:callActivity id="${id}" calledElement="Callee" camunda:calledElementBinding="versionTag" camunda:calledElementVersionTag="${tag}"/>`;
  const callee = (tag: string, body: string) => process(`id="Callee" camunda:versionTag="${tag}"`, body);
  const programs = [
    await callee("one", own("1")),
    await callee("two", `<bpmn:startEvent id="S0"/><bpmn:subProcess id="Sub">${own("2")}</bpmn:subProcess><bpmn:endEvent id="E0"/>
      ${flow("g1", "S0", "Sub")}${flow("g2", "Sub", "E0")}`),
    await process('id="P"', `<bpmn:startEvent id="S"/>${call("One", "one")}${call("Two", "two")}${script("T", "0", "r")}<bpmn:endEvent id="E"/>
      ${flow("f1", "S", "One")}${flow("f2", "One", "Two")}${flow("f3", "Two", "T")}${flow("f4", "T", "E")}`),
  ];
  const assembled = assembleProgram(programs.map((program, index) => ({ deploymentId: index + 1, program })), 3);
  const { stimuli } = withScriptResults(JSON.parse(JSON.stringify(assembled)) as never, { stimuli: [start] } as never, options) as
    { stimuli: { occurrence: { processInstanceId: string }; outcome: { outputs: { value: unknown }[] } }[] };
  assert.deepEqual(stimuli.slice(1).map(({ occurrence, outcome }) => [occurrence.processInstanceId, outcome.outputs[0]?.value]), [
    ["call:1:I:3:One:1", { kind: "integer", value: 1 }],
    ["call:1:I:3:Two:1", { kind: "integer", value: 2 }],
    ["I", { kind: "integer", value: 0 }],
  ]);
});
