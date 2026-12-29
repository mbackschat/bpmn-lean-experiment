/**
 * What an engine registers for a caller (`programWithCalled`: the newest called processes and what they carry) binds in the
 * kernel as the program the harness assembles from every version (`assembleProgram`), and its stamps are those
 * `Kernel.Population.deploy` gives. Every deployment of a population is registered in both forms, and an instance of each runs to
 * its end: every process waits once before it calls, and its wait publishes the definition its Call was bound to (PC-SCOPE-03, CIB-INT-0034).
 */
import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { test } from "node:test";

import { assembleProgram, kernelProfileOptions, openCalls, programWithCalled, readKernelProgram } from "@bpmn-lean/bpmn-source";
import type { AssemblyDeployment, KernelJson, RegisteredProgram } from "@bpmn-lean/bpmn-source";
// guard-exception(16): harness: the subject is the reader package's two assemblies, which Lean has not; the kernel only judges
// that they run alike, and its own deploy and runs of assembled programs are paired by the population scenarios.
import {
  DeploymentOutcomeTag, decodeProgram, deploy, hooks, hostView, hostViewJson, step, stimulusFromJson, type Deployment, type Program, type State,
} from "@bpmn-lean/kernel";
// guard-exception(16): harness: the admission both assembled forms pass before they are compared
import { admit } from "@bpmn-lean/kernel/admission";
import type { HostView } from "@bpmn-lean/temporal-host/host";

/** Under the CIB profile a Call's text is the key; the standards reading, with no relation selected, takes it as a QName. */
const byKey = (JSON.parse(await readFile(new URL("../../../profiles/cibseven-2.2.0/profile.json", import.meta.url), "utf8")) as
  Readonly<{ bpmn: Readonly<{ relationships: readonly string[] }> }>).bpmn.relationships;

const definitions = (namespace: string, processes: readonly string[]): string => `<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:camunda="http://camunda.org/schema/1.0/bpmn"
  xmlns:a="urn:a" xmlns:b="urn:b" id="D" targetNamespace="${namespace}">${processes.join("")}</bpmn:definitions>`;
/** `key` waits in a User Task and then calls each of `called`, one after the other. */
const process = (key: string, ...called: readonly string[]): string => {
  const nodes = [`<bpmn:startEvent id="S"/>`, `<bpmn:userTask id="Wait"/>`,
    ...called.map((target, index) => `<bpmn:callActivity id="Call${String(index + 1)}" calledElement="${target}"/>`), `<bpmn:endEvent id="E"/>`]
    .map((node) => node.replace(/id="(\w+)"/u, `id="${key}_$1"`));
  const ids = nodes.map((node) => /id="(\w+)"/u.exec(node)![1]!);
  return `<bpmn:process id="${key}" isExecutable="true">${nodes.join("")}${ids.slice(1).map((target, index) =>
    `<bpmn:sequenceFlow id="${key}_f${String(index)}" sourceRef="${ids[index]!}" targetRef="${target}"/>`).join("")}</bpmn:process>`;
};

type Document = Readonly<{ namespace?: string; processes: readonly string[] }>;
/** CIB deploys no process without a time to live. */
const living = (process: string): string => process.replace(`isExecutable="true"`, `isExecutable="true" camunda:historyTimeToLive="P1D"`);

const decoded = (program: KernelJson): Program => {
  const read = decodeProgram(program);
  assert.ok(read.ok, JSON.stringify(read));
  return read.value;
};

/** Each process an instance of `program` waits in, in the order it does, by its definition; the root process has none of its own. */
function visited(program: Program): string[] {
  const definitions: string[] = [];
  let state: State | null = null;
  const take = (stimulus: Readonly<Record<string, unknown>>): void => {
    const input = stimulusFromJson(stimulus);
    assert.ok(input.ok, JSON.stringify(stimulus));
    const stepped = step(hooks, program, state, input.value[1]);
    assert.ok(stepped.ok, stepped.ok ? "" : JSON.stringify(stepped.failure));
    state = stepped.value;
  };
  take({ kind: "start", commandId: "start", instanceId: "I", variables: [] });
  // Every wait is a User Task that is completed once, so an instance that still runs after this many is no test's.
  for (let turn = 0; turn < 20; turn += 1) {
    const { status, openWaits } = hostViewJson(hostView(program, state!)) as unknown as HostView;
    if (status !== "running") return definitions;
    const [wait, ...others] = openWaits;
    assert.ok(wait !== undefined && others.length === 0);
    const definition = (wait.definition ?? null) as Readonly<{ key: string; version: number; deployment: number }> | null;
    definitions.push(definition === null ? "root" : `${definition.key} ${String(definition.version)} of ${String(definition.deployment)}`);
    take({ kind: "command", commandId: `complete-${String(turn)}`, occurrence: wait.id, action: { kind: "completeUserTask", values: [] } });
  }
  throw new Error("the instance never ended");
}

const reference = { sourceId: "test", sourceSha256: "", overlay: null, profile: "any-profile" } as const;

/** Registers `documents` in order in both forms and answers what an instance of the last visits. */
async function registeredAlike(documents: readonly Document[], relations: readonly string[]): Promise<string[]> {
  const own: AssemblyDeployment[] = [];
  const chosen: { registry: Deployment[]; programs: RegisteredProgram[] } = { registry: [], programs: [] };
  const every: Deployment[] = [];
  let last: string[] = [];
  for (const [index, { namespace = "urn:a", processes }] of documents.entries()) {
    const deploymentId = index + 1;
    const read = await readKernelProgram({ bytes: new TextEncoder().encode(definitions(namespace, relations.length === 0 ? processes : processes.map(living))), overlay: null, profile: "any-profile",
      limits: { maxBytes: 1 << 20, parserDeadlineMs: 2_000 } }, kernelProfileOptions([...relations]));
    assert.ok(read.kind === "read", JSON.stringify(read));
    own.push({ deploymentId, program: read.program });
    const [fullResult, full] = deploy(admit, every, [], deploymentId, "full", reference, decoded(assembleProgram(own, deploymentId)), 0);
    assert.ok(full !== null, JSON.stringify(fullResult));
    every.push(full);

    const newest = openCalls(read.program).flatMap(({ key }) => chosen.programs.filter(({ versions }) => versions.some(([held]) => held === key)).slice(-1));
    const answer = programWithCalled(read.program, { deploymentId, versions: full.versions }, [...new Set(newest)]);
    assert.ok("program" in answer, JSON.stringify(answer));
    const [result, slim] = deploy(admit, chosen.registry, [], deploymentId, "slim", reference, decoded(answer.program), 0);
    assert.equal(result.outcome.tag, DeploymentOutcomeTag.Deployed, JSON.stringify(result));
    assert.ok(slim !== null);
    chosen.registry.push(slim);
    chosen.programs.push({ deploymentId, versions: slim.versions, program: answer.program });
    // `deploy` changes nothing in a program that has open Calls: it was sent with the stamps it takes.
    if (openCalls(read.program).length > 0) assert.equal(JSON.stringify(slim.program), JSON.stringify(decoded(answer.program)));

    last = visited(slim.program);
    assert.deepEqual(last, visited(full.program));
  }
  return last;
}

test("a chain, a corrected end of it and a caller of both bind as in the program with every version", async () => {
  assert.deepEqual(await registeredAlike([
    { processes: [process("Score")] },
    { processes: [process("Check", "Score")] },
    { processes: [process("Score")] },
    { processes: [process("Order", "Check", "Score")] },
    { processes: [process("Check", "Score")] },
    { processes: [process("Order", "Check", "Score")] },
  ], byKey), ["root", "Check 2 of 5", "Score 2 of 3", "Score 2 of 3"]);
});

test("called processes that carry two versions of a third each keep their own", async () => {
  assert.deepEqual(await registeredAlike([
    { processes: [process("Score")] },
    { processes: [process("Check", "Score")] },
    { processes: [process("Score")] },
    { processes: [process("Bill", "Score")] },
    { processes: [process("Order", "Check", "Bill")] },
  ], byKey), ["root", "Check 1 of 2", "Score 1 of 1", "Bill 1 of 4", "Score 2 of 3"]);
});

test("a file of two processes counts for both keys, and its own process stands before a registered one", async () => {
  assert.deepEqual(await registeredAlike([
    { processes: [process("Inner")] },
    { processes: [process("Check", "Inner"), process("Inner")] },
    { processes: [process("Inner")] },
    { processes: [process("Order", "Check", "Inner")] },
  ], byKey), ["root", "Check 1 of 2", "Inner 2 of 2", "Inner 3 of 3"]);
});

test("under QName resolution a caller of a process of its own key in another namespace binds the registered one", async () => {
  assert.deepEqual(await registeredAlike([
    { namespace: "urn:b", processes: [process("Check")] },
    { namespace: "urn:a", processes: [process("Order", "b:Check"), process("Check")] },
  ], []), ["root", "Check 1 of 1"]);
});
