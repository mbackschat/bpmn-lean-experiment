/**
 * The harness the seeded-mutation tests share (`flow-`, `scope-` and `route-witness-mutations.test.ts`): it loads one
 * retained witness, runs its stimuli through `step` as `run.ts`'s scenario runner does, and compares the run with the
 * retained CIB evidence. A mutation changes what the run applies, never the kernel's modules: its hooks, the decoded
 * program, or the state a committed input left (`surgery`). The registered kernel is the empty mutation.
 */
import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import path from "node:path";

import {
  ComparisonKind,
  DifferentialTarget,
  compareTargetResults,
  disagreementLocation,
  foldSynchronousEffects,
} from "@bpmn-lean/differential";
// guard-exception(16): harness: the seeded mutation tests load and run the witnesses through this module; the registered
// hooks' runs are corpus scenarios the behavior oracle pairs.
import { FailureTag, recorded, decodeProgram, failureCode, failureName, hooks, observationJson, restoreIndexes, step, stimulusFromJson } from "@bpmn-lean/kernel";
import type { Failure, Program, State } from "@bpmn-lean/kernel";

import { projectRoot } from "./pipeline-target-support.ts";
import { readSourceFor } from "./scenario-discovery.ts";
import type { CanonicalResult, ScenarioDocument } from "./scenario-discovery.ts";

export type Hooks = typeof hooks;
export type Json = Record<string, any>;
/** Rewrites the state a committed input left; `before` is the state the input started from. */
export type Surgery = (commandId: string, before: State | null, after: State) => State;
/** What a run applies: hooks, a rewrite of the decoded program, and a rewrite of each committed state. */
export type Mutant = Readonly<{ hooks?: Hooks; program?: (program: Program) => Program; surgery?: Surgery }>;

export type Witness = Readonly<{
  label: string;
  program: Program;
  stimuli: ReadonlyArray<readonly [string, unknown]>;
  evidence: CanonicalResult;
  synchronousAfter: ReadonlySet<string>;
  effectInputs: ReadonlySet<string>;
}>;

export async function witness(directory: string, name: string): Promise<Witness> {
  const base = path.join("scenarios/open-rows", directory, name);
  const scenario = JSON.parse(await readFile(path.join(projectRoot, `${base}.scenario.json`), "utf8")) as ScenarioDocument;
  const stimuli = scenario.stimuli as ReadonlyArray<Json>;
  const evidence = JSON.parse(await readFile(path.join(projectRoot, `${base}.cibseven-evidence.json`), "utf8")) as Json;
  const read = await readSourceFor(`${base}.scenario.json`, scenario.bpmn, scenario.profile);
  assert.equal(read.kind, "read", JSON.stringify(read));
  const decoded = decodeProgram((read as Extract<typeof read, { kind: "read" }>).program);
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  return {
    label: `${directory}/${name}`,
    program: decoded.value,
    stimuli: stimuli.map((stimulus) => {
      const parsed = stimulusFromJson(stimulus);
      assert.ok(parsed.ok, parsed.ok ? "" : parsed.refusal);
      return parsed.value;
    }),
    evidence: evidence["result"] as CanonicalResult,
    synchronousAfter: new Set(((evidence["producerObservations"]?.["mappingExecutions"] ?? []) as Json[])
      .map((run) => run["afterCommandId"] as string)),
    effectInputs: new Set(stimuli.filter((stimulus) => stimulus["kind"] === "effectResult")
      .map((stimulus) => stimulus["commandId"] as string)),
  };
}

/** The canonical result of `run.ts`'s scenario runner under `mutant`. */
export function run(subject: Witness, mutant: Mutant): CanonicalResult {
  const program = mutant.program === undefined ? subject.program : mutant.program(subject.program);
  const trace: Json[] = [{ kind: "deployment", outcome: "committed" }];
  let state: State | null = null;
  let shown: Json[] = [];
  let outcome = "committed";
  for (const [index, [commandId, input]] of subject.stimuli.entries()) {
    const stepped = step(mutant.hooks ?? hooks, program, state, input as Parameters<typeof step>[3]);
    let failure: Failure;
    if (stepped.ok) {
      // A surgery edits the busy index's content fields by hand; recounting keeps idleness (`State.idle`) reading them.
      const next: State = mutant.surgery === undefined ? stepped.value : restoreIndexes(mutant.surgery(commandId, state, stepped.value));
      // As the runner does, a committed state whose observation fails fails its input.
      const observed = observationJson(program, next);
      if (observed.ok) {
        state = next;
        shown = [observed.value as Json];
        trace.push({ kind: "command", commandId, outcome: "committed" }, ...shown);
        continue;
      }
      failure = observed.failure;
    } else failure = stepped.failure;
    const record = recorded(failure);
    if (!record.ok) throw new Error(record.error);
    trace.push({ kind: "command", commandId, outcome: failureName(record.value), code: failureCode(record.value) }, ...shown);
    if (record.value.tag !== FailureTag.Rejected || index === subject.stimuli.length - 1) {
      outcome = failureName(record.value);
      break;
    }
  }
  return JSON.parse(JSON.stringify({ outcome: { kind: "semantic", outcome }, trace })) as CanonicalResult;
}

function compare(subject: Witness, mutant: Mutant) {
  const folded = foldSynchronousEffects(run(subject, mutant), subject.evidence, {
    synchronousAfter: subject.synchronousAfter,
    effectInputs: subject.effectInputs,
  });
  return compareTargetResults(
    { target: DifferentialTarget.RetainedCibEvidence, result: subject.evidence },
    [{ target: DifferentialTarget.KernelTs, result: folded }],
  );
}

/** Whether the run under `mutant` agrees with the retained evidence; a refused comparison counts as no agreement. */
export function agrees(subject: Witness, mutant: Mutant): boolean {
  return compare(subject, mutant).kind === ComparisonKind.Agreement;
}

/** Where the retained evidence and the run under `mutant` first differ, `null` when they agree; a refused comparison fails. */
export function firstDifference(subject: Witness, mutant: Mutant): string | null {
  const comparison = compare(subject, mutant);
  if (comparison.kind === ComparisonKind.Refused) assert.fail(`${subject.label}: ${JSON.stringify(comparison)}`);
  return comparison.kind === ComparisonKind.Agreement ? null : disagreementLocation(comparison.disagreement);
}
