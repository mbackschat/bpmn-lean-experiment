/**
 * KD4's corpus guard: admission's closure walk, an untrusted search, and the walk checker, which reads the rules of
 * `Kernel.Laws.Flow.Walked` (`closureChecked`), state the same relation on every model admission admits. Admission
 * refuses a closure the checker rejects (`flow.concurrentInterference`), so a drift between the two is silent
 * over-refusal, never unsoundness, and only this guard notices it. Every unit start of an admitted program is walked,
 * entering and completing each element and firing each boundary, along `closureReach`'s ascending walk, whose rules
 * include every rule a branch walk takes: the retained corpus (every source a discovered scenario binds, under its
 * profile) and the third-party model census (`docs/THIRD-PARTY-MODEL-CENSUS-LEDGER.md`, 109 models read
 * as shipped from the registered checkouts, under every catalog profile).
 */
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readFileSync, readdirSync } from "node:fs";
import path from "node:path";
import { test } from "node:test";

import { readKernelProgram } from "@bpmn-lean/bpmn-source";
import {
  elementEnvelope, elementHeader, type Program,
} from "@bpmn-lean/kernel";
import { VisitTag, closureChecked, closureReach, type Closure, type Visit } from "@bpmn-lean/kernel/admission";

import { externalRoot } from "../../../scripts/external-root.ts";
import { kernelAdmittedProgram, profileKernelOptions } from "./kernel-program.ts";
import { projectRoot } from "./pipeline-target-support.ts";
import { DiscoveredKind, discoverScenarios, readSourceFor } from "./scenario-discovery.ts";

/** A search's answer for the walk from `begun`: the visits it took, the Calls it entered and the raises it followed. */
type Search = (program: Program, begun: readonly Visit[]) => Closure;

const admissionSearch: Search = (program, begun) => closureReach(program, begun);

/** Every unit start of `program`: entering and completing each element, firing each boundary. */
function unitStarts(program: Program): Visit[] {
  return program.elements.flatMap((element): Visit[] => [
    { tag: VisitTag.Enters, element },
    { tag: VisitTag.Completes, element },
    ...(elementEnvelope(element)?.boundaries ?? []).map((boundary): Visit => ({ tag: VisitTag.Fires, boundary })),
  ]);
}

function describe(visit: Visit): string {
  return `${visit.tag} ${visit.tag === VisitTag.Fires ? visit.boundary.id : elementHeader(visit.element).id}`;
}

/** The unit starts of `program` whose answer from `search` the checker rejects. */
function walkDrift(program: Program, search: Search): string[] {
  return unitStarts(program).filter((start) => {
    return !closureChecked(program, [start], search(program, [start]));
  }).map(describe);
}

type Admitted = Readonly<{ name: string; program: Program }>;

/** The program of every discovered scenario source admission admits under the scenario's profile, once per source. */
async function readRetainedPrograms(): Promise<Admitted[]> {
  const seen = new Set<string>();
  const found: Admitted[] = [];
  for (const scenario of await discoverScenarios()) {
    const sources = scenario.kind === DiscoveredKind.Scenario ? [scenario.document.bpmn] : scenario.document.definitions.map(({ bpmn }) => bpmn);
    for (const source of sources) {
      const key = `${scenario.document.profile}\0${source.relativePath}\0${source.sha256}\0${source.sourceOverlay?.sha256 ?? ""}`;
      if (seen.has(key)) continue;
      seen.add(key);
      const admitted = kernelAdmittedProgram(await readSourceFor(scenario.relativePath, source, scenario.document.profile));
      if (admitted.status === "accepted") found.push({ name: `${source.relativePath} (${scenario.document.profile})`, program: admitted.program });
    }
  }
  return found;
}

/** The `.bpmn` files under `root`, by the census's selection rule: none under a directory `skip` names. */
function bpmnFiles(root: string, skip: ReadonlySet<string>): string[] {
  return readdirSync(root, { withFileTypes: true, recursive: true })
    .filter((entry) => entry.isFile() && entry.name.endsWith(".bpmn"))
    .map((entry) => path.join(entry.parentPath, entry.name))
    .filter((file) => !path.relative(root, file).split(path.sep).some((segment) => skip.has(segment)))
    .sort();
}

/** The census's 109 models, as its ledger selects them from the two registered checkouts. */
function censusModels(): string[] {
  const camunda = bpmnFiles(path.join(externalRoot, "camunda/camunda-bpm-examples"), new Set([".git"]));
  const cib = bpmnFiles(path.join(externalRoot, "cibseven/cibseven"), new Set([".git", "test", "node_modules"]));
  assert.equal(camunda.length, 54, "the census's Camunda examples");
  assert.equal(cib.length, 55, "the census's CIB Seven models");
  return [...camunda, ...cib];
}

const profiles = readdirSync(path.join(projectRoot, "profiles"), { withFileTypes: true })
  .filter((entry) => entry.isDirectory()).map((entry) => entry.name).sort();

/** The program of every census model admission admits as shipped, one file per deployment, under every catalog profile. */
async function censusPrograms(): Promise<Admitted[]> {
  const found: Admitted[] = [];
  for (const file of censusModels()) {
    const bytes = readFileSync(file);
    const expectedSha256 = createHash("sha256").update(bytes).digest("hex");
    for (const profile of profiles) {
      const read = await readKernelProgram({
        bytes, expectedSha256, overlay: null, profile, limits: { maxBytes: 4_000_000, parserDeadlineMs: 20_000 },
      }, profileKernelOptions(profile));
      const admitted = kernelAdmittedProgram(read);
      if (admitted.status === "accepted") found.push({ name: `${path.relative(externalRoot, file)} (${profile})`, program: admitted.program });
    }
  }
  return found;
}

const retained = readRetainedPrograms();

function driftReport(programs: readonly Admitted[], search: Search): string[] {
  return programs.flatMap(({ name, program }) => walkDrift(program, search).map((start) => `${name}: ${start}`));
}

test("the walk checker accepts the closure walk's answer on every admitted model of the retained corpus", async () => {
  const programs = await retained;
  assert.ok(programs.length > 0);
  assert.deepEqual(driftReport(programs, admissionSearch), []);
});

test("the walk checker accepts the closure walk's answer on every admitted model of the third-party census", async () => {
  const programs = await censusPrograms();
  assert.ok(programs.length > 0);
  assert.deepEqual(driftReport(programs, admissionSearch), []);
});

// The planted drift: a search that no longer lets a raise pass its host, a rule `Reaches` keeps (`Catcher`), as a search
// whose reading of a catcher drifted from the law's would. The guard must name it on the retained corpus.
test("names a search that drifts from the walk's rules", async () => {
  const drifted: Search = (program, begun) => {
    const found = admissionSearch(program, begun);
    return { ...found, taken: found.taken.filter(([visit]) => visit.tag !== VisitTag.Passes) };
  };
  const programs = await retained;
  const report = driftReport(programs, drifted);
  assert.ok(report.length > 0, "a search that drops every passed host is reported");
  assert.ok(report.every((line) => / (enters|completes|fires) /u.test(line)));
});
