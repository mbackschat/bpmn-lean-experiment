import assert from "node:assert/strict";
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { test } from "node:test";

import {
  classify,
  duplicateNameFindings,
  kernelManifestFindings,
  featureFileFindings,
  importCycleFindings,
  Layer,
  layeringFindings,
  lawsFindings,
  leanModules,
  pairingFindings,
  profileLiteralFindings,
  readerKernelFindings,
  shapeFindings,
  typeScriptModules,
  type Module,
} from "./kernel-structure.ts";

test("the Lean kernel follows the layer table", () => {
  assert.deepEqual(layeringFindings(leanModules(), (name) => name === "Kernel" || name.startsWith("Kernel.")), []);
});

test("the TypeScript kernel's imports are acyclic", () => {
  assert.deepEqual(importCycleFindings(typeScriptModules()), []);
});

test("guard 4 fails an import cycle within a layer, a type-only one and a self-import included, and passes a chain", () => {
  const module = (name: string, imports: string[]): Module => ({ name, layer: Layer.State, family: "state", file: `${name}.ts`, imports });
  assert.deepEqual(importCycleFindings([
    module("state", ["state/slots", "node:fs"]), module("state/slots", ["state/issue"]), module("state/issue", ["state"]),
    module("state/key", ["state/key"]), module("state/tree", ["state/key"]), module("il/types", []),
  ]), ["import cycle: state -> state/issue -> state/slots", "import cycle: state/key"]);
  const root = mkdtempSync(path.join(tmpdir(), "import-cycle-"));
  try {
    mkdirSync(path.join(root, "packages", "kernel", "src", "state"), { recursive: true });
    writeFileSync(path.join(root, "packages", "kernel", "src", "state.ts"), 'import { slot } from "./state/slots.js";\nexport const s = slot;\n');
    writeFileSync(path.join(root, "packages", "kernel", "src", "state", "slots.ts"), 'import type { State } from "../state.js";\nexport const slot = 1;\n');
    assert.deepEqual(importCycleFindings(typeScriptModules(root)), ["import cycle: state -> state/slots"]);
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
});

test("the TypeScript kernel follows the layer table", () => {
  assert.deepEqual(layeringFindings(typeScriptModules(), (name) => !name.startsWith("node:") && !name.startsWith("@") && !name.startsWith("..")), []);
});

test("kernel files stay within the shape and size ceilings", () => {
  assert.deepEqual(shapeFindings(), []);
});

test("every Lean executable module has a TypeScript pair of the same name", () => {
  assert.deepEqual(pairingFindings(), []);
});

test("a definition's short name appears once per language package", () => {
  assert.deepEqual(duplicateNameFindings(), []);
});

test("every feature spans at most three files in each language", () => {
  assert.deepEqual(featureFileFindings(leanModules()), []);
  assert.deepEqual(featureFileFindings(typeScriptModules()), []);
});

test("the feature file limit rejects a fourth file of one feature, counts a sub-feature apart and fails on no features", () => {
  const module = (file: string, family: string): Module => ({ name: file, layer: Layer.Feature, family, file, imports: [] });
  const work = ["Kernel/Feature/Work.lean", "Kernel/Feature/Work/Call.lean", "Kernel/Feature/Work/UserTask.lean"];
  assert.deepEqual(featureFileFindings([...work.map((file) => module(file, "work")), module("Kernel/Feature/Decision.lean", "decision")]), []);
  assert.deepEqual(featureFileFindings([...work, "Kernel/Feature/Work/Effects.lean"].map((file) => module(file, "work"))), [
    "feature work: 4 files, above three (Kernel/Feature/Work.lean, Kernel/Feature/Work/Call.lean, Kernel/Feature/Work/Effects.lean, Kernel/Feature/Work/UserTask.lean)",
  ]);
  assert.notDeepEqual(featureFileFindings([]), []);
});

/** The definitions that make a signal by `made`, each as `file:definition`; `definition` matches a definition's name. */
const makers = (modules: readonly Module[], made: RegExp, definition: RegExp): string[] =>
  modules.filter(({ layer }) => layer !== Layer.Laws && layer !== Layer.Proofs).flatMap(({ file }) => {
    const text = readFileSync(path.join(import.meta.dirname, "..", file), "utf8");
    return [...text.matchAll(made)].map(({ index }) => `${file}:${[...text.slice(0, index).matchAll(definition)].at(-1)?.[1]}`);
  }).sort();

/**
 * The order check reads where a compensation handler stands from the elements that may begin one: throws, Cancel Ends and what
 * an Error exit compensates (`Reading.compensates`, `standsIn` in `admission/flow/closure.ts`). A fourth sender would begin handlers
 * at places it does not know.
 */
test("a compensation is begun by a throw, a caught Cancel and an Error exit alone", () => {
  assert.deepEqual(makers(leanModules(), /(?:[([]|:= |, |Signal)\.compensate (?=\S)/gu, /^(?:@\[[^\]]*\] )?def (?:\w+\.)*(\w+)/gmu), [
    "Kernel/Feature/Propagation.lean:leaveOccurrence", "Kernel/Feature/Propagation/Throws.lean:throwCompensation", "Kernel/State/Removal.lean:failExit"]);
  assert.deepEqual(makers(typeScriptModules(), /tag: SignalTag\.Compensate(?!;)/gu, /^(?:export )?(?:function|const) (\w+)/gmu), [
    "packages/kernel/src/feature/propagation.ts:leaveOccurrence", "packages/kernel/src/feature/propagation/throws.ts:throwCompensation",
    "packages/kernel/src/state/removal.ts:failExit"]);
});

test("no profile identifier appears in the kernel, a boundary package, the differential tests, the CIB runner or the platform but under a cited mark", () => {
  assert.deepEqual(profileLiteralFindings(), []);
});

test("guard 7 reads a boundary package, the differential tests, a testkit and the CIB runner, never a comment or a JSON fixture", () => {
  const root = mkdtempSync(path.join(tmpdir(), "profile-literals-"));
  const write = (file: string, text: string): void => {
    mkdirSync(path.dirname(path.join(root, file)), { recursive: true });
    writeFileSync(path.join(root, file), text);
  };
  try {
    write("profiles/standard/profile.json", '{"id": "standard-1"}\n');
    write("packages/engine-api/src/deploy.ts", 'export const profile = "standard-1";\n');
    write("packages/differential/test/witness-run.ts", "// the standard-1 profile\nexport const p = `standard-1`;\n");
    write("packages/differential/test/fixtures/case.scenario.json", '{"profile": "standard-1"}\n');
    write("packages/temporal-host/testkit/fixture.ts", "export const p = 'standard-1';\n");
    write("runners/cibseven/src/main/java/Profiles.java", 'final class Profiles {\n  // "standard-1"\n  static final String P = "standard-1";\n}\n');
    assert.deepEqual(profileLiteralFindings(root).sort(), [
      "packages/differential/test/witness-run.ts:2: profile identifier standard-1",
      "packages/engine-api/src/deploy.ts:1: profile identifier standard-1",
      "packages/temporal-host/testkit/fixture.ts:1: profile identifier standard-1",
      "runners/cibseven/src/main/java/Profiles.java:3: profile identifier standard-1",
    ]);
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
});

test("guard 7 reads the platform and excuses a literal there only under a mark citing a PLAN stage still to land", () => {
  const root = mkdtempSync(path.join(tmpdir(), "profile-marks-"));
  const write = (file: string, text: string): void => {
    mkdirSync(path.dirname(path.join(root, file)), { recursive: true });
    writeFileSync(path.join(root, file), text);
  };
  const reason = "selects the catalog by profile identity";
  try {
    write("profiles/standard/profile.json", '{"id": "standard-1"}\n');
    write("docs/PLAN.md", [
      "## Mechanism tracks, then rows", "", "| Stage | Content |", "|---|---|", "| K0 core | x |", "| P1 platform | x |", "",
      "## Landed stages", "", "| Stage | Landed |", "|---|---|", "| K0 core shape | 2026-12-06 |", "",
    ].join("\n"));
    write("platform/modules/a/src/unmarked.ts", 'export const p = "standard-1";\n');
    write("platform/modules/a/src/uncited.ts", `// guard-exception(7): ${reason}\nexport const p = "standard-1";\n`);
    write("platform/modules/a/src/unknown.ts", `// guard-exception(7): PLAN P9: ${reason}\nexport const p = "standard-1";\n`);
    write("platform/modules/a/src/landed.ts", `// guard-exception(7): PLAN K0: ${reason}\nexport const p = "standard-1";\n`);
    write("platform/modules/a/src/cited.ts", `// guard-exception(7): PLAN P1: ${reason}\nexport const p = "standard-1";\n`);
    write("platform/apps/web/src/form.tsx", `export const f = <label>\n  {/* guard-exception(7): PLAN P1: ${reason} */}\n  <input placeholder="standard-1" />\n</label>;\n`);
    write("packages/kernel/src/feature/seed.ts", `// guard-exception(7): PLAN P1: ${reason}\nexport const p = "standard-1";\n`);
    assert.deepEqual(profileLiteralFindings(root).sort(), [
      "packages/kernel/src/feature/seed.ts:2: profile identifier standard-1, and the kernel takes no guard-exception(7) mark",
      "platform/modules/a/src/landed.ts:2: profile identifier standard-1, and its guard-exception(7) mark cites PLAN row K0, which has landed",
      'platform/modules/a/src/uncited.ts:2: profile identifier standard-1, and its guard-exception(7) mark is not "PLAN <row>: <reason>"',
      "platform/modules/a/src/unknown.ts:2: profile identifier standard-1, and its guard-exception(7) mark cites PLAN row P9, which PLAN's stage table does not carry",
      "platform/modules/a/src/unmarked.ts:1: profile identifier standard-1",
    ]);
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
});

// The scans must reject what they exist to reject, so each is checked against a minimal violating module set.
test("layering rejects a feature importing another feature, an admission importing state, a foreign import other than the map alias's one, and a dispatch module other than population importing step, and admits a dispatch module importing its own family", () => {
  const module = (name: string, layer: Layer, family: string, imports: string[]): Module =>
    ({ name, layer, family, file: name, imports });
  const modules = [
    module("Kernel.Feature.Work", Layer.Feature, "work", ["Kernel.Feature.Data", "Kernel.Hooks"]),
    module("Kernel.Feature.Data", Layer.Feature, "data", ["Kernel.Hooks"]),
    module("Kernel.Feature.Work.Effects", Layer.Feature, "work", ["Kernel.Feature.Work"]),
    module("Kernel.Admission.Flow", Layer.Admission, "flow", ["Kernel.State", "Lean.Data.Json"]),
    module("Kernel.Hooks", Layer.Hooks, "", ["Kernel.State"]),
    module("Kernel.State", Layer.State, "", []),
    module("Kernel.Step", Layer.Dispatch, "step", ["Kernel.Hooks"]),
    module("Kernel.Population", Layer.Dispatch, "population", ["Kernel.Step", "Kernel.Population.Deploy"]),
    module("Kernel.Population.Deploy", Layer.Dispatch, "population", ["Kernel.Hooks"]),
    module("Kernel.Publish", Layer.Dispatch, "publish", ["Kernel.Step"]),
    { ...module("Kernel.State.Map", Layer.State, "", ["Std.Data.ExtTreeMap", "Std.Data.HashMap"]), file: "Kernel/State/Map.lean" },
    module("Kernel.State.Items", Layer.State, "", ["Std.Data.ExtTreeMap"]),
  ];
  assert.deepEqual(layeringFindings(modules, (name) => name.startsWith("Kernel.")), [
    "Kernel.Feature.Work: feature module imports feature module Kernel.Feature.Data",
    "Kernel.Admission.Flow: admission module imports state module Kernel.State",
    "Kernel.Admission.Flow: imports Lean.Data.Json outside the kernel",
    "Kernel.Publish: dispatch module imports dispatch module Kernel.Step",
    "Kernel/State/Map.lean: imports Std.Data.HashMap outside the kernel",
    "Kernel.State.Items: imports Std.Data.ExtTreeMap outside the kernel",
  ]);
});

test("the TypeScript kernel reaches outside itself only for node: built-ins, in the codec, run and root layers, and its manifest declares no dependency", () => {
  assert.deepEqual(kernelManifestFindings(), []);
  const root = mkdtempSync(path.join(tmpdir(), "kernel-foreign-"));
  try {
    const write = (relative: string, text: string): void => {
      const file = path.join(root, relative);
      mkdirSync(path.dirname(file), { recursive: true });
      writeFileSync(file, text);
    };
    write("packages/kernel/src/il/codec/value.ts", 'import { parse } from \'json-package\';\nimport "./shape.js";\n');
    write("packages/kernel/src/il/codec/shape.ts", 'import { readFileSync } from "node:fs";\n');
    write("packages/kernel/src/run.ts", 'const host = await import("../../temporal-host/src/worker.js");\nexport { x } from "./il/codec/value.js";\n');
    write("packages/kernel/src/state/slots.ts", 'import "reflect-metadata";\nconst os = require("node:os");\nconst lazy = await import(`template-package`);\n');
    write("packages/kernel/src/il/codec/source.ts", 'import { readKernelProgram } from "@bpmn-lean/bpmn-source";\n');
    write("packages/kernel/package.json", JSON.stringify({ name: "@bpmn-lean/kernel", dependencies: { lodash: "1" }, devDependencies: { tsx: "1" } }));
    const isKernel = (name: string): boolean => !name.startsWith("node:") && !name.startsWith("@") && !name.startsWith("..") && !name.includes("package") && !name.includes("metadata");
    assert.deepEqual(layeringFindings(typeScriptModules(root), isKernel).sort(), [
      "packages/kernel/src/il/codec/source.ts: imports @bpmn-lean/bpmn-source, but the TypeScript kernel imports only node: built-ins from outside itself",
      "packages/kernel/src/il/codec/value.ts: imports json-package, but the TypeScript kernel imports only node: built-ins from outside itself",
      "packages/kernel/src/run.ts: imports ../../temporal-host/src/worker, outside packages/kernel/src",
      "packages/kernel/src/state/slots.ts: imports node:os outside the kernel",
      "packages/kernel/src/state/slots.ts: imports reflect-metadata, but the TypeScript kernel imports only node: built-ins from outside itself",
      "packages/kernel/src/state/slots.ts: imports template-package, but the TypeScript kernel imports only node: built-ins from outside itself",
    ]);
    assert.deepEqual(kernelManifestFindings(root), [
      "packages/kernel/package.json: declares dependencies, but the kernel depends on nothing",
      "packages/kernel/package.json: declares devDependencies, but the kernel depends on nothing",
    ]);
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
});

test("the reader imports nothing of the kernel and declares no kernel dependency, so admission stays apart from reading", () => {
  assert.deepEqual(readerKernelFindings(), []);
  const root = mkdtempSync(path.join(tmpdir(), "reader-kernel-"));
  try {
    const write = (relative: string, text: string): void => {
      const file = path.join(root, relative);
      mkdirSync(path.dirname(file), { recursive: true });
      writeFileSync(file, text);
    };
    write("packages/bpmn-source/src/wire.ts", 'import type { Program } from "@bpmn-lean/kernel";\nimport { x } from "./model.js";\n');
    write("packages/bpmn-source/src/kernel-reader/run.ts", 'const run = await import("../../../kernel/src/run.js");\n');
    write("packages/bpmn-source/src/kernel-reader/il.ts", 'export { Bounds } from "@bpmn-lean/kernel/il";\n');
    write("packages/bpmn-source/src/model.ts", 'import BpmnModdle from "bpmn-moddle";\n');
    write("packages/bpmn-source/package.json", JSON.stringify({ dependencies: { "bpmn-moddle": "10.0.0" }, devDependencies: { "@bpmn-lean/kernel": "workspace:*" } }));
    assert.deepEqual(readerKernelFindings(root), [
      "packages/bpmn-source/package.json: devDependencies declares @bpmn-lean/kernel",
      "packages/bpmn-source/src/kernel-reader/il.ts: imports @bpmn-lean/kernel/il",
      "packages/bpmn-source/src/kernel-reader/run.ts: imports ../../../kernel/src/run.js",
      "packages/bpmn-source/src/wire.ts: imports @bpmn-lean/kernel",
    ]);
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
});

test("a Laws module is classified apart, imports only its own feature or dispatch family besides the shared layers, and nothing executable imports it", () => {
  assert.deepEqual(classify(["Laws", "Population"]), [Layer.Laws, "population"]);
  const module = (name: string, layer: Layer, family: string, imports: string[], file = `${name.split(".").join("/")}.lean`): Module =>
    ({ name, layer, family, file, imports });
  const modules = [
    module("Kernel", Layer.Root, "", ["Kernel.Laws.State"], "Kernel.lean"),
    module("Kernel.State", Layer.State, "", []),
    module("Kernel.Hooks", Layer.Hooks, "", ["Kernel.State"]),
    module("Kernel.Feature.Flow", Layer.Feature, "flow", ["Kernel.Hooks", "Kernel.Laws.Flow"]),
    module("Kernel.Feature.Data", Layer.Feature, "data", ["Kernel.Hooks"]),
    module("Kernel.Population.Contract", Layer.Dispatch, "population", ["Kernel.State"]),
    module("Kernel.Step", Layer.Dispatch, "step", ["Kernel.Hooks", "Kernel.Laws.Flow"]),
    module("Kernel.Run", Layer.Run, "", ["Kernel.Step", "Kernel.Laws.State"]),
    module("Kernel.Laws.State", Layer.Laws, "state", ["Kernel.State"]),
    module("Kernel.Laws.Flow", Layer.Laws, "flow", ["Kernel.Feature.Flow", "Kernel.Laws.State", "Kernel.Feature.Data"]),
    module("Kernel.Laws.Population", Layer.Laws, "population", ["Kernel.Population.Contract", "Kernel.Step"]),
    module("Kernel.Admission.Profile", Layer.Admission, "profile", []),
    module("Kernel.AdmissionRegistry", Layer.AdmissionRegistry, "", ["Kernel.Admission.Profile"]),
    module("Kernel.Laws.Admission.Profile", Layer.Laws, "admission", ["Kernel.Admission.Profile"]),
    module("Kernel.Laws.AdmissionRegistry", Layer.Laws, "admissionregistry", ["Kernel.AdmissionRegistry", "Kernel.Laws.Admission.Profile"]),
    module("Kernel.Laws.Data", Layer.Laws, "data", ["Kernel.Admission.Profile", "Kernel.AdmissionRegistry"]),
  ];
  assert.deepEqual(layeringFindings(modules, (name) => name === "Kernel" || name.startsWith("Kernel.")), [
    "Kernel/Feature/Flow.lean: feature module imports laws module Kernel.Laws.Flow",
    "Kernel/Step.lean: dispatch module imports laws module Kernel.Laws.Flow",
    "Kernel/Run.lean: run module imports laws module Kernel.Laws.State",
    "Kernel/Laws/Flow.lean: laws module imports feature module Kernel.Feature.Data",
    "Kernel/Laws/Population.lean: laws module imports dispatch module Kernel.Step",
    "Kernel/Laws/Data.lean: laws module imports admission module Kernel.Admission.Profile",
    "Kernel/Laws/Data.lean: laws module imports admissionRegistry module Kernel.AdmissionRegistry",
  ]);
  // The TypeScript kernel transcribes only executable modules, so it has no laws layer and its index exports none.
  const typeScript = [
    module("index", Layer.Root, "", ["laws/flow"], "packages/kernel/src/index.ts"),
    module("laws/flow", Layer.Laws, "flow", [], "packages/kernel/src/laws/flow.ts"),
  ];
  assert.deepEqual(layeringFindings(typeScript, (name) => !name.startsWith("node:")), [
    "packages/kernel/src/index.ts: root module imports laws module laws/flow",
    "packages/kernel/src/laws/flow.ts: the TypeScript kernel has no laws layer",
  ]);
});

test("a Proofs module is classified apart, imports Laws, Proofs and Step but no other dispatch module or the registry, and nothing executable imports it", () => {
  assert.deepEqual(classify(["Proofs", "Cancellation"]), [Layer.Proofs, "cancellation"]);
  const module = (name: string, layer: Layer, family: string, imports: string[], file = `${name.split(".").join("/")}.lean`): Module =>
    ({ name, layer, family, file, imports });
  const modules = [
    module("Kernel", Layer.Root, "", ["Kernel.Proofs.Step"], "Kernel.lean"),
    module("Kernel.Hooks", Layer.Hooks, "", []),
    module("Kernel.Step", Layer.Dispatch, "step", ["Kernel.Hooks"]),
    module("Kernel.Population", Layer.Dispatch, "population", ["Kernel.Step"]),
    module("Kernel.Registry", Layer.Registry, "", ["Kernel.Hooks"]),
    module("Kernel.Run", Layer.Run, "", ["Kernel.Registry", "Kernel.Proofs.Step"]),
    module("Kernel.Laws.Step", Layer.Laws, "step", ["Kernel.Step"]),
    module("Kernel.Laws.Registry", Layer.Laws, "registry", ["Kernel.Registry"]),
    module("Kernel.Laws.Flow", Layer.Laws, "flow", ["Kernel.Hooks", "Kernel.Registry"]),
    module("Kernel.Proofs.Step", Layer.Proofs, "step", ["Kernel.Laws.Step", "Kernel.Laws.Registry", "Kernel.Step"]),
    module("Kernel.Proofs.Cancellation", Layer.Proofs, "cancellation", ["Kernel.Proofs.Step", "Kernel.Registry", "Kernel.Population"]),
  ];
  assert.deepEqual(layeringFindings(modules, (name) => name === "Kernel" || name.startsWith("Kernel.")), [
    "Kernel/Run.lean: run module imports proofs module Kernel.Proofs.Step",
    "Kernel/Laws/Flow.lean: laws module imports registry module Kernel.Registry",
    "Kernel/Proofs/Cancellation.lean: proofs module imports registry module Kernel.Registry",
    "Kernel/Proofs/Cancellation.lean: proofs module imports dispatch module Kernel.Population",
  ]);
  const typeScript = [
    module("index", Layer.Root, "", ["proofs/step"], "packages/kernel/src/index.ts"),
    module("proofs/step", Layer.Proofs, "step", [], "packages/kernel/src/proofs/step.ts"),
  ];
  assert.deepEqual(layeringFindings(typeScript, (name) => !name.startsWith("node:")), [
    "packages/kernel/src/index.ts: root module imports proofs module proofs/step",
    "packages/kernel/src/proofs/step.ts: the TypeScript kernel has no proofs layer",
  ]);
});

/** Writes `sources` into a fresh kernel tree, returns its shape findings and removes it. */
function shapeFindingsOf(sources: Readonly<Record<string, string>>): string[] {
  const root = mkdtempSync(path.join(tmpdir(), "kernel-import-all-"));
  try {
    const tree: Readonly<Record<string, string>> = {
      "Kernel.lean": "module\n",
      "packages/kernel/src/index.ts": "export const x = 1;\n",
      "packages/bpmn-source/src/a.ts": "export const y = 1;\n",
      ...sources,
    };
    for (const [file, text] of Object.entries(tree)) {
      mkdirSync(path.dirname(path.join(root, file)), { recursive: true });
      writeFileSync(path.join(root, file), text);
    }
    return shapeFindings(root).sort();
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
}

test("import all opens only the body of a Laws module's own executable module or its submodules", () => {
  assert.deepEqual(shapeFindingsOf({
    "Kernel/Laws/Step.lean": "module\npublic import Kernel.Step\nimport all Kernel.Step\nimport all Kernel.Step.Jobs\n",
    "Kernel/Laws/Registry.lean": "module\nimport all Kernel.Registry\n",
    "Kernel/Laws/Flow.lean": "module\nimport all Kernel.Feature.Flow\nimport all Kernel.Feature.Data\n",
    "Kernel/Laws/State.lean": "module\nimport all Kernel.State\nimport all Kernel.Step\n",
    "Kernel/Proofs/Step.lean": "module\nimport all Kernel.Step\n",
  }), [
    "Kernel/Laws/Flow.lean: import all Kernel.Feature.Data outside its own Laws module",
    "Kernel/Laws/State.lean: import all Kernel.Step outside its own Laws module",
    "Kernel/Proofs/Step.lean: import all outside Laws",
  ]);
});

test("a Laws submodule opens the body of its namesake executable submodule and nothing else", () => {
  assert.deepEqual(shapeFindingsOf({
    "Kernel/Laws/Step/Stale.lean": "module\nimport all Kernel.Step.Stale\n",
    "Kernel/Laws/Subscriptions/Delivery.lean": "module\nimport all Kernel.Feature.Subscriptions.Delivery\n",
    "Kernel/Laws/Step/Ran.lean": "module\nimport all Kernel.Step\n",
    "Kernel/Laws/Step/Jobs.lean": "module\nimport all Kernel.Step.Stale\n",
  }), [
    "Kernel/Laws/Step/Jobs.lean: import all Kernel.Step.Stale outside its own Laws module",
    "Kernel/Laws/Step/Ran.lean: import all Kernel.Step outside its own Laws module",
  ]);
});

test("a Laws.Admission module opens only its own admission module's body and that module's submodules", () => {
  assert.deepEqual(shapeFindingsOf({
    "Kernel/Laws/Admission/Subscriptions.lean": "module\nimport all Kernel.Admission.Subscriptions\nimport all Kernel.Admission.Subscriptions.Timers\n",
    "Kernel/Laws/Admission/Flow.lean": "module\nimport all Kernel.Admission.Subscriptions\nimport all Kernel.Feature.Flow\n" +
      "import all Kernel.AdmissionRegistry\nimport all Kernel.IL.Types\n",
    "Kernel/Laws/Admission.lean": "module\nimport all Kernel.Admission.Flow\n",
  }), [
    "Kernel/Laws/Admission.lean: import all Kernel.Admission.Flow outside its own Laws module",
    "Kernel/Laws/Admission/Flow.lean: import all Kernel.Admission.Subscriptions outside its own Laws module",
    "Kernel/Laws/Admission/Flow.lean: import all Kernel.AdmissionRegistry outside its own Laws module",
    "Kernel/Laws/Admission/Flow.lean: import all Kernel.Feature.Flow outside its own Laws module",
    "Kernel/Laws/Admission/Flow.lean: import all Kernel.IL.Types outside its own Laws module",
  ]);
});

test("a body its namesake Laws submodule opens is opened by no other Laws module", () => {
  assert.deepEqual(shapeFindingsOf({
    "Kernel/Laws/Step.lean": "module\nimport all Kernel.Step\nimport all Kernel.Step.Jobs\nimport all Kernel.Step.Stale\n",
    "Kernel/Laws/Step/Stale.lean": "module\nimport all Kernel.Step.Stale\n",
    "Kernel/Laws/State.lean": "module\nimport all Kernel.State\nimport all Kernel.State.Removal\n",
    "Kernel/Laws/State/Removal.lean": "module\npublic import Kernel.Laws.State\n",
  }), [
    "Kernel/Laws/Step.lean: import all Kernel.Step.Stale, whose body Kernel/Laws/Step/Stale.lean opens",
  ]);
});

test("no executable module exposes a body, in any attribute list or on a section, while Laws and Proofs may", () => {
  assert.deepEqual(shapeFindingsOf({
    "Kernel/State/Slots.lean": "module\n/-- `@[expose] def quoted` -/\n@[expose] def activeAdd (index : Nat) := index\n" +
      "-- @[expose] def commented := 1\n@[inline, expose] def reachReported := 1\n",
    "Kernel/State/Reach.lean": "module\n@[expose] public section\nend\n",
    "Kernel/Step/Commit.lean": "module\n@[expose]\ndef issueRank? : Nat := 0\ndef name := \"@[expose] def literal\"\n",
    "Kernel/Laws/State/Slots.lean": "module\n@[expose] public section\n@[expose] def lawShape := 1\n",
    "Kernel/Proofs/Step.lean": "module\n@[expose] def proofShape := 1\n",
  }), [
    "Kernel/State/Reach.lean:2: @[expose] in an executable module (section)",
    "Kernel/State/Slots.lean:3: @[expose] in an executable module (activeAdd)",
    "Kernel/State/Slots.lean:5: @[expose] in an executable module (reachReported)",
    "Kernel/Step/Commit.lean:2: @[expose] in an executable module (issueRank?)",
  ]);
});

test("the name clause rejects a helper defined twice and exempts only the two halves of one family", () => {
  const root = mkdtempSync(path.join(tmpdir(), "kernel-names-"));
  try {
    const sources: Readonly<Record<string, string>> = {
      "Kernel/Feature/Flow.lean": "def exclusive := 1\ndef isAscii := 1\n",
      "Kernel/Admission/Flow.lean": "def exclusive := 1\n",
      "Kernel/Feature/Data/Juel.lean": "private def isAscii := 1\n",
      "Kernel/Laws/Flow.lean": "def exclusive := 1\n",
      "packages/kernel/src/feature/flow.ts": "function filled() {}\n",
      "packages/kernel/src/feature/multi-instance.ts": "export function filled() {}\n",
      "packages/bpmn-source/src/a.ts": "function filled() {}\n",
      "packages/bpmn-source/src/b.ts": "export const filled = (item: number): number => item;\n",
    };
    for (const [file, text] of Object.entries(sources)) {
      mkdirSync(path.dirname(path.join(root, file)), { recursive: true });
      writeFileSync(path.join(root, file), text);
    }
    assert.deepEqual(duplicateNameFindings(root), [
      "filled is defined in packages/bpmn-source/src/a.ts, packages/bpmn-source/src/b.ts",
      "filled is defined in packages/kernel/src/feature/flow.ts, packages/kernel/src/feature/multi-instance.ts",
      "isAscii is defined in Kernel/Feature/Data/Juel.lean, Kernel/Feature/Flow.lean",
    ]);
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
});

test("every feature module has its Laws module", () => {
  assert.deepEqual(lawsFindings(), []);
});

test("the Laws clause names a feature without its Laws module and fails on no features", () => {
  const root = mkdtempSync(path.join(tmpdir(), "kernel-laws-"));
  try {
    assert.deepEqual(lawsFindings(root), ["read no Kernel/Feature module; a renamed directory must not empty the guard's input"]);
    for (const file of ["Kernel/Feature/Flow.lean", "Kernel/Feature/Data.lean", "Kernel/Feature/Data/Juel.lean", "Kernel/Laws/Flow.lean"]) {
      mkdirSync(path.dirname(path.join(root, file)), { recursive: true });
      writeFileSync(path.join(root, file), "");
    }
    assert.deepEqual(lawsFindings(root), ["Kernel/Feature/Data.lean has no Kernel/Laws/Data.lean"]);
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
});

test("pairing rejects a Lean module without a TypeScript pair and the reverse", () => {
  const root = mkdtempSync(path.join(tmpdir(), "kernel-pairing-"));
  try {
    for (const file of ["Kernel/Feature/MultiInstance.lean", "Kernel/Step.lean", "Kernel/Laws/Flow.lean"]) {
      mkdirSync(path.dirname(path.join(root, file)), { recursive: true });
      writeFileSync(path.join(root, file), "");
    }
    for (const file of ["packages/kernel/src/feature/multi-instance.ts", "packages/kernel/src/index.ts", "packages/kernel/src/extra.ts"]) {
      mkdirSync(path.dirname(path.join(root, file)), { recursive: true });
      writeFileSync(path.join(root, file), "");
    }
    assert.deepEqual(pairingFindings(root), [
      "Lean module without a TypeScript pair: step",
      "TypeScript module without a Lean pair: extra",
    ]);
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
});

test("guard 5 fails a private declaration in an executable module, outside a comment, a string, Laws, Proofs and the codec", () => {
  const root = mkdtempSync(path.join(tmpdir(), "private-declaration-"));
  try {
    for (const [file, text] of Object.entries({
      "Kernel.lean": "module\npublic import Kernel.State\n",
      "Kernel/State.lean": [
        "module",
        "-- private def quoted : Nat := 0",
        "/-- A helper. -/",
        "private def recordStart (x : Nat) : Nat := x",
        "@[simp] private theorem start_eq : recordStart 1 = 1 := rfl",
        'def label : String := "private def inString"',
        "private noncomputable instance breadth : Inhabited Nat := ⟨0⟩",
        "",
      ].join("\n"),
      "Kernel/Laws/State.lean": "module\nprivate theorem helper : True := trivial\n",
      "Kernel/Proofs/Step.lean": "module\nprivate theorem helper : True := trivial\n",
      "Kernel/IL/Codec.lean": "module\nprivate def decodeTag (x : Nat) : Nat := x\n",
      "Kernel/IL/Codec/Value.lean": "module\nprivate def decodeValue (x : Nat) : Nat := x\n",
      "Kernel/IL/CodecShape.lean": "module\nprivate def shape (x : Nat) : Nat := x\n",
      "packages/kernel/src/state.ts": "export const state = 1;\n",
      "packages/bpmn-source/src/index.ts": "export const source = 1;\n",
    })) {
      mkdirSync(path.dirname(path.join(root, file)), { recursive: true });
      writeFileSync(path.join(root, file), text);
    }
    assert.deepEqual(shapeFindings(root).filter((finding) => / private /u.test(finding)), [
      "Kernel/IL/CodecShape.lean:2: private def in an executable module (shape)",
      "Kernel/State.lean:4: private def in an executable module (recordStart)",
      "Kernel/State.lean:5: private theorem in an executable module (start_eq)",
      "Kernel/State.lean:7: private instance in an executable module (breadth)",
    ]);
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
});
