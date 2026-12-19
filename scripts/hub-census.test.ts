import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { test } from "node:test";

import { ownersTableEntries } from "./kernel-guards-dispatch.ts";
import {
  formatCensus,
  formatDelta,
  main,
  readKernelFromDisk,
  readKernelFromGit,
  takeCensus,
  type Census,
  type TypeRow,
} from "./hub-census.ts";

const script = path.resolve(import.meta.dirname, "hub-census.ts");

function writeTree(root: string, files: Readonly<Record<string, string>>): void {
  for (const [name, text] of Object.entries(files)) {
    mkdirSync(path.dirname(path.join(root, name)), { recursive: true });
    writeFileSync(path.join(root, name), text, "utf8");
  }
}

/** A tree's guard 1 owners table (`scripts/kernel-dispatch.lean`) unless the test supplies its own: it guards nothing the fixtures use. */
const unrelatedOwners = "def owners : List (Name × List Name) := [\n  (`Kernel.Unrelated, [`Kernel.Step])]\n";

/** The summary line of a delta, the counts a test does not name being zero. */
const summaryLine = (consumers = 0, fields = 0, vacuity = 0, fanIn = 0, producers = 0, shapes = 0, retyped = 0, premises = 0): string =>
  `hub-census: ${consumers} types with new strict (i) consumers outside their owner family, ${fields} new obligation fields, ${vacuity} vacuity facts changed, ${fanIn} producers with changed fan-in, ${producers} State producers added, removed or reclassified, ${shapes} types with a changed shape, ${retyped} retyped record fields, ${premises} law theorems with changed premises`;

function withTree<T>(files: Readonly<Record<string, string>>, body: (root: string) => T): T {
  const root = mkdtempSync(path.join(tmpdir(), "hub-census-"));
  try {
    writeTree(root, { "scripts/kernel-dispatch.lean": unrelatedOwners, ...files });
    return body(root);
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
}

const censusOf = (root: string): Census => takeCensus(readKernelFromDisk(root));

function typeRow(census: Census, type: string): TypeRow {
  const row = census.types.find((candidate) => candidate.type === type);
  assert.ok(row !== undefined, `${type} is in the types table`);
  return row;
}

function git(repository: string, ...args: ReadonlyArray<string>): void {
  const result = spawnSync("git", ["-c", "user.name=Hub Census Test", "-c", "user.email=hub-census@example.invalid", "-c", "commit.gpgsign=false", ...args], {
    cwd: repository,
    encoding: "utf8",
  });
  assert.equal(result.status, 0, result.stderr);
}

/** `Widget` is owned by its own group; its family is `Widget` and `Laws/Widget`. */
const widget = `namespace Kernel
inductive Widget where
  | spinWidget
  | haltWidget
end Kernel
`;
const gadget = `namespace Kernel
structure Gadget where
  gizmoCount : Nat
  other : Nat
end Kernel
`;
const plain = `namespace Kernel
structure Plain where
  plainField : Nat
end Kernel
`;
const outsideWidgetUse = `namespace Kernel
def useSpin (w : Widget) : Nat :=
  match w with
  | .spinWidget => 1
  | .haltWidget => 0
end Kernel
`;
const insideWidgetUse = `namespace Kernel
theorem spin_ok : Widget.spinWidget = Widget.spinWidget := rfl
end Kernel
`;

test("a constructor named outside the owner family is a strict (i) site and the same use inside the family is not", () => {
  withTree({ "Kernel/Widget.lean": widget, "Kernel/Run/Use.lean": outsideWidgetUse, "Kernel/Laws/Widget.lean": insideWidgetUse }, (root) => {
    const row = typeRow(censusOf(root), "Kernel.Widget");
    assert.equal(row.strict.sites, 1);
    assert.deepEqual([...row.strict.consumerFiles], ["Kernel/Run/Use.lean"]);
    assert.deepEqual([...row.strict.groups], [["Run", 1]]);
    assert.equal(row.strict.buckets.get("ctor"), 1);
    assert.equal(row.broad.sites, 2);
    assert.deepEqual([...row.broad.consumerFiles].sort(), ["Kernel/Laws/Widget.lean", "Kernel/Run/Use.lean"]);
  });
});

const ownersOf = (type: string, ...modules: ReadonlyArray<string>): string =>
  `def owners : List (Name × List Name) := [\n  (\`${type}, [${modules.map((module) => `\`${module}`).join(", ")}])]\n`;

test("a consumer inside an owner module outside the defining group is not a strict site", () => {
  const ownerUse = "namespace Kernel\ndef spinOnly (w : Widget) : Nat :=\n  match w with\n  | .spinWidget => 1\n  | .haltWidget => 0\nend Kernel\n";
  const files = { "Kernel/Widget.lean": widget, "Kernel/Feature/Spin.lean": ownerUse, "Kernel/Run/Use.lean": outsideWidgetUse };
  withTree({ ...files, "scripts/kernel-dispatch.lean": ownersOf("Kernel.Widget", "Kernel.Feature.Spin") }, (root) => {
    const row = typeRow(censusOf(root), "Kernel.Widget");
    assert.equal(row.guarded, "guarded");
    assert.deepEqual([...row.strict.consumerFiles], ["Kernel/Run/Use.lean"]);
    assert.equal(row.broad.sites, 2);
  });
});

test("a consumer outside every owner of a guarded type is a strict site", () => {
  const files = { "Kernel/Widget.lean": widget, "Kernel/Run/Use.lean": outsideWidgetUse };
  withTree({ ...files, "scripts/kernel-dispatch.lean": ownersOf("Kernel.Widget", "Kernel.Feature.Spin") }, (root) => {
    assert.deepEqual([...typeRow(censusOf(root), "Kernel.Widget").strict.consumerFiles], ["Kernel/Run/Use.lean"]);
  });
});

test("every type of guard 1's owners table is a guarded row of the census over this repository", () => {
  const root = path.resolve(import.meta.dirname, "..");
  const { entries } = ownersTableEntries(readFileSync(path.join(root, "scripts", "kernel-dispatch.lean"), "utf8"));
  assert.ok(entries.length > 0);
  const census = censusOf(root);
  for (const entry of entries) assert.equal(typeRow(census, entry.type).guarded, "guarded", entry.type);
});

test("a field projection by a name unique across the kernel is an (i) site", () => {
  const use = "namespace Kernel\ndef readGadget (g : Gadget) : Nat := g.gizmoCount\nend Kernel\n";
  withTree({ "Kernel/Gadget.lean": gadget, "Kernel/Run/Use.lean": use }, (root) => {
    const row = typeRow(censusOf(root), "Kernel.Gadget");
    assert.equal(row.strict.sites, 1);
    assert.equal(row.strict.buckets.get("field"), 1);
    assert.equal(row.strict.mentionSites, 0);
  });
});

test("a field name another type also declares is not attributed to either type when no binder types the projection", () => {
  const twin = "namespace Kernel\nstructure Twin where\n  gizmoCount : Nat\nend Kernel\n";
  const use = "namespace Kernel\ndef readDefault : Nat := (default : Gadget).gizmoCount\nend Kernel\n";
  withTree({ "Kernel/Gadget.lean": gadget, "Kernel/Twin.lean": twin, "Kernel/Run/Use.lean": use }, (root) => {
    const row = typeRow(censusOf(root), "Kernel.Gadget");
    assert.equal(row.strict.sites, 0);
    assert.equal(row.strict.mentionSites, 1);
  });
});

test("a declaration that only mentions a type is an (ii) site", () => {
  const use = "namespace Kernel\ndef holds (p : Plain) : Nat := 0\nend Kernel\n";
  withTree({ "Kernel/Plain.lean": plain, "Kernel/Run/Use.lean": use }, (root) => {
    const row = typeRow(censusOf(root), "Kernel.Plain");
    assert.equal(row.strict.sites, 0);
    assert.equal(row.strict.mentionSites, 1);
    assert.equal(row.strict.mentionFiles, 1);
  });
});

test("a Committed-style fact used in an absurd is listed with one discharge", () => {
  const state = "namespace Kernel\nstructure State where\n  queuedTokens : List Nat\nend Kernel\n";
  const fact = "namespace Kernel\ndef Committed (s : State) : Prop := s.queuedTokens = ∅\nend Kernel\n";
  const use = `namespace Kernel
theorem no_queued (s : State) (h : Committed s) (hq : 1 ∈ s.queuedTokens) : False := by
  absurd hq
  simp [Committed] at h
end Kernel
`;
  withTree({ "Kernel/State.lean": state, "Kernel/Laws/Committed.lean": fact, "Kernel/Laws/Use.lean": use }, (root) => {
    assert.deepEqual(censusOf(root).vacuity, [
      { component: "queuedTokens", declaration: "Committed", kind: "def", at: "Kernel/Laws/Committed.lean:2", uses: 1, useFiles: 1, discharges: 1, ambiguous: 0, fieldNameUnique: true },
    ]);
  });
});

test("a record with one field per hook is listed with the declarations that enumerate its fields", () => {
  const hooks = "namespace Kernel\nstructure Hooks where\n  onEnter : Nat\n  onLeave : Nat\n  onFail : Nat\nend Kernel\n";
  const record = "namespace Kernel\nstructure HookOps where\n  onEnter : Nat\n  onLeave : Nat\n  onFail : Nat\nend Kernel\n";
  const instances = `namespace Kernel
def allOps : HookOps :=
  { onEnter := 1
    onLeave := 2
    onFail := 3 }
def oneOp : HookOps :=
  { onEnter := 1 }
end Kernel
`;
  withTree({ "Kernel/Hooks.lean": hooks, "Kernel/Laws/Contract.lean": record, "Kernel/Proofs/Enum.lean": instances }, (root) => {
    assert.deepEqual(censusOf(root).records, [
      {
        record: "HookOps", axis: "hook", fields: ["onEnter", "onLeave", "onFail"], instances: 2, enumerators: ["allOps"], files: 1, groups: 1,
        at: "Kernel/Laws/Contract.lean:2",
      },
    ]);
  });
});

test("the default output has the five sections under their headers", () => {
  withTree({ "Kernel/Widget.lean": widget, "Kernel/Run/Use.lean": outsideWidgetUse }, (root) => {
    const lines = formatCensus(censusOf(root)).split("\n");
    assert.deepEqual(lines.filter((line) => line.startsWith("# ")), ["# types", "# vacuity", "# obligations", "# fan-in", "# producers"]);
    const row = lines.find((line) => line.startsWith("Kernel.Widget\t"));
    assert.ok(row !== undefined);
    assert.equal(row.split("\t").length, lines[lines.indexOf("# types") + 1]?.split("\t").length);
  });
});

test("delta mode reports exactly the seeded added constructor use and nothing else", () => {
  const added = "namespace Kernel\ndef extra (w : Widget) : Nat :=\n  match w with\n  | .haltWidget => 2\n  | .spinWidget => 3\nend Kernel\n";
  withTree({ "Kernel/Widget.lean": widget, "Kernel/Gadget.lean": gadget, "Kernel/Run/Use.lean": outsideWidgetUse }, (repository) => {
    git(repository, "init", "--quiet");
    git(repository, "add", "-A");
    git(repository, "commit", "--quiet", "-m", "base");
    writeTree(repository, { "Kernel/Step/Extra.lean": added });
    git(repository, "add", "-A");
    git(repository, "commit", "--quiet", "-m", "seeded use");

    const delta = formatDelta(takeCensus(readKernelFromGit(repository, "HEAD~1")), censusOf(repository));
    assert.equal(delta, [
      "# types delta",
      "type\tstrict_i_sites\tstrict_i_files\tgroups\tnew_files\tgone_files\tshape",
      "Kernel.Widget\t1->2 (+1)\t1->2 (+1)\tStep:0->1\tKernel/Step/Extra.lean\t\t",
      "",
      summaryLine(1),
      "",
    ].join("\n"));

    const against = (...args: ReadonlyArray<string>): { status: number; out: string; err: string } => {
      let out = "";
      let err = "";
      const status = main(["--root", repository, ...args], (text) => { out += text; }, (text) => { err += text; });
      return { status, out, err };
    };
    assert.deepEqual(against("--base", "HEAD~1"), { status: 0, out: delta, err: "" });
    assert.equal(against("--base", "HEAD").out, `${summaryLine()}\n`);
    assert.equal(against("--base", "HEAD~1", "--types", "Gadget").out, `${summaryLine()}\n`);
    assert.match(against("--base", "HEAD~1", "--types", "Kernel.Widget,Gadget").out, /^# types delta\n.*\nKernel\.Widget\t/u);

    const spawned = spawnSync("node", [script, "--root", repository, "--base", "HEAD~1"], { encoding: "utf8" });
    assert.equal(spawned.status, 0, spawned.stderr);
    assert.equal(spawned.stdout, delta);
  });
});

test("an unreadable input is reported with status 1 and a usage error with status 2", () => {
  withTree({ "Kernel/Widget.lean": widget }, (repository) => {
    const run = (...args: ReadonlyArray<string>): { status: number; err: string } => {
      let err = "";
      return { status: main(args, () => undefined, (text) => { err += text; }), err };
    };
    git(repository, "init", "--quiet");
    git(repository, "add", "-A");
    git(repository, "commit", "--quiet", "-m", "base");
    assert.equal(run("--root", repository, "--base", "no-such-ref").status, 1);
    assert.equal(run("--root", repository, "--base=--upload-pack=x").status, 1);
    assert.equal(run("--root", path.join(repository, "missing")).status, 1);
    assert.equal(run("--root", repository, "--unknown").status, 2);
    assert.match(run("--root", repository, "--base", "no-such-ref").err, /^hub-census: git ls-tree/u);
  });
});

const signalType = `namespace Kernel
inductive Signal where
  | complete (occurrence : Nat)
  | cancel (occurrence : Nat)
end Kernel
`;
const stateFile = "namespace Kernel\nstructure OpenItem where\n  id : Nat\nstructure State where\n  items : Nat\n  openItems : List OpenItem := []\ndef State.openItem (s : State) (item : OpenItem) : State := { s with openItems := item :: s.openItems }\nend Kernel\n";
const producerLaws = `namespace Kernel
structure Ends where
  viaCtor : ∀ n, Signal.complete n = Signal.complete n
  viaDot : ∀ n, [Signal.cancel n] = [.complete n]
  -- commented : .complete 1
  other : Nat
  viaPrimitive : ∀ s : State, s.items = (State.openItem s).items
  mention : ∀ n, n = completeCount
  lookalike : ∀ n, n = x.complete
end Kernel
`;

function fanIn(root: string): ReadonlyArray<{ producer: string; fields: ReadonlyArray<string>; records: number; files: number }> {
  return censusOf(root).fanIn.map(({ producer, fields, records, files }) => ({ producer, fields, records, files }));
}

test("a field applying a Signal constructor or a State primitive is a producing field and a comment, a longer name or a projection is not", () => {
  withTree({ "Kernel/State/Signal.lean": signalType, "Kernel/State.lean": stateFile, "Kernel/Laws/Ends.lean": producerLaws }, (root) => {
    assert.deepEqual(fanIn(root), [
      { producer: "cancel", fields: ["Ends.viaDot"], records: 1, files: 1 },
      { producer: "complete", fields: ["Ends.viaCtor", "Ends.viaDot"], records: 1, files: 1 },
      { producer: "openItem", fields: ["Ends.viaPrimitive"], records: 1, files: 1 },
    ]);
  });
});

test("a structure outside Laws and Proofs does not count as a producing record", () => {
  const outside = producerLaws.replace("Ends", "Outside");
  withTree({ "Kernel/State/Signal.lean": signalType, "Kernel/State.lean": stateFile, "Kernel/Run/Outside.lean": outside }, (root) => {
    assert.deepEqual(fanIn(root), []);
  });
});

test("the fan-in section lists producers with their field, record and file counts", () => {
  withTree({ "Kernel/State/Signal.lean": signalType, "Kernel/State.lean": stateFile, "Kernel/Laws/Ends.lean": producerLaws }, (root) => {
    const lines = formatCensus(censusOf(root)).split("\n");
    const at = lines.indexOf("# fan-in");
    assert.deepEqual(lines.slice(at, at + 5), ["# fan-in", "producer\tfields\trecords\tfiles", "cancel\t1\t1\t1", "complete\t2\t1\t1", "openItem\t1\t1\t1"]);
  });
});

test("delta mode reports a new and a gone producing field of a changed producer only", () => {
  const before = "namespace Kernel\nstructure Ends where\n  oldField : ∀ n, Signal.complete n = Signal.complete n\n  stays : ∀ n, [Signal.cancel n] = []\nend Kernel\n";
  const after = "namespace Kernel\nstructure Ends where\n  newField : ∀ n, .complete n = Signal.complete n\n  stays : ∀ n, [Signal.cancel n] = []\nend Kernel\n";
  const grown = after.replace("end Kernel", "  extra : ∀ n, [.complete n] = []\nend Kernel");
  withTree({ "Kernel/State/Signal.lean": signalType, "Kernel/Laws/Ends.lean": before }, (repository) => {
    git(repository, "init", "--quiet");
    git(repository, "add", "-A");
    git(repository, "commit", "--quiet", "-m", "base");
    writeTree(repository, { "Kernel/Laws/Ends.lean": grown });
    const delta = formatDelta(takeCensus(readKernelFromGit(repository, "HEAD")), censusOf(repository));
    assert.equal(delta, [
      "# types delta",
      "type\tstrict_i_sites\tstrict_i_files\tgroups\tnew_files\tgone_files\tshape",
      "Kernel.Ends\t-\t-\t\t\t\t+field newField,extra;-field oldField",
      "",
      "# fan-in delta",
      "producer\tfields\trecords\tfiles\tnew_fields\tgone_fields",
      "complete\t1->2 (+1)\t1->1 (+0)\t1->1 (+0)\tEnds.extra,Ends.newField\tEnds.oldField",
      "",
      summaryLine(0, 0, 0, 1, 0, 1),
      "",
    ].join("\n"));
    assert.ok(!delta.includes("cancel"));
  });
});

type Files = Readonly<Record<string, string>>;

/** The delta of a tree edited between two commits, as a design spike reads it. */
function deltaOf(before: Files, after: Files): string {
  return withTree(before, (repository) => {
    git(repository, "init", "--quiet");
    git(repository, "add", "-A");
    git(repository, "commit", "--quiet", "-m", "base");
    writeTree(repository, after);
    return formatDelta(takeCensus(readKernelFromGit(repository, "HEAD")), censusOf(repository));
  });
}

/** The lines of one `# name` section, header included, or none. */
function section(text: string, name: string): string[] {
  const lines = text.split("\n");
  const at = lines.indexOf(`# ${name}`);
  if (at < 0) return [];
  const end = lines.indexOf("", at);
  return lines.slice(at, end < 0 ? lines.length : end);
}

const phase = (cases: string, deriving = ""): string => `namespace Kernel
inductive Phase where
  | before
  | after${cases}${deriving}
end Kernel
`;

test("a constructor added to a type no one consumes appears in the types delta with the cases it added", () => {
  const delta = deltaOf({ "Kernel/Phase.lean": phase("") }, { "Kernel/Phase.lean": phase("\n  | counted\n  | handler") });
  assert.deepEqual(section(delta, "types delta"), [
    "# types delta",
    "type\tstrict_i_sites\tstrict_i_files\tgroups\tnew_files\tgone_files\tshape",
    "Kernel.Phase\t0->0 (+0)\t0->0 (+0)\t\t\t\t+ctor counted,handler",
  ]);
  assert.ok(delta.endsWith(`${summaryLine(0, 0, 0, 0, 0, 1)}\n`));
});

test("a field added or retyped in a structure appears in the types delta", () => {
  const before = { "Kernel/Gadget.lean": gadget };
  const after = { "Kernel/Gadget.lean": gadget.replace("gizmoCount : Nat", "gizmoCount : Int\n  fresh : Nat") };
  assert.deepEqual(section(deltaOf(before, after), "types delta").slice(2), ["Kernel.Gadget\t0->0 (+0)\t0->0 (+0)\t\t\t\t+field fresh;~field gizmoCount"]);
});

test("a changed body of a Prop-valued definition appears in the types delta", () => {
  const sited = (body: string): string => `namespace Kernel\ndef Sited (n : Nat) : Prop := ${body}\nend Kernel\n`;
  const files = (body: string): Files => ({ "Kernel/Laws/Sited.lean": sited(body), "Kernel/Laws/A.lean": "namespace Kernel\ntheorem a (n : Nat) (h : Sited n) : True := trivial\nend Kernel\n", "Kernel/Run/B.lean": "namespace Kernel\ntheorem b (n : Nat) (h : Sited n) : True := trivial\nend Kernel\n", "Kernel/Run/C.lean": "namespace Kernel\ntheorem c (n : Nat) (h : Sited n) : True := trivial\nend Kernel\n" });
  const delta = deltaOf(files("n = 0"), files("n ≤ 1"));
  assert.deepEqual(section(delta, "types delta").slice(2), ["Kernel.Sited\t0->0 (+0)\t0->0 (+0)\t\t\t\tbody"]);
});

test("a comment or layout change of a type is no shape change", () => {
  const delta = deltaOf({ "Kernel/Phase.lean": phase("") }, { "Kernel/Phase.lean": phase("").replace("  | before", "  /-- the first. -/\n  |   before -- first") });
  assert.deepEqual(section(delta, "types delta"), []);
});

const hookRecord = (type: string): string => `namespace Kernel
structure HookOps where
  onEnter : ${type}
  onLeave : Nat
  onFail : Nat
end Kernel
`;
const hooksOf = "namespace Kernel\nstructure Hooks where\n  onEnter : Nat\n  onLeave : Nat\n  onFail : Nat\nend Kernel\n";

test("a record field whose type changed under an unchanged name appears in the obligations delta", () => {
  const files = (type: string): Files => ({ "Kernel/Hooks.lean": hooksOf, "Kernel/Laws/Contract.lean": hookRecord(type) });
  const delta = deltaOf(files("Nat"), files("Nat → Nat"));
  assert.deepEqual(section(delta, "obligations delta"), [
    "# obligations delta",
    "record\tchange\tnew_fields\tgone_fields\tretyped_fields\tenumerating_decls\tnew_enumerating\tgone_enumerating",
    "HookOps\tchanged\t\t\tonEnter\t0->0 (+0)\t\t",
  ]);
  assert.ok(delta.endsWith(`${summaryLine(0, 0, 0, 0, 0, 1, 1)}\n`));
});

const premises = (binder: string): Files => ({
  "Kernel/Laws/Premises.lean": `namespace Kernel.Laws
theorem opens_wellFormed {n : Nat} (jobRole : ${binder}) : n = n := rfl
theorem lonely_wellFormed {n : Nat} (jobRole : ${binder}) : n = n := rfl
theorem renamed_wellFormed {n : Nat} (jobRole : ${binder}) : n = n := rfl
end Kernel.Laws
`,
  "Kernel/Proofs/Producer.lean": "namespace Kernel.Proofs\ntheorem producer_ok (n : Nat) : n = n := Laws.opens_wellFormed rfl\ntheorem again_ok (n : Nat) : n = n := Laws.opens_wellFormed rfl\nend Kernel.Proofs\n",
  "Kernel/Run/Outside.lean": `namespace Kernel.Run\ntheorem outside_wellFormed {n : Nat} (jobRole : ${binder}) : n = n := rfl\ntheorem user_ok (n : Nat) : n = n := outside_wellFormed rfl\nend Kernel.Run\n`,
  "Kernel/Proofs/Reader.lean": "namespace Kernel.Proofs\ntheorem reader_ok (n : Nat) : n = n := Laws.renamed_wellFormed rfl\nend Kernel.Proofs\n",
});

test("a law theorem whose premise type changed under its name is listed with its call sites, and one nobody calls is not", () => {
  const delta = deltaOf(premises("1 = 1"), premises("1 = 1 ∧ 2 = 2"));
  assert.deepEqual(section(delta, "premise delta"), [
    "# premise delta",
    "theorem\tchanged\tcalls\tcall_files\tcallers",
    "Laws.opens_wellFormed\tjobRole\t2\t1\tProofs.again_ok,Proofs.producer_ok",
    "Laws.renamed_wellFormed\tjobRole\t1\t1\tProofs.reader_ok",
  ]);
  assert.ok(delta.endsWith(`${summaryLine(0, 0, 0, 0, 0, 0, 0, 2)}\n`));
});

test("a changed conclusion alone does not list a law theorem, and a changed proof body does not either", () => {
  const files = (result: string, proof: string): Files => ({
    "Kernel/Laws/Premises.lean": `namespace Kernel.Laws\ntheorem opens_wellFormed {n : Nat} (held : n = n) : ${result} := ${proof}\nend Kernel.Laws\n`,
    "Kernel/Proofs/Producer.lean": "namespace Kernel.Proofs\ntheorem producer_ok (n : Nat) : n = n := Laws.opens_wellFormed rfl |>.1\nend Kernel.Proofs\n",
  });
  assert.deepEqual(section(deltaOf(files("n = n ∧ True", "⟨held, trivial⟩"), files("n = n ∧ n = n", "⟨held, held⟩")), "premise delta"), []);
  assert.deepEqual(section(deltaOf(files("n = n ∧ True", "⟨held, trivial⟩"), files("n = n ∧ True", "⟨held, by trivial⟩")), "premise delta"), []);
});

const committedFacts = `namespace Kernel
structure State where
  transitions : List Nat
  issued : List Nat
structure Committed (s : State) : Prop where
  closed : s.transitions = []
  issued : s.issued = []
structure Elsewhere (s : State) : Prop where
  closed : s.transitions = [1]
  issued : s.issued = [1]
theorem initial_committed (s : State) (a : s.transitions = []) (b : s.issued = []) : Committed s := ⟨a, b⟩
end Kernel
`;
const committedUses = `namespace Kernel
theorem byBinder (s : State) (c : Committed s) : s.transitions = [] := c.closed
theorem byHave (s : State) (a : s.transitions = []) (b : s.issued = []) : s.transitions = [] ∧ s.issued = [] := by
  have c := initial_committed s a b
  exact ⟨c.closed, c.issued⟩
theorem byAnnotation (s : State) (a : s.transitions = []) (b : s.issued = []) : s.issued = [] := by
  have c : Committed s := ⟨a, b⟩
  exact c.issued
theorem otherType (s : State) (o : Elsewhere s) : s.transitions = [1] := o.closed
theorem untyped (s : State) (a : s.transitions = []) : s.transitions = [] := by
  intro h
  exact h.closed
end Kernel
`;

test("a projection whose receiver's type a binder or a local have tells counts as a use of the field of that type, and an untyped one is reported ambiguous", () => {
  withTree({ "Kernel/State.lean": committedFacts, "Kernel/Laws/Use.lean": committedUses }, (root) => {
    const rows = censusOf(root).vacuity.map(({ declaration, uses, useFiles, ambiguous }) => ({ declaration, uses, useFiles, ambiguous }));
    assert.deepEqual(rows.filter((row) => row.declaration.startsWith("Committed.")), [
      { declaration: "Committed.issued", uses: 2, useFiles: 1, ambiguous: 0 },
      { declaration: "Committed.closed", uses: 2, useFiles: 1, ambiguous: 1 },
    ]);
  });
});

const stateOps = `namespace Kernel
inductive Signal where
  | complete (occurrence : Nat)
structure OpenItem where
  id : Nat
structure State where
  openItems : List OpenItem := []
  batchSignals : List Signal := []
  counter : Nat := 0
namespace State
def putItem (state : State) (item : OpenItem) : State := { state with openItems := item :: state.openItems }
def openThing (state : State) (n : Nat) : State := state.putItem { id := n }
def openOther (state : State) : State := state.openThing 1
def queue (state : State) (signal : Signal) : State := { state with batchSignals := state.batchSignals ++ [signal] }
def closeItem (state : State) : State := { state with openItems := state.openItems.erase x }
def bump (state : State) : State := { state with counter := state.counter + 1 }
def reshape (state : State) : State := { state with openItems := state.openItems.map f }
def viaReshape (state : State) : State := state.reshape
def openFresh (n : Nat) : State := { openItems := [{ id := n }] }
end State
end Kernel
`;
const opensLaws = `namespace Kernel
structure Opens where
  viaOther : ∀ s : State, (s.openOther).counter = 0
  viaHand : ∀ s : State, (State.queue s (.complete 1)).counter = 0
  viaFresh : ∀ n, (State.openFresh n).counter = 0
  viaBump : ∀ s : State, (s.bump).counter = 1
end Kernel
`;

test("the producers are derived from what the State operations write, directly or through another producer, and the unclassifiable ones are listed", () => {
  withTree({ "Kernel/State.lean": stateOps, "Kernel/Laws/Opens.lean": opensLaws }, (root) => {
    const text = formatCensus(censusOf(root));
    const [header, ...rows] = section(text, "producers").slice(1);
    assert.equal(header, "producer\tclass\tevidence\tdefined_at");
    assert.deepEqual(rows.map((row) => row.split("\t").slice(0, 3).join("\t")), [
      "openOther\tvia\topenThing",
      "openThing\tvia\tputItem",
      "putItem\tdirect\topenItems",
      "queue\tdirect\tbatchSignals",
      "reshape\treview\twrites openItems by neither insertion nor erasure",
      "viaReshape\treview\tcalls reshape",
    ]);
    assert.deepEqual(section(text, "fan-in").slice(2), ["complete\t1\t1\t1", "openOther\t1\t1\t1", "queue\t1\t1\t1"]);
  });
});

test("a State operation that appears in the delta is reported with its class", () => {
  const after = stateOps.replace("end State", "def openLater (state : State) : State := state.putItem { id := 2 }\nend State");
  const delta = deltaOf({ "Kernel/State.lean": stateOps }, { "Kernel/State.lean": after });
  assert.deepEqual(section(delta, "producers delta"), ["# producers delta", "producer\tchange\tclass\tevidence", "openLater\tnew\tvia\tputItem"]);
  assert.ok(delta.endsWith(`${summaryLine(0, 0, 0, 0, 1)}\n`));
});

const placed = `namespace Kernel.Laws
structure Placed where
  reserved : Nat
  element : Nat
  scope : Nat
end Kernel.Laws
`;
const placers = `namespace Kernel.Proofs
def real : Laws.Placed := { reserved := 1, element := 2, scope := 3 }
theorem local_binding (n : Nat) : n = n := by
  have reserved := n
  have _ := foo (element := n)
  rfl
instance placedDefault : Inhabited Laws.Placed where
  default :=
    { reserved := 0
      element := 0
      scope := 0 }
end Kernel.Proofs
`;

test("a local binding and a named call argument are no field assignments of a record", () => {
  withTree({ "Kernel/Laws/Placed.lean": placed, "Kernel/Proofs/Placers.lean": placers }, (root) => {
    assert.deepEqual(censusOf(root).records.map((row) => [row.record, row.enumerators]), [["Laws.Placed", ["Proofs.real", "Proofs.placedDefault"]]]);
  });
});

const sectioned = (variables: string, theorems = ""): Files => ({
  "Kernel/Laws/Sectioned.lean": `namespace Kernel.Laws
section
${variables}
theorem uses_wellFormed : n = n := rfl
theorem skips_wellFormed : 1 = 1 := rfl
theorem body_wellFormed : 1 = 1 := by
  have _ := n
  rfl
include n in
theorem included_wellFormed : 1 = 1 := rfl
${theorems}end
theorem after_wellFormed : n = n := rfl
end Kernel.Laws
`,
  "Kernel/Proofs/Caller.lean": `namespace Kernel.Proofs
theorem caller_ok : True := by
  have _ := Laws.uses_wellFormed
  have _ := Laws.skips_wellFormed
  have _ := Laws.body_wellFormed
  have _ := Laws.included_wellFormed
  have _ := Laws.after_wellFormed
  have _ := Laws.shown_wellFormed
  trivial
end Kernel.Proofs
`,
});
const premiseRows = (before: Files, after: Files): string[] => section(deltaOf(before, after), "premise delta").slice(2);

test("a section variable a theorem's statement or an include names is part of its signature, and a changed one is marked as a variable", () => {
  assert.deepEqual(premiseRows(sectioned("variable {n : Nat}"), sectioned("variable {n : Int}")), [
    "Laws.included_wellFormed\tvar:n\t1\t1\tProofs.caller_ok",
    "Laws.uses_wellFormed\tvar:n\t1\t1\tProofs.caller_ok",
  ]);
});

test("a section variable that changes bracket kind, appears or goes is a changed, added or removed binder of the theorems that use it", () => {
  const rows = (before: string, after: string): string[] => premiseRows(sectioned(before), sectioned(after)).map((row) => row.split("\t").slice(0, 2).join("\t"));
  assert.deepEqual(rows("variable {n : Nat}", "variable (n : Nat)"), ["Laws.included_wellFormed\tvar:n", "Laws.uses_wellFormed\tvar:n"]);
  assert.deepEqual(rows("", "variable {n : Nat}"), ["Laws.included_wellFormed\t+var:n", "Laws.uses_wellFormed\t+var:n"]);
  assert.deepEqual(rows("variable {n : Nat}", ""), ["Laws.included_wellFormed\t-var:n", "Laws.uses_wellFormed\t-var:n"]);
});

test("a variable's scope ends with its section, and a variable binder update holds for the next declaration only", () => {
  const updated = (update: string): Files => sectioned("variable (n : Nat)", `variable ${update} in\ntheorem shown_wellFormed : n = n := rfl\n`);
  assert.deepEqual(premiseRows(updated("{n}"), updated("(n)")), ["Laws.shown_wellFormed\tvar:n\t1\t1\tProofs.caller_ok"]);
  const retyped = premiseRows(sectioned("variable (n : Nat)"), sectioned("variable (n : Int)")).map((row) => row.split("\t")[0]);
  assert.deepEqual(retyped, ["Laws.included_wellFormed", "Laws.uses_wellFormed"], "the theorem after the section's end has no variable n in scope");
  assert.deepEqual(premiseRows(sectioned("variable {n : Nat}\nvariable (n : Nat)"), sectioned("variable (n : Nat)")), [], "a later declaration of a name replaces the earlier");
});

test("a variable declared in a namespace holds to its end and not in the next block of the same namespace", () => {
  const files = (type: string): Files => ({
    "Kernel/Laws/Spaced.lean": `namespace Kernel.Laws\nvariable {n : ${type}}\ntheorem inside_wellFormed : n = n := rfl\nend Kernel.Laws\nnamespace Kernel.Laws\ntheorem outside_wellFormed : n = n := rfl\nend Kernel.Laws\n`,
    "Kernel/Proofs/Caller.lean": "namespace Kernel.Proofs\ntheorem caller_ok : True := by\n  have _ := Laws.inside_wellFormed\n  have _ := Laws.outside_wellFormed\n  trivial\nend Kernel.Proofs\n",
  });
  assert.deepEqual(premiseRows(files("Nat"), files("Int")).map((row) => row.split("\t").slice(0, 2).join("\t")), ["Laws.inside_wellFormed\tvar:n"]);
});

test("an instance variable whose dependencies a theorem includes is part of its signature unless the theorem omits it", () => {
  const files = (variables: string): Files => ({
    "Kernel/Laws/Instanced.lean": `namespace Kernel.Laws
section
variable {κ : Type} [Ord κ]${variables}
theorem kept_wellFormed (key : κ) : key = key := rfl
omit [Std.LawfulEqOrd κ] in
theorem omitted_wellFormed (key : κ) : key = key := rfl
theorem free_wellFormed : 1 = 1 := rfl
end
end Kernel.Laws
`,
    "Kernel/Proofs/Caller.lean": "namespace Kernel.Proofs\ntheorem caller_ok : True := by\n  have _ := Laws.kept_wellFormed\n  have _ := Laws.omitted_wellFormed\n  have _ := Laws.free_wellFormed\n  trivial\nend Kernel.Proofs\n",
  });
  assert.deepEqual(premiseRows(files(""), files(" [Std.LawfulEqOrd κ]")).map((row) => row.split("\t").slice(0, 2).join("\t")), ["Laws.kept_wellFormed\t+var:[LawfulEqOrd κ]"]);
});

const sectionUses = `namespace Kernel
section
variable {s : State} (c : Committed s) (o : Elsewhere s)
include c in
theorem viaInclude : s.transitions = [] := c.closed
theorem viaHeader (h : c.issued = c.issued) : True := trivial
def viaDef : Prop := o.closed = o.closed
theorem shadowed (c : Elsewhere s) : s.transitions = [1] := c.closed
theorem rebound (h : c.issued = c.issued) : True := by
  obtain ⟨c, _⟩ := h
  exact c.closed
end
theorem afterSection (h : s.transitions = []) : s.transitions = [] := by
  exact h.closed
end Kernel
`;

test("a section variable types a receiver where the declaration includes it and no local binding of the name intervenes", () => {
  withTree({ "Kernel/State.lean": committedFacts, "Kernel/Laws/Use.lean": sectionUses }, (root) => {
    const rows = censusOf(root).vacuity.map(({ declaration, uses, ambiguous }) => ({ declaration, uses, ambiguous }));
    assert.deepEqual(rows.filter((row) => row.declaration.startsWith("Committed.")), [
      { declaration: "Committed.issued", uses: 1, ambiguous: 1 },
      { declaration: "Committed.closed", uses: 1, ambiguous: 2 },
    ]);
  });
});
