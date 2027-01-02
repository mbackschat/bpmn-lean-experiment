import Lean

/-!
Guard 6's axiom check of the [kernel architecture](../docs/kernel/ARCHITECTURE-SPEC.md#guardrails-against-degradation),
read from the built environment because only the elaborated proof terms show what a theorem depends on: no theorem
declared in a `Kernel.Laws.*` or `Kernel.Proofs.*` module, or in `Kernel.State.Map` or `Kernel.IL.Codec.Value`, whose
`@[csimp]` theorems decide what compiled code runs, depends on an axiom outside `propext`, `Quot.sound` and `Classical.choice`.

- `sorry` adds `sorryAx`, a project `axiom` adds itself, and `native_decide` adds one fresh axiom per use,
  `<theorem>._native.native_decide.ax_<n>`, that asserts the compiler's and the interpreter's verdict
  (`Lean.Meta.nativeEqTrue`, `Lean/Meta/Native.lean` of v4.34.1; the earlier `Lean.ofReduceBool` is deprecated since
  2026-02-01 and the self-test seeds it too; `bv_decide` adds the same kind of axiom). Each lets a proof the build
  accepts rest on something the kernel never checked. The source scan `scripts/lean-proof-escapes.test.ts` reads only
  the tokens `sorry`, `admit` and `axiom`, and guard 6's source scan reads a `native_decide` only in an executable
  module or one reducing `Step`, `Run` or a registry, so a `native_decide` or `bv_decide` in a law reaches this scan
  alone.
- The scan reads every theorem a module of those families declares, an auxiliary lemma a tactic generated and a
  private theorem included, through `Lean.collectAxioms`, the query behind `#print axioms`. Lean v4.34.1 records the
  axioms of each exported declaration in its `.olean` (`exportedAxiomsExt`, `Lean/Util/CollectAxioms.lean`) and answers
  an imported one from that table, which is the cache every query shares; the scan therefore takes one query per
  theorem and names each theorem with each axiom it rests on. `Lean.CollectAxioms.collect`, which could share one
  explicit state, is private there.
- Definitions and instances are not read: a theorem is where a proof rests on an axiom, and a `sorry` or `axiom` token
  anywhere in maintained Lean is the source scan's.
- A scan that read no theorem in a family fails, so a renamed family or an emptied import cannot make it pass
  (guard 23).

Usage, after `./scripts/lake.sh build Kernel kernelRun`: `./scripts/lake.sh run scripts/kernel-axioms.lean`. Prints one
line per finding and exits 1 when it prints any; on success prints the theorem counts it read. `--self-test`
elaborates the fixture below with violations seeded (guard 23) and exits 0 only when each is reported, no allowed or
out-of-scope theorem is, and a scan of an environment with no kernel fails.
-/

open Lean

namespace KernelAxioms

/-- The axioms a proof of the kernel may rest on: the standard set, which every classical argument in Lean uses. -/
def allowed : List Name := [`propext, `Quot.sound, `Classical.choice]

/-- The module families whose theorems are read; each must yield one, so a renamed family cannot empty the scan. -/
def families : List Name := [`Kernel.Laws, `Kernel.Proofs, `Kernel.State.Map, `Kernel.IL.Codec.Value]

structure Config where
  /-- The module a declaration belongs to; the fixture maps by namespace, a real scan by the module table. -/
  moduleOf : Name → Option Name
  /-- The module families read; a test narrows or widens them. -/
  families : List Name := families

/-- Every theorem read, with the family of its module, in no particular order. -/
def theoremsRead (env : Environment) (config : Config) : Array (Name × Name × Name) := Id.run do
  let mut found : Array (Name × Name × Name) := #[]
  for (declaration, info) in env.constants.toList do
    unless info matches .thmInfo _ do continue
    let some module := config.moduleOf declaration | continue
    let some family := config.families.find? (·.isPrefixOf module) | continue
    found := found.push (family, module, declaration)
  return found

/-- Every finding and the number of theorems read per family. -/
def scan (env : Environment) (config : Config) : CoreM (Array String × List (Name × Nat)) := do
  let theorems := theoremsRead env config
  let mut findings : Array String := #[]
  for (_, module, declaration) in theorems do
    for axiomName in ← collectAxioms declaration do
      unless allowed.contains axiomName do
        findings := findings.push
          s!"AX {module} {privateToUserName declaration}: depends on the axiom {privateToUserName axiomName}"
  let counts := config.families.map fun family => (family, (theorems.filter (·.1 == family)).size)
  for (family, count) in counts do
    if count == 0 then findings := findings.push s!"AX {family}: read no theorem, so the scan read nothing there"
  return (findings.qsort (· < ·), counts)

def run (env : Environment) (config : Config) : IO (Array String × List (Name × Nat)) :=
  Prod.fst <$> (scan env config).toIO { fileName := "kernel-axioms", fileMap := default } { env }

/-- A self-contained kernel that seeds one theorem per forbidden axiom, one hidden by `private`, and one in a family
the scan does not read, beside theorems that rest on no axiom, on every allowed one and on kernel reduction alone. -/
def fixture : String := "
namespace Kernel
namespace Laws.Seed
axiom projectAxiom : False
theorem plain : 1 + 1 = 2 := rfl
theorem classical (p : Prop) : p ∨ ¬p := Classical.em p
theorem kernelDecided : 3 < 5 := by decide +kernel
theorem usesSorry : 1 = 2 := sorry
theorem usesNative : 2 + 2 = 4 := by native_decide
set_option linter.deprecated false in
theorem usesOfReduceBool (a b : Bool) (h : Lean.reduceBool a = b) : a = b := Lean.ofReduceBool a b h
theorem usesProjectAxiom : 1 = 2 := absurd projectAxiom (by simp)
private theorem hiddenSorry : 1 = 2 := sorry
end Laws.Seed
namespace Proofs.Seed
theorem provedPlain : 2 + 2 = 4 := rfl
theorem provedSorry : 1 = 2 := sorry
end Proofs.Seed
namespace State.Map
theorem sharedPlain : 2 + 2 = 4 := rfl
theorem sharedSorry : 1 = 2 := sorry
end State.Map
namespace IL.Codec.Value
theorem wrappedPlain : 2 + 2 = 4 := rfl
theorem wrappedSorry : 1 = 2 := sorry
end IL.Codec.Value
namespace Step
theorem outsideSorry : 1 = 2 := sorry
end Step
end Kernel
"

/-- Which fixture namespace is a module: the one that holds the declaration. -/
def fixtureModuleOf (declaration : Name) : Option Name :=
  let declaration := privateToUserName declaration
  [`Kernel.Laws.Seed, `Kernel.Proofs.Seed, `Kernel.State.Map, `Kernel.IL.Codec.Value, `Kernel.Step].find? (·.isPrefixOf declaration)

/-- The seeded violations, each as the scan reports it (`Lean.reduceBool` carries `Lean.trustCompiler` beside
`Lean.ofReduceBool`); Lean names the axiom `native_decide` adds, so only its prefix is fixed. -/
def expected : List String := [
  "AX Kernel.IL.Codec.Value Kernel.IL.Codec.Value.wrappedSorry: depends on the axiom sorryAx",
  "AX Kernel.Laws.Seed Kernel.Laws.Seed.hiddenSorry: depends on the axiom sorryAx",
  "AX Kernel.Laws.Seed Kernel.Laws.Seed.usesNative: depends on the axiom " ++
    "Kernel.Laws.Seed.usesNative._native.native_decide.",
  "AX Kernel.Laws.Seed Kernel.Laws.Seed.usesOfReduceBool: depends on the axiom Lean.ofReduceBool",
  "AX Kernel.Laws.Seed Kernel.Laws.Seed.usesOfReduceBool: depends on the axiom Lean.trustCompiler",
  "AX Kernel.Laws.Seed Kernel.Laws.Seed.usesProjectAxiom: depends on the axiom Kernel.Laws.Seed.projectAxiom",
  "AX Kernel.Laws.Seed Kernel.Laws.Seed.usesSorry: depends on the axiom sorryAx",
  "AX Kernel.Proofs.Seed Kernel.Proofs.Seed.provedSorry: depends on the axiom sorryAx",
  "AX Kernel.State.Map Kernel.State.Map.sharedSorry: depends on the axiom sorryAx"]

def selfTest : IO UInt32 := do
  let base ← importModules #[{ module := `Init }] {} (loadExts := true)
  let (env, messages) ← Elab.process fixture base {} (some "kernel-axioms-fixture")
  if messages.hasErrors then
    for message in messages.toList do IO.eprintln (← message.toString)
    IO.eprintln "the self-test fixture did not elaborate"
    return 1
  let (findings, _) ← run env { moduleOf := fixtureModuleOf }
  let mut failed := false
  -- The findings are exactly the seeds: none missed, and none for an allowed axiom, a plain theorem or an unread one.
  for seed in expected do
    unless findings.any (·.startsWith seed) do
      IO.eprintln s!"self-test: the seeded violation was not reported: {seed}"
      failed := true
  for line in findings do
    unless expected.any (line.startsWith ·) do
      IO.eprintln s!"self-test: a theorem that is allowed or out of scope was reported: {line}"
      failed := true
  let (withMissing, _) ← run env { moduleOf := fixtureModuleOf, families := families ++ [`Kernel.Missing] }
  unless withMissing.contains "AX Kernel.Missing: read no theorem, so the scan read nothing there" do
    IO.eprintln "self-test: a family with no theorem did not fail the scan"
    failed := true
  let (empty, _) ← run base { moduleOf := fixtureModuleOf }
  unless families.all fun family => empty.contains s!"AX {family}: read no theorem, so the scan read nothing there" do
    IO.eprintln "self-test: a scan of an environment with no kernel did not fail"
    failed := true
  if failed then
    for line in findings do IO.eprintln line
    return 1
  for line in findings do IO.println line
  IO.println "kernel-axioms self-test: every seeded violation was reported and the empty input failed"
  return 0

end KernelAxioms

open KernelAxioms in
unsafe def main (arguments : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  if arguments.contains "--self-test" then return ← selfTest
  let env ← importModules #[{ module := `Kernel, importAll := true }] {} (loadExts := true)
  let moduleOf (declaration : Name) : Option Name :=
    (env.getModuleIdxFor? declaration).bind fun idx => env.header.moduleNames[idx.toNat]?
  let (findings, counts) ← run env { moduleOf }
  for line in findings do IO.println line
  if findings.isEmpty then
    let read := ", ".intercalate (counts.map fun (family, count) => s!"{count} in {family}")
    IO.println s!"kernel-axioms: {read} depend only on {", ".intercalate (allowed.map toString)}"
  return if findings.isEmpty then 0 else 1
