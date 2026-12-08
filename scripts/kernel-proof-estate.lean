import Lean

/-!
The proof-estate rules of guard 6 of the [kernel architecture](../docs/kernel/ARCHITECTURE-SPEC.md#guardrails-against-degradation),
read from the built environment because which constants a theorem's claim or a premise names is only visible after
elaboration; guards 17 and 18 and KD7's rules are [the effects scan](kernel-effects.lean).

- No pairwise proof estate (KD8 of [the rewrite-2 proposal](../docs/REWRITE-2-PROPOSAL.md)): no theorem, in any kernel
  module, states one claim about two distinct `QueuingMechanism` constructors or two distinct wait kinds (`OpenKind`).
- Ghost premises over the derived ghost only (KD8): no premise (a `Prop`-valued definition, a field of a `Prop`
  structure, a theorem's hypothesis) quantifies a lineage, a `Ghost.Birth` or a `Ghost.FanOut` universally unless a later
  hypothesis of the carrier relations (`Paired.Derived`, `Idle.GhostDrains`) binds it: a premise over every lineage
  satisfying `Holds` was refuted by a fan-out ordering every pair (review F1, the third instance of the class).

Usage, after `./scripts/lake.sh build Kernel kernelRun`: `./scripts/lake.sh run scripts/kernel-proof-estate.lean`.
Prints one line per finding and exits 1 when it prints any. `--self-test` elaborates the fixture below with violations
seeded (guard 23) and exits 0 only when each is reported, no claim over one wait kind and no derived ghost premise is,
and when a scan of an environment with no kernel fails.
-/

open Lean Meta

namespace KernelProofEstate

/-- Compiler-generated declarations (recursors and their helpers, match helpers), which the ghost premise scan skips. The
same predicate as `isGenerated` in [the effects scan](kernel-effects.lean), which a script cannot import. A private
declaration's name starts with `_private`, which `Name.isInternal` alone counts as generated, so it is read without that
prefix. -/
def isGenerated (env : Environment) (declaration : Name) : Bool :=
  (privateToUserName declaration).isInternal || declaration.hasMacroScopes || isAuxRecursor env declaration ||
    isAuxRecursor env declaration.getPrefix ||
    isNoConfusion env declaration || env.isProjectionFn declaration ||
    (Match.Extension.getMatcherInfo? env declaration).isSome ||
    (Match.Extension.getMatcherInfo? env declaration.getPrefix).isSome ||
    (match declaration with
     | .str _ last => ["sizeOf", "ctorIdx", "toCtorIdx", "injEq", "inj", "sizeOf_spec", "noConfusionType", "ctorElimType"].contains last
     | _ => false)

/-- The families KD8 keeps out of pairwise statements: the mechanisms that queue more than one unit in a closure, and
the wait kinds. Commutation is proved once over footprints (`docs/kernel/ARCHITECTURE-SPEC.md#modules-and-build-shape`),
so a theorem relating two members of one of them is the per-pair estate the first rewrite grew. -/
def pairFamilies : List Name := [`Kernel.QueuingMechanism, `Kernel.OpenKind]

/-- The separate claims a statement makes: a conjunction's conjuncts, each under the binders and hypotheses above it,
whose constants every claim below them shares. `∀ d, P (.timer d)) ∧ ∀ d, P (.message d)` is two claims, each about
one wait kind, and proves no more than two theorems would; `P .timer → Q .message` is one claim relating both. -/
partial def claims (statement : Expr) : List (Array Name) :=
  match statement.consumeMData with
  | .forallE _ domain body _ => (claims body).map (domain.getUsedConstants ++ ·)
  | claim =>
    if claim.isAppOfArity ``And 2 then claims claim.appFn!.appArg! ++ claims claim.appArg!
    else [claim.getUsedConstants]

/-- KD8: every kernel theorem one of whose claims names two distinct constructors of one `pairFamilies` type. A family
missing from the environment fails, so a renamed type cannot read as clean. -/
def pairwiseFindings (env : Environment) (moduleOf : Name → Option Name) : Array String := Id.run do
  let mut findings : Array String := #[]
  let mut families : Array (Name × List Name) := #[]
  for family in pairFamilies do
    match env.find? family with
    | some (.inductInfo info) => families := families.push (family, info.ctors)
    | _ => findings := findings.push s!"KD8: {family} is not in the environment, so the pairwise scan read nothing"
  let theorems := env.constants.fold (init := #[]) fun found declaration info =>
    match info, moduleOf declaration with
    | .thmInfo statement, some module => if (`Kernel).isPrefixOf module then found.push (declaration, module, statement.type) else found
    | _, _ => found
  for (declaration, module, statement) in theorems do
    for claim in claims statement do
      for (_, constructors) in families do
        let named := constructors.filter claim.contains
        if named.length ≥ 2 then
          findings := findings.push s!"KD8 {module} {declaration}: one claim names {named}"
  return findings

/-- The proof-only provenance ghost's choices (KD8): a lineage relation, a birth, a fan-out. -/
def ghostChoiceHeads : List Name :=
  [`Kernel.Proofs.Concurrency.Ghost.Birth, `Kernel.Proofs.Concurrency.Ghost.FanOut, `Kernel.Proofs.Concurrency.Paired.Lineage]

/-- The branch type a lineage relation lists. -/
def ghostBranch : Name := `Kernel.Proofs.Concurrency.Ghost.Branch

/-- The relations that carry the ghost a rule derives along a run, the only binders of a ghost choice in a premise. -/
def ghostCarriers : List Name := [`Kernel.Proofs.Concurrency.Paired.Derived, `Kernel.Proofs.Concurrency.Idle.GhostDrains]

/-- The codomain under every binder of a function type. -/
partial def finalCodomain : Expr → Expr
  | .forallE _ _ body _ => finalCodomain body
  | .mdata _ e => finalCodomain e
  | e => e

/-- A binder type that chooses ghost data: a birth, a fan-out, or a relation into `Prop` over branch lists. -/
def isGhostChoice (type : Expr) : Bool :=
  let type := type.consumeMData
  (type.getAppFn.constName?.any ghostChoiceHeads.contains) ||
    (type.isForall && (finalCodomain type).isProp && type.getUsedConstants.contains ghostBranch)

/-- A later binder of the same chain is a carrier hypothesis naming the bound variable `index`. -/
partial def carried (body : Expr) (index : Nat) : Bool :=
  match body.consumeMData with
  | .forallE _ domain rest _ =>
    (domain.consumeMData.getAppFn.constName?.any ghostCarriers.contains && domain.hasLooseBVar index) ||
      carried rest (index + 1)
  | _ => false

/-- The ghost choices a premise quantifies universally with no carrier hypothesis binding them, by binder name. -/
partial def freeChoices (premise : Expr) : List Name :=
  match premise with
  | .forallE name domain body _ =>
    (if isGhostChoice domain && !carried body 0 then [name] else []) ++ freeChoices domain ++ freeChoices body
  | .lam _ domain body _ => freeChoices domain ++ freeChoices body
  | .app fn arg => freeChoices fn ++ freeChoices arg
  | .letE _ type value body _ => freeChoices type ++ freeChoices value ++ freeChoices body
  | .mdata _ e => freeChoices e
  | .proj _ _ e => freeChoices e
  | _ => []

/-- The hypotheses of a statement: the domains of its outer binders. Its outer binders generalize, which a proof
covers; a hypothesis is assumed, so a ghost choice quantified inside one is a premise. -/
partial def hypotheses : Expr → List Expr
  | .forallE _ domain body _ => domain :: hypotheses body
  | .mdata _ e => hypotheses e
  | _ => []

/-- KD8, review F1: every kernel premise (a `Prop`-valued definition, a field of a `Prop` structure or inductive, a
theorem's hypothesis) that quantifies a lineage, a birth or a fan-out universally without a carrier hypothesis binding
it. Such a premise ranges over ghosts no derivation carries, and a fan-out ordering every pair refutes it wherever two
units run together. A ghost type or carrier missing from the environment fails, and so does a scan that reads no premise
over the ghost, so a rename cannot read as clean (guard 23). -/
def ghostFindings (env : Environment) (moduleOf : Name → Option Name) : Array String := Id.run do
  let mut findings : Array String := #[]
  for required in ghostBranch :: ghostChoiceHeads ++ ghostCarriers do
    unless env.contains required do
      findings := findings.push s!"KD8 ghost: {required} is not in the environment, so the ghost premise scan read nothing"
  let mut read := 0
  for (declaration, info) in env.constants.toList do
    let some module := moduleOf declaration | continue
    unless (`Kernel).isPrefixOf module && !isGenerated env declaration do continue
    if ghostCarriers.contains declaration then continue
    let premises : List Expr := match info with
      | .defnInfo value => if (finalCodomain value.type).isProp then [value.value] else []
      | .thmInfo value => hypotheses value.type
      | .inductInfo value =>
        if (finalCodomain value.type).isProp then
          value.ctors.flatMap fun ctor => match env.find? ctor with
            | some (.ctorInfo ctorValue) => hypotheses ctorValue.type
            | _ => []
        else []
      | _ => []
    for premise in premises do
      unless premise.getUsedConstants.any (fun used => used == ghostBranch || ghostChoiceHeads.contains used) do continue
      read := read + 1
      for name in freeChoices premise do
        findings := findings.push s!"KD8 ghost {module} {declaration}: {name} ranges over ghosts no derivation carries"
  if read == 0 then
    findings := findings.push "KD8 ghost: no premise over the ghost was read, so the ghost premise scan read nothing"
  return findings

/-- A self-contained kernel that seeds each violation once and keeps one clean statement of every shape. -/
def fixture : String := "
namespace Kernel
inductive QueuingMechanism where
  | split
  | instances
inductive OpenKind where
  | timer (detail : Nat)
  | message (detail : Nat)
def Awaits (_ : OpenKind) : Prop := True
namespace Laws.State
theorem bundledKinds : (∀ detail, Awaits (.timer detail)) ∧ ∀ detail, Awaits (.message detail) :=
  ⟨fun _ => trivial, fun _ => trivial⟩
theorem seededKindPair (detail : Nat) (_ : Awaits (.timer detail)) : Awaits (.message detail) := trivial
theorem seededMechanismPair (queued : QueuingMechanism → Prop) (_ : queued .split) : queued .instances ∨ True :=
  .inr trivial
end Laws.State
namespace Proofs.Concurrency.Ghost
structure Branch where
  tag : Nat
structure Birth where
  born : Nat → Prop
structure FanOut where
  width : Nat
end Proofs.Concurrency.Ghost
namespace Proofs.Concurrency.Paired
abbrev Lineage := Nat → List Ghost.Branch → Prop
inductive Derived : Lineage → Prop where
  | refl (g : Lineage) : Derived g
def Holds (g : Lineage) : Prop := ∀ x, ∃ l, g x l
def seededUnordered : Prop :=
  ∀ (lineage : Nat → List Ghost.Branch → Prop), Holds lineage → ∀ x l, lineage x l → l ≠ []
def derivedUnordered : Prop := ∀ (g : Lineage), Derived g → ∀ x l, g x l → l ≠ []
structure SeededSteps : Prop where
  births : ∀ (g : Lineage), Holds g → ∃ birth : Ghost.Birth, birth.born 0
theorem seededConsumer (_ : ∀ (fan : Ghost.FanOut), fan.width = 0) : True := trivial
theorem generalized (g : Lineage) (holds : Holds g) : Holds g := holds
end Proofs.Concurrency.Paired
namespace Proofs.Concurrency.Idle
inductive GhostDrains : Paired.Lineage → Prop where
  | refl (g : Paired.Lineage) : GhostDrains g
end Proofs.Concurrency.Idle
end Kernel
"

/-- Which fixture namespace is a module: `Kernel.Laws.State` for the pairwise theorems, a stand-in module otherwise. -/
def fixtureModuleOf (declaration : Name) : Option Name :=
  let declaration := privateToUserName declaration
  if (`Kernel.Laws.State).isPrefixOf declaration then some `Kernel.Laws.State
  else if (`Kernel).isPrefixOf declaration then some `Kernel.IL.Types
  else none

def expectedPairs : List String := [
  "Kernel.Laws.State.seededKindPair: one claim names [Kernel.OpenKind.timer, Kernel.OpenKind.message]",
  "Kernel.Laws.State.seededMechanismPair: one claim names [Kernel.QueuingMechanism.split, Kernel.QueuingMechanism.instances]"]

def expectedGhost : List String := [
  "Kernel.Proofs.Concurrency.Paired.seededUnordered: lineage ranges over ghosts no derivation carries",
  "Kernel.Proofs.Concurrency.Paired.SeededSteps: g ranges over ghosts no derivation carries",
  "Kernel.Proofs.Concurrency.Paired.seededConsumer: fan ranges over ghosts no derivation carries"]

def selfTest : IO UInt32 := do
  let base ← importModules #[{ module := `Init }] {} (loadExts := true)
  let (env, messages) ← Elab.process fixture base {} (some "kernel-proof-estate-fixture")
  if messages.hasErrors then
    for message in messages.toList do IO.eprintln (← message.toString)
    IO.eprintln "the self-test fixture did not elaborate"
    return 1
  let mut failed := false
  let pairs := "\n".intercalate (pairwiseFindings env fixtureModuleOf).toList
  for expected in expectedPairs do
    unless (pairs.splitOn expected).length > 1 do
      IO.eprintln s!"self-test: the seeded pairwise statement was not reported: {expected}"
      failed := true
  if (pairs.splitOn "bundledKinds").length > 1 then
    IO.eprintln "self-test: a conjunction of one-kind claims was reported as pairwise"
    failed := true
  unless (pairwiseFindings base fixtureModuleOf).any (fun line => (line.splitOn "read nothing").length > 1) do
    IO.eprintln "self-test: a pairwise scan of an environment with no kernel did not fail"
    failed := true
  let ghost := "\n".intercalate (ghostFindings env fixtureModuleOf).toList
  for expected in expectedGhost do
    unless (ghost.splitOn expected).length > 1 do
      IO.eprintln s!"self-test: the seeded ghost premise was not reported: {expected}"
      failed := true
  for clean in ["derivedUnordered", "generalized", "Holds:", "Derived:", "GhostDrains:", "read nothing"] do
    if (ghost.splitOn clean).length > 1 then
      IO.eprintln s!"self-test: the ghost premise scan reported {clean}, which reads only derived ghosts"
      failed := true
  unless (ghostFindings base fixtureModuleOf).any (fun line => (line.splitOn "read nothing").length > 1) do
    IO.eprintln "self-test: a ghost premise scan of an environment with no kernel did not fail"
    failed := true
  if failed then
    IO.eprintln pairs
    IO.eprintln ghost
    return 1
  IO.println "kernel-proof-estate self-test: every seeded violation was reported and the empty input failed"
  return 0

end KernelProofEstate

open KernelProofEstate in
unsafe def main (arguments : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  if arguments.contains "--self-test" then return ← selfTest
  let env ← importModules #[{ module := `Kernel, importAll := true }, { module := `Kernel.Run, importAll := true }]
    {} (loadExts := true)
  let moduleOf (declaration : Name) : Option Name :=
    (env.getModuleIdxFor? declaration).bind fun idx => env.header.moduleNames[idx.toNat]?
  let lines := (pairwiseFindings env moduleOf ++ ghostFindings env moduleOf).toList.eraseDups.toArray.qsort (· < ·)
  for line in lines do IO.println line
  return if lines.isEmpty then 0 else 1
