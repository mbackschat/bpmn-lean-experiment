import Lean

/-!
The proof-estate rules of guard 6 of the [kernel architecture](../docs/kernel/ARCHITECTURE-SPEC.md#guardrails-against-degradation),
read from the built environment because which constants a theorem's claim or a premise names is only visible after
elaboration; guards 17 and 18 and KD7's rules are [the effects scan](kernel-effects.lean).

- No pairwise proof estate (KD8 of [the rewrite-2 proposal](../docs/REWRITE-2-PROPOSAL.md)): no theorem, in any kernel
  module, states one claim about two distinct `QueuingMechanism` constructors or two distinct wait kinds (`OpenKind`).
- Ghost premises over the derived ghost only (KD8): no premise (a `Prop`-valued definition, a field of a `Prop`
  structure, a theorem's hypothesis) quantifies ghost data universally unless a derivation carries it. A lineage counts
  only as the derived (final) lineage of a carrier (`Paired.Derived`, `Idle.GhostDrains`) that starts from the rule's
  start lineages at its start state or from the rule's next lineages of a lineage already carried, never from a bound
  lineage, which `Derived.refl` relates to itself; a branch list or a branch counts once a hypothesis relates it to
  carried or given ghost data; a `Paired.Rule`, a `Ghost.Birth` or a `Ghost.FanOut` never counts. A premise over every
  lineage satisfying `Holds` was refuted by a fan-out ordering every pair (review F1, the third instance of the class),
  and one over a lineage bound only as a derivation's start, over every rule or over every pair of branches by the
  degenerate ghost (the K5a correction audit's N2).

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

/-- The user names of every `match` helper, private or not. -/
def matcherNames (env : Environment) : NameSet :=
  env.constants.fold (init := {}) fun names declaration _ =>
    if (Match.Extension.getMatcherInfo? env declaration).isSome then names.insert (privateToUserName declaration) else names

/-- A `match` helper's equation or splitter. Lean generates them on demand, private to the module that first unfolds the
match, and records them in no `.olean` (`Lean.Meta.Match.matchEqnsExt`), while the helper may be private to its own
module: so one is known only by its user name, a helper's followed by `eq_<n>` or `splitter`. Each binds one
alternative per constructor, so the pairwise scan would read every equation of a wait-kind match as one claim naming
every kind (Verify run 48339039922: `Kernel.Laws.State` unfolding `OpenKind.view` of `Kernel.State.Wait`). -/
def isMatchEquation (matchers : NameSet) (declaration : Name) : Bool :=
  match privateToUserName declaration with
  | .str helper last => (last.startsWith "eq_" || last == "splitter") && matchers.contains helper
  | _ => false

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
  let matchers := matcherNames env
  for (declaration, module, statement) in theorems do
    if isGenerated env declaration || isMatchEquation matchers declaration then continue
    for claim in claims statement do
      for (_, constructors) in families do
        let named := constructors.filter claim.contains
        if named.length ≥ 2 then
          findings := findings.push s!"KD8 {module} {declaration}: one claim names {named}"
  return findings

/-- The proof-only provenance ghost's lineage relation (KD8). -/
def ghostLineage : Name := `Kernel.Proofs.Concurrency.Paired.Lineage

/-- The branch type a lineage lists. -/
def ghostBranch : Name := `Kernel.Proofs.Concurrency.Ghost.Branch

/-- The ghost choices no carrier binds: a rule, a birth and a fan-out. A premise over every one of them meets the
degenerate one, which orders every pair (`Paired.degenerate_refutes`). -/
def ghostFixedHeads : List Name :=
  [`Kernel.Proofs.Concurrency.Paired.Rule, `Kernel.Proofs.Concurrency.Ghost.Birth, `Kernel.Proofs.Concurrency.Ghost.FanOut]

/-- The relations that carry the ghost a rule derives along a run, the only binders of a lineage in a premise. -/
def ghostCarriers : List Name := [`Kernel.Proofs.Concurrency.Paired.Derived, `Kernel.Proofs.Concurrency.Idle.GhostDrains]

/-- The rule's start lineages, read at a state: the one start a carrier may begin from besides `ruleNext`. -/
def ruleStart : Name := `Kernel.Proofs.Concurrency.Paired.Rule.start

/-- The rule's lineages after a unit run, from the lineages before it. -/
def ruleNext : Name := `Kernel.Proofs.Concurrency.Paired.Rule.next

/-- The state type a carrier's lineages are read at. -/
def ghostState : Name := `Kernel.State

/-- The codomain under every binder of a function type. -/
partial def finalCodomain : Expr → Expr
  | .forallE _ _ body _ => finalCodomain body
  | .mdata _ e => finalCodomain e
  | e => e

/-- The domains of a type's binders, outermost first. -/
partial def domains : Expr → List Expr
  | .forallE _ domain body _ => domain :: domains body
  | .mdata _ e => domains e
  | _ => []

/-- Whether a type is an application of `head`. -/
def headed (head : Name) (type : Expr) : Bool := type.consumeMData.getAppFn.isConstOf head

/-- What a binder chooses of the ghost, and so what may carry it. -/
inductive Choice where
  /-- A lineage relation, carried only as a carrier's derived (final) lineage. -/
  | lineage
  /-- One item's lineage or a branch, carried by a hypothesis that relates it to carried or given ghost data. -/
  | part
  /-- A rule, a birth or a fan-out, which no carrier binds. -/
  | fixed
  deriving BEq

/-- What a binder type chooses of the ghost: a lineage (`Paired.Lineage`, or a relation into `Prop` over branch lists),
a branch list or a branch, a rule, a birth or a fan-out. -/
def choiceOf (type : Expr) : Option Choice :=
  let type := type.consumeMData
  if type.isForall then
    if (finalCodomain type).isProp && type.getUsedConstants.contains ghostBranch then some .lineage else none
  else if headed ghostLineage type then some .lineage
  else if headed ghostBranch type then some .part
  else if headed ``List type && type.getAppNumArgs == 1 && headed ghostBranch type.appArg! then some .part
  else if ghostFixedHeads.any (headed · type) then some .fixed
  else none

/-- Where a carrier's arguments hold the lineages it starts and ends with, and the state each is read at. -/
structure Layout where
  arity : Nat
  startState : Nat
  startLineage : Nat
  finalState : Nat
  finalLineage : Nat

/-- A carrier's layout from its type: exactly two lineage indices, the start and the derived one, each after its state.
None when the carrier has another shape, which fails the scan rather than misreading it. -/
def carrierLayout (env : Environment) (carrier : Name) : Option Layout := do
  let info ← env.find? carrier
  let types := (domains info.type).toArray
  match (List.range types.size).filter (fun index => headed ghostLineage types[index]!) with
  | [start + 1, final + 1] =>
    if headed ghostState types[start]! && headed ghostState types[final]! then
      some { arity := types.size, startState := start, startLineage := start + 1, finalState := final,
             finalLineage := final + 1 }
    else none
  | _ => none

/-- Whether `start` is a lineage the rule derives at `state`, where a carrier beginning there may start: the rule's start
lineages at `state`, or its next lineages into `state` from lineages `carried` ends with at the state the run left. -/
def anchored (carried : List (Expr × Expr)) (start state : Expr) : Bool :=
  let start := start.consumeMData
  let args := start.getAppArgs
  (start.getAppFn.isConstOf ruleStart && args.back? == some state) ||
    (start.getAppFn.isConstOf ruleNext && args.size ≥ 3 && args[args.size - 2]! == state &&
      carried.any fun (lineage, ended) => lineage == args.back! && ended == args[args.size - 3]!)

/-- What a premise binds outside the telescope being read: the lineages a carrier derives, each with the state it ends
at, and the ghost data the premise does not choose (a parameter of its definition, a binder of its theorem or
constructor, a lineage or part already carried). -/
structure GhostScope where
  carried : List (Expr × Expr) := []
  given : List Expr := []
  depth : Nat := 0

/-- A telescope's binders, each instantiated with a fresh free variable, and its body. -/
partial def openBinders (e : Expr) (depth : Nat) (binders : Array (Name × Expr × Expr)) :
    Array (Name × Expr × Expr) × Expr × Nat :=
  match e with
  | .forallE name domain body _ =>
    let fresh := mkFVar ⟨.num `_ghost depth⟩
    openBinders (body.instantiate1 fresh) (depth + 1) (binders.push (name, fresh, domain))
  | .mdata _ e => openBinders e depth binders
  | e => (binders, e, depth)

/-- Repeats `step` from `start` until it adds nothing, at most `bound` times. -/
def saturate {α : Type} (bound : Nat) (step : List α → List α) (start : List α) : List α := Id.run do
  let mut current := start
  for _ in [0:bound] do
    let next := step current
    if next.length == current.length then return current
    current := next
  return current

/-- The ghost choices a premise quantifies universally that no carrier binds, by binder name. A lineage counts as
carried only as a carrier's derived lineage, from the rule's start lineages at the carrier's start state or from the
rule's next lineages of a lineage already carried; a free start lineage does not, since `Derived.refl` relates every
lineage to itself. A branch list or a branch counts once a hypothesis relates it to a carried or given lineage, list,
branch, rule or birth (`g x l`, `Parts lx ly a b`, `l = common ++ a :: rest`). A rule, a birth or a fan-out never does. -/
partial def freeChoices (layouts : List (Name × Layout)) (scope : GhostScope) (premise : Expr) : List Name :=
  match premise with
  | .forallE .. =>
    if (finalCodomain premise).isSort then [] else
    let (binders, body, depth) := openBinders premise scope.depth #[]
    let bound := binders.toList.filterMap fun (_, fresh, domain) => (choiceOf domain).map (fresh, ·)
    let hypotheses := binders.toList.map (·.2.2)
    let carried := saturate (hypotheses.length + 1) (fun carried => hypotheses.foldl (init := carried) fun carried hypothesis =>
      let hypothesis := hypothesis.consumeMData
      let args := hypothesis.getAppArgs
      match hypothesis.getAppFn.constName?.bind (layouts.lookup ·) with
      | some layout =>
        let final := args.getD layout.finalLineage default
        if args.size == layout.arity && bound.contains (final, .lineage) && !carried.any (·.1 == final) &&
            anchored carried (args.getD layout.startLineage default) (args.getD layout.startState default) then
          carried ++ [(final, args.getD layout.finalState default)]
        else carried
      | none => carried) scope.carried
    let given := scope.given ++ carried.map (·.1)
    let given := saturate (bound.length + 1) (fun given => bound.foldl (init := given) fun given (fresh, choice) =>
      if choice != .part || given.contains fresh then given
      else if hypotheses.any (fun hypothesis => hypothesis.containsFVar fresh.fvarId! &&
          given.any (hypothesis.containsFVar ·.fvarId!)) then given ++ [fresh]
      else given) given
    let inner := { scope with carried, given, depth }
    (binders.toList.filterMap fun (name, fresh, domain) =>
      if (choiceOf domain).isSome && !given.contains fresh then some name else none) ++
      hypotheses.flatMap (freeChoices layouts inner) ++ freeChoices layouts inner body
  | .lam _ domain body _ =>
    let fresh := mkFVar ⟨.num `_ghost scope.depth⟩
    let inner := { scope with given := if (choiceOf domain).isSome then scope.given ++ [fresh] else scope.given,
                              depth := scope.depth + 1 }
    freeChoices layouts scope domain ++ freeChoices layouts inner (body.instantiate1 fresh)
  | .app fn arg => freeChoices layouts scope fn ++ freeChoices layouts scope arg
  | .letE _ type value body _ =>
    freeChoices layouts scope type ++ freeChoices layouts scope value ++ freeChoices layouts scope body
  | .mdata _ e => freeChoices layouts scope e
  | .proj _ _ e => freeChoices layouts scope e
  | _ => []

/-- The hypotheses of a statement, the domains of its outer binders, under a scope that gives the ghost data those
binders bind. Its outer binders generalize, which a proof covers; a hypothesis is assumed, so a ghost choice quantified
inside one is a premise. -/
def statementPremises (type : Expr) : List (GhostScope × Expr) :=
  let (binders, _, depth) := openBinders type 0 #[]
  let given := binders.toList.filterMap fun (_, fresh, domain) => (choiceOf domain).map fun _ => fresh
  binders.toList.map fun (_, _, domain) => ({ given, depth }, domain)

/-- A definition's body under a scope that gives its parameters' ghost data. -/
partial def definitionPremise (value : Expr) (scope : GhostScope := {}) : GhostScope × Expr :=
  match value with
  | .lam _ domain body _ =>
    let fresh := mkFVar ⟨.num `_ghost scope.depth⟩
    definitionPremise (body.instantiate1 fresh)
      { scope with given := if (choiceOf domain).isSome then scope.given ++ [fresh] else scope.given,
                   depth := scope.depth + 1 }
  | .mdata _ e => definitionPremise e scope
  | body => (scope, body)

/-- A `Prop` inductive's structural recursion, `brecOn` and `below` with its constructors, which restates the
inductive's constructors over a motive and which Lean tags no auxiliary recursor. -/
def inductiveRecursion (env : Environment) (declaration : Name) : Bool :=
  let generated : Name → Bool
    | .str parent last => ["brecOn", "below"].contains last && (env.find? parent matches some (.inductInfo _))
    | _ => false
  generated declaration || generated declaration.getPrefix

/-- KD8, review F1 and the K5a correction audit's N2: every kernel premise (a `Prop`-valued definition, a field of a
`Prop` structure or inductive, a theorem's hypothesis) that quantifies a rule, a birth, a fan-out, a lineage, a branch
list or a branch universally where no carrier binds it (`freeChoices`). Such a premise ranges over ghosts no derivation
carries, and a degenerate ghost, ordering every pair, refutes it wherever two units run together. A ghost type,
carrier or rule lineage missing from the environment or of another shape fails, and so does a scan that reads no premise
over the ghost, so a rename cannot read as clean (guard 23). -/
def ghostFindings (env : Environment) (moduleOf : Name → Option Name) : Array String := Id.run do
  let mut findings : Array String := #[]
  for required in ghostLineage :: ghostBranch :: ghostFixedHeads ++ ghostCarriers ++ [ruleStart, ruleNext] do
    unless env.contains required do
      findings := findings.push s!"KD8 ghost: {required} is not in the environment, so the ghost premise scan read nothing"
  let mut layouts : List (Name × Layout) := []
  for carrier in ghostCarriers do
    match carrierLayout env carrier with
    | some layout => layouts := layouts ++ [(carrier, layout)]
    | none =>
      findings := findings.push
        s!"KD8 ghost: {carrier} has no start and derived lineage each after its state, so the ghost premise scan read nothing"
  let tail (name : Name) := match env.find? name with
    | some info => (domains info.type).reverse
    | none => []
  unless (match tail ruleNext with
      | lineage :: after :: before :: _ => headed ghostLineage lineage && headed ghostState after && headed ghostState before
      | _ => false) && (match tail ruleStart with
      | state :: _ => headed ghostState state
      | _ => false) do
    findings := findings.push
      s!"KD8 ghost: {ruleStart} or {ruleNext} no longer ends in its states and lineage, so the ghost premise scan read nothing"
  let mut read := 0
  for (declaration, info) in env.constants.toList do
    let some module := moduleOf declaration | continue
    unless (`Kernel).isPrefixOf module && !isGenerated env declaration do continue
    if ghostCarriers.contains declaration || inductiveRecursion env declaration then continue
    let premises : List (GhostScope × Expr) := match info with
      | .defnInfo value => if (finalCodomain value.type).isProp then [definitionPremise value.value] else []
      | .thmInfo value => statementPremises value.type
      | .inductInfo value =>
        if (finalCodomain value.type).isProp then
          value.ctors.flatMap fun ctor => match env.find? ctor with
            | some (.ctorInfo ctorValue) => statementPremises ctorValue.type
            | _ => []
        else []
      | _ => []
    for (scope, premise) in premises do
      unless premise.getUsedConstants.any (fun used => used == ghostBranch || used == ghostLineage ||
        ghostFixedHeads.contains used) do continue
      read := read + 1
      for name in freeChoices layouts scope premise do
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
private def OpenKind.view : OpenKind → Nat
  | .timer detail => detail
  | .message detail => detail + 1
-- Stands in for an equation Lean generates on demand for this helper (`isMatchEquation`), which an in-process
-- elaboration does not list among the environment's constants; its alternatives name every kind.
theorem OpenKind.view.match_1.eq_9 (detail : Nat) (_ : Awaits (.timer detail)) : Awaits (.message detail) := trivial
namespace Laws.State
theorem bundledKinds : (∀ detail, Awaits (.timer detail)) ∧ ∀ detail, Awaits (.message detail) :=
  ⟨fun _ => trivial, fun _ => trivial⟩
theorem seededKindPair (detail : Nat) (_ : Awaits (.timer detail)) : Awaits (.message detail) := trivial
theorem seededMechanismPair (queued : QueuingMechanism → Prop) (_ : queued .split) : queued .instances ∨ True :=
  .inr trivial
end Laws.State
structure State where
  tag : Nat
namespace Proofs.Concurrency.Ghost
structure Branch where
  tag : Nat
def Branch.Sibling (a b : Branch) : Prop := a.tag ≠ b.tag
def Branch.Ordered (a b : Branch) : Prop := a.tag < b.tag
def Parts (left right : List Branch) (a b : Branch) : Prop := a ∈ left ∧ b ∈ right ∧ a.Sibling b
structure Birth where
  born : Nat → Prop
structure FanOut where
  width : Nat
end Proofs.Concurrency.Ghost
namespace Proofs.Concurrency.Paired
open Ghost
abbrev Lineage := Nat → List Branch → Prop
structure Rule where
  start : State → Lineage
  root : State → List Branch
def Rule.next (rule : Rule) (_state after : State) (g : Lineage) : Lineage := fun x l => g x l ∨ l = rule.root after
inductive Derived (rule : Rule) : State → Lineage → State → Lineage → Prop where
  | refl (s : State) (g : Lineage) : Derived rule s g s g
def Holds (g : Lineage) : Prop := ∀ x, ∃ l, g x l
def seededUnordered : Prop :=
  ∀ (lineage : Nat → List Branch → Prop), Holds lineage → ∀ x l, lineage x l → l ≠ []
structure SeededSteps : Prop where
  births : ∀ (g : Lineage), Holds g → ∃ birth : Birth, birth.born 0
theorem seededConsumer (_ : ∀ (fan : FanOut), fan.width = 0) : True := trivial
theorem generalized (g : Lineage) (holds : Holds g) : Holds g := holds
def derivedUnordered (rule : Rule) (start : State) : Prop :=
  ∀ s g x y lx ly (a b : Branch), Derived rule start (rule.start start) s g → g x lx → g y ly → Parts lx ly a b →
    ¬ a.Ordered b
def keptParts (rule : Rule) (start : State) : Prop :=
  ∀ s g x lu common rest (a : Branch), Derived rule start (rule.start start) s g → g x lu →
    lu = common ++ a :: rest → common ≠ []
-- The K5a correction audit's N2 bypasses: a lineage bound only as a derivation's start, which `Derived.refl` makes any
-- lineage; every rule; every pair of branches; every pair of branch lists.
def seededFromAny (rule : Rule) : Prop :=
  ∀ s g x y lx ly (a b : Branch), Derived rule s g s g → g x lx → g y ly → Parts lx ly a b → ¬ a.Ordered b
def seededEveryRule (start : State) : Prop := ∀ rule : Rule, derivedUnordered rule start
def seededSiblings : Prop := ∀ a b : Branch, a.Sibling b → ¬ a.Ordered b
def seededLists : Prop := ∀ (left right : List Branch) a b, Parts left right a b → ¬ a.Ordered b
end Proofs.Concurrency.Paired
namespace Proofs.Concurrency.Idle
open Paired
inductive GhostDrains (rule : Rule) : State → Lineage → State → Lineage → Prop where
  | refl (s : State) (g : Lineage) : GhostDrains rule s g s g
def drainedUnordered (rule : Rule) (start : State) : Prop :=
  ∀ s0 g0 s1 s g x l, Derived rule start (rule.start start) s0 g0 → GhostDrains rule s1 (rule.next s0 s1 g0) s g →
    g x l → l ≠ []
-- A drain whose start lineages continue a carried lineage from a state its derivation did not end at.
def seededDetached (rule : Rule) (start : State) : Prop :=
  ∀ s0 g0 s1 s g x l, Derived rule start (rule.start start) s0 g0 → GhostDrains rule s1 (rule.next s1 s1 g0) s g →
    g x l → l ≠ []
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
  "Kernel.Proofs.Concurrency.Paired.seededConsumer: fan ranges over ghosts no derivation carries",
  "Kernel.Proofs.Concurrency.Paired.seededFromAny: g ranges over ghosts no derivation carries",
  "Kernel.Proofs.Concurrency.Paired.seededEveryRule: rule ranges over ghosts no derivation carries",
  "Kernel.Proofs.Concurrency.Paired.seededSiblings: a ranges over ghosts no derivation carries",
  "Kernel.Proofs.Concurrency.Paired.seededLists: left ranges over ghosts no derivation carries",
  "Kernel.Proofs.Concurrency.Idle.seededDetached: g ranges over ghosts no derivation carries"]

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
  if (pairs.splitOn "match_").length > 1 then
    IO.eprintln "self-test: a compiler-generated match equation was reported as pairwise"
    failed := true
  -- An equation another module generated for this module's private helper, as `isMatchEquation` describes.
  let privateEquation := (Name.mkNum (`_private ++ `Kernel.Laws.State) 0) ++ `Kernel.OpenKind.view.match_1.eq_1
  unless isMatchEquation (matcherNames env) privateEquation do
    IO.eprintln s!"self-test: {privateEquation} is not read as generated"
    failed := true
  unless (pairwiseFindings base fixtureModuleOf).any (fun line => (line.splitOn "read nothing").length > 1) do
    IO.eprintln "self-test: a pairwise scan of an environment with no kernel did not fail"
    failed := true
  let ghost := "\n".intercalate (ghostFindings env fixtureModuleOf).toList
  for expected in expectedGhost do
    unless (ghost.splitOn expected).length > 1 do
      IO.eprintln s!"self-test: the seeded ghost premise was not reported: {expected}"
      failed := true
  for clean in ["derivedUnordered", "keptParts", "drainedUnordered", "generalized", "Holds:", "Derived:",
      "GhostDrains:", "read nothing"] do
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
