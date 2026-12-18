module

public import Kernel.IL.Types.Expression
public import Kernel.IL.Types.Lexical
public import Kernel.IL.Types.Options

/-! # References between definitions

Qualified names, the definition a process is bound to, a program's identity and a Call Activity's selector, with the
one query that says which carried definitions a selector admits. Part of `Kernel.IL.Types`, which re-exports it.
-/

public section

namespace Kernel

inductive CallBinding where
  | latest
  | deployment
  | version (value : ValueSource)
  | versionTag (value : ValueSource)

/-- `calledElement` is the attribute's text, `calledQName` the QName the reader resolved it to: `none` for an expression
or a prefix without a namespace binding (`Semantic.xsd` types `calledElement` as `xsd:QName`, PC-SCOPE-03). `inputs`
and `outputs` are each direction's copy list in document order, its Data Associations, then its `camunda:in` or
`camunda:out` entries (`VariableCopy`); admission refuses a `variables="all"` entry (`work.call.propagateAll`), a
`local="true"` one first (`mapping.local`). -/
structure CallWork where
  calledElement : ValueSource
  calledQName : Option QName := none
  binding : CallBinding := .latest
  tenant : Option ValueSource := none
  businessKeys : List Expression := []
  inputs : List VariableCopy := []
  outputs : List VariableCopy := []

/-- The definition a called process is bound to: its key and the namespace of the Definitions that declare it.
`version` to `tenant` name a binding of a Call Activity, `none` for the process this program carries; `deployment` is
the deploy ordinal of the deployment that carries it; `sourceSha256` pins the source (PC-SCOPE-03). -/
structure DefinitionRef where
  key : String
  «namespace» : Option String := none
  version : Option Nat := none
  versionTag : Option String := none
  deployment : Option Nat := none
  tenant : Option String := none
  sourceSha256 : Option String := none
  deriving DecidableEq

/-- `namespace` is the root process's Definitions' `targetNamespace`, so that a Call resolved by QName can tell the root
process from a same-id process of another namespace; `deployment` is the root's own deploy ordinal. `version` is the
version a host's deployment gives the root's process definition and `versionTag` its `camunda:versionTag`, as
`DefinitionRef` carries a called process's; the kernel reads neither. -/
structure ProgramIdentity where
  processId : String
  «namespace» : Option String := none
  sourceSha256 : String
  profile : String
  deployment : Option Nat := none
  version : Option Nat := none
  versionTag : Option String := none

/-- Whether `definition` belongs to a deployment no later than the caller's: every carried definition when the caller
has no deploy ordinal, and an unstamped definition always (PC-SCOPE-03: a Call binds among callees deployed at or
before its caller). -/
def DefinitionRef.eligibleFor (callerDeployment : Option Nat) (definition : DefinitionRef) : Bool :=
  match callerDeployment, definition.deployment with
  | some caller, some deployed => deployed ≤ caller
  | _, _ => true

/-- Whether a Call's target names `definition`: its resolved QName under `qualifiedName`, its literal text as the key
under `cibKey` (PC-SCOPE-03). -/
def CallWork.namesDefinition (resolution : CalledElementResolution) (work : CallWork) (definition : DefinitionRef) : Bool :=
  match resolution with
  | .qualifiedName => work.calledQName == some { «namespace» := definition.«namespace», localName := definition.key }
  | .cibKey =>
    match work.calledElement with
    | .literal key => key == definition.key
    | .expression _ => false

/-- The definitions among `carried` a selector admits under `binding` for a caller deployed at `callerDeployment`: the
eligible ones it `names`, narrowed by the binding, one rule for a Call's callee and a Business Rule Task's decision
(R-38). `latest` keeps the highest version; `deployment` the caller's own deployment; a literal `version` or
`versionTag` the definitions carrying it; an expression admits none. A definition no population stamped is version 1,
as every process of a single-instance program is its one deployment's first
(docs/kernel/semantics/POPULATION-SEMANTICS-SPEC.md#deployments). More than one result is an ambiguous selector, none a missing one. -/
def CallBinding.selects (binding : CallBinding) (callerDeployment : Option Nat) (names : DefinitionRef → Bool)
    (carried : List DefinitionRef) : List DefinitionRef :=
  let targets := carried.filter fun definition => definition.eligibleFor callerDeployment && names definition
  let literal (value : ValueSource) (keep : String → DefinitionRef → Bool) : List DefinitionRef :=
    match value with
    | .literal text => targets.filter (keep text)
    | .expression _ => []
  match binding with
  | .latest =>
    let highest := targets.foldl (fun top definition => max top (definition.version.getD 1)) 1
    targets.filter (·.version.getD 1 == highest)
  | .deployment => targets.filter (·.deployment == callerDeployment)
  -- CIB reads a literal version with `Integer.valueOf`, `parseInt`'s decimal reading (`BaseCallableElement.java:95-100`).
  | .version value => literal value fun text definition =>
    match parseJavaInt? text with
    | some number => decide (0 ≤ number) && definition.version.getD 1 == number.toNat
    | none => false
  | .versionTag value => literal value fun text definition => definition.versionTag == some text

/-- The carried definitions a Call's selector admits for a caller deployed at `callerDeployment` (`CallBinding.selects`
over the definitions its target names). -/
def CallWork.selects (resolution : CalledElementResolution) (callerDeployment : Option Nat) (work : CallWork)
    (carried : List DefinitionRef) : List DefinitionRef :=
  work.binding.selects callerDeployment (work.namesDefinition resolution) carried

end Kernel
