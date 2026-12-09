module

public import Kernel.IL.Types

/-! # What an element reads

The names an expression, a mapping list or an element reads, over-approximated where the text cannot show it: a JUEL or
foreign expression reads every name, a Multi-Instance definition reads every name when its element begins, and so does a
Script Task, whose effect opens with every visible variable; and a branch's footprint, the names it reads and writes.
`Kernel.IL.Footprint` builds element footprints from these reads, and `Kernel.Step.Release` releases a held occurrence
on a write of a name its element reads when its InputSet is evaluated again (`releaseReads`).
-/

public section

namespace Kernel

/-- A set of variable names, or every name. -/
structure NameSet where
  names : List String := []
  all : Bool := false

def NameSet.union (left right : NameSet) : NameSet := { names := left.names ++ right.names, all := left.all || right.all }

def NameSet.meets (left right : NameSet) : Bool :=
  (left.all && (right.all || !right.names.isEmpty)) || (right.all && !left.names.isEmpty) ||
    left.names.any right.names.contains

/-- What a branch reads and writes within one closure. -/
structure Footprint where
  reads : NameSet := {}
  writes : NameSet := {}

def Footprint.union (left right : Footprint) : Footprint :=
  { reads := left.reads.union right.reads, writes := left.writes.union right.writes }

/-- Whether one branch's writes meet the other's reads or writes, in either direction. -/
def Footprint.races (left right : Footprint) : Bool :=
  left.writes.meets (right.reads.union right.writes) || right.writes.meets left.reads

/-- The names an expression reads. A JUEL or foreign text counts as reading every name: a JUEL method or the
`execution` object can read a variable no identifier names. -/
def expressionReads : Expression → NameSet
  | .literal _ => {}
  | .variable name => { names := [name] }
  | .simpleBoolean (.literal _) => {}
  | .simpleBoolean (.isPresent name) => { names := [name] }
  | .simpleBoolean (.isNull name) => { names := [name] }
  | .simpleBoolean (.stringEquals name _) => { names := [name] }
  | .juel _ => { all := true }
  | .foreign _ _ => { all := true }
  | .unread _ => { all := true }
  | .script _ _ => { all := true }

/-- What a structured value's node reads: a leaf's expression, a map's keys, and every name for a `camunda:script` node,
which may read any variable; a container's children are nodes of their own. -/
def parameterNodeReads : ParameterNode → NameSet
  | .value body => expressionReads body
  | .list _ => {}
  | .map entries => entries.foldl (fun found entry => found.union (expressionReads entry.keyValue)) {}
  | .script _ => { all := true }
  | .several _ => {}

/-- What a mapping's source reads: an expression's reads (`expressionReads`), and a structured value's, its leaves and
its map keys (`parameterNodeReads`). -/
def sourceReads : MappingSource → NameSet
  | .expression body => expressionReads body
  | .structured nodes => nodes.foldl (fun found node => found.union (parameterNodeReads node)) {}

def mappingReads (mappings : List Mapping) : NameSet :=
  mappings.foldl (fun found mapping => found.union (sourceReads mapping.source)) {}

/-- The variable inputs of the decision table a Business Rule Task's work names, or `none` where a name cannot be told:
a decision key that is an expression or names no decision, a decision without a table, an input that is no variable.
Admission refuses each (`work.rule.decisionExpression`, `work.rule.decisionMissing`, `decision.logic`,
`decision.inputExpression`), so `workReads` counts every name for them only to stay an over-approximation. -/
def decisionInputs (program : Program) (work : RuleWork) : Option (List String) := do
  let key ← work.decision.literal?
  let decision ← program.decision? key
  match decision.logic with
  | .table table =>
    let names := table.inputs.filterMap fun input => match input.expression with
      | .variable name => some name
      | .foreign _ => none
    if names.length == table.inputs.length then some names else none
  | .foreign _ => none

/-- What `element`'s work reads beside its mappings (`Work.reader?`): every name for a Script Task, whose effect opens
with every visible variable (`Kernel.Feature.Work.scriptSnapshot`), and a Business Rule Task's decision table's
variable inputs (`decisionInputs`, `Kernel.Feature.Decision.readInput`). -/
def workReads (program : Program) (element : Element) : NameSet :=
  match element.activity?.bind fun (_, payload) => payload.work.reader? with
  | some (.inl _) => { all := true }
  | some (.inr work) => ((decisionInputs program work).map fun names => { names }).getD { all := true }
  | none => {}

/-- What `element` reads when it begins: its input mappings, every name for a Multi-Instance definition, whose count,
collection and condition it evaluates then or later in the closure, and what its work reads (`workReads`), which a
Script Task's effect and a Business Rule Task's decision read as it begins. -/
def beginReads (program : Program) (element : Element) : NameSet :=
  ((element.envelope?.map fun envelope =>
    (mappingReads envelope.inputs).union { all := envelope.multiInstance.isSome }).getD {}).union (workReads program element)

/-- What a held occurrence of `element` reads when its InputSet is evaluated again at its release
(`Kernel.Step.Release`): what it reads when it begins (`beginReads`) and a Call's copied inputs, whose Data Input
Association sources it maps into the called instance as it begins (`Kernel.Feature.Work.Call.invoke`). A write of a
name outside it cannot make a held occurrence's InputSet available. -/
def releaseReads (program : Program) (element : Element) : NameSet :=
  (beginReads program element).union
    (((element.activity?.bind fun (_, payload) => payload.work.call?).map fun work =>
      mappingReads (copiedMappings work.inputs)).getD {})

end Kernel
