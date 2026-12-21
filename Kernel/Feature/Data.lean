module

public import Kernel.Hooks
public import Kernel.State.Variables
public import Kernel.Feature.Data.Juel

/-! # Data: expression evaluation and variable writes

The kernel evaluates the [Simple Boolean subset](../../docs/SIMPLE-BOOLEAN-EXPRESSION-DECISION.md), plain variable
references and, under `Evaluator.juel`, the Core JUEL level (`Kernel.Feature.Data.Juel`); admission refuses every other
expression. Variables are looked up innermost scope first. This
feature is the only writer of variables (guard 17): writes reach it through the completion pipeline and `Signal.write`.
-/

public section

namespace Kernel.Feature.Data

def lookup (variables : List (String × Value)) (name : String) : Option Value :=
  (variables.find? (·.1 == name)).map (·.2)

/-- Decision table: presence includes an explicit null; `stringEquals` is false for absence and null. -/
def simpleBoolean (variables : List (String × Value)) : SimpleBoolean → Bool
  | .literal value => value
  | .isPresent name => (lookup variables name).isSome
  | .isNull name =>
    match lookup variables name with
    | some value =>
      match value with
      | .null _ => true
      | .bool _ | .int _ _ | .decimal _ _ | .double _ | .date _ | .string _ | .stringList _ | .list _ | .map _
      | .opaque _ => false
    | none => false
  | .stringEquals name expected =>
    match lookup variables name with
    | some value =>
      match value with
      | .string actual => actual == expected
      | .null _ | .bool _ | .int _ _ | .decimal _ _ | .double _ | .date _ | .stringList _ | .list _ | .map _
      | .opaque _ => false
    | none => false

/-- The bindings a script sees: each name of the site's context once, its nearest owner's, in name order, so a request's
key never depends on how the scope chain listed them. -/
def scriptBindings (variables : List (String × Value)) : List (String × Value) :=
  (variables.foldl (init := []) fun kept (name, value) =>
    if kept.any (·.1 == name) then kept else kept ++ [(name, value)]).mergeSort fun left right => decide (left.1 ≤ right.1)

/-- A script's value from its host's answer, or the request for it when the input carries none. A thrown script fails
`script-thrown`, which every site rolls back, as CIB's `ScriptEvaluationException` rolls the reaching command back; an
answer's `unsupported` ends the input `unsupported`. A run that needs an answer beyond `Bounds.scriptAnswers` ends
`unsupported` instead of requesting it, so the host's reruns stay bounded and one run of the recorded input agrees. -/
def scriptValue (context : EvalContext) (format source : String) : Evaluation :=
  let request : ScriptRequest := { format, source, bindings := scriptBindings context.variables }
  match context.answers.answerTo request with
  | some (.value result) => .value result
  | some (.thrown _) => .failure "script-thrown"
  | some (.unsupported code) => .unsupported code
  | none =>
    if context.answers.scripts.length < context.bounds.scriptAnswers then .request (.script request)
    -- dynamic-only(capacity): how many scripts a closure evaluates is the run's data; admission refuses every script site
    else .unsupported "script-answer-bound"

def evaluate (context : EvalContext) : Expression → Evaluation
  | .literal value => .value value
  | .simpleBoolean body => .value (.bool (simpleBoolean context.variables body))
  | .variable name =>
    match lookup context.variables name with
    | some value => .value value
    | none => .failure "unknown-variable"
  | .juel nodes => Juel.evaluateJuel context nodes
  -- Admission refuses it (`expression.outsideSimpleBoolean`, `mapping.expression`, `flow.condition.foreign`), so it is
  -- `unsupported` like every refused shape (guard 20).
  | .foreign _ _ => .unsupported "expression.outsideSimpleBoolean"
  -- dynamic-only(via UnreadExpression.refusal): an unread form's code is the refusal admission gives it, raised again at run time
  | .unread form => .unsupported form.refusal
  | .script format (.inline text) => scriptValue context format text
  -- No profile reads a script resource; admission refuses it alike.
  | .script _ (.resource _) => .unsupported "expression.resource"

/-! ## Structured parameters (CIB-EXT-0063) -/

/-- A member of a built List or Map: a String List is the `ArrayList` of Strings CIB nests, a `list`, as the value domain
has no String List below the root (DATA-SEMANTICS-SPEC "Values"). -/
def memberValue : Value → Value
  | .stringList items => .list (items.map .string)
  | .null type => .null type
  | .bool value => .bool value
  | .int value carrier => .int value carrier
  | .decimal coefficient scale => .decimal coefficient scale
  | .double value => .double value
  | .date value => .date value
  | .string value => .string value
  | .list items => .list items
  | .map entries => .map entries
  | .opaque value => .opaque value

/-- Whether `left` precedes `right` in Java's `String.compareTo`, the code-unit order of their UTF-16 forms. -/
def utf16Before : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | left :: lefts, right :: rights => left < right || (left == right && utf16Before lefts rights)

/-- A map's entries as CIB's parse keeps them in its `TreeMap` (`BpmnParseUtil.java:182-190`): one per key text, the
last in document order, since `put` replaces an equal key's value, ordered by Java's `String.compareTo` of the key texts
(`ElValueProvider.java:51-54`). -/
def evaluationOrder (entries : List ParameterEntry) : List ParameterEntry :=
  let kept := (entries.zipIdx.filter fun (entry, index) => !((entries.drop (index + 1)).any (·.key == entry.key))).map (·.1)
  kept.mergeSort fun left right => !utf16Before (Juel.utf16 right.key) (Juel.utf16 left.key)

/-- `TreeMap.put` on String keys: an equal key's value is replaced in place, another key is added. -/
def putEntry (entries : List (String × Value)) (key : String) (value : Value) : List (String × Value) :=
  if entries.any (·.1 == key) then entries.map fun entry => if entry.1 == key then (key, value) else entry
  else entries ++ [(key, value)]

/-- An evaluation as a construction step: a failure or `unsupported` ends the construction with its own code. -/
def fromEvaluation : Evaluation → Juel.Eval Value
  | .value value => .ok value
  | .failure code => .error (.failure code)
  | .unsupported code => .error (.unsupported code)
  | .request request => .error (.request request)

/-- A built Map's key: a String; admission admits a literal String key alone
(`mapping.structuredParameter.keyExpression`). -/
def mapKey : Value → Option String
  | .string key => some key
  | .null _ | .bool _ | .int _ _ | .decimal _ _ | .double _ | .date _ | .stringList _ | .list _ | .map _
  | .opaque _ => none

def malformedTable {α : Type} : Juel.Eval α := .error (.unsupported "mapping.structuredParameter.malformed")

/-- Node `position` of a structured value's table, built as CIB's providers build it: a leaf by the evaluator, a List's
items in document order (`ListValueProvider.java:36-42`), a Map's entries in `evaluationOrder`, each key before its
value (`MapValueProvider.java:37-43`), so an earlier duplicate's value is never evaluated. The first failure ends the
construction. Every child is an earlier node, so the recursion ends. -/
def parameterNode (evaluate : EvalContext → Expression → Evaluation) (context : EvalContext) (nodes : Array ParameterNode)
    (position : Nat) : Juel.Eval Value :=
  match nodes[position]? with
  | none => malformedTable
  | some node =>
    let child (index : Nat) : Juel.Eval Value :=
      if index < position then parameterNode evaluate context nodes index else malformedTable
    match node with
    | .value body => fromEvaluation (evaluate context body)
    | .list items => do return .list ((← items.mapM child).map memberValue)
    | .map entries => do
      let built ← (evaluationOrder entries).foldlM (init := []) fun built entry => do
        let key ← fromEvaluation (evaluate context entry.keyValue)
        let value ← child entry.value
        match mapKey key with
        | some name => pure (putEntry built name (memberValue value))
        -- admission admits a literal String key alone (`mapping.structuredParameter.keyExpression`).
        | none => .error (.unsupported "mapping.structuredParameter.keyExpression")
      return .map (built.mergeSort fun left right => decide (left.1 ≤ right.1))
    | .script payload =>
      match payload.source with
      | some source => fromEvaluation (scriptValue context payload.format source)
      | none => .error (.unsupported "mapping.parameter.script")
    | .several _ => .error (.unsupported "mapping.structuredParameter.severalValues")
termination_by position

/-- `Hooks.construct`: the value a structured mapping source builds (CIB-EXT-0063), its root the table's last node,
which must lie in the value domain under the program's bounds as every variable value does. -/
def construct (evaluate : EvalContext → Expression → Evaluation) (context : EvalContext) (nodes : List ParameterNode) :
    Evaluation :=
  if nodes.isEmpty then .unsupported "mapping.structuredParameter.malformed"
  else
    match parameterNode evaluate context nodes.toArray (nodes.length - 1) with
    | .error (.failure code) => .failure code
    | .error (.unsupported code) => .unsupported code
    | .error (.request request) => .request request
    | .ok value =>
      if inValueDomain context.bounds value then .value value
      -- dynamic-only(capacity CIB-LIM-0084): a leaf embedding a context List or Map can carry the built value past the bounds (CIB-LIM-0084).
      else .unsupported "mapping.valueOutsideDomain"

/-- Where a write or removal of `name` from `scope` acts by element identity: for an item a Scope declares, the nearest
occurrence of that Scope (`State.declaring?`), set or unset, never another frame's binding of the identifier
([BPMN 2.0.2 §10.4.1](../../docs/reference/bpmn-2.0.2/README.md)); `none` for any other name, or for a site no
occurrence of the declaring Scope encloses, which admission refuses for a Data Association (`data.itemInaccessible`,
`data.scopedItem`) and which then acts by name. -/
def itemOwner? (ctx : Ctx) (state : State) (scope : ScopeOccurrenceId) (name : String) : Option ScopeOccurrenceId :=
  (ctx.program.itemScope? name).bind (state.declaring? scope)

/-- The scope occurrence one write seen from `scope` lands in. Outward, an item a Scope declares goes to its declaring
occurrence (`itemOwner?`); a name no scope binds goes to the instance root when the instance's process declares it, since
a target is a declared item ([BPMN 2.0.2 §10.4.1](../../docs/reference/bpmn-2.0.2/README.md)); any other name is the
profile's choice: refused, or created at the instance root as CIB does (`UndeclaredWrite`,
`AbstractVariableScope.setVariable`). -/
def landing (ctx : Ctx) (rule : WriteRule) (scope : ScopeOccurrenceId) (state : State) (name : String) :
    Except Failure ScopeOccurrenceId :=
  match rule with
  | .own => .ok scope
  | .outward =>
    match itemOwner? ctx state scope name <|> state.owner? scope name with
    | some owner => .ok owner
    | none =>
      let root := state.instanceRoot scope
      let definition := state.slots.instances[root]?.bind (·.definition)
      if ctx.program.declares definition name then .ok root
      else
        match ctx.program.options.undeclaredWrite with
        | .refused => .error (.semanticFailure .model "undeclared-write")
        | .atInstanceRoot => .ok root

/-- Whether `writer`'s writes are offered to Conditional items (`Hooks.written`). Data honours `Writer.offered = false`
only under `TechnicalFailure.incident`, whose worker failure report alone sets it (`Feature.Work.effectResult`); under
every other option each logged write is offered, which keeps the fact that every variable change reaches the open
Conditional items Data's own. -/
def offers (ctx : Ctx) (writer : Writer) : Bool :=
  writer.offered || ctx.program.options.technicalFailure != .incident

/-- One write, in the scope occurrence it lands in (`landing`). The journal names that scope and the writer
(`State.recordWrite`), but holds no write of a variable the writer sets for its transaction alone (`Writer.transients`),
for which CIB writes no history (`VariableInstanceHistoryListener.java:38,50,62`). A variable keeps its transience for the
whole transaction, removed or not: a write that changes it fails, as CIB's does
(`AbstractVariableScope.java:370-372,383-385`), except that a durable variable removed earlier in the transaction is no
longer known here. A value outside the value domain under the program's bounds is never written: every value a write
carries lies there because its source checked it, an input at ingress and an evaluation, a built value or a decision's
result where it is made, except a value the kernel gathers or takes from a host's text, a Multi-Instance output
collection or a caught Error's code and message, which this check bounds as it bounds any later source. -/
def write (ctx : Ctx) (writer : Writer) (scope : ScopeOccurrenceId) (state : State) (binding : String × Value) :
    Outcome := do
  let (name, value) := binding
  -- dynamic-only(capacity CIB-LIM-0198): how many instances an output collection gathers, and what a host's Error says, is the run's data.
  if !inValueDomain ctx.program.options.bounds value then .error (.unsupported "write.valueOutsideDomain")
  let target ← landing ctx writer.rule scope state name
  let transient := writer.transients.contains name
  let held := state.transients.contains (target, name)
  if transient != held && (held || state.bindsOwn target name) then
    .error (.semanticFailure .model "variable-transience-changed")
  else
    let noted := if transient then state.holdTransient target name
      else state.recordWrite target name (some value) writer.source
    .ok (noted.setVariableAs (offers ctx writer) target name value)

/-- `Hooks.writeOutputs`: apply writes from a scope occurrence, under the writing feature's rule. -/
def writeOutputs (ctx : Ctx) (scope : ScopeOccurrenceId) (writes : List (String × Value)) (writer : Writer) (state : State) :
    Outcome :=
  writes.foldlM (write ctx writer scope) state

/-- `name` deleted from `owner`, `none` deleting nothing; a transient one's removal is no journal fact, as its write is
none (`write`). -/
def removeAt (source : WriteSource) (state : State) (name : String) : Option ScopeOccurrenceId → State
  | some owner =>
    (if state.transients.contains (owner, name) then state else state.recordWrite owner name none source).removeVariable owner name
  | none => state

/-- `Hooks.removeVariables`: delete each name from its declaring occurrence when it is a Scope's item (`itemOwner?`),
else from the innermost scope that declares it; an undeclared name is nothing to delete (`removeAt`). -/
def removeVariables (ctx : Ctx) (scope : ScopeOccurrenceId) (names : List String) (source : WriteSource)
    (state : State) : Outcome :=
  .ok <| names.foldl (fun state name => removeAt source state name (itemOwner? ctx state scope name <|> state.owner? scope name)) state

/-- One operation of `applyOps`, on the frames `held` carries and the state the earlier ones left. -/
def applyOp {α : Type} (held : α → String → Option Value → Option α) (ctx : Ctx) (start : ScopeOccurrenceId)
    (own : Unit → Except Failure (Option ScopeOccurrenceId)) (source : WriteSource) (at_ : α × State) (op : VariableOp) :
    Except Failure (α × State) :=
  let (carried, state) := at_
  match op with
  | .set name value => do
    admitValues ctx.program.options.bounds [value]
    match held carried name (some value) with
    | some kept => .ok (kept, state)
    | none => .ok (carried, ← write ctx { rule := .outward, source } start state (name, value))
  | .setLocal name value => do
    admitValues ctx.program.options.bounds [value]
    match ← own () with
    | none => .ok (carried, state)
    -- A scope occurrence that no longer stands kept nothing of its variables (R-49), as `own` answering none says.
    | some scope =>
      if state.stands scope then .ok (carried, ← write ctx { rule := .own, source } scope state (name, value))
      else .ok (carried, state)
  | .remove name =>
    match held carried name none with
    | some kept => .ok (kept, state)
    | none => .ok (carried, removeAt source state name (itemOwner? ctx state start name <|> state.owner? start name))
  | .removeLocal name => do
    match ← own () with
    | none => .ok (carried, state)
    | some scope => .ok (carried, removeAt source state name (if state.bindsOwn scope name then some scope else none))
  -- dynamic-only(extension CIB-LIM-0195): which execution an activity id names is the run's tree, which the kernel does
  -- not resolve
  | .setIn _ _ _ => .error (.unsupported "script-write-target-activity")

/-- The variable operations a host-run script or listener made (`VariableOp`, R-48, R-67), applied at once and in order,
as CIB's `execution` applies each call to the execution tree when it is made (`AbstractVariableScope.java:327-490`), so a
later operation sees an earlier one's effect. `set` and `remove` act outward from `start`, as `write` and
`removeVariables` do, each first offered to `held`, which takes it when a frame it carries holds the name (a cancelled
occurrence's removed frames, `Feature.Listeners.removedWrite`) and passes it on otherwise. `setLocal` and `removeLocal`
act on the site's own scope occurrence, which `own` computes, from the site's state, when an own operation asks for it: `none` where it no
longer stands, whose variables went with it (R-49), so the operation is lost, or a refusal with its stable code where
the kernel cannot place it. A value leaves the domain as an input's does (`admitValues`), and a list longer than
`Bounds.scriptOperations` ends `unsupported` before any applies. -/
def applyOps {α : Type} (held : α → String → Option Value → Option α) (ctx : Ctx) (start : ScopeOccurrenceId)
    (own : Unit → Except Failure (Option ScopeOccurrenceId)) (source : WriteSource) (ops : List VariableOp)
    (carried : α) (state : State) : Except Failure (α × State) := do
  -- dynamic-only(capacity): how many operations a script or a listener makes is the run's data
  if ops.length > ctx.program.options.bounds.scriptOperations then .error (.unsupported "script-operation-bound")
  ops.foldlM (applyOp held ctx start own source) (carried, state)

/-- `applyOps` at a site that carries no removed frame: a Script Task's result (`Feature.Work.effectResult`). -/
def applyOpsAt (ctx : Ctx) (start : ScopeOccurrenceId) (own : Unit → Except Failure (Option ScopeOccurrenceId))
    (source : WriteSource) (ops : List VariableOp) (state : State) : Outcome :=
  (applyOps (fun (_ : Unit) _ _ => none) ctx start own source ops () state).map (·.2)

end Kernel.Feature.Data
