module

public import Kernel.IL.Double
public import Kernel.IL.Types
public import Kernel.IL.Values

/-! # Admission of Business Rule Tasks and the DMN decision tables they name

The admitted subset of [decision semantics](../../../docs/kernel/semantics/DECISION-SEMANTICS-SPEC.md) items 1 to 4:
a Business Rule Task naming a carried decision literally with the binding latest or deployment, no tenant and a result
variable other than CIB's transient `decisionResult`; DMN 1.3 resources in FEEL, admitted whole as CIB deploys and
validates every resource in its deployment; one decision table per decision, with a selected hit policy, typed bare-name
inputs, outputs that are named where there are several or a map shows the name, and entries in the FEEL unary-test
subset whose kinds agree with their `typeRef`s. A refusal carries a stable code.
-/

public section

namespace Kernel.Admission.Work.Decision

/-- The DMN 1.3 model namespace (`DmnModelConstants.java:22-37`) and its FEEL namespace, the `expressionLanguage` CIB
reads as FEEL (`DmnExpressionTransformHelper.java:58-78`). -/
def dmn13 : String := "https://www.omg.org/spec/DMN/20191111/MODEL/"
def feel13 : String := "https://www.omg.org/spec/DMN/20191111/FEEL/"

/-- Item 4: a number in the portable domain, exact both as a Decimal128 and as a binary64. -/
def portableNumber (coefficient : Int) (scale : Nat) : Bool :=
  significantDigits coefficient ≤ 15 && scale ≤ 9

def typeRef : TypeRef → Option String
  | .string => none
  | .integer => none
  | .boolean => none
  | .double => none
  | .long => none
  | .date => none
  | .foreign _ => some "decision.typeRef"

/-- A literal a test of an input with `typeRef` may name (item 3): numbers under `integer`, `long` and `double`, Strings
under `string`, `true` and `false` under `boolean`, a date without a zone under `date`, `null` under every one. A date with a
zone never meets an input in CIB, whose FEEL compares the two kinds to null (`ValComparator.scala`). -/
def testLiteral (typeRef : TypeRef) : FeelLiteral → Option String
  | .null => none
  | .number coefficient scale =>
    match typeRef with
    | .integer | .long | .double => if portableNumber coefficient scale then none else some "decision.number"
    | .string => some "decision.testKind"
    | .boolean => some "decision.testKind"
    | .date => some "decision.testKind"
    | .foreign _ => some "decision.typeRef"
  | .string _ =>
    match typeRef with
    | .string => none
    | .integer | .long | .double => some "decision.testKind"
    | .boolean => some "decision.testKind"
    | .date => some "decision.testKind"
    | .foreign _ => some "decision.typeRef"
  | .dateTime text =>
    match typeRef with
    | .date => if (Moment.localDateTime? text.toList).isSome then none else some "decision.date"
    | .string | .integer | .long | .double | .boolean => some "decision.testKind"
    | .foreign _ => some "decision.typeRef"
  | .bool _ =>
    match typeRef with
    | .boolean => none
    | .integer | .long | .double => some "decision.testKind"
    | .string => some "decision.testKind"
    | .date => some "decision.testKind"
    | .foreign _ => some "decision.typeRef"

/-- A bound of a comparison or an interval, a number or a date in the grammar, each under its own type only. -/
def bound (typeRef : TypeRef) : FeelLiteral → Option String
  | .number coefficient scale => testLiteral typeRef (.number coefficient scale)
  | .dateTime text => testLiteral typeRef (.dateTime text)
  | .null => some "decision.testKind"
  | .string _ => some "decision.testKind"
  | .bool _ => some "decision.testKind"

def unaryTest (typeRef : TypeRef) : UnaryTest → Option String
  | .literal value => testLiteral typeRef value
  | .compare _ value => bound typeRef value
  | .interval range => bound typeRef range.low <|> bound typeRef range.high

def inputEntry (typeRef : TypeRef) : InputEntry → Option String
  | .any => none
  | .tests list => (list.first :: list.rest).findSome? (unaryTest typeRef)
  | .foreign _ => some "decision.feel"

/-- A literal written as text is at most `textBytes` long, so the written String lies in the value domain
(CIB-LIM-0140); one read as a number names a number a value may hold, and as a Double has at most `decimalBound` digits
(CIB-LIM-0209). Java reads Unicode digits under `integer` and `long` and folds letters beyond ASCII under `boolean`, which
the kernel does not decide, so such a text is refused. So is every text under `date`, whose zone CIB does not read
(`DateDataTypeTransformer.java`). Any other text the type does not read fails when its rule matches, as in CIB. -/
def textOutput (bounds : Bounds) (typeRef : Option TypeRef) (text : String) : Option String :=
  match typeRef with
  | none | some .string => if text.utf8ByteSize > bounds.textBytes then some "decision.textTooLong" else none
  | some .integer => if isAscii text then none else some "decision.number"
  | some .boolean => if isAscii text then none else some "decision.outputText"
  | some .long =>
    if !isAscii text then some "decision.number"
    else match parseJavaLong? text with
      | none => none
      | some value => if portableInteger value then none else some "decision.number"
  | some .double =>
    match Double.doubleNumeral? text with
    | none => none
    | some numeral =>
      if numeral.digitCount > Double.decimalBound then some "decision.textTooLong"
      else if (KeptDouble.of? numeral.nearest).isNone then some "decision.number"
      else none
  | some .date => some "decision.date"
  | some (.foreign _) => none

/-- A number output (item 3): an `int` under `integer` or `string`, a whole number a value may hold under `long`, any in
the portable domain under `double`; none without a type, since CIB holds an untyped number as a `Long` or `Double`, and
none under `boolean` and `date`, which refuse every number. -/
def numberOutput (typeRef : Option TypeRef) (coefficient : Int) (scale : Nat) : Option String :=
  match typeRef with
  | some .integer | some .string => if scale == 0 && withinJavaInt coefficient then none else some "decision.number"
  | some .long => if scale == 0 && portableInteger coefficient then none else some "decision.number"
  | some .double => if portableNumber coefficient scale then none else some "decision.number"
  | some .boolean => some "decision.number"
  | some .date => some "decision.date"
  | some (.foreign _) => some "decision.typeRef"
  | none => some "decision.number"

/-- A date output names its zone, as a literal due date does (CIB-LIM-0092), so that it is the same instant on every
server; only a `date` column gives a Date, and nothing but one and `null` fits it. -/
def dateOutput (typeRef : Option TypeRef) (text : String) : Option String :=
  match typeRef with
  | some .date => if (Moment.zonedDateTime? text.toList).isSome then none else some "decision.date"
  | none | some .string | some .integer | some .long | some .double | some .boolean | some (.foreign _) => some "decision.date"

def boolOutput (typeRef : Option TypeRef) : Option String :=
  match typeRef with
  | some .date => some "decision.date"
  | none | some .string | some .integer | some .long | some .double | some .boolean | some (.foreign _) => none

/-- An output entry is a non-blank literal. -/
def outputEntry (bounds : Bounds) (typeRef : Option TypeRef) : OutputEntry → Option String
  | .blank => some "decision.blankOutput"
  | .foreign _ => some "decision.feel"
  | .literal (.number coefficient scale) => numberOutput typeRef coefficient scale
  | .literal .null => none
  | .literal (.bool _) => boolOutput typeRef
  | .literal (.dateTime text) => dateOutput typeRef text
  | .literal (.string text) => textOutput bounds typeRef text

def input (entry : DecisionInput) : Option String :=
  match entry.expression, entry.typeRef with
  | .foreign _, _ => some "decision.inputExpression"
  | .variable _, none => some "decision.inputType"
  | .variable _, some declared => typeRef declared

/-- Two or more outputs each need a unique name (`DefaultDmnTransform.java:300-315`); a single one may have none, and
the task that maps it says whether that will do (`resultKeys`). -/
def declaredOutputs (declared : List DecisionOutput) : Option String :=
  let names := declared.filterMap (·.name)
  if declared.length > 1 && (names.length != declared.length || names.eraseDups.length != names.length) then
    some "decision.outputName"
  else declared.findSome? fun output => output.typeRef.bind typeRef

/-- CIB refuses a rule whose entries do not match the table's inputs and outputs one to one at deployment
(`DefaultDmnTransform`), as the DMN 1.3 XSD's cardinalities do within the declared types. -/
def rule (bounds : Bounds) (table : DecisionTable) (entry : DecisionRule) : Option String :=
  if entry.inputs.length != table.inputs.length || entry.outputs.length != table.outputs.length then some "decision.schema"
  else
    ((table.inputs.zip entry.inputs).findSome? fun (declared, test) => declared.typeRef.bind fun ref => inputEntry ref test) <|>
      ((table.outputs.zip entry.outputs).findSome? fun (declared, value) => outputEntry bounds declared.typeRef value)

/-- PRIORITY and OUTPUT ORDER have no CIB handler and an aggregator is not selected (`DefaultHitPolicyHandlerRegistry
.java:34-42`). -/
def hitPolicy (table : DecisionTable) : Option String :=
  if table.aggregation.isSome then some "decision.hitPolicy"
  else
    match table.hitPolicy with
    | .unique => none
    | .first => none
    | .any => none
    | .ruleOrder => none
    | .collect => none
    | .priority => some "decision.hitPolicy"
    | .outputOrder => some "decision.hitPolicy"

def decision (bounds : Bounds) (entry : Decision) : Option String :=
  if !entry.requires.isEmpty then some "decision.requirements"
  else
    match entry.logic with
    | .foreign _ => some "decision.logic"
    | .literalExpression _ => some "decision.literalExpression"
    | .table table =>
      hitPolicy table <|> table.inputs.findSome? input <|> declaredOutputs table.outputs <|> table.rules.findSome? (rule bounds table)

/-- A resource's tenant is refused as a process definition's is (`AdmissionRegistry.definitionBinding`): the population
has one tenant, and a Business Rule Task selects within its caller's (`CallerRef`, CIB-LIM-0033, R-N2). -/
def resource (bounds : Bounds) (entry : DecisionResource) : Option String :=
  if entry.tenant.isSome then some "process.definition.binding"
  else if entry.«namespace» != dmn13 then some "decision.namespace"
  else if entry.expressionLanguage.any (· != feel13) then some "decision.expressionLanguage"
  else entry.decisions.findSome? (decision bounds)

/-- Every resource the program carries, whole, and decision ids unique across them. -/
def resources (program : Program) : Option String :=
  let ids := (program.decisionResources.flatMap (·.decisions)).map (·.id)
  program.decisionResources.findSome? (resource program.options.bounds) <|>
    (if ids.eraseDups.length != ids.length then some "decision.duplicateId" else none)

/-- `singleResult` and `resultList` give maps from the outputs' names, and CIB gives a nameless output the key `null`
(`DmnDecisionRuleResultImpl.getEntryMap`), which no Map value has. Without a result variable CIB applies no mapper
(`DecisionEvaluationUtil.java:84-87`). -/
def resultKeys (work : RuleWork) (decision : Decision) : Option String :=
  let maps : Bool :=
    match work.resultMapping with
    | .singleResult => true
    | .resultList => true
    | .singleEntry => false
    | .collectEntries => false
  let nameless : Bool :=
    match decision.logic with
    | .table table => table.outputs.length == 1 && table.outputs.any (·.name.isNone)
    | .literalExpression _ => false
    | .foreign _ => false
  if maps && nameless && work.resultVariable.isSome then some "work.rule.outputName" else none

/-- Item 1: a profile that selects decision tables (CIB-EXT-0032), since BPMN 2.0.2 §10.3.3 leaves a Business Rule
Task's rule engine open; inputs and outputs only as `camunda:inputOutput` parameters, since CIB runs no Data
Association on a decision task and the decision semantics give a DataOutput no source; a literal `decisionRef` the
program carries, the binding latest or deployment, which both mean the one decision of that key deployed with the process
(CIB-LIM-0015), no tenant, and a result variable CIB does not write onto the task's transient `decisionResult` local
(`DecisionEvaluationUtil.java:79-87`). -/
def task (program : Program) (header : Header) (work : RuleWork) (envelope : Envelope) : Option String :=
  if program.options.businessRuleTask == .refused then some "work.rule"
  else if (envelope.inputs ++ envelope.outputs).any (·.dialect == .dataAssociation) then some "work.rule.dataAssociation"
  else
  match work.decision with
  | .expression _ => some "work.rule.decisionExpression"
  | .literal _ =>
    let binding : Option String :=
      match work.binding with
      | .latest => none
      | .deployment => none
      | .version _ => some "work.rule.binding"
      | .versionTag _ => some "work.rule.binding"
    binding <|>
      (if work.tenant.isSome then some "work.rule.tenant"
       else if work.resultVariable == some "decisionResult" then some "work.rule.resultVariable"
       else
         match program.decisionFor? (program.caller header) work with
         | none => some "work.rule.decisionMissing"
         | some decision => resultKeys work decision)

end Kernel.Admission.Work.Decision
