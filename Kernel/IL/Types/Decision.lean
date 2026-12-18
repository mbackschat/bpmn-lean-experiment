module

public import Kernel.IL.Types.Lexical

/-! # DMN decision tables

The reader's meaning-preserving read of the DMN 1.3 resources a program carries, for the Business Rule Tasks that name
their decisions ([decision semantics](../../../docs/kernel/semantics/DECISION-SEMANTICS-SPEC.md#il-shape-proposed-kernel-shape-hunk)).
Every field outside the admitted subset stays in the shape and `Kernel.Admission.Decision` refuses it with a stable
code, so a later level widens admission without reinterpreting an accepted model. Part of `Kernel.IL.Types`, which
re-exports it.
-/

public section

namespace Kernel

/-- A `typeRef` CIB matches ignoring case (`DefaultDataTypeTransformerRegistry.java:41-61`); the reader keeps every
spelling but the six lower-case names CIB registers a transformer for as `foreign`, which admission refuses
(`decision.typeRef`). -/
inductive TypeRef where
  | string | integer | boolean
  /-- DMN `double`: carried for A3, which converts to `Value.double`; admission refuses it (`decision.typeRef`). -/
  | double
  /-- DMN `long` and `date` (`LongDataTypeTransformer`, `DateDataTypeTransformer`): carried so a later level converts to
  a Java Long `Value.int` and to `Value.date` without another shape; admission refuses both (`decision.typeRef`). -/
  | long | date
  | foreign (name : String)

inductive Comparison where
  -- guard-exception(3): FEEL unary-test comparisons (decision semantics item 4), a separate expression language from JUEL's operators.
  | lt | le | gt | ge

/-- A FEEL literal of the unary-test subset. A number is `coefficient × 10^-scale`, exactly as written. -/
inductive FeelLiteral where -- guard-exception(3): FEEL unary-test literals (decision semantics item 4), a separate expression language from JUEL's values.
  | null
  | bool (value : Bool)
  | number (coefficient : Int) (scale : Nat)
  | string (value : String)

structure Interval where
  low : FeelLiteral
  lowClosed : Bool
  high : FeelLiteral
  highClosed : Bool

inductive UnaryTest where
  | literal (value : FeelLiteral)
  | compare (operator : Comparison) (bound : FeelLiteral)
  | interval (value : Interval)

/-- A list of unary tests, never empty, optionally negated as a whole (`not(...)`). -/
structure TestList where
  negated : Bool
  first : UnaryTest
  rest : List UnaryTest := []

/-- A text outside the subset's grammar, with the element-level `expressionLanguage` it names, if any. -/
-- guard-exception(19): refused whole with every holder (`decision.feel`, `decision.inputExpression`).
structure ForeignText where
  language : Option String
  text : String

inductive InputEntry where
  | any
  | tests (value : TestList)
  | foreign (value : ForeignText)

inductive OutputEntry where
  | literal (value : FeelLiteral)
  | blank
  | foreign (value : ForeignText)

inductive InputExpression where
  | variable (name : String)
  | foreign (value : ForeignText)

structure DecisionInput where
  expression : InputExpression
  typeRef : Option TypeRef

structure DecisionOutput where
  name : Option String
  typeRef : Option TypeRef

structure DecisionRule where
  id : String
  inputs : List InputEntry
  outputs : List OutputEntry

inductive HitPolicy where
  | unique | first | any | ruleOrder | collect
  | priority | outputOrder

inductive CollectAggregator where
  | sum | min | max | count

structure DecisionTable where
  hitPolicy : HitPolicy := .unique
  aggregation : Option CollectAggregator := none
  inputs : List DecisionInput
  outputs : List DecisionOutput
  rules : List DecisionRule

/-- A decision whose logic is a `literalExpression` (`DefaultDmnTransform.java:420-435`): the decision's `variable`, whose
name and `typeRef` name and convert its one result as a table's output does, `none` when absent, which CIB refuses at
deployment (`decisionVariableIsMissing`); and the expression's `expressionLanguage`, `none` when absent, and its text,
as written. Admission refuses it (`decision.literalExpression`). -/
-- guard-exception(19): refused whole with its holder (`decision.literalExpression`), so no field is read.
structure LiteralDecision where
  «variable» : Option DecisionOutput
  language : Option String
  text : String

/-- `foreign` names the element a decision has instead of a table or a literal expression, `none` when it has none. -/
inductive DecisionLogic where
  | table (value : DecisionTable)
  | literalExpression (value : LiteralDecision)
  | foreign (element : String)

/-- `requires` lists the decisions its information requirements name. `version` is the decision definition's version
for its key, which CIB numbers per key at deployment, `none` until a population stamps it, read as 1 as a process's is;
`versionTag` its `camunda:versionTag`. With its resource's deployment and tenant they are the decision's definition
identity (`Program.decisionDefinitions`), which a Business Rule Task's binding selects through the rule a Call's does
(`CallBinding.selects`, R-38). -/
structure Decision where
  id : String
  logic : DecisionLogic
  requires : List String := []
  version : Option Nat := none
  versionTag : Option String := none

/-- One DMN resource the program carries, bound by its exact bytes; `deployment` and `tenant` are the deployment that
carries it and its tenant, `none` until a population stamps them, as a carried process's are. -/
structure DecisionResource where
  sourceSha256 : String
  «namespace» : String
  expressionLanguage : Option String := none
  decisions : List Decision
  deployment : Option Nat := none
  tenant : Option String := none

/-- The significant digits of `coefficient`, trailing zeros dropped: at most 15 is exact both as a Decimal128 and as a
Java `double` (DECISION-SEMANTICS-SPEC item 4). -/
def significantDigits (coefficient : Int) : Nat :=
  max ((toString coefficient.natAbs).toList.reverse.dropWhile (· == '0')).length 1

end Kernel
