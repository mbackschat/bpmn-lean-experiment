module

public import Kernel.IL.Types.Juel

/-! # Values and expressions

The data values a program carries and the expressions that read and produce them: literals, the Simple Boolean
subset, variable reads, JUEL node tables and foreign text, plus the value sources and mappings built on them. Part of
`Kernel.IL.Types`, which re-exports it.
-/

public section

namespace Kernel

/-- A typed data value, as the scenario contract's `variableValue` carries it. -/
-- guard-exception(9): OD2 (4), owner-approved 2026-11-17: the bounded value tree, nesting through `list` and `map` only.
inductive Value where -- guard-exception(3): the portable value vocabulary JUEL's `JVal` is built on (its List and Map carry these values), not a copy of it.
  | null
  | bool (value : Bool)
  | int (value : Int)
  | decimal (coefficient : Int) (scale : Nat)
  /-- A Java `double` by its IEEE 754 binary64 bits, so equality and the wire stay exact (NaN and `-0.0` included). -/
  | double (bits : UInt64)
  /-- A Java `Date` by its milliseconds since the Unix epoch, UTC: a Java `long`, so a signed decimal string on the wire. -/
  | date (epochMs : Int)
  | string (value : String)
  | stringList (items : List String)
  | list (items : List Value)
  | map (entries : List (String × Value))
  deriving Repr, Inhabited

/-- The Simple Boolean subset, evaluated inside the kernel
([decision](../../docs/SIMPLE-BOOLEAN-EXPRESSION-DECISION.md)). -/
inductive SimpleBoolean where
  | literal (value : Bool)
  | isPresent (name : String)
  | isNull (name : String)
  | stringEquals (name value : String)
  deriving DecidableEq, Repr

/-- A condition CIB runs from the script `resource` names (`BpmnParse.java:4413-4416`), with the element's own
`language`, `none` when absent, and its inline `body`. -/
structure ResourceExpression where
  language : Option String
  resource : String
  body : String
  deriving Repr

/-- An expression whose form the kernel reads no text of, carried as written for admission to refuse under every
profile: an `informal` condition, a `tExpression`, which is not executable (BPMN 2.0.2 §8.4.6; CIB refuses any condition type but `tFormalExpression`, `BpmnParse.java:4404-4407`); a script `resource`,
the `camunda:resource` CIB runs as the condition when a `language` is named (`BpmnParse.java:4413-4416`); and the value
of a Data Association that has no transformation and not exactly one source, which BPMN 2.0.2 §10.4.2 does not define
(`Mapping.sources`). -/
inductive UnreadExpression where
  | informal (body : String)
  | resource (payload : ResourceExpression)
  | unsourced
  deriving Repr

/-- The one refusal code of each unread form, which admission returns at every site that reads an expression and
evaluation returns as its run-time twin: `expression.informal`, `expression.resource` and `data.associationSources`. -/
def UnreadExpression.refusal : UnreadExpression → String
  | .informal _ => "expression.informal"
  | .resource _ => "expression.resource"
  | .unsourced => "data.associationSources"

/-- An expression. `literal`, `simpleBoolean`, `variable` and `juel` are evaluated by the kernel, `juel` only under
`Evaluator.juel`; admission refuses `foreign`, a text the reader could not read, and `unread`. -/
inductive Expression where
  | literal (value : Value)
  | simpleBoolean (body : SimpleBoolean)
  | variable (name : String)
  | juel (nodes : List JuelNode)
  | foreign (language source : String)
  | unread (form : UnreadExpression)
  deriving Repr

/-- A configuration value given either literally or by an expression. -/
inductive ValueSource where
  | literal (value : String)
  | expression (body : Expression)
  deriving Repr

/-- Which syntax wrote a mapping, which settles what an unset source means: an unavailable Data Input
(BPMN 2.0.2 §10.4.2), an unresolved `camunda:inputParameter`, `outputParameter` or `camunda:in`/`out`
`sourceExpression` expression, or a `camunda:in`/`out` `source` copy that reads null (CIB-EXT-0021). -/
inductive MappingDialect where
  | dataAssociation
  | ioParameter
  | callVariable
  deriving DecidableEq

/-- `target := source`, evaluated in the scope the owning element names. `sources` are a Data Association's `sourceRef`
items in document order, `[]` for any other dialect: `source` reads the one source, or is the transformation, or, with
neither, is `unread .unsourced` (BPMN 2.0.2 §10.4.2). `scopeLocal` marks a `camunda:in` or `camunda:out` copy written
`local="true"`: an input reads only the calling execution's own variables (`BpmnParse.java:4088-4090`,
`CallableElementParameter.java:54-55`), an output writes its target local to the Call Activity's execution
(`BpmnParse.java:4107-4108`, `CallableElementActivityBehavior.java:136-139`). Admission refuses it (`mapping.local`). -/
structure Mapping where
  target : String
  source : Expression
  dialect : MappingDialect := .dataAssociation
  sources : List String := []
  scopeLocal : Bool := false

/-- A `camunda:script` value of a structured parameter (`BpmnParseUtil.java:224-239`): its `scriptFormat`, its inline
text, `none` when absent, and the `resource` it names instead, as `ScriptWork` carries a Script Task's. -/
-- guard-exception(19): held only by a structured parameter, refused whole (`mapping.structuredParameter`).
structure ParameterScript where
  format : String
  source : Option String := none
  resource : Option String := none

/-- A `camunda:map` entry: its `key` attribute's text and the index of the node holding its value. -/
-- guard-exception(19): held only by a structured parameter, refused whole (`mapping.structuredParameter`).
structure ParameterEntry where
  key : String
  value : Nat

/-- One node of a structured parameter value, the value provider CIB parses (`BpmnParseUtil.java:152-222`): a flat table
in post-order, each child the index of an earlier node, the root last. A `value` is a text leaf read as a scalar
parameter's text is (`Mapping.source`); list items and map entries keep document order. -/
inductive ParameterNode where
  | value (body : Expression)
  | list (items : List Nat)
  | map (entries : List ParameterEntry)
  | script (payload : ParameterScript)

/-- A `camunda:inputParameter` or `outputParameter` whose value is a `camunda:list`, `map` or `script`, beside the
scalar ones its direction's mappings carry: `position` is the index among those mappings before which it runs, in
document order (`BpmnParseUtil.java:89-110`). Admission refuses every one (`mapping.structuredParameter`). -/
-- guard-exception(19): refused whole (`mapping.structuredParameter`, `Kernel.Admission.Data.structuredParameters`).
structure StructuredParameter where
  target : String
  position : Nat
  nodes : List ParameterNode

end Kernel
