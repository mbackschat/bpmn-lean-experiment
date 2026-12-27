module

public import Kernel.IL.Types.Juel

/-! # Values and expressions

The data values a program carries and the expressions that read and produce them: literals, the Simple Boolean
subset, variable reads, JUEL node tables and foreign text, plus the value sources and mappings built on them. Part of
`Kernel.IL.Types`, which re-exports it.
-/

public section

namespace Kernel

/-- Which Java class carries an Integer value: CIB keeps `Integer`, `Long` and `Short` apart (`IntegerValue`,
`LongValue`, `ShortValue`), and Java `equals` and a value's stored type observe it. `unknown` where no input, evaluation
or selected relation fixes the class: the kernel never claims one it was not given (CIB-LIM-0010). JUEL's evaluation
carries the same class. -/
inductive IntClass where
  | unknown
  | integer
  | long
  | short
  deriving DecidableEq, Repr, Inhabited

/-- An Integer's class on the wire, absent when `unknown`, so a value without one keeps its bytes. -/
def IntClass.wireName : IntClass → Option String
  | .unknown => none
  | .integer => some "integer"
  | .long => some "long"
  | .short => some "short"

/-- Whether `value` lies in the range of the Java class: a Java `int` for `Integer`, a `short` for `Short`. A Long and an
unknown class take the wire's own bound. -/
def IntClass.inRange (carrier : IntClass) (value : Int) : Bool :=
  match carrier with
  | .integer => -2147483648 ≤ value && value ≤ 2147483647
  | .short => -32768 ≤ value && value ≤ 32767
  | .long | .unknown => true

/-- The type of a null value: CIB stores a submitted empty form field of type `long` as a `LongValue` holding `null`
(`LongFormType.java:45-46`, `FormFieldHandler.java:133-153`), a typed null whose type it keeps, beside the untyped
`null` of every other source. No expression, comparison or condition observes the type, which Java's `null` does not
carry; only a stored value's type does. Every typed null is outside the admitted value domain until Product 2's forms
deliver one. -/
inductive NullType where -- guard-exception(3): the type a typed null keeps, which no expression reads, not a copy of JUEL's `JVal`.
  | untyped
  | boolean
  | int (carrier : IntClass)
  | double
  | string
  | date
  deriving DecidableEq, Repr, Inhabited

/-- A typed null's type on the wire: the value kind it is a null of, with an Integer's class as `IntClass.wireName`
names it; `none` for the untyped null, which keeps its bytes. -/
def NullType.wireName : NullType → Option (String × Option String)
  | .untyped => none
  | .boolean => some ("boolean", none)
  | .int carrier => some ("integer", carrier.wireName)
  | .double => some ("double", none)
  | .string => some ("string", none)
  | .date => some ("date", none)

/-- The type of an opaque value: CIB's File and Bytes values (`ValueType.FILE`, `ValueType.BYTES`) and Spin's JSON and
XML values, whose content the host holds (R-N6). -/
inductive OpaqueType where
  | file
  | bytes
  | json
  | xml
  deriving DecidableEq, Repr, Inhabited

/-- An opaque value's type on the wire, CIB's name of the value type. -/
def OpaqueType.wireName : OpaqueType → String
  | .file => "file"
  | .bytes => "bytes"
  | .json => "json"
  | .xml => "xml"

/-- A File, Bytes, JSON or XML value by its type, its content's digest and its content's size in bytes; the host holds
the content. -/
structure OpaqueValue where
  type : OpaqueType
  digest : String
  size : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Whether a Java `double` of these IEEE 754 binary64 bits may be a value: every one but `-0.0`, which CIB keeps until
its transaction ends and its database then stores as `0.0`, and a NaN other than Java's canonical one. -/
def keptBits (bits : UInt64) : Bool :=
  bits != 0x8000000000000000 && (bits &&& 0x7fffffffffffffff ≤ 0x7ff0000000000000 || bits == 0x7ff8000000000000)

/-- The bits of a Java `double` a value may hold (`keptBits`), so that no other can be stored, sent or published. -/
structure KeptDouble where
  bits : UInt64
  kept : keptBits bits = true
  deriving Repr, DecidableEq

/-- The one maker of a kept double: `none` for `-0.0` and for a NaN other than Java's canonical one. -/
def KeptDouble.of? (bits : UInt64) : Option KeptDouble :=
  if kept : keptBits bits = true then some ⟨bits, kept⟩ else none

/-- A typed data value, as the scenario contract's `variableValue` carries it. -/
-- guard-exception(9): OD2 (4), owner-approved 2026-11-17: the bounded value tree, nesting through `list` and `map` only.
inductive Value where -- guard-exception(3): the portable value vocabulary JUEL's `JVal` is built on (its List and Map carry these values), not a copy of it.
  | null (type : NullType)
  | bool (value : Bool)
  | int (value : Int) (carrier : IntClass)
  | decimal (coefficient : Int) (scale : Nat)
  /-- A Java `double` by its IEEE 754 binary64 bits, so equality and the wire stay exact. -/
  | double (value : KeptDouble)
  /-- A Java `Date` by its milliseconds since the Unix epoch, UTC: a Java `long`, so a signed decimal string on the wire. -/
  | date (epochMs : Int)
  | string (value : String)
  | stringList (items : List String)
  | list (items : List Value)
  | map (entries : List (String × Value))
  /-- A File, Bytes, JSON or XML value, whose content no kernel site reads: a site that expects a kind takes it as
  another Java object, as it takes a List or a Map, and a read of its content is refused (`value-opaque`,
  CIB-LIM-0196). -/
  | opaque (value : OpaqueValue)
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

/-- Where a script's text is: inline, or the name of the deployment resource CIB loads instead, a non-empty
`camunda:resource` winning over the text (`ScriptUtil.getScript`, `ScriptUtil.java:66-75`). -/
inductive ScriptSource where
  | inline (text : String)
  | resource (name : String)
  deriving Repr

/-- The refusal of a script at a site that refuses `code`: an inline text the site's own, a resource
`expression.resource`, which no profile reads. -/
def ScriptSource.refusal (code : String) : ScriptSource → String
  | .inline _ => code
  | .resource _ => "expression.resource"

/-- An expression. `literal`, `simpleBoolean`, `variable` and `juel` are evaluated by the kernel, `juel` only under
`Evaluator.juel`, and `script` through its host's answer; admission refuses `foreign`, a text the reader could not read,
`unread`, and every `script`. -/
inductive Expression where
  | literal (value : Value)
  | simpleBoolean (body : SimpleBoolean)
  | variable (name : String)
  | juel (nodes : List JuelNode)
  | foreign (language source : String)
  | unread (form : UnreadExpression)
  /-- A script in `format` that the host evaluates (`HostRequest.script`), which the reader builds only from a
  condition's own `language` (SCRIPT-SEMANTICS-SPEC "Host-evaluated values inside a transition", item 8). A source
  starting with `${` or `#{` is CIB's dynamic script, which is carried and refused like the rest. -/
  | script (format : String) (source : ScriptSource)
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

/-- A `camunda:script` value of a structured parameter (`BpmnParseUtil.java:224-239`): its `scriptFormat`, `""` when
absent, its inline text, `none` when absent, and the `resource` it names instead, as `ScriptWork` carries a Script Task's.
-/
-- guard-exception(19): refused at its node (`mapping.parameter.script`); `scriptFormat` read by deployment.
structure ParameterScript where
  format : String
  source : Option String := none
  resource : Option String := none

/-- A `camunda:map` entry: its `key` attribute's raw text, by which CIB orders and de-duplicates the entries
(`BpmnParseUtil.java:182-190`, `ElValueProvider.java:51-54`), the key's reading as the EL expression CIB evaluates
(`keyValue`), and the index of the node holding its value. A missing `key` attribute is carried as `""`, which CIB
refuses deploying as it refuses an empty one (`BpmnParseUtil.java:185-188`). -/
structure ParameterEntry where
  key : String
  keyValue : Expression
  value : Nat

/-- One node of a structured parameter value, the value provider CIB parses (`BpmnParseUtil.java:152-222`): a flat table
in post-order, each child the index of an earlier node, the root last. A `value` is a text leaf read as a scalar
parameter's text is; list items and map entries keep document order. `several` is a parameter or map entry holding
more than one child element, each read as a list item is, which CIB refuses deploying ("Nested parameter can at most
have one child element", `BpmnParseUtil.java:152-163`). -/
inductive ParameterNode where
  | value (body : Expression)
  | list (items : List Nat)
  | map (entries : List ParameterEntry)
  | script (payload : ParameterScript)
  | several (values : List Nat)

/-- What a mapping's target receives: an expression's value, or, for a `camunda:inputParameter` or `outputParameter`
whose value is a `camunda:list`, `map` or `script`, the value built from its node table, root last. Both share one
parameter list in document order (`BpmnParseUtil.java:89-110`). `Kernel.Admission.Data.structured` decides which
structured sources run; outside `ioParameter`, where no syntax writes one, it refuses every one
(`mapping.structuredParameter.dialect`). -/
inductive MappingSource where
  | expression (body : Expression)
  | structured (nodes : List ParameterNode)

/-- The expression a mapping's source evaluates, `none` for a structured source. -/
def MappingSource.expression? : MappingSource → Option Expression
  | .expression body => some body
  | .structured _ => none

/-- `target := source`, evaluated in the scope the owning element names. `sources` are a Data Association's `sourceRef`
items in document order, `[]` for any other dialect: `source` reads the one source, or is the transformation, or, with
neither, is `unread .unsourced` (BPMN 2.0.2 §10.4.2). `scopeLocal` marks a `camunda:in` or `camunda:out` copy written
`local="true"`: an input reads only the calling execution's own variables (`BpmnParse.java:4088-4090`,
`CallableElementParameter.java:54-55`), an output writes its target local to the Call Activity's execution
(`BpmnParse.java:4107-4108`, `CallableElementActivityBehavior.java:136-139`). Admission refuses it (`mapping.local`). -/
structure Mapping where
  target : String
  source : MappingSource
  dialect : MappingDialect := .dataAssociation
  sources : List String := []
  scopeLocal : Bool := false

/-- One entry of a Call's or a Signal throw's copy list in document order: a copy of one value (a Data Association or a
`camunda:in`/`out` entry), or a `variables="all"` entry copying every variable, only the source execution's own
variables (input) or each written local to the Call's execution (output) when `scopeLocal` (`BpmnParse.java:4070-4093`).
CIB applies the entries in order, each `variables="all"` one where it stands with its own flag
(`CallableElement.java:127-135`, `CallableElementParameter.java:54-64`), so repeated entries are kept. -/
inductive VariableCopy where
  | copy (mapping : Mapping)
  | allVariables (scopeLocal : Bool)

/-- The value copies of a copy list, in order, without its `variables="all"` entries. -/
def copiedMappings (copies : List VariableCopy) : List Mapping :=
  copies.filterMap fun
    | .copy mapping => some mapping
    | .allVariables _ => none

/-- The `scopeLocal` flag of each `variables="all"` entry of a copy list, in order. -/
def allVariables (copies : List VariableCopy) : List Bool :=
  copies.filterMap fun
    | .copy _ => none
    | .allVariables scopeLocal => some scopeLocal

end Kernel
