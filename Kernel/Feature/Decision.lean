module

public import Kernel.Hooks

/-! # Decision: DMN decision tables, a sub-feature of Work

`Kernel.Feature.Work` reaches it only through its own hooks record (`Kernel.Feature.Work.WorkHooks.runDecision`), which
`Kernel.Registry` fills, since features never import each other (ARCHITECTURE-SPEC "Modules and build shape"). A
Business Rule Task whose `camunda:decisionRef` names a decision the program carries evaluates that decision table
when its occurrence begins and completes in the same step
([decision semantics](../../docs/kernel/semantics/DECISION-SEMANTICS-SPEC.md#5-evaluation)), in CIB's three passes
(`DecisionTableEvaluationHandler.java:101-161`): every input is read and converted, every rule is tested, every
matching rule's outputs are converted, and only then does the hit policy select. The mapped result is written by the
nearest-owner rule from the task's scope occurrence, before the task leaves, so its outgoing conditions read it
(`DecisionEvaluationUtil.java:79-87`). Every refusal of `Kernel.Admission.Work.Decision` reaches a site here only as an
`unsupported` code of the same name.
-/

public section

namespace Kernel.Feature.Decision

/-- Item 8: every decision failure takes the stimulus' evaluation-failure outcome, which `Step` derives from a
rollback (EXPRESSION-SEMANTICS-SPEC, failure outcomes per stimulus). -/
def failed : Failure := .rolledBack "decision-failed"

/-- A whole number as a Java `Long`, within the range a value may hold (CIB-LIM-0014). -/
def longValue (whole : Int) : Except Failure Value :=
  if portableInteger whole then .ok (.int whole .long)
  -- dynamic-only(extension CIB-EXT-0032): CIB goes on with a `Long` no value holds
  else .error (.unsupported "decision-conversion-range")

/-- A Java `Double`, which may be any but a negative zero (CIB-LIM-0014). -/
def doubleValue (bits : UInt64) : Except Failure Value :=
  match KeptDouble.of? bits with
  | some kept => .ok (.double kept)
  -- dynamic-only(extension CIB-EXT-0032): only a text names a negative zero, which CIB goes on with
  | none => .error (.unsupported "decision-conversion-range")

/-- CIB's `typeRef` transformers for the values the kernel holds (item 7, `DmnTypeDefinitionImpl.java:41-58`): null is
never converted; a value whose Java form the kernel does not decide is `unsupported`. FEEL reads the input expression
before any conversion, and gives null for a NaN and an infinity (`DefaultValueMapper.scala:69`). -/
def convert (typeRef : TypeRef) (value : Value) : Except Failure Value :=
  match typeRef, value with
  | _, .null type => .ok (.null type)
  -- every converted value is a Java `Integer`: `IntegerDataTypeTransformer` gives `Variables.integerValue` (`:32-39`)
  | .integer, .int n _ => if withinJavaInt n then .ok (.int n .integer) else .error failed
  | .integer, .decimal coefficient scale =>
    -- dynamic-only(extension CIB-EXT-0032): CIB reads a Number through `doubleValue`, exact only up to 15 significant digits
    if significantDigits coefficient > 15 then .error (.unsupported "decision-conversion-range")
    else if coefficient % (10 : Int) ^ scale != 0 then .error failed
    else
      let n := coefficient / (10 : Int) ^ scale
      if withinJavaInt n then .ok (.int n .integer) else .error failed
  | .integer, .string text =>
    -- dynamic-only(extension CIB-EXT-0032): `Integer.parseInt` reads Unicode decimal digits the kernel does not decide
    if !isAscii text then .error (.unsupported "decision-conversion-text")
    -- `Integer.parseInt` (`IntegerDataTypeTransformer.java:60`)
    else match parseJavaInt? text with
      | some n => .ok (.int n .integer)
      | none => .error failed
  | .integer, .double value =>
    match Double.decimalOfDouble? value.bits with
    | none => .ok (.null .untyped)
    -- At its least scale a fraction alone has one; `(int) doubleValue` equals no number beyond `int` (`:54-57`).
    | some (coefficient, scale) =>
      if scale == 0 && withinJavaInt coefficient then .ok (.int coefficient .integer) else .error failed
  | .integer, .bool _ => .error failed
  -- every converted value is a Java `Long`: `LongDataTypeTransformer` gives `Variables.longValue` (`:32-39`)
  | .long, .int n _ => longValue n
  | .long, .decimal coefficient scale =>
    if coefficient % (10 : Int) ^ scale == 0 then longValue (coefficient / (10 : Int) ^ scale)
    -- dynamic-only(extension CIB-EXT-0032): CIB looks for a fraction through `doubleValue` (`:55-58`), which rounds one away beyond 15 digits
    else if significantDigits coefficient > 15 then .error (.unsupported "decision-conversion-range")
    else .error failed
  | .long, .string text =>
    -- dynamic-only(extension CIB-EXT-0032): `Long.parseLong` reads Unicode decimal digits the kernel does not decide
    if !isAscii text then .error (.unsupported "decision-conversion-text")
    else match parseJavaLong? text with
      | some n => longValue n
      | none => .error failed
  | .long, .double value =>
    match Double.decimalOfDouble? value.bits with
    | none => .ok (.null .untyped)
    | some (coefficient, scale) => if scale == 0 then longValue coefficient else .error failed
  | .long, .bool _ => .error failed
  -- every converted value is a Java `Double`: a number's `doubleValue` and a text's `Double.parseDouble`
  -- (`DoubleDataTypeTransformer.java:31-52`)
  | .double, .int n _ => doubleValue (Double.doubleOfDecimal n 0)
  | .double, .decimal coefficient scale => doubleValue (Double.doubleOfDecimal coefficient scale)
  | .double, .string text =>
    match Double.doubleNumeral? text with
    | none => .error failed
    | some numeral =>
      -- dynamic-only(capacity CIB-LIM-0209): counted as written, before the conversion, whose work grows with them
      if numeral.digitCount > Double.decimalBound then .error (.unsupported "decision-conversion-digits")
      else doubleValue numeral.nearest
  | .double, .double value => if Double.finiteDouble value.bits then .ok (.double value) else .ok (.null .untyped)
  | .double, .bool _ => .error failed
  | .boolean, .bool value => .ok (.bool value)
  | .boolean, .string text =>
    -- dynamic-only(extension CIB-EXT-0032): `equalsIgnoreCase` folds non-ASCII letters (`ſ` as `s`), which the kernel does not decide
    if !isAscii text then .error (.unsupported "decision-conversion-text")
    else
      let folded := text.map Char.toLower
      if folded == "true" then .ok (.bool true) else if folded == "false" then .ok (.bool false) else .error failed
  | .boolean, .int _ _ => .error failed
  | .boolean, .decimal _ _ => .error failed
  | .string, .string text => .ok (.string text)
  | .string, .bool value => .ok (.string (if value then "true" else "false"))
  | .string, .int n _ => .ok (.string (toString n))
  -- dynamic-only(extension CIB-EXT-0032): `String.valueOf` of a BigDecimal is a Java text form the kernel does not decide
  | .string, .decimal _ _ => .error (.unsupported "decision-conversion-kind")
  | _, .list _ => .error (.unsupported "decision-input-kind") -- dynamic-only(extension CIB-EXT-0032): a collection is the run's data
  | _, .map _ => .error (.unsupported "decision-input-kind") -- dynamic-only(extension CIB-EXT-0032): a collection is the run's data
  | _, .stringList _ => .error (.unsupported "decision-input-kind") -- dynamic-only(extension CIB-EXT-0032): a collection is the run's data
  -- dynamic-only(mechanism CIB-LIM-0196): the kernel never holds an opaque value's content, which a transformer reads
  | _, .opaque _ => .error (.unsupported "value-opaque")
  | .date, .double value => if Double.finiteDouble value.bits then .error failed else .ok (.null .untyped)
  | _, .double value =>
    if Double.finiteDouble value.bits then
      -- dynamic-only(extension CIB-EXT-0032): a Double is the run's data, and no retained CIB answer shows its text or its failure under `boolean`
      .error (.unsupported "decision-input-kind")
    else .ok (.null .untyped)
  | .date, .date epochMs => .ok (.date epochMs)
  | .date, .string text =>
    match Moment.columnDateTime? text.toList with
    | some epochMs => .ok (.date epochMs)
    -- dynamic-only(extension CIB-EXT-0032): `SimpleDateFormat` reads far more, and drops an offset and a fraction without a word
    | none => .error (.unsupported "decision-conversion-text")
  | .date, .bool _ | .date, .int _ _ | .date, .decimal _ _ => .error failed
  | _, .date _ => .error (.unsupported "decision-input-kind") -- dynamic-only(extension CIB-EXT-0032): no retained CIB answer shows a Date under another type
  | .foreign _, .bool _ | .foreign _, .int _ _ | .foreign _, .decimal _ _ | .foreign _, .string _ =>
    .error (.unsupported "decision-type-ref")

/-- An input's value: the visible binding nearest its scope occurrence, converted by its `typeRef`. An absent variable
reads as null, as `feel-scala` resolves an unknown name to null (`NO_VARIABLE_FOUND` is a suppressed failure since
1.17, pinned `1.19.3`). -/
def readInput (variables : List (String × Value)) (input : DecisionInput) : Except Failure Value :=
  match input.expression, input.typeRef with
  | .variable name, some typeRef => convert typeRef (((variables.find? (·.1 == name)).map (·.2)).getD (.null .untyped))
  | .variable _, none => .error (.unsupported "decision-input-type")
  | .foreign _, _ => .error (.unsupported "decision-input-expression")

/-- A literal as the value FEEL yields: a whole number a value may hold is a Java integral number, any other a Decimal.
Its class stays unknown, since admission lets a number output through only under a `typeRef`, whose conversion decides its
Java type; feel-scala's `JavaValueMapper` yields a `Long` for it, which an untyped number output would keep. -/
def literalValue : FeelLiteral → Except Failure Value
  | .null => .ok (.null .untyped)
  | .bool value => .ok (.bool value)
  | .string value => .ok (.string value)
  | .dateTime text =>
    match Moment.zonedDateTime? text.toList with
    | some epochMs => .ok (.date epochMs)
    | none => .error (.unsupported "decision-date")
  | .number coefficient scale =>
    if scale == 0 && portableInteger coefficient then .ok (.int coefficient .unknown)
    else if significantDigits coefficient ≤ 15 then .ok (.decimal coefficient scale)
    else .error (.unsupported "decision-number")

/-- `count × 10^exponent` against `coefficient × 10^-scale`: the sign of the difference. -/
def compareNumber (count exponent coefficient : Int) (scale : Nat) : Ordering :=
  let shift := exponent + scale
  compare (count * (10 : Int) ^ shift.toNat) (coefficient * (10 : Int) ^ (-shift).toNat)

/-- Three-valued FEEL comparison of a converted input with a literal: `none` is null, which a NaN and an infinity are
too. FEEL's numbers are decimals, and it reads a Double by the decimal Java writes for it, so 0.1 equals `0.1`. It takes a
Date as a date and time without a zone, in the server's, which is UTC here (`DefaultValueMapper.scala`, CIB-CFG-0013). -/
def ordering (value : Value) (bound : FeelLiteral) : Option Ordering :=
  match value, bound with
  | .int n _, .number coefficient scale => some (compareNumber n 0 coefficient scale)
  | .double value, .number coefficient scale =>
    (Double.writtenDecimal? value.bits).map fun (count, exponent) => compareNumber count exponent coefficient scale
  | .date epochMs, .dateTime text => (Moment.localDateTime? text.toList).map (compare epochMs ·)
  | .int _ _, _ | .double _, _ | .date _, _ => none
  | .null _, _ | .bool _, _ | .decimal _ _, _ | .string _, _ | .stringList _, _ | .list _, _
  | .map _, _ | .opaque _, _ => none

def satisfies (operator : Comparison) (order : Ordering) : Bool :=
  match operator with
  | .lt => order == .lt
  | .le => order != .gt
  | .gt => order == .gt
  | .ge => order != .lt

/-- Item 5: equality against null is two-valued (`null` matches only null), a comparison or interval against null is
null, and a literal compares by value with an input of its kind, which admission makes the only kind
(`decision.testKind`). -/
def test (value : Value) : UnaryTest → Option Bool
  | .literal .null =>
    match value with
    | .null _ => some true
    | .double value => some (!Double.finiteDouble value.bits)
    | .bool _ | .int _ _ | .decimal _ _ | .date _ | .string _ | .stringList _ | .list _ | .map _
    | .opaque _ => some false
  | .literal literal =>
    match value, literal with
    | .null _, _ => some false
    | .int _ _, .number _ _ | .double _, .number _ _ | .date _, .dateTime _ => some (ordering value literal == some .eq)
    | .string text, .string expected => some (text == expected)
    | .bool flag, .bool expected => some (flag == expected)
    | .int _ _, _ | .double _, _ | .date _, _ | .string _, _ | .bool _, _ => some false
    | .decimal _ _, _ | .stringList _, _ | .list _, _ | .map _, _ | .opaque _, _ =>
      some false
  | .compare operator bound => (ordering value bound).map (satisfies operator)
  | .interval range =>
    match ordering value range.low, ordering value range.high with
    | some low, some high =>
      some ((if range.lowClosed then low != .lt else low == .gt) && (if range.highClosed then high != .gt else high == .lt))
    | _, _ => none

/-- A date limit the kernel does not read, one with a zone included: FEEL would test it as null, or never meet it. -/
def unreadLimit : FeelLiteral → Bool
  | .dateTime text => (Moment.localDateTime? text.toList).isNone
  | .null | .bool _ | .number _ _ | .string _ => false

def unreadTest : UnaryTest → Bool
  | .literal value => unreadLimit value
  | .compare _ bound => unreadLimit bound
  | .interval range => unreadLimit range.low || unreadLimit range.high

/-- A test list is the three-valued disjunction of its tests; `not` swaps true and false and keeps null. A date the kernel
does not read stops the decision, so that no other rule is chosen in its place. -/
def entryHolds (value : Value) : InputEntry → Except Failure Bool
  | .any => .ok true
  | .foreign _ => .error (.unsupported "decision-feel")
  | .tests list =>
    if (list.first :: list.rest).any unreadTest then .error (.unsupported "decision-date") else
    let results := (list.first :: list.rest).map (test value)
    let disjunction : Option Bool :=
      if results.any (· == some true) then some true else if results.any (·.isNone) then none else some false
    .ok (if list.negated then disjunction.map (!·) == some true else disjunction == some true)

/-- A rule matches only when every input entry is true. -/
def ruleMatches (values : List Value) (rule : DecisionRule) : Except Failure Bool := do
  let held ← (values.zip rule.inputs).mapM fun (value, entry) => entryHolds value entry
  .ok (held.all id)

/-- One matching rule's entry map, each output entry converted by its output's `typeRef`, in output order. An output
without a name is the only one and gets the empty name, which no value shows: admission refuses the mappings that would
make a map of it (`work.rule.outputName`). -/
def ruleEntries (outputs : List DecisionOutput) (rule : DecisionRule) : Except Failure (List (String × Value)) :=
  (outputs.zip rule.outputs).mapM fun (output, entry) => do
    let literal ← match entry with
      | .literal value => literalValue value
      | .blank => .error (.unsupported "decision-blank-output")
      | .foreign _ => .error (.unsupported "decision-feel")
    let value ← match output.typeRef with
      | some typeRef => convert typeRef literal
      | none => .ok literal
    .ok ((output.name.getD ""), value)

/-- Value equality as CIB's typed values compare (`DmnEvaluatedOutputImpl.java:69-80`), over the kinds an output
holds. -/
def sameValue : Value → Value → Bool
  | .null _, right =>
    match right with
    | .null _ => true
    | .bool _ | .int _ _ | .decimal _ _ | .double _ | .date _ | .string _ | .stringList _ | .list _ | .map _
    | .opaque _ => false
  | .bool left, right =>
    match right with
    | .bool right => left == right
    | .null _ | .int _ _ | .decimal _ _ | .double _ | .date _ | .string _ | .stringList _ | .list _ | .map _
    | .opaque _ => false
  | .int left leftClass, right =>
    match right with
    | .int right rightClass => left == right && leftClass == rightClass
    | .null _ | .bool _ | .decimal _ _ | .double _ | .date _ | .string _ | .stringList _ | .list _ | .map _
    | .opaque _ => false
  | .string left, right =>
    match right with
    | .string right => left == right
    | .null _ | .bool _ | .int _ _ | .decimal _ _ | .double _ | .date _ | .stringList _ | .list _ | .map _
    | .opaque _ => false
  | .double left, right =>
    match right with
    | .double right => left.bits == right.bits
    | .null _ | .bool _ | .int _ _ | .decimal _ _ | .date _ | .string _ | .stringList _ | .list _ | .map _
    | .opaque _ => false
  | .date left, right =>
    match right with
    | .date right => left == right
    | .null _ | .bool _ | .int _ _ | .decimal _ _ | .double _ | .string _ | .stringList _ | .list _ | .map _
    | .opaque _ => false
  | .decimal _ _, _ | .stringList _, _ | .list _, _ | .map _, _ | .opaque _, _ => false

def sameEntries (left right : List (String × Value)) : Bool :=
  left.length == right.length && (left.zip right).all fun (l, r) => l.1 == r.1 && sameValue l.2 r.2

/-- Item 5: the hit policy over every matching rule's entry map, in rule order, each beside its rule's id. -/
def applyHitPolicy (table : DecisionTable) (results : List (String × List (String × Value))) :
    Except Failure (List (String × List (String × Value))) :=
  match table.aggregation, table.hitPolicy, results with
  | some _, _, _ => .error (.unsupported "decision-hit-policy")
  | none, .unique, _ :: _ :: _ => .error failed
  | none, .unique, _ => .ok results
  | none, .first, first :: _ => .ok [first]
  | none, .first, [] => .ok []
  | none, .any, first :: rest => if rest.all (sameEntries first.2 ·.2) then .ok [first] else .error failed
  | none, .any, [] => .ok []
  | none, .ruleOrder, _ => .ok results
  | none, .collect, _ => .ok results
  | none, .priority, _ => .error (.unsupported "decision-hit-policy")
  | none, .outputOrder, _ => .error (.unsupported "decision-hit-policy")

/-- The evaluation of `table` against the variables visible from the task's scope occurrence: its converted input values,
and the entry maps of the selected rules, each beside its rule's id. -/
def tableResults (table : DecisionTable) (variables : List (String × Value)) :
    Except Failure (List Value × List (String × List (String × Value))) := do
  let values ← table.inputs.mapM (readInput variables)
  let matching ← table.rules.filterM (ruleMatches values)
  .ok (values, ← applyHitPolicy table (← matching.mapM fun rule => do .ok (rule.id, ← ruleEntries table.outputs rule)))

/-- A Map value in the Data semantics' key order; CIB's entry maps are `HashMap`s, whose order is no fact. -/
def entryMap (entries : List (String × Value)) : Value :=
  .map (entries.mergeSort fun left right => decide (left.1 ≤ right.1))

/-- The mapper CIB applies to the result (`SingleEntryDecisionResultMapper`, `SingleResultDecisionResultMapper`,
`CollectEntriesDecisionResultMapper`, `ResultListDecisionTableResultMapper`, `DmnDecisionResultImpl.java:51-105`). -/
def mapResult (mapping : DecisionResultMapping) (results : List (List (String × Value))) : Except Failure Value :=
  match mapping, results with
  | .singleEntry, [] => .ok (.null .untyped)
  | .singleEntry, [[(_, value)]] => .ok value
  | .singleEntry, _ => .error failed
  | .singleResult, [] => .ok (.null .untyped)
  | .singleResult, [entries] => .ok (entryMap entries)
  | .singleResult, _ => .error failed
  | .collectEntries, _ =>
    if ((results.flatMap (·.map (·.1))).eraseDups).length > 1 then .error failed
    else .ok (.list (results.flatMap (·.map (·.2))))
  | .resultList, _ => .ok (.list (results.map entryMap))

/-- The writes a Business Rule Task's decision makes: `(resultVariable, mapped value)`, or none without a result
variable, since CIB applies no mapper then and its `decisionResult` is transient (`DecisionEvaluationUtil.java:79-87`);
and the evaluation itself, which CIB records in its history either way.
The mapped value lies in the value domain as every variable value does; CIB stores one of any size (CIB-LIM-0140). -/
def runDecision (program : Program) (caller : CallerRef) (work : RuleWork) (variables : List (String × Value)) :
    Except Failure (List (String × Value) × DecisionEvaluation) := do
  let some _ := work.decision.literal? | .error (.unsupported "work-rule-decision-expression")
  let some decision := program.decisionFor? caller work | .error (.unsupported "work-rule-decision-missing")
  let .table table := decision.logic | .error (.unsupported "decision-logic")
  let (inputs, selected) ← tableResults table variables
  let evaluation := { decision := decision.id, inputs
                      matched := selected.map fun (ruleId, entries) => { ruleId, outputs := entries.map (·.2) } }
  match work.resultVariable with
  | none => .ok ([], evaluation)
  | some name =>
    let mapped ← mapResult work.resultMapping (selected.map (·.2))
    if inValueDomain program.options.bounds mapped then .ok ([(name, mapped)], evaluation)
    -- dynamic-only(capacity CIB-LIM-0140): how many rules match, and so the mapped result's size, depends on the run's data.
    else .error (.unsupported "decision-result-outside-domain")

end Kernel.Feature.Decision
