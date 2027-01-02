module

public import Kernel.Feature.Data.Juel.Coercion

/-! # Data: the Core JUEL evaluator

One parsed JUEL text evaluates over the portable value domain and Java's carriers for it, as the pinned
`cibseven-juel` does ([expression semantics](../../../docs/kernel/semantics/EXPRESSION-SEMANTICS-SPEC.md#evaluation)).
Integers are 64-bit and carry their Java class, and a Double is its IEEE 754 bits; a rule that reaches a Java surface
the kernel does not represent ends as `unsupported`. Lean's `String` holds Unicode scalars, so every rule that counts, cuts or
orders a String converts it to UTF-16 code units first, as Java's `String` is.
-/

public section

namespace Kernel.Feature.Data.Juel

/-! ## Operators (`NumberOperations`, `BooleanOperations`; EL §1.7 to §1.11) -/

def aligned (left right : Int × Int) : Int × Int × Int :=
  let scale := max left.2 right.2
  (left.1 * 10 ^ (scale - left.2).toNat, right.1 * 10 ^ (scale - right.2).toNat, scale)

def addDecimal (left right : Int × Int) : Int × Int :=
  let (x, y, scale) := aligned left right
  (x + y, scale)

def subtractDecimal (left right : Int × Int) : Int × Int :=
  let (x, y, scale) := aligned left right
  (x - y, scale)

def multiplyDecimal (left right : Int × Int) : Int × Int := (left.1 * right.1, left.2 + right.2)

/-- `rule` over both operands as Doubles, the left one converted first. -/
def onDoubles (rule : UInt64 → UInt64 → UInt64) (left right : JVal) : Eval JVal := do
  let a ← toDouble left
  let b ← toDouble right
  return .double (rule a b)

/-- `NumberOperations.add`, `sub` or `mul`, given its rule over BigDecimals, over Doubles and over longs. -/
def arithmetic (onDecimal : Int × Int → Int × Int → Int × Int) (onDouble : UInt64 → UInt64 → UInt64)
    (onLong : Int → Int → Int) (left right : JVal) : Eval JVal := do
  match deciding NumberClass.rank (numberClass left) (numberClass right) with
  | .absent => return long 0
  | .bigDecimal =>
    let a ← toDecimal left
    let b ← toDecimal right
    let (coefficient, scale) := onDecimal a b
    return .decimal coefficient scale
  | .double => onDoubles onDouble left right
  | .long =>
    let a ← toLong left
    let b ← toLong right
    return long (onLong a b)

/-- `BigDecimal.divide(divisor, HALF_UP)` by a divisor that is not zero: at the dividend's scale, a half away from
zero. -/
def divideDecimal (left right : Int × Int) : Int × Int :=
  let dividend := left.1.natAbs * 10 ^ right.2.toNat
  let divisor := right.1.natAbs * 10 ^ (-right.2).toNat
  let quotient : Int := ((2 * dividend + divisor) / (2 * divisor) : Nat)
  (if decide (left.1 < 0) == decide (right.1 < 0) then quotient else -quotient, left.2)

/-- `NumberOperations.div`: over Doubles unless an operand is a BigDecimal, two Longs included. -/
def quotient (left right : JVal) : Eval JVal := do
  match deciding NumberClass.rank (numberClass left) (numberClass right) with
  | .absent => return long 0
  | .bigDecimal =>
    let a ← toDecimal left
    let b ← toDecimal right
    -- `ArithmeticException`, which no EL resolver wraps, as for `%` (`NumberOperations.java:127`).
    if b.1 == 0 then fail "juel.arithmetic"
    else
      let (coefficient, scale) := divideDecimal a b
      return .decimal coefficient scale
  | .double | .long => onDoubles Double.divideDoubles left right

def remainder (left right : JVal) : Eval JVal := do
  match deciding NumberClass.rank (numberClass left) (numberClass right) with
  | .absent => return long 0
  | .bigDecimal | .double => onDoubles Double.remainderDoubles left right
  | .long =>
    let a ← toLong left
    let b ← toLong right
    -- `ArithmeticException`, which no EL resolver wraps (`NumberOperations.java:141`).
    if b == 0 then fail "juel.arithmetic" else return long (a.tmod b)

def negate (value : JVal) : Eval JVal :=
  match value with
  | .null => .ok (long 0)
  | .decimal coefficient scale => .ok (.decimal (-coefficient) scale)
  | .double bits => .ok (.double (Double.negateDouble bits))
  | .string _ =>
    if dotEe value then (JVal.double ∘ Double.negateDouble) <$> toDouble value else long <$> (Neg.neg <$> toLong value)
  | .int value .integer => .ok (.int (wrap32 (-value)) .integer)
  | .int value .long => .ok (long (-value))
  -- `(short) -value` (`NumberOperations.java:171-173`).
  | .int value .short => .ok (.int (wrap16 (-value)) .short)
  | .int value .unknown =>
    -- dynamic-only(capacity CIB-LIM-0010): the least Integer or Short negates to itself, the same number as a Long does not.
    if value == -2147483648 || value == -32768 then limit "juel.integerCarrier" else .ok (.int (wrap64 (-value)) .unknown)
  | .bool _ | .date _ | .list _ | .map _ => fail elError

def isEmpty : JVal → Bool
  | .null => true
  | .string value => value.isEmpty
  | .list items => items.isEmpty
  | .map entries => entries.isEmpty
  | .bool _ | .int _ _ | .decimal _ _ | .double _ | .date _ => false

def unary (op : JuelUnary) (value : JVal) : Eval JVal :=
  match op with
  | .not => (JVal.bool ∘ not) <$> toBool value
  | .neg => negate value
  | .empty => .ok (.bool (isEmpty value))

def orderOf (left right : Int) : Ordering := if left < right then .lt else if left > right then .gt else .eq

/-- `BooleanOperations.lt0`'s order of `left` against `right`, both non-null; `none` for a NaN on either side. -/
def order (left right : JVal) : Eval (Option Ordering) := do
  match deciding OrderClass.rank (orderClass left) (orderClass right) with
  | .bigDecimal =>
    let a ← toDecimal left
    let b ← toDecimal right
    let (x, y, _) := aligned a b
    return some (orderOf x y)
  | .double => return Double.orderDoubles? (← toDouble left) (← toDouble right)
  | .long => return some (orderOf (← toLong left) (← toLong right))
  | .text => return some (compareUnits (utf16 (← toText left)) (utf16 (← toText right)))
  | .boolean _ | .date _ | .incomparable =>
    match orderClass left, orderClass right with
    | .boolean a, .boolean b => return some (orderOf (if a then 1 else 0) (if b then 1 else 0))
    | .date a, .date b => return some (orderOf a b)
    -- A Boolean or a Date against another class is a `ClassCastException`; two collections are no `Comparable`.
    | _, _ => fail elError

/-- `<`, `>`, `<=` or `>=`: `inclusive` answers two nulls, `holds` reads the order of two non-null operands. `<=` is
“not greater” and `>=` “not less”, as in Java, so both hold for a NaN. -/
def relational (inclusive : Bool) (holds : Option Ordering → Bool) (left right : JVal) : Eval JVal := do
  -- dynamic-only(capacity CIB-LIM-0010): Java answers two collections by reference identity first, which values do not have.
  if (isList left && isList right) || (isMap left && isMap right) then limit "juel.identity"
  else if isNull left && isNull right then return .bool inclusive
  else if isNull left || isNull right then return .bool false
  else return .bool (holds (← order left right))

/-- Three-valued conjunction: false wins, then unknown. -/
def allEqual (answers : List (Option Bool)) : Option Bool :=
  if answers.contains (some false) then some false else if answers.contains none then none else some true

/-- Three-valued disjunction: true wins, then unknown. -/
def anyEqual (answers : List (Option Bool)) : Option Bool :=
  if answers.contains (some true) then some true else if answers.contains none then none else some false

/-- Java `equals` of two Integers (`Integer`, `Long` and `Short.equals`): unequal values are unequal; equal values are
equal when both classes are known and the same, unequal when both are known and differ, and otherwise unknown. -/
def integersEqual (a : Int) (classA : IntClass) (b : Int) (classB : IntClass) : Option Bool :=
  if a != b then some false
  else
    match classA, classB with
    | .unknown, _ | _, .unknown => none
    | _, _ => some (classA == classB)

/-- Java `equals` of an evaluated value against a context value, three-valued: `none` when it depends on the class of
an Integer one side does not record, or on an opaque value, which `fromValue` keeps out of
every evaluated value (`value-opaque`). Every comparison the evaluator makes has a
context value on one side, an item or entry of a collection or the collection itself, whose `equals` Java keeps
symmetric; so two equal Integers leave the answer to their classes. -/
def javaEquals (left : JVal) (right : Value) : Option Bool :=
  match left with
  | .int a classA =>
    match right with
    | .int b classB => integersEqual a classA b classB
    | .opaque _ => none
    | .null _ | .bool _ | .decimal _ _ | .double _ | .string _ | .stringList _ | .list _ | .map _ | .date _ => some false
  | .decimal a scaleA =>
    match right with
    | .decimal b scaleB => some (a == b && scaleA == (scaleB : Int))
    | .opaque _ => none
    | .null _ | .bool _ | .int _ _ | .double _ | .string _ | .stringList _ | .list _ | .map _ | .date _ => some false
  | .double a =>
    match right with
    | .double b => some (a == b.bits)
    | .opaque _ => none
    | .null _ | .bool _ | .int _ _ | .decimal _ _ | .string _ | .stringList _ | .list _ | .map _ | .date _ => some false
  | .date a =>
    match right with
    | .date b => some (a == b)
    | .opaque _ => none
    | .null _ | .bool _ | .int _ _ | .decimal _ _ | .double _ | .string _ | .stringList _ | .list _ | .map _ => some false
  | .list items => valueEquals (.list items) right
  | .map entries => valueEquals (.map entries) right
  | .null =>
    match right with
    | .null _ => some true
    | .opaque _ => none
    | .bool _ | .int _ _ | .decimal _ _ | .double _ | .string _ | .stringList _ | .list _ | .map _ | .date _ => some false
  | .bool a =>
    match right with
    | .bool b => some (a == b)
    | .opaque _ => none
    | .null _ | .int _ _ | .decimal _ _ | .double _ | .string _ | .stringList _ | .list _ | .map _ | .date _ => some false
  | .string a =>
    match right with
    | .string b => some (a == b)
    | .opaque _ => none
    | .null _ | .bool _ | .int _ _ | .decimal _ _ | .double _ | .stringList _ | .list _ | .map _ | .date _ => some false
where
  /-- Two context values, each Integer of the class its source recorded. -/
  valueEquals : Value → Value → Option Bool
    | .opaque _, _ => none
    | .date a, right =>
      match right with
      | .date b => some (a == b)
      | .opaque _ => none
      | .null _ | .bool _ | .int _ _ | .decimal _ _ | .double _ | .string _ | .stringList _ | .list _ | .map _ => some false
    | .int a classA, right =>
      match right with
      | .int b classB => integersEqual a classA b classB
      | .opaque _ => none
      | .null _ | .bool _ | .decimal _ _ | .double _ | .string _ | .stringList _ | .list _ | .map _ | .date _ => some false
    | .decimal a scaleA, right =>
      match right with
      | .decimal b scaleB => some (a == b && scaleA == scaleB)
      | .opaque _ => none
      | .null _ | .bool _ | .int _ _ | .double _ | .string _ | .stringList _ | .list _ | .map _ | .date _ => some false
    | .double a, right =>
      match right with
      | .double b => some (a.bits == b.bits)
      | .opaque _ => none
      | .null _ | .bool _ | .int _ _ | .decimal _ _ | .string _ | .stringList _ | .list _ | .map _ | .date _ => some false
    | .list left, right =>
      match right with
      | .list right =>
        if left.length != right.length then some false
        else allEqual ((left.attach.zip right).map fun (⟨a, _⟩, b) => valueEquals a b)
      | .stringList right => textsEqual right left
      | .opaque _ => none
      | .null _ | .bool _ | .int _ _ | .decimal _ _ | .double _ | .string _ | .map _ | .date _ => some false
    | .stringList left, right =>
      match right with
      | .stringList right => some (left == right)
      | .list right => textsEqual left right
      | .opaque _ => none
      | .null _ | .bool _ | .int _ _ | .decimal _ _ | .double _ | .string _ | .map _ | .date _ => some false
    | .map left, right =>
      match right with
      | .map right =>
        if left.length != right.length then some false
        else allEqual (left.attach.map fun ⟨entry, _⟩ =>
          match right.find? (·.1 == entry.1) with
          | some (_, other) => valueEquals entry.2 other
          | none => some false)
      | .opaque _ => none
      | .null _ | .bool _ | .int _ _ | .decimal _ _ | .double _ | .string _ | .stringList _ | .list _ | .date _ => some false
    | .null _, right =>
      match right with
      | .null _ => some true
      | .opaque _ => none
      | .bool _ | .int _ _ | .decimal _ _ | .double _ | .string _ | .stringList _ | .list _ | .map _ | .date _ => some false
    | .bool a, right =>
      match right with
      | .bool b => some (a == b)
      | .opaque _ => none
      | .null _ | .int _ _ | .decimal _ _ | .double _ | .string _ | .stringList _ | .list _ | .map _ | .date _ => some false
    | .string a, right =>
      match right with
      | .string b => some (a == b)
      | .opaque _ => none
      | .null _ | .bool _ | .int _ _ | .decimal _ _ | .double _ | .stringList _ | .list _ | .map _ | .date _ => some false
  termination_by left => sizeOf left
  decreasing_by
    all_goals simp_wf
    · have := List.sizeOf_lt_of_mem ‹_ ∈ left›; omega
    · have := List.sizeOf_lt_of_mem ‹entry ∈ left›
      cases entry; simp_all; omega
  /-- A `stringList` against a List: equal Strings in order. -/
  textsEqual (texts : List String) (items : List Value) : Option Bool :=
    if texts.length != items.length then some false
    else allEqual ((texts.zip items).map fun (text, item) =>
      match item with
      | .string other => some (other == text)
      | .opaque _ => none
      | .null _ | .bool _ | .int _ _ | .decimal _ _ | .double _ | .date _ | .stringList _ | .list _ | .map _ => some false)

def decided (answer : Option Bool) : Eval Bool :=
  match answer with
  | some value => .ok value
  -- dynamic-only(capacity CIB-LIM-0010): an Integer's Java class is not recorded on one side of an `equals`.
  | none => limit "juel.integerCarrier"

/-- `BooleanOperations.eq`. -/
def equal (left right : JVal) : Eval Bool := do
  match deciding EqualClass.rank (equalClass left) (equalClass right) with
  | .absent => return isNull left && isNull right
  | .bigDecimal => return (← toDecimal left) == (← toDecimal right)
  -- `Double.equals` compares the bits, in which every NaN is one: `0.0` differs from `-0.0` and a NaN equals itself.
  | .double => return (← toDouble left) == (← toDouble right)
  | .long => return (← toLong left) == (← toLong right)
  | .boolean => return (← toBool left) == (← toBool right)
  | .text => return (← toText left) == (← toText right)
  | .byEquals value => decided (javaEquals left value)

/-- `left op right`, the one dispatch over `JuelBinary`: `and` and `or` skip their right operand once the left one
decides (EL §1.9); every other operator evaluates both, left first. -/
def binary (op : JuelBinary) (sub : Nat → Eval JVal) (leftIndex rightIndex : Nat) : Eval JVal :=
  let both (rule : JVal → JVal → Eval JVal) : Eval JVal := do rule (← sub leftIndex) (← sub rightIndex)
  let logical (decisive : Bool) : Eval JVal := do
    let first ← toBool (← sub leftIndex)
    if first == decisive then return .bool first
    return .bool (← toBool (← sub rightIndex))
  match op with
  | .div => both quotient
  | .and => logical false
  | .or => logical true
  | .eq => both fun left right => JVal.bool <$> equal left right
  | .ne => both fun left right => (JVal.bool ∘ not) <$> equal left right
  | .lt => both (relational false (· == some .lt))
  | .gt => both (relational false (· == some .gt))
  | .le => both (relational true (· != some .gt))
  | .ge => both (relational true (· != some .lt))
  | .add => both (arithmetic addDecimal Double.addDoubles (· + ·))
  | .sub => both (arithmetic subtractDecimal Double.subtractDoubles (· - ·))
  | .mul => both (arithmetic multiplyDecimal Double.multiplyDoubles (· * ·))
  | .mod => both remainder

/-! ## Arguments of a method, and a list's index -/

-- dynamic-only(capacity CIB-LIM-0010): an argument kind outside the listed parameter's is the run's data.
def wrongArgument {α : Type} : Eval α := limit "juel.methodArgument"

def textArgument : Option JVal → Eval String
  | some (.string value) => .ok value
  | none | some .null | some (.bool _) | some (.int _ _) | some (.decimal _ _) | some (.double _) | some (.date _)
  | some (.list _) | some (.map _) => wrongArgument

def intArgument : Option JVal → Eval Int
  | some (.int value _) => .ok (wrap32 value)
  | some (.double bits) =>
    match intOfDouble? bits with
    | some value => .ok value
    | none => wrongArgument
  | none | some .null | some (.bool _) | some (.decimal _ _) | some (.date _) | some (.string _) | some (.list _)
  | some (.map _) => wrongArgument

/-! ## Property access (`AstProperty.eval`; EL §1.6) -/

/-- `ListELResolver`'s index: an Integer narrowed as `intValue`, a Double by `intOfDouble?`, a String through
`Integer.parseInt`. -/
def listIndex (name : JVal) : Eval Int :=
  match textArgument (some name), intArgument (some name) with
  | .ok digits, _ =>
    -- dynamic-only(extension CIB-LIM-0010): `Integer.parseInt` reads Unicode digits the kernel does not model.
    if !isAscii digits then limit "juel.nonAsciiText"
    else match parseJavaInt? digits with
      | some parsed => .ok parsed
      | none => fail elError
  | .error _, .ok index => .ok index
  -- dynamic-only(interpretation CIB-LIM-0010): another index kind's coercion depends on the shaded resolver; CIB reads index 0
  -- for a NaN, and no infinity or number beyond `int` was asked.
  | .error _, .error _ => limit "juel.indexType"

def listItem? (items : List Value) (index : Int) : Option Value :=
  if index < 0 then none else items[index.toNat]?

/-- A property of a scalar base: one of the bean properties its class has is a host property, anything else is not
found. -/
def scalarProperty (beanProperties : List String) (name : JVal) : Eval JVal := do
  -- dynamic-only(capacity CIB-LIM-0010): a Java bean property of a host class.
  if beanProperties.contains (← toText name) then limit "juel.beanProperty" else fail "juel.propertyNotFound"

/-- `base.name` or `base[name]` over a non-null base and property. -/
def property (base name : JVal) : Eval JVal := do
  match base with
  | .map entries =>
    match name with
    | .string key => (entries.find? (·.1 == key)).elim (pure .null) (fromValue ·.2)
    -- dynamic-only(interpretation CIB-LIM-0010): a non-String key's lookup depends on the host Map class.
    | .null | .bool _ | .int _ _ | .decimal _ _ | .double _ | .date _ | .list _ | .map _ => limit "juel.indexType"
  | .list items => (listItem? items (← listIndex name)).elim (pure .null) fromValue
  | .string _ => scalarProperty ["class", "empty", "blank", "bytes"] name
  -- `isNaN` and `isInfinite` are bean properties (`Introspector.decapitalize`).
  | .double _ => scalarProperty ["class", "naN", "infinite"] name
  | .date _ =>
    scalarProperty ["class", "date", "day", "hours", "minutes", "month", "seconds", "time", "timezoneOffset", "year"] name
  | .bool _ | .int _ _ | .decimal _ _ | .null => scalarProperty ["class"] name

/-! ## Methods (`AstMethod.invoke`; the closed list) -/

-- dynamic-only(capacity CIB-LIM-0010): the receiver's class has a method of that name the kernel does not model (a scalar carrier's `equals`,
-- the writing `Map.replace`), or an argument kind is outside the listed parameter's; either is the run's data.
def wrongReceiver {α : Type} : Eval α := limit "juel.methodReceiver"

/-- A listed method the receiver's class lacks: no String, List or Map carrier CIB hands JUEL (CIB-CFG-0009) declares
it, so the call throws `MethodNotFoundException` (`AstMethod.java:91-93`), an `ELException`. -/
def missingMethod {α : Type} : Eval α := fail elError

/-- A String a cut or insertion produced, unless it split a surrogate pair. -/
def whole (units : List Nat) : Eval JVal :=
  match decodeUtf16 units with
  | some chars => .ok (.string (String.ofList chars))
  -- dynamic-only(extension CIB-LIM-0010): a cut inside a surrogate pair depends on the run's data.
  | none => limit "juel.surrogateSplit"

def indexResult (found : Option Nat) : JVal :=
  integer (match found with
    | some index => index
    | none => -1)

def stringMethod (method : JuelMethod) (receiver : String) (args : List JVal) : Eval JVal := do
  let units := utf16 receiver
  let asciiCase (mapping : String → String) : Eval JVal :=
    -- dynamic-only(extension CIB-LIM-0010): Java maps a non-ASCII character by the JVM's default locale.
    if !isAscii receiver then limit "juel.nonAsciiText" else .ok (.string (mapping receiver))
  match method with
  | .length => return integer units.length
  | .isEmpty => return .bool receiver.isEmpty
  | .equals =>
    return .bool (match args.head? with
      | some (.string other) => other == receiver
      | none | some .null | some (.bool _) | some (.int _ _) | some (.decimal _ _) | some (.double _) | some (.date _)
      | some (.list _) | some (.map _) => false)
  | .contains => return .bool (firstIndex (utf16 (← textArgument args.head?)) units).isSome
  | .startsWith => return .bool ((utf16 (← textArgument args.head?)).isPrefixOf units)
  | .endsWith => return .bool ((utf16 (← textArgument args.head?)).isSuffixOf units)
  | .indexOf => return indexResult (firstIndex (utf16 (← textArgument args.head?)) units)
  | .lastIndexOf => return indexResult (lastIndex (utf16 (← textArgument args.head?)) units)
  | .concat => return .string (← joinText receiver (← textArgument args.head?))
  | .substring =>
    let begin ← intArgument args.head?
    let finish ← if args.length == 1 then pure (units.length : Int) else intArgument args[1]?
    -- `StringIndexOutOfBoundsException` (`String.substring`).
    if begin < 0 || finish > units.length || begin > finish then fail elError
    else whole ((units.drop begin.toNat).take (finish - begin).toNat)
  | .toUpperCase => asciiCase String.toUpper
  | .toLowerCase => asciiCase String.toLower
  | .trim => return .string (String.ofList (javaTrim receiver.toList))
  | .replace =>
    let target ← textArgument args.head?
    let replacement ← textArgument args[1]?
    let (targetUnits, replacementUnits) := (utf16 target, utf16 replacement)
    let found := if targetUnits.isEmpty then units.length + 1 else matchCount targetUnits units
    computedText (units.length + found * replacementUnits.length - found * targetUnits.length) fun _ =>
      if targetUnits.isEmpty then
        whole (replacementUnits ++ (units.flatMap (· :: replacementUnits)))
      else whole (replaceUnits targetUnits replacementUnits units)
  | .size | .get | .containsKey | .containsValue => missingMethod

def listMethod (method : JuelMethod) (items : List Value) (argument : JVal) : Eval JVal := do
  let found (indexes : List Nat) : Eval JVal := do
    for index in indexes do
      if ← decided (javaEquals argument (items[index]?.getD (.null .untyped))) then return integer index
    return integer (-1)
  match method with
  | .isEmpty => return .bool items.isEmpty
  | .size => return integer items.length
  | .equals => return .bool (← decided (javaEquals argument (.list items)))
  | .contains => return .bool (← decided (anyEqual (items.map (javaEquals argument))))
  | .indexOf => found (List.range items.length)
  | .lastIndexOf => found (List.range items.length).reverse
  | .get =>
    let index ← intArgument (some argument)
    -- `IndexOutOfBoundsException` (`List.get`).
    match listItem? items index with
    | some item => fromValue item
    | none => fail elError
  | .length | .startsWith | .endsWith | .substring | .toUpperCase | .toLowerCase | .trim | .concat
  | .replace | .containsKey | .containsValue => missingMethod

def mapMethod (method : JuelMethod) (entries : List (String × Value)) (argument : JVal) : Eval JVal := do
  match method with
  | .isEmpty => return .bool entries.isEmpty
  | .size => return integer entries.length
  | .equals => return .bool (← decided (javaEquals argument (.map entries)))
  | .get =>
    let key ← textArgument (some argument)
    (entries.find? (·.1 == key)).elim (pure .null) (fromValue ·.2)
  | .containsKey =>
    let key ← textArgument (some argument)
    return .bool (entries.any (·.1 == key))
  | .containsValue =>
    return .bool (← decided (anyEqual (entries.map fun (_, value) => javaEquals argument value)))
  | .length | .contains | .startsWith | .endsWith | .indexOf | .lastIndexOf | .substring
  | .toUpperCase | .toLowerCase | .trim | .concat => missingMethod
  | .replace => wrongReceiver

def applyMethod (method : JuelMethod) (receiver : JVal) (args : List JVal) : Eval JVal :=
  let first := args.head?.getD .null
  match receiver with
  | .string value => stringMethod method value args
  | .list items => listMethod method items first
  | .map entries => mapMethod method entries first
  | .null | .bool _ | .int _ _ | .decimal _ _ | .double _ | .date _ => wrongReceiver

/-- The unit a step of a `dateTime()` chain adds and its direction; none for `toDate`, which ends the chain. -/
def dateStep? : JuelDateMethod → Option (Moment.MomentUnit × Int)
  | .plusYears => some (.years, 1)
  | .plusMonths => some (.months, 1)
  | .plusWeeks => some (.weeks, 1)
  | .plusDays => some (.days, 1)
  | .plusHours => some (.hours, 1)
  | .plusMinutes => some (.minutes, 1)
  | .plusSeconds => some (.seconds, 1)
  | .plusMillis => some (.millis, 1)
  | .minusYears => some (.years, -1)
  | .minusMonths => some (.months, -1)
  | .minusWeeks => some (.weeks, -1)
  | .minusDays => some (.days, -1)
  | .minusHours => some (.hours, -1)
  | .minusMinutes => some (.minutes, -1)
  | .minusSeconds => some (.seconds, -1)
  | .minusMillis => some (.millis, -1)
  | .toDate => none

/-- How many units a step takes: an Integer of any class within `int`, as Joda's methods declare it. -/
def dateCount (count : Option JVal) : Eval Int :=
  -- dynamic-only(interpretation CIB-LIM-0211): a count that is none is the run's data, a literal's `expression.juel.dateCount`.
  let refused : Eval Int := limit "juel.dateCount"
  match count with
  | some (.int value _) => if wrap32 value == value then .ok value else refused
  | none | some .null | some (.bool _) | some (.decimal _ _) | some (.double _) | some (.date _) | some (.string _)
  | some (.list _) | some (.map _) => refused

/-- An instant the kernel counts with, within the years 1 to 9999. -/
def dateResult (epochMs : Option Int) : Eval JVal :=
  match epochMs with
  | some epochMs => .ok (.date epochMs)
  -- dynamic-only(capacity CIB-LIM-0211): the instant depends on the clock and the run's data.
  | none => limit "juel.dateRange"

/-- The instant a chain has reached, as every site that takes a Date reads it (`Value.asMoment`). -/
def instantOf? (receiver : JVal) : Option Int :=
  match (siteValue receiver).map Value.asMoment with
  | some (.ok (.instant epochMs)) => some epochMs
  | some (.ok (.text _)) | some (.ok .null) | some (.ok .other) | some (.error _) | none => none

/-- A call of a `dateTime()` chain on the instant it has reached. -/
def dateMethod (method : JuelDateMethod) (receiver : JVal) (args : List JVal) : Eval JVal :=
  match instantOf? receiver, dateStep? method with
  | none, _ => limit "expression.juel.method"
  | some _, none => .ok receiver
  | some epochMs, some (unit, direction) => do
    let count ← dateCount args.head?
    dateResult (Moment.stepMoment epochMs unit (direction * count))

def methodCall (payload : JuelCallNode) (sub : Nat → Eval JVal) : Eval JVal := do
  match payload.target with
  | .other _ => limit "expression.juel.method"
  | .listed method =>
    if !method.admits payload.args.length then limit "expression.juel.method"
    else
      let receiver ← sub payload.receiver
      if isNull receiver then fail "juel.propertyNotFound"
      else applyMethod method receiver (← payload.args.mapM sub)
  | .date method =>
    if payload.args.length != method.arguments then limit "expression.juel.method"
    else
      let receiver ← sub payload.receiver
      dateMethod method receiver (← payload.args.mapM sub)

/-! ## Nodes -/

/-- `Double.valueOf` of a floating literal. -/
def floatLiteral (lexeme : String) : Eval JVal :=
  match Double.doubleNumeral? lexeme with
  | none => malformed
  | some numeral => if numeral.digitCount > Double.decimalBound then limit "expression.juel.floatLiteral" else .ok (.double numeral.nearest)

/-- One node, given `sub`, the evaluation of an earlier node: the one dispatch over `JuelNode`, kept apart from the
recursion so that it is a single match site (guard 18). -/
def visit (context : EvalContext) (sub : Nat → Eval JVal) : JuelNode → Eval JVal
  | .text value => .ok (.string value)
  | .composite parts => do
    return .string (← parts.foldlM (init := "") fun joined part => do joinText joined (← toText (← sub part)))
  | .null => .ok .null
  | .bool value => .ok (.bool value)
  | .integer digits =>
    match integerLexeme? digits with
    | some value => .ok (long value)
    | none => malformed
  | .float lexeme => floatLiteral lexeme
  | .stringLiteral value => .ok (.string value)
  | .identifier name =>
    match context.variables.find? (·.1 == name) with
    | some (_, value) => fromValue value
    | none => fail "unknown-variable"
  | .function payload =>
    match payload.clock? with
    | some .now | some .dateTime => dateResult (if Moment.withinYears context.nowMs then some context.nowMs else none)
    | none => limit "expression.juel.function"
  | .dot base name => do
    let value ← sub base
    if isNull value then return .null else property value (.string name)
  | .bracket base name => do
    let value ← sub base
    if isNull value then return .null
    let key ← sub name
    if isNull key then return .null else property value key
  | .call payload => methodCall payload sub
  | .computedCall _ => limit "expression.juel.computedMethod"
  | .unary op operand => do unary op (← sub operand)
  | .binary payload => binary payload.op sub payload.left payload.right
  | .choice payload => do
    if ← toBool (← sub payload.condition) then sub payload.whenTrue else sub payload.whenFalse

/-- The first number of more digits than a Decimal computed here may have. -/
def decimalDigitsEnd : Nat := 10 ^ Double.decimalBound.toNat

/-- A node's value, refused where it is a Decimal of more digits or of a scale further from 0 than `Double.decimalBound`.
Every operand is a node's value, so each operation over Decimals, one a later change adds included, starts from numbers
within the bound and owes no check of its own. A text has none here: what can lengthen one asks `computedText`. -/
def boundedDecimal (value : JVal) : Eval JVal :=
  match orderClass value with
  | .bigDecimal => do
    let (coefficient, scale) ← toDecimal value
    if coefficient.natAbs < decimalDigitsEnd && scale.natAbs ≤ Double.decimalBound.toNat then .ok value
    -- dynamic-only(capacity CIB-LIM-0209): the digits and the scale depend on the run's data.
    else limit "juel.decimalRange"
  | .incomparable | .boolean _ | .date _ | .text | .long | .double => .ok value

/-- Node `position`, its value bounded once here; every child is an earlier node, so the recursion ends. -/
def node (context : EvalContext) (nodes : Array JuelNode) (position : Nat) : Eval JVal :=
  match nodes[position]? with
  | none => malformed
  | some current => do
    boundedDecimal (← visit context (fun index => if index < position then node context nodes index else malformed) current)
termination_by position

/-- Evaluate a JUEL node table against the context's variables, innermost binding first. -/
def evaluateJuel (context : EvalContext) (nodes : List JuelNode) : Evaluation :=
  if nodes.isEmpty then .unsupported "expression.juel.malformed"
  else
    match node context nodes.toArray (nodes.length - 1) with
    | .error (.failure code) => .failure code
    | .error (.unsupported code) => .unsupported code
    | .error (.request request) => .request request
    | .ok result =>
      match (if context.domainChecked then portable context.bounds else siteValue) result with
      | some value => .value value
      -- dynamic-only(capacity CIB-LIM-0010): whether a result is portable depends on the run's data.
      | none => .unsupported "juel.resultOutsideDomain"

end Kernel.Feature.Data.Juel
