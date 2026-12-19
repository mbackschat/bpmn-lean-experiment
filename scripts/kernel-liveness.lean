import Lean

/-!
Guard 19 of the [kernel architecture](../docs/kernel/ARCHITECTURE-SPEC.md#guardrails-against-degradation), field
liveness, read from the built environment because which declaration reads which field is only visible after
elaboration: every field of a structure in `Kernel.IL.Types` is read by an executable non-codec declaration, a refusal
of `Kernel.Admission` included, or carries the guardrails' exception mark (`exceptionMark`).

- A written declaration reads, an instance, a private declaration and a `where` helper included, together with the
  internal auxiliaries compiled from it (`domainNodes._f`, a `partial def`'s `_unsafe_rec`).
- A generated declaration (a derived instance and its functions, a recursor, a projection, a matcher) reads only for a
  written reader that uses it, directly or through other generated ones. On its own a derived `Repr` touches every
  field (2026-11-30: counting it hid 24 unread fields), while `==` on a type deriving `DecidableEq` reads every field
  for the declaration that compares.
- A match reads a field or a constructor argument of an IL type only where the alternative uses the binder its pattern
  gives it, or destructures it further: `let ⟨a, b, _⟩ := s` reads two fields, not three. Every constructor argument
  of an IL inductive type is held to the same rule as a structure field. A recursor applied other than through a match
  or `casesOn` (`rec`, `recOn`) reads every field.
- `Kernel.Laws`, `Kernel.Proofs` and the codecs are not executable readers: a law or a codec reading a field does not
  make it live.
- Every obligation of a contract record is consumed: a `Prop` structure of `Kernel.Laws` or `Kernel.Proofs` whose name
  marks it a contract, as [the hub census](hub-census.ts) names the records whose fields each hook or mutator fills
  (`contractName`), and that a declaration takes as a premise, has each field projected by a declaration other than its
  own generated ones, or is matched as a whole. A contract-named record no declaration takes as a premise is a
  statement, its fields claims (`Laws.Population.RecordPlaced`). A fill builds the record and consumes nothing, nor does
  a fill that copies another's fields (`{ contract with … }`) or applies another's field to its own arguments in the
  same field (`ListenersOps.housed` and `JoinOps.placed`, carried that way until 2026-12-19), so a field whose last
  consumer moved away costs every fill a proof no statement uses, and the compositions' unapplied-theorem scan, which
  reads only the admission cone, sees the law the fill applies as used (2026-12-19: `HookContract.writtenHung`, whose one reader went to
  `evaluateBegun`, and `HookContract.startsFired`, whose two went when a root start stopped needing a begin's origin).

Usage, after `./scripts/lake.sh build Kernel kernelRun`: `./scripts/lake.sh run scripts/kernel-liveness.lean`. Prints
one line per finding and exits 1 when it prints any. `--self-test` elaborates the fixture below with violations seeded
(guard 23) and exits 0 only when each is reported, no live, marked or consumed field is, and a scan of an environment
with no kernel or no contract record fails.
-/

open Lean Meta

namespace KernelLiveness

/-- The source ranges elaboration recorded for `declaration`, at either level a `module` exports them. -/
def rangesOf (env : Environment) (declaration : Name) : Option DeclarationRanges :=
  declRangeExt.find? (level := .exported) env declaration <|> declRangeExt.find? (level := .server) env declaration

/-- Whether elaboration generated `declaration` rather than reading it from written source: it recorded no range for
it, or none of its own. A deriving handler elaborates its instance and functions with one reference, the class name in
the `deriving` clause (`Lean.Elab.Deriving.Util.mkInstanceCmds` on v4.34.1), so their range is that token and equals
their selection range; a projection's is its field's name, and a recursor's or `noConfusion`'s is its type's. A written
declaration's range runs from its keyword through its body, past its name, and is no other declaration's, so no written
declaration qualifies. A module without recorded ranges makes every declaration generated, which the scan reports. -/
def isGenerated (env : Environment) (declaration : Name) : Bool :=
  match rangesOf env declaration with
  | none => true
  | some ranges => ranges.range == ranges.selectionRange || (rangesOf env declaration.getPrefix).any fun owner =>
      owner.range == ranges.range && owner.selectionRange == ranges.selectionRange

/-- Whether `declaration` is compiler-internal; a private declaration's internal `_private` prefix does not count. -/
def isInternalName (declaration : Name) : Bool := (privateToUserName declaration).isInternal

/-- The declaration whose body an internal auxiliary holds (`domainNodes._f` of a structural recursion over a nested
type, `_unary` of a well-founded one): the name less its internal components. -/
partial def sourceOf (declaration : Name) : Name :=
  match declaration with
  | .str parent _ | .num parent _ => if isInternalName declaration then sourceOf parent else declaration
  | .anonymous => declaration

/-- The guardrails' only exception mark: `guard-exception(19): <reason>` on the line naming a field or the line above,
with a reason of at least ten characters, as `isJustified` in `scripts/kernel-guard-scan.ts` reads the TypeScript
half's; on the line naming a structure or the line above, it covers every field. It is for a field whose holder
admission refuses whole, which no read of the field can show, and for one only evidence carries. -/
def exceptionMark : String := "guard-exception(19):"

/-- Whether line `line` (from 1) of `lines`, or the line above, carries the exception mark with its reason. -/
def marked (lines : Array String) (line : Nat) : Bool :=
  [line, line - 1].any fun number => number > 0 &&
    match (lines[number - 1]?.getD "").splitOn exceptionMark with
    | _ :: reason :: _ => (reason.toList.dropWhile Char.isWhitespace).length ≥ 10
    | _ => false

/-- What one declaration reads: the fields it projects or binds and uses, the constructor arguments of IL inductive
types it binds and uses, the structures whose recursor it applies, and the constants it uses, through which it reaches
generated declarations. -/
structure Reads where
  fields : Array (Name × Name) := #[]
  arguments : Array (Name × Nat) := #[]
  matched : NameSet := {}
  uses : NameSet := {}

/-- One alternative of a matcher: how many binders it takes, the binders that stand for a constructor argument of an IL
type in its patterns, as `(binder, constructor, argument)`, and the IL constructor arguments a nested pattern or a
literal destructures, which it reads whatever its body does. -/
structure AltShape where
  arity : Nat
  binders : Array (Nat × Name × Nat) := #[]
  destructured : Array (Name × Nat) := #[]

/-- The binders and destructured arguments of one pattern, `il` telling an IL type's constructor. -/
partial def patternShape (env : Environment) (il : Name → Bool) (binders : Array Expr) (pattern : Expr)
    (shape : AltShape) : AltShape := Id.run do
  let pattern := pattern.consumeMData
  let .const head _ := pattern.getAppFn | return shape
  let some (.ctorInfo constructor) := env.find? head | return shape
  let mut shape := shape
  for (field, index) in (pattern.getAppArgs.extract constructor.numParams pattern.getAppNumArgs).toList.zipIdx do
    if il constructor.induct then
      match binders.idxOf? field.consumeMData with
      | some binder => shape := { shape with binders := shape.binders.push (binder, head, index) }
      | none => shape := { shape with destructured := shape.destructured.push (head, index) }
    shape := patternShape env il binders field shape
  return shape

/-- The alternatives of `matcher`, read off its type. -/
def matcherShape (il : Name → Bool) (matcher : Name) (info : Match.MatcherInfo) : MetaM (Array AltShape) := do
  let env ← getEnv
  forallTelescope (← getConstInfo matcher).type fun xs _ => do
    let alternatives := xs.extract (info.numParams + 1 + info.numDiscrs) (info.numParams + 1 + info.numDiscrs + info.numAlts)
    alternatives.mapM fun alternative => do
      forallTelescope (← inferType alternative) fun binders conclusion =>
        pure <| conclusion.getAppArgs.foldl (fun shape pattern => patternShape env il binders pattern shape)
          { arity := binders.size }

/-- The binders `arity` lambdas of `alternative` bind that its body uses, by index from the outermost; a binder past the
lambdas an eta-reduced alternative spells counts as used. -/
def usedBinders (alternative : Expr) (arity : Nat) : Array Bool := Id.run do
  let mut body := alternative
  let mut bound := 0
  while bound < arity do
    match body.consumeMData with
    | .lam _ _ inner _ => body := inner; bound := bound + 1
    | _ => break
  return (List.range arity).toArray.map fun binder => binder ≥ bound || body.hasLooseBVar (bound - 1 - binder)

/-- Whether an alternative's body answers with a stable code, a string literal, as an admission refusal does. -/
def answersCode (alternative : Expr) : Bool := (alternative.find? fun e => e matches .lit (.strVal _)).isSome

/-- What a match or `casesOn` application `expr` reads of IL fields and constructor arguments. In an admission module
(`refuses`) an alternative that answers with a code refuses its constructor, every argument its pattern binds included. -/
def matchReads (env : Environment) (il : Name → Bool) (shapes : Std.HashMap Name (Array AltShape)) (refuses : Bool)
    (expr : Expr) (reads : Reads) : Reads := Id.run do
  let function := expr.getAppFn
  let arguments := expr.getAppArgs
  let mut reads := reads
  let record (reads : Reads) (constructor : Name) (index : Nat) : Reads :=
    match env.find? constructor with
    | some (.ctorInfo info) =>
      if isStructure env info.induct then
        match (getStructureFields env info.induct)[index]? with
        | some field => { reads with fields := reads.fields.push (info.induct, field) }
        | none => reads
      else { reads with arguments := reads.arguments.push (constructor, index) }
    | _ => reads
  let .const name _ := function | return reads
  if let some info := Match.Extension.getMatcherInfo? env name then
    let some alternatives := shapes.get? name | return reads
    let start := info.numParams + 1 + info.numDiscrs
    if arguments.size < start + alternatives.size then return reads
    for (shape, index) in alternatives.toList.zipIdx do
      let alternative := arguments[start + index]!
      let used := usedBinders alternative shape.arity
      let refused := refuses && answersCode alternative
      for (binder, constructor, argument) in shape.binders do
        if refused || used[binder]?.getD true then reads := record reads constructor argument
      for (constructor, argument) in shape.destructured do reads := record reads constructor argument
  else if let .str type "casesOn" := name then
    if let some (.inductInfo induct) := env.find? type then
      if il type then
        let start := induct.numParams + 1 + induct.numIndices + 1
        for (constructor, index) in induct.ctors.zipIdx do
          let some (.ctorInfo info) := env.find? constructor | continue
          let some minor := arguments[start + index]? | continue
          let refused := refuses && answersCode minor
          for (used, argument) in (usedBinders minor info.numFields).toList.zipIdx do
            if refused || used then reads := record reads constructor argument
  return reads

partial def readsOf (env : Environment) (root : Expr) (il : Name → Bool := fun _ => false)
    (shapes : Std.HashMap Name (Array AltShape) := {}) (refuses : Bool := false) : Reads := Id.run do
  let mut reads : Reads := {}
  let mut visited : Std.HashSet Expr := {}
  let mut stack := [root]
  while !stack.isEmpty do
    let expr := stack.head!
    stack := stack.tail!
    if visited.contains expr then continue
    visited := visited.insert expr
    match expr with
    | .const name _ =>
      reads := { reads with uses := reads.uses.insert name }
      if let some projection := env.getProjectionFnInfo? name then
        reads := { reads with fields := reads.fields.push (projection.ctorName.getPrefix, name.componentsRev.head!) }
      if let .str type suffix := name then
        if ["rec", "recOn"].contains suffix && isStructure env type then
          reads := { reads with matched := reads.matched.insert type }
    | .proj owner index body =>
      -- A projection may name any one-constructor inductive, which is no structure to `getStructureFields`.
      if let some field := (getStructureInfo? env owner).bind (·.fieldNames[index]?) then
        reads := { reads with fields := reads.fields.push (owner, field) }
      stack := body :: stack
    | .app function argument =>
      reads := matchReads env il shapes refuses expr reads
      stack := function :: argument :: stack
    | .lam _ type body _ | .forallE _ type body _ => stack := type :: body :: stack
    | .letE _ type value body _ => stack := type :: value :: body :: stack
    | .mdata _ body => stack := body :: stack
    | _ => pure ()
  return reads

structure Config where
  /-- The module a declaration belongs to; the fixture maps by namespace, a real scan by the module table. -/
  moduleOf : Name → Option Name
  /-- The source lines of an IL type module, where the exception marks are read. -/
  sources : Name → Array String

/-- Every finding: an unread, unmarked IL field, or an input that empties the scan. -/
def scan (config : Config) : MetaM (Array String) := do
  let env ← getEnv
  let executable (module : Name) : Bool := (`Kernel).isPrefixOf module && !(`Kernel.Laws).isPrefixOf module &&
    !(`Kernel.Proofs).isPrefixOf module && !(`Kernel.IL.Codec).isPrefixOf module
  let mut readsAt : Std.HashMap Name Reads := {}
  let mut auxiliaries : Std.HashMap Name (Array Name) := {}
  let mut written : Array Name := #[]
  let mut structures : Array Name := #[]
  let mut inductives : Array Name := #[]
  let mut readers : Array (Name × Expr × Bool) := #[]
  for (declaration, info) in env.constants.toList do
    let some module := config.moduleOf declaration | continue
    if (`Kernel.IL.Types).isPrefixOf module && (info matches .inductInfo _) then
      if isStructure env declaration then structures := structures.push declaration
      else inductives := inductives.push declaration
    unless executable module && (info matches .defnInfo _ || info matches .opaqueInfo _) do continue
    -- A matcher's own body applies every alternative to every binder; what a match reads is read at its use.
    if (Match.Extension.getMatcherInfo? env declaration).isSome then continue
    let some value := info.value? (allowOpaque := true) | continue
    readers := readers.push (declaration, value, (`Kernel.Admission).isPrefixOf module)
  let ilTypes : NameSet := (structures ++ inductives).foldl NameSet.insert {}
  let il (type : Name) : Bool := ilTypes.contains type
  let mut shapes : Std.HashMap Name (Array AltShape) := {}
  for (_, value, _) in readers do
    for used in value.getUsedConstants do
      if shapes.contains used then continue
      if let some info := Match.Extension.getMatcherInfo? env used then
        shapes := shapes.insert used (← matcherShape il used info)
  for (declaration, value, refuses) in readers do
    readsAt := readsAt.insert declaration (readsOf env value il shapes refuses)
    let source := sourceOf declaration
    if source != declaration then
      auxiliaries := auxiliaries.insert source ((auxiliaries.getD source #[]).push declaration)
    else if !isGenerated env declaration then written := written.push declaration
  let mut findings : Array String := #[]
  if structures.isEmpty then
    findings := findings.push "G19: read no structure in Kernel.IL.Types, so the scan read nothing"
  if written.isEmpty then findings := findings.push "G19: found no written declaration, so the scan read nothing"
  -- Each written reader with its auxiliaries, and every generated declaration it reaches with theirs.
  let mut readFields : Std.HashSet (Name × Name) := {}
  let mut readArguments : Std.HashSet (Name × Nat) := {}
  let mut matched : NameSet := {}
  let mut visited : NameSet := {}
  let mut pending := written.toList
  while !pending.isEmpty do
    let next := pending.head!
    pending := pending.tail!
    if visited.contains next then continue
    visited := visited.insert next
    let some reads := readsAt.get? next | continue
    readFields := reads.fields.foldl (·.insert ·) readFields
    readArguments := reads.arguments.foldl (·.insert ·) readArguments
    matched := reads.matched.foldl NameSet.insert matched
    pending := (auxiliaries.getD next #[]).toList ++ pending
    for used in reads.uses do
      if readsAt.contains used && isGenerated env (sourceOf used) then pending := used :: pending
  for owner in structures do
    if matched.contains owner then continue
    let lines := (config.moduleOf owner).map config.sources |>.getD #[]
    for field in getStructureFields env owner do
      let justified := [owner ++ field, owner].any fun declared =>
        (rangesOf env declared).any fun ranges => marked lines ranges.selectionRange.pos.line
      unless readFields.contains (owner, field) || justified do
        findings := findings.push
          (s!"G19 {owner}.{field}: read by no non-codec declaration, refused by no admission and marked by no " ++
            exceptionMark)
  if inductives.isEmpty then
    findings := findings.push "G19: read no inductive type in Kernel.IL.Types, so the constructor scan read nothing"
  for type in inductives do
    let lines := (config.moduleOf type).map config.sources |>.getD #[]
    let some (.inductInfo induct) := env.find? type | continue
    for constructor in induct.ctors do
      let some (.ctorInfo info) := env.find? constructor | continue
      let names ← forallTelescope info.type fun xs _ => xs.extract info.numParams xs.size |>.mapM fun x => x.fvarId!.getUserName
      for (argument, name) in (List.range info.numFields).zip names.toList do
        let justified := [constructor, type].any fun declared =>
          (rangesOf env declared).any fun ranges => marked lines ranges.selectionRange.pos.line
        unless readArguments.contains (constructor, argument) || justified do
          findings := findings.push
            (s!"G19 {constructor} argument {argument} ({name}): read by no non-codec declaration, refused by no " ++
              s!"admission and marked by no {exceptionMark}")
  return findings

/-- The last name components that mark a record a contract, `contractName` of [the hub census](hub-census.ts). -/
def contractSuffixes : List String := ["Ops", "Hooks", "Contract", "Phases", "Alongside", "Keeps", "Facts", "Sound", "Placed"]

def isContractName : Name → Bool
  | .str _ last => contractSuffixes.any fun suffix => last.endsWith suffix
  | _ => false

/-- Whether `declaration` is one `record` owns: its projection, recursor or another declaration elaboration generated
under its name. A written theorem in the record's namespace is no part of it. -/
def ownedBy (env : Environment) (records : NameSet) (declaration : Name) : Bool :=
  isGenerated env declaration && (env.isProjectionFn declaration || underRecord declaration.getPrefix)
where
  underRecord : Name → Bool
    | .anonymous => false
    | name@(.str parent _) | name@(.num parent _) => records.contains name || underRecord parent

/-- The records among `candidates` that `type` takes as a premise: a binder whose type concludes in one. -/
partial def premisesOf (candidates : NameSet) (type : Expr) : NameSet := Id.run do
  let mut found : NameSet := {}
  let mut stack := [type]
  while !stack.isEmpty do
    let expr := stack.head!
    stack := stack.tail!
    match expr with
    | .forallE _ binder body _ | .lam _ binder body _ =>
      if let .const name _ := (conclusion binder).getAppFn then
        if candidates.contains name then found := found.insert name
      stack := binder :: body :: stack
    | .app function argument => stack := function :: argument :: stack
    | .mdata _ body => stack := body :: stack
    | _ => pure ()
  return found
where
  conclusion : Expr → Expr
    | .forallE _ _ body _ => conclusion body
    | .mdata _ body => conclusion body
    | other => other

/-- What `root` consumes of the records among `candidates`: the fields it projects and the records it matches whole. A
field its record's constructor receives as the same field of another instance, as `{ contract with … }` copies every
field it does not set, or as a lambda applying that field to its own arguments (`housed := fun s o h =>
(ops.listeners p).housed s o h.1`, which carried `ListenersOps.housed` along a strengthened invariant on 2026-12-19), is a
copy from fill to fill, not a consumption, so only the copied instance and the arguments are read on. -/
def consumedOf (env : Environment) (candidates : NameSet) (root : Expr) : Reads := Id.run do
  let rec bodyOf : Expr → Expr
    | .lam _ _ body _ => bodyOf body
    | .mdata _ body => bodyOf body
    | other => other
  let copied (record field : Name) (argument : Expr) : Option (List Expr) :=
    let body := bodyOf argument
    match body.getAppFn.consumeMData with
    | .proj owner index held =>
      if owner == record && (getStructureInfo? env record).bind (·.fieldNames[index]?) == some field then
        some (held :: body.getAppArgs.toList)
      else none
    | .const name _ =>
      if name == record ++ field && body.getAppNumArgs > 0 then some body.getAppArgs.toList else none
    | _ => none
  let mut reads : Reads := {}
  let mut visited : Std.HashSet Expr := {}
  let mut stack := [root]
  while !stack.isEmpty do
    let expr := stack.head!
    stack := stack.tail!
    if visited.contains expr then continue
    visited := visited.insert expr
    match expr with
    | .app _ _ =>
      let arguments := expr.getAppArgs
      let built? : Option (Name × Nat) := match env.find? (expr.getAppFn.constName?.getD .anonymous) with
        | some (.ctorInfo ctor) => if candidates.contains ctor.induct then some (ctor.induct, ctor.numParams) else none
        | _ => none
      stack := expr.getAppFn :: stack
      match built? with
      | some (record, parameters) =>
        let fields := getStructureFields env record
        for h : position in [0:arguments.size] do
          let argument := arguments[position]
          let copy := if position < parameters then none
            else (fields[position - parameters]?).bind fun field => copied record field argument
          stack := copy.getD [argument] ++ stack
      | none => stack := arguments.toList ++ stack
    | .const name _ =>
      if let some projection := env.getProjectionFnInfo? name then
        reads := { reads with fields := reads.fields.push (projection.ctorName.getPrefix, name.componentsRev.head!) }
      if let .str type suffix := name then
        if ["casesOn", "rec", "recOn"].contains suffix && isStructure env type then
          reads := { reads with matched := reads.matched.insert type }
    | .proj owner index body =>
      if let some field := (getStructureInfo? env owner).bind (·.fieldNames[index]?) then
        reads := { reads with fields := reads.fields.push (owner, field) }
      stack := body :: stack
    | .lam _ type body _ | .forallE _ type body _ => stack := type :: body :: stack
    | .letE _ type value body _ => stack := type :: value :: body :: stack
    | .mdata _ body => stack := body :: stack
    | _ => pure ()
  return reads

/-- Every unconsumed obligation of a contract record a declaration takes as a premise, or an input that empties the
scan. A contract-named record no declaration takes as a premise is a statement, whose fields are its claims. -/
def obligationScan (config : Config) : MetaM (Array String) := do
  let env ← getEnv
  let proofs (module : Name) : Bool := (`Kernel.Laws).isPrefixOf module || (`Kernel.Proofs).isPrefixOf module
  let mut candidates : NameSet := {}
  for (declaration, info) in env.constants.toList do
    let some module := config.moduleOf declaration | continue
    let .inductInfo induct := info | continue
    if proofs module && isStructure env declaration && isContractName declaration &&
        (← forallTelescope induct.type fun _ body => pure body.isProp) then
      candidates := candidates.insert declaration
  let mut premises : NameSet := {}
  let mut projected : Std.HashSet (Name × Name) := {}
  let mut matched : NameSet := {}
  for (declaration, info) in env.constants.toList do
    let some module := config.moduleOf declaration | continue
    unless (`Kernel).isPrefixOf module && !ownedBy env candidates declaration do continue
    premises := (premisesOf candidates info.type).toList.foldl NameSet.insert premises
    for expr in [some info.type, info.value? (allowOpaque := true)].filterMap id do
      let reads := consumedOf env candidates expr
      projected := reads.fields.foldl (·.insert ·) projected
      matched := reads.matched.foldl NameSet.insert matched
  let mut findings : Array String := #[]
  if premises.isEmpty then
    findings := findings.push
      "G19: read no contract record a declaration takes as a premise, so the obligation scan read nothing"
  for record in premises.toList.mergeSort (·.toString ≤ ·.toString) do
    if matched.contains record then continue
    for field in getStructureFields env record do
      unless projected.contains (record, field) do
        findings := findings.push
          s!"G19 {record}.{field}: an obligation no declaration consumes, which every fill proves for nothing"
  return findings

def run (env : Environment) (config : Config) : IO (Array String) :=
  Prod.fst <$> ((return (← scan config) ++ (← obligationScan config)) : MetaM _).run'.toIO
    { fileName := "kernel-liveness", fileMap := default } { env }

/-- A self-contained kernel that seeds each unread field once beside the readers and marks that keep a field live. -/
def fixture : String := "
namespace Kernel
structure Used where
  read : Nat
  unread : Nat
namespace Admission
def consume (used : Used) : Nat := used.read
end Admission
namespace IL.Codec
def codecOnly (used : Used) : Nat := used.unread
end IL.Codec
namespace Laws.State
def lawRead (used : Used) : Nat := used.unread
end Laws.State
structure ShownOnly where
  shown : Nat
  deriving Repr
structure ComparedOnly where
  compared : Nat
  deriving DecidableEq
structure HashedOnly where
  hashed : Nat
  deriving Hashable
structure DefaultedOnly where
  defaulted : Nat
  deriving Inhabited
structure EncodedOnly where
  encoded : Nat
structure OrderedOnly where
  ordered : Nat
  deriving BEq, Ord
deriving instance Lean.ToJson, Lean.FromJson for EncodedOnly
structure WrittenShown where
  shown : Nat
instance : Repr WrittenShown where
  reprPrec value _ := repr value.shown
structure WrittenHashed where
  hashed : Nat
instance : Hashable WrittenHashed := ⟨digest⟩ where
  digest (value : WrittenHashed) : UInt64 := hash value.hashed
structure InnerCompared where
  deep : Nat
  deriving DecidableEq
structure ComparedUsed where
  key : Nat
  inner : InnerCompared
  deriving DecidableEq
structure Limits where
  depth : Nat
inductive Tree where
  | leaf
  | node (children : List Tree)
structure PrivatelyRead where
  field : Nat
structure Matched where
  left : Nat
  right : Nat
structure Split where
  first : Nat
  second : Nat
inductive Shape where
  | circle (radius : Nat)
  | square (side : Nat)
  | rect (width height : Nat)
  | oval (axis : Nat)
  | hexagon (side : Nat) -- guard-exception(19): refused whole by a seeded admission code
namespace Admission
def shapeRefusal (shape : Shape) : Option String := match shape with
  | .oval _ => some \"shape.oval\"
  | .circle _ | .square _ | .rect _ _ | .hexagon _ => none
end Admission
structure Refused where
  -- guard-exception(19): refused whole by a seeded admission code
  carried : Nat
  -- guard-exception(19): short
  bare : Nat
-- guard-exception(19): every holder is refused by a seeded admission code
structure RefusedWhole where
  first : Nat
  second : Nat
namespace Step
def sameUsed (left right : ComparedUsed) : Bool := left == right
mutual
def treeFits (limits : Limits) (level : Nat) : Tree → Bool
  | .leaf => true
  | .node children => level < limits.depth && forestFits limits (level + 1) children
def forestFits (limits : Limits) (level : Nat) : List Tree → Bool
  | [] => true
  | tree :: rest => treeFits limits level tree && forestFits limits level rest
end
private def privateRead (value : PrivatelyRead) : Nat := value.field
def sum (value : Matched) : Nat := match value with
  | ⟨left, _⟩ => left
def splitFirst (value : Split) : Nat := let ⟨first, _⟩ := value; first
def area (shape : Shape) : Nat := match shape with
  | .circle _ => 3
  | .square side => side * side
  | .rect width height => width * height
  | .oval _ | .hexagon _ => 0
end Step
namespace Laws.Step
structure DemoHooks : Prop where
  consumed : True
  unconsumed : True
structure SplitOps : Prop where
  first : True
  second : True
structure Statement : Prop where
  idle : True
theorem fill : DemoHooks := ⟨trivial, trivial⟩
theorem consume (hooks : DemoHooks) : True := hooks.consumed
theorem split (ops : SplitOps) : True := match ops with
  | ⟨first, _⟩ => first
theorem stated : Statement := ⟨trivial⟩
theorem DemoHooks.again (hooks : DemoHooks) : True := hooks.consumed
theorem refill (hooks : DemoHooks) : DemoHooks := { hooks with consumed := trivial }
structure ClaimPlaced : Prop where
  claimed : True
theorem claim : ClaimPlaced := ⟨trivial⟩
structure CarriedOps : Prop where
  carried : ∀ n : Nat, True ∧ True → n = n
  used : True
theorem carriedFill : CarriedOps := ⟨fun _ _ => rfl, trivial⟩
theorem carryOn (ops : CarriedOps) : CarriedOps := { used := ops.used, carried := fun n held => ops.carried n ⟨held.1, trivial⟩ }
theorem carryOnDirect (ops : CarriedOps) : CarriedOps := { used := ops.used, carried := ops.carried }
theorem carriedUse (ops : CarriedOps) : True := ops.used
end Laws.Step
end Kernel
"

/-- Which fixture namespace is a module: the longest prefix among the stand-in modules, the IL's types by default. -/
def fixtureModuleOf (declaration : Name) : Option Name :=
  let declaration := privateToUserName declaration
  let modules := [`Kernel.Admission, `Kernel.IL.Codec, `Kernel.Laws.State, `Kernel.Laws.Step, `Kernel.Step]
  match modules.filter (·.isPrefixOf declaration) with
  | [] => if (`Kernel).isPrefixOf declaration then some `Kernel.IL.Types else none
  | head :: tail => some (tail.foldl (fun best module => if best.isPrefixOf module then module else best) head)

/-- The seeded unread fields: one a codec and a law read, each one only a derived instance reads (each deriving
handler the kernel uses, and `BEq` and `Ord`), and one whose mark gives no reason. -/
def expected : List String := [
  "Kernel.Used.unread", "Kernel.ShownOnly.shown", "Kernel.ComparedOnly.compared", "Kernel.HashedOnly.hashed",
  "Kernel.DefaultedOnly.defaulted", "Kernel.EncodedOnly.encoded", "Kernel.OrderedOnly.ordered", "Kernel.Refused.bare",
  "Kernel.Matched.right", "Kernel.Split.second", "Kernel.Shape.circle argument 0 (radius)"]

/-- The seeded unconsumed obligations: a contract record's field only its fill proves, and another fill copies, whole
or through a lambda applying the copied field to its own arguments. -/
def expectedObligations : List String := ["Kernel.Laws.Step.DemoHooks.unconsumed", "Kernel.Laws.Step.CarriedOps.carried"]

/-- The consumed or unscanned obligations: one a theorem projects, also from the record's namespace, the fields of a
record a proof matches as a whole, a field of a record whose name marks no contract, and one of a contract-named record
no declaration takes as a premise. -/
def consumed : List String := [
  "Kernel.Laws.Step.DemoHooks.consumed", "Kernel.Laws.Step.SplitOps.first", "Kernel.Laws.Step.SplitOps.second",
  "Kernel.Laws.Step.Statement.idle", "Kernel.Laws.Step.ClaimPlaced.claimed", "Kernel.Laws.Step.CarriedOps.used"]

/-- The live or marked fields: read by admission, by a written instance inline or through its `where` helper, through
a derived instance a written reader reaches directly (`==` on `ComparedUsed`) or through another (`InnerCompared`), in
the internal auxiliary of a recursion over a nested type, by a private declaration and by a match; marked at the
field or at its structure. -/
def live : List String := [
  "Kernel.Used.read", "Kernel.WrittenShown.shown", "Kernel.WrittenHashed.hashed", "Kernel.ComparedUsed.key",
  "Kernel.InnerCompared.deep", "Kernel.Limits.depth", "Kernel.PrivatelyRead.field", "Kernel.Matched.left",
  "Kernel.Split.first", "Kernel.Shape.square argument 0 (side)", "Kernel.Shape.rect argument 0 (width)",
  "Kernel.Shape.rect argument 1 (height)", "Kernel.Tree.node argument 0 (children)", "Kernel.Shape.oval argument 0 (axis)",
  "Kernel.Shape.hexagon argument 0 (side)",
  "Kernel.Refused.carried", "Kernel.RefusedWhole.first", "Kernel.RefusedWhole.second"]

def selfTest : IO UInt32 := do
  -- `Lean.Data.Json.FromToJson` declares the classes of the JSON deriving handlers the fixture seeds.
  let base ← importModules #[{ module := `Init }, { module := `Lean.Data.Json.FromToJson }] {} (loadExts := true)
  let (env, messages) ← Elab.process fixture base {} (some "kernel-liveness-fixture")
  if messages.hasErrors then
    for message in messages.toList do IO.eprintln (← message.toString)
    IO.eprintln "the self-test fixture did not elaborate"
    return 1
  let lines := (fixture.splitOn "\n").toArray
  let findings ← run env { moduleOf := fixtureModuleOf, sources := fun _ => lines }
  let joined := "\n".intercalate findings.toList
  let mut failed := false
  for field in expected do
    unless (joined.splitOn s!"G19 {field}: read by no").length > 1 do
      IO.eprintln s!"self-test: the seeded unread field was not reported: {field}"
      failed := true
  for field in live do
    if (joined.splitOn s!"G19 {field}:").length > 1 then
      IO.eprintln s!"self-test: {field}, which is read or marked, was reported"
      failed := true
  for field in expectedObligations do
    unless (joined.splitOn s!"G19 {field}: an obligation no declaration consumes").length > 1 do
      IO.eprintln s!"self-test: the seeded unconsumed obligation was not reported: {field}"
      failed := true
  for field in consumed do
    if (joined.splitOn s!"G19 {field}:").length > 1 then
      IO.eprintln s!"self-test: {field}, which is consumed or no contract's, was reported"
      failed := true
  let empty ← run base { moduleOf := fixtureModuleOf, sources := fun _ => #[] }
  unless empty.any (fun line => (line.splitOn "so the scan read nothing").length > 1) do
    IO.eprintln "self-test: a scan of an environment with no kernel did not fail"
    failed := true
  unless empty.any (fun line => (line.splitOn "so the obligation scan read nothing").length > 1) do
    IO.eprintln "self-test: an obligation scan of an environment with no contract record did not fail"
    failed := true
  if failed then
    IO.eprintln joined
    return 1
  IO.println "kernel-liveness self-test: every seeded field and obligation was reported and the empty input failed"
  return 0

end KernelLiveness

open KernelLiveness in
unsafe def main (arguments : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  if arguments.contains "--self-test" then return ← selfTest
  let env ← importModules #[{ module := `Kernel, importAll := true }, { module := `Kernel.Run, importAll := true }]
    {} (loadExts := true)
  let moduleOf (declaration : Name) : Option Name :=
    (env.getModuleIdxFor? declaration).bind fun idx => env.header.moduleNames[idx.toNat]?
  let mut sources : Std.HashMap Name (Array String) := {}
  for module in env.header.moduleNames do
    if (`Kernel.IL.Types).isPrefixOf module then
      let path := (System.FilePath.mk ("/".intercalate (module.components.map (·.toString)))).addExtension "lean"
      sources := sources.insert module ((← IO.FS.readFile path).splitOn "\n").toArray
  let lines := (← run env { moduleOf, sources := (sources.getD · #[]) }).qsort (· < ·)
  for line in lines do IO.println line
  return if lines.isEmpty then 0 else 1
