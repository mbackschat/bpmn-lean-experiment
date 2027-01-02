module

public import Kernel.IL.Double
public import Kernel.IL.Reads
public import Kernel.IL.Types
public import Kernel.IL.Values

/-! # Admission of data: expressions, mappings, conditions, element origins and the shared envelope. A refusal
carries a stable code.

Under `Evaluator.simpleBoolean` every expression the kernel reads is Simple Boolean, a literal or a variable read
([decision](../../docs/SIMPLE-BOOLEAN-EXPRESSION-DECISION.md)); under `Evaluator.juel` a condition or a CIB mapping may
also be a JUEL node table at the Core level
([expression semantics](../../docs/kernel/semantics/EXPRESSION-SEMANTICS-SPEC.md#admission-at-core)).
-/

public section

namespace Kernel.Admission.Data

/-- Which Scope items a Data Association at a site may name. `declared`: every item a Scope of the program declares
(`scopedItems`); `sources` and `targets`: those a source may read and a target may write there, the items of the Scopes
enclosing it, which BPMN 2.0.2 §10.4.1 makes visible to their contents alone; `framed`: those whose declaring
occurrence encloses the site wherever it runs, all but the items of a Scope enclosing a compensation handler, which may
run after that occurrence ended. -/
structure ItemAccess where
  declared : List String := []
  sources : List String := []
  targets : List String := []
  framed : List String := []

/-- What an expression's site lets it read. `counters`: the Multi-Instance counter names are variables there, inside an
instance under `MultiInstanceCounters.cibLocals` (CIB-INT-0018); `hidden`: instance names the site may not read, which
`Kernel.Admission.MultiInstance.ownInputNames` lists for a Multi-Instance Activity's own input mappings; `items`: the
Scope items its Data Associations may name; `typing`: the ItemAwareElements of the site's process
(`Program.declarations`), and `outputs`: the Data Outputs its element's record carries, which only a Data Association
source names, by its name as the mappings read it. -/
structure Site where
  counters : Bool := false
  /-- A Multi-Instance cardinality, whose empty text CIB refuses at deployment whatever its language
  (`BpmnParse.java:1826-1829`); the reader reads only an empty JUEL text as an empty text node. -/
  cardinality : Bool := false
  /-- A due date, a follow-up date, a Timer's value or the source of a mapping, which writes a variable, where `now()` and
  `dateTime()` are read (CIB-EXT-0078). -/
  dates : Bool := false
  hidden : List String := []
  /-- Names only the instances of a looping Activity hold, at that Activity's outgoing conditions, which its body evaluates
  (`Kernel.Admission.MultiInstance.instanceNames`). -/
  instances : List String := []
  items : ItemAccess := {}
  typing : List ItemDecl := []
  outputs : List ItemDecl := []

/-- Every item a Sub-Process, Transaction or Event Sub-Process of `program` declares, which exists per Scope occurrence
(BPMN 2.0.2 §10.4.1). -/
def scopedItems (program : Program) : List String :=
  program.elements.flatMap fun element => ((element.scope?).map (·.2.items)).getD []

/-- The name an expression reads when it is a plain variable read. -/
def variableName : Expression → List String
  | .variable name => [name]
  | .juel _ => []
  | .simpleBoolean _ => []
  | .literal _ => []
  | .foreign _ _ => []
  | .unread _ => []
  | .script _ _ => []

/-- A reference to the Scope item `name` where `accessible` lists the items it may name: one outside the declaring
Scope is invalid (`data.itemInaccessible`, §10.4.1); one whose declaring occurrence may have ended where it runs is
the restriction `data.scopedItem`. -/
def itemReference (access : ItemAccess) (accessible : List String) (name : String) : Option String :=
  if !access.declared.contains name then none
  else if !accessible.contains name then some "data.itemInaccessible"
  else if !access.framed.contains name then some "data.scopedItem"
  else none

/-- A Data Store or Data Store Reference where an association or loop reads or writes it, whose data persists beyond
the Process (BPMN 2.0.2 §10.4.2), which no instance variable holds (`data.store`, a forward-compatible restriction);
a Data Object Reference naming no Data Object there, which no item backs (BPMN 2.0.2 Tables 10.53 and 12.21;
`data.objectReferenceUnbound`); an Activity's Data Input or Output no Data
Association or loop reference binds, whose availability §10.4.2 leaves open or which it copies nowhere
(`data.ioUnassociated`, a forward-compatible restriction); then an ItemAwareElement whose `isCollection` differs from
its ItemDefinition's, which BPMN 2.0.2 forbids (Tables 10.52, 10.59, 10.60: it "MUST have the same value as the
isCollection attribute of the referenced itemDefinition"); one referencing none, and a Property, which has no
`isCollection`, are admitted. Pinned CIB reads neither attribute. -/
def declaration (decl : ItemDecl) : Option String :=
  if decl.dataStore.isSome then some "data.store" else
  if decl.unboundReference then some "data.objectReferenceUnbound" else
  if decl.unassociated then some "data.ioUnassociated" else
  match decl.itemRef, decl.collection with
  | some item, some collection => if item.isCollection == collection then none else some "data.itemCollection"
  | some _, none => none
  | none, _ => none

/-- The ItemDefinition a Data Association endpoint `name` references, where the site declares it; `none` when it
declares none, which BPMN 2.0.2 admits (§10.4.1: an ItemAwareElement "MAY be underspecified"). -/
def declaredItem (decls : List ItemDecl) (name : String) : Option ItemRef :=
  (decls.find? (·.id == name)).bind (·.itemRef)

/-- The variable a mapping's source plainly reads (`variableName`), none for a structured source. -/
def sourceNames (entry : Mapping) : List String :=
  (entry.source.expression?.map variableName).getD []

/-- A Data Association whose source and target reference different ItemDefinitions: BPMN 2.0.2 §10.4.1 requires "the same
ItemDefinition" or a transformation, whose `foreign` source `mapping` refuses anyway; without one the source is the
plain read of the one item `sources` names. An endpoint without an ItemDefinition is admitted, and pinned CIB reads no
Data Association outside a loop (CIB-LIM-0013). -/
def associationItem (site : Site) (entry : Mapping) : Option String :=
  if entry.dialect != .dataAssociation || (sourceNames entry).isEmpty then none
  else
    match entry.sources.head?.bind (declaredItem (site.outputs ++ site.typing)), declaredItem site.typing entry.target with
    | some read, some written => if read.id == written.id then none else some "data.associationItem"
    | some _, none => none
    | none, _ => none

/-- A Data Association's target and source checked as Scope item references. A CIB mapping names a variable, not an
item. -/
def scopedReference (site : Site) (entry : Mapping) : Option String :=
  if entry.dialect != .dataAssociation then none
  else itemReference site.items site.items.targets entry.target <|>
    (sourceNames entry).findSome? (itemReference site.items site.items.sources)

/-- Whether the profile builds a structured source at all (`StructuredParameters`, CIB-EXT-0063). -/
def structuredSelection : StructuredParameters → Option String
  | .refused => some "mapping.structuredParameter"
  | .built => none

/-- Outside `ioParameter` no syntax writes a structured source, so one is refused whole. -/
def structuredDialect (entry : Mapping) : Option String :=
  if entry.dialect == .ioParameter then none else some "mapping.structuredParameter.dialect"

/-- A Data Association folded into a Multi-Instance loop, whose names take its first source: one with several sources
or none (`data.associationSources`, BPMN 2.0.2 §10.4.2) or a transformation (`mapping.expression`, as `mapping` refuses
a Data Association's) would be read as something it does not say. -/
def foldedAssociation (entry : Mapping) : Option String :=
  match entry.source with
  | .structured _ => (structuredDialect entry).getD "mapping.expression"
  | .expression (.variable _) => none
  | .expression (.unread form) => some form.refusal
  | .expression (.foreign _ _) => some "mapping.expression"
  | .expression (.script _ source) => some (source.refusal "mapping.expression")
  | .expression (.juel _) => some "mapping.expression"
  | .expression (.simpleBoolean _) => some "mapping.expression"
  | .expression (.literal _) => some "mapping.expression"

/-- A Multi-Instance loop's item references: its input collection and the collection it counts are read, its output
collection written, each in the context enclosing the loop, which `site` describes: for a Sub-Process, BPMN 2.0.2
§10.3.8 makes `loopDataInputRef` and `loopDataOutputRef` collections "in the context that is visible to" it. Its folded
Data Associations come first (`foldedAssociation`). Without a `loopDataInputRef` the collection is `camunda:collection`'s,
which names a variable, not an item. -/
def loopItems (site : Site) (loop : MultiInstance) : Option String :=
  let counted := if loop.loopDataInputRef.isNone then [] else match loop.count with
    | .collection items => variableName items
    | .cardinality _ => []
    | .countAndCollection _ items => variableName items
    | .absent => []
  loop.associations.findSome? foldedAssociation <|>
    (loop.loopDataInputRef.toList ++ counted).findSome? (itemReference site.items site.items.sources) <|>
    loop.outputCollection.toList.findSome? (itemReference site.items site.items.targets)

/-- A name CIB resolves before any variable, or holds only inside a Multi-Instance instance or a decision task: the
engine objects of `VariableScopeElResolver.java:51-90`, the loop counters, which a site inside an instance admits, and
a decision task's `decisionResult`. -/
def juelName (site : Site) (name : String) : Option String :=
  if site.hidden.contains name then some "multiInstance.ownInputReadsInstance"
  else if ["execution", "task", "caseExecution", "externalTask", "authenticatedUserId"].contains name then
    some "expression.juel.engineContext"
  else if !site.counters && multiInstanceCounterNames.contains name then
    some "expression.juel.multiInstanceCounter"
  -- CIB binds it only as a transient local of a decision task's execution (`DecisionEvaluationUtil.java:82`), which
  -- the kernel does not carry; admission sees no expression's site owner, so the read is refused wherever it stands.
  else if name == "decisionResult" then some "expression.juel.decisionResult"
  else if site.instances.contains name then some "multiInstance.outflowReadsInstance"
  else none

/-- An instance name a Simple Boolean, literal or variable source reads (`expressionReads`) where its site may not, as
`juelName` refuses it under JUEL: the restriction is the binding's (`loopReferences`), not the evaluator's. -/
def instanceRead (site : Site) (body : Expression) : Option String :=
  (expressionReads body).names.findSome? fun name =>
    if site.hidden.contains name then some "multiInstance.ownInputReadsInstance"
    else if site.instances.contains name then some "multiInstance.outflowReadsInstance"
    else none

/-- A floating literal of more digits than a text converted while the instance runs may have (CIB-LIM-0209). -/
def floatLexeme (lexeme : String) : Option String :=
  match Double.doubleNumeral? lexeme with
  | none => some "expression.juel.malformed"
  | some numeral => if numeral.digitCount > Double.decimalBound then some "expression.juel.floatLiteral" else none

/-- All a node states of itself: every `child`, which `juelNodes` checks and measures the depth over, the refusal that
holds once the children are earlier nodes, its part in a `dateTime()` chain and what it does with a Date. -/
structure NodeReading where
  children : List Nat := []
  refused : Option String := none
  /-- A Joda `DateTime`, which only the next call of its chain may read. -/
  chain : Bool := false
  /-- The child that has to be such a `chain`: the receiver of a chain's method. -/
  chained : Option Nat := none
  /-- A literal that counts no steps of a chain: no whole number, or one beyond `int`. -/
  countless : Bool := false
  /-- A Date whatever the data: `now()`, or a chain `toDate()` ends. -/
  date : Bool := false
  /-- A text literal. -/
  literalText : Bool := false
  /-- The children this node reads as text or asks for a property, which a Date does not answer (CIB-LIM-0211). -/
  undated : List Nat := []
  /-- Pairs of children of which the first is read so only where the second is a text. -/
  undatedByText : List (Nat × Nat) := []
  /-- How many of the last children some evaluation of this node leaves out. -/
  skipped : Nat := 0

/-- A method call, refused outside the closed list, by name or by argument count. -/
def juelCall (payload : JuelCallNode) : NodeReading :=
  let children := payload.receiver :: payload.args
  let listed (admits : Bool) : Option String := if admits then none else some "expression.juel.method"
  match payload.target with
  | .listed method => { children, refused := listed (method.admits payload.args.length) }
  | .date method =>
    { children, refused := listed (method.arguments == payload.args.length), chain := method != .toDate,
      chained := some payload.receiver, date := method == .toDate }
  | .other _ => { children, refused := listed false }

def juelBinary (payload : JuelBinaryNode) : NodeReading :=
  let children := [payload.left, payload.right]
  match payload.op with
  | .and | .or => { children, skipped := 1 }
  | .eq | .ne | .lt | .gt | .le | .ge =>
    { children, undatedByText := [(payload.left, payload.right), (payload.right, payload.left)] }
  | .add | .sub | .mul | .div | .mod => { children }

/-- A new node form answers for all of `NodeReading` here. -/
def juelNode (site : Site) (node : JuelNode) : NodeReading :=
  match node with
  | .text value =>
    { refused := if site.cardinality && value.isEmpty then some "multiInstance.emptyCardinality" else none, countless := true }
  | .null => { countless := true }
  | .bool _ => { countless := true }
  | .stringLiteral _ => { countless := true, literalText := true }
  | .identifier name => { refused := juelName site name }
  | .integer digits =>
    match integerLexeme? digits with
    | some value => { countless := !withinJavaInt value }
    | none => { refused := some "expression.juel.malformed" }
  | .float lexeme => { refused := floatLexeme lexeme, countless := true }
  | .function payload =>
    let refused := if site.dates && payload.clock?.isSome then none else some "expression.juel.function"
    { children := payload.args, refused, chain := payload.clock? == some .dateTime, date := payload.clock? == some .now }
  | .composite parts => { children := parts, undated := parts }
  | .dot base _ => { children := [base], undated := [base] }
  -- A null base answers before its property is read.
  | .bracket base property => { children := [base, property], undatedByText := [(base, property)], skipped := 1 }
  | .call payload =>
    juelCall payload
  | .computedCall payload =>
    { children := payload.receiver :: payload.name :: payload.args, refused := some "expression.juel.computedMethod" }
  | .unary _ operand => { children := [operand] }
  | .binary payload => juelBinary payload
  | .choice payload => { children := [payload.condition, payload.whenTrue, payload.whenFalse], skipped := 2 }

/-- Whether node `child` states `part` of itself. -/
def childStates (stated : Array NodeReading) (part : NodeReading → Bool) (child : Nat) : Bool := (stated[child]?).any part

/-- A `dateTime()` chain is read by its own methods alone, each counting by a whole number, and ends in `toDate()`: CIB
deploys a chain without it, and every task or Timer that takes its value then throws. -/
def chainRefusal (stated : Array NodeReading) (node : NodeReading) : Option String :=
  let at_ := childStates stated
  match node.chained with
  | none => if node.children.any (at_ (·.chain)) then some "expression.juel.dateTime" else none
  | some receiver =>
    let counts := node.children.drop 1
    if !at_ (·.chain) receiver then some "expression.juel.method"
    else if counts.any (at_ (·.chain)) then some "expression.juel.dateTime"
    else if counts.any (at_ (·.countless)) then some "expression.juel.dateCount"
    else none

/-- The nodes every evaluation of the table visits, or fails before: the root, and of a visited node the children it does
not skip. A parent is a later node, so the table is read from its end. -/
def alwaysVisited (stated : Array NodeReading) : Array Bool :=
  stated.toList.zipIdx.foldr (init := (Array.replicate stated.size false).setIfInBounds (stated.size - 1) true)
    fun (node, position) visited =>
      if visited[position]? == some true then
        (node.children.take (node.children.length - node.skipped)).foldl (init := visited) fun visited child =>
          visited.setIfInBounds child true
      else visited

/-- A Date used as only Java's own Date answers, wherever the formula runs (CIB-LIM-0211): joined to a text, compared with a
text literal or asked for a property. What a variable or a skipped branch decides is the evaluation's (`juel.dateText`,
`juel.beanProperty`), so no formula some run answers is refused. -/
def dateUse (stated : Array NodeReading) : Option String :=
  let at_ := childStates stated
  let visited := alwaysVisited stated
  let used := stated.toList.zipIdx.any fun (node, position) => visited[position]? == some true &&
    (node.undated.any (at_ (·.date)) ||
      node.undatedByText.any fun (moment, text) => at_ (·.date) moment && at_ (·.literalText) text)
  if used then some "expression.juel.dateUse" else none

/-- The most levels a node table nests, a leaf one (CIB-LIM-0210): what a host's stack holds is no answer a model may
reach (`packages/kernel/src/admission/data.ts` states the measurement). -/
def juelDepthLimit : Nat := 200

/-- The most nodes one evaluation of a table visits, a shared child as often as it is reached (CIB-LIM-0209), so that a
table of few nodes cannot state more work than one that writes each of them. -/
def juelVisitLimit : Nat := 1000

/-- A node's levels and visits from those of its children, by position in the table; every count past `juelVisitLimit` is
the next number, so the measure never computes with a larger one. -/
def juelMeasure (measured : Array (Nat × Nat)) (children : List Nat) : Nat × Nat :=
  let below := children.map (measured.getD · (0, 0))
  (1 + (below.map (·.1)).foldl max 0,
    below.foldl (init := 1) fun visits child => min (juelVisitLimit + 1) (visits + child.2))

/-- The first node a Core JUEL table refuses at `site`, in node order: a child that is no earlier node, then the node's
own refusal (`juelNode`, `chainRefusal`). A table every node of which is admitted is refused where it uses a Date as only
Java's own answers (`dateUse`), then where it nests deeper than `juelDepthLimit`, then where an evaluation may
visit more than `juelVisitLimit` nodes. Every site that admits a JUEL text reads its table through this one check. -/
def juelNodes (nodes : List JuelNode) (site : Site := {}) : Option String :=
  if nodes.isEmpty then some "expression.juel.malformed"
  else
    let stated := nodes.map (juelNode site)
    let table := stated.toArray
    let measured := stated.foldl (init := (#[] : Array (Nat × Nat))) fun measured node =>
      measured.push (juelMeasure measured node.children)
    (stated.zipIdx.findSome? fun (node, position) =>
      if node.children.all (· < position) then node.refused <|> chainRefusal table node else some "expression.juel.malformed") <|>
    (if (stated.getLast?).any (·.chain) then some "expression.juel.dateTime" else none) <|>
    dateUse table <|>
    if measured.any (·.1 > juelDepthLimit) then some "expression.juel.depth"
    else if measured.any (·.2 > juelVisitLimit) then some "expression.juel.visits"
    else none

/-- The language the reader gives a JUEL text outside the pinned grammar (`kernel-reader/data.ts`). -/
def juelLanguage : String := "urn:cibseven:expression-language:juel"

mutual
/-- The kinds no literal has: a Date at any depth, which no text of a model spells, as CIB reads each as a String, and an
opaque value at any depth, whose content only its host holds (CIB-LIM-0196). -/
def literalKind : Value → Option String
  | .date _ => some "value.date"
  | .opaque _ => some "value.opaque"
  | .list items => literalKinds items
  | .map entries => entryKinds entries
  | .null _ | .bool _ | .int _ _ | .decimal _ _ | .double _ | .string _ | .stringList _ => none

def literalKinds : List Value → Option String
  | [] => none
  | item :: items => literalKind item <|> literalKinds items

def entryKinds : List (String × Value) → Option String
  | [] => none
  | (_, value) :: entries => literalKind value <|> entryKinds entries
end

/-- The one check of a literal value, wherever a model states one: its kinds (`literalKind`), then the value domain under
`bounds` (`value.outsideDomain`, CIB-LIM-0198). A literal is static, so it is refused here; a Multi-Instance collection's
items reach their variables without another check (`Kernel.Feature.MultiInstance.entryInput`). -/
def literal (bounds : Bounds) (value : Value) : Option String :=
  literalKind value <|> if inValueDomain bounds value then none else some "value.outsideDomain"

/-- The bounds a literal that is a name, a business key, is held to: a String of at most `Bounds.keyBytes`. A computed one is
held to them where it is evaluated (`Ctx.identifier`). -/
def nameBounds (bounds : Bounds) : Bounds := { bounds with textBytes := min bounds.textBytes bounds.keyBytes }

/-- A Multi-Instance loop expression or a User Task field under `Evaluator.juel`: JUEL, a variable read or text
([Multi-Instance level](../../docs/kernel/semantics/EXPRESSION-SEMANTICS-SPEC.md#multi-instance-level),
[Task fields level](../../docs/kernel/semantics/EXPRESSION-SEMANTICS-SPEC.md#task-fields-level)). CIB reads no declared
language at either (`BpmnParse.java:1824-1838`, `:2829-2990`), so a declared one is refused; `counters` admits the
counter names, which a completion condition and a field inside a Multi-Instance instance read. -/
def loopAt (bounds : Bounds) (site : Site) : Expression → Option String
  | .juel nodes => juelNodes nodes site
  | .variable name => juelName site name
  | .literal value => literal bounds value
  | .simpleBoolean _ => some "expression.outsideJuel"
  | .foreign language _ => if language == juelLanguage then some "expression.juel.syntax" else some "multiInstance.expressionLanguage"
  | .unread form => some form.refusal
  | .script _ source => some (source.refusal "multiInstance.expressionLanguage")

/-- A Multi-Instance collection or completion condition under `Evaluator.juel` (`loopAt`). -/
def loopExpression (bounds : Bounds) (counters : Bool) : Expression → Option String := loopAt bounds { counters }

/-- A Multi-Instance cardinality under `Evaluator.juel` (`loopAt`), whose empty text is refused. -/
def loopCardinality (bounds : Bounds) : Expression → Option String := loopAt bounds { cardinality := true }

/-- A value source at `site`, a CIB one (`cib`) or a Data Association's; `mapping` and a Call's business key read
their source by it. -/
def valueSource (options : ProfileOptions) (site : Site) (cib : Bool) : Expression → Option String
  | .unread form => some form.refusal
  | .foreign _ _ => if options.evaluator == .juel && cib then some "expression.juel.syntax" else some "mapping.expression"
  | .script _ source => some (source.refusal "mapping.parameter.script")
  | .juel nodes =>
    if options.evaluator == .simpleBoolean then some "mapping.expression"
    else if cib then juelNodes nodes site else some "expression.juel.site"
  | .simpleBoolean body =>
    if options.evaluator == .juel then some "expression.outsideJuel" else instanceRead site (.simpleBoolean body)
  | .literal value => literal options.bounds value
  | .variable name => if options.evaluator == .juel then juelName site name else instanceRead site (.variable name)

/-- A structured value's map key: literal text, which CIB's EL reads as that String. A key expression is refused
(`mapping.structuredParameter.keyExpression`, CIB-LIM-0085): it is the only source of a null, non-String or
incomparable key, which CIB's `TreeMap` throws on and the value domain cannot hold; a text outside the grammar or an
unread one is refused as a scalar source's is. -/
def parameterKey (options : ProfileOptions) (site : Site) : Expression → Option String
  | .literal value =>
    match value with
    | .string _ => none
    | .null _ | .bool _ | .int _ _ | .decimal _ _ | .double _ | .date _ | .stringList _ | .list _ | .map _
    | .opaque _ =>
      some "mapping.structuredParameter.keyExpression"
  | .foreign language source => valueSource options site true (.foreign language source)
  | .unread form => valueSource options site true (.unread form)
  | .script format source => valueSource options site true (.script format source)
  | .variable _ => some "mapping.structuredParameter.keyExpression"
  | .juel _ => some "mapping.structuredParameter.keyExpression"
  | .simpleBoolean _ => some "mapping.structuredParameter.keyExpression"

/-- Node `position`'s refusal at `site`; a child must be an earlier node. -/
def parameterNode (options : ProfileOptions) (site : Site) (position : Nat) (node : ParameterNode) : Option String :=
  let earlier (children : List Nat) : Option String :=
    if children.all (· < position) then none else some "mapping.structuredParameter.malformed"
  match node with
  | .value body => valueSource options site true body
  | .list items => earlier items
  | .map entries =>
    earlier (entries.map (·.value)) <|>
      (if entries.any (·.key.isEmpty) then some "mapping.structuredParameter.entryKey" else none) <|>
      entries.findSome? (parameterKey options site ·.keyValue)
  | .script _ => some "mapping.parameter.script"
  | .several values => earlier values <|> some "mapping.structuredParameter.severalValues"

/-- A structured source (`MappingSource`, CIB-EXT-0063): one `ioParameter` step whose value CIB builds from its node
table (`BpmnParseUtil.java:152-239`), admitted under `StructuredParameters.built` where each leaf passes the scalar
parameter rule at the mapping's site (`valueSource`) and each map key is literal text (`parameterKey`). Refused: every
one under `StructuredParameters.refused` (`mapping.structuredParameter`); one outside `ioParameter`, where no syntax
writes one (`mapping.structuredParameter.dialect`); a table without a root or with a child that is no earlier node
(`mapping.structuredParameter.malformed`), which the reader never builds; a map entry without a key, which the Camunda
extension declares required (`CamundaEntryImpl.java:46-48`) and the reader carries as `""`, as it carries an empty key
CIB refuses alike (`mapping.structuredParameter.entryKey`, CIB-LIM-0086), checked at its map node (`parameterNode`); a
`camunda:script` at any depth (`mapping.parameter.script`, CIB-LIM-0085), which runs a script engine inside the
transaction; and a holder of several values (`mapping.structuredParameter.severalValues`). CIB refuses deploying a
keyless entry, a holder of several values and a script without a format, so under `DeploymentErrors.cibDeployment`
`mappings` refuses those by `parameterDeployment` before this rule reads any mapping. -/
def structured (options : ProfileOptions) (site : Site) (entry : Mapping) (nodes : List ParameterNode) : Option String :=
  structuredSelection options.structuredParameters <|> structuredDialect entry <|>
    if nodes.isEmpty then some "mapping.structuredParameter.malformed"
    else nodes.zipIdx.findSome? fun (node, position) => parameterNode options site position node

/-- A structured parameter CIB refuses deploying (`BpmnParseUtil.java:152-227`, CIB-LIM-0075's class), under
`DeploymentErrors.cibDeployment` only: a holder of several values (`deployment.parameter.severalValues`), a map entry
without a `key` or with an empty one (`deployment.parameter.entryKey`), and a `camunda:script` without a `scriptFormat`
(`deployment.parameter.scriptFormat`). The standards reading takes the carried shape. -/
def parameterDeployment (errors : DeploymentErrors) (entry : Mapping) : Option String :=
  if errors == .bpmnValidity then none
  else
    match entry.source with
    | .expression _ => none
    | .structured nodes => nodes.findSome? fun
      | .several _ => some "deployment.parameter.severalValues"
      | .map entries => if entries.any (·.key.isEmpty) then some "deployment.parameter.entryKey" else none
      | .script payload => if payload.format.isEmpty then some "deployment.parameter.scriptFormat" else none
      | .value _ => none
      | .list _ => none

/-- The containers nested in a node whose children have the depths `depths` lists by index, its own included; a
malformed child counts as none. -/
def containerDepth (depths : Array Nat) : ParameterNode → Nat
  | .value _ => 0
  | .script _ => 0
  | .list items => 1 + (items.map (depths.getD · 0)).foldl max 0
  | .map entries => 1 + (entries.map (depths.getD ·.value 0)).foldl max 0
  | .several values => (values.map (depths.getD · 0)).foldl max 0

/-- The members of a container node: a List's items, a Map's distinct key texts. -/
def members : ParameterNode → Nat
  | .list items => items.length
  | .map entries => (entries.map (·.key)).eraseDups.length
  | .value _ => 0
  | .script _ => 0
  | .several _ => 0

/-- A map node's key texts. -/
def keyTexts : ParameterNode → List String
  | .map entries => entries.map (·.key)
  | .value _ => []
  | .list _ => []
  | .script _ => []
  | .several _ => []

/-- A structured value whose static shape leaves the value domain under `bounds` (DATA-SEMANTICS-SPEC "Values"):
containers nested deeper than `containerLevels`, a List with more than `containerMembers` items, a Map with more than
`containerMembers` distinct key texts, or a key text over `keyBytes` (`mapping.structuredParameter.bounds`). What a leaf
evaluates to is the run's data, so the built value is checked again (`Kernel.Feature.Data.construct`). -/
def structuredBounds (bounds : Bounds) (entry : Mapping) : Option String :=
  match entry.source with
  | .expression _ => none
  | .structured nodes =>
    let depths := nodes.foldl (fun depths node => depths.push (containerDepth depths node)) #[]
    if depths.back?.getD 0 ≤ bounds.containerLevels &&
        nodes.all (fun node => members node ≤ bounds.containerMembers &&
          (keyTexts node).all (·.utf8ByteSize ≤ bounds.keyBytes)) then none
    else some "mapping.structuredParameter.bounds"

/-- A mapping's source at `site`. Under `Evaluator.juel` a CIB mapping (`ioParameter`, `callVariable`) may be JUEL, and
an unreadable one is the reader's `foreign`; a Data Association never carries JUEL at Core. A `camunda:in` or
`camunda:out` copy marked `local="true"` reads only the source scope's own variables (`CallableElementParameter.java:54-55`),
a scope the kernel's variable model does not name, so it is refused under every profile. A structured source is read
by `structured`. -/
def mapping (options : ProfileOptions) (site : Site) (entry : Mapping) : Option String :=
  let written := { site with dates := true }
  match entry.source with
  | .structured nodes => structured options written entry nodes
  | .expression body =>
    let scopeLocal := if entry.scopeLocal then some "mapping.local" else none
    scopeLocal <|> scopedReference site entry <|> associationItem site entry <|>
      valueSource options written (entry.dialect != .dataAssociation) body

/-- Every mapping one element carries, each list at its own site, in order: a structured parameter CIB refuses deploying
before any mapping is read (`parameterDeployment`), then each mapping (`mapping`), then the static bounds of every
structured parameter (`structuredBounds`). Every site that admits a mapping reads its lists through this one check, so an Event's structured output passes the same rules as an Activity's. -/
def mappings (options : ProfileOptions) (lists : List (Site × List Mapping)) : Option String :=
  let parameters := lists.flatMap (·.2)
  parameters.findSome? (parameterDeployment options.deploymentErrors) <|>
    lists.findSome? (fun (site, list) => list.findSome? (mapping options site)) <|>
    parameters.findSome? (structuredBounds options.bounds)

/-- Whether a carried source is the empty String literal an empty `sourceExpression` reads as. -/
def emptyText : Expression → Bool
  | .literal value => match value with
    | .string text => text.isEmpty
    | .null _ | .bool _ | .int _ _ | .decimal _ _ | .double _ | .date _ | .stringList _ | .list _ | .map _
    | .opaque _ => false
  | .simpleBoolean _ | .variable _ | .juel _ | .foreign _ _ | .unread _ | .script _ _ => false

/-- Whether a carried source reads the variable of the empty name, as an empty `source` does. -/
def emptyName : Expression → Bool
  | .variable name => name.isEmpty
  | .literal _ | .simpleBoolean _ | .juel _ | .foreign _ _ | .unread _ | .script _ _ => false

/-- A `camunda:in` or `camunda:out` copy of a Call or a Signal throw that CIB's strict call-parameter validation, its
default, refuses at deployment (`BpmnParse.java:4124-4180`, CIB-LIM-0074): an empty `source`, carried as a read of the
empty name, an empty `sourceExpression`, carried as the empty text, and an empty `target`. Refused under
`DeploymentErrors.cibDeployment`; the standards reading copies them as carried. A Data Association is never one. -/
def copyRefusal (errors : DeploymentErrors) (entry : Mapping) : Option String :=
  if errors == .bpmnValidity || entry.dialect == .dataAssociation then none
  else if entry.dialect == .callVariable && entry.source.expression?.any emptyName then some "deployment.copy.emptySource"
  else if entry.dialect == .ioParameter && entry.source.expression?.any emptyText then
    some "deployment.copy.emptySourceExpression"
  else if entry.target.isEmpty then some "deployment.copy.emptyTarget"
  else none

def copies (errors : DeploymentErrors) (list : List Mapping) : Option String :=
  list.findSome? (copyRefusal errors)

/-- A Standard Loop, which BPMN 2.0.2 gives operational semantics (§13.3.6) and pinned CIB never reads, so it runs the
Activity once (`BpmnParse.java:1797-1801`, CIB-LIM-0067); refused under every profile while carried. -/
def standardLoop (fields : Envelope) : Option String :=
  fields.standardLoop.map fun _ => "activity.standardLoop"

/-- An Activity's default flow is read by `Kernel.Feature.Flow.ownFlows` (PC-CF-07). The asynchronous continuations are
admitted: `Kernel.Step` reads them as transaction boundaries (CIB-EXT-0027). The inputs, the outputs and the loop each
have their site; the inputs and outputs are read as one element's mappings (`mappings`). -/
def envelope (options : ProfileOptions) (inputs outputs loop : Site) (fields : Envelope) : Option String :=
  standardLoop fields <|> mappings options [(inputs, fields.inputs), (outputs, fields.outputs)] <|>
    fields.multiInstance.bind (loopItems loop)

/-- A Sequence Flow condition is read by the profile's evaluator: Simple Boolean, or under `Evaluator.juel` a JUEL
table or a plain variable read (CIB-EXT-0030). A literal or `foreign` condition is refused under both. -/
def flowCondition (evaluator : Evaluator) (site : Site) (flow : Flow) : Option String :=
  match flow.condition with
  | none => none
  | some (.simpleBoolean body) =>
    if evaluator == .juel then some "expression.outsideJuel" else instanceRead site (.simpleBoolean body)
  | some (.juel nodes) => if evaluator == .juel then juelNodes nodes site else some "flow.condition.foreign"
  | some (.variable name) => if evaluator == .juel then juelName site name else some "flow.condition.foreign"
  | some (.literal _) => some "flow.condition.foreign"
  | some (.foreign _ _) => some "flow.condition.foreign"
  | some (.unread form) => some form.refusal
  | some (.script _ source) => some (source.refusal "flow.condition.foreign")

/-- `origin.sourceId`, and each of the element's boundaries' `sourceId`, is what publication shows, so an identifier is
the one its author wrote, or, in a copy of another deployment's process, exactly `<sourceId>@<deploymentId>` with that
copy's deploy ordinal, as `bpmn-source`'s assembly renames it (PC-SCOPE-03). Each identifier is thus a function of its
process and authored identifier, and identifiers are distinct (`Kernel.Admission.Flow.references`), so two elements of
one process have distinct authored identifiers (`Proofs.Former.PublicIdsApart`); a copy accepting either form would
admit two elements from one authored element. No element's origin binds a definition. -/
def origin (program : Program) (header : Header) : Option String :=
  let copied := ((program.processOf header).bind (·.definition.deployment)).filter (some · != program.identity.deployment)
  let shown (id source : String) : Bool :=
    match copied with
    | some deployment => id == s!"{source}@{deployment}"
    | none => id == source
  let boundaries := (((program.element? header.id).bind (·.envelope?)).map (·.boundaries)).getD []
  if !shown header.id.value header.origin.sourceId || boundaries.any (fun boundary => !shown boundary.id.value boundary.sourceId)
  then some "element.origin.sourceId"
  else if header.origin.definition.isSome then some "element.origin.definition"
  else none

end Kernel.Admission.Data
