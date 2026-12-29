module

public import Kernel.Hooks
public import Kernel.IL.Reads
public import Kernel.Feature.MultiInstance.Opening

/-! # Multi-Instance Activities

Owns matching on `MultiInstanceMode` and the Multi-Instance body. A token reaching an Activity with Multi-Instance
loop characteristics begins the body's occurrence, evaluates the input collection once and, for a nonempty collection,
enters the body's scope occurrence, which is the host its boundaries attach to. Each instance runs in a scope
occurrence of its own holding its input data item, as an occurrence of the Activity that `Kernel.Feature.Work` runs
like any other. A parallel Activity enters every instance at once and begins them in item order, under
`declarationDepthFirst` each once the one before has reached its next wait, join or end (CIB-OP-0016); a sequential
one begins the next after each completion ([BPMN 2.0.2 §13.3.7](../../docs/reference/bpmn-2.0.2/README.md)).

The resolutions of the [parallel](../../docs/kernel/semantics/MULTI-INSTANCE-SEMANTICS-SPEC.md)
and [sequential](../../docs/kernel/semantics/MULTI-INSTANCE-SEMANTICS-SPEC.md) Multi-Instance accounts:
an instance's completion submits exactly its output data item, which fills the instance's slot whatever the
completion order; the output collection, in item order, is written only when every slot is filled (`PMI-FINISH-01`);
a completion condition that holds before then closes the Activity, ending the remaining instances, with no output
collection (`PMI-EARLY-01`); an instance terminated ends without an output, so the output collection stays unwritten
(R-12); an empty collection completes at once with an empty output collection. An interrupting
boundary leaves the occurrence with every instance in it and writes nothing (`PMI-TIMER-01`).
-/

public section

namespace Kernel.Feature.MultiInstance

def slotFilled : Iteration → Bool
  | .completed _ => true
  | .waiting => false
  | .active _ => false
  | .terminated => false

def output? : Iteration → Option Value
  | .completed output => output
  | .waiting => none
  | .active _ => none
  | .terminated => none

/-- The collection a loop reads under the profile's binding (`MultiInstance.collectionUnder`, which the release of a held
body reads too). -/
def collectionOf (ctx : Ctx) (loop : MultiInstance) (items : Expression) : Expression :=
  loop.collectionUnder ctx.program.options.multiInstanceBinding items

/-- The local each instance holds its item in under the profile's binding (`MultiInstance.itemUnder`, which admission
reads too). -/
def itemName (ctx : Ctx) (loop : MultiInstance) : Option String :=
  loop.itemUnder ctx.program.options.multiInstanceBinding

/-- The output data item each instance fills its slot with: the loop's own, and none under `MultiInstanceOutputs.none`,
since CIB reads no `outputDataItem` (CIB-LIM-0001, `BpmnParse.java:1797-1890`). -/
def slotItem (ctx : Ctx) (loop : MultiInstance) : Option String :=
  match ctx.program.options.multiInstanceOutputs with
  | .aggregates => loop.outputDataItem
  | .none => none

/-- The run of the body occurrence `body`, under its key. -/
def runOf? (state : State) (body : OccurrenceId) : Option MultiInstanceRun :=
  state.slots.multiInstanceMap[body]?.map (·.asRun body)

/-- Set a body's run in place of the one under its body occurrence's key, marked for the commit's renaming
(`FeatureSlots.touchedBodies`). -/
def setRun (state : State) (run : MultiInstanceRun) : State :=
  { state with slots := { state.slots with multiInstanceMap := state.slots.multiInstanceMap.insert run.occurrence run.asRecord
                                           touchedBodies := state.slots.touchedBodies.insert run.occurrence () } }

/-- CIB's counts on the body (CIB-INT-0018): the count, from entry in sequential mode (CIB-INT-0002); the active
instances, which CIB never lowers below 1 in sequential mode (`SequentialMultiInstanceActivityBehavior:38-45`,
`:47-61`); the completed ones (`ParallelMultiInstanceActivityBehavior:64-68`, `:84-87`). -/
def bodyCounts (loop : MultiInstance) (total completed : Nat) : List (String × Nat) :=
  let active := if loop.mode == .sequential then 1 else total - completed
  (multiInstanceCounterNames.drop 1).zip [total, active, completed]

/-- An instance's zero-based `loopCounter` (`MultiInstanceActivityBehavior:76-78`). -/
def instanceCounts (index : Nat) : List (String × Nat) :=
  (multiInstanceCounterNames.take 1).map (·, index)

/-- `counts` as the execution locals CIB holds them in (`MultiInstanceActivityBehavior:196-198`) under
`MultiInstanceCounters.cibLocals`, each a Java `Integer`, the class CIB autoboxes its `int` counts as (`:76-77`); the
standards reading holds none, Table 10.30's counts being instance attributes no expression names. -/
def counterLocals (ctx : Ctx) (counts : List (String × Nat)) : List (String × Value) :=
  match ctx.program.options.multiInstanceCounters with
  | .none => []
  | .cibLocals => counts.map fun (name, count) => (name, .int count .integer)

/-- Whether `variables` hold exactly the counter locals of `counts`, each with its value and its class. -/
def holdsCounts (ctx : Ctx) (variables : List (String × Value)) (counts : List (String × Nat)) : Bool :=
  (counterLocals ctx counts).all fun (name, expected) =>
    match variables.lookup name with
    | some actual =>
      match actual with
      | .int actual carrier =>
        match expected with
        | .int expected expectedClass => actual == expected && carrier == expectedClass
        | .null _ | .bool _ | .decimal _ _ | .double _ | .date _ | .string _ | .stringList _ | .list _ | .map _
        | .opaque _ => false
      | .null _ | .bool _ | .decimal _ _ | .double _ | .date _ | .string _ | .stringList _ | .list _ | .map _
      | .opaque _ => false
    | none => false

/-- Queue the begins of instances already entered, in item order. Under `declarationDepthFirst` a parallel body defers
them onto the closure's work stack, instance 0 on top: CIB creates every instance's execution, then starts them from the
last index down onto its LIFO operation queue, so each runs to its next wait, join or end before the next begins, and
all of them before the work queued beneath the body (CIB-OP-0016, `ParallelMultiInstanceActivityBehavior:50-61`).
Otherwise each begins as a `begin` signal, before any token moves: under `orderInvariant` the order among parallel
instances is no BPMN meaning (§13.3.7), and a sequential body's next instance begins from the completion of the one
before, where CIB's `createNextInstance` starts it (`SequentialMultiInstanceActivityBehavior:59`). -/
def queueInstances (ctx : Ctx) (mode : MultiInstanceMode) (requests : List BeginRequest) (state : State) : State :=
  let signalled := requests.foldl (fun state request => state.signal (.begin request)) state
  match ctx.program.options.branchSchedule with
  | .orderInvariant => signalled
  | .declarationDepthFirst => if mode == .parallel then state.deferBegins requests else signalled

/-- The locals the instance at `index` is entered with: its input data item and, under `cibLocals`, its `loopCounter`. -/
def instanceLocals (ctx : Ctx) (loop : MultiInstance) (items : Array Value) (index : Nat) : List (String × Value) :=
  counterLocals ctx (instanceCounts index) ++ match itemName ctx loop, items[index]? with
    | some name, some value => [(name, value)]
    | _, _ => []

/-- The journal facts of the locals `generate` enters the instances `opening` names with, written by their body
(`MultiInstanceActivityBehavior.java:77-78`) and named by their index, as `State.scopeName?` names them once the run
lists them. Each caller of `generate` records them, on the state it generates from. -/
def openingFacts (ctx : Ctx) (loop : MultiInstance) (items : Array Value) (run : MultiInstanceRun) (state : State) :
    List WriteFact :=
  match state.occurrence? run.occurrence with
  | none => []
  | some body =>
    let body := state.keyOf body
    (opening loop.mode run).flatMap fun index =>
      State.entryFacts (.item body index) (.occurrence body) ∅
        (Variables.ofBindings (instanceLocals ctx loop items index)).toList

/-- Enter the instances `opening` names, each in a scope occurrence holding its `instanceLocals`: the state, the
run with each entered slot active, and each instance's begin request, newest first. -/
def enterInstances (ctx : Ctx) (loop : MultiInstance) (items : Array Value) (run : MultiInstanceRun) (state : State) :
    State × MultiInstanceRun × List BeginRequest :=
  (opening loop.mode run).foldl
    (fun (state, begun, requests) index =>
      let (state, scope) := state.enterScope run.element run.scope (instanceLocals ctx loop items index) none
      let request : BeginRequest := { element := run.element, scope, continuation := .multiInstance run.occurrence }
      (state, begun.beginAt index scope, request :: requests))
    (state, run, [])

/-- Begin the instances `opening` names, entered as `enterInstances` enters them. -/
def beginInstances (ctx : Ctx) (loop : MultiInstance) (items : Array Value) (run : MultiInstanceRun) (state : State) :
    State :=
  let (state, begun, requests) := enterInstances ctx loop items run state
  setRun (queueInstances ctx loop.mode requests.reverse state) begun

/-- Stage each request's instance behind its `asyncBefore` job (R-01, C2), in the order given: a reservation of the
element in the request's scope occurrence, continuing into the request's body, with its job (`State.openInstanceJob`)
and the priority its creator evaluated for it, `priorities` in the same order (`instancePriorities`). Every request is
staged whatever `priorities` holds; `generate` passes one per request. -/
def stageRequests (body : OccurrenceId) : List BeginRequest → List (Option Int) → State → State
  | [], _, state => state
  | request :: rest, priorities, state =>
    stageRequests body rest priorities.tail
      (state.openInstanceJob state.logicalTimeMs priorities.head?.join request.element request.scope body).1

/-- The instances' begins or, where the element stages them (`Program.stagesInstances`: its loop's `asyncBefore`, each
instance standing it as a job of its own), their stagings (R-01): the instances `opening` names are entered as
`beginInstances` enters them, and each is then staged in item order instead of begun, so nothing begins until a job
runs. An effect host's instances begin, as its effect's wait stands for each instance's job (CIB-EXT-0001). The
element is the run's, read from the program here, so no caller decides it apart from its loop. -/
def generate (ctx : Ctx) (loop : MultiInstance) (items : Array Value) (run : MultiInstanceRun) (priorities : List (Option Int))
    (state : State) : State :=
  if ctx.program.stagesInstances run.element then
    let (state, begun, requests) := enterInstances ctx loop items run state
    setRun (stageRequests run.occurrence requests.reverse priorities state) begun
  else beginInstances ctx loop items run state

/-- The priority of each staged instance's job, in the order `generate` stages the instances, evaluated as CIB creates
the job, in the instance's execution once its locals are set (`Hooks.jobPriority`, `DefaultJobPriorityProvider.java:38-46`,
`MultiInstanceActivityBehavior.java:76-78`): from the scope occurrence `enterInstances` enters the instance at, on the
state `generate` enters it from, which this reads without keeping. Empty where the element stages none (R-43). -/
def instancePriorities (ctx : Ctx) (loop : MultiInstance) (items : Array Value) (run : MultiInstanceRun) (state : State) :
    Except Failure (List (Option Int)) :=
  if ctx.program.stagesInstances run.element then
    let (entered, _, requests) := enterInstances ctx loop items run state
    requests.reverse.mapM fun request =>
      jobPriority ctx (entered.outsideContext ctx.program run.element request.scope) (ctx.program.jobPrioritySource run.element true)
  else .ok []

/-- Whether an input collection is a String List (`MultiInstanceRun.strings`). -/
def stringsOf : Value → Bool
  | .stringList _ => true
  | .null _ | .bool _ | .int _ _ | .decimal _ _ | .double _ | .date _ | .string _ | .list _ | .map _ | .opaque _ =>
    false

/-- The output collection of `outputs` in the form of the input collection: a String List of Strings when it was
one (`strings`), else a List. -/
def outputCollection (strings : Bool) (outputs : List Value) : Value :=
  if strings then .stringList (outputs.filterMap fun
    | .string text => some text
    | .null _ => none
    | .bool _ => none
    | .int _ _ => none
    | .decimal _ _ | .double _ | .date _ => none
    | .stringList _ => none
    | .list _ => none
    | .map _ => none
    | .opaque _ => none)
  else .list outputs

/-- The output collection a filled body writes: BPMN 2.0.2 §13.3.7 aggregates; CIB-LIM-0001 selects none. -/
def written (ctx : Ctx) (loop : MultiInstance) (strings : Bool) (outputs : List Value) : List (String × Value) :=
  match ctx.program.options.multiInstanceOutputs, loop.outputCollection with
  | .aggregates, some name => [(name, outputCollection strings outputs)]
  | .aggregates, none => []
  | .none, _ => []

/-- The instances a cardinality value counts (EXPRESSION-SEMANTICS-SPEC "Multi-Instance level", Results); a value the
rule refuses is a `semanticFailure` with the rule's code, which `entryInput` places. Under `integer` only an Integer
counts (BPMN 2.0.2 Table 10.29); under `javaInt` CIB's `resolveLoopCardinality` also parses text and takes an integral
Decimal or Double, at Java's `int` width (CIB-EXT-0033, `MultiInstanceActivityBehavior:145-155`). -/
def countOf (rule : MultiInstanceCount) (value : Value) : Except Failure Nat :=
  let counted (count : Int) : Except Failure Nat :=
    -- dynamic-only(extension CIB-LIM-0010): CIB's `intValue` would keep the low 32 bits.
    if rule == .javaInt && !withinJavaInt count then .error (.unsupported "multiInstance.countRange")
    else if count < 0 then .error (.semanticFailure .model "multiInstance.negativeCount")
    else .ok count.toNat
  let notANumber : Except Failure Nat := .error (.semanticFailure .model "multiInstance.notANumber")
  let fixed (coefficient : Int) (scale : Nat) : Except Failure Nat :=
    -- dynamic-only(extension CIB-LIM-0010): CIB's `BigDecimal.intValue` and `Double.intValue` truncate a fraction.
    if coefficient % 10 ^ scale != 0 then .error (.unsupported "multiInstance.fractionalCount")
    else counted (coefficient / 10 ^ scale)
  let exact (bits : UInt64) (count : Int → Nat → Except Failure Nat) : Except Failure Nat :=
    match Double.decimalOfDouble? bits with
    | some (coefficient, scale) => count coefficient scale.toNat
    -- dynamic-only(capacity CIB-LIM-0010): as for a result no value domain takes; CIB's `Double.intValue` makes 0 of a NaN and an `int`'s bound of an infinity.
    | none => .error (.unsupported "juel.resultOutsideDomain")
  -- Every form is named under each rule, so a new one decides how it counts (KD7, `docs/REWRITE-2-PROPOSAL.md`).
  do match rule, ← value.asNumber with
    | .integer, .integer count => counted count
    | .integer, .double bits => exact bits fun _ _ => notANumber
    | .integer, .fixed _ _ | .integer, .text _ | .integer, .null | .integer, .other => notANumber
    | .javaInt, .integer count => counted count
    | .javaInt, .fixed coefficient scale => fixed coefficient scale
    | .javaInt, .double bits => exact bits fixed
    | .javaInt, .text text =>
      -- dynamic-only(extension CIB-LIM-0010): `Integer.parseInt` reads Unicode digits the kernel does not model.
      if !isAscii text then .error (.unsupported "juel.nonAsciiText")
      else match parseJavaInt? text with
        | some parsed => counted parsed
        | none => notANumber
    | .javaInt, .null | .javaInt, .other => notANumber

/-- One entry input, read before the domain predicate, under the profile's `MultiInstanceInputFailure`
(CIB-INT-0019): `none` when an unavailable input holds the occurrence, as an unavailable InputSet does
([BPMN 2.0.2 §10.4.2](../../docs/reference/bpmn-2.0.2/README.md)), and a value `rule` refuses a semantic failure;
under `rollback` both fail the operation. -/
def entryInput {α : Type} (ctx : Ctx) (state : State) (scope : ScopeOccurrenceId) (expression : Expression)
    (rule : Value → Except Failure α) : Except Failure (Option α) :=
  let rollback := ctx.program.options.multiInstanceInputFailure == .rollback
  match ctx.evaluate { state.evalContext ctx.program scope with domainChecked := false } expression with
  | .unsupported code => .error (.unsupported code)
  | .request request => .error (.request request)
  | .failure code => if rollback then .error (.rolledBack code) else .ok none
  | .value value =>
    match rule value with
    | .ok read => .ok (some read)
    | .error failure => .error (if rollback then failure.rollBack else failure)

/-- The most instances one loop runs (CIB-LIM-0208): every slot is allocated as the body begins, before the closure's
budget or a host's state limit measures anything. It lies above what the Temporal host's 262,144 state bytes can carry
waiting (14,563 slots of 18 bytes) and above what the shortest admitted body, a Sub-Process of a start and an End,
completes within one closure (19,999 instances, measured 2026-12-27). -/
def instanceCapacity : Nat := 20000

/-- `read`, unless it counts more than `instanceCapacity` instances. The kernel's limit says nothing about the input, so
it stands outside `entryInput`, which would hold the occurrence or roll back. -/
def withinCapacity (read : Option (Bool × Array Value × Nat)) : Except Failure (Option (Bool × Array Value × Nat)) :=
  -- dynamic-only(capacity CIB-LIM-0208): the count is the run's data.
  if read.any (·.2.2 > instanceCapacity) then .error (.unsupported "multiInstance.countCapacity") else .ok read

/-- What an entry reads: whether the collection is a String List, its members and the number of instances, at most
`instanceCapacity`; a cardinality loop has no collection and its instances get no item
(`MultiInstanceActivityBehavior:85`). -/
def entryRead (ctx : Ctx) (loop : MultiInstance) (state : State) (scope : ScopeOccurrenceId) :
    Except Failure (Option (Bool × Array Value × Nat)) :=
  withinCapacity =<< match loop.count with
  | .collection items =>
    let code := if ctx.program.options.multiInstanceInputFailure == .rollback then "multiInstance.notACollection"
      else "multi-instance-collection"
    entryInput ctx state scope (collectionOf ctx loop items) fun collection =>
      match collectionItems collection with
      | some members => .ok (stringsOf collection, members.toArray, members.length)
      | none => .error (.semanticFailure .model code)
  | .cardinality count =>
    entryInput ctx state scope count fun value => do .ok (false, #[], ← countOf ctx.program.options.multiInstanceCount value)
  -- Admission refuses it (`multiInstance.countAndCollection`).
  | .countAndCollection _ _ => .error (.unsupported "multiInstance.countAndCollection")
  -- Admission refuses it (`multiInstance.withoutCount`).
  | .absent => .error (.unsupported "multiInstance.withoutCount")

/-- `Hooks.enterBody`: enter the body's scope occurrence, its counters unset, for `behaveBody`, which reads the count
or collection once the begin opened the body's boundaries and evaluated their Conditionals (R-69: CIB resolves the
count in the behaviour, `MultiInstanceActivityBehavior#execute`, which `PvmAtomicOperationActivityExecute.java:39-47`
runs after the first evaluation). Where an unavailable read holds the occurrence, as `Work.enterActivity` holds an
unavailable InputSet (§10.4.2), the entry decides only that availability, whether or not a token began it, so a held
body, Ready and not Running, opens nothing; a read's semantic failure, and under `rollback` any failing read, is the
behaviour's, which an interrupting Conditional suppresses, under every profile. -/
def enterBody (ctx : Ctx) (header : Header) (_ : Envelope) (loop : MultiInstance) (occurrence : Occurrence)
    (state : State) : Except Failure (State × Option ScopeOccurrenceId) := do
  let held := match entryRead ctx loop state occurrence.scope with
    | .ok none => true
    | _ => false
  if held then .ok (state.hold occurrence, none)
  else
    let (state, scope) := state.enterScope header.id occurrence.scope [] (some occurrence.id)
    .ok (state, some scope)

/-- `Hooks.behaveBody`: read the count or collection, then complete an empty body at once, which withdraws what its
begin opened, or set the body's counters in the scope occurrence `scope` its entry entered and begin, or stage, its
instances. A read that finds the input unavailable here is an invariant failure: the entry found it available, and the
stages between them keep what the read reads (`Proofs.Step.registered_bodyReadAvailable`). A staged instance's job takes the priority evaluated here, before `generate` stages it
(`instancePriorities`, R-43). -/
def behaveBody (ctx : Ctx) (header : Header) (_ : Envelope) (loop : MultiInstance) (occurrence : Occurrence)
    (scope : ScopeOccurrenceId) (state : State) : Outcome := do
  match ← entryRead ctx loop state occurrence.scope with
  | none => .error (.semanticFailure .invariant "multiInstance-read-unavailable")
  | some (strings, _, 0) =>
    .ok (state.signal (.complete occurrence.id .outgoing (.values (written ctx loop strings [])) .outward))
  | some (strings, items, count) =>
    let run : MultiInstanceRun :=
      { scope, element := header.id, occurrence := occurrence.id, members := items, strings,
        iterations := Iteration.waitingFor count }
    let counters := counterLocals ctx (bodyCounts loop count 0)
    let facts := state.bindingFacts scope counters (state.occurrenceSource occurrence.id) ++ openingFacts ctx loop items run state
    let bound := (state.bindLocals scope counters).recordWrites facts
    let priorities ← instancePriorities ctx loop items run bound
    .ok (generate ctx loop items run priorities bound)

/-- An instance's output, kept as a String when the input collection is a String List, whose output collection holds
Strings only. A loop without an output data item to fill (`slotItem`) takes the empty OutputSet; what its completion writes are the
instance's result locals (`Kernel.Feature.Work.effectCompletion`). `Kernel.Feature.Work` has checked a User Task's
submission is exactly the output data item. -/
def submitted (ctx : Ctx) (loop : MultiInstance) (run : MultiInstanceRun) (writes : List (String × Value)) :
    Except Failure (Option Value) :=
  match slotItem ctx loop, writes with
  | none, _ => .ok none
  | some _, [(_, value)] =>
    if run.strings then
      match value with
      | .string _ => .ok (some value)
      | .null _ | .bool _ | .int _ _ | .decimal _ _ | .double _ | .date _ | .stringList _ | .list _ | .map _
      | .opaque _ =>
        .error (.rejected "instance-output-kind")
    else .ok (some value)
  | _, _ => .error (.rejected "undeclared-output")

/-- The body is done: complete it, writing the output collection when every slot is filled. -/
def finish (ctx : Ctx) (loop : MultiInstance) (run : MultiInstanceRun) (state : State) : State :=
  let writes := if run.instances.all slotFilled then written ctx loop run.strings (run.instances.filterMap output?)
    else []
  state.signal (.complete run.occurrence .outgoing (.values writes) .outward)

def loopOf? (ctx : Ctx) (run : MultiInstanceRun) : Option MultiInstance :=
  ((ctx.program.element? run.element).bind (·.envelope?)).bind (·.multiInstance)

/-- The names an instance's completion leaves as result locals: an effect's result values, unless each fills an
output data item (`slotItem`). A Call's writes are its output mappings, which CIB performs on the instance execution
(`CallableElementActivityBehavior.java:132-139`), not results: an item-named target writes the instance's item local,
which the completion condition reads and the instance's end discards, as CIB's next `performInstance` or the body's
end does (`SequentialMultiInstanceActivityBehavior.java:53`, `ParallelMultiInstanceActivityBehavior.java:96`). -/
def resultNames (ctx : Ctx) (loop : MultiInstance) (run : MultiInstanceRun) (writes : List (String × Value)) :
    List String :=
  let mapped := ((ctx.program.element? run.element).bind (·.activity?)).any fun (_, payload) => payload.work.call?.isSome
  if (slotItem ctx loop).isNone && !mapped then writes.map (·.1) else []

/-- `Hooks.completeBody`: an idle body has nothing more to run. -/
def completeBody (ctx : Ctx) (_ : Header) (_ : Envelope) (loop : MultiInstance) (occurrence : Occurrence)
    (state : State) : Outcome :=
  match runOf? state occurrence.id with
  | none => .error (.semanticFailure .invariant "body-without-multi-instance")
  | some run => .ok (finish ctx loop run state)

/-- Whether the final completion evaluates the completion condition: BPMN 2.0.2 §13.3.7 evaluates on every completion;
CIB tests exhaustion first in sequential mode and the condition first in parallel mode (CIB-INT-0009,
`SequentialMultiInstanceActivityBehavior:53`, `ParallelMultiInstanceActivityBehavior:96`). -/
def evaluatesFinalCondition (ctx : Ctx) (loop : MultiInstance) : Bool :=
  match ctx.program.options.multiInstanceFinalBody, loop.mode with
  | .conditionEveryCompletion, .sequential => true
  | .conditionEveryCompletion, .parallel => true
  | .modeSpecific, .parallel => true
  | .modeSpecific, .sequential => false

/-- What a completion condition reads: the completing instance's scope occurrence, before it is left, so the item and
the instance's result locals are visible (BPMN 2.0.2 §13.3.7), and under `cibLocals` CIB's counters (CIB-INT-0018):
the instance's zero-based index; the count; the active instances, which CIB never lowers below
1 in sequential mode (`SequentialMultiInstanceActivityBehavior:41`); the completed ones, this one included. An item the
looping Scope declares is none of what BPMN 2.0.2 §13.3.7 lets the condition refer to, and the completed instance's is
disposed (§10.4.1), so its name is the variable outside the Scope (`State.outsideContext`). -/
def conditionContext (ctx : Ctx) (loop : MultiInstance) (run : MultiInstanceRun) (index : Nat) (scope : ScopeOccurrenceId)
    (state : State) : EvalContext :=
  let context := state.outsideContext ctx.program run.element scope
  let counters := counterLocals ctx (instanceCounts index ++ bodyCounts loop run.iterations.size run.completed)
  { context with variables := counters ++ context.variables }

/-- Whether the completion condition holds, read in the instance's scope occurrence before it is left. A result named
like a counter or the item, and in sequential mode an earlier instance's result this one did not overwrite, which CIB
keeps on the body, have no kernel reading. A failure fails the operation that reached it, so it follows the stimulus
table (`MultiInstanceActivityBehavior:157-162`). -/
def stops (ctx : Ctx) (loop : MultiInstance) (run : MultiInstanceRun) (index : Nat) (scope : ScopeOccurrenceId)
    (results : List String) (state : State) : Except Failure Bool :=
  match loop.completionCondition with
  | none => .ok false
  | some condition =>
    -- dynamic-only(extension CIB-LIM-0010): which names an earlier instance's result left depends on the run's effect results.
    if run.results.any (!results.contains ·) then .error (.unsupported "multiInstance.sequentialResultLeftover")
    else
      match ctx.evaluate (conditionContext ctx loop run index scope state) condition with
      | .value result => do
        match ← result.asBool with
        | some holds => .ok holds
        | none => .error (.rolledBack "multiInstance.completionNotBoolean")
      | .failure code => .error (.rolledBack code)
      | .unsupported code => .error (.unsupported code)
      | .request request => .error (.request request)

/-- The collection a sequential loop reads again before each later instance, under `CollectionRead.sequentialReread`:
CIB re-reads it in `complete`, before `performInstance` binds the next item (`SequentialMultiInstanceActivityBehavior
.java:56-58`); a cardinality loop has none. -/
def rereadCollection (ctx : Ctx) (loop : MultiInstance) : Option Expression :=
  match ctx.program.options.multiInstanceCollection, loop.count with
  | .entrySnapshot, _ => none
  | .sequentialReread, .collection items => if loop.mode == .sequential then some (collectionOf ctx loop items) else none
  | .sequentialReread, .cardinality _ => none
  | .sequentialReread, .countAndCollection _ _ => none
  | .sequentialReread, .absent => none

/-- The items the instance at `next` takes its item from: the entry snapshot, or under a re-read the current collection,
while the entry total stays and `run.members` keeps the entry members. CIB reads it in the body's execution, which
holds the item, `loopCounter` and the result locals of this and every earlier instance (`Sequential…:53`), so it is
read in the completing instance's scope occurrence before that is left, as the completion condition is. A value that is
no collection fails the operation (a `ClassCastException`, `MultiInstanceActivityBehavior.java:96-97`), as does one
shorter than `next + 1` (`getElementAtIndex`'s iterator, `:131-138`) and a failing JUEL read. -/
def nextItems (ctx : Ctx) (loop : MultiInstance) (run : MultiInstanceRun) (next : Nat) (scope : ScopeOccurrenceId)
    (results : List String) (state : State) : Except Failure (Array Value) :=
  match rereadCollection ctx loop with
  | none => .ok run.members
  | some read =>
    -- dynamic-only(extension CIB-LIM-0010): which names an earlier instance's result left on CIB's body depends on the run's effect results.
    if run.results.any (!results.contains ·) then .error (.unsupported "multiInstance.sequentialResultLeftover")
    else
      -- dynamic-only(extension CIB-LIM-0054): a removed or null collection leaves CIB's previous item in place
      -- (`MultiInstanceActivityBehavior.java:85-88`), a value the kernel does not reproduce.
      let removed : Except Failure (Array Value) := .error (.unsupported "multiInstance.collectionRemoved")
      match ctx.evaluate { state.outsideContext ctx.program run.element scope with domainChecked := false } read, read with
      | .unsupported code, _ => .error (.unsupported code)
      | .request request, _ => .error (.request request)
      | .failure "unknown-variable", .variable _ => removed
      | .failure code, _ => .error (.rolledBack code)
      | .value value, _ =>
        let read : Except Failure (Array Value) :=
          match collectionItems value with
          | none => .error (.rolledBack "multiInstance.notACollection")
          | some members =>
            if next < members.length then .ok members.toArray else .error (.rolledBack "multiInstance.collectionShortened")
        match value with
        | .null _ => removed
        | .bool _ | .int _ _ | .decimal _ _ | .double _ | .date _ | .string _ | .stringList _ | .list _ | .map _
        | .opaque _ => read

/-- What the completion of the instance at `index`, which ran in the scope occurrence `scope` with `writes` naming
`results` (`resultNames`), must pass before it counts, its slot's output (`submitted`) and the counters' names and values
(`multiInstance.resultShadowsInstance`), answering the output. An instance whose writes' offer interrupted the body
passes it too (`countOrCheck`), so a completion the count rejects or refuses stays so (the multi-instance semantics'
Interruption). -/
def checkInstance (ctx : Ctx) (loop : MultiInstance) (run : MultiInstanceRun) (index : Nat) (scope : ScopeOccurrenceId)
    (writes : List (String × Value)) (results : List String) (state : State) : Except Failure (Option Value) := do
  let output ← submitted ctx loop run writes
  let shadows := results.any fun name => multiInstanceCounterNames.contains name || some name == itemName ctx loop
  let intact := holdsCounts ctx (state.ownVariables run.scope) (bodyCounts loop run.iterations.size run.completed) &&
    holdsCounts ctx (state.ownVariables scope) (instanceCounts index)
  -- dynamic-only(extension CIB-LIM-0020): an effect result's names, and a write that reached a counter local, are the run's data. CIB's next
  -- read of a counter is typed (`MultiInstanceActivityBehavior:200-204`); the kernel decides no other value there.
  if shadows || !intact then .error (.unsupported "multiInstance.resultShadowsInstance")
  .ok output

/-- Count the instance at `index`, which ran in the scope occurrence `scope` and completed with `writes`: fill its slot,
evaluate the completion condition in its scope occurrence, leave it, then finish, close early or continue, updating
the body's counter locals first. -/
def countInstance (ctx : Ctx) (loop : MultiInstance) (run : MultiInstanceRun) (index : Nat) (scope : ScopeOccurrenceId)
    (writes : List (String × Value)) (state : State) : Outcome := do
  let results := resultNames ctx loop run writes
  let output ← checkInstance ctx loop run index scope writes results state
  let run := run.fill index output
  let exhausted := run.allEnded
  let stop ← if exhausted && !evaluatesFinalCondition ctx loop then .ok false
    else stops ctx loop run index scope results state
  let run := { run with results := if loop.mode == .sequential then (run.results ++ results).eraseDups else [] }
  -- CIB updates the body's counters before it decides whether to leave (`ParallelMultiInstanceActivityBehavior
  -- :84-87`, `SequentialMultiInstanceActivityBehavior:48-51`), and the body's compensation snapshot copies them as they
  -- then stand (`MultiInstanceActivityBehavior.java:172-175`), so every path writes them (#106); without counter
  -- locals there is no write.
  let left := setRun (state.leaveScope ctx.positionLe scope) run
  let counted := match counterLocals ctx (bodyCounts loop run.iterations.size run.completed) with
    | [] => left
    | counts => left.signal (.write run.scope counts { rule := .own, source := left.occurrenceSource run.occurrence })
  if stop || exhausted then .ok (finish ctx loop run counted)
  else
    let items ← nextItems ctx loop run (index + 1) scope results state
    let recorded := counted.recordWrites (openingFacts ctx loop items run counted)
    let priorities ← instancePriorities ctx loop items run recorded
    .ok (generate ctx loop items run priorities recorded)

/-- Stand the `asyncAfter` job of the instance at `index` (R-04), which completed as `activation` in the scope
occurrence `scope` with `writes`: its slot keeps both (`MultiInstanceRun.awaiting`) and the job's anchor opens in
`scope`, continuing into the body (`State.openInstanceAfterJob`), with the priority its creator evaluated in the
instance's scope occurrence (R-43). CIB counts the instance only when the job runs (`PvmAtomicOperationActivityEnd`
after `asyncAfter`), so nothing of the body changes before it. -/
def stand (run : MultiInstanceRun) (index : Nat) (scope : ScopeOccurrenceId) (kept : List (String × Value))
    (priority : Option Int) (state : State) : State :=
  ((setRun state { run with awaiting := run.awaiting.insert index kept }).openInstanceAfterJob state.logicalTimeMs priority
    run.element scope run.occurrence).1

/-- Count the instance (`countInstance`), or, for one whose writes' offer interrupted the body (`.interrupted`), only
check its completion (`checkInstance`), leaving the state as it was: the loop takes none of its continuation (the
multi-instance semantics' Interruption, CIB-INT-0042). -/
def countOrCheck (ctx : Ctx) (loop : MultiInstance) (run : MultiInstanceRun) (index : Nat) (scope : ScopeOccurrenceId)
    (writes : List (String × Value)) (completion : InstanceCompletion) (state : State) : Outcome :=
  match completion with
  | .counted => countInstance ctx loop run index scope writes state
  | .interrupted => (fun _ => state) <$> checkInstance ctx loop run index scope writes (resultNames ctx loop run writes) state

/-- `Hooks.instanceCompleted`: an instance of a loop marked `asyncAfter` stands its job (`stand`, R-04); the job's
anchor, completing in the instance's scope occurrence when the job runs, counts the instance with the writes its slot
kept; any other instance is counted at once (`countInstance`). Where its writes' offer interrupted the body
(`.interrupted`) each is only checked where it would be counted (`countOrCheck`): an `asyncAfter` instance's check is its
job's, which an interrupted body never runs. -/
def instanceCompleted (ctx : Ctx) (body : OccurrenceId) (occurrence : Occurrence) (writes : List (String × Value))
    (completion : InstanceCompletion) (state : State) : Outcome := do
  let some run := runOf? state body | .error (.semanticFailure .invariant "instance-without-multi-instance")
  let some loop := loopOf? ctx run | .error (.semanticFailure .invariant "instance-without-loop")
  let some index := run.activeIndex occurrence.scope
    | .error (.semanticFailure .invariant "instance-without-slot")
  if occurrence.role.isJob then
    let some kept := run.awaiting[index]? | .error (.semanticFailure .invariant "instance-anchor-not-awaiting")
    countOrCheck ctx loop run index occurrence.scope kept completion state
  else if loop.asyncAfter then
    match completion with
    | .interrupted => .ok state
    | .counted => do
      let priority ← jobPriority ctx (state.outsideContext ctx.program run.element occurrence.scope)
        (ctx.program.jobPrioritySource run.element true)
      .ok (stand run index occurrence.scope writes priority state)
  else countOrCheck ctx loop run index occurrence.scope writes completion state

/-- `Hooks.instanceEnded`: an instance left without completing, raised away from a body that stays. It has reached a
final state, so it is counted terminated (BPMN 2.0.2 Table 10.30) and the body finishes or begins its next instance as
after a completed one; the completion condition is evaluated only "every time an instance completes" (§13.3.7), and a
terminated instance has no output. -/
def instanceEnded (ctx : Ctx) (body : OccurrenceId) (occurrence : Occurrence) (state : State) : Outcome := do
  let some run := runOf? state body | .error (.semanticFailure .invariant "instance-without-multi-instance")
  let some loop := loopOf? ctx run | .error (.semanticFailure .invariant "instance-without-loop")
  let some index := run.activeIndex occurrence.scope
    | .error (.semanticFailure .invariant "instance-without-slot")
  let run := run.terminate index
  let left := setRun (state.leaveScope ctx.positionLe occurrence.scope) run
  if run.allEnded then .ok (finish ctx loop run left)
  else
    let items ← nextItems ctx loop run (index + 1) occurrence.scope [] state
    let recorded := left.recordWrites (openingFacts ctx loop items run left)
    let priorities ← instancePriorities ctx loop items run recorded
    .ok (generate ctx loop items run priorities recorded)

end Kernel.Feature.MultiInstance
