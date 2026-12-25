module

public import Kernel.Admission.Flow.Concurrency

/-! # The compensation order of one closure's records

Under `BranchSchedule.orderInvariant` `Kernel.Feature.Compensation.completedBefore` orders two records completed in
one closure by the structural order of their subjects (`Kernel.structurallyBefore`), never by the order the closure ran
them in, which no input states (COMPENSATION-SEMANTICS-SPEC I1 (d), DC15 (c)). So these checks guarantee, for any two records
that one closure completes and one Compensation throw or Cancel End may meet:

1. Of two subjects, where the second really read a value the first wrote and nothing had replaced, in this closure or an
   earlier one, or a token went from the first to the second through Gateways and intermediate Events only (`flowReaches`), the
   structural order has the first before the second, so the second's handler finishes before the first's begins. What runs
   inside a subject counts as its own.
2. Of one subject, neither record came about because of the other: two tokens, or two instances of a parallel Multi-Instance
   Sub-Process, which §13.5.5 lets compensate in parallel, may leave records without an order.

What the checks cannot show to hold is refused: a subject that may complete again because it completed, or that may have read
what another occurrence of it wrote (`compensation.repeatsInClosure`), a sequential Multi-Instance Sub-Process whose
instances may complete in one closure (`compensation.sequentialInstancesInClosure`), and two dependent subjects unless the
structurally later one may follow the other and never the other way round (`compensation.unorderedDependency`). This is a
forward-compatible restriction: a later causal order may admit these models by ordering their records within the closure. No law
states the guarantee yet.

Records of two closures keep the order their inputs came in, under every schedule. That order is wrong where a subject read what
another wrote while still open and completed before it, so under every schedule a pair that may do so is refused unless the writer
is shown to complete with each such write (`openRead`, `compensation.dependency.whileOpen`). What is left for the checks above are
the reads one closure makes.

What may follow a subject (`laterThan`) has to hold all that might, since what it leaves out is taken never to come later. In the
closure that completes the subject a dependency has two times: before it completes, by what its own work sets off; and after it
completes, when a join fires too, which waits for the closure to rest and may fire again there.

A closure begins where an input begins one: the process starting, a waiting element completing, a boundary firing,
an Event Sub-Process starting, a variable command writing. Its walk completes a Scope or a Call only where something in
it ends (`Concurrency.closureOrder`), and goes on past every parked Inclusive join it may release
(`Concurrency.settledWalk`). Every walk these checks read is checked (`checkedWalk`): one the checker does not accept may miss
what completes, so a check that needs it refuses with `flow.concurrentInterference`, naming the element the walk starts from,
as the concurrency checks refuse a closure the checker does not accept.
-/

public section

namespace Kernel.Admission.Flow.Order

open Kernel.Admission.Flow
open Kernel.Admission.Flow.Concurrency
open Kernel.Admission.Flow.Level (Pairs inclusiveJoin firesAtRest parkedAt releasedBeside oneTokenAt restAt restBeside)
open Kernel.Admission.Flow.Occurrences (anchorOf enclosingAcross leadsTo passedBy)

/-- Whether `element` names a compensation handler. -/
def compensable (element : Element) : Bool :=
  !((element.envelope?.map (·.compensationHandlers)).getD []).isEmpty

/-- Whether `element` is a Multi-Instance Sub-Process or Transaction, whose body keeps its instances' records. -/
def multiInstanceScope (element : Element) : Bool :=
  element.scope?.isSome && ((element.envelope?).bind (·.multiInstance)).isSome

/-- Whether a completed `element` keeps the records inside it as the children of its own: a Scope with a handler, the body of a
Multi-Instance one (I9), and under `ImplicitCompensation.everySubProcess` every Sub-Process (I5). -/
def keepsRecords (program : Program) (element : Element) : Bool :=
  compensable element || multiInstanceScope element ||
    (element.scope?.isSome && program.options.implicitCompensation == .everySubProcess)

/-- A Sub-Process without a handler of its own that keeps the records of the compensable work it holds: it leaves them as one group
record, a Multi-Instance one for each instance. -/
def group (program : Program) (element : Element) : Bool :=
  keepsRecords program element && !compensable element && (program.interior element).any compensable

/-- The subjects of compensation records: the compensable elements, then the groups, each in program order. -/
def subjects (program : Program) : List Element :=
  program.elements.filter compensable ++ program.elements.filter (group program)

/-- Where `element`'s records are kept while a trigger may meet them: the nearest enclosing Scope that keeps records as its children
(`keepsRecords`) and is no Event Sub-Process, in which a throw also meets the records of the level around it (I2); `none` at the
process level. -/
def home (program : Program) (element : Element) : Option ElementId :=
  ((ancestors program program.elements.length element.header.parent).find? fun scope =>
    keepsRecords program scope && !((scope.scope?).bind fun (_, payload) => payload.kind.start?).isSome).map (·.header.id)

/-- Whether one Compensation throw or Cancel End may compensate records of both subjects: a group's are found through
the records inside it. `reaches` leaves out throwers. -/
def together (reading : Reading) (program : Program) (first second : Element) (reaches : Element → Bool := fun _ => true) : Bool :=
  let covers (covered : List ElementId) (subject : Element) : Bool :=
    covered.contains subject.header.id ||
      (group program subject && (program.interior subject).any (covered.contains ·.header.id))
  (program.elements.filter fun element => reading.compensates element && reaches element).any fun thrower =>
    let covered := (handlersOf reading program thrower).flatMap (subjectsOf program)
    covers covered first && covers covered second

/-- Whether `inner` lies in the Scope `outer`. -/
def liesIn (program : Program) (inner : Element) (outer : ElementId) : Bool :=
  (ancestors program program.elements.length inner.header.parent).any (·.header.id == outer)

/-- What the checks of this module walk with: where two tokens of one level may rest at once (`restBeside`), asked only where
the program holds an Inclusive join or keeps a record, and the reading whose parked joins it gives. The concurrency checks read a looser table,
the one their law states; here a join too many would refuse a loop whose rounds an input separates. The reading also has the names a
run chooses (`runNamed`, `carriesVariables`), which wake a Conditional too; the profiles those checks run under have none. -/
def exactly (reading : Reading) (program : Program) : Option Pairs × Reading :=
  let beside := if program.elements.any (fun element => inclusiveJoin element || compensable element) then restBeside program else none
  (beside, { reading with
    releases := releasedBeside program (parkedAt beside)
    writes := fun element => (reading.writes element).union { all := runNamed program element }
    fires := fun boundary => (reading.fires boundary).union { all := carriesVariables program boundary.subscription } })

/-- What each closure an input begins may complete, `none` for one the checker does not accept. -/
def completions (reading : Reading) (program : Program) : List (Option (List ElementId)) :=
  (inputClosures (exactly reading program).2 program).map fun (_, closure) => if closure.checked then some closure.completed else none

/-- Whether `other` may be open or parked beside an occurrence of `subject`, among the records one run of a trigger meets: in
some level around both, two tokens may rest at once (`beside`) at what holds the one and at what holds the other, or both at
one element, `subject` itself or a Scope around it inside the one that keeps its records (`home`). -/
def openBeside (program : Program) (beside : Option Pairs) (subject other : Element) : Bool :=
  match enclosingAcross program subject, enclosingAcross program other with
  | some around, some over =>
    let scopes := (ancestors program program.elements.length subject.header.parent).map (·.header.id)
    let inner := subject.header.id :: ((home program subject).map fun keeps => scopes.takeWhile (· != keeps)).getD scopes
    (subject.header.id :: around).any fun first => (other.header.id :: over).any fun second =>
      (first != second || inner.contains first) && restAt beside first second
  | none, _ | _, none => true

/-- Whether `element` lies in `subject`, in an instance its Call began too. -/
def liesWithin (program : Program) (element subject : Element) : Bool :=
  (enclosingAcross program element).all (·.contains subject.header.id)

/-- What `closures` begin at the elements `lies` accepts. -/
def begunAt (program : Program) (closures : List Closure) (lies : Element → Bool) : List Visit :=
  let found := (program.elements.filter lies).map (·.header.id)
  closures.flatMap fun closure => (closure.taken.map (·.1)).filter fun visit =>
    (anchorOf program visit).any (found.contains ·.header.id)

/-- All that may come about because `subject` ran in the closure that completed it, one of `walks`: what its completion begins
(`begunBy`), what its own work set off beside it before that, no wait its token has passed, and what each join runs that the closure fires beside it, the
subject's own way there included. A join fires once nothing else the closure began is left to run (`Kernel.Step.settle`), and
again for a second token on each of its flows, so what it runs comes after the subject though no flow need lead there from it;
`none` where the checker does not accept a walk. -/
def laterThan (reading : Reading) (program : Program) (walks : List Closure) (beside : Option Pairs) (subject : Element) :
    Option Closure :=
  let own := walks.filter (·.completed.contains subject.header.id)
  let joins := program.elements.filter fun join => firesAtRest join && own.any (·.completed.contains join.header.id) &&
    openBeside program beside subject join
  let within := checkedWalk reading program { closureOrder with ascendsInto := (· != subject.header.id) }
    (begunAt program own (liesWithin program · subject))
  let closure := settledWalk reading program [subject] (begunBy reading program subject ++ joins.map Visit.completes ++
    begunAt program [within] fun element => !liesWithin program element subject && openBeside program beside subject element)
  if within.checked && closure.checked then some closure else none

/-- The element whose wait `visit` may end, an Event Sub-Process for the Scope it starts in, whose own work it may cut short: none
for one that begins any other element, passes one, or completes one for what it holds. -/
def waitOf (program : Program) : Visit → Option Element
  | .completes element => if holdsWork element then none else some element
  | visit@(.fires _) | visit@(.released _) => anchorOf program visit
  | visit@(.enters element) => (visitSubscription visit).map fun _ => element
  | .passes _ => none

/-- Whether one occurrence of `element` runs its work more than once, so that it stays open between two rounds or two instances. -/
def repeats (element : Element) : Bool :=
  element.envelope?.any fun envelope => envelope.multiInstance.isSome || envelope.standardLoop.isSome

/-- Whether one run of a trigger may meet records of both subjects, side by side. -/
def mayMeet (reading : Reading) (program : Program) (first second : Element) : Bool :=
  !liesIn program first second.header.id && !liesIn program second first.header.id &&
    home program first == home program second && together reading program first second

/-- What an occurrence of `element` may write and stay open after: what a non-interrupting boundary Event of its catches, a User Task's
properties, which its entry writes (R-51), a worker's failed report (`reportsFailures`), and all it writes for a loop's rounds and for a
Call, whose outputs an Error or Escalation it passes on writes too (CIB-EXT-0034). -/
def earlyWrites (reading : Reading) (program : Program) (element : Element) : NameSet :=
  let passes := (element.activity?.any (·.2.work.call?.isSome)) && program.options.raisedCallOutputs != .none
  if repeats element || passes then (runData program element).writes
  else
    let properties := ((element.activity?.bind (·.2.work.user?)).map fun task => task.properties.map (·.target)).getD []
    (((element.envelope?.map (·.boundaries)).getD []).filter (!·.interrupting)).foldl
      (fun found attached => found.union (reading.fires attached)) { names := properties, all := reportsFailures program element }

/-- Whether `element` or a boundary Event of it leaves by a job, so that what comes after it waits for the job's run, or nothing does
and its Scope ends only then. -/
def defersLeave (element : Element) : Bool :=
  element.jobAfter || ((element.envelope?.map (·.boundaries)).getD []).any fun attached => attached.envelope.asyncBefore || attached.envelope.asyncAfter

/-- Whether a token surely runs through `element` in the closure that brings it there. All else may keep it: a wait for an input
or a host, an Activity that may wait Ready, a Scope or Call, a loop, a join, a job, and the end of the handlers a throw begins. -/
def runsThrough (reading : Reading) (program : Program) (element : Element) : Bool :=
  !awaitsStimulus element && !mayHold program element && !holdsWork element && !repeats element && !firesAtRest element &&
    !element.jobBefore && !defersLeave element && !reading.compensates element &&
    ((element.event?.bind (·.2.throw?)).bind Throw.effect?).isNone

/-- Whether `element` is a compensation handler of some element. -/
def handles (program : Program) (element : Element) : Bool :=
  program.elements.any fun subject => ((subject.envelope?.map (·.compensationHandlers)).getD []).contains element.header.id

/-- What may run inside `subject` while it is open: all of it but the compensation handlers and what lies in them, an Event Sub-Process
that is one included, where nothing inside begins them. They run once what they undo has completed, so its own never does. -/
def runsInside (reading : Reading) (program : Program) (subject : Element) : List Element :=
  let leaves (handlers : List ElementId) (element : Element) : Bool :=
    !handlers.any fun handler => handler == element.header.id || liesIn program element handler
  let inside := (program.interior subject).filter (leaves ((subject.envelope?.map (·.compensationHandlers)).getD []))
  if inside.any reading.compensates then inside
  else inside.filter (leaves ((inside.filter (handles program)).map (·.header.id)))

/-- Whether `writer` surely completes in the closure in which `site`, inside it, completes or a boundary Event of `site` fires: no
handlers run in it, no job stands where the token leaves (`defersLeave`), each level from `site` outward to `writer` holds one token and no Event Sub-Process, each Scope between them
runs once, and all the token may come to on its way out runs through. -/
def endsWith (reading : Reading) (program : Program) (writer site : Element) : Bool :=
  !(runsInside reading program writer).any reading.compensates &&
    (site :: (ancestors program program.elements.length site.header.parent).takeWhile (·.header.id != writer.header.id)).all fun inner =>
      let level := (program.siblings inner.header).filter (!handles program ·)
      !defersLeave inner && (inner.header.id == site.header.id || !repeats inner) && oneTokenAt program level &&
        level.all fun element => runsThrough reading program element || !leadsTo program inner element.header.id

/-- Whether `closure`, which `begun` begins, runs one of `sites` and also ends a wait that `outside` accepts, beyond the input's own. -/
def resumes (program : Program) (outside : Element → Bool) (sites : List ElementId) (begun : List Visit) (closure : Closure) : Bool :=
  let waited := closure.taken.filterMap fun (visit, _) => (waitOf program visit).map (visit, ·)
  (sites.any fun site => closure.completed.contains site || waited.any (·.2.header.id == site)) &&
    waited.any fun (visit, ended) => outside ended && !(begun.map visitKey).contains (visitKey visit)

/-- Whether one run of a trigger may meet the records of two instances of `subject` that ran beside each other. A throw or Cancel End
inside an instance meets its own only, but an Error that leaves it may compensate the Scopes around it (`Reading.exitCompensates`). -/
def besideItself (reading : Reading) (program : Program) (subject : Element) : Bool :=
  multiInstanceScope subject && reading.runsAtOnce subject && together reading program subject subject
    fun thrower => !liesIn program thrower subject.header.id || reading.exitCompensates thrower

/-- What an instance of the Multi-Instance Sub-Process `subject` may read of what the others see: what it maps and what runs in it, but
not the names its loop binds for it alone under the profile: a name the loop only mentions is a variable all share. The loop's count
and condition are none of an instance's. -/
def instanceReads (reading : Reading) (program : Program) (subject : Element) : NameSet :=
  let item := (subject.envelope?.bind (·.multiInstance)).bind (·.itemUnder program.options.multiInstanceBinding)
  let counters := if program.options.multiInstanceCounters == .cibLocals then multiInstanceCounterNames else []
  let reads := ((runsInside reading program subject).map fun element => (runData program element).reads).foldl NameSet.union {}
  (mappingReads ((subject.envelope?.map fun envelope => envelope.inputs ++ envelope.outputs).getD [])).union
    { reads with names := reads.names.filter fun name => item != some name && !counters.contains name }

/-- The first pair of subjects one trigger may meet and that may run beside each other, a subject with itself included, whose second
may read a value the first wrote, and complete, before the first's record exists. `precedes` takes the record that completed last for
the dependent one, but §13.5.5 has the reader's handler complete before the writer's begins whichever completed first, and an
Activity may produce data while it runs (§10.4.1), so the two would run at once. No key of a record says what its subject read, so
admission accepts a pair, under every schedule, only where each write the reader may read, the writer's own as it completes aside,
which its record goes with,

1. is none the writer or an element inside it makes while it stays open (`earlyWrites`),
2. has the writer complete in its closure (`endsWith`), and
3. has no closure that makes it end a wait outside the writer, beyond the input's own (`resumes`), and complete the reader.

Two instances of one parallel Sub-Process have no order as such, which §13.5.5 lets compensate in parallel. But what one runs may read
what an Activity in another wrote, so the two are a pair as any other (`besideItself`), each with a record for all it runs
(`instanceReads`). A wait of the other instance is outside the writer then, though of the same element. -/
def openRead (reading : Reading) (program : Program) (beside : Option Pairs) : Option (String × ElementId × List ElementId) :=
  let all := subjects program
  let walks : Thunk (List (List Visit × Closure)) := .mk fun _ => inputClosures reading program
  all.findSome? fun writer =>
    let id := writer.header.id
    let inside := runsInside reading program writer
    let within := (inside.map (earlyWrites reading program)).foldl NameSet.union {}
    let early := within.union (if repeats writer then (subjectData program id).writes else earlyWrites reading program writer)
    let sites := inside.map fun element => (element, (runData program element).writes)
    let opens (reads made : NameSet) (pair : Unit → Bool) (follows : Closure → List ElementId → List Visit → Bool) : Bool :=
      let written := (sites.filter fun (_, writes) => reads.meets writes).map (·.1)
      (reads.meets made || !written.isEmpty) && pair () &&
        (reads.meets made || written.any (!endsWith reading program writer ·) || walks.get.any fun (begun, closure) =>
          !closure.checked || follows closure (written.map (·.header.id)) begun)
    let byJob := ((writer.envelope?).bind (·.multiInstance)).any (·.asyncAfter)
    if opens (instanceReads reading program writer) (if byJob then early else within) (fun _ => besideItself reading program writer)
        fun closure written begun => resumes program (fun _ => true) written begun closure then
      some ("compensation.dependency.whileOpen", id, [id])
    else
      let outside (ended : Element) : Bool := ended.header.id == id || !liesWithin program ended writer
      (all.find? fun reader => opens (subjectData program reader.header.id).reads early
          (fun _ => mayMeet reading program writer reader && openBeside program beside writer reader)
          fun closure written begun => closure.completed.contains reader.header.id && resumes program outside written begun closure).map
        fun reader => ("compensation.dependency.whileOpen", id, [reader.header.id])

/-- Whether `reader` reads a name `writer` may write, §13.5.5's data dependency. -/
def readsFrom (program : Program) (reader writer : Element) : Bool :=
  (subjectData program reader.header.id).reads.meets (subjectData program writer.header.id).writes

/-- The refusal of two subjects, `first` declared before `second`, when one trigger may meet their records completed in one
closure and `precedes` needs their order (a Sequence Flow path or a data dependency either way), unless the one the structural
order has later may follow the other there and the other never follows it (`later`). A walk the checker does not accept refuses
the pair once it depends on it. -/
def unorderedPair (reading : Reading) (program : Program) (sameClosure : ElementId → ElementId → Bool)
    (later : Element → Option Closure) (first second : Element) : Option (String × ElementId × List ElementId) :=
  let a := first.header.id
  let b := second.header.id
  if !mayMeet reading program first second || !sameClosure a b then none
  else if !(flowReaches program [a] b || flowReaches program [b] a || readsFrom program second first ||
      readsFrom program first second) then none
  else
    let unordered := some ("compensation.unorderedDependency", a, [b])
    let checked (before after : Element) : Option (String × ElementId × List ElementId) :=
      let follows (closure : Closure) (one other : Element) : Bool :=
        closure.completed.contains one.header.id && !passedBy reading program one other
      match later before, later after with
      | some forward, some back => if follows forward after before && !follows back before after then none else unordered
      | none, _ | _, none => some ("flow.concurrentInterference", a, [b])
    if structurallyBefore program a b then checked first second
    else if structurallyBefore program b a then checked second first
    else unordered

/-- The first pair of `subjects` `unorderedPair` refuses. -/
def unorderedPairs (reading : Reading) (program : Program) (sameClosure : ElementId → ElementId → Bool)
    (later : Element → Option Closure) : List Element → Option (String × ElementId × List ElementId)
  | [] => none
  | first :: rest =>
    rest.findSome? (unorderedPair reading program sameClosure later first) <|>
      unorderedPairs reading program sameClosure later rest

/-- The first refusal of a model whose records `precedes` cannot order as §13.5.5 asks: a value read from work still open
(`openRead`), and, under `BranchSchedule.orderInvariant`, records of one closure the structural order cannot order. It gives its
code, the subject it names and the other subject of a pair. -/
def unorderedRecords (reading : Reading) (program : Program) : Option (String × ElementId × List ElementId) :=
  let (beside, reading) := exactly reading program
  let early (_ : Unit) := openRead reading program beside
  match program.options.branchSchedule with
  | .declarationDepthFirst => early ()
  | .orderInvariant =>
    let walks := inputClosures reading program
    match walks.findSome? fun (begun, closure) => if closure.checked then none else begun.head?.bind (anchorOf program) with
    | some element => some ("flow.concurrentInterference", element.header.id, [])
    | none =>
      let closures := walks.map (·.2)
      let sameClosure (first second : ElementId) : Bool :=
        closures.any fun closure => closure.completed.contains first && closure.completed.contains second
      let once (walk : Element → Option Closure) : List (ElementId × Thunk (Option Closure)) :=
        (subjects program).map fun subject => (subject.header.id, .mk fun _ => walk subject)
      let laters := once (laterThan reading program closures beside)
      let later (subject : Element) : Option Closure := (laters.find? (·.1 == subject.header.id)).bind (·.2.get)
      let sequential (subject : Element) : Option (String × ElementId × List ElementId) :=
        if multiInstanceScope subject && reading.nextInstance subject &&
            (instanceClosure reading program subject).completes then
          some ("compensation.sequentialInstancesInClosure", subject.header.id, [])
        else none
      let alone := (subjects program).findSome? fun subject =>
        if !endsAlone subject then
          match later subject with
          | none => some ("flow.concurrentInterference", subject.header.id, [])
          | some after =>
            if after.begun.contains subject.header.id && after.completed.contains subject.header.id then
              some ("compensation.repeatsInClosure", subject.header.id, [])
            else sequential subject
        else sequential subject
      alone <|> unorderedPairs reading program sameClosure later (subjects program) <|> early ()

/-- BPMN 2.0.2 §13.5.5: "If a Sub-Process A has a boundary Event connected to Activity B, then compensation of B MUST be
performed before compensation of A if that particular Event occurred." Compensation orders B's handler first whenever a
path (`flowReaches`) leads from a boundary of A to B, but B's record shows only that B completed, so it shows the Event
occurred only when every path into B starts at a boundary of A. A path's origin is the element or boundary Event it
starts at, one that `transits` does not pass; a B whose origins include a boundary of A and anything else is refused, since its
record cannot show which arrival it stems from. Either may be compensable or a `group`, which leaves a record too. So is
a B that a boundary of an A leads to which may run again (`beginsOnce`): the Event occurred in one round of A, and B's record does not
show in which. -/
def boundaryDependency (program : Program) (header : Header) : Option String :=
  let origins := (program.elements.flatMap fun element =>
      element.header.id :: ((element.envelope?.map fun envelope => envelope.boundaries.map (·.id)).getD [])).filter
    fun id => !transits program id && flowReaches program [id] header.id
  let hosts := origins.map fun origin => (program.boundary? origin).map (·.1.header.id)
  let records (id : ElementId) : Bool := (program.element? id).any fun element => compensable element || group program element
  if hosts.any (fun host => host.any fun id => records id && (!beginsOnce program id || hosts.any (· != host))) && records header.id then
    some "compensation.dependency.boundary"
  else none

end Kernel.Admission.Flow.Order
