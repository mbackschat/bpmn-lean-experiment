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
another wrote while still open and completed before it, so such a pair is refused under every schedule (`openRead`,
`compensation.dependency.whileOpen`). What is left for the checks above are the reads one closure makes.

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
open Kernel.Admission.Flow.Level (Pairs inclusiveJoin firesAtRest parkedAt releasedBeside restAt restBeside)
open Kernel.Admission.Flow.Occurrences (anchorOf enclosingAcross passedBy)

/-- Whether `element` names a compensation handler. -/
def compensable (element : Element) : Bool :=
  !((element.envelope?.map (·.compensationHandlers)).getD []).isEmpty

/-- Whether `element` is a Multi-Instance Sub-Process or Transaction, whose body keeps its instances' records. -/
def multiInstanceScope (element : Element) : Bool :=
  element.scope?.isSome && ((element.envelope?).bind (·.multiInstance)).isSome

/-- A Multi-Instance Sub-Process without a handler of its own holding compensable work: each instance leaves one group
record of the records inside it (I9). -/
def group (program : Program) (element : Element) : Bool :=
  multiInstanceScope element && !compensable element && (program.interior element).any compensable

/-- The subjects of compensation records: the compensable elements, then the groups, each in program order. -/
def subjects (program : Program) : List Element :=
  program.elements.filter compensable ++ program.elements.filter (group program)

/-- Where `element`'s records are kept while a trigger may meet them: the nearest enclosing Scope that keeps records as
its children, one with a handler or a Multi-Instance body; `none` at the process level. -/
def home (program : Program) (element : Element) : Option ElementId :=
  ((ancestors program program.elements.length element.header.parent).find? fun scope =>
    compensable scope || multiInstanceScope scope).map (·.header.id)

/-- Whether one Compensation throw or Cancel End may compensate records of both subjects: a group's are found through
the records inside it. -/
def together (reading : Reading) (program : Program) (first second : Element) : Bool :=
  let covers (covered : List ElementId) (subject : Element) : Bool :=
    covered.contains subject.header.id ||
      (group program subject && (program.interior subject).any (covered.contains ·.header.id))
  (program.elements.filter reading.compensates).any fun thrower =>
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

/-- Whether `visit` fires a catch that leaves open what it catches beside: its host, or the Scope an Event Sub-Process starts in. -/
def leavesOpen (reading : Reading) (visit : Visit) : Bool :=
  (visitSubscription visit).isSome && !takesSubscription reading visit

/-- Whether one occurrence of `element` runs its work more than once, so that it stays open between two rounds or two instances. -/
def repeats (element : Element) : Bool :=
  element.envelope?.any fun envelope => envelope.multiInstance.isSome || envelope.standardLoop.isSome

/-- Whether an occurrence of `element` may rest: until an input, a write that releases it, or the end of the handlers it began. -/
def mayRest (reading : Reading) (program : Program) (element : Element) : Bool :=
  awaitsStimulus element || mayHold program element || reading.compensates element

/-- Whether `subject` may be open still once `closure` has run in it: something in it waits, which the closure began or which
rests beside a wait of it the closure ended, or that wait goes on beside what it caught, or comes again. -/
def mayStayOpen (reading : Reading) (program : Program) (beside : Option Pairs) (closure : Closure) (subject : Element) : Bool :=
  let id := subject.header.id
  let inside (element : Element) : Bool := element.header.id != id && liesWithin program element subject
  let upTo (element : Element) : Option (List ElementId) :=
    (enclosingAcross program element).map fun around => element.header.id :: around.takeWhile (· != id)
  let waits := program.elements.filter fun element => inside element && mayRest reading program element
  waits.any (closure.begun.contains ·.header.id) || closure.taken.any fun (visit, _) =>
    (waitOf program visit).any fun ended => inside ended && (leavesOpen reading visit || match upTo ended with
      | none => true
      | some around => program.elements.any (fun element => around.contains element.header.id && repeats element) ||
        waits.any fun wait => match upTo wait with
          | none => true
          | some over => around.any fun first => over.any fun second =>
            (first != second || ended.header.id == wait.header.id) && restAt beside first second)

/-- Two subjects one trigger may meet, of which the second may read what the first writes at `sites` before it completes. -/
structure OpenRead where
  writer : Element
  reader : Element
  sites : List ElementId

/-- Whether one run of a trigger may meet records of both subjects, side by side. -/
def mayMeet (reading : Reading) (program : Program) (first second : Element) : Bool :=
  !liesIn program first second.header.id && !liesIn program second first.header.id &&
    home program first == home program second && together reading program first second

/-- The pairs, a subject with itself included, whose second subject may run beside the first and reads a name written inside
it, or by the first itself in one of several rounds or as a boundary Event it goes on beside catches. -/
def openReads (reading : Reading) (program : Program) (beside : Option Pairs) : List OpenRead :=
  let all := subjects program
  all.flatMap fun writer =>
    let goesOn := (((writer.envelope?.map (·.boundaries)).getD []).filter (!·.interrupting)).foldl
      (fun found attached => found.union (reading.fires attached)) {}
    let own := if repeats writer then (subjectData program writer.header.id).writes else goesOn
    let written := (writer.header.id, own) ::
      (program.interior writer).map fun element => (element.header.id, (runData program element).writes)
    all.filterMap fun reader =>
      let reads := (subjectData program reader.header.id).reads
      let sites := (written.filter fun (_, writes) => reads.meets writes).map (·.1)
      if !sites.isEmpty && mayMeet reading program writer reader && openBeside program beside writer reader then
        some { writer, reader, sites }
      else none

/-- The first of `pairs` whose reader may read, and complete, while the writer is open after the write. `precedes` takes the
record that completed last for the dependent one, but §13.5.5 has the reader's handler complete before the writer's begins
whichever completed first, and an Activity may produce data while it runs (§10.4.1), so the two would run at once. The writer is
still open where it itself writes, where it may stay open after a closure that writes (`mayStayOpen`), or where that closure
also fires a catch outside it, beyond the input's own, on the way to the reader. No key of a record says what its subject read,
so admission refuses the pair, under every schedule. -/
def openRead (reading : Reading) (program : Program) (beside : Option Pairs) (pairs : List OpenRead) :
    Option (String × ElementId × List ElementId) :=
  if pairs.isEmpty then none
  else
    let walks := inputClosures reading program
    (pairs.find? fun pair =>
      let id := pair.writer.header.id
      let within := (pair.reader :: program.interior pair.reader).map (·.header.id)
      pair.sites.contains id || walks.any fun (begun, closure) =>
        let waited := closure.taken.filterMap fun (visit, _) => (waitOf program visit).map (visit, ·)
        let ran := pair.sites.any fun site => closure.completed.contains site || waited.any (·.2.header.id == site)
        !closure.checked || (ran && (mayStayOpen reading program beside closure pair.writer ||
          (within.any closure.completed.contains && waited.any fun (visit, ended) =>
            (ended.header.id == id || !liesWithin program ended pair.writer) && !(begun.map visitKey).contains (visitKey visit))))).map
      fun pair => ("compensation.dependency.whileOpen", pair.writer.header.id, [pair.reader.header.id])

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
  let early (_ : Unit) := openRead reading program beside (openReads reading program beside)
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

end Kernel.Admission.Flow.Order
