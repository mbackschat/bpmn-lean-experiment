module

public import Kernel.Admission.Flow.Concurrency

/-! # The compensation order of one closure's records

Under `BranchSchedule.orderInvariant` `Kernel.Feature.Compensation.completedBefore` orders two records completed in
one closure by the structural order of their subjects (`Kernel.structurallyBefore`), never by the order the closure ran
them in, which no input states (COMPENSATION-SEMANTICS-SPEC I1 (d), DC15 (c)). So admission refuses a model in which
one Compensation throw or Cancel End may meet two records of one closure whose order `precedes` needs and the
structural order cannot give: a subject that may complete again after itself in the closure it completed in
(`compensation.repeatsInClosure`), a sequential Multi-Instance Sub-Process whose instances may complete in one closure
(`compensation.sequentialInstancesInClosure`), and two dependent subjects that may complete in one closure unless one
completes after the other there and not the other way round, as the structural order has it
(`compensation.unorderedDependency`). Records of one closure that §13.5.5 leaves unordered, parallel instances and
independent subjects, stay admitted. This is a forward-compatible restriction: a later causal order may admit these
models by ordering their records within the closure.

A closure begins where an input begins one: the process starting, a waiting element completing, a boundary firing,
an Event Sub-Process starting, a variable command writing. Its walk completes a Scope or a Call only where something in
it ends (`Concurrency.closureOrder`), and goes on past every parked Inclusive join it may release
(`Concurrency.settledWalk`). What runs after a subject in its closure is more than what its completion begins: an Inclusive
join fires at rest, after all else the closure began, and again for a second token on the same flow (`laterThan`). Every walk these checks read is checked (`checkedWalk`): one the checker does not accept may
miss what completes, and no answer built on it is conservative, since a completion more can admit a pair as well as
refuse one, so a check that needs it refuses with `flow.concurrentInterference`, naming the element the walk starts from,
as the concurrency checks refuse a closure the checker does not accept.
-/

public section

namespace Kernel.Admission.Flow.Order

open Kernel.Admission.Flow
open Kernel.Admission.Flow.Concurrency
open Kernel.Admission.Flow.Level (Pairs inclusiveJoin parkedAt releasedBeside restAt restBeside)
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
the program holds an Inclusive join, and the reading whose parked joins it gives. The concurrency checks read a looser table,
the one their law states; here a join too many would refuse a loop whose rounds an input separates. -/
def exactly (reading : Reading) (program : Program) : Option Pairs × Reading :=
  let beside := if program.elements.any inclusiveJoin then restBeside program else none
  (beside, { reading with releases := releasedBeside program (parkedAt beside) })

/-- What each closure an input begins may complete, `none` for one the checker does not accept. -/
def completions (reading : Reading) (program : Program) : List (Option (List ElementId)) :=
  (inputClosures (exactly reading program).2 program).map fun (_, closure) => if closure.checked then some closure.completed else none

/-- Whether the Inclusive join `join` may fire for a token that rests beside the one that runs `subject` (`beside`): in some
level around both, two tokens may rest at once at what holds the one and at what holds the other. -/
def firesBeside (program : Program) (beside : Option Pairs) (subject join : Element) : Bool :=
  match enclosingAcross program subject, enclosingAcross program join with
  | some around, some other => (subject.header.id :: around).any fun first =>
      (join.header.id :: other).any fun second => first != second && restAt beside first second
  | none, _ | _, none => true

/-- All that may run after `subject` completed, in the closure it completed in, one of `closures`: what its completion begins
(`begunBy`), and what each Inclusive join runs that the closure fires for another token (`firesBeside`), the subject's own
way there included; `none` where the checker does not accept the walk. A join fires at rest, once nothing else the closure
began is left to run (`Kernel.Step.settle`), so what it runs comes after the subject, though no flow need lead there from it. -/
def laterThan (reading : Reading) (program : Program) (closures : List (List ElementId)) (beside : Option Pairs)
    (subject : Element) : Option Closure :=
  let joins := program.elements.filter fun join => inclusiveJoin join && firesBeside program beside subject join &&
    closures.any fun completed => completed.contains subject.header.id && completed.contains join.header.id
  let closure := settledWalk reading program [subject] (begunBy reading program subject ++ joins.map Visit.completes)
  if closure.checked then some closure else none

/-- The refusal of two subjects, `first` declared before `second`, when one trigger may meet their records completed
in one closure, `precedes` needs their order (a Sequence Flow path or a data dependency either way), and that one
completes after the other there and not the other way round is not what the structural order has. A walk the
checker does not accept refuses the pair once it depends on it. -/
def unorderedPair (reading : Reading) (program : Program)
    (sameClosure : ElementId → ElementId → Bool) (later : Element → Option Closure) (first second : Element) : Option (String × ElementId × List ElementId) :=
  let a := first.header.id
  let b := second.header.id
  if liesIn program first b || liesIn program second a || home program first != home program second ||
      !together reading program first second || !sameClosure a b then none
  else
    let dependent := flowReaches program [a] b || flowReaches program [b] a ||
      (subjectData program b).reads.meets (subjectData program a).writes ||
      (subjectData program a).reads.meets (subjectData program b).writes
    if !dependent then none
    else
      match later first, later second with
      | some afterFirst, some afterSecond =>
        let ab := afterFirst.completed.contains b && !passedBy reading program second first
        let ba := afterSecond.completed.contains a && !passedBy reading program first second
        if (ab && !ba && structurallyBefore program a b) || (ba && !ab && structurallyBefore program b a) then none
        else some ("compensation.unorderedDependency", a, [b])
      | none, _ => some ("flow.concurrentInterference", a, [b])
      | some _, none => some ("flow.concurrentInterference", a, [b])

/-- The first pair of `subjects` `unorderedPair` refuses. -/
def unorderedPairs (reading : Reading) (program : Program)
    (sameClosure : ElementId → ElementId → Bool) (later : Element → Option Closure) :
    List Element → Option (String × ElementId × List ElementId)
  | [] => none
  | first :: rest =>
    rest.findSome? (unorderedPair reading program sameClosure later first) <|>
      unorderedPairs reading program sameClosure later rest

/-- Under `BranchSchedule.orderInvariant`, the first refusal of a model whose records of one closure the structural
order cannot order where `precedes` needs it: its code, the subject it names and the other subject of a pair. -/
def unorderedRecords (reading : Reading) (program : Program) : Option (String × ElementId × List ElementId) :=
  match program.options.branchSchedule with
  | .declarationDepthFirst => none
  | .orderInvariant =>
    let (beside, reading) := exactly reading program
    let walks := inputClosures reading program
    match walks.findSome? fun (begun, closure) => if closure.checked then none else begun.head?.bind (anchorOf program) with
    | some element => some ("flow.concurrentInterference", element.header.id, [])
    | none =>
      let closures := walks.map (·.2.completed)
      let sameClosure (first second : ElementId) : Bool :=
        closures.any fun completed => completed.contains first && completed.contains second
      let ran := (subjects program).map fun subject => (subject.header.id, laterThan reading program closures beside subject)
      let later (subject : Element) : Option Closure := (ran.find? (·.1 == subject.header.id)).bind (·.2)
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
      alone <|> unorderedPairs reading program sameClosure later (subjects program)

end Kernel.Admission.Flow.Order
