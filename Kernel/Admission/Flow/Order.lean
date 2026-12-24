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
it ends (`closureOrder`). Every walk these checks read is checked (`checkedWalk`): one the checker does not accept may
miss what completes, and no answer built on it is conservative, since a completion more can admit a pair as well as
refuse one, so a check that needs it refuses with `flow.concurrentInterference`, naming the element the walk starts from,
as the concurrency checks refuse a closure the checker does not accept.
-/

public section

namespace Kernel.Admission.Flow.Order

open Kernel.Admission.Flow
open Kernel.Admission.Flow.Concurrency
open Kernel.Admission.Flow.Occurrences (anchorOf passedBy)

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

/-- The visits an input may begin a closure with, each beside the element it begins at: a root start, with the root
level's Conditional Event Sub-Processes its entry arms (`startEntered`), a waiting element's completion, an Event
Sub-Process start, a boundary's firing other than a Compensation start's, and a variable command, whose one write may
resume every Conditional subscription and release every held occurrence together. -/
def closureStarts (reading : Reading) (program : Program) : List (Element × List Visit) :=
  let written := writeWakes program { all := true }
  let command := ((written.head?.bind (anchorOf program)).map (·, written)).toList
  command ++ program.elements.flatMap fun element =>
    let eventSubProcess := ((element.scope?).bind fun (_, payload) => payload.kind.start?).isSome
    let root := element.header.parent.isNone && element.incoming.isEmpty && !eventSubProcess &&
      !element.isCompensationActivity
    ((if root || eventSubProcess then
        [if element.start?.isSome then startEntered program element else [Visit.enters element]] else []) ++
      (if awaitsStimulus element then [[Visit.completes element]] else []) ++
      ((((element.envelope?.map (·.boundaries)).getD []).filter (!reading.compensationStart ·.subscription)).map
        fun boundary => [Visit.fires boundary])).map (element, ·)

/-- Whether `element` holds work of its own that its completion waits for: a Scope's children or a Call's called
instance. -/
def holdsWork (element : Element) : Bool :=
  element.scope?.isSome || (element.activity?.bind fun (_, payload) => payload.work.call?).isSome

/-- The walk of one closure: it stops where an element waits and at every Scope and Call, which it completes where a
token inside ends (`ascends`), whatever moved that token: the closure's own entry, or a Signal, a write or a raise that
resumed what waited there. So `completed` names what the closure completes, never what it only enters. -/
def closureOrder : Walk := { stop := fun element => awaitsStimulus element || holdsWork element, ascends := true }

/-- What runs after `element` completes, in the closure it completed in; `none` where the checker does not accept the
walk. -/
def following (reading : Reading) (program : Program) (element : Element) : Option Closure :=
  let closure := checkedWalk reading program closureOrder (after reading program closureOrder element)
  if closure.checked then some closure else none

/-- The refusal of two subjects, `first` declared before `second`, when one trigger may meet their records completed
in one closure, `precedes` needs their order (a Sequence Flow path or a data dependency either way), and that one
completes after the other there and not the other way round is not what the structural order has. A walk the
checker does not accept refuses the pair once it depends on it. -/
def unorderedPair (reading : Reading) (program : Program)
    (sameClosure : ElementId → ElementId → Bool) (first second : Element) : Option (String × ElementId × List ElementId) :=
  let a := first.header.id
  let b := second.header.id
  let enclosing (inner outer : Element) : Bool :=
    (ancestors program program.elements.length inner.header.parent).any (·.header.id == outer.header.id)
  if enclosing first second || enclosing second first || home program first != home program second ||
      !together reading program first second || !sameClosure a b then none
  else
    let dependent := flowReaches program [a] b || flowReaches program [b] a ||
      (subjectData program b).reads.meets (subjectData program a).writes ||
      (subjectData program a).reads.meets (subjectData program b).writes
    if !dependent then none
    else
      match following reading program first, following reading program second with
      | some afterFirst, some afterSecond =>
        let ab := afterFirst.completed.contains b && !passedBy reading program second first
        let ba := afterSecond.completed.contains a && !passedBy reading program first second
        if (ab && !ba && structurallyBefore program a b) || (ba && !ab && structurallyBefore program b a) then none
        else some ("compensation.unorderedDependency", a, [b])
      | none, _ => some ("flow.concurrentInterference", a, [b])
      | some _, none => some ("flow.concurrentInterference", a, [b])

/-- The first pair of `subjects` `unorderedPair` refuses. -/
def unorderedPairs (reading : Reading) (program : Program)
    (sameClosure : ElementId → ElementId → Bool) : List Element → Option (String × ElementId × List ElementId)
  | [] => none
  | first :: rest =>
    rest.findSome? (unorderedPair reading program sameClosure first) <|>
      unorderedPairs reading program sameClosure rest

/-- Under `BranchSchedule.orderInvariant`, the first refusal of a model whose records of one closure the structural
order cannot order where `precedes` needs it: its code, the subject it names and the other subject of a pair. -/
def unorderedRecords (reading : Reading) (program : Program) : Option (String × ElementId × List ElementId) :=
  match program.options.branchSchedule with
  | .declarationDepthFirst => none
  | .orderInvariant =>
    let walks := (closureStarts reading program).map fun (element, begun) =>
      (element, checkedWalk reading program closureOrder begun)
    match (walks.find? (!·.2.checked)).map (·.1) with
    | some element => some ("flow.concurrentInterference", element.header.id, [])
    | none =>
      let closures := walks.map (·.2.completed)
      let sameClosure (first second : ElementId) : Bool :=
        closures.any fun completed => completed.contains first && completed.contains second
      let sequential (subject : Element) : Option (String × ElementId × List ElementId) :=
        if multiInstanceScope subject && reading.nextInstance subject &&
            (instanceClosure reading program subject).completes then
          some ("compensation.sequentialInstancesInClosure", subject.header.id, [])
        else none
      let alone := (subjects program).findSome? fun subject =>
        if !awaitsStimulus subject then
          match following reading program subject with
          | none => some ("flow.concurrentInterference", subject.header.id, [])
          | some after =>
            if after.begun.contains subject.header.id && after.completed.contains subject.header.id then
              some ("compensation.repeatsInClosure", subject.header.id, [])
            else sequential subject
        else sequential subject
      alone <|> unorderedPairs reading program sameClosure (subjects program)

end Kernel.Admission.Flow.Order
