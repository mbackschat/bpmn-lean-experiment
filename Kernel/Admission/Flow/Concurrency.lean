module

public import Kernel.Admission.Flow.Occurrences

/-! # Order invariance of concurrent branches and instances

Under `BranchSchedule.orderInvariant` a closure takes its queued tokens first in, first out, and BPMN 2.0.2 lets the
branches of a split and the instances of a parallel Multi-Instance Activity interleave in any order (Table 13.1,
§13.3.1, §13.3.7). These checks compare the closures `Kernel.Admission.Flow.closureWalk` finds for them and refuse a
model whose committed result would depend on that order: `flow.concurrentWrite` and `flow.concurrentInterference` for
a split's branches and for the units one element's run fans out to (`fanOutConflict`), and the `races`
`Kernel.Admission.MultiInstance.concurrentInstances` reads for instances. A unit's write against another's opening or
ending of a Conditional subscription is a race too, since nothing orders the two (CIB-OP-0016).
-/

public section

namespace Kernel.Admission.Flow.Concurrency

open Kernel.Admission.Flow Kernel.Admission.Flow.Level Kernel.Admission.Flow.Occurrences

/-- A unit's walk to its next wait, passing every join (#162) except `join`, the Parallel join closing the block the
unit is a branch of or holds its resumption in two regions of (#163, `closingJoin`). It ascends into the completion of
every Scope and Call but `shared`, those enclosing both units compared (`enclosingAcross`), which complete only after
both: a unit may resume the last wait of a Scope that stood before the closure, which then completes beside the other. -/
def stoppingAt (join : Option ElementId) (shared : List ElementId) (mayWait : Element → Bool := fun _ => true) : Walk :=
  { stop := fun element => awaitsStimulus element || join.any (· == element.header.id), ascends := true
    ascendsInto := (!shared.contains ·), mayWait }

/-- Whether a walk may have gone on in another occurrence of what holds its first visit: it resumed a subscription by a Signal
or a write, or released a held occurrence, any of which may stand anywhere in the instance. Everything else a walk takes lies
in the occurrences around its first visit or in ones it began. -/
def wanders (closure : Closure) : Bool :=
  closure.uses.any (·.tag != .compensates) || closure.taken.any fun taken => taken.1 matches .released _

/-- The walk of a unit that one occurrence of each holder it shares with the unit beside it holds where it starts, and of those
holders the ones that hold it whatever else is open (`lasting`). -/
structure Holding where
  walk : Walk
  sure : List ElementId

/-- The holding of what `element` begins below `shared`, up to the join `join` closing its block (`stoppingAt`). -/
def holding (reading : Reading) (program : Program) (element : Option Element) (shared : List ElementId)
    (join : Option ElementId := none) : Holding :=
  { walk := stoppingAt join shared, sure := lasting reading program element shared }

/-- A unit's walk from `begun` below the holders it shares. One that wanders (`wanders`), or whose unit had `wandered` before,
may complete another occurrence of a holder, which does not wait for the unit beside it, so it stops below the sure ones
alone. -/
def heldWalk (reading : Reading) (program : Program) (unit : Holding) (begun : List Visit) (wandered : Bool := false) : Closure :=
  let found := checkedWalk reading program unit.walk begun
  if wandered || wanders found then
    checkedWalk reading program { unit.walk with ascendsInto := (!unit.sure.contains ·) } begun
  else found

/-- Whether `root`'s interior, across Call boundaries, holds `id`, or `removesChecked` cannot settle it: where the
elements are declared, which the handlers a throw in `root` begins elsewhere (`mayRemove`) do not change. -/
def encompasses (program : Program) (root id : ElementId) : Bool :=
  (removesChecked program { source := root, root := some root, inclusive := false } id).getD true

/-- Whether `use` and what `other` does to the same standing thing leave a different result in each order. The table, over
the subscriptions that hang on an element and an Activity's compensation records alike: a use conflicts with the thing's
opening, with its ending and, when either of the two takes it, with another use. Beginning an element opens what hangs on
it, and completing the Activity or Scope it hangs on ends it; completing an Activity opens its record, as completing a
Scope around it does, which hands the record up (BPMN 2.0.2 §13.5.5). Two openings, two endings and an opening beside an
ending never conflict, since neither unit acts on what the other leaves. A write against a Conditional subscription's
opening or ending is a race of names instead (`Footprint.races`, `closureWalk`), since the condition still holds for a
subscription that opens after the write. The ending by removal is `interferes`'. -/
def contends (program : Program) (use : Use) (other : Closure) : Bool :=
  (other.uses.any fun found => (found.tag == .compensates) == (use.tag == .compensates) && found.id == use.id &&
      (found.takes || use.takes)) ||
    match use.tag with
    | .signals => other.begun.contains use.id ||
        ((program.element? use.id).any (·.envelope?.isSome) && other.completed.contains use.id)
    | .writes => false
    | .compensates => other.completed.any fun id => id == use.id || encompasses program id use.id

/-- Whether a broadcast of `thrown` surely resumes an open subscription to `caught`, where `sameSignal` asks whether it
may: both name one `signalRef`. Two Signals that name none, or whose name an expression states (`SignalNames.addresses`),
may be one Signal or two. -/
def surelyHeard (program : Program) (thrown caught : SignalTrigger) : Bool :=
  match program.options.signalNames with
  | .identifier => thrown.signalRef.isSome && thrown.signalRef == caught.signalRef
  | .addresses => false

/-- What a broadcast of `signal` leaves standing no longer: the catch, its Event-Based Gateway or the interrupted host of
every subscription in the program that surely hears it (`surelyHeard`), called instances included, since the broadcast
resumes them all before any token moves (BPMN 2.0.2 §10.5.1). An Event Sub-Process start leaves the Scope it hangs on
standing, and a boundary that does not interrupt its host. -/
def takenBy (reading : Reading) (program : Program) : Option SignalTrigger → List ElementId
  | none => []
  | some signal =>
    ((program.elements.flatMap (catching fun subscription =>
        (triggerView subscription.trigger).signal.any (surelyHeard program signal))).filter fun visit =>
      !(visit matches .enters _) && takesSubscription reading visit).flatMap (anchors program)

/-- `unit`, which a broadcast starts that took `taken` (`takenBy`): a later throw of the unit takes one of those only
where a unit of this closure opened it again, which is that unit's own conflict with the throw (`contends`), so against
another throw the use takes nothing. -/
def startedBy (taken : List ElementId) (unit : Closure) : Closure :=
  { unit with uses := unit.uses.map fun use =>
      if use.tag != .compensates && taken.contains use.id then { use with takes := false } else use }

/-- Whether `own` acts on work of `other` or on a thing both act on, so their order decides what is left: it removes a
region holding an element `other` begins or completes outside the called instances its own Calls start (`exposed`) or a standing thing
`other` uses, or ends a compensation handler that may hold one (`handlersEnded`), or uses a standing thing `other` opens,
ends or takes (`contends`). A removal that ends a Conditional subscription against `other`'s write is a race, not this
(`closureWalk`). -/
def interferes (reading : Reading) (program : Program) (own other : Closure) : Bool :=
  own.withdraws.any (fun withdrawal =>
      let handlers := handlersEnded reading program withdrawal
      other.exposed.any (mayRemove program withdrawal handlers) ||
        other.uses.any (mayRemove program withdrawal handlers ·.id)) ||
    own.uses.any (contends program · other)

/-- What two closures that may run in either order would answer differently: a name one writes and the other reads or
writes, opening or ending a Conditional subscription counting as reading its condition's names (`closureWalk`;
`flow.concurrentWrite`), or work one acts on that the other begins or completes (`flow.concurrentInterference`). A
closure the checker did not accept (`checkedWalk`) may hold work its walk missed, so it counts as interfering. -/
def conflict (reading : Reading) (program : Program) (own other : Closure) : Option String :=
  if !own.checked || !other.checked then some "flow.concurrentInterference"
  else if own.footprint.races other.footprint then some "flow.concurrentWrite"
  else if interferes reading program own other || interferes reading program other own then some "flow.concurrentInterference"
  else none

/-- The first conflict (`conflict`) of `own` with one of `others`, branches one closure begins together, in that closure
or in the one a later Signal broadcast starts by resuming a subscription each left open, which it resumes in the order
this closure opened them; both as `unit` goes, which stops at the join closing the block they are the branches of. -/
def branchesAgainst (reading : Reading) (program : Program) (unit : Holding) (own : Closure) (others : List Closure) :
    Option String :=
  others.findSome? (conflict reading program own) <|> others.findSome? fun other =>
    (broadcasts program (own.wakes ++ other.wakes)).findSome? fun (signal, batch) =>
      let joins (visit : Visit) : Bool := batch.any (visitKey · == visitKey visit)
      let (ours, theirs) := (own.wakes.filter joins, other.wakes.filter joins)
      let taken := takenBy reading program (some signal)
      let wake (path : Closure) (visits : List Visit) : Closure :=
        startedBy taken (heldWalk reading program unit visits (wanders path))
      if ours.isEmpty || theirs.isEmpty then none else conflict reading program (wake own ours) (wake other theirs)

/-! ## Fan-outs of one element's run

Besides a split's branches and a loop's instances, one element's run may queue several units of work that the closure
then runs in an order no input states: the resumptions a Signal throw fires beside its thrower's continuation, the
catcher of an intermediate or end Escalation beside its thrower, the Conditional items a write makes true beside its
writer, and the compensation handlers one trigger begins together. One check per mechanism compares the units with
`conflict`; a unit is the closure walk from where it starts, and a continuation ascends, since a token that ends its
Scope lets the Scope complete beside the other units (`Step.settle` completes idle scopes only after every signal and
token). -/

/-- The anchor of the subscription `visit` resumes and the Scopes enclosing it, innermost first: where a block's region
may hold it (`crossJoin`). -/
def placeOf (program : Program) (visit : Visit) : List ElementId :=
  ((anchorOf program visit).map fun anchor =>
    anchor.header.id :: (ancestors program program.elements.length anchor.header.parent).map (·.header.id)).getD []

/-- The join closing a block whose distinct regions hold the anchors of `left` and `right` (`crossJoin`, #163), where
their two paths stop. -/
def joinBetween (program : Program) (left right : Visit) : Option ElementId :=
  crossJoin program (placeOf program left) (placeOf program right)

/-- Whether one occurrence of a path meets another in occurrences of `holder` of their own: it may remove the holder, or
act on a standing thing as the other does (`contends`), but for the records in the holder, each occurrence's own. -/
def meetsSibling (reading : Reading) (program : Program) (holder : ElementId) (path : Closure) : Bool :=
  path.withdraws.any (fun withdrawal => mayRemove program withdrawal (handlersEnded reading program withdrawal) holder) ||
    path.uses.any fun use => !(use.tag == .compensates && encompasses program holder use.id) && contends program use path

/-- A path against a second occurrence of itself that the elements `held` tell apart: one occurrence's path may not
write a name, nor remove an element holding the other occurrence, nor meet it at a standing thing where a holder is
`twice` open at once (`meetsSibling`). -/
def againstHolders (reading : Reading) (program : Program) (held : List ElementId) (twice : ElementId → Bool) (wake : Closure) : Option String :=
  if held.isEmpty then none
  else if !wake.checked then some "flow.concurrentInterference"
  else if wake.footprint.races wake.footprint then some "flow.concurrentWrite"
  else if wake.withdraws.any (fun withdrawal => held.any (mayRemove program withdrawal (handlersEnded reading program withdrawal))) ||
      held.any (fun id => twice id && meetsSibling reading program id wake) then
    some "flow.concurrentInterference"
  else none

/-- Under `BranchSchedule.orderInvariant`, the branches of a split may not conflict (`conflict`) in the closure that
begins them, nor in the one a later Signal broadcast starts by resuming a subscription each branch left open, which it
resumes in the order this closure opened them: BPMN 2.0.2 lets concurrent branches interleave in any order (Table 13.1,
§13.3.1), so a value, a removal, a resumption or a record would depend on the closure's order, which no input states
(issue #81). CIB runs the first-declared branch first (CIB-OP-0016), the profile option `declarationDepthFirst`
(PC-BASIC-03). A split is a Parallel or Inclusive Gateway, or any element or Boundary Event with several outgoing
flows. A forward-compatible restriction, and a conservative one: a branch counts what its elements write
(`Reading.writes`), what the catchers, handlers and Signal and Conditional catches it may resume in the closure do, and
a loop that may run no instance as completing (issue #99); a Call's output mappings count as written even when the
called instance waits, and a JUEL text as reading every name; any raise may meet any catcher around it, any Signal
throw any Signal subscription and any Compensation throw any record in its Scope; a later profile may take the
interleaving as a choice input instead. A branch runs to its next wait through every join (#162), except the Parallel
join closing the block its split begins (`sourceBlock`, #163), which orders the work after it after every branch; past
any other join the work two branches reach counts in both and is held against itself. A branch that opens or ends a
Conditional subscription, by beginning, completing or removing what holds it, reads its condition's names
(`closureWalk`), so a write of another branch on either side of that lifetime is refused, value-blind. Not counted: what
an element it stops at evaluates besides its input mappings, its Multi-Instance definition and the conditions of the
subscriptions it opens. -/
def concurrentBranches (reading : Reading) (program : Program) (flow : Flow) : Option String :=
  match program.options.branchSchedule with
  | .declarationDepthFirst => none
  | .orderInvariant =>
    let concurrent := ((program.element? flow.source).bind (·.gateway?)).all fun (_, payload) =>
      (routing payload).concurrent
    let origin := program.element? flow.source <|> (program.boundary? flow.source).map (·.1)
    let unit := holding reading program origin (sharedBy program origin origin) ((sourceBlock program flow.source).map (·.1))
    let branch (start : FlowId) : Closure :=
      heldWalk reading program { unit with walk := { unit.walk with mayWait := heldBeside reading program flow.source } }
        ((flowTargets program [start]).map Visit.enters)
    if !concurrent then none
    else branchesAgainst reading program unit (branch flow.id)
      (((leaving program flow.source).filter (· != flow.id)).map branch)

/-- The walk of a catcher's or an arming's path, stopping where it waits and passing every join, beside a unit from `other`
in the same occurrence of what encloses both, until it wanders (`heldWalk`). -/
def pathOf (reading : Reading) (program : Program) (visit : Visit) (other : Option Element) : Closure :=
  let anchor := anchorOf program visit
  heldWalk reading program (holding reading program anchor (sharedBy program anchor other)) [visit]

/-- The walk of a resumption's path beside a unit from `other`, whichever occurrences the two run in: it ascends into the
completion of every Scope and Call but those surely holding both (`jointly`). -/
def pathBeside (reading : Reading) (program : Program) (visit : Visit) (other : Option Element)
    (join : Option ElementId := none) : Closure :=
  checkedWalk reading program (stoppingAt join (jointly reading program (anchorOf program visit) other)) [visit]

/-- A resumption against itself, when its subscription may be open twice at once (`holders`, `againstHolders`), along a
path that ascends into the completion of every Scope and Call but those that hold both occurrences (`sharedBy`,
`heldTwice`, #194): a holder of one may complete in this closure beside the other occurrence's, while one holding both
completes only after both. Two tokens that wait at one anchor in one occurrence of its level (`arrivesTwice`) run one path
twice with nothing to tell them apart, so it is held against itself as a pair (`conflict`): what one writes, the other may
read before or after. A looping Activity's boundary hangs on its body and a Scope's Event Sub-Process start on the Scope,
so only a catch and a host that runs no loop wait twice there. A release resumes an occurrence, not a subscription, so two
held occurrences of one element may stand together too (`heldAgain`). -/
def againstItself (reading : Reading) (program : Program) (visit : Visit) (taken : List ElementId) : Option String :=
  let anchor := anchorOf program visit
  let wake := startedBy taken (pathBeside reading program visit anchor)
  let together := (!(visit matches .enters _) && anchor.any (arrivesTwice program · true)) ||
    match visit with
    | .released element => heldAgain reading program element
    | .enters _ | .fires _ | .completes _ | .passes _ => false
  (if together then conflict reading program wake wake else none) <|>
    againstHolders reading program (Occurrences.holders reading program visit) (openTwice reading program) wake

/-- Two resumptions against each other, of the broadcast that took `taken` or of one write, which takes nothing: their
paths stop at the join closing a block that holds them apart (`joinBetween`, #163). -/
def pairConflict (reading : Reading) (program : Program) (left right : Visit) (taken : List ElementId) :
    Option String :=
  let join := joinBetween program left right
  let path (visit other : Visit) : Closure := startedBy taken (pathBeside reading program visit (anchorOf program other) join)
  conflict reading program (path left right) (path right left)

/-- What a token leaving `element` runs next in its closure, through every join: its flows and, ascending, the
completion of the Scope or called process its token may end (review change 4: `Step.settle` completes an idle scope
only after every signal and token, so that completion goes on beside the other units). -/
def continuation (reading : Reading) (program : Program) (element : Element) : Closure :=
  let walk : Walk := { stop := awaitsStimulus, ascends := true }
  checkedWalk reading program walk (onwardVisits reading program walk element)

/-- Under `BranchSchedule.orderInvariant`, the work one Signal throw starts in its closure may not conflict
(`conflict`): its thrower's continuation and the resumption of every Signal subscription it may resume (`signalsCaught`),
which the closure runs in arming order, an order no input states
(BPMN 2.0.2 §10.5.1 lets one Signal reach every catcher; issue #81). A resumption whose first visit removes the thrower
(`preempts`) is not held against the continuation: that removal is a queued signal, which runs before any token the
thrower's completion emits, whatever the schedule. A resumption that cannot be open while the thrower runs (`closedAt`)
is dropped, and one whose subscription may be open twice at once is held against itself (`againstItself`), ascending
into the holders that may keep its two occurrences apart. A
resumption is compared with the continuation, and two resumptions pairwise, along paths that ascend into the
completions of the Scopes and Calls not enclosing both (`enclosingAcross`, `Walk.ascendsInto`): one that holds only
one of them may complete in this closure, its completion running beside the other, while one enclosing both completes
only after both, so an ascent stops below the least Scope or Call the pair shares, and their shared completion is not
held against itself. Two resumptions anchored in distinct regions of a block stop at the join closing it
(`joinBetween`, #163). Two resumptions of which one withdraws the other's boundary (`withdrawsHostBoundary`) run in
arming order, which decides whether that boundary fires, so the throw refuses with `flow.concurrentInterference`; so it
does where the elements around the thrower or a resumption are not settled (`enclosingAcross`). -/
def signalFanOut (reading : Reading) (program : Program) (element : Element) : Option String :=
  let wakes := (signalsCaught program element).filter (!closedAt reading program element ·)
  let settled (around : Option Element) : Bool := around.all fun element => (enclosingAcross program element).isSome
  if wakes.isEmpty then none
  else if !(settled (some element) && wakes.all fun visit => settled (anchorOf program visit)) then
    some "flow.concurrentInterference"
  else
    let taken := takenBy reading program (thrownSignal element)
    let own := startedBy taken (continuation reading program element)
    let rec pairs : List Visit → Option String
      | [] => none
      | visit :: rest => rest.findSome? (fun other =>
          if withdrawsHostBoundary reading program visit other || withdrawsHostBoundary reading program other visit then
            some "flow.concurrentInterference"
          else pairConflict reading program visit other taken) <|> pairs rest
    (wakes.filter (!preempts reading program · element)).findSome? (fun visit =>
        conflict reading program own (startedBy taken (pathBeside reading program visit (some element)))) <|>
      pairs wakes <|> wakes.findSome? (againstItself reading program · taken)

/-- Under `BranchSchedule.orderInvariant`, an Escalation thrower's continuation may not conflict with what a catcher
that does not interrupt it runs: BPMN 2.0.2 §10.5.1 continues the thrower, an End Event's Scope included, while the
catcher's path runs, in an order no input states (issue #81). The catchers are read from closed sets
(`catchersChecked`); where one is not closed the throw refuses with `flow.concurrentInterference`. -/
def escalationFanOut (reading : Reading) (program : Program) (element : Element) : Option String :=
  if !reading.escalates element then none
  else
    match catchersChecked reading program element with
    | none => some "flow.concurrentInterference"
    | some caught =>
      let beside := caught.filter fun visit =>
        match visit with
        | .fires boundary => !boundary.interrupting
        | .enters started => !reading.interrupts started
        | .completes _ => false
        | .passes _ => false
        | .released _ => false
      let own := continuation reading program element
      beside.findSome? fun visit => conflict reading program own (pathOf reading program visit (some element))

/-- What the arming on entering `element` evaluates, and what that entry begins beside it. The arming's Conditional
resumptions: the element's Conditional boundaries and the Conditional Event Sub-Process starts of the level its entry
opens, a Scope's children or a Call's called processes' (`Kernel.Feature.Subscriptions.evaluateBegun`, which evaluates both as
one), or for a start Event of the root process the root's own starts (`Kernel.Step.startEntry`). What the entry
begins: a Scope's entered children, a Call's called none starts, the start Event itself. -/
def armedOn (program : Program) (element : Element) : List Visit × List Element :=
  let boundaries := (((element.envelope?.map (·.boundaries)).getD []).filter (conditional ·.subscription)).map Visit.fires
  let starts (level : List Element) : List Visit := (startingSubProcesses level conditional).map Visit.enters
  match element.scope? with
  | some (header, _) => (boundaries ++ starts (program.children (some header.id)), program.enteredChildren header.id)
  | none =>
    if element.start?.isSome && element.header.parent.isNone && !program.inCalledProcess element.header.id then
      (starts (program.siblings element.header), [element])
    else
      (boundaries ++ starts (calledLevel program element), calledStarts program element)

/-- What an input's begin of the start Event `start` enters: the start and the Conditional resumptions its entry arms
(`armedOn`), at a start of the root process the root level's Conditional Event Sub-Process starts, which the instance's
start evaluates before the start begins (`Kernel.Step.beginRoot`, `Kernel.Step.startEntry`, R-69), an interrupting one
leaving the start unbegun. A called process's start arms none: its Call's entry arms them (`calledEntry`). The walk's own
`entering` leaves the root level out, since `armingFanOut` holds those firings against the start's walk; a closure an
input begins at the start walks from here. -/
def startEntered (program : Program) (start : Element) : List Visit :=
  .enters start :: (armedOn program start).1

/-- Under `BranchSchedule.orderInvariant`, the Conditional items one arming finds true may not conflict with the work the
entry that armed them begins (`armedOn`), nor with each other: `Kernel.Feature.Subscriptions.evaluateBegun` queues their
firings after the entry's `begin` signals, each contest at its first member's place in evaluation order, so the firings'
tokens and the entry's join one queue in an order no input states (BPMN 2.0.2 §13.4.4 gives simultaneous triggers no
order; issue #81; P1 census, G2). A boundary lies outside the element, so its firing is held against the element's whole
run, its completion and what follows it in its Scope included, which ends only after both; a start in the level the entry
opens against what begins there. A firing whose first visit removes every element the entry begins
(`firstWithdrawals`), an interrupting boundary of the Scope or an interrupting Event Sub-Process start in it, is not held
against the entry: that removal is a queued signal, which runs before any token the entry emits, as is an interrupting
boundary of an element whose entry begins nothing. Of two firings that are one contest (`contested`) one path alone goes on. Two firings anchored in distinct regions of a block stop
at the join closing it (`joinBetween`, #163).

A root start whose `asyncBefore` stands its job (`Program.standingStart?`, R-37) arms its level's Conditional starts when
the instance starts and first evaluates them when the job runs (`Kernel.Step.openInstance`). An unevaluated item records
no value, so until then a write of any name fires it where its condition holds, not only one its condition reads, which is
all `mayMakeTrue` holds against the writer's continuation; such a start is refused, a forward-compatible restriction. -/
def armingFanOut (reading : Reading) (program : Program) (element : Element) : Option String :=
  let (fired, begun) := armedOn program element
  if (program.standingStart? element.header.id).isSome && !fired.isEmpty then some "flow.concurrentInterference" else
  let enclosing := sharedBy program (some element) (some element)
  let id := element.header.id
  let clears (visit : Visit) : Bool := (firstWithdrawals reading program visit).any fun withdrawal =>
    (if begun.isEmpty then [id] else begun.map (·.header.id)).all (surelyRemoves program withdrawal)
  let finishes := runsThrough reading element || (begun.isEmpty && !awaitsStimulus element)
  let run := heldWalk reading program (holding reading program (some element) enclosing)
    (begun.map Visit.enters ++ if finishes then [.completes element] else [])
  let inner := heldWalk reading program (holding reading program (some element) (id :: enclosing)) (begun.map Visit.enters)
  let rec rivals : List Visit → Option String
    | [] => none
    | visit :: rest => ((rest.filter (!contested reading program visit ·)).findSome?
        fun other => pairConflict reading program visit other []) <|> rivals rest
  ((fired.filter (!clears ·)).findSome? fun visit => match visit with
    | .fires _ => conflict reading program (pathOf reading program visit (some element)) run
    | _ => conflict reading program (pathOf reading program visit (some (begun.head?.getD element))) inner) <|> rivals fired

/-- What the instances of a looping `element` do in the closure that begins them, which
`Kernel.Admission.MultiInstance.concurrentInstances` reads. -/
structure InstanceClosure where
  /-- One instance writes a name before it waits, removes the body, or acts on a standing thing a sibling instance acts on
  (`meetsSibling`), there or after one broadcast resumes them all; every instance has the same closure, so it meets its
  own. -/
  races : Bool
  /-- An instance may complete in that closure, or in the one where a broadcast resumes the instances together. -/
  completes : Bool

/-- A Sub-Process instance runs from its `enteredChildren` through every join, as every unit's walk does; a task
instance is its work, a Call's with what its entry begins in its called instance (`calledEntry`), which completes at
once unless it awaits a stimulus. `completes` over-approximates: a token reaching an element that neither waits nor continues, ignoring that a sibling branch of a
Parallel split may wait, which flows a condition selects and whether a nested Call waits. -/
def instanceClosure (reading : Reading) (program : Program) (element : Element) : InstanceClosure :=
  let id := element.header.id
  let unit := holding reading program (some element) (id :: sharedBy program (some element) (some element))
  let conflicts (closure : Closure) : Bool :=
    !closure.checked || closure.footprint.races closure.footprint || meetsSibling reading program id closure
  match element.scope? with
  | some (header, _) =>
    let closure := heldWalk reading program unit ((program.enteredChildren header.id).map Visit.enters)
    -- A broadcast resumes every instance's subscription in one closure, which completes the idle instances in scope
    -- order (`Step.settle`), so an instance completing there meets the completion condition in an order no input states.
    let woken := (broadcasts program closure.wakes).map fun (signal, batch) =>
      startedBy (takenBy reading program (some signal)) (heldWalk reading program unit batch (wanders closure))
    -- A walk the checker did not accept may miss where an instance ends, so it counts as completing.
    let ends (closure : Closure) : Bool := !closure.checked || closure.ends
    { races := conflicts closure || woken.any conflicts, completes := ends closure || woken.any ends }
  | none =>
    if awaitsStimulus element then { races := false, completes := false }
    else
      -- The instance's run counts as every path counts a run (`contribution`), its unhandled Error's withdrawal included; a
      -- Call instance's entry begins its called instance beside it (`calledEntry`).
      let run := contribution reading program element
      let beside := heldWalk reading program unit (calledEntry program element ++ beyond reading program element true)
      { races := !beside.checked || run.footprint.races run.footprint ||
          meetsSibling reading program id { beside with withdraws := run.withdraws ++ beside.withdraws }
        completes := true }

/-- Whether each completion of `element` takes an input of its own, so that no closure completes it twice or beside another
such: it waits for a stimulus and is no Multi-Instance Activity, which completes without one where it has no item. -/
def endsAlone (element : Element) : Bool :=
  awaitsStimulus element && ((element.envelope?).bind (·.multiInstance)).isNone

/-- Whether `element` is a Multi-Instance Sub-Process or Transaction, whose body retains the records its instances left as
one group (COMPENSATION-SEMANTICS-SPEC I9). -/
def loopingScope (element : Element) : Bool :=
  element.scope?.isSome && ((element.envelope?).bind (·.multiInstance)).isSome

/-- Whether one Signal or write may resume several occurrences of `element`: it holds a Signal or Conditional subscription or
may wait for its InputSet. -/
def resumesTogether (program : Program) (element : Element) : Bool :=
  mayHold program element || !(catching (fun subscription => signalled subscription || conditional subscription) element).isEmpty

/-- Whether `element` holds work of its own that its completion waits for: a Scope's children or a Call's called
instance. -/
def holdsWork (element : Element) : Bool :=
  element.scope?.isSome || (element.activity?.bind fun (_, payload) => payload.work.call?).isSome

/-- The walk of one closure: it stops where an element waits and at every Scope and Call, which it completes where a
token inside ends (`ascends`), whatever moved that token: the closure's own entry, or a Signal, a write or a raise that
resumed what waited there. So `completed` names what the closure completes, never what it only enters. -/
def closureOrder : Walk := { stop := fun element => awaitsStimulus element || holdsWork element, ascends := true }

/-- Whether `element` is an Inclusive join, which parks a token while a position may still reach an empty incoming flow
(`Kernel.Feature.Flow.join`). -/
def inclusiveJoin (element : Element) : Bool :=
  element.gateway?.any fun (_, payload) =>
    (routing payload).concurrent && (routing payload).conditional.isSome && payload.incoming.length ≥ 2

/-- Whether a token leaving `element` may release the Inclusive join `join` parked beside it: the two lie in one level whose
tokens may rest on both at once (`besideIn`), and the token could still go to the join, on by its own flows, a boundary
Event's or, where `element` is an arm of an Event-Based Gateway, another arm's. -/
def unblocks (program : Program) (join element : Element) : Bool :=
  let level := program.siblings join.header
  let gateways := level.filter fun other => (other.gateway?.any fun (_, payload) => (routing payload).waits) &&
    (continuing program other).any (·.header.id == element.header.id)
  level.any (·.header.id == element.header.id) && besideIn program level element join &&
    reaches program (element.header.id :: ((element.envelope?.map (·.boundaries)).getD []).map (·.id) ++ gateways.map (·.header.id))
      join.header.id

/-- The whole closure `begun` begins after `left` completed: its walk, with the way on from every Inclusive join a token the
closure moves may release (`unblocks`). Such a join fires at rest though no token arrives at it in this closure
(`Kernel.Step.readyJoins`), and what it releases may release another. Each round adds a join, so the fuel suffices; a walk it
cut short would count as not accepted. -/
def settledWalk (reading : Reading) (program : Program) (left : List Element) (begun : List Visit) : Closure :=
  go (program.elements.length + 1) []
where
  go : Nat → List Element → Closure
    | 0, released => { checkedWalk reading program closureOrder (begun ++ released.map Visit.completes) with checked := false }
    | fuel + 1, released =>
      let closure := checkedWalk reading program closureOrder (begun ++ released.map Visit.completes)
      let moved := left ++ closure.taken.filterMap (anchorOf program ·.1)
      let more := program.elements.filter fun join => inclusiveJoin join && !released.any (·.header.id == join.header.id) &&
        moved.any (unblocks program join)
      if more.isEmpty then closure else go fuel (released ++ more)

/-- What runs after `element` completes, in the closure it completed in; `none` where the checker does not accept the
walk. -/
def following (reading : Reading) (program : Program) (element : Element) : Option Closure :=
  let closure := settledWalk reading program [element] (after reading program closureOrder element)
  if closure.checked then some closure else none

/-- Whether `element` may complete again in the closure it completed in: what follows its completion begins and completes it
once more, a wait it runs through (`runsThrough`) included, or the checker does not accept the walk. -/
def comesAgain (reading : Reading) (program : Program) (element : Element) : Bool :=
  (following reading program element).all fun after =>
    after.begun.contains element.header.id && after.completed.contains element.header.id

/-- Whether `subject` may complete twice in one closure, so that its records there have no order and their handlers run
together (COMPENSATION-SEMANTICS-SPEC I1 (d), DC15 (c)): it may complete without an input of its own (`endsAlone`) and does
not run once along one token's path (`runsOnce`), or that token may come round and complete it again (`comesAgain`), or it is
a Multi-Instance Sub-Process whose instances may complete in the closure that begins them (`instanceClosure`) or, whenever
one Signal or write resumes them together, in a later one. -/
def completesTwice (reading : Reading) (program : Program) (subject : Element) : Bool :=
  !endsAlone subject && (!runsOnce reading program subject || comesAgain reading program subject || (loopingScope subject &&
    ((instanceClosure reading program subject).completes || program.elements.any fun inner =>
      resumesTogether program inner && encompasses program subject.header.id inner.header.id)))

/-- The Multi-Instance Scopes around `subject` and not around `thrower`, innermost first: each keeps `subject`'s records in a
group, whose handlers begin in a run of their own (`Kernel.Feature.Compensation.beginHandler`). -/
def groupsOf (program : Program) (thrower : Element) (subject : ElementId) : List ElementId :=
  let around (element : Element) : List Element := ancestors program program.elements.length element.header.parent
  ((program.element? subject).map fun element => ((around element).filter fun scope =>
    loopingScope scope && !(around thrower).any (·.header.id == scope.header.id)).map (·.header.id)).getD []

/-- The visits each input may begin a closure with: a root start, with the root level's Conditional Event Sub-Processes
its entry arms (`startEntered`), a waiting element's completion, an Event Sub-Process start, a boundary's firing other
than a Compensation start's, and a variable command, whose one write may resume every Conditional subscription and
release every held occurrence together. A job's run is none: the walk passes an `asyncBefore` or `asyncAfter` as though its
job ran at once, so the input that stood the job covers what its run begins. -/
def closureStarts (reading : Reading) (program : Program) : List (List Visit) :=
  writeWakes program { all := true } :: program.elements.flatMap fun element =>
    let eventSubProcess := ((element.scope?).bind fun (_, payload) => payload.kind.start?).isSome
    let root := element.header.parent.isNone && element.incoming.isEmpty && !element.isCompensationActivity
    (if root || eventSubProcess then
        [if element.start?.isSome then startEntered program element else [Visit.enters element]] else []) ++
      (if awaitsStimulus element then [[Visit.completes element]] else []) ++
      (((element.envelope?.map (·.boundaries)).getD []).filter (!reading.compensationStart ·.subscription)).map
        fun boundary => [Visit.fires boundary]

/-- Every closure an input may begin, beside the visits it begins with (`closureStarts`). -/
def inputClosures (reading : Reading) (program : Program) : List (List Visit × Closure) :=
  (closureStarts reading program).map fun begun => (begun, settledWalk reading program [] begun)

/-- Whether one closure may complete both `first` and `second`: some input's does, or the checker does not accept its
walk. -/
def sharesClosure (reading : Reading) (program : Program) (first second : ElementId) : Bool :=
  (inputClosures reading program).any fun (_, closure) =>
    !closure.checked || (closure.completed.contains first && closure.completed.contains second)

/-- Whether `Kernel.Feature.Compensation.precedes` orders a record of `first` and one of `second` the same closure
completed: it asks a path from the earlier to the later, and of two records of one closure the program's structure says which
that is. -/
def structureOrders (program : Program) (first second : ElementId) : Bool :=
  (flowReaches program [first] second && structurallyBefore program first second) ||
    (flowReaches program [second] first && structurallyBefore program second first)

/-- Whether every record of `first` precedes a later one of `second`, and a record of `first` after one of `second` precedes
it too or cannot exist: a path leads from `first` to `second`, `first` runs once along one token's path (`runsOnce`), and
either a path leads back or no way a token can go from `second` returns (`reaches`, which passes Activities and follows
boundary flows, unlike `flowReaches`). Where a second token moves, one may complete `first` after `second`. Where one closure
may complete both (`sharesClosure`), the program's structure must order the two (`structureOrders`). -/
def followsOnce (reading : Reading) (program : Program) (first second : ElementId) : Bool :=
  flowReaches program [first] second && (program.element? first).any (runsOnce reading program) &&
    (flowReaches program [second] first || !reaches program [second] first) &&
    (structureOrders program first second || !sharesClosure reading program first second)

/-- Whether a path leads from a boundary Event of `first` to `second`, which orders their records whenever each completed. -/
def bounds (program : Program) (first second : ElementId) : Bool :=
  flowReaches program ((((program.element? first).bind (·.envelope?)).map (·.boundaries.map (·.id))).getD []) second

/-- Whether paths lead both ways between two subjects of which no closure completes two (`endsAlone`), so that their completion
orders any two of their records. -/
def alternate (program : Program) (first second : ElementId) : Bool :=
  (program.element? first).any endsAlone && (program.element? second).any endsAlone &&
    flowReaches program [first] second && flowReaches program [second] first

/-- Whether `Kernel.Feature.Compensation.precedes` orders every record of `first` and every record of `second` one
Compensation throw or Cancel End `thrower` meets, in every run. It orders the records of one run only, so two subjects are
compared where their records, or the groups that hold them (`groupsOf`), stand in one run: the groups around both are the same
and none may complete twice in one closure (`completesTwice`), which would begin two runs beside each other. There the
records of one subject are ordered by completion unless it may complete twice in one closure, and those of two by a path
(`bounds`, `followsOnce`, `alternate`). A data dependency is not counted, a conservative reading. -/
def orderedSubjects (reading : Reading) (program : Program) (thrower : Element) (first second : ElementId) : Bool :=
  let twice (subject : ElementId) : Bool := (program.element? subject).any (completesTwice reading program)
  let groups (subject : ElementId) : List ElementId := groupsOf program thrower subject
  (first == second && (first :: groups first).all (!twice ·)) ||
    (first :: groups first).any fun left => (second :: groups second).any fun right =>
      left != right && groups left == groups right && (groups left).all (!twice ·) &&
        (bounds program left right || bounds program right left || followsOnce reading program left right ||
          followsOnce reading program right left || alternate program left right)

/-- What runs after `element` completes in its closure: what the completion queues by signal (`queuedBeside`) and the
tokens of its own way on, or with `signals` the former alone; a loop's tokens leave it only once its finish, a signal,
has run, so they follow either way. A compensation handler has no flow, so what follows it is its trigger's continuation
and fellow handlers. Its trigger begins it once per record, so the walk neither runs it again nor completes it when its
one subject leaves at most one record (`handlesOnce`). -/
def resumption (reading : Reading) (program : Program) (element : Element) (signals : Bool) : Closure :=
  let id := element.header.id
  let once := handlesOnce reading program element
  let walk : Walk := if once then { stop := fun other => other.header.id == id || awaitsStimulus other, ascends := true
                                    ascendsInto := (· != id) }
    else { stop := awaitsStimulus, ascends := true }
  let tokens := if signals && ((element.envelope?).bind (·.multiInstance)).isNone then []
    else onwardVisits reading program walk element
  checkedWalk reading program walk (tokens ++ queuedBeside reading program element)

/-- Whether `visit` fires a boundary of the looping `element` that leaves it standing. An instance's writes are offered
while its body stands (`Kernel.Step.continueAfter`), so they may fire it, and the last instance queues the body's finish
in the same step, whose completion of the body disarms the boundary, so a firing that runs after it does nothing. Any
other Activity has left before its writes are offered, and a write inside an instance fires before the token that ends
the instance moves. A static bound over every name the element writes: the loop's output collection, written after the
finish disarmed the boundary, and an instance whose finish waits for its `asyncAfter` job cannot race, and count. -/
def disarmedByFinish (element : Element) : Visit → Bool
  | .fires boundary => ((element.envelope?).bind (·.multiInstance)).isSome && !boundary.interrupting &&
      ((element.envelope?.map (·.boundaries)).getD []).any (·.id == boundary.id)
  | .enters _ => false
  | .completes _ => false
  | .passes _ => false
  | .released _ => false

/-- Under `BranchSchedule.orderInvariant`, a write's Conditional firings may not conflict with the writer's
continuation nor with each other: `Kernel.Feature.Subscriptions.offerWrites` queues the firings of the items one write
makes true after the writer's completion, each contest at its first member's place in evaluation order, an order no
input states (issue #81, review change 2). A writer is an element whose run writes, or a boundary whose firing writes;
what runs after it (`resumption`) is held against each resumption its write may make true (`mayMakeTrue`), one whose
first visit removes it (`preempts`) against what it queues by signal alone; a loop's own boundary its write may fire
without interrupting it is refused, since the loop's finish disarms it (`disarmedByFinish`); an Event Sub-Process writes its start's
outputs as it begins, so its entered children are held against them too. The Conditional resumptions `element` holds
are held against every other one, whatever their reads: one write signal may write several names, a variable command's
or a completion's outputs, and fire every Conditional reading any of them in one batch (#211); unless they are one
contest (`contested`), of which one path alone goes on, two anchored in distinct regions of a block stopping at
the join closing it (`joinBetween`, #163), and against themselves when open twice at once (`againstItself`); never two
that cannot be pending together (`pendingApart`), which no write wakes both. Every walk arms every Conditional once its
unit writes (`closureWalk`), so two writing units beside a writing Conditional path conflict: a conservative bound. The
releases one write queues after its firings run the same way (A5): each wake a write may cause (`writeWakes`) is held
against the writer's continuation, unless it is the release of an element that cannot hold while the writer runs
(`closedAt`, `holdsWriter`), and the release of a held occurrence of `element` against a second occurrence of itself
and every other wake `pendingApart` does not exclude. A released occurrence begins as its arrival would, so its path
follows what follows that arrival: a Multi-Instance body's completion, a handler's run's advance and its thrower's
resumption (`beyond`). -/
def writeFanOut (reading : Reading) (program : Program) (element : Element) : Option String :=
  let resumed (written : NameSet) : List (Visit × Closure) :=
    ((writeWakes program written).filter fun visit => match visit with
      | .released held => !(closedAt reading program element visit || holdsWriter reading program element held)
      | _ => true).map
      fun visit => (visit, pathBeside reading program visit (some element))
  let written := (contribution reading program element).footprint.writes
  let inside : List Visit := if ((element.scope?).bind fun (_, payload) => payload.kind.start?).isSome then
      (begunInside program element).map Visit.enters
    else []
  let own := if written.names.isEmpty && !written.all then none
    else
      let next := resumption reading program element false
      let signals := resumption reading program element true
      let begun := heldWalk reading program
        (holding reading program (some element) (element.header.id :: sharedBy program (some element) (some element))) inside
      (resumed written).findSome? fun (visit, wake) =>
        if disarmedByFinish element visit then some "flow.concurrentInterference"
        else if preempts reading program visit element then conflict reading program signals wake
        else conflict reading program next wake <|> conflict reading program begun wake
  let fired := ((element.envelope?.map (·.boundaries)).getD []).findSome? fun boundary =>
    if (reading.fires boundary).isEmpty then none
    else
      let next := checkedWalk reading program { stop := awaitsStimulus, ascends := true }
        ((flowTargets program boundary.outgoing).map Visit.enters)
      (resumed { names := reading.fires boundary }).findSome? fun (_, wake) => conflict reading program next wake
  let together (left right : Visit) : Bool := visitKey left != visitKey right && !contested reading program left right
  let owned := catching conditional element ++ if mayHold program element then [Visit.released element] else []
  let wakes := conditionalCatches program ++ releasable program
  let rivals := owned.findSome? fun visit => againstItself reading program visit [] <|>
    (wakes.filter fun other => together visit other && !pendingApart reading program visit other).findSome?
      fun other => pairConflict reading program visit other []
  own <|> fired <|> rivals

/-- Under `BranchSchedule.orderInvariant`, the compensation handlers one Compensation throw or Cancel End may begin
together may not conflict: a handler's own run, without the resumption of the trigger once it completes, which comes
after every handler it races. `Kernel.Feature.Compensation.precedes` orders some records; handlers it leaves unordered
begin together, in declaration order, an order no input states (BPMN 2.0.2 §13.5.5; issue #81). So every two handlers are
compared, and each with itself, since a handler runs once per record, unless every pair of their subjects is ordered in
every run (`orderedSubjects`). Two records of one closure `precedes` orders by the program's structure
(`Kernel.structurallyBefore`), which admission holds to the closure's own order wherever that is needed
(`Kernel.Admission.Flow.Order`). The records a subject kept stand in the context of the one run that begins its Event
Sub-Process handler (`Kernel.Feature.Compensation.beginHandler`), so no other handler finds them. -/
def compensationFanOut (reading : Reading) (program : Program) (element : Element) : Option String :=
  if !reading.compensates element then none
  else
    let unit (handler : Element) : Closure :=
      let id := handler.header.id
      let begun := heldWalk reading program
        (holding reading program (some handler) (id :: sharedBy program (some handler) (some handler)) (some id)) [Visit.enters handler]
      if awaitsStimulus handler then begun
      else
        let run := contribution reading program handler
        let footprint := begun.footprint.union run.footprint
        let completed := id :: begun.completed
        let kept (use : Use) : Bool :=
          use.tag == .compensates && (subjectsOf program handler).any (encompasses program · use.id)
        { begun with footprint, completed, withdraws := run.withdraws ++ begun.withdraws
                     uses := (usesOf reading program completed footprint.writes).filter (!kept ·) }
    let ordered (left right : Element) : Bool :=
      (subjectsOf program left).all fun first => (subjectsOf program right).all (orderedSubjects reading program element first)
    let rec pairs : List Element → Option String
      | [] => none
      | handler :: rest =>
        ((handler :: rest).filter (!ordered handler ·)).findSome? (fun other => conflict reading program (unit handler) (unit other)) <|>
          pairs rest
    pairs (handlersOf reading program element)

/-- Under `BranchSchedule.orderInvariant`, the children the entry of a Scope begins together may not conflict, compared
as a split's branches (`branchesAgainst`): without a start Event every child that begins implicitly begins, one `begin`
signal each (`Kernel.Feature.Scopes.implicitStart`), and BPMN 2.0.2 §13.3.4 gives them no order, while each child's
tokens join the closure's queue in an order no input states (issue #81; P1 census, G1). Children that are the regions of a
block stop at the Parallel join closing it (`entryBlock`, #163). -/
def implicitFanOut (reading : Reading) (program : Program) (element : Element) : Option String :=
  (element.scope?).bind fun (header, _) =>
    let unit := holding reading program (some element) (header.id :: sharedBy program (some element) (some element))
      ((entryBlock program element).map (·.1))
    let rec pairs : List Closure → Option String
      | [] => none
      | own :: rest => branchesAgainst reading program unit own rest <|> pairs rest
    pairs ((program.enteredChildren header.id).map fun child => heldWalk reading program unit [.enters child])

/-- The elements telling apart two parked occurrences of the join `element` that one closure may offer again: the Scope
it lies in, or at a called process's level a Call of it, when that holder may run twice at once, since it loops or is
not `solitary`. Two occurrences parked in one scope occurrence run one continuation twice, which no order changes. -/
def joinHolders (reading : Reading) (program : Program) (element : Element) : List ElementId :=
  let around : List Element := match element.header.parent with
    | some parent => (program.element? parent).toList
    | none => ((program.processOf element.header).map (callers program)).getD []
  (around.filter fun holder =>
    ((holder.envelope?).bind (·.multiInstance)).isSome || !solitary reading program holder).map (·.header.id)

/-- Whether `element` is a Parallel join, which under `orderInvariant` fires only when a quiescent closure offers it
(`Kernel.Feature.Flow.parksOnly`). -/
def parallelJoin (element : Element) : Bool :=
  element.gateway?.any fun (_, payload) =>
    (routing payload).concurrent && (routing payload).conditional.isNone && payload.incoming.length ≥ 2

/-- Under `BranchSchedule.orderInvariant`, the continuation of an Inclusive join one quiescent closure may offer again
may not conflict with that of another Inclusive or a Parallel join it may offer beside it, nor two occurrences of one join
that two occurrences of its Scope or called process may park at once (`joinHolders`, `againstHolders`): the joins ready
at one rest fire in one round (`Kernel.Step.readyJoins`, DC16), so the continuations of two joins Table 13.3 activates by
one state are enabled together and run in an order no input states (issue #81; P1 census, G4). A Parallel join counts
because the Inclusive join may become ready with no arrival of its own in the closure, when the unit that fills the
Parallel join takes away the last position reaching its empty flows, and then no split holds the two apart. Any such pair
counts, a conservative bound: whether both can be parked and ready at once is the run's.

Two Parallel joins are a pair where both may be held at once (`heldBeside`). The fan-out their last arrivals part at does
not always pair them: two resumptions in distinct regions of a block stop at the join closing it (`joinBetween`, #163),
and what one of them completes elsewhere, a second join a stray branch of the block or a Signal thrown on one reaches,
fires in the same round as that join. -/
def rejoinFanOut (reading : Reading) (program : Program) (element : Element) : Option String :=
  if parallelJoin element then
    (program.elements.filter fun other => parallelJoin other && other.header.id != element.header.id &&
        heldBeside reading program element.header.id other).findSome?
      fun other => pairConflict reading program (.completes element) (.completes other) []
  else if !inclusiveJoin element then none
  else
    let own := continuation reading program element
    ((program.elements.filter fun other => (inclusiveJoin other || parallelJoin other) && other.header.id != element.header.id).findSome?
        fun other => conflict reading program own (continuation reading program other)) <|>
      againstHolders reading program (joinHolders reading program element) (openTwice reading program)
        (pathOf reading program (.completes element) (some element))

/-- The check of `mechanism` at `element`, one per mechanism that queues at an element. A split's branches are checked
at their flow (`concurrentBranches`) and a loop's instances at the loop (`Kernel.AdmissionRegistry.loopInstances`), so
at an element they find nothing. -/
def mechanismConflict (mechanism : QueuingMechanism) (reading : Reading) (program : Program) (element : Element) :
    Option String :=
  match mechanism with
  | .split => none
  | .instances => none
  | .signalled => signalFanOut reading program element
  | .escalated => escalationFanOut reading program element
  | .writes => writeFanOut reading program element
  | .compensating => compensationFanOut reading program element
  | .entered => implicitFanOut reading program element
  | .armed => armingFanOut reading program element
  | .rejoined => rejoinFanOut reading program element

/-- The fan-outs of one element's run or entry, the mechanisms queued at an element in `QueuingMechanism.all`'s order,
under `BranchSchedule.orderInvariant`. -/
def fanOutConflict (reading : Reading) (program : Program) (element : Element) : Option String :=
  match program.options.branchSchedule with
  | .declarationDepthFirst => none
  | .orderInvariant => (QueuingMechanism.all.filter (·.queuedAt == .element)).findSome? fun mechanism =>
    mechanismConflict mechanism reading program element

/-- Whether `element` frames its occurrences (`Program.framesElement`, only under `LocalValues.activityLocals`) or
begins carrying a raise's unoffered writes (`carries`: an Event Sub-Process whose start catches an Error or Escalation,
`State.carryUnoffered`, `State.raiseCarrying`), and may hold (`mayHold`), which admission refuses (`flow.heldFrame`,
R-49, CIB-EXT-0028): a held occurrence is begun but frameless until its release enters the frame, and a withdrawn one
stays so until its scope is cleared, so a frame reader would find none; and a hold keeps no carried write, so its
release would offer none (`Step.scopeEntry` fails closed instead). CIB performs no Data Association (CIB-LIM-0013), so
no CIB answer is lost; the standards reading frames no element and refuses an interrupting Event Sub-Process, so it
loses only a non-interrupting Escalation one that may hold. A forward-compatible restriction: a reading that keeps a held
occurrence's frame and carried writes admits it again. -/
def heldFrame (program : Program) (element : Element) (carries : Bool) : Option String :=
  if (program.framesElement element || carries) && mayHold program element then some "flow.heldFrame" else none

end Kernel.Admission.Flow.Concurrency
