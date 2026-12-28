module

public import Kernel.Admission.Flow
public import Kernel.IL.Footprint

/-! # The closure walk: the work a token, a firing or a raise reaches before it waits, joins or ends, read by the
order checks of `Kernel.Admission.Flow.Concurrency` and the registry's `closureReach`, and the visits one write may wake
(`writeWakes`). It shares the namespace of `Kernel.Admission.Flow`, whose structural reading of flows and Scopes it
builds on. -/

public section

namespace Kernel.Admission.Flow

/-- What a closure walk reads of an element beyond the IL, filled by `Kernel.AdmissionRegistry.reading` from the
admissions that own each part, since this module matches none of `Trigger`, `Throw` or `Work`. -/
structure Reading where
  /-- What an element writes when it runs through its closure, beyond its envelope's outputs and a Call's: its work's
  result, its catch's outputs and variables, what its Signal's receivers install and a loop's output collection. -/
  writes : Element → NameSet := fun _ => {}
  /-- The names a looping element writes into scope occurrences of its own, which no sibling branch can read: its
  counters and each instance's items. -/
  locals : Element → List String := fun _ => []
  /-- What a boundary writes when it fires: its outputs and catch variables. -/
  fires : Boundary → NameSet := fun _ => {}
  /-- Whether an element's run may raise an Error, Escalation or Cancel in its closure. -/
  raises : Element → Bool := fun _ => false
  /-- Whether a subscription catches a raised Error, Escalation or Cancel. -/
  catchesRaise : Subscription → Bool := fun _ => false
  /-- Whether an element begins compensation handlers: a Compensation throw or a Cancel End, or one whose raise may
  compensate the Sub-Processes it leaves (`exitCompensates`). -/
  compensates : Element → Bool := fun _ => false
  /-- Whether an element's raise may compensate the Sub-Processes it leaves before its catch (R-22,
  `errorExitCompensation = compensatesContained`). -/
  exitCompensates : Element → Bool := fun _ => false
  /-- Whether a subscription starts a Compensation Event Sub-Process. -/
  compensationStart : Subscription → Bool := fun _ => false
  /-- Whether a looping element may run no instance, which completes it in the closure that begins it. -/
  mayRunNone : Element → Bool := fun _ => false
  /-- Whether completing an instance of a looping element may begin another in the same closure. -/
  nextInstance : Element → Bool := fun _ => false
  /-- Whether a looping element's instances run at once, not one after another. -/
  runsAtOnce : Element → Bool := fun _ => false
  /-- Whether beginning an element removes everything else in its parent's interior: an interrupting Event
  Sub-Process. -/
  interrupts : Element → Bool := fun _ => false
  /-- The code of an Error an element's run may raise in its closure: `some (some code)` for a thrown Error, `some none`
  for an Error of any code a work may raise, `none` for none. A Call's codes are what its called processes let escape
  (`escaping`), so this reading is not consulted for one. -/
  errorCode : Element → Option (Option String) := fun _ => none
  /-- Whether a catcher's subscription takes every Error of a code (`none`: of any code). -/
  catchesError : Subscription → Option String → Bool := fun _ _ => false
  /-- Whether an element's run raises an Escalation, after which its thrower goes on unless the catcher interrupts it. -/
  escalates : Element → Bool := fun _ => false
  /-- Each Compensation throw and Cancel End with the handlers it may begin, read once per admission check, since every
  completion of a handler asks it of every throw (`handlersBegun`, which leaves out a throw whose handlers are not settled). -/
  begins : List (ElementId × List ElementId) := []
  /-- The parked Inclusive joins a token leaving an element may release, read once per admission check, since every closure
  asks it of every element its tokens leave (`Level.unblocks`). An element may have several entries. -/
  releases : List (ElementId × List ElementId) := []

/-- One step of a closure walk: an element a token begins, one that completes, a boundary that fires, an element a raise
passes, which writes its outputs (`interruptedOutputs`, a Call's raised outputs) and goes no further, or the release of a
held occurrence of an element, which a write may make available and which then begins it as its token's arrival would.
A release is no entry: its element holds a token while held, which `Concurrency.closedAt` reads. -/
inductive Visit where
  | enters (element : Element)
  | completes (element : Element)
  | fires (boundary : Boundary)
  | passes (element : Element)
  | released (element : Element)

/-- A visit with the innermost called instance it lies in, by the Call of its walk that started it, `none` outside every one
(issue #219). What happens in an instance does not depend on the Calls around its own until it ends or raises, so a walk
takes a visit once per innermost Call, and its `entries` say where a Call's instance goes on (`Entry`). -/
abbrev Taken := Visit × Option ElementId

/-- A Call a walk entered, with the innermost called instance it was entered from. A called instance's end completes its
Call there, and its Errors and Escalations reach that Call's catchers there, as the run resolves them by the instance's own
caller. The chains of Calls a visit may lie in are the paths along the entries. -/
abbrev Entry := ElementId × Option ElementId

/-- An element a raise starts from or passes, with the innermost called instance it lies in. -/
abbrev Raise := Element × Option ElementId

/-- What a walk has still to take: a visit, a Call's entry, or an element a raise starts from or passes. -/
inductive Task where
  | visit (taken : Taken)
  | entry (entry : Entry)
  | raise (raise : Raise)

/-- The tasks of `visits`, each in the called instance `top` started. -/
def visiting (visits : List Visit) (top : Option ElementId) : List Task := visits.map fun visit => .visit (visit, top)

/-- A region a closure may remove at once with all the work in it: the interior of `root`, its own occurrence included
when `inclusive` (an interrupting boundary's host), else only what it holds (an interrupting Event Sub-Process's or a
Terminate End's Scope); `root = none` is the process level of `source`, the element whose run removes it. -/
structure Withdrawal where
  source : ElementId
  root : Option ElementId
  inclusive : Bool
  /-- The whole process instance, its callers and called instances included: an Error no catcher takes ends it under
  `UnhandledError.failsInstance`. -/
  everything : Bool := false

/-- How a unit uses a thing that may stand when its closure begins and that other units use too: a Signal throw resumes a
subscription, a write makes a Conditional one true, a Compensation throw or Cancel End compensates a record. -/
inductive UseTag where
  | signals
  | writes
  | compensates
  deriving DecidableEq

/-- A unit's use of the open subscriptions that hang on the element `id` (`anchors`), or of the compensation records of
the Activity or Scope `id`. `takes` is whether the use ends them, as resuming a catch and firing an interrupting boundary
or Event Sub-Process start do, and as every compensation does. -/
structure Use where
  tag : UseTag
  id : ElementId
  takes : Bool

/-- What a walk found: the footprint of the shared names, whether a token may end, every element and boundary it
reached (walked through, stopped at or fired), and the names written into scope occurrences of their own; and what it
may do to other work in the instance (`interferes`): the elements it begins and completes, the regions it may remove,
the standing things it may act on (`uses`, `usesOf`), and the resumptions of the Signal subscriptions it leaves open
(`wakes`). `taken` are the visits the walk took, each with the called instance it lies in (`Taken`), `entries` the Calls it
entered and `raises` the elements its raises start from or pass; `exposed` are the elements it begins or completes outside
every called instance a Call of the walk started, where another unit's removal may reach them, which, as `uses`, `checkedWalk` reads off what the walk found; `checked` is whether
`Kernel.Admission.Flow.walkChecked` accepted the answer as closed under the walk's rules, which the search alone never
sets. -/
structure Closure where
  footprint : Footprint := {}
  ends : Bool := false
  reached : List ElementId := []
  locals : List String := []
  begun : List ElementId := []
  exposed : List ElementId := []
  completed : List ElementId := []
  withdraws : List Withdrawal := []
  uses : List Use := []
  wakes : List Visit := []
  taken : List Taken := []
  entries : List Entry := []
  raises : List Raise := []
  checked : Bool := false

/-- The elements enclosing `element`, innermost first. -/
def ancestors (program : Program) : Nat → Option ElementId → List Element
  | 0, _ => []
  | _, none => []
  | fuel + 1, some id =>
    match program.element? id with
    | some element => element :: ancestors program fuel element.header.parent
    | none => []

/-- The Event Sub-Processes among `level` whose start `starts` takes. -/
def startingSubProcesses (level : List Element) (starts : Subscription → Bool) : List Element :=
  level.filter fun element => ((element.scope?).bind fun (_, payload) => payload.kind.start?).any starts

/-- The Call Activities whose called process is `process`. -/
def callers (program : Program) (process : CalledProcess) : List Element :=
  program.elements.filter fun element =>
    (element.activity?.bind fun (_, payload) => payload.work.call?).any fun work =>
      (program.calledProcessFor program.options.calledElementResolution (program.caller element.header) work).any
        (·.definition == process.definition)

/-- Whether `found` holds an element with `element`'s identifier. -/
def holdsId (found : List Element) (element : Element) : Bool := found.any (·.header.id == element.header.id)

/-- The Calls of the called process `element` belongs to, none at the root process's level. -/
def callersOf (program : Program) (element : Element) : List Element :=
  ((program.processOf element.header).map (callers program)).getD []

/-- `found` and, round by round, what `next` gives for its members, each once, until a round adds none. -/
def outwardFrom (program : Program) (next : Element → List Element) : Nat → List Element → List Element
  | 0, found => found
  | fuel + 1, found =>
    let around := found.flatMap next
    let fresh := program.elements.filter fun other => holdsId around other && !holdsId found other
    if fresh.isEmpty then found else outwardFrom program next fuel (found ++ fresh)

/-- `found` and the Calls of the called processes its members belong to, outward (`outwardFrom`). -/
def callerClosure (program : Program) (fuel : Nat) (found : List Element) : List Element :=
  outwardFrom program (callersOf program) fuel found

/-- The catchers of `element`'s own process level: a catching boundary of it or of an enclosing Activity, which also passes
its host, and a catching Event Sub-Process of an enclosing Scope or of the process level. -/
def levelCatchers (reading : Reading) (program : Program) (element : Element) : List Visit :=
  let chain := (if element.envelope?.isSome then [element] else []) ++
    ancestors program program.elements.length element.header.parent
  let atHost (host : Element) : List Visit :=
    (((host.envelope?.map (·.boundaries)).getD []).filter (reading.catchesRaise ·.subscription)).flatMap
        (fun boundary => [Visit.fires boundary, Visit.passes host]) ++
      ((host.scope?).map fun (header, _) =>
        (startingSubProcesses (program.children (some header.id)) reading.catchesRaise).map Visit.enters).getD []
  let top := (chain.getLast?).getD element
  chain.flatMap atHost ++ (startingSubProcesses (program.siblings top.header) reading.catchesRaise).map Visit.enters

/-- The called instances `call` was entered from, as `entries` say. -/
def withins (entries : List Entry) (call : ElementId) : List (Option ElementId) :=
  (entries.filter (·.1 == call)).map (·.2)

/-- `found` and, round by round, the instances around its members along `entries`, leaving only a Call `passes` admits, until
a round adds none: at most one round per entry (`Kernel.Laws.Admission.Flow.outward_settled`). -/
def outward (entries : List Entry) (passes : ElementId → Bool) : Nat → List (Option ElementId) → List (Option ElementId)
  | 0, found => found
  | fuel + 1, found =>
    let fresh := ((found.flatMap fun top => match top with
      | some id => if passes id then withins entries id else []
      | none => []).filter (!found.contains ·)).eraseDups
    if fresh.isEmpty then found else outward entries passes fuel (found ++ fresh)

/-- Whether a chain of Calls around the instance `entry` was made from may hold its Call, so that it starts a recursive
instance. -/
def recurs (entries : List Entry) (entry : Entry) : Bool :=
  (outward entries (fun _ => true) entries.length [entry.2]).contains (some entry.1)

/-- The elements a raise passes next from `raise`: inside a called instance its Call, wherever it was entered from; outside
every one, any Call of the process it lies in. -/
def passing (program : Program) (entries : List Entry) (raise : Raise) : List Raise :=
  match raise.2 with
  | none => (callersOf program raise.1).map (·, none)
  | some id => match program.element? id with
    | some call => (withins entries id).map (call, ·)
    | none => []

/-- What a raise passing `calls` leads to: each Call is passed, which writes its outputs, and the raise goes on from it. -/
def passed (calls : List Raise) : List Task :=
  calls.flatMap fun call => [.visit (.passes call.1, call.2), .raise call]

/-- Where a raise from `element` may be caught: a boundary of the element itself, if it is an Activity or Scope, or of
an enclosing one, whose host it interrupts and passes, an Event Sub-Process of an enclosing Scope or of the process
level, and from a called process's level a Call's catchers in its caller. Any raised kind and code counts. -/
def catchers (reading : Reading) (program : Program) (element : Element) : List Visit :=
  (callerClosure program program.elements.length [element]).flatMap fun origin =>
    levelCatchers reading program origin ++ (callersOf program origin).map Visit.passes

/-- Whether an element is a compensation handler: a Compensation Activity (`Element.isCompensationActivity`) or a
Compensation Event Sub-Process. An admitted program marks no Event Sub-Process with another start
(`Kernel.Laws.AdmissionRegistry.markedStart_of_admit`), whose end completes its parent as a handler's does not. -/
def handler (reading : Reading) (element : Element) : Bool :=
  element.isCompensationActivity ||
    ((element.scope?).bind fun (_, payload) => payload.kind.start?).any reading.compensationStart

/-- Every element declared in `level` and the Scopes it holds. -/
def declaredIn (program : Program) : Nat → List Element → List Element
  | 0, _ => []
  | fuel + 1, level => level.flatMap fun element =>
    element :: ((element.scope?).map fun (header, _) => declaredIn program fuel (program.children (some header.id))).getD []

/-- The Activities and Scopes whose records a handler compensates: the Activities naming it, and a Compensation Event
Sub-Process's Scope. -/
def subjectsOf (program : Program) (handler : Element) : List ElementId :=
  (program.elements.filter fun subject =>
      ((subject.envelope?.map (·.compensationHandlers)).getD []).contains handler.header.id).map (·.header.id) ++
    if handler.isCompensationActivity then [] else handler.header.parent.toList

/-- Whether a record left in `parent` may reach `level`, `none` a process level: no Scope from `parent` outward keeps it
before `level`. Running out of fuel, which only a cycle of Scopes does, answers yes. -/
def handedUp (program : Program) (level : Option ElementId) : Nat → Option ElementId → Bool
  | 0, _ => true
  | fuel + 1, parent => parent == level || match parent.bind program.element? with
    | some scope => ((scope.envelope?.map (·.compensationHandlers)).getD []).isEmpty && handedUp program level fuel scope.header.parent
    | none => level.isNone

/-- Whether a throw in `level`, `none` a process level, may find a record the handler `element` runs for: one of a subject
inside `level` that no Scope between them keeps. A Scope retains its own record in its parent once it completed, and
hands the records in it on there unless it has a handler, which then compensates them itself (BPMN 2.0.2 §13.5.5). -/
def handedTo (program : Program) (level : Option ElementId) (element : Element) : Bool :=
  (subjectsOf program element).any fun id => (program.element? id).any fun subject =>
    handedUp program level program.elements.length subject.header.parent

/-- The handlers `Reading.begins` lists for the throw `thrower`, `none` where it has no entry. -/
def tabled (reading : Reading) (thrower : ElementId) : Option (List ElementId) :=
  (reading.begins.find? (·.1 == thrower)).map (·.2)

/-- The handlers a Compensation throw or Cancel End may begin, as `Reading.begins` lists them. Which records it finds is the
run's; any may be there. -/
def handlersOf (reading : Reading) (program : Program) (thrower : Element) : List Element :=
  ((tabled reading thrower.header.id).getD []).filterMap program.element?

/-- What the completion of the handler `element` makes of the throws that may have begun it: every handler one of them may
begin and each one's continuation, each once however many throws share their handlers. -/
def fellows (reading : Reading) (program : Program) (element : Element) : List Visit :=
  let own := reading.begins.filter (·.2.contains element.header.id)
  (program.elements.filter fun other => handler reading other && own.any (·.2.contains other.header.id)).map Visit.enters ++
    (program.elements.filter fun thrower => reading.compensates thrower && own.any (·.1 == thrower.header.id)).map Visit.completes

/-- The subscriptions a Signal or Conditional catch, boundary or Event Sub-Process start of `element` holds, as visits:
a catch completes, a boundary fires, an Event Sub-Process begins. -/
def catching (picks : Subscription → Bool) (element : Element) : List Visit :=
  let caught := ((element.event?.bind (·.2.catch?)).filter picks).map fun _ => Visit.completes element
  let attached := ((element.envelope?.map (·.boundaries)).getD []).filter (picks ·.subscription) |>.map Visit.fires
  let started := (((element.scope?).bind fun (_, payload) => payload.kind.start?).filter picks).map fun _ =>
    Visit.enters element
  caught.toList ++ attached ++ started.toList

def signalled (subscription : Subscription) : Bool := (triggerView subscription.trigger).signal.isSome
def conditional (subscription : Subscription) : Bool := subscription.trigger.condition?.isSome

/-- Whether one throw may resume subscriptions to both Signals: they have one address, the `signalRef` under
`SignalNames.identifier` (PC-SIGNAL-02), two that name none alike. Under `SignalNames.addresses`, whose name may be an
expression, any two may. An equality, so that the Signals of a program fall into classes (`broadcasts`). -/
def sameSignal (program : Program) (left right : SignalTrigger) : Bool :=
  match program.options.signalNames with
  | .identifier => left.signalRef == right.signalRef
  | .addresses => true

/-- The Signal a run of `element` throws. -/
def thrownSignal (element : Element) : Option SignalTrigger :=
  (element.event?.bind (·.2.throw?)).bind fun thrown => (throwView thrown).signal

/-- The Signal subscriptions a Signal throw of `element` may resume, any of the program to its Signal (BPMN 2.0.2 §10.5.1,
`sameSignal`). -/
def signalsCaught (program : Program) (element : Element) : List Visit :=
  match thrownSignal element with
  | some signal => program.elements.flatMap (catching fun subscription =>
      (triggerView subscription.trigger).signal.any (sameSignal program signal))
  | none => []

/-- Every Conditional catch, boundary and Event Sub-Process start of the program, which a write may resume. -/
def conditionalCatches (program : Program) : List Visit := program.elements.flatMap (catching conditional)

/-- The visits a token's leaving `element` makes in the same closure beside its flows: the catchers of its raise, the
handlers its Compensation throw or Cancel End begins and, when it is a handler that completes, the other handlers of
every trigger that may begin it and that trigger's continuation; and every Signal catch a Signal throw may resume in the
instance (`signalsCaught`, CIB-OP-0019). -/
def beyond (reading : Reading) (program : Program) (element : Element) (completes : Bool) : List Visit :=
  let raised := if reading.raises element then catchers reading program element else []
  raised ++ besides reading program element completes
where
  /-- What `beyond` makes besides the catchers of a raise. -/
  besides (reading : Reading) (program : Program) (element : Element) (completes : Bool) : List Visit :=
    let compensated := if reading.compensates element then (handlersOf reading program element).map Visit.enters else []
    let continued := if completes && handler reading element then fellows reading program element else []
    compensated ++ continued ++ signalsCaught program element

/-- How a walk proceeds: `stop` names the elements that only begin, and `ascends` whether a token ending in a Scope may
complete it, a called process's end its Calls, and a looping element's instance begin the next (`Reading.nextInstance`). A branch walk does not
ascend: completing the Scope that holds the split waits for every branch. -/
structure Walk where
  stop : Element → Bool
  ascends : Bool
  /-- The Scopes and Calls whose completion an ascent may visit: every one, unless a pairwise comparison stops below the
  Scopes its two units share (`Concurrency.signalFanOut`). -/
  ascendsInto : ElementId → Bool := fun _ => true
  /-- The elements of which an occurrence may be held while the unit runs, so that its writes may release it: every one,
  unless a split's origin excludes it (`Concurrency.heldBeside`). What the unit begins itself it may release whatever
  this answers. -/
  mayWait : Element → Bool := fun _ => true

/-- The visits a fired boundary's tokens make. -/
def firedVisits (program : Program) (boundary : Boundary) : List Visit := (flowTargets program boundary.outgoing).map Visit.enters

/-- The visits a token leaving `element` makes on its own way: its flows and Link, and under `ascends` its parent's
completion or, at a called process's level, its Calls'; a handler completes no parent. -/
def onwardVisits (reading : Reading) (program : Program) (walk : Walk) (element : Element) : List Visit :=
  let next := (continuing program element).map Visit.enters
  let ascent := if walk.ascends && next.isEmpty && !handler reading element then
      match element.header.parent with
      | some parent => if walk.ascendsInto parent then ((program.element? parent).map Visit.completes).toList else []
      | none => ((program.processOf element.header).map fun process =>
          ((callers program process).filter (walk.ascendsInto ·.header.id)).map Visit.completes).getD []
    else []
  next ++ ascent

/-- Whether a token leaving `element` ends at its process level and so, where `walk` ascends into it, completes `call`. -/
def returns (reading : Reading) (program : Program) (walk : Walk) (element : Element) (call : ElementId) : Bool :=
  walk.ascends && (continuing program element).isEmpty && !handler reading element && element.header.parent.isNone &&
    walk.ascendsInto call

/-- `onwardVisits` from a visit lying in the called instance `top` started (`Taken`): a token ending at that instance's
process level completes only that Call, wherever it was entered from (`Kernel.Feature.Work.Call`); outside every one, every
Call of its process. -/
def onwardAlong (reading : Reading) (program : Program) (walk : Walk) (entries : List Entry) (element : Element)
    (top : Option ElementId) : List Task :=
  match top with
  | none => visiting (onwardVisits reading program walk element) none
  | some id =>
    if element.header.parent.isSome then visiting (onwardVisits reading program walk element) (some id)
    else visiting ((continuing program element).map Visit.enters) (some id) ++
      match program.element? id with
      | some call => if returns reading program walk element id then
          (withins entries id).map fun within => .visit (Visit.completes call, within)
        else []
      | none => []

/-- The visits after `element` completes: its own way on (`onwardVisits`) and what it makes beside it (`beyond`). -/
def after (reading : Reading) (program : Program) (walk : Walk) (element : Element) : List Visit :=
  onwardVisits reading program walk element ++ beyond reading program element true

/-- What `element`'s completion queues by signal, beside the tokens of its own way on (`onwardVisits`): what it makes
beside it (`beyond`: a raise's catchers, the handlers it begins, a handler's fellows and its trigger's continuation) and
a loop's next instance or its body's finish (`Kernel.Feature.MultiInstance.countInstance`), read as the loop running
again, since the body stands until then. -/
def queuedBeside (reading : Reading) (program : Program) (element : Element) : List Visit :=
  beyond reading program element true ++
    if ((element.envelope?).bind (·.multiInstance)).isSome then [.enters element] else []

/-- The level a Call's entry opens: the children of the called processes its selector binds at its caller's
deployment. -/
def calledLevel (program : Program) (element : Element) : List Element :=
  ((element.activity?.bind fun (_, payload) => payload.work.call?).map fun work =>
    (program.calledProcessFor program.options.calledElementResolution (program.caller element.header)
      work).flatMap program.processChildren).getD []

/-- The none starts of the level a Call's entry opens. The entry begins only the first of the bound process's
(`Kernel.Feature.Work.Call.invoke`); every one is taken, since the selector may bind any process of the level. -/
def calledStarts (program : Program) (element : Element) : List Element :=
  (calledLevel program element).filter fun child => child.start?.any fun (_, payload) => payload.subscription.isNone

/-- What the entry of an element begins in the level it opens (`levelEntry`). -/
structure LevelEntry where
  /-- What begins with the level. -/
  begun : List Element
  /-- The Event Sub-Processes whose Conditional start may hold as the level opens. -/
  fired : List Element

/-- What the entry of `element` begins in the level it opens, a Scope's children or the instance a Call starts: `begun`, its
start Events or, without one, the children no flow leads to (`Kernel.Feature.Scopes.behaveSubProcess`), at a Call the
called none starts (`Kernel.Feature.Work.Call.invoke`); and `fired`, the Event Sub-Processes whose Conditional start may hold
already, which the entry evaluates as it opens the level (`Kernel.Step.afterEntry`, `Kernel.Step.openInstance`), before
anything begun there runs. Nothing for any other element. The one list of what an entry begins: every check that walks from an
entry or holds its firings against other work reads it. What only counts the tokens of a level reads that level's elements
instead (`Level.begunOnEntry` and `Occurrences.arrivesTwice` along its flows, which join no Event Sub-Process to them;
`Occurrences.concurrentLevel`, which counts one that does not interrupt by itself), and whether a walk goes on inside a Scope is
`begunInside`. What hangs on the element itself, a boundary or an Event-Based Gateway's arm, lies outside the level, so an
instance of a loop begins it no more than a token there does. -/
def levelEntry (program : Program) (element : Element) : LevelEntry :=
  match element.scope? with
  | some (header, _) =>
    { begun := program.enteredChildren header.id
      fired := startingSubProcesses (program.children (some header.id)) conditional }
  | none =>
    { begun := calledStarts program element
      fired := startingSubProcesses (calledLevel program element) conditional }

/-- The visits of `levelEntry`. -/
def enteredVisits (program : Program) (element : Element) : List Visit :=
  ((levelEntry program element).begun ++ (levelEntry program element).fired).map Visit.enters

/-- What a Call's entry begins in the called instance it starts, in the same closure (`levelEntry`, issue #219). Apart from
`entering`, since these visits lie in that instance and carry the Call. -/
def calledEntry (program : Program) (element : Element) : List Visit :=
  if element.scope?.isSome then [] else enteredVisits program element

/-- The visits beginning `element` makes in its own process: what a Scope's entry begins in it (`levelEntry`) and, as before
it completes, its flows; a loop that may run no instance completes at once; a Conditional boundary and an Event-Based
Gateway's Conditional arm may fire on entry. A Call's entry into its called instance is `calledEntry`. -/
def entering (reading : Reading) (program : Program) (element : Element) : List Visit :=
  let conditions := ((element.envelope?.map (·.boundaries)).getD []).filter (conditional ·.subscription) |>.map Visit.fires
  let arms := if (element.gateway?.any fun (_, payload) => (routing payload).waits) then
      (flowTargets program element.outgoing).flatMap fun arm =>
        if (arm.event?.bind (·.2.catch?)).any conditional then [Visit.completes arm] else []
    else []
  let nested := if element.scope?.isSome then enteredVisits program element else []
  conditions ++ arms ++ nested ++ (if reading.mayRunNone element then [Visit.completes element] else [])

/-- Whether a stop runs through anyway: a loop that may run no instance, or a Conditional catch whose condition may hold
on arrival. -/
def runsThrough (reading : Reading) (element : Element) : Bool :=
  reading.mayRunNone element || (element.event?.bind (·.2.catch?)).any conditional

/-- The subscription a visit resumes or catches with: a catch's, a boundary's, an Event Sub-Process's start. -/
def visitSubscription : Visit → Option Subscription
  | .completes caught => caught.event?.bind (·.2.catch?)
  | .fires boundary => some boundary.subscription
  | .enters element => (element.scope?).bind fun (_, payload) => payload.kind.start?
  | .passes _ => none
  | .released _ => none

/-- The batches of `wakes`, resumptions of Signal subscriptions: each Signal they catch with all one broadcast of it
resumes (`sameSignal`). -/
def broadcasts (program : Program) (wakes : List Visit) : List (SignalTrigger × List Visit) :=
  let caught (visit : Visit) : Option SignalTrigger := (visitSubscription visit).bind fun subscription =>
    (triggerView subscription.trigger).signal
  let rec distinct : List SignalTrigger → List SignalTrigger
    | [] => []
    | signal :: rest => signal :: (distinct rest).filter (!sameSignal program signal ·)
  (distinct (wakes.filterMap caught)).map fun signal =>
    (signal, wakes.filter fun visit => (caught visit).any (sameSignal program signal))

/-- Whether a write of `written` may make true the Conditional subscription `visit` resumes: under
`ConditionalRetrigger.edge` only a write of a name its condition reads can turn it true (BPMN 2.0.2 Tables 10.89, 10.90);
under `eachWrite` every write its filters pass fires it while it holds (CIB-EXT-0035). -/
def mayMakeTrue (program : Program) (written : NameSet) (visit : Visit) : Bool :=
  (visitSubscription visit).any fun subscription => (subscription.trigger.condition?).any fun trigger =>
    trigger.variableName.all (fun name => written.all || written.names.contains name) &&
      (program.options.conditionalRetrigger == .eachWrite || (expressionReads trigger.condition).meets written)

/-- Whether `element` has a Data Input Association, its envelope's or a Call's, whose source may be unavailable: one that
reads a name, since a literal never leaves it unavailable. This is whether an instance's input may hold, distinct from a
held Multi-Instance body's count or collection (`heldLoopReads`). No name counts as present, a loop's item included, the
element's own instance's too: a command may delete it (`removeVariables`) at any wait before the read, an instance's own
`asyncBefore` job included, so the reader may enter the held state; and a write with `WriteRule.own`, which no
`UndeclaredWrite` restricts (`Feature.Data.landing`: a delivery's locals through `Ctx.frameWrite`, a Script's
`setLocal`, a worker's locals), may land it again, so a write of it may release the reader (third and fourth K5b reviews, B5-B7:
`held-carried-offers` reached, a held framed occurrence without its frame, and a release outside `holders`, on admitted
models; `packages/kernel/test/held-loop-item.test.ts`). -/
def holdsInput (element : Element) : Bool :=
  (((element.envelope?.map (·.inputs)).getD []) ++ callInputs element).any fun mapping =>
    decide (mapping.dialect = .dataAssociation) &&
      ((sourceReads mapping.source).all || !(sourceReads mapping.source).names.isEmpty)

/-- Whether an occurrence of `element` may wait in the Ready state for an unavailable InputSet (BPMN 2.0.2 §10.4.2), so
that a later write may release it: an Activity, embedded Sub-Process or Transaction with a Data Input Association whose
source may be unavailable (`holdsInput`), or a Multi-Instance body under `MultiInstanceInputFailure.hold` whose count or
collection reads a name (`heldLoopReads`), since a literal never leaves it unavailable. An Event Sub-Process holds as
an Activity does (R-24): its interruption ran at its trigger, so its release enters it. -/
def mayHold (program : Program) (element : Element) : Bool :=
  let loop := heldLoopReads program element
  element.envelope?.isSome && (holdsInput element || loop.all || !loop.names.isEmpty)

/-- Every element that may hold (`mayHold`). It reads the program alone, so a walk settles it once and not per visit. -/
def holders (program : Program) : List Element := program.elements.filter (mayHold program)

/-- The releases of every element that may hold (`mayHold`). -/
def releasable (program : Program) : List Visit := (holders program).map Visit.released

/-- The releases a write of `written` may make: of every element that may hold, `held`, beside the writer (`mayWait`), and whose
availability reads such a name. -/
def releasedBy (program : Program) (held : List Element) (written : NameSet) (mayWait : Element → Bool) : List Visit :=
  (held.filter fun element => (releaseReads program element).meets written && mayWait element).map Visit.released

/-- What a write of `written` evaluates of the open Conditionals: the condition of each it may make true, every name it
reads. -/
def wokenReads (program : Program) (written : NameSet) : NameSet :=
  ((conditionalCatches program).filter (mayMakeTrue program written)).foldl (fun found visit =>
    found.union ((((visitSubscription visit).bind (·.trigger.condition?)).map fun trigger =>
      expressionReads trigger.condition).getD {})) {}

/-- What one write of `written` may wake: the Conditional resumptions it may make true (`mayMakeTrue`) and the releases
of the held occurrences whose availability it may change (`releaseReads`), deletions included. -/
def writeWakes (program : Program) (written : NameSet) : List Visit :=
  (conditionalCatches program).filter (mayMakeTrue program written) ++ releasedBy program (holders program) written fun _ => true

/-- The subscriptions a raise is offered on its way outward along `chain`, an element and those that enclose it, as the
run's search offers them (`Kernel.Feature.Propagation.searchScopes`): each element's boundaries, then the Event Sub-Processes
beside it, none while it is an interrupting one, whose parent starts no new Event Handler (BPMN 2.0.2 §13.5.4), and never
itself. Past a compensation handler nothing is offered: its context stands for a subject that has completed. The walk's own
catchers (`levelCatchers`) count every one instead, since a visit too many only adds conflicts. -/
def raiseOffers (reading : Reading) (program : Program) : List Element → List Subscription
  | [] => []
  | inner :: around =>
    ((inner.envelope?.map (·.boundaries)).getD []).map (·.subscription) ++
      if handler reading inner then [] else
        (if reading.interrupts inner then [] else
          (program.siblings inner.header).filterMap fun start =>
            if start.header.id == inner.header.id then none else (start.scope?).bind (·.2.kind.start?)) ++
          raiseOffers reading program around

/-- Whether a catcher the run offers a raise from `element` within its own process level (`raiseOffers`) surely takes an Error of
`code` (`none`: any code; `Reading.catchesError`). A catcher in a caller is not counted, since another caller may lack it. -/
def caughtWithin (reading : Reading) (program : Program) (element : Element) (code : Option String) : Bool :=
  (raiseOffers reading program (element :: ancestors program program.elements.length element.header.parent)).any
    (reading.catchesError · code)

/-- Every Call Activity with the elements declared in the processes its selector binds. -/
def callInteriors (program : Program) : List (Element × List Element) :=
  program.elements.filterMap fun element => (element.activity?.bind fun (_, payload) => payload.work.call?).map fun work =>
    (element, (program.calledProcessFor program.options.calledElementResolution (program.caller element.header)
      work).flatMap fun process => declaredIn program program.elements.length (program.processChildren process))

/-- `found` and, round by round, the Calls of `interiors` with a member of `found` inside that `passes` admits, until a round
adds none: at most one round per Call (`Kernel.Laws.Admission.Flow.raisersOf_settled`). -/
def raisersOf (interiors : List (Element × List Element)) (passes : Element → Bool) : Nat → List Element → List Element
  | 0, found => found
  | fuel + 1, found =>
    let fresh := interiors.filter fun (call, inner) => !holdsId found call && inner.any fun member =>
      holdsId found member && passes member
    if fresh.isEmpty then found else raisersOf interiors passes fuel (found ++ fresh.map (·.1))

/-- An Error some element may raise, its code (`none`: any code), with that element and every Call it may escape to. -/
structure Escape where
  code : Option String
  raisers : List Element

/-- The Errors the program's elements may raise (`Reading.errorCode`), each with the Calls whose called processes let it
escape, at any depth there, through elements whose own process level does not surely take it (`caughtWithin`). -/
def escaping (reading : Reading) (program : Program) : List Escape :=
  let interiors := callInteriors program
  program.elements.filterMap fun element =>
    if (element.activity?.bind fun (_, payload) => payload.work.call?).isSome then none
    else (reading.errorCode element).map fun code =>
      { code, raisers := raisersOf interiors (!caughtWithin reading program · code) interiors.length [element] }

/-- The codes of the Errors `element`'s run may raise that no catcher of its own process level surely takes, `none` standing
for any code. -/
def escapingCodes (reading : Reading) (program : Program) (errors : List Escape) (element : Element) : List (Option String) :=
  (errors.filter fun error => holdsId error.raisers element && !caughtWithin reading program element error.code).map (·.code)

/-- The whole instance an Error that no catcher takes ends under `UnhandledError.failsInstance` (BPMN 2.0.2 Table 10.88,
"termination of the Process instance"; `Kernel.Feature.Propagation.unhandledError`), which removes every sibling
branch's and instance's work as an interruption does (issue #81). -/
def unhandled (reading : Reading) (program : Program) (element : Element) : List Withdrawal :=
  if program.options.unhandledError == .failsInstance && !(escapingCodes reading program (escaping reading program) element).isEmpty then
    [{ source := element.header.id, root := none, inclusive := false, everything := true }]
  else []

/-- What `element` contributes when it runs: its reads, its shared and own writes, and the regions its run may remove
beyond its flows, the whole instance when it may raise an Error no catcher takes (`unhandled`). Every path that counts a
run counts all three. -/
structure Contribution where
  footprint : Footprint
  locals : List String
  withdraws : List Withdrawal

/-- `contribution` without the regions, which a walk reads off its finished entries (`escaped`). -/
def running (reading : Reading) (program : Program) (element : Element) : Contribution :=
  { footprint := { reads := (footprint program element).reads
                   writes := (footprint program element).writes.union (reading.writes element) }
    locals := reading.locals element
    withdraws := [] }

def contribution (reading : Reading) (program : Program) (element : Element) : Contribution :=
  { running reading program element with withdraws := unhandled reading program element }

/-- The whole instance for every run a walk took whose Error may escape it: one no catcher of its own process level surely
takes, nor one of the level of any Call along some chain of `entries` out of every called instance (issue #81). -/
def escaped (reading : Reading) (program : Program) (entries : List Entry) (runs : List Raise) : List Withdrawal :=
  if program.options.unhandledError == .failsInstance then
    let errors := escaping reading program
    (runs.filter fun run => (escapingCodes reading program errors run.1).any fun code =>
      (outward entries (fun id => (program.element? id).all fun call => !caughtWithin reading program call code)
        entries.length [run.2]).contains none).map fun run =>
      { source := run.1.header.id, root := none, inclusive := false, everything := true }
  else []

/-- Whether `element` is a Terminate End, which ends everything in the Scope or process level it sits in. -/
def terminates (element : Element) : Bool :=
  (element.event?.bind (·.2.throw?)).any fun thrown => (throwView thrown).terminates

/-- The region beginning `element` removes: an interrupting Event Sub-Process's and a Terminate End's parent. -/
def removal (reading : Reading) (element : Element) : List Withdrawal :=
  if reading.interrupts element || terminates element then
    [{ source := element.header.id, root := element.header.parent, inclusive := false }]
  else []

/-- The region completing an instance of `element` may remove: the body of a parallel loop with a completion condition,
which the instance that makes it true ends with every instance still running (BPMN 2.0.2 §13.3.7). Under the loop's
`asyncAfter` a job counts each instance in a closure of its own (R-04); the Activity's marks the body alone. -/
def earlyEnd (reading : Reading) (element : Element) : List Withdrawal :=
  if !reading.nextInstance element && ((element.envelope?).bind (·.multiInstance)).any fun loop =>
      loop.completionCondition.isSome && !loop.asyncAfter then
    [{ source := element.header.id, root := some element.header.id, inclusive := true }]
  else []

/-- The region an interrupting boundary's firing removes: its host with everything in it. -/
def interruption (program : Program) (boundary : Boundary) : List Withdrawal :=
  if boundary.interrupting then
    ((program.boundary? boundary.id).map fun (host, _) =>
      { source := host.header.id, root := some host.header.id, inclusive := true }).toList
  else []

/-- The element a resumed Signal subscription waits on: a catch and the Event-Based Gateway it is an arm of, a
boundary's host, an Event Sub-Process's Scope or, at a called process's level, the Calls whose entry opens it. -/
def anchors (program : Program) : Visit → List ElementId
  | .completes caught =>
    caught.header.id :: (program.flows.filter (·.target == caught.header.id)).filterMap fun flow =>
      if (program.element? flow.source).any (·.gateway?.any fun (_, payload) => (routing payload).waits) then
        some flow.source
      else none
  | .fires boundary => ((program.boundary? boundary.id).map (·.1.header.id)).toList
  | .enters started =>
    match started.header.parent with
    | some parent => [parent]
    | none => ((program.processOf started.header).map fun process => (callers program process).map (·.header.id)).getD []
  | .passes _ => []
  | .released _ => []

/-- The Activities and Scopes whose records a Compensation throw or Cancel End of `element` may compensate: a handler's
subject is the Activity naming it, a Compensation Event Sub-Process's its Scope. A record exists only once its subject
completed. -/
def compensated (reading : Reading) (program : Program) (element : Element) : List ElementId :=
  if reading.compensates element then (handlersOf reading program element).flatMap (subjectsOf program) else []

/-- Whether a resumption ends the subscription it resumes: a catch's, and that of an interrupting boundary or Event
Sub-Process start. -/
def takesSubscription (reading : Reading) : Visit → Bool
  | .completes _ => true
  | .fires boundary => boundary.interrupting
  | .enters started => reading.interrupts started
  | .passes _ => false
  | .released _ => false

/-- The standing things a unit that runs the elements `completed` and writes `written` acts on: what hangs on the anchors
of every subscription one of its Signal throws may resume (`signalsCaught`) or its writes may make true (`mayMakeTrue`),
and the records its Compensation throws and Cancel Ends may compensate. What resumed the unit itself is not its own use:
one batch of signals resumes everything a throw or a write wakes before any token moves. -/
def usesOf (reading : Reading) (program : Program) (completed : List ElementId) (written : NameSet) : List Use :=
  let ran := completed.eraseDups.filterMap program.element?
  let woken := if written.all || !written.names.isEmpty then
      (conditionalCatches program).filter (mayMakeTrue program written)
    else []
  let resumes (tag : UseTag) (visit : Visit) : List Use :=
    (anchors program visit).map fun id => { tag, id, takes := takesSubscription reading visit }
  (ran.flatMap (signalsCaught program)).flatMap (resumes .signals) ++ woken.flatMap (resumes .writes) ++
    (ran.flatMap (compensated reading program)).map fun id => { tag := .compensates, id, takes := true }

/-- The resumptions of the Signal subscriptions beginning `element` opens and leaves waiting: its catch and its
boundaries when it `stops` there, an Event-Based Gateway's Signal arms, and the Signal Event Sub-Process starts of a
Scope's interior or of the level a Call's entry opens. -/
def opened (program : Program) (element : Element) (stops : Bool) : List Visit :=
  let caught := if stops && (element.event?.bind (·.2.catch?)).any signalled then [Visit.completes element] else []
  let attached := if stops then
      ((element.envelope?.map (·.boundaries)).getD []).filter (signalled ·.subscription) |>.map Visit.fires
    else []
  let arms := if (element.gateway?.any fun (_, payload) => (routing payload).waits) then
      (flowTargets program element.outgoing).filter (fun arm => (arm.event?.bind (·.2.catch?)).any signalled) |>.map
        Visit.completes
    else []
  let started := ((element.scope?).map fun (header, _) =>
    (startingSubProcesses (program.children (some header.id)) signalled).map Visit.enters).getD []
  caught ++ attached ++ arms ++ started ++ (startingSubProcesses (calledLevel program element) signalled).map Visit.enters

/-- The Scopes enclosing `element`, innermost first, when that list is closed: the parent of `element` and of every
member is a member or no element of the program. -/
def chainOf (program : Program) (element : Element) : Option (List Element) :=
  let chain := ancestors program program.elements.length element.header.parent
  if (element :: chain).all fun member => member.header.parent.all fun parent =>
      chain.any (·.header.id == parent) || (program.element? parent).isNone then some chain
  else none

/-- `element` and every Call around the called process it belongs to, outward, when that list is closed: every Call of
the called process a member belongs to is a member. A call cycle is closed and refuses nothing. -/
def originsOf (program : Program) (element : Element) : Option (List Element) :=
  let origins := callerClosure program program.elements.length [element]
  if origins.all fun member => (callersOf program member).all (holdsId origins) then some origins else none

/-- Whether `withdrawal`'s region holds `element` itself, read from `chain`, the Scopes enclosing it: its root's own
occurrence when `inclusive`, an element inside its root, or at `root = none` an element of its source's process level. -/
def regionHolds (program : Program) (withdrawal : Withdrawal) (element : Element) (chain : List Element) : Bool :=
  match withdrawal.root with
  | some root => (withdrawal.inclusive && element.header.id == root) || chain.any (·.header.id == root)
  | none => (program.element? withdrawal.source).any fun source =>
    (program.processOf source.header).map (·.definition) == (program.processOf element.header).map (·.definition)

/-- Whether `withdrawal` removes the element `id`: `id` lies in its region, or in a called process a Call in it calls,
read from the closed set of `id`'s element and the Calls around it (`originsOf`) and each one's closed chain
(`chainOf`); `none` where a set is not closed, so a search cut short by its fuel settles nothing. -/
def removesChecked (program : Program) (withdrawal : Withdrawal) (id : ElementId) : Option Bool :=
  if withdrawal.everything then some true
  else match program.element? id with
    | none => some false
    | some element => (originsOf program element).bind fun origins =>
      let held := origins.map fun origin => (chainOf program origin).map (regionHolds program withdrawal origin)
      if held.all (·.isSome) then some (held.any (·.getD false)) else none

/-- Where a run of `element` stands: in the Scope that declares it, or at a called process's level in one of its Calls; a
compensation handler beside the throw or Cancel End that began it, one of those `Reading.begins` lists it for, which may stand
outside the Sub-Process that declares the handler and outlive it (`Kernel.Feature.Compensation.beginHandler`). `none` at the
root process's level, which nothing holds, and for a handler while a throw of the program has no entry there. -/
def standsIn (reading : Reading) (program : Program) (element : Element) : Option (List Element) :=
  if handler reading element then
    let throwers := program.elements.filter reading.compensates
    if throwers.all fun thrower => (tabled reading thrower.header.id).isSome then
      some (throwers.filter fun thrower => ((tabled reading thrower.header.id).getD []).contains element.header.id)
    else none
  else match element.header.parent with
    | some parent => (program.element? parent).map ([·])
    | none => (program.processOf element.header).map (callers program)

/-- Whether a way outward that has reached `member` meets what `withdrawal` removes: its root, when `inclusive`, what the root
declares, or at `root = none` an element of its source's process level. A way `standsIn` does not settle, or `found` has not
followed, counts as meeting it. -/
def regionMeets (reading : Reading) (program : Program) (withdrawal : Withdrawal) (found : List Element) (member : Element) : Bool :=
  (match withdrawal.root with
    | some root => (withdrawal.inclusive && member.header.id == root) || (!handler reading member && member.header.parent == some root)
    | none => (program.element? withdrawal.source).any fun source =>
      (program.processOf source.header).map (·.definition) == (program.processOf member.header).map (·.definition)) ||
    match standsIn reading program member with
    | some around => !around.all (holdsId found)
    | none => handler reading member || member.header.parent.isSome

/-- Whether `withdrawal` may remove a run of the element `id`: some way outward from it (`standsIn`) meets the region. A
handler ends with a throw in the region that may have begun it, also where it is declared outside the region
(COMPENSATION-SEMANTICS-SPEC I2), and outlives a region that declares it where only throws outside begin it. Another throw may
have begun the handler, so this answers more than the run removes; what excuses a conflict asks `surelyRemoves`. -/
def mayRemove (reading : Reading) (program : Program) (withdrawal : Withdrawal) (id : ElementId) : Bool :=
  withdrawal.everything || (program.element? id).any fun element =>
    let found := outwardFrom program (fun member => (standsIn reading program member).getD []) program.elements.length [element]
    found.any (regionMeets reading program withdrawal found)

/-- Whether `withdrawal` surely removes `id`: `removesChecked` settles that it does. -/
def surelyRemoves (program : Program) (withdrawal : Withdrawal) (id : ElementId) : Bool :=
  (removesChecked program withdrawal id).getD false

/-- The names of `subscriptions`' conditions (`conditionNames`) and, as they open, of what opening them evaluates
(`armingReads`). -/
def subscriptionNames (program : Program) (opening : Bool) (subscriptions : List Subscription) : NameSet :=
  subscriptions.foldl (fun found subscription =>
    found.union ((((subscription.trigger.condition?).map
      (conditionNames program.options.conditionalRetrigger opening)).getD {}).union
        (if opening then armingReads subscription.trigger else {}))) {}

/-- The subscriptions `element` opens as it begins (`opening`) or ends as it completes: its boundaries, its
catch, the Event Sub-Process starts of the level its entry opens (a Scope's children, a Call's called processes'), an
Event-Based Gateway's arms, and at the opening of a root start Event the root level's starts. -/
def heldSubscriptions (program : Program) (opening : Bool) (element : Element) : List Subscription :=
  let boundaries := ((element.envelope?.map (·.boundaries)).getD []).map (·.subscription)
  let caught := (element.event?.bind (·.2.catch?)).toList
  let starts (level : List Element) : List Subscription :=
    level.filterMap fun child => (child.scope?).bind fun (_, payload) => payload.kind.start?
  let inner := match element.scope? with
    | some (header, _) => starts (program.children (some header.id))
    | none => starts (calledLevel program element) ++
      if opening && element.start?.isSome && element.header.parent.isNone && !program.inCalledProcess element.header.id then
        starts (program.siblings element.header)
      else []
  let arms := if (element.gateway?.any fun (_, payload) => (routing payload).waits) then
      (flowTargets program element.outgoing).filterMap fun arm => arm.event?.bind (·.2.catch?)
    else []
  boundaries ++ caught ++ inner ++ arms

/-- The names of the Conditional subscriptions that `withdrawals` end by removing what carries them: a boundary's host,
a catch, an Event Sub-Process. -/
def endedBy (reading : Reading) (program : Program) (withdrawals : List Withdrawal) : NameSet :=
  if withdrawals.isEmpty then {}
  else
    program.elements.foldl (fun found element =>
      if withdrawals.any (mayRemove reading program · element.header.id) then
        let own := ((element.envelope?.map (·.boundaries)).getD []).map (·.subscription) ++
          (element.event?.bind (·.2.catch?)).toList ++ ((element.scope?).bind fun (_, payload) => payload.kind.start?).toList
        found.union (subscriptionNames program false (own.filter conditional))
      else found) {}

/-- A visit's identity: its kind and the element or boundary it visits. -/
def visitKey : Visit → Nat × ElementId
  | .enters element => (0, element.header.id)
  | .completes element => (1, element.header.id)
  | .fires boundary => (2, boundary.id)
  | .passes element => (3, element.header.id)
  | .released element => (4, element.header.id)

/-- Whether a walk stops at `element` and only begins it. -/
def stopsAt (reading : Reading) (walk : Walk) (element : Element) : Bool :=
  walk.stop element && !runsThrough reading element

/-- The element a visit runs: one that completes, or that the walk enters and does not stop at. -/
def ranElement (reading : Reading) (walk : Walk) : Visit → Option Element
  | .completes element => some element
  | .enters element => if stopsAt reading walk element then none else some element
  | .fires _ => none
  | .passes _ => none
  | .released _ => none

/-- What a Call's new entry leads to: what its called instance begins, outside every instance too for every entry that may
start a recursive one (`recurs`), and, where the walk already ended that instance or raised in it, what that makes in the
instance it was entered from. -/
def entryTasks (reading : Reading) (program : Program) (walk : Walk) (found : Closure) (entry : Entry) : List Task :=
  match program.element? entry.1 with
  | none => []
  | some call =>
    let looped := if recurs found.entries entry then found.entries.filter (recurs found.entries) else []
    visiting (calledEntry program call) (some entry.1) ++
      visiting ((program.elements.filter fun element => looped.any (·.1 == element.header.id)).flatMap (calledEntry program)) none ++
      (if found.taken.any fun taken => taken.2 == some entry.1 &&
          (ranElement reading walk taken.1).any (returns reading program walk · entry.1) then
        [.visit (.completes call, entry.2)] else []) ++
      if found.raises.any (·.2 == some entry.1) then passed [(call, entry.2)] else []

/-- A walk's answer: what it found, reading too what its writes evaluate (`wokenReads`). -/
def settledReads (program : Program) (found : Closure) : Closure :=
  { found with footprint := found.footprint.union { reads := wokenReads program found.footprint.writes } }

/-- Walk one closure from `begun`. Every element, boundary and passed host is taken at most once per kind of visit and
innermost Call (`Taken`); a write arms every Conditional of the program once, since it may resume one in the same
closure (CIB-EXT-0035). A visit that opens or ends a Conditional subscription, by beginning or completing the element
that holds it (`heldSubscriptions`) or by removing its carrier (`endedBy`), reads the names through which a write
ordered against it changes what it fires (`conditionNames`), so `Footprint.races` refuses a concurrent unit's write
either side of a subscription's lifetime (CIB-OP-0016); opening any other subscription reads what it evaluates once
(`armingReads`). Subscriptions one arming may find true together, a contest the
input's ranking settles where writes after the opening fire one at a time, are read in full: the Conditional arms of an
Event-Based Gateway and an interrupting boundary or Event Sub-Process start may fire on entry (`entering`), so their
completion or removal reads every name a write may make them true through.

A Call's entry begins the called instance it starts (`calledEntry`, issue #219), whose visits carry that Call, as everything
does that they lead to inside the instance. An end of it completes the Call, and its Errors and Escalations reach the Call's
catchers, in every instance the Call was entered from (`Entry`, `onwardAlong`, `passing`), so a Call entered from a further
instance is completed and passed there too. A raise climbs once per element and called instance, whatever raised it. A
recursive instance (`recurs`) is taken outside every instance too, where its catchers, ends and exposure are the caller-blind
ones that hold of any instance. The instance is new, so another unit's removal reaches its work only by removing that Call,
which `exposed` holds. Handlers, Signal resumptions and the Conditionals a write arms may lie anywhere and are taken outside
every instance.

A write also evaluates what waits on its names: it releases every held occurrence whose availability reads one
(`releasedBy`), whose begin then reads its inputs in this closure, taken outside every instance and each once, when the
first such name is written; and it reads the whole condition of each Conditional it may make true (`wokenReads`), so a
concurrent unit's write of another name that condition reads is a race. -/
def closureWalk (reading : Reading) (program : Program) (walk : Walk) (begun : List Visit) : Closure :=
  let rec go (held : List Element) (fuel : Nat) (frontier : List Task) (seen : List ((Nat × ElementId) × Option ElementId))
      (found : Closure) (armed : Bool) : Closure :=
    match fuel, frontier with
    | _, [] => settledReads program found
    -- Running out of fuel answers what was found, which the walk checker then rejects (`walkChecked`) unless all that
    -- was left had been taken, so the answer counts what its writes evaluate as any other does.
    | 0, _ :: _ => settledReads program found
    | fuel + 1, .entry entry :: rest =>
      if found.entries.contains entry then go held fuel rest seen found armed
      else
        let found := { found with entries := entry :: found.entries }
        go held fuel (rest ++ entryTasks reading program walk found entry) seen found armed
    | fuel + 1, .raise raise :: rest =>
      if found.raises.any fun other => other.1.header.id == raise.1.header.id && other.2 == raise.2 then go held fuel rest seen found armed
      else go held fuel (rest ++ (visiting (levelCatchers reading program raise.1) raise.2 ++ passed (passing program found.entries raise)))
        seen { found with raises := raise :: found.raises } armed
    | fuel + 1, .visit (visit, top) :: rest =>
      if seen.contains (visitKey visit, top) then go held fuel rest seen found armed
      else
        let seen := (visitKey visit, top) :: seen
        -- What the writes found release: what may be held beside the unit, or what it began itself.
        let releases (found : Closure) : List Visit := releasedBy program held found.footprint.writes fun element =>
          walk.mayWait element || found.begun.contains element.header.id
        let before := (releases found).map visitKey
        let found := { found with taken := (visit, top) :: found.taken }
        let withdrawn := found.withdraws.length
        let reach (id : ElementId) (found : Closure) : Closure := { found with reached := id :: found.reached }
        let add (part : Contribution) (found : Closure) : Closure :=
          { found with footprint := found.footprint.union part.footprint, locals := part.locals ++ found.locals
                       withdraws := part.withdraws ++ found.withdraws }
        let ran (element : Element) (found : Closure) : Closure :=
          { found with completed := element.header.id :: found.completed }
        let entry (element : Element) : List Task :=
          visiting (entering reading program element) top ++
            if (calledEntry program element).isEmpty then [] else [.entry (element.header.id, top)]
        let following (element : Element) : List Task :=
          onwardAlong reading program walk found.entries element top ++
            ((if reading.raises element then [.raise (element, top)] else []) ++
              visiting (beyond.besides reading program element true) none)
        let (found, next) : Closure × List Task := match visit with
          | .fires boundary =>
            ({ add { footprint := { writes := reading.fires boundary }, locals := [], withdraws := [] }
                (reach boundary.id found) with
                withdraws := interruption program boundary ++ found.withdraws },
              visiting (firedVisits program boundary) top)
          | .passes element =>
            (add { footprint := { reads := (footprint program element).reads
                                  writes := (footprint program element).writes.union (reading.writes element) }
                   locals := [], withdraws := [] } (reach element.header.id found), [])
          | .released element => (found, visiting [.enters element] top)
          | .completes element =>
            let found := ran element (add (running reading program element) (reach element.header.id found))
            ({ found with withdraws := earlyEnd reading element ++ found.withdraws },
              following element ++
                if walk.ascends && reading.nextInstance element then visiting [.enters element] top else [])
          | .enters element =>
            let stops := stopsAt reading walk element
            let found := { reach element.header.id found with
              begun := element.header.id :: found.begun, withdraws := removal reading element ++ found.withdraws
              wakes := found.wakes ++ opened program element stops }
            if stops then
              ({ found with footprint := found.footprint.union { reads := beginReads program element } }, entry element)
            else
              let onward := continuing program element ++ begunInside program element
              ({ ran element (add (running reading program element) found) with
                  ends := found.ends || onward.isEmpty },
                entry element ++ following element)
        -- Opening or ending a Conditional subscription, by beginning or completing its carrier or by removing it, reads
        -- its condition's names (`conditionNames`), and opening a Timer, Message or Signal what it evaluates once
        -- (`armingReads`), so a concurrent unit's write in either order is a race.
        let lifetime : NameSet := match visit with
          | .enters element =>
            (subscriptionNames program true (heldSubscriptions program true element)).union
              (if stopsAt reading walk element then {} else subscriptionNames program false (heldSubscriptions program false element))
          | .completes element => subscriptionNames program false (heldSubscriptions program false element)
          | .fires _ => {}
          | .passes _ => {}
          | .released _ => {}
        let removed := endedBy reading program (found.withdraws.take (found.withdraws.length - withdrawn))
        let found := { found with footprint := found.footprint.union { reads := lifetime.union removed } }
        let arms := !armed && (!found.footprint.writes.names.isEmpty || found.footprint.writes.all)
        let next := next ++ visiting ((releases found).filter fun entry => !before.contains (visitKey entry)) none
        let next := if arms then next ++ visiting (conditionalCatches program) none else next
        go held fuel (rest ++ next) seen found (armed || arms)
  let boundaries := program.elements.foldl (fun count element => count + ((element.envelope?.map (·.boundaries.length)).getD 0)) 0
  let calls := (program.elements.filter fun element => (element.activity?.bind fun (_, payload) => payload.work.call?).isSome).length
  let size := (program.elements.length + program.flows.length + boundaries + 1) * (calls + 1)
  go (holders program) (8 * size * size) (visiting begun none) [] {} false

end Kernel.Admission.Flow
