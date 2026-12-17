module

public import Kernel.Admission.Flow
public import Kernel.IL.Footprint
public import Kernel.IL.Paths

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
  fires : Boundary → List String := fun _ => []
  /-- Whether an element's run may raise an Error, Escalation or Cancel in its closure. -/
  raises : Element → Bool := fun _ => false
  /-- Whether a subscription catches a raised Error, Escalation or Cancel. -/
  catchesRaise : Subscription → Bool := fun _ => false
  /-- Whether an element begins compensation handlers: a Compensation throw or a Cancel End. -/
  compensates : Element → Bool := fun _ => false
  /-- Whether a subscription starts a Compensation Event Sub-Process. -/
  compensationStart : Subscription → Bool := fun _ => false
  /-- Whether a looping element may run no instance, which completes it in the closure that begins it. -/
  mayRunNone : Element → Bool := fun _ => false
  /-- Whether completing an instance of a looping element may begin another in the same closure. -/
  nextInstance : Element → Bool := fun _ => false
  /-- Whether beginning an element removes everything else in its parent's interior: an interrupting Event
  Sub-Process. -/
  interrupts : Element → Bool := fun _ => false
  /-- The code of an Error an element's run may raise in its closure: `some (some code)` for a thrown Error, `some none`
  for an Error of any code a work may raise, `none` for none. A Call's codes are what its called processes let escape
  (`raisedCodes`), so this reading is not consulted for one. -/
  errorCode : Element → Option (Option String) := fun _ => none
  /-- Whether a catcher's subscription takes every Error of a code (`none`: of any code). -/
  catchesError : Subscription → Option String → Bool := fun _ _ => false
  /-- Whether an element's run raises an Escalation, after which its thrower goes on unless the catcher interrupts it. -/
  escalates : Element → Bool := fun _ => false
  /-- Each Compensation throw and Cancel End with the handlers it may begin (`handlersBegun`), read once per admission
  check. -/
  begins : List (ElementId × List ElementId) := []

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

/-- A visit with the called instances it lies in: the Calls of its walk that started them, innermost first, by
identifier, none for a visit outside every instance a Call of its walk started (issue #219). Such an instance's
Errors and Escalations reach only those Calls' catchers, and its end completes only the innermost (`catchersAlong`,
`onwardAlong`), as the run resolves them by the instance's own caller. -/
abbrev Taken := Visit × List ElementId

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
(`wakes`). `taken` are the visits the walk took, each with the called instances it lies in (`Taken`); `exposed` are the
elements it begins outside every called instance a Call of the walk started, where another unit's removal may reach
them, which, as `uses`, `checkedWalk` reads off what the walk found; `checked` is whether
`Kernel.Admission.Flow.walkChecked` accepted `taken` as closed under the walk's rules, which the search alone never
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
  checked : Bool := false

/-- The elements enclosing `element`, innermost first. -/
def ancestors (program : Program) : Nat → Option ElementId → List Element
  | 0, _ => []
  | _, none => []
  | fuel + 1, some id =>
    match program.element? id with
    | some element => element :: ancestors program fuel element.header.parent
    | none => []

/-- The flows a token leaving `id`, an element or a boundary Event, goes on along (`Kernel.Laws.Flow.StepsOn`). -/
def leavingOn (program : Program) (id : ElementId) : List FlowId :=
  match program.element? id with
  | some element => onward program element
  | none => ((program.boundary? id).map (·.2.outgoing)).getD []

/-- The flows a token at `id`, an element or a boundary Event, may leave on next: `leavingOn`'s, and an element's boundary
Events' flows (`Kernel.Laws.Flow.StepsAround`). -/
def around (program : Program) (id : ElementId) : List FlowId :=
  leavingOn program id ++ ((((program.element? id).bind (·.envelope?)).map (·.boundaries)).getD []).flatMap (·.outgoing)

/-- Whether a token leaving one of `sources`, elements or boundary Events, may reach `target` along Sequence Flows, Link
pairs (`onward`) and the flows of the boundary Events of every element it reaches, through any element. Unlike
`Kernel.flowReaches`, which ends a path at an Activity because its record carries the order on, this is every place the
token can go next. A source's own boundary Events are left out: a token has left it. Each round visits only elements
not visited before, so the element count bounds the walk. -/
def reaches (program : Program) (sources : List ElementId) (target : ElementId) : Bool :=
  let rec go : Nat → List ElementId → List ElementId → Bool
    | 0, _, _ => false
    | fuel + 1, seen, next =>
      let fresh := (next.filter (!seen.contains ·)).eraseDups
      next.contains target || (!fresh.isEmpty && go fuel (seen ++ fresh) ((fresh.flatMap (around program)).filterMap program.target?))
  go (program.elements.length + 1) [] ((sources.flatMap (leavingOn program)).filterMap program.target?)

/-- The Event Sub-Processes among `level` whose start `starts` takes. -/
def startingSubProcesses (level : List Element) (starts : Subscription → Bool) : List Element :=
  level.filter fun element => ((element.scope?).bind fun (_, payload) => payload.kind.start?).any starts

/-- The Call Activities whose called process is `process`. -/
def callers (program : Program) (process : CalledProcess) : List Element :=
  program.elements.filter fun element =>
    (element.activity?.bind fun (_, payload) => payload.work.call?).any fun work =>
      (program.calledProcessFor program.options.calledElementResolution (program.callerDeployment element.header) work).any
        (·.definition == process.definition)

/-- Where a raise from `element` may be caught: a boundary of the element itself, if it is an Activity or Scope, or of
an enclosing one, whose host it interrupts and passes, an Event Sub-Process of an enclosing Scope or of the process
level, and from a called process's level a Call's catchers in its caller. Any raised kind and code counts. -/
def catchers (reading : Reading) (program : Program) (element : Element) : Nat → List Visit
  | 0 => []
  | fuel + 1 =>
    let top := ((((if element.envelope?.isSome then [element] else []) ++
      ancestors program program.elements.length element.header.parent).getLast?).getD element)
    let caller := ((program.processOf top.header).map fun process =>
      (callers program process).flatMap fun call => Visit.passes call :: catchers reading program call fuel).getD []
    levelCatchers reading program element ++ caller
where
  /-- The catchers of `element`'s own process level: a catching boundary of it or of an enclosing Activity, which also
  passes its host, and a catching Event Sub-Process of an enclosing Scope or of the process level. -/
  levelCatchers (reading : Reading) (program : Program) (element : Element) : List Visit :=
    let chain := (if element.envelope?.isSome then [element] else []) ++
      ancestors program program.elements.length element.header.parent
    let atHost (host : Element) : List Visit :=
      (((host.envelope?.map (·.boundaries)).getD []).filter (reading.catchesRaise ·.subscription)).flatMap
          (fun boundary => [Visit.fires boundary, Visit.passes host]) ++
        ((host.scope?).map fun (header, _) =>
          (startingSubProcesses (program.children (some header.id)) reading.catchesRaise).map Visit.enters).getD []
    let top := (chain.getLast?).getD element
    chain.flatMap atHost ++ (startingSubProcesses (program.siblings top.header) reading.catchesRaise).map Visit.enters

/-- Where a raise from `element`, lying in the called instances `chain` names (`Taken`), may be caught: its own level's
catchers, then the innermost instance's Call, which the raise passes, and that Call's catchers along the rest of the
chain, never another Call of the same process, as the run hands an instance's Error or Escalation only to its own
caller; outside every such instance, every catcher `catchers` finds. -/
def catchersAlong (reading : Reading) (program : Program) (element : Element) : List ElementId → List Taken
  | [] => (catchers reading program element (program.elements.length + 1)).map (·, [])
  | id :: rest =>
    (catchers.levelCatchers reading program element).map (·, id :: rest) ++
      match program.element? id with
      | some call => (Visit.passes call, rest) :: catchersAlong reading program call rest
      | none => []

/-- Whether an element is a compensation handler: a Compensation Activity (`Element.isCompensationActivity`) or a
Compensation Event Sub-Process. -/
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

/-- The handlers a Compensation throw or Cancel End may begin: every handler declared under the nearest Scope enclosing
it that is no Event Sub-Process, or under its process level, whose records may reach it (`handedTo`). Which records it
finds is the run's; any may be there. -/
def handlersOf (reading : Reading) (program : Program) (thrower : Element) : List Element :=
  let enclosing := (ancestors program program.elements.length thrower.header.parent).find? fun scope =>
    !((scope.scope?).bind fun (_, payload) => payload.kind.start?).isSome
  let level := match enclosing with
    | some scope => program.children (some scope.header.id)
    | none => program.siblings ((ancestors program program.elements.length thrower.header.parent).getLast?.getD thrower).header
  (declaredIn program program.elements.length level).filter fun element =>
    handler reading element && handedTo program (enclosing.map (·.header.id)) element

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
  let raised := if reading.raises element then catchers reading program element (program.elements.length + 1) else []
  raised ++ besides reading program element completes
where
  /-- What `beyond` makes besides the catchers of a raise. -/
  besides (reading : Reading) (program : Program) (element : Element) (completes : Bool) : List Visit :=
    let compensated := if reading.compensates element then (handlersOf reading program element).map Visit.enters else []
    let continued := if completes && handler reading element then
        (program.elements.filter fun thrower => reading.compensates thrower &&
          (handlersOf reading program thrower).any (·.header.id == element.header.id)).flatMap fun thrower =>
          (handlersOf reading program thrower).map Visit.enters ++ [Visit.completes thrower]
      else []
    compensated ++ continued ++ signalsCaught program element

/-- `beyond` from a visit lying in the called instances `chain` names (`Taken`): a raise's catchers along the chain
(`catchersAlong`); the handlers, fellow handlers and Signal resumptions, which may lie anywhere, outside every such
instance. -/
def beyondAlong (reading : Reading) (program : Program) (element : Element) (chain : List ElementId) : List Taken :=
  (if reading.raises element then catchersAlong reading program element chain else []) ++
    (beyond.besides reading program element true).map (·, [])

/-- The elements `element`'s outgoing flows and throwing Link lead to. -/
def continuing (program : Program) (element : Element) : List Element :=
  flowTargets program (onward program element)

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

/-- The visits a fired boundary's tokens make, in the called instances `chain` names. -/
def firedAlong (program : Program) (boundary : Boundary) (chain : List ElementId) : List Taken :=
  (flowTargets program boundary.outgoing).map (Visit.enters ·, chain)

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

/-- `onwardVisits` from a visit lying in the called instances `chain` names (`Taken`): inside the innermost, a token
ending at its process level completes only the Call that started it (`Kernel.Feature.Work.Call`), the rest of the chain
its own; outside them, every Call of its process. -/
def onwardAlong (reading : Reading) (program : Program) (walk : Walk) (element : Element) (chain : List ElementId) :
    List Taken :=
  match chain with
  | [] => (onwardVisits reading program walk element).map (·, [])
  | id :: rest =>
    let next := (continuing program element).map fun target => (Visit.enters target, id :: rest)
    let ascent := if walk.ascends && next.isEmpty && !handler reading element then
        match element.header.parent with
        | some parent => if walk.ascendsInto parent then
            ((program.element? parent).map fun scope => (Visit.completes scope, id :: rest)).toList else []
        | none => if walk.ascendsInto id then ((program.element? id).map fun call => (Visit.completes call, rest)).toList
            else []
      else []
    next ++ ascent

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
    (program.calledProcessFor program.options.calledElementResolution (program.callerDeployment element.header)
      work).flatMap program.processChildren).getD []

/-- The none starts of the level a Call's entry opens. The entry begins only the first of the bound process's
(`Kernel.Feature.Work.Call.invoke`); every one is taken, since the selector may bind any process of the level. -/
def calledStarts (program : Program) (element : Element) : List Element :=
  (calledLevel program element).filter fun child => child.start?.any fun (_, payload) => payload.subscription.isNone

/-- The chain of the called instance a Call `id` starts from a visit lying in the instances `chain` names (`Taken`):
`id` innermost. A Call already on the chain starts a recursive instance, which is taken outside every instance, where
its catchers, ends and exposure are the caller-blind ones that hold of any instance (`catchers`, `onwardVisits`), so
that the walk stays finite. -/
def calledChain (id : ElementId) (chain : List ElementId) : List ElementId :=
  if chain.contains id then [] else id :: chain

/-- What a Call's entry begins in the called instance it starts, in the same closure, as a Scope's entry begins its
interior (`entering`): the none starts of the level it opens and the Conditional Event Sub-Process starts that may fire
as it arms them (issue #219). -/
def calledEntry (program : Program) (element : Element) : List Visit :=
  (calledStarts program element).map Visit.enters ++
    (startingSubProcesses (calledLevel program element) conditional).map Visit.enters

/-- The visits beginning `element` makes in its own process: a Scope's entered children and, as before it completes,
its flows; a loop that may run no instance completes at once; a Conditional boundary, an Event Sub-Process Conditional
start and an Event-Based Gateway's Conditional arm may fire on entry. A Call's entry into its called instance is
`calledEntry`. -/
def entering (reading : Reading) (program : Program) (element : Element) : List Visit :=
  let conditions := ((element.envelope?.map (·.boundaries)).getD []).filter (conditional ·.subscription) |>.map Visit.fires
  let arms := if (element.gateway?.any fun (_, payload) => (routing payload).waits) then
      (flowTargets program element.outgoing).flatMap fun arm =>
        if (arm.event?.bind (·.2.catch?)).any conditional then [Visit.completes arm] else []
    else []
  let nested := ((element.scope?).map fun (header, _) =>
    (program.enteredChildren header.id).map Visit.enters ++
      (startingSubProcesses (program.children (some header.id)) conditional).map Visit.enters).getD []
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

/-- Whether a process or a Scope of `program` declares `name`, so that a write may supply it again once deleted. -/
def redeclared (program : Program) (name : String) : Bool :=
  program.variables.contains name || program.processes.any (·.variables.contains name) || (program.itemScope? name).isSome

/-- The name a loop of `element` installs in each instance before its work arrives and no later write can supply again:
its item local under the profile's binding (`MultiInstance.itemUnder`). A command may delete that local, and a later
write of its name lands at the instance root under `UndeclaredWrite.atInstanceRoot`, or under `refused` at the nearest
Scope or process declaring it, making it available again; so the item counts only under `refused` where no process or
Scope declares its name. -/
def instanceItems (program : Program) (element : Element) : List String :=
  if program.options.undeclaredWrite = .atInstanceRoot then []
  else ((((element.envelope?).bind (·.multiInstance)).bind (·.itemUnder program.options.multiInstanceBinding))).toList.filter
    (!redeclared program ·)

/-- Whether `element` has a Data Input Association, its envelope's or a Call's, whose source may be unavailable: one that
reads a name no loop around it, or of it, installs in every instance before the instance's work arrives (`instanceItems`). -/
def holdsInput (program : Program) (element : Element) : Bool :=
  let provided := (element :: ancestors program program.elements.length element.header.parent).flatMap (instanceItems program)
  (((element.envelope?.map (·.inputs)).getD []) ++ callInputs element).any fun mapping =>
    decide (mapping.dialect = .dataAssociation) &&
      ((sourceReads mapping.source).all || (sourceReads mapping.source).names.any (!provided.contains ·))

/-- Whether an occurrence of `element` may wait in the Ready state for an unavailable InputSet (BPMN 2.0.2 §10.4.2), so
that a later write may release it: an Activity, embedded Sub-Process or Transaction with a Data Input Association whose
source may be unavailable (`holdsInput`), or a Multi-Instance body under `MultiInstanceInputFailure.hold` whose count or
collection reads a name (`heldLoopReads`), since a literal never leaves it unavailable. An Event Sub-Process holds
nothing. -/
def mayHold (program : Program) (element : Element) : Bool :=
  let loop := heldLoopReads program element
  !((element.scope?).bind fun (_, payload) => payload.kind.start?).isSome && element.envelope?.isSome &&
    (holdsInput program element || loop.all || !loop.names.isEmpty)

/-- The releases of every element that may hold (`mayHold`). -/
def releasable (program : Program) : List Visit :=
  (program.elements.filter (mayHold program)).map Visit.released

/-- The releases a write of `written` may make: of every element that may hold, beside the writer (`mayWait`), and whose
availability reads such a name. -/
def releasedBy (program : Program) (written : NameSet) (mayWait : Element → Bool) : List Visit :=
  (program.elements.filter fun element =>
    mayHold program element && (releaseReads program element).meets written && mayWait element).map Visit.released

/-- What a write of `written` evaluates of the open Conditionals: the condition of each it may make true, every name it
reads. -/
def wokenReads (program : Program) (written : NameSet) : NameSet :=
  ((conditionalCatches program).filter (mayMakeTrue program written)).foldl (fun found visit =>
    found.union ((((visitSubscription visit).bind (·.trigger.condition?)).map fun trigger =>
      expressionReads trigger.condition).getD {})) {}

/-- What one write of `written` may wake: the Conditional resumptions it may make true (`mayMakeTrue`) and the releases
of the held occurrences whose availability it may change (`releaseReads`), deletions included. -/
def writeWakes (program : Program) (written : NameSet) : List Visit :=
  (conditionalCatches program).filter (mayMakeTrue program written) ++ releasedBy program written fun _ => true

/-- Whether a catcher of `element`'s own process level surely takes an Error of `code` (`none`: any code): a boundary
of it or of an enclosing Activity, or an Event Sub-Process of an enclosing Scope or of the process level, whose trigger
takes the code (`Reading.catchesError`). A catcher in a caller is not counted, since another caller may lack it. -/
def caughtWithin (reading : Reading) (program : Program) (element : Element) (code : Option String) : Bool :=
  (catchers reading program element 1).any fun visit => (visitSubscription visit).any (reading.catchesError · code)

/-- The codes of the Errors `element`'s run may raise, `none` standing for any code: a thrown Error's and a raising
work's (`Reading.errorCode`), and for a Call what its called processes let escape, an Error raised at any depth there
that no catcher of that process's level surely takes (`caughtWithin`). A called process already on the path (`seen`)
adds nothing a first visit does not, since its codes are only filtered further on the way back. The fuel cut, which
would answer an Error of any code and so a removal `surelyRemoves` reads as settled, is never reached from `escapes`'
fuel: each step adds a definition `seen` lacks (`Kernel.Laws.Admission.Flow.raisedCodes_settled`). -/
def raisedCodes (reading : Reading) (program : Program) (fuel : Nat) (seen : List DefinitionRef) (element : Element) :
    List (Option String) :=
  match fuel with
  | 0 => [none]
  | fuel + 1 =>
    match element.activity?.bind fun (_, payload) => payload.work.call? with
    | some work =>
      let called := program.calledProcessFor program.options.calledElementResolution
        (program.callerDeployment element.header) work
      (called.filter fun process => !seen.contains process.definition).flatMap fun process =>
        (declaredIn program program.elements.length (program.processChildren process)).flatMap fun inner =>
          (raisedCodes reading program fuel (process.definition :: seen) inner).filter (!caughtWithin reading program inner ·)
    | none => (reading.errorCode element).toList

/-- Whether an Error `element`'s run may raise is one no catcher of its own process level surely takes. -/
def escapes (reading : Reading) (program : Program) (element : Element) : Bool :=
  (raisedCodes reading program (program.processes.length + 1) [] element).any (!caughtWithin reading program element ·)

/-- The whole instance an Error that no catcher takes ends under `UnhandledError.failsInstance` (BPMN 2.0.2 Table 10.88,
"termination of the Process instance"; `Kernel.Feature.Propagation.unhandledError`), which removes every sibling
branch's and instance's work as an interruption does (issue #81). -/
def unhandled (reading : Reading) (program : Program) (element : Element) : List Withdrawal :=
  if program.options.unhandledError == .failsInstance && escapes reading program element then
    [{ source := element.header.id, root := none, inclusive := false, everything := true }]
  else []

/-- What `element` contributes when it runs: its reads, its shared and own writes, and the regions its run may remove
beyond its flows, the whole instance when it may raise an Error no catcher takes (`unhandled`). Every path that counts a
run counts all three. -/
structure Contribution where
  footprint : Footprint
  locals : List String
  withdraws : List Withdrawal

def contribution (reading : Reading) (program : Program) (element : Element) : Contribution :=
  { footprint := { reads := (footprint program element).reads
                   writes := (footprint program element).writes.union (reading.writes element) }
    locals := reading.locals element
    withdraws := unhandled reading program element }

/-- Whether an Error `element`'s run may raise, lying in the called instances `chain` names (`Taken`), is one no catcher
of its own process level surely takes, nor one of the level of any Call along the chain, its instances' own callers
(`catchersAlong`); past the chain, as `escapes`. -/
def escapesAlong (reading : Reading) (program : Program) (element : Element) (chain : List ElementId) : Bool :=
  (raisedCodes reading program (program.processes.length + 1) [] element).any fun code =>
    !caughtWithin reading program element code &&
      chain.all fun id => (program.element? id).all fun call => !caughtWithin reading program call code

/-- `contribution` from a visit lying in the called instances `chain` names (`Taken`): the whole instance only when an
Error escapes along the chain (`escapesAlong`). -/
def contributionAlong (reading : Reading) (program : Program) (element : Element) (chain : List ElementId) :
    Contribution :=
  { contribution reading program element with
    withdraws := if program.options.unhandledError == .failsInstance && escapesAlong reading program element chain then
        [{ source := element.header.id, root := none, inclusive := false, everything := true }]
      else [] }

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

/-- Whether `found` holds an element with `element`'s identifier. -/
def holdsId (found : List Element) (element : Element) : Bool := found.any (·.header.id == element.header.id)

/-- The Calls of the called process `element` belongs to, none at the root process's level. -/
def callersOf (program : Program) (element : Element) : List Element :=
  ((program.processOf element.header).map (callers program)).getD []

/-- `found` and, round by round, the Calls of the called processes its members belong to, until a round adds none. -/
def callerClosure (program : Program) : Nat → List Element → List Element
  | 0, found => found
  | fuel + 1, found =>
    let fresh := (found.flatMap (callersOf program)).filter (!holdsId found ·)
    if fresh.isEmpty then found else callerClosure program fuel (found ++ fresh)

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

/-- Whether `id` is one of `handlers`, lies in one, or lies in a called process a Call in one calls; a set that is not
closed counts as holding it. -/
def beneath (program : Program) (handlers : List ElementId) (id : ElementId) : Bool :=
  !handlers.isEmpty && (program.element? id).any fun element =>
    ((originsOf program element).map fun origins => origins.any fun origin =>
      ((chainOf program origin).map fun chain => (origin :: chain).any (handlers.contains ·.header.id)).getD true).getD true

/-- Whether `withdrawal`, whose removed throws may have begun `handlers` (`handlersEnded`), may remove `id`: its region
holds it, or `removesChecked` cannot settle that, or such a handler does. Another throw may have begun the handler, so
this answers more than the run removes; where a removal excuses a conflict, `surelyRemoves` is asked. -/
def mayRemove (program : Program) (withdrawal : Withdrawal) (handlers : List ElementId) (id : ElementId) : Bool :=
  (removesChecked program withdrawal id).getD true || beneath program handlers id

/-- Each Compensation throw and Cancel End of the program with the handlers it may begin (`handlersOf`):
`Reading.begins`. -/
def handlersBegun (reading : Reading) (program : Program) : List (ElementId × List ElementId) :=
  (program.elements.filter reading.compensates).map fun thrower =>
    (thrower.header.id, (handlersOf reading program thrower).map (·.header.id))

/-- The handlers the throws `withdrawal` may remove may have begun, with those begun by the throws in such a handler: a
throw's handlers run below it (COMPENSATION-SEMANTICS-SPEC I2), also where they are declared outside its Event
Sub-Process, so its removal ends them. Each round that adds a handler takes a throw more; once every throw's round has
passed, every handler is given. -/
def handlersEnded (reading : Reading) (program : Program) (withdrawal : Withdrawal) : List ElementId :=
  go reading.begins.length []
where
  go : Nat → List ElementId → List ElementId
    | 0, _ => reading.begins.flatMap (·.2)
    | fuel + 1, found =>
      let fresh := ((reading.begins.filter (mayRemove program withdrawal found ·.1)).flatMap (·.2)).filter
        (!found.contains ·)
      if fresh.isEmpty then found else go fuel (found ++ fresh.eraseDups)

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
    let removals := withdrawals.map fun withdrawal => (withdrawal, handlersEnded reading program withdrawal)
    program.elements.foldl (fun found element =>
      if removals.any (fun (withdrawal, handlers) => mayRemove program withdrawal handlers element.header.id) then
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

/-- Walk one closure from `begun`. Every element, boundary and passed host is taken at most once per kind of visit and
called instance (`Taken`); a write arms every Conditional of the program once, since it may resume one in the same
closure (CIB-EXT-0035). A visit that opens or ends a Conditional subscription, by beginning or completing the element
that holds it (`heldSubscriptions`) or by removing its carrier (`endedBy`), reads the names through which a write
ordered against it changes what it fires (`conditionNames`), so `Footprint.races` refuses a concurrent unit's write
either side of a subscription's lifetime (CIB-OP-0016); opening any other subscription reads what it evaluates once
(`armingReads`). Subscriptions one arming may find true together, a contest the
input's ranking settles where writes after the opening fire one at a time, are read in full: the Conditional arms of an
Event-Based Gateway and an interrupting boundary or Event Sub-Process start may fire on entry (`entering`), so their
completion or removal reads every name a write may make them true through.

A Call's entry begins the called instance it starts (`calledEntry`, issue #219), whose visits carry that Call innermost
on their chain, as everything does that they lead to inside the instance: its Errors and Escalations reach only the
catchers of its own callers along the chain (`catchersAlong`, `escapesAlong`), and its end completes only the Call that
started it (`onwardAlong`); a recursive instance is taken outside every instance (`calledChain`). The instance is new,
so another unit's removal reaches its work only by removing that Call, which `exposed` holds. Handlers, Signal
resumptions and the Conditionals a write arms may lie anywhere and are taken outside every instance.

A write also evaluates what waits on its names: it releases every held occurrence whose availability reads one
(`releasedBy`), whose begin then reads its inputs in this closure, taken outside every instance and each once, when the
first such name is written; and it reads the whole condition of each Conditional it may make true (`wokenReads`), so a
concurrent unit's write of another name that condition reads is a race. -/
def closureWalk (reading : Reading) (program : Program) (walk : Walk) (begun : List Visit) : Closure :=
  let rec go (fuel : Nat) (frontier : List Taken) (seen : List ((Nat × ElementId) × List ElementId)) (found : Closure)
      (armed : Bool) : Closure :=
    let woken : Closure :=
      { found with footprint := found.footprint.union { reads := wokenReads program found.footprint.writes } }
    match fuel, frontier with
    | _, [] => woken
    -- Running out of fuel answers what was found, which the walk checker then rejects (`walkChecked`) unless all that
    -- was left had been taken, so the answer counts what its writes evaluate as any other does.
    | 0, _ :: _ => woken
    | fuel + 1, (visit, chain) :: rest =>
      if seen.contains (visitKey visit, chain) then go fuel rest seen found armed
      else
        let seen := (visitKey visit, chain) :: seen
        -- What the writes found release: what may be held beside the unit, or what it began itself.
        let releases (found : Closure) : List Visit := releasedBy program found.footprint.writes fun element =>
          walk.mayWait element || found.begun.contains element.header.id
        let before := (releases found).map visitKey
        let found := { found with taken := (visit, chain) :: found.taken }
        let withdrawn := found.withdraws.length
        let stopsAt (element : Element) : Bool := walk.stop element && !runsThrough reading element
        let reach (id : ElementId) (found : Closure) : Closure := { found with reached := id :: found.reached }
        let add (part : Contribution) (found : Closure) : Closure :=
          { found with footprint := found.footprint.union part.footprint, locals := part.locals ++ found.locals
                       withdraws := part.withdraws ++ found.withdraws }
        let ran (element : Element) (found : Closure) : Closure :=
          { found with completed := element.header.id :: found.completed }
        let entry (element : Element) : List Taken :=
          (entering reading program element).map (·, chain) ++
            (calledEntry program element).map (·, calledChain element.header.id chain)
        let following (element : Element) : List Taken :=
          onwardAlong reading program walk element chain ++ beyondAlong reading program element chain
        let (found, next) : Closure × List Taken := match visit with
          | .fires boundary =>
            ({ add { footprint := { writes := { names := reading.fires boundary } }, locals := [], withdraws := [] }
                (reach boundary.id found) with
                withdraws := interruption program boundary ++ found.withdraws },
              firedAlong program boundary chain)
          | .passes element =>
            (add { footprint := { reads := (footprint program element).reads
                                  writes := (footprint program element).writes.union (reading.writes element) }
                   locals := [], withdraws := [] } (reach element.header.id found), [])
          | .released element => (found, [(Visit.enters element, chain)])
          | .completes element =>
            let found := ran element (add (contributionAlong reading program element chain) (reach element.header.id found))
            ({ found with withdraws := earlyEnd reading element ++ found.withdraws },
              following element ++
                if walk.ascends && reading.nextInstance element then [(Visit.enters element, chain)] else [])
          | .enters element =>
            let stops := stopsAt element
            let found := { reach element.header.id found with
              begun := element.header.id :: found.begun, withdraws := removal reading element ++ found.withdraws
              wakes := found.wakes ++ opened program element stops }
            if stops then
              ({ found with footprint := found.footprint.union { reads := beginReads program element } }, entry element)
            else
              let onward := continuing program element ++
                ((element.scope?).map fun (header, _) => program.enteredChildren header.id).getD []
              ({ ran element (add (contributionAlong reading program element chain) found) with
                  ends := found.ends || onward.isEmpty },
                entry element ++ following element)
        -- Opening or ending a Conditional subscription, by beginning or completing its carrier or by removing it, reads
        -- its condition's names (`conditionNames`), and opening a Timer, Message or Signal what it evaluates once
        -- (`armingReads`), so a concurrent unit's write in either order is a race.
        let lifetime : NameSet := match visit with
          | .enters element =>
            (subscriptionNames program true (heldSubscriptions program true element)).union
              (if stopsAt element then {} else subscriptionNames program false (heldSubscriptions program false element))
          | .completes element => subscriptionNames program false (heldSubscriptions program false element)
          | .fires _ => {}
          | .passes _ => {}
          | .released _ => {}
        let removed := endedBy reading program (found.withdraws.take (found.withdraws.length - withdrawn))
        let found := { found with footprint := found.footprint.union { reads := lifetime.union removed } }
        let arms := !armed && (!found.footprint.writes.names.isEmpty || found.footprint.writes.all)
        let next := next ++ ((releases found).filter fun entry => !before.contains (visitKey entry)).map (·, [])
        let next := if arms then next ++ (conditionalCatches program).map (·, []) else next
        go fuel (rest ++ next) seen found (armed || arms)
  let boundaries := program.elements.foldl (fun count element => count + ((element.envelope?.map (·.boundaries.length)).getD 0)) 0
  let calls := (program.elements.filter fun element => (element.activity?.bind fun (_, payload) => payload.work.call?).isSome).length
  let size := (program.elements.length + program.flows.length + boundaries + 1) * (calls + 1)
  go (8 * size * size) (begun.map (·, [])) [] {} false

end Kernel.Admission.Flow
