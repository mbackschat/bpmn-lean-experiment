module

public import Kernel.IL.Footprint

/-! # Laws of flow: the closure walk, restated over the IL

The visit rules of the closure walk (`Kernel.Admission.Flow.closureWalk`) as an inductive relation over the IL
(`Reaches`), and a unit's `Account`: its footprint (`Kernel.IL.Footprint`'s reads and writes), the regions it removes, and
the standing things (`Thing`) it opens, uses and ends. `Kernel.Laws.Flow.Concurrent` pairs the units one closure may hold
together and states `Apart` over their accounts. The restatement keeps the walk's over-approximations, so it is no
stronger than what admission enforces: any work raise meets any catcher around it, though only one the run offers it
(`RaiseOffered`) keeps its Error from ending the instance, a Signal throw resumes every
subscription to its Signal, a write arms every Conditional, a Compensation throw may begin every handler whose records may
reach its level, and opening or ending a Conditional subscription reads its condition's names whatever the values
(`Lifetime`). The readings
other owners' guarded types give the walk (`Kernel.AdmissionRegistry.reading`) appear as constructor hypotheses on
`Work`, `Throw`, `Trigger`, `ScopeKind` and `MultiInstanceMode`, never as a match. The relations assume admission's
well-formed IL: identifiers unique (`il.reference`) and parents that resolve to enclosing Scopes
(`Admission.Scopes.membership`), so the parent chain is finite (`ChainEnds`, which membership's `rooted` check
establishes). Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.Flow

open Kernel

/-! ## The IL's structure -/

/-- `outer` encloses `inner`: `inner`'s parent chain reaches it through elements the program holds. -/
inductive Within (program : Program) : ElementId → ElementId → Prop where
  | parent {inner outer : ElementId} {element : Element} : program.element? inner = some element →
      element.header.parent = some outer → Within program inner outer
  | trans {inner middle outer : ElementId} : Within program inner middle → Within program middle outer →
      Within program inner outer

/-- `parent`'s chain reaches the process level within `fuel` Scopes, each an element the program holds. -/
inductive ChainEnds (program : Program) : Nat → Option ElementId → Prop where
  | top {fuel : Nat} : ChainEnds program fuel none
  | up {fuel : Nat} {id : ElementId} {element : Element} : program.element? id = some element →
      ChainEnds program fuel element.header.parent → ChainEnds program (fuel + 1) (some id)

/-- `ancestor` is an element enclosing `element`. -/
def Ancestor (program : Program) (element ancestor : Element) : Prop :=
  Within program element.header.id ancestor.header.id ∧ program.element? ancestor.header.id = some ancestor

/-- `top` is the process-level element `element` lies in, or `element` itself at a process's top level. -/
def Top (program : Program) (element top : Element) : Prop :=
  (element.header.parent = none ∧ top = element) ∨ (Ancestor program element top ∧ top.header.parent = none)

/-- `flow` leads to `target`. -/
def Targets (program : Program) (flow : FlowId) (target : Element) : Prop :=
  ∃ id, program.target? flow = some id ∧ program.element? id = some target

/-- A flow a token leaving `element` continues on: an outgoing flow, or for a throwing Link an outgoing flow of the
catching Link of its name among its siblings (`Kernel.onward`). -/
def Onward (program : Program) (element : Element) (flow : FlowId) : Prop :=
  flow ∈ element.outgoing ∨
    ∃ header payload name other, element.event? = some (header, payload) ∧ payload.linkThrow? = some name ∧
      other ∈ program.siblings header ∧ other.event?.bind (·.2.linkCatch?) = some name ∧ flow ∈ other.outgoing

/-- An element a token leaving `element` goes on to. -/
def Continuing (program : Program) (element next : Element) : Prop :=
  ∃ flow, Onward program element flow ∧ Targets program flow next

/-- A child an occurrence of the Scope `scope` begins on entry: a start Event, or without one a child that begins
implicitly (BPMN 2.0.2 §13.3.4). -/
def EnteredChildren (program : Program) (scope : ElementId) (child : Element) : Prop :=
  child ∈ program.children (some scope) ∧
    (child.start?.isSome = true ∨
      ((program.children (some scope)).any (·.start?.isSome) = false ∧ child.beginsImplicitly = true))

/-- `call` is a Call Activity whose selector binds `process`. -/
def Calls (program : Program) (call : Element) (process : CalledProcess) : Prop :=
  ∃ header payload work, call.activity? = some (header, payload) ∧ payload.work.call? = some work ∧
    ∃ bound ∈ program.calledProcessFor program.options.calledElementResolution (program.caller call.header)
      work, bound.definition = process.definition

/-! ## What an element is, for the walk -/

/-- A Gateway kind that may leave on several flows at once: Parallel or Inclusive. -/
def Forking (kind : GatewayKind) : Prop :=
  kind = .parallel ∨ ∃ candidates default, kind = .inclusive candidates default

/-- An Event-Based Gateway, which waits for one of its arms. -/
def WaitsGateway (element : Element) : Prop :=
  ∃ header payload instantiation, element.gateway? = some (header, payload) ∧ payload.kind = .eventBased instantiation

/-- An element a token waits at for a stimulus: a User, Service, Receive or Script Task (a Script Task waits for its
effect's result, `Kernel.Feature.Work.arrive`), a catch Event, an Event-Based Gateway. -/
def AwaitsStimulus (element : Element) : Prop :=
  (∃ header payload, element.activity? = some (header, payload) ∧
    (payload.work.isUser = true ∨ payload.work.isService = true ∨ payload.work.receive?.isSome = true ∨
      ∃ script, payload.work.reader? = some (.inl script))) ∨
  (∃ header payload subscription, element.event? = some (header, payload) ∧ payload.catch? = some subscription) ∨
  WaitsGateway element

def Thrown (element : Element) (thrown : Throw) : Prop :=
  ∃ header payload, element.event? = some (header, payload) ∧ payload.throw? = some thrown

def WorkOf (element : Element) (work : Work) : Prop :=
  ∃ header payload, element.activity? = some (header, payload) ∧ payload.work = work

def Loop (element : Element) (loop : MultiInstance) : Prop :=
  (element.envelope?).bind (·.multiInstance) = some loop

def Signalled (subscription : Subscription) : Prop := (triggerView subscription.trigger).signal.isSome = true

/-- One throw may resume subscriptions to both Signals: under `SignalNames.identifier` they have one `signalRef`
(PC-SIGNAL-02), two that name none alike; under `SignalNames.addresses`, whose name may be an expression, any two
(`Kernel.Admission.Flow.sameSignal`). -/
def SameSignal (program : Program) (left right : SignalTrigger) : Prop :=
  program.options.signalNames = .identifier → left.signalRef = right.signalRef

/-- The Signals of a program fall into classes, one per broadcast: no Signal joins two classes. -/
theorem sameSignal_equivalence (program : Program) : Equivalence (SameSignal program) where
  refl _ := fun _ => rfl
  symm same := fun named => (same named).symm
  trans same next := fun named => (same named).trans (next named)

/-- A subscription a broadcast of `signal` resumes where it is open. -/
def Hears (program : Program) (signal : SignalTrigger) (subscription : Subscription) : Prop :=
  ∃ caught, (triggerView subscription.trigger).signal = some caught ∧ SameSignal program signal caught

/-- A subscription every broadcast of `signal` resumes where it is open: both name one `signalRef`. Under
`SignalNames.addresses` an expression may name either Signal, and two that name none need not be one
(`Kernel.Admission.Flow.Concurrency.surelyHeard`). -/
def SurelyHears (program : Program) (signal : SignalTrigger) (subscription : Subscription) : Prop :=
  program.options.signalNames = .identifier ∧ ∃ caught reference, (triggerView subscription.trigger).signal = some caught ∧
    signal.signalRef = some reference ∧ caught.signalRef = some reference

def Conditional (subscription : Subscription) : Prop := subscription.trigger.condition?.isSome = true

/-- A raise the element's run may make in its closure: a Service, Send or Call work's, a thrown Error, Escalation or
Cancel, a bound Message throw's effect failure (`Admission.Work.traits`, `Admission.Propagation.throwReading`). -/
def Raises (element : Element) : Prop :=
  (∃ work, WorkOf element work ∧
    ((∃ task, work = .service task) ∨ (∃ task, work = .send task) ∨ ∃ call, work = .call call)) ∨
  ∃ thrown, Thrown element thrown ∧
    ((∃ record, thrown = .error record) ∨ (∃ record, thrown = .escalation record) ∨ thrown = .cancel ∨
      thrown.effect?.isSome = true)

/-- A subscription that catches a raise: an Error, Escalation or Cancel trigger (`Admission.Subscriptions.catchView`). -/
def CatchesRaise (subscription : Subscription) : Prop :=
  (∃ trigger, subscription.trigger = .error trigger) ∨ (∃ trigger, subscription.trigger = .escalation trigger) ∨
    subscription.trigger = .cancel

/-- A subscription that surely takes an Error of `code` (`none`: of any code, which only a catch-all takes). -/
def CatchesError (subscription : Subscription) (code : Option String) : Prop :=
  ∃ trigger, subscription.trigger = .error trigger ∧ (trigger.code = none ∨ code = trigger.code)

/-- An element whose raise may begin the compensation of the Sub-Processes it leaves: under
`errorExitCompensation = compensatesContained` an Error leaving a Sub-Process compensates the records retained in it
before the catch (R-22, `Feature.Propagation.exitDetour`). Every raise counts, an Escalation's or a Cancel's too, which
only adds handlers to the walk and so only makes conflicts, never excuses one. -/
def ExitCompensates (program : Program) (element : Element) : Prop :=
  program.options.errorExitCompensation = .compensatesContained ∧ Raises element

/-- An element that begins compensation handlers: a Compensation throw or a Cancel End, or one whose raise may compensate
the Sub-Processes it leaves (`ExitCompensates`). -/
def Compensates (program : Program) (element : Element) : Prop :=
  (∃ thrown, Thrown element thrown ∧ ((∃ record, thrown = .compensation record) ∨ thrown = .cancel)) ∨
    ExitCompensates program element

def EventSubProcessStart (element : Element) (subscription : Subscription) : Prop :=
  ∃ header payload, element.scope? = some (header, payload) ∧ payload.kind.start? = some subscription

def EventSubProcess (element : Element) : Prop := ∃ subscription, EventSubProcessStart element subscription

/-- An interrupting Event Sub-Process, whose start removes everything else in its parent's interior: declared
interrupting and no Compensation start, to which BPMN 2.0.2 Table 10.87 does not apply the attribute
(`Admission.Subscriptions.startInterrupts`). It is the one law that binds the declared flag outside the flag's owners
(KD7's raw-flag rule), since this module may import no admission module: the raw-flag scan admits it only while
`Laws.AdmissionRegistry.interrupts_iff_startInterrupts` equates it with the admission owner's reading. -/
def Interrupts (element : Element) : Prop :=
  ∃ header payload start declared, element.scope? = some (header, payload) ∧
    payload.kind = .eventSubProcess start declared ∧ declared = true ∧ start.trigger ≠ .compensation

def Terminates (element : Element) : Prop := ∃ thrown, Thrown element thrown ∧ (throwView thrown).terminates = true

def SignalThrow (element : Element) : Prop := ∃ thrown, Thrown element thrown ∧ (throwView thrown).signal.isSome = true

def Escalates (element : Element) : Prop := ∃ record, Thrown element (.escalation record)

/-- A loop that may run no instance, which completes its element in the closure that begins it: anything but a literal
positive cardinality (`Admission.MultiInstance.mayRunNone`). -/
def MayRunNone (element : Element) : Prop :=
  ∃ loop, Loop element loop ∧ ∀ count carrier, loop.count = .cardinality (.literal (.int count carrier)) → count ≤ 0

/-- A loop whose instance's completion may begin the next in the same closure: a sequential one, or any under
`declarationDepthFirst` (`Admission.MultiInstance.beginsNext`). -/
def NextInstance (program : Program) (element : Element) : Prop :=
  ∃ loop, Loop element loop ∧ (loop.mode ≠ .parallel ∨ program.options.branchSchedule = .declarationDepthFirst)

/-- A stop the walk runs through anyway: a loop that may run no instance, or a Conditional catch. -/
def RunsThrough (element : Element) : Prop :=
  MayRunNone element ∨
    ∃ header payload subscription, element.event? = some (header, payload) ∧ payload.catch? = some subscription ∧
      Conditional subscription

/-- A compensation handler: a Compensation Activity or a Compensation Event Sub-Process. -/
def Handler (element : Element) : Prop :=
  element.isCompensationActivity = true ∨
    ∃ subscription, EventSubProcessStart element subscription ∧ subscription.trigger = .compensation

/-! ## Visits, catchers and regions -/

/-- One visit of a walk: an element a token begins, one that completes, a boundary that fires, a host a raise passes, or
the release of a held occurrence of an element, which then begins it. A release is no entry: its element holds a token
while held (`ClosedAt`). -/
inductive Visit where
  | enters (element : Element)
  | completes (element : Element)
  | fires (boundary : Boundary)
  | passes (element : Element)
  | released (element : Element)

/-- The visits a subscription `picks` takes on `element` resume with: its catch completes, its boundary fires, an Event
Sub-Process it starts begins. -/
inductive Catching (picks : Subscription → Prop) (element : Element) : Visit → Prop where
  | caught {header : Header} {payload : EventPayload} {subscription : Subscription} :
      element.event? = some (header, payload) → payload.catch? = some subscription → picks subscription →
      Catching picks element (.completes element)
  | attached {envelope : Envelope} {boundary : Boundary} : element.envelope? = some envelope →
      boundary ∈ envelope.boundaries → picks boundary.subscription → Catching picks element (.fires boundary)
  | started {subscription : Subscription} : EventSubProcessStart element subscription → picks subscription →
      Catching picks element (.enters element)

def ProgramCatching (program : Program) (picks : Subscription → Prop) (visit : Visit) : Prop :=
  ∃ element ∈ program.elements, Catching picks element visit

/-- The subscription a visit resumes or catches with. -/
def visitSubscription : Visit → Option Subscription
  | .completes caught => caught.event?.bind (·.2.catch?)
  | .fires boundary => some boundary.subscription
  | .enters element => (element.scope?).bind (·.2.kind.start?)
  | .passes _ => none
  | .released _ => none

/-- A Signal subscription a Signal throw of `element` may resume: any of the program to its Signal (BPMN 2.0.2 §10.5.1;
`Kernel.Admission.Flow.signalsCaught`). -/
def SignalCaught (program : Program) (element : Element) (visit : Visit) : Prop :=
  ∃ thrown signal, Thrown element thrown ∧ (throwView thrown).signal = some signal ∧
    ProgramCatching program (Hears program signal) visit

/-- `host` is on the way a raise from `element` takes: `element` itself when it is an Activity or Scope, and every
element enclosing it. -/
def OnChain (program : Program) (element host : Element) : Prop :=
  (host = element ∧ element.envelope?.isSome = true) ∨ Ancestor program element host

/-- A catcher of `element`'s own process level: a boundary on its chain, which also passes its host, or an Event
Sub-Process of a Scope on its chain or of the process level, any raised kind and code counting. -/
inductive LocalCatcher (program : Program) (element : Element) : Visit → Prop where
  | boundary {host : Element} {envelope : Envelope} {boundary : Boundary} : OnChain program element host →
      host.envelope? = some envelope → boundary ∈ envelope.boundaries → CatchesRaise boundary.subscription →
      LocalCatcher program element (.fires boundary)
  | host {host : Element} {envelope : Envelope} {boundary : Boundary} : OnChain program element host →
      host.envelope? = some envelope → boundary ∈ envelope.boundaries → CatchesRaise boundary.subscription →
      LocalCatcher program element (.passes host)
  | inner {host start : Element} {header : Header} {payload : ScopePayload} {subscription : Subscription} :
      OnChain program element host → host.scope? = some (header, payload) → start ∈ program.children (some header.id) →
      EventSubProcessStart start subscription → CatchesRaise subscription → LocalCatcher program element (.enters start)
  | level {top start : Element} {subscription : Subscription} : Top program element top →
      start ∈ program.siblings top.header → EventSubProcessStart start subscription → CatchesRaise subscription →
      LocalCatcher program element (.enters start)

/-- Where a raise from `element` may be caught: its own level's catchers and, from a called process's level, every Call
of it, which the raise passes, and that Call's catchers (`Kernel.Admission.Flow.catchers`). -/
inductive Catcher (program : Program) : Element → Visit → Prop where
  | here {element : Element} {visit : Visit} : LocalCatcher program element visit → Catcher program element visit
  | caller {element call : Element} {process : CalledProcess} : program.processOf element.header = some process →
      call ∈ program.elements → Calls program call process → Catcher program element (.passes call)
  | outward {element call : Element} {process : CalledProcess} {visit : Visit} :
      program.processOf element.header = some process → call ∈ program.elements → Calls program call process →
      Catcher program call visit → Catcher program element visit

/-- Where a raise from `element`, lying in the called instances `chain` names (innermost first, by the identifiers of the
Calls of its walk that started them), may be caught, each catcher with the chain it lies in: its own level's catchers,
then the innermost instance's Call, which the raise passes, and that Call's catchers along the rest of the chain, as the
run hands an instance's Error or Escalation only to its own caller (`Kernel.Admission.Flow.passing`); outside every
such instance, every `Catcher`. -/
inductive CatcherAlong (program : Program) : List ElementId → Element → Visit → List ElementId → Prop where
  | blind {element : Element} {visit : Visit} : Catcher program element visit → CatcherAlong program [] element visit []
  | here {id : ElementId} {rest : List ElementId} {element : Element} {visit : Visit} : LocalCatcher program element visit →
      CatcherAlong program (id :: rest) element visit (id :: rest)
  | passes {id : ElementId} {rest : List ElementId} {element call : Element} : program.element? id = some call →
      CatcherAlong program (id :: rest) element (.passes call) rest
  | outward {id : ElementId} {rest chain : List ElementId} {element call : Element} {visit : Visit} :
      program.element? id = some call → CatcherAlong program rest call visit chain →
      CatcherAlong program (id :: rest) element visit chain

/-- A raise from `element` is offered the catching `subscription` within its own process level, by the rule the run searches
by (`Kernel.Feature.Propagation.searchScopes`): a boundary of `element`; an Event Sub-Process beside it, unless it is itself
that one or an interrupting one, whose parent starts no new Event Handler (BPMN 2.0.2 §13.5.4); or what a raise from the
Scope around it is offered. Past a compensation handler nothing is, since its context stands for a subject that has
completed. `LocalCatcher` counts every catcher of the level instead: where one may catch, a conflict may arise, and only a
catcher that is offered excuses one. -/
inductive RaiseOffered (program : Program) : Element → Subscription → Prop where
  | boundary {element : Element} {envelope : Envelope} {boundary : Boundary} : element.envelope? = some envelope →
      boundary ∈ envelope.boundaries → RaiseOffered program element boundary.subscription
  | beside {element start : Element} {subscription : Subscription} : ¬ Handler element → ¬ Interrupts element →
      start ∈ program.siblings element.header → start.header.id ≠ element.header.id →
      EventSubProcessStart start subscription → RaiseOffered program element subscription
  | outward {element scope : Element} {id : ElementId} {subscription : Subscription} : ¬ Handler element →
      element.header.parent = some id → program.element? id = some scope → RaiseOffered program scope subscription →
      RaiseOffered program element subscription

/-- A catcher the run offers a raise from `element` within its own process level surely takes an Error of `code`; a caller's
is not counted, since another caller may lack it. -/
def CaughtWithin (program : Program) (element : Element) (code : Option String) : Prop :=
  ∃ subscription, RaiseOffered program element subscription ∧ CatchesError subscription code

/-- `element` is declared in `level` or in a Scope declared there. -/
inductive DeclaredIn (program : Program) (level : List Element) : Element → Prop where
  | here {element : Element} : element ∈ level → DeclaredIn program level element
  | inside {scope element : Element} {header : Header} {payload : ScopePayload} : DeclaredIn program level scope →
      scope.scope? = some (header, payload) → element ∈ program.children (some header.id) →
      DeclaredIn program level element

/-- An Error `element`'s run may raise, `none` standing for any code: a thrown Error's, `none` for one without a code,
which admission refuses (`throw.error.withoutCode`), a Service or Send work's, and for a Call one its called processes
let escape (`Kernel.Admission.Flow.escaping`). -/
inductive RaisesError (program : Program) : Element → Option String → Prop where
  | thrown {element : Element} {record : ErrorThrow} : Thrown element (.error record) →
      RaisesError program element record.code
  | work {element : Element} {work : Work} : WorkOf element work →
      ((∃ task, work = .service task) ∨ ∃ task, work = .send task) → RaisesError program element none
  | call {element inner : Element} {work : Work} {call : CallWork} {process : CalledProcess} {code : Option String} :
      WorkOf element work → work.call? = some call →
      process ∈ program.calledProcessFor program.options.calledElementResolution
        (program.caller element.header) call →
      DeclaredIn program (program.processChildren process) inner → RaisesError program inner code →
      ¬ CaughtWithin program inner code → RaisesError program element code

/-- `element` may raise an Error no catcher of its own process level surely takes. -/
def Escapes (program : Program) (element : Element) : Prop :=
  ∃ code, RaisesError program element code ∧ ¬ CaughtWithin program element code

/-- `element`, lying in the called instances `chain` names (`CatcherAlong`), may raise an Error no catcher of its own
process level surely takes, nor one of the level of a Call along the chain (`Kernel.Admission.Flow.escaped`). -/
def EscapesAlong (program : Program) (chain : List ElementId) (element : Element) : Prop :=
  ∃ code, RaisesError program element code ∧ ¬ CaughtWithin program element code ∧
    ∀ id ∈ chain, ∀ call, program.element? id = some call → ¬ CaughtWithin program call code

/-- A region one run may remove at once: the interior of `root`, its own occurrence too when `inclusive`; `root = none`
is the process level of `source`; `everything` the whole instance with its callers and called instances. -/
structure Region where
  source : ElementId
  root : Option ElementId
  inclusive : Bool
  everything : Bool := false

/-- `region` removes the element `id` as it is declared: it lies in the region, or in a called process a Call in it calls.
Alone this excuses a conflict only with what the region's own occurrence holds (`Clears`): an element may also run outside
the region that declares it, a compensation handler beside its throw (`RunsOutside`), so an excuse against any occurrence
asks `RemovesEvery` (`Preempts`, `Prevents`). What a removal may end besides, the handlers of a Compensation throw in the
region, makes a conflict (`MayRemove`). -/
inductive Removes (program : Program) (region : Region) : ElementId → Prop where
  | everything {id : ElementId} : region.everything = true → Removes program region id
  | host {id : ElementId} {element : Element} : region.root = some id → region.inclusive = true →
      program.element? id = some element → Removes program region id
  | inside {id root : ElementId} {element scope : Element} : region.root = some root →
      program.element? id = some element → program.element? root = some scope → Within program id root →
      Removes program region id
  | level {id : ElementId} {element source : Element} : region.root = none →
      program.element? region.source = some source → program.element? id = some element →
      (program.processOf source.header).map (·.definition) = (program.processOf element.header).map (·.definition) →
      Removes program region id
  | called {id : ElementId} {element call : Element} {process : CalledProcess} : program.element? id = some element →
      program.processOf element.header = some process → call ∈ program.elements → Calls program call process →
      Removes program region call.header.id → Removes program region id

/-- The whole instance, which an Error no catcher takes ends under `UnhandledError.failsInstance` (BPMN 2.0.2 Table
10.88, "termination of the Process instance"), removing every other unit's work. -/
def Unhandled (program : Program) (element : Element) (region : Region) : Prop :=
  program.options.unhandledError = .failsInstance ∧ Escapes program element ∧
    region = { source := element.header.id, root := none, inclusive := false, everything := true }

/-- `Unhandled` for `element` lying in the called instances `chain` names (`EscapesAlong`). -/
def UnhandledAlong (program : Program) (chain : List ElementId) (element : Element) (region : Region) : Prop :=
  program.options.unhandledError = .failsInstance ∧ EscapesAlong program chain element ∧
    region = { source := element.header.id, root := none, inclusive := false, everything := true }

/-- What an interrupting boundary's firing removes: its host with everything in it. -/
def Interruption (program : Program) (boundary : Boundary) (region : Region) : Prop :=
  boundary.interrupting = true ∧ ∃ host record, program.boundary? boundary.id = some (host, record) ∧
    region = { source := host.header.id, root := some host.header.id, inclusive := true }

/-- What beginning an interrupting Event Sub-Process or a Terminate End removes: its parent's interior. -/
def Removal (element : Element) (region : Region) : Prop :=
  (Interrupts element ∨ Terminates element) ∧
    region = { source := element.header.id, root := element.header.parent, inclusive := false }

/-- The body with every instance in it, which an instance's completion removes once the completion condition holds
(BPMN 2.0.2 §13.3.7). -/
def bodyRegion (body : Element) : Region :=
  { source := body.header.id, root := some body.header.id, inclusive := true }

/-- What completing an instance of `element` may remove: the body of a loop that begins every instance at once and has a
completion condition. Under the loop's `asyncAfter` a job counts each instance in a closure of its own (R-04;
`Kernel.Admission.Flow.earlyEnd`). -/
def EarlyEnd (program : Program) (element : Element) (region : Region) : Prop :=
  ¬ NextInstance program element ∧ region = bodyRegion element ∧
    ∃ loop, Loop element loop ∧ loop.completionCondition.isSome = true ∧ loop.asyncAfter = false

/-- `root`'s interior holds the element `id`, across Call boundaries (`Kernel.Admission.Flow.Concurrency.holds`). -/
def Encompasses (program : Program) (root id : ElementId) : Prop :=
  Removes program { source := root, root := some root, inclusive := false } id

/-! ## Compensation handlers and Signal anchors -/

/-- The level whose handlers a Compensation throw or Cancel End may begin, and the elements it holds: the children of the
nearest enclosing Scope that is no Event Sub-Process, or its process level, `none`. -/
def HandlerLevel (program : Program) (thrower : Element) (level : Option ElementId) (held : List Element) : Prop :=
  (∃ scope, Ancestor program thrower scope ∧ ¬ EventSubProcess scope ∧
    (∀ inner, Ancestor program thrower inner → Within program inner.header.id scope.header.id → EventSubProcess inner) ∧
    level = some scope.header.id ∧ held = program.children (some scope.header.id)) ∨
  ((∀ scope, Ancestor program thrower scope → EventSubProcess scope) ∧ level = none ∧
    ∃ top, Top program thrower top ∧ held = program.siblings top.header)

/-- An Activity or Scope whose record `handler` compensates: one naming it, or a Compensation Event Sub-Process's
Scope. -/
def SubjectOf (program : Program) (handler : Element) (subject : ElementId) : Prop :=
  (∃ element ∈ program.elements,
    handler.header.id ∈ (element.envelope?.map (·.compensationHandlers)).getD [] ∧ subject = element.header.id) ∨
  (handler.isCompensationActivity = false ∧ handler.header.parent = some subject)

/-- A record left in `parent` may reach `level`: a completed Scope hands the records in it on to its parent unless it has a
handler, which then compensates them itself (BPMN 2.0.2 §13.5.5; `Kernel.Admission.Flow.handedUp`). -/
inductive HandedUp (program : Program) (level : Option ElementId) : Option ElementId → Prop where
  | here : HandedUp program level level
  | up {id : ElementId} {scope : Element} : program.element? id = some scope →
      (scope.envelope?.map (·.compensationHandlers)).getD [] = [] → HandedUp program level scope.header.parent →
      HandedUp program level (some id)

/-- A level whose records a run of `thrower` may take: its `level` (`HandlerLevel`), or an Event Sub-Process it passes on
the way out to it (`Feature.Compensation.visibleScopes`). One that is still running holds what its completion would keep
for its own handler, so a record need not reach `level` to be taken. No Scope beyond `level` counts: a throw in the
Compensation Event Sub-Process of `level` would seem to begin that very handler, whose subject `level` hands its record
there. -/
def TakenFrom (program : Program) (thrower : Element) (level seen : Option ElementId) : Prop :=
  seen = level ∨ ∃ passed, Ancestor program thrower passed ∧ EventSubProcess passed ∧
    (∀ inner, Ancestor program thrower inner → Within program inner.header.id passed.header.id → EventSubProcess inner) ∧
    seen = some passed.header.id

/-- A handler `thrower` may begin: any handler declared under its level that runs for a subject whose record may reach
a level its run takes records from (`TakenFrom`), or, where its raise may compensate the Sub-Processes it leaves
(`ExitCompensates`), under any Scope enclosing it whose records the subject's may reach; which records the run finds is
the run's. -/
def HandlersOf (program : Program) (thrower handler : Element) : Prop :=
  Handler handler ∧
    ((∃ level held, HandlerLevel program thrower level held ∧ DeclaredIn program held handler ∧
      ∃ id subject seen, SubjectOf program handler id ∧ program.element? id = some subject ∧
        TakenFrom program thrower level seen ∧ HandedUp program seen subject.header.parent) ∨
    (ExitCompensates program thrower ∧ ∃ scope, Ancestor program thrower scope ∧
      DeclaredIn program (program.children (some scope.header.id)) handler ∧
      ∃ id subject, SubjectOf program handler id ∧ program.element? id = some subject ∧
        HandedUp program (some scope.header.id) subject.header.parent))

/-- `region` may remove a run of the element `id`: some way outward from it meets the region. The way goes to the Scope that
declares the element or to some Call of its process; from a compensation handler it goes to a throw or Cancel End that may
have begun it, since a throw's handlers run below it (COMPENSATION-SEMANTICS-SPEC I2). So a region ends a handler declared
outside it with the throw, as those of a throw in an Event Sub-Process are, and leaves one it declares that only a throw
outside it begins. Another throw may have begun the handler, or none, so this over-approximates and only makes a conflict
(`Interferes`, `Lifetime.removes`), never excuses one. It also counts a handler that an interrupting Event Sub-Process ends
beside the Signal that resumes a catch in it, though that removal, a queued signal, runs before the catch's token moves: no
race, refused as the same catch in the region itself is. -/
inductive MayRemove (program : Program) (region : Region) : ElementId → Prop where
  | everything {id : ElementId} : region.everything = true → MayRemove program region id
  | host {id : ElementId} {element : Element} : region.root = some id → region.inclusive = true →
      program.element? id = some element → MayRemove program region id
  | inside {id root : ElementId} {element : Element} : region.root = some root → program.element? id = some element →
      ¬ Handler element → element.header.parent = some root → MayRemove program region id
  | level {id : ElementId} {element source : Element} : region.root = none → program.element? region.source = some source →
      program.element? id = some element →
      (program.processOf source.header).map (·.definition) = (program.processOf element.header).map (·.definition) →
      MayRemove program region id
  | scope {id parent : ElementId} {element : Element} : program.element? id = some element → ¬ Handler element →
      element.header.parent = some parent → MayRemove program region parent → MayRemove program region id
  | called {id : ElementId} {element call : Element} {process : CalledProcess} : program.element? id = some element →
      ¬ Handler element → element.header.parent = none → program.processOf element.header = some process →
      call ∈ program.elements → Calls program call process → MayRemove program region call.header.id →
      MayRemove program region id
  | begun {id : ElementId} {handler thrower : Element} : program.element? id = some handler → Handler handler →
      thrower ∈ program.elements → Compensates program thrower → HandlersOf program thrower handler →
      MayRemove program region thrower.header.id → MayRemove program region id

/-- An Activity or Scope whose record a run of `element` may compensate. -/
def Compensated (program : Program) (element : Element) (subject : ElementId) : Prop :=
  Compensates program element ∧ ∃ handler, HandlersOf program element handler ∧ SubjectOf program handler subject

/-- An element a resumed subscription waits on: a catch and the Event-Based Gateway it is an arm of, a boundary's host,
an Event Sub-Process's Scope or, at a called process's level, a Call whose entry opens it. -/
def Anchors (program : Program) : Visit → ElementId → Prop
  | .completes caught, id =>
    id = caught.header.id ∨ ∃ flow ∈ program.flows, flow.target = caught.header.id ∧ flow.source = id ∧
      ∃ gateway, program.element? id = some gateway ∧ WaitsGateway gateway
  | .fires boundary, id => ∃ host record, program.boundary? boundary.id = some (host, record) ∧ id = host.header.id
  | .enters started, id => started.header.parent = some id ∨
    (started.header.parent = none ∧ ∃ process call, program.processOf started.header = some process ∧
      call ∈ program.elements ∧ Calls program call process ∧ id = call.header.id)
  | .passes _, _ => False
  | .released _, _ => False

/-- A resumption ends the subscription it resumes: a catch's, and that of an interrupting boundary or Event Sub-Process
start (`Kernel.Admission.Flow.takesSubscription`). -/
def TakesSubscription : Visit → Prop
  | .completes _ => True
  | .fires boundary => boundary.interrupting = true
  | .enters started => Interrupts started
  | .passes _ => False
  | .released _ => False

/-! ## What a write wakes -/

/-- A write of `written` may make true the Conditional subscription `visit` resumes: under `ConditionalRetrigger.edge`
only a write of a name its condition reads (BPMN 2.0.2 Tables 10.89, 10.90), under `eachWrite` any its filters pass
(CIB-EXT-0035). -/
def MayMakeTrue (program : Program) (written : NameSet) (visit : Visit) : Prop :=
  ∃ subscription trigger, visitSubscription visit = some subscription ∧
    subscription.trigger.condition? = some trigger ∧
    (∀ name, trigger.variableName = some name → written.all = true ∨ name ∈ written.names) ∧
    (program.options.conditionalRetrigger = .eachWrite ∨ (expressionReads trigger.condition).meets written = true)

/-- `element` has a Data Input Association, its envelope's or a Call's (`callInputs`), whose source may be unavailable:
it reads a name. A loop's item is no exception: a command may delete it before the read, and a write may supply it
again (`Kernel.Admission.Flow.holdsInput`). -/
def Associated (element : Element) : Prop :=
  ∃ mapping, (mapping ∈ (element.envelope?.map (·.inputs)).getD [] ∨ mapping ∈ callInputs element) ∧
    mapping.dialect = .dataAssociation ∧ ((sourceReads mapping.source).all = true ∨ (sourceReads mapping.source).names ≠ [])

/-- An occurrence of `element` may wait in the Ready state for an unavailable InputSet (BPMN 2.0.2 §10.4.2): an Activity,
Sub-Process, Event Sub-Process (R-24) or Transaction with a Data Input Association whose source may be unavailable
(`Associated`), or a Multi-Instance body under `MultiInstanceInputFailure.hold` whose count or collection reads a name
(`heldLoopReads`). -/
def MayHold (program : Program) (element : Element) : Prop :=
  element.envelope?.isSome = true ∧
    (Associated element ∨ (heldLoopReads program element).all = true ∨ (heldLoopReads program element).names ≠ [])

/-- The names whose write may release a held occurrence of `element`, those its InputSet's availability reads: the
sources of its Data Input Associations, its envelope's and a Call's copies, and a held Multi-Instance body's count or
collection (`heldLoopReads`); never an input parameter's source, its work's own reads or a completion condition. -/
def ReleaseReads (program : Program) (element : Element) : NameSet :=
  (mappingReads ((((element.envelope?.map (·.inputs)).getD []) ++ callInputs element).filter
      fun mapping => decide (mapping.dialect = .dataAssociation))).union
    (heldLoopReads program element)

/-! ## The walk -/

/-- How a walk goes on: where it stops, and whether a token ending in a Scope completes it, a called process's end
its Calls, and a looping element's instance begins the next. -/
structure Walk where
  stop : Element → Prop
  ascends : Bool
  /-- The Scopes and Calls whose completion an ascent may visit: every one, unless a pairwise comparison stops below the
  Scopes its two units share (`Kernel.Laws.Flow.stoppingAt`). -/
  ascendsInto : ElementId → Prop := fun _ => True

def Stops (walk : Walk) (element : Element) : Prop := walk.stop element ∧ ¬ RunsThrough element

/-- The visits a token leaving `element` makes on its own way: its flows and Link, and when it goes on nowhere and
the walk ascends, its parent's completion or its called process's Calls', those `ascendsInto` admits; a handler
completes no parent. -/
inductive OnwardVisit (program : Program) (walk : Walk) (element : Element) : Visit → Prop where
  | next {target : Element} : Continuing program element target → OnwardVisit program walk element (.enters target)
  | parent {parent : ElementId} {scope : Element} : walk.ascends = true →
      (∀ target, ¬ Continuing program element target) → ¬ Handler element → element.header.parent = some parent →
      walk.ascendsInto parent → program.element? parent = some scope → OnwardVisit program walk element (.completes scope)
  | caller {process : CalledProcess} {call : Element} : walk.ascends = true →
      (∀ target, ¬ Continuing program element target) → ¬ Handler element → element.header.parent = none →
      program.processOf element.header = some process → call ∈ program.elements → Calls program call process →
      walk.ascendsInto call.header.id → OnwardVisit program walk element (.completes call)

/-- `OnwardVisit` from a visit lying in the called instances `chain` names (`CatcherAlong`), each visit with the chain it
lies in: inside the innermost, a token ending at its process level completes only the Call that started it
(`Kernel.Admission.Flow.onwardAlong`). -/
inductive OnwardAlong (program : Program) (walk : Walk) : List ElementId → Element → Visit → List ElementId → Prop where
  | blind {element : Element} {visit : Visit} : OnwardVisit program walk element visit →
      OnwardAlong program walk [] element visit []
  | next {id : ElementId} {rest : List ElementId} {element target : Element} : Continuing program element target →
      OnwardAlong program walk (id :: rest) element (.enters target) (id :: rest)
  | parent {id : ElementId} {rest : List ElementId} {element scope : Element} {parent : ElementId} : walk.ascends = true →
      (∀ target, ¬ Continuing program element target) → ¬ Handler element → element.header.parent = some parent →
      walk.ascendsInto parent → program.element? parent = some scope →
      OnwardAlong program walk (id :: rest) element (.completes scope) (id :: rest)
  | starter {id : ElementId} {rest : List ElementId} {element call : Element} : walk.ascends = true →
      (∀ target, ¬ Continuing program element target) → ¬ Handler element → element.header.parent = none →
      walk.ascendsInto id → program.element? id = some call → OnwardAlong program walk (id :: rest) element (.completes call) rest

/-- What `element`'s completion makes beside its own way besides the catchers of its raise: the handlers it begins, a
handler's fellow handlers and their trigger's resumption, and every Signal subscription its Signal throw may resume
(`SignalCaught`, CIB-OP-0019). -/
inductive Besides (program : Program) (element : Element) : Visit → Prop where
  | compensated {handler : Element} : Compensates program element → HandlersOf program element handler →
      Besides program element (.enters handler)
  | fellow {thrower own handler : Element} : Handler element → thrower ∈ program.elements → Compensates program thrower →
      HandlersOf program thrower own → own.header.id = element.header.id → HandlersOf program thrower handler →
      Besides program element (.enters handler)
  | trigger {thrower own : Element} : Handler element → thrower ∈ program.elements → Compensates program thrower →
      HandlersOf program thrower own → own.header.id = element.header.id → Besides program element (.completes thrower)
  | signalled {visit : Visit} : SignalCaught program element visit → Besides program element visit

/-- The visits `element`'s completion makes beside its own way: the catchers of its raise and what it makes besides
(`Besides`). -/
def Beyond (program : Program) (element : Element) (visit : Visit) : Prop :=
  (Raises element ∧ Catcher program element visit) ∨ Besides program element visit

/-- `Beyond` from a visit lying in the called instances `chain` names, each visit with the chain it lies in: a raise's
catchers along the chain (`CatcherAlong`); what it makes besides, which may lie anywhere, outside every called
instance. -/
def BeyondAlong (program : Program) (chain : List ElementId) (element : Element) (visit : Visit)
    (tag : List ElementId) : Prop :=
  (Raises element ∧ CatcherAlong program chain element visit tag) ∨ (tag = [] ∧ Besides program element visit)

/-- A called process's level the entry of the Call `element` opens: the children of a process its selector binds at its
caller's deployment. -/
def CalledLevel (program : Program) (element : Element) (level : List Element) : Prop :=
  ∃ work, (element.activity?.bind fun (_, payload) => payload.work.call?) = some work ∧
    ∃ process ∈ program.calledProcessFor program.options.calledElementResolution (program.caller element.header)
      work, level = program.processChildren process

/-- The level the entry of `element` opens: a Scope's children, or a called process's for a Call. -/
def OpensLevel (program : Program) (element : Element) (level : List Element) : Prop :=
  (∃ header payload, element.scope? = some (header, payload) ∧ level = program.children (some header.id)) ∨
    ∃ header payload work process, element.activity? = some (header, payload) ∧ payload.work.call? = some work ∧
      process ∈ program.calledProcessFor program.options.calledElementResolution (program.caller element.header)
        work ∧ level = program.processChildren process

/-- What begins with the level the entry of `element` opens: a Scope's entered children, a Call's called none starts. -/
inductive LevelBegins (program : Program) (element : Element) : Element → Prop where
  | child {header : Header} {payload : ScopePayload} {child : Element} : element.scope? = some (header, payload) →
      EnteredChildren program header.id child → LevelBegins program element child
  | called {level : List Element} {child : Element} {header : Header} {payload : StartPayload} :
      CalledLevel program element level → child ∈ level → child.start? = some (header, payload) →
      payload.subscription = none → LevelBegins program element child

/-- An Event Sub-Process of the level the entry of `element` opens whose Conditional start may hold already, so that the
entry fires it. -/
def LevelFires (program : Program) (element start : Element) : Prop :=
  ∃ level subscription, OpensLevel program element level ∧ start ∈ level ∧ EventSubProcessStart start subscription ∧
    Conditional subscription

/-- What the entry of `element` begins in the level it opens (BPMN 2.0.2 §10.3.6, §13.3.4; `Kernel.Step.afterEntry`): what
begins with the level, and the Event Sub-Processes that fire as it opens. Every law that walks from an entry reads this one,
but `enteredFrom`, which says why, and `enteredChild`, the path of one child alone. -/
def LevelEntry (program : Program) (element : Element) (visit : Visit) : Prop :=
  ∃ child, (LevelBegins program element child ∨ LevelFires program element child) ∧ visit = .enters child

/-- The visits beginning `element` makes in its own process: a Conditional boundary and an Event-Based Gateway's
Conditional arm may fire on entry, a Scope begins what its entry begins (`LevelEntry`), and a loop that may run no
instance completes. -/
inductive Entering (program : Program) (element : Element) : Visit → Prop where
  | condition {envelope : Envelope} {boundary : Boundary} : element.envelope? = some envelope →
      boundary ∈ envelope.boundaries → Conditional boundary.subscription → Entering program element (.fires boundary)
  | arm {flow : FlowId} {arm : Element} {header : Header} {payload : EventPayload} {subscription : Subscription} :
      WaitsGateway element → flow ∈ element.outgoing → Targets program flow arm → arm.event? = some (header, payload) →
      payload.catch? = some subscription → Conditional subscription → Entering program element (.completes arm)
  | level {visit : Visit} : element.scope?.isSome = true → LevelEntry program element visit → Entering program element visit
  | empty : MayRunNone element → Entering program element (.completes element)

/-- The visits a Call's entry makes in the called instance it starts (`LevelEntry`). -/
def CalledEntry (program : Program) (element : Element) (visit : Visit) : Prop :=
  element.scope? = none ∧ LevelEntry program element visit

/-- The resumptions of the Signal subscriptions beginning `element` opens and leaves waiting: its catch and boundaries
when it `stops` there, an Event-Based Gateway's Signal arms, the Signal Event Sub-Process starts of a Scope's interior
or of the called process's level a Call's entry opens. -/
inductive Opened (program : Program) (element : Element) (stops : Prop) : Visit → Prop where
  | caught {header : Header} {payload : EventPayload} {subscription : Subscription} : stops →
      element.event? = some (header, payload) → payload.catch? = some subscription → Signalled subscription →
      Opened program element stops (.completes element)
  | attached {envelope : Envelope} {boundary : Boundary} : stops → element.envelope? = some envelope →
      boundary ∈ envelope.boundaries → Signalled boundary.subscription → Opened program element stops (.fires boundary)
  | arm {flow : FlowId} {arm : Element} {header : Header} {payload : EventPayload} {subscription : Subscription} :
      WaitsGateway element → flow ∈ element.outgoing → Targets program flow arm → arm.event? = some (header, payload) →
      payload.catch? = some subscription → Signalled subscription → Opened program element stops (.completes arm)
  | start {header : Header} {payload : ScopePayload} {start : Element} {subscription : Subscription} :
      element.scope? = some (header, payload) → start ∈ program.children (some header.id) →
      EventSubProcessStart start subscription → Signalled subscription → Opened program element stops (.enters start)
  | called {level : List Element} {start : Element} {subscription : Subscription} : CalledLevel program element level →
      start ∈ level → EventSubProcessStart start subscription → Signalled subscription →
      Opened program element stops (.enters start)

/-- What `element` reads and writes when it runs: `Kernel.footprint`'s account and what `Kernel.writes` adds. -/
def runFootprint (program : Program) (element : Element) : Footprint :=
  { reads := (footprint program element).reads, writes := (footprint program element).writes.union (writes element) }

/-- The regions one visit may remove: an interrupting boundary's host, an interrupting Event Sub-Process's or Terminate
End's parent, the body an instance's completion may end early, and the whole instance for a run whose Error no catcher
takes. -/
def VisitWithdraws (program : Program) (walk : Walk) (chain : List ElementId) : Visit → Region → Prop
  | .fires boundary, region => Interruption program boundary region
  | .passes _, _ => False
  | .released _, _ => False
  | .completes element, region => UnhandledAlong program chain element region ∨ EarlyEnd program element region
  | .enters element, region => Removal element region ∨ (¬ Stops walk element ∧ UnhandledAlong program chain element region)

/-- A start Event of the root process, whose start arms the root's Event Sub-Process starts. -/
def RootStart (program : Program) (element : Element) : Prop :=
  element.start?.isSome = true ∧ element.header.parent = none ∧ program.inCalledProcess element.header.id = false

/-- A subscription beginning `element` opens (`opening`) or completing it ends: its boundaries', its catch's, the Event
Sub-Process starts of the level its entry opens, an Event-Based Gateway's arms', and on opening a root start Event the
root level's starts. -/
inductive Held (program : Program) (opening : Bool) (element : Element) : Subscription → Prop where -- guard-exception(3): a law about which subscriptions an element holds, not a copy of `ItemSite`.
  | boundary {envelope : Envelope} {boundary : Boundary} : element.envelope? = some envelope →
      boundary ∈ envelope.boundaries → Held program opening element boundary.subscription
  | caught {header : Header} {payload : EventPayload} {subscription : Subscription} :
      element.event? = some (header, payload) → payload.catch? = some subscription → Held program opening element subscription
  | start {level : List Element} {start : Element} {subscription : Subscription} : OpensLevel program element level →
      start ∈ level → EventSubProcessStart start subscription → Held program opening element subscription
  | root {start : Element} {subscription : Subscription} : opening = true → RootStart program element →
      start ∈ program.siblings element.header → EventSubProcessStart start subscription →
      Held program opening element subscription
  | arm {flow : FlowId} {arm : Element} {header : Header} {payload : EventPayload} {subscription : Subscription} :
      WaitsGateway element → flow ∈ element.outgoing → Targets program flow arm → arm.event? = some (header, payload) →
      payload.catch? = some subscription → Held program opening element subscription

/-- A subscription removing `element` ends: its boundaries', its catch's, an Event Sub-Process's start. -/
def Carries (element : Element) (subscription : Subscription) : Prop :=
  (∃ envelope boundary, element.envelope? = some envelope ∧ boundary ∈ envelope.boundaries ∧
    subscription = boundary.subscription) ∨
  (∃ header payload, element.event? = some (header, payload) ∧ payload.catch? = some subscription) ∨
  EventSubProcessStart element subscription

/-- What a visit reads of the subscriptions it opens or ends (CIB-OP-0016): beginning an element opens
what it holds and, unless the walk stops there, ends it; completing one ends it; a region the visit removes ends what
every removed element carries. Each reads the names through which a write ordered against it changes what it fires
(`conditionNames`), value-blind. Opening any subscription also reads what the opening evaluates once, a Timer's value or
a Message's or Signal's name (`armingReads`). -/
inductive Lifetime (program : Program) (walk : Walk) (chain : List ElementId) : Visit → NameSet → Prop where
  | opens {element : Element} {subscription : Subscription} {trigger : ConditionTrigger} :
      Held program true element subscription → subscription.trigger.condition? = some trigger →
      Lifetime program walk chain (.enters element) (conditionNames program.options.conditionalRetrigger true trigger)
  | evaluates {element : Element} {subscription : Subscription} : Held program true element subscription →
      Lifetime program walk chain (.enters element) (armingReads subscription.trigger)
  | runsThrough {element : Element} {subscription : Subscription} {trigger : ConditionTrigger} : ¬ Stops walk element →
      Held program false element subscription → subscription.trigger.condition? = some trigger →
      Lifetime program walk chain (.enters element) (conditionNames program.options.conditionalRetrigger false trigger)
  | completes {element : Element} {subscription : Subscription} {trigger : ConditionTrigger} :
      Held program false element subscription → subscription.trigger.condition? = some trigger →
      Lifetime program walk chain (.completes element) (conditionNames program.options.conditionalRetrigger false trigger)
  | removes {visit : Visit} {region : Region} {id : ElementId} {element : Element} {subscription : Subscription}
      {trigger : ConditionTrigger} : VisitWithdraws program walk chain visit region → MayRemove program region id →
      program.element? id = some element → Carries element subscription → subscription.trigger.condition? = some trigger →
      Lifetime program walk chain visit (conditionNames program.options.conditionalRetrigger false trigger)

/-- What one visit's run reads and writes: a boundary its catch's writes, an element its run, an element the walk stops
at what it reads when it begins. -/
def VisitRun (program : Program) (walk : Walk) : Visit → Footprint → Prop
  | .fires boundary, found => found = { writes := { names := catchWrites boundary.subscription } }
  | .passes element, found => found = runFootprint program element
  | .completes element, found => found = runFootprint program element
  | .released _, _ => False
  | .enters element, found => (Stops walk element ∧ found = { reads := beginReads program element }) ∨
      (¬ Stops walk element ∧ found = runFootprint program element)

/-- What a visit's write evaluates of an open Conditional it may make true: its whole condition, every name it reads, so
that a concurrent unit's write of another of them decides whether it fires. -/
def Evaluates (program : Program) (walk : Walk) (written : Visit) (names : NameSet) : Prop :=
  ∃ run visit subscription trigger, VisitRun program walk written run ∧ ProgramCatching program Conditional visit ∧
    MayMakeTrue program run.writes visit ∧ visitSubscription visit = some subscription ∧
    subscription.trigger.condition? = some trigger ∧ names = expressionReads trigger.condition

/-- What one visit reads and writes: its run's account (`VisitRun`), what it reads of the subscriptions it opens or ends
(`Lifetime`) and what its write evaluates of the open ones (`Evaluates`). -/
def VisitFootprint (program : Program) (walk : Walk) (chain : List ElementId) (visit : Visit) (found : Footprint) :
    Prop :=
  VisitRun program walk visit found ∨
    ∃ names, (Lifetime program walk chain visit names ∨ Evaluates program walk visit names) ∧ found = { reads := names }

/-- A unit of work: a walk from its start visits, and the elements of which an occurrence may be held while it runs, so
that its writes may release it: every one, unless the unit's origin excludes it (`Kernel.Laws.Flow.HeldBeside`). -/
structure WorkUnit where
  walk : Walk
  start : Visit → Prop
  mayWait : Element → Prop := fun _ => True
  /-- Of the Scopes and Calls the walk does not ascend into, those that hold the unit in one occurrence whatever else is open:
  every one, unless the unit's start says otherwise (`Kernel.Laws.Flow.held`). -/
  lasts : ElementId → Prop := fun _ => True

/-- The visits a unit reaches in one closure, each with the called instances it lies in (`CatcherAlong`), the closure
walk's rules stated declaratively: a completion goes on (`OnwardAlong`) and makes what it makes beside (`BeyondAlong`),
and under `ascends` a looping element's instance begins the next; an entered element makes its entry visits
(`Entering`), a Call's into the called instance it starts, which lies in that instance (`CalledEntry`, issue #219), or
outside every instance when the Call is already on the chain, a recursion whose caller-blind rules hold of any instance,
and, unless it stops there, completes at once; a fired boundary enters its targets; a release begins its element; and
once anything is written, every Conditional of the program may resume (CIB-EXT-0035), and what waits on a written name
is released (BPMN 2.0.2 §10.4.2) where it may be held beside the unit or the unit began it, each outside every called
instance. -/
inductive Walked (program : Program) (unit : WorkUnit) : Visit → List ElementId → Prop where
  | start {visit : Visit} : unit.start visit → Walked program unit visit []
  | completes {element : Element} {chain : List ElementId} {visit : Visit} {tag : List ElementId} :
      Walked program unit (.completes element) chain →
      (OnwardAlong program unit.walk chain element visit tag ∨ BeyondAlong program chain element visit tag ∨
        (unit.walk.ascends = true ∧ NextInstance program element ∧ visit = .enters element ∧ tag = chain)) →
      Walked program unit visit tag
  | enters {element : Element} {chain : List ElementId} {visit : Visit} {tag : List ElementId} :
      Walked program unit (.enters element) chain →
      ((Entering program element visit ∧ tag = chain) ∨
        (CalledEntry program element visit ∧
          tag = if element.header.id ∈ chain then [] else element.header.id :: chain) ∨
        (¬ Stops unit.walk element ∧
          (OnwardAlong program unit.walk chain element visit tag ∨ BeyondAlong program chain element visit tag))) →
      Walked program unit visit tag
  | fires {boundary : Boundary} {chain : List ElementId} {flow : FlowId} {target : Element} :
      Walked program unit (.fires boundary) chain → flow ∈ boundary.outgoing → Targets program flow target →
      Walked program unit (.enters target) chain
  | released {element : Element} {chain : List ElementId} : Walked program unit (.released element) chain →
      Walked program unit (.enters element) chain
  | arms {written visit : Visit} {chain : List ElementId} {found : Footprint} : Walked program unit written chain →
      VisitFootprint program unit.walk chain written found → (found.writes.names ≠ [] ∨ found.writes.all = true) →
      ProgramCatching program Conditional visit → Walked program unit visit []
  | releases {written : Visit} {chain : List ElementId} {found : Footprint} {element : Element} :
      Walked program unit written chain → VisitFootprint program unit.walk chain written found →
      element ∈ program.elements → MayHold program element → (ReleaseReads program element).meets found.writes = true →
      unit.mayWait element → Walked program unit (.released element) []
  | releasesOwn {written : Visit} {chain tag : List ElementId} {found : Footprint} {element : Element} :
      Walked program unit written chain → VisitFootprint program unit.walk chain written found →
      element ∈ program.elements → MayHold program element → (ReleaseReads program element).meets found.writes = true →
      Walked program unit (.enters element) tag → Walked program unit (.released element) []

/-- The visits a unit reaches in one closure, in any called instance (`Walked`). -/
def Reaches (program : Program) (unit : WorkUnit) (visit : Visit) : Prop := ∃ chain, Walked program unit visit chain

/-- The visits a unit reaches outside every called instance a Call of its walk started, whose work another unit's removal
may reach. A visit inside such an instance is new: no other unit removes its work but by removing the Call holding it
(BPMN 2.0.2 §10.3.6: a called process runs as a separate instance). -/
def Shared (program : Program) (unit : WorkUnit) (visit : Visit) : Prop := Walked program unit visit []

/-- A removal of `element` by another unit reaches the unit's work: the unit begins it (`Shared`), or completes it where it
is an Activity or Scope, which stood until then. A Scope whose last token ends completes at its idle check, beside every
other unit, though the unit begins nothing in it (`Step.idleChecks`). An Event completes as it is resumed, before any
token moves, so another unit's removal reaches only what it leads to, or what a use of its subscription does. -/
def Exposes (program : Program) (unit : WorkUnit) (element : Element) : Prop :=
  Shared program unit (.enters element) ∨ (element.envelope?.isSome = true ∧ Shared program unit (.completes element))

/-- `element` runs in the unit: it completes, or begins and does not stop. -/
def Acts (program : Program) (unit : WorkUnit) (element : Element) : Prop :=
  Reaches program unit (.completes element) ∨ (Reaches program unit (.enters element) ∧ ¬ Stops unit.walk element)

/-- A name set the unit writes. -/
def Writing (program : Program) (unit : WorkUnit) (names : NameSet) : Prop :=
  ∃ visit chain found, Walked program unit visit chain ∧ VisitFootprint program unit.walk chain visit found ∧ names = found.writes

/-! ## Standing things

Two units of one closure may act on a thing that stood before it, or that one of them opens: the open subscriptions that
hang on an element, and an Activity's or Scope's compensation records. An `Account` says of a unit which things it opens,
uses and ends, and one table (`Contends`) says which of these conflict, so that a proof about two units reads facts about
things and never which construct acted. -/

/-- A thing that stands between micro-steps and that a unit which did not open it may act on: the open subscriptions that
hang on an element (`Anchors`), or the compensation records of an Activity or Scope. -/
inductive Thing where
  | subscriptions (host : ElementId)
  | records (subject : ElementId)

/-- The element a thing stands at, whose removal ends it. -/
def Thing.host : Thing → ElementId
  | .subscriptions host => host
  | .records subject => subject

/-- A unit's use of a thing: whether it ends it (`takes`), and whether the names the unit writes decide its order against
the thing's opening and ending (`named`), which is then a race of names (`Races`, `Lifetime`) and no interference: what a
write did still holds for a subscription that opens after it. -/
structure Use where
  thing : Thing
  takes : Bool
  named : Bool := false

/-- What a unit that runs the elements `acts` and writes `written` uses: what hangs on the anchors of every subscription one
of its Signal throws may resume or its writes may make true, and the records its Compensation throws and Cancel Ends may
compensate (`Kernel.Admission.Flow.usesOf`). What resumed the unit itself is not its own use: one batch of signals resumes
everything a throw or a write wakes before any token moves. -/
inductive Uses (program : Program) (acts : Element → Prop) (written : NameSet → Prop) : Use → Prop where
  | signals {element : Element} {visit : Visit} {id : ElementId} {takes : Bool} : acts element →
      SignalCaught program element visit → Anchors program visit id → (takes = true ↔ TakesSubscription visit) →
      Uses program acts written { thing := .subscriptions id, takes }
  | writes {names : NameSet} {visit : Visit} {id : ElementId} {takes : Bool} : written names →
      (names.names ≠ [] ∨ names.all = true) → ProgramCatching program Conditional visit → MayMakeTrue program names visit →
      Anchors program visit id → (takes = true ↔ TakesSubscription visit) →
      Uses program acts written { thing := .subscriptions id, takes, named := true }
  | compensates {element : Element} {id : ElementId} : acts element → Compensated program element id →
      Uses program acts written { thing := .records id, takes := true }

/-- Running `element` opens the records `subject` left: its own, or as a Scope around `subject`, which hands them up (BPMN
2.0.2 §13.5.5). -/
def Records (program : Program) (element : Element) (subject : ElementId) : Prop :=
  element.header.id = subject ∨ Encompasses program element.header.id subject

/-- What a unit does to standing things: which it opens, which it uses and which it ends. -/
structure Handling where
  opens : Thing → Prop
  uses : Use → Prop
  ends : Thing → Prop

/-- What `Apart` compares of a unit: its footprint, the regions it may remove, what it does to standing things, and
`exposed`, the elements whose removal reaches it from the other unit of its pair: those it begins or completes outside the
called instances its own Calls start (`Exposes`) and those the things it uses stand at, or for a second occurrence of the
same work the element holding both. -/
structure Account extends Handling where
  footprint : Footprint → Prop
  withdraws : Region → Prop
  exposed : ElementId → Prop

/-- What a unit uses (`Uses`). -/
def WorkUnit.uses (program : Program) (unit : WorkUnit) : Use → Prop := Uses program (Acts program unit) (Writing program unit)

def WorkUnit.account (program : Program) (unit : WorkUnit) : Account where
  footprint found := ∃ visit chain, Walked program unit visit chain ∧ VisitFootprint program unit.walk chain visit found
  withdraws region := ∃ visit chain, Walked program unit visit chain ∧ VisitWithdraws program unit.walk chain visit region
  opens
    | .subscriptions id => ∃ element, element.header.id = id ∧ Reaches program unit (.enters element)
    | .records id => ∃ element, Acts program unit element ∧ Records program element id
  uses := unit.uses program
  ends
    | .subscriptions id => ∃ element, element.header.id = id ∧ element.envelope?.isSome = true ∧ Acts program unit element
    | .records _ => False
  exposed id := (∃ element, element.header.id = id ∧ Exposes program unit element) ∨
    ∃ used, unit.uses program used ∧ used.thing.host = id

/-- The resumptions of the Signal subscriptions a unit leaves open, which one later broadcast resumes together. -/
def Wakes (program : Program) (unit : WorkUnit) (visit : Visit) : Prop :=
  ∃ element, Reaches program unit (.enters element) ∧ Opened program element (Stops unit.walk element) visit

/-- A token of the unit may end: an element it runs through goes on nowhere. -/
def Ends (program : Program) (unit : WorkUnit) : Prop :=
  ∃ element, Reaches program unit (.enters element) ∧ ¬ Stops unit.walk element ∧
    (∀ next, ¬ Continuing program element next) ∧
    ∀ header payload child, element.scope? = some (header, payload) → ¬ EnteredChildren program header.id child

/-- A name one unit writes and the other reads or writes (`Footprint.races`), the conflict `flow.concurrentWrite`
refuses. -/
def Races (left right : Account) : Prop :=
  ∃ own other, left.footprint own ∧ right.footprint other ∧ own.races other = true

/-- The table over standing things (`Kernel.Admission.Flow.Concurrency.contends`): a use conflicts with another use of the
thing when either ends it, and, unless names order them, with its opening and its ending. Two openings, two endings and an
opening beside an ending never conflict, since neither unit acts on what the other leaves. -/
def Contends (used : Use) (other : Handling) : Prop :=
  (∃ found, other.uses found ∧ found.thing = used.thing ∧ (found.takes = true ∨ used.takes = true)) ∨
    (used.named = false ∧ (other.opens used.thing ∨ other.ends used.thing))

/-- A use that takes no more than another of the same thing conflicts with no more, and with a unit that does no more. -/
theorem Contends.mono {used declared : Use} {own other : Handling} (thing : declared.thing = used.thing)
    (named : declared.named = used.named) (takes : used.takes = true → declared.takes = true)
    (opens : ∀ thing, own.opens thing → other.opens thing) (ends : ∀ thing, own.ends thing → other.ends thing)
    (uses : ∀ used, own.uses used → ∃ declared, other.uses declared ∧ declared.thing = used.thing ∧
      (used.takes = true → declared.takes = true)) (holds : Contends used own) : Contends declared other := by
  rcases holds with ⟨found, inside, same, either⟩ | ⟨unnamed, acted⟩
  · obtain ⟨found', inside', same', takes'⟩ := uses found inside
    exact .inl ⟨found', inside', (same'.trans same).trans thing.symm, either.imp takes' takes⟩
  · exact .inr ⟨named.trans unnamed, thing ▸ acted.imp (opens _) (ends _)⟩

/-- `own` acts on `other`'s work or on a thing both act on: it may remove a region reaching it, or uses a thing `other`
opens, ends or takes, the conflict `flow.concurrentInterference` refuses. -/
def Interferes (program : Program) (own other : Account) : Prop :=
  (∃ region id, own.withdraws region ∧ other.exposed id ∧ MayRemove program region id) ∨ ∃ used, own.uses used ∧ Contends used other.toHandling

end Kernel.Laws.Flow
