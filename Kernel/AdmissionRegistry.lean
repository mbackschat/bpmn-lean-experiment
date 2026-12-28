module

public import Kernel.Admission.Data
public import Kernel.Admission.Flow
public import Kernel.Admission.Flow.Concurrency
public import Kernel.Admission.Flow.Order
public import Kernel.Admission.Listeners
public import Kernel.Admission.Profile
public import Kernel.Admission.Work
public import Kernel.Admission.MultiInstance
public import Kernel.Admission.Propagation
public import Kernel.Admission.Scopes
public import Kernel.Admission.Subscriptions
public import Kernel.Admission.Subscriptions.Starts

/-! # Admission registry: the first refusal of any element, in program order. Only `Kernel.Run` imports it. -/

public section

namespace Kernel.AdmissionRegistry

/-- Whether an Activity's or Scope's compensation boundary names the element by an Association. -/
def associated (program : Program) (id : ElementId) : Bool :=
  program.elements.any fun element => ((element.envelope?.map (·.compensationHandlers)).getD []).contains id

/-- Refusals an Activity owes because of how it begins. A compensation handler begins as a token would
(`Kernel.Feature.Work.behaveActivity`), so it may have inputs and do any admitted work. -/
def activityOrigin (program : Program) (header : Header) (payload : ActivityPayload) : Option String :=
  if Admission.Scopes.implicitChild program header && !Admission.Work.beginsWithoutToken payload.work then
    some "scope.implicitStart"
  else none

/-- Where a compensation handler sits. BPMN 2.0.2 §10.7.1 puts a Compensation Activity "outside the normal flow" and
marks it `isForCompensation` (Table 10.3), the one reading of a handler (`Element.isCompensationActivity`), so an
associated element without the mark and a marked one with a Sequence Flow, whether an Association names it or not, are
refused; CIB refuses both at deployment (`BpmnParse.java:905-910`, `:4327-4337`). A marked one with a boundary Event is
refused under every profile (`compensation.handlerBoundary`, CIB-LIM-0096): a handler runs in a compensation context,
which its run leaves once the handler completes, so a boundary's path there would have no place to run
(`Compensation.handlerCompleted`); BPMN 2.0.2 does not forbid the boundary, and CIB refuses it at deployment, as it parses
boundaries before handlers (`BpmnParse.java:729-743`, `:3283-3286`). A marked one with a Multi-Instance loop is refused
under every profile (`compensation.handlerMultiInstance`, CIB-DEV-0021): BPMN 2.0.2 lets the two markers stand together
(§10.3.3, §10.3.5), while CIB runs the handler once, whatever its loop says, a Task and a Sub-Process alike. An Event
Sub-Process, whose start is `eventSubProcess`, is a handler by that start, not by a mark: it may carry the mark, or a
handler list name it, only when the start is a Compensation start, the one Event Sub-Process §10.7.1 and §13.5.5 make a
handler (`compensation.handlerEventSubProcessStart`, under every profile). `Feature.Compensation.beginHandler` would
otherwise begin a listed one as a handler whatever its trigger, and every reader of the mark would take a marked one,
which its own trigger starts, for a handler: the closure walk would miss that its end completes its parent
(`Admission.Flow.handler`), `Admission.Work.deferredPosition` its asynchronous marks. Table 10.3 activates a marked
Activity by compensation alone; CIB starts such a one by its trigger (CIB-DEV-0019), makes an Event Sub-Process its
scope's handler only from a Compensation start (`BpmnParse.java:1182-1195`) and refuses an Association to one not marked
(`:905-910`). It is placed by `processEventSubProcess`. Where a handler sits relative to its subject is
`Admission.Flow.handlerReference` (`compensation.handlerPlacement`). -/
def handlerPlacement (program : Program) (header : Header) (envelope : Envelope) (eventSubProcess : Option Subscription) :
    Option String :=
  if let some start := eventSubProcess then
    if (envelope.forCompensation || associated program header.id) && !Admission.Subscriptions.compensates start then
      some "compensation.handlerEventSubProcessStart"
    else none
  else if associated program header.id && !envelope.forCompensation then some "compensation.handlerNotForCompensation"
  else if envelope.forCompensation && (!envelope.incoming.isEmpty || !envelope.outgoing.isEmpty) then
    some "compensation.handlerFlow"
  else if envelope.forCompensation && !envelope.boundaries.isEmpty then some "compensation.handlerBoundary"
  else if envelope.forCompensation && envelope.multiInstance.isSome then some "compensation.handlerMultiInstance"
  else none

/-- A compensation handler that is neither an Activity nor a Scope: an Event, a Gateway or a start Event carries no
`isForCompensation` mark, which BPMN 2.0.2 gives an Activity alone (§10.7.1, Table 10.3), so an Association naming one is
refused as an unmarked handler, under every profile; CIB parses it as an activity without the mark and refuses the
Association at deployment (`BpmnParse.java:905-910`). `handlerPlacement` reads the mark of Activities and Scopes, and
`Feature.Compensation.beginHandler` begins only those. -/
def handlerKind (program : Program) (entry : Element) : Option String :=
  if entry.activity?.isNone && entry.scope?.isNone && associated program entry.header.id then
    some "compensation.handlerNotForCompensation"
  else none

/-- BPMN 2.0.2 §13.5.5 contains a Compensation Event Sub-Process "within a Process or a Sub-Process"; CIB refuses one at
Process level (`BpmnParse.java:1187-1190`, CIB-LIM-0044), whose records would come from the calling hierarchy. -/
def processEventSubProcess (header : Header) (payload : ScopePayload) : Option String :=
  match header.parent, Admission.Scopes.eventSubProcess? payload with
  | none, some (start, _) =>
    if Admission.Subscriptions.compensates start then some "compensation.processEventSubProcess" else none
  | none, none => none
  | some _, _ => none

/-- Whether `element` runs as a compensation handler: an Activity or Scope marked for compensation, or a Compensation
Event Sub-Process, either of which may run after the occurrences enclosing it ended. -/
def compensationHandler (element : Element) : Bool :=
  (element.envelope?.any (·.forCompensation)) ||
    ((element.scope?).bind fun (_, payload) => Admission.Scopes.eventSubProcess? payload).any
      (Admission.Subscriptions.compensates ·.1)

/-- The items the Scopes enclosing `id` declare, `id` itself included, and those among them no compensation handler
stands between: the items `id` may name, and the framed ones (`Admission.Data.ItemAccess`). -/
def enclosingItems (program : Program) (id : Option ElementId) : List String × List String :=
  let rec go (fuel : Nat) (current : Option ElementId) (handled : Bool) : List String × List String :=
    match fuel, current.bind program.element? with
    | 0, _ | _, none => ([], [])
    | fuel + 1, some element =>
      let own := ((element.scope?).map (·.2.items)).getD []
      let (outer, framed) := go fuel element.header.parent (handled || compensationHandler element)
      (own ++ outer, (if handled then [] else own) ++ framed)
  go (program.elements.length + 1) id false

/-- The first name of a Scope's item the model names at `element` from outside that Scope, in whatever place names a
variable. BPMN 2.0.2 §10.4.1 lets only a Scope's contents access its items, and a frame shows an item only in its Scope
(`State.shows`), so a value such an element wrote or meant to read under this name would be hidden from it. The whole
program counts, since `Program.itemScope?` tells an item by its identifier alone. -/
def itemNamedOutside (program : Program) (element : Element) : Option String :=
  let names (found : NameSet) : List String := found.names ++ found.texts.flatMap Admission.Data.juelNames
  let outside (scope : Option ElementId) (named : List String) : Option String :=
    named.find? fun name => (program.itemScope? name).isSome && !(enclosingItems program scope).1.contains name
  let here := namedHere program element
  if (Admission.Data.scopedItems program).isEmpty then none
  else outside (some element.header.id) ((names here.reads).filter (!(receivedNames element).contains ·) ++ names here.writes) <|>
    (if element.scope?.isSome then outside element.header.parent (names (namedAround program element)) else none) <|>
    outside none (names (namedCalled element))

/-- The site of an expression in `id`'s scope: its Data Associations name the items of the Scopes enclosing it. -/
def site (program : Program) (id : Option ElementId) : Admission.Data.Site :=
  let (accessible, framed) := enclosingItems program id
  { counters := Admission.MultiInstance.countersAt program id
    items := { declared := Admission.Data.scopedItems program, sources := accessible, targets := accessible, framed } }

def targets (mappings : List Mapping) : List String := mappings.map (·.target)

/-- How a subscription in the scope of `id` reads an expression of its trigger: the Core JUEL table at that site. -/
def subscriptionReading (program : Program) (id : Option ElementId) : Admission.Subscriptions.Reading :=
  { juel := fun nodes => Admission.Data.juelNodes nodes (site program id)
    dates := fun nodes => Admission.Data.juelNodes nodes { site program id with dates := true }
    name := Admission.Data.juelName (site program id) }

/-- The ItemAwareElements of the process `header`'s element belongs to (`Program.declarations`). -/
def declarations (program : Program) (header : Header) : List ItemDecl :=
  ((program.processOf header).map (·.declarations)).getD program.declarations

/-- `site` with the ItemAwareElements of `header`'s process and the Data Outputs its record carries, keyed as its Data
Associations read them (`Admission.Data.Site`). -/
def typed (program : Program) (header : Header) (outputs : List ItemDecl) (here : Admission.Data.Site) :
    Admission.Data.Site :=
  { here with typing := declarations program header, outputs }

/-- A subscription's outputs read and write in the scope of `id`; `owner` is the element that carries it, whose catch
Data Outputs its outputs read by their names (`Kernel.Feature.Work.triggerActivity`). -/
def subscriptionData (program : Program) (owner : Header) (id : Option ElementId) (subscription : Subscription) :
    Option String :=
  let outputs := subscription.dataOutputs.map fun output => { output with id := output.name.getD output.id }
  Admission.Subscriptions.carried subscription <|> subscription.dataOutputs.findSome? Admission.Data.declaration <|>
    Admission.Data.mappings program.options [(typed program owner outputs (site program id), subscription.outputs)] <|>
    Admission.MultiInstance.counterTarget (Admission.MultiInstance.countersAt program id) (targets subscription.outputs)

/-- A boundary belongs to its host's body, so its outputs are in the scope enclosing the host; its envelope
and its outflow (`Admission.Flow.continues`) follow its data. -/
def boundaryData (program : Program) (host : Header) (boundaries : List Boundary) : Option String :=
  boundaries.findSome? fun boundary =>
    subscriptionData program host host.parent boundary.subscription <|>
      -- A boundary's marks are its host's `deferredPosition`'s (`Admission.Work.boundaryPosition`).
      Admission.Work.eventEnvelope Admission.Subscriptions.retryCycleAdmitted none false boundary.envelope <|>
      (if Admission.Subscriptions.compensates boundary.subscription then none
        else Admission.Flow.continues program.options boundary.outgoing)

/-- An element's own data: its envelope's mappings and its Call's, each at its site, and the outputs it writes in its
scope, which `counterTarget` checks after `activityLoop` has refused a looping element's own outputs. A looping
element's own inputs may not read its instance (`ownInputNames`). Its inputs read the enclosing context into its own
Data Inputs, its outputs read inside it and write the enclosing context, and its loop reads and writes the enclosing
context, so a Scope's own items are visible only to its output sources; the items framed are `header`'s own.
`dataOutputs` are the Data Outputs its work record carries (`ReceiveWork.dataOutputs`). -/
def envelopeData (program : Program) (header : Header) (envelope : Envelope) (dataOutputs : List ItemDecl) :
    Option String :=
  let here := typed program header dataOutputs (site program (some header.id))
  let outside := (site program header.parent).items
  let inputs := { here with
    hidden := (envelope.multiInstance.map (Admission.MultiInstance.ownInputNames program.options)).getD []
    items := { here.items with sources := outside.sources, targets := [] } }
  let outputs := { here with items := { here.items with targets := outside.targets } }
  let loop := { here with items := { here.items with sources := outside.sources, targets := outside.targets } }
  dataOutputs.findSome? Admission.Data.declaration <|> Admission.Data.envelope program.options inputs outputs loop envelope

def outputTargets (program : Program) (header : Header) (outputs : List Mapping) : Option String :=
  Admission.MultiInstance.counterTarget (Admission.MultiInstance.countersAt program (some header.id)) (targets outputs)

/-- Where an element sits for a Cancel End: directly in a Transaction with or without a Cancel boundary, or not. -/
def cancelSite (program : Program) (header : Header) : Admission.Propagation.CancelSite :=
  match header.parent.bind fun parent => (program.element? parent).bind (·.scope?) with
  | some (_, payload) =>
    if !Admission.Scopes.isTransaction payload then .outside
    else if payload.envelope.boundaries.any Admission.Subscriptions.cancels then .caught
    else .uncaught
  | none => .outside

/-- Where the element `target` a Compensation throw in `header`'s place names lies: at the throw's level, else, when the
throw sits directly in an Event Sub-Process, at that Event Sub-Process's level, which a Compensation one makes visible
(BPMN 2.0.2 Tables 10.88 and 10.89). A Sub-Process of any kind is an Activity. -/
def compensationTarget (program : Program) (header : Header) (target : ElementId) : Admission.Propagation.Reference :=
  let activity := (program.element? target).any fun element => element.activity?.isSome || element.scope?.isSome
  let lies (place : Header) : Bool := (program.siblings place).any (·.header.id == target)
  let enclosing := (header.parent.bind program.element?).bind fun parent =>
    parent.scope?.bind fun (scopeHeader, payload) => (Admission.Scopes.eventSubProcess? payload).map ((scopeHeader, ·.1))
  if lies header then { level := .visible, activity }
  else match enclosing with
    | some (scopeHeader, start) =>
      if !lies scopeHeader then { level := .elsewhere, activity }
      else if Admission.Subscriptions.compensates start then { level := .visible, activity }
      else { level := .eventSubProcessParent, activity }
    | none => { level := .elsewhere, activity }

/-- How a throw Event in `header`'s place, with `envelope`, reads its trigger's expressions, its mappings and its
Compensation reference. -/
def throwSite (program : Program) (header : Header) (envelope : EventEnvelope) : Admission.Propagation.ThrowSite :=
  let reading := subscriptionReading program (some header.id)
  { signalAddress := Admission.Subscriptions.signalAddress program.options reading false
    eventsExpression := Admission.Subscriptions.eventsExpression program.options reading
    mappings := fun list =>
      Admission.Data.mappings program.options [(typed program header [] (site program (some header.id)), list)] <|>
        Admission.Data.copies program.options.deploymentErrors list
    delegateRoot := Admission.Work.delegateRoot program
    literal := Admission.Data.literal program.options.bounds
    reference := compensationTarget program header
    envelope }

/-- What an element throws, if it is a throw Event. -/
def thrown (element : Element) : Option (Header × ThrowView) :=
  element.event?.bind fun (header, payload) => payload.throw?.map fun record => (header, throwView record)

/-- An Event Sub-Process's start and whether it interrupts its parent (`Admission.Subscriptions.startInterrupts`), `none`
for any other Scope: admission's one reading of an Event Sub-Process's interruption. -/
def eventSubProcessReading? (payload : ScopePayload) : Option (Subscription × Bool) :=
  (Admission.Scopes.eventSubProcess? payload).map fun (start, declared) =>
    (start, Admission.Subscriptions.startInterrupts start declared)

/-- Whether a Scope is an interrupting Event Sub-Process. -/
def interruptingEventSubProcess (payload : ScopePayload) : Bool :=
  (eventSubProcessReading? payload).any (·.2)

/-- Whether an element is an Event Sub-Process whose start catches a raise (`Admission.Subscriptions.catchView`), whose
begin a search hands the raise's unoffered writes (`Feature.Propagation.searchScopes`, `State.carryUnoffered`). -/
def carriesRaise (entry : Element) : Bool :=
  entry.scope?.any fun (_, payload) => (eventSubProcessReading? payload).any fun (start, _) =>
    (Admission.Subscriptions.catchView start).raised

/-- The starts of the Event Sub-Processes among `elements`, in document order. -/
def eventSubProcessStarts (elements : List Element) : List (Subscription × Bool) :=
  elements.filterMap fun element => element.scope?.bind fun (_, payload) => eventSubProcessReading? payload

/-- A process level, the root's or a called process's, holds a start Event. BPMN 2.0.2 §10.5.2 lets a process
without an End Event start implicitly but requires a start Event beside an End Event; the kernel implements no implicit
start of a process level, and pinned CIB refuses deploying any process without a start Event (`BpmnParse.java:966-968`),
so admission refuses it under every profile (CIB-LIM-0056). An instantiating Event-Based Gateway or Receive Task, which
BPMN lets start a process without one (§10.6.6, §10.3.3), is refused first as itself. -/
def processStart (elements : List Element) : Option String :=
  if elements.any (·.start?.isSome) then none else some "process.withoutStart"

/-- The Event Sub-Processes declared together at one process level, the root's or a called process's; a Scope's are
taken with the Scope (`element`). -/
def processEventSubProcesses (elements : List Element) : Option String :=
  Admission.Subscriptions.eventSubProcessDeclarations (eventSubProcessStarts elements)

/-- The process level holding the parentless element `id`: the root (`none`) or a called process's definition. -/
def processLevel (program : Program) (id : ElementId) : Admission.Subscriptions.EventScope :=
  .process ((program.processes.find? (·.children.contains id)).map (·.definition))

/-- What `Admission.Work.deferredPosition` reads of an element's site (`Admission.Work.EventSite`), each part from its
owner: of an Event, whether an Event-Based Gateway arms it (`Program.armedBy?`) and what its throw does
(`Admission.Propagation.throwReading`); of an Activity or Scope, which of its boundaries catch compensation
(`Admission.Subscriptions.compensates`); of a Scope, whether a child is an Event Sub-Process (`eventSubProcessStarts`);
the default for every other element. -/
def eventSite (program : Program) (entry : Element) : Admission.Work.EventSite :=
  let compensationBoundaries := ((entry.envelope?.map (·.boundaries)).getD []).filter
    (Admission.Subscriptions.compensates ·.subscription) |>.map (·.id)
  let eventSubProcesses := (entry.scope?.map fun (_, payload) =>
    !(eventSubProcessStarts (payload.children.filterMap program.element?)).isEmpty).getD false
  match entry.event? with
  | none => { keepsScope := program.keepsScope entry, compensationBoundaries, eventSubProcesses }
  | some (_, payload) =>
    let thrown := payload.throw?.map (Admission.Propagation.throwReading program.options {} .caught)
    { eventBasedTarget := (program.armedBy? payload).isSome
      endOnly := thrown.any (·.endOnly.isSome)
      keepsScope := program.keepsScope entry
      compensationBoundaries }

/-- What `sites` reads of each subscription an element declares, if it is of the compared kind: a boundary's, a Receive
Task's own Message, an Event Sub-Process start's, a catch Event's and a root start's trigger. -/
structure Picks (α : Type) where
  attached : Boundary → Option α
  received : Work → Option α := fun _ => none
  handled : Subscription → Option α
  caught : Subscription → Option α
  started : Subscription → Option α

/-- An element's subscriptions of one kind in CIB's event scopes, each also declared with its start mark:
- a boundary in its host, or in the host's Multi-Instance body when the host loops (`BpmnParse.java:3290-3301`,
  `getMultiInstanceScope` `:3388-3393`, declared at `:3439`, `:3455`);
- a Receive Task's own Message in the Receive Task, which its boundaries share unless it loops (`:2753-2760`);
- an Event Sub-Process start in the scope holding the Event Sub-Process (`:1112`), unmarked
  (`parseEventDefinitionForSubprocess`, `:3499-3503`), so a boundary of that Sub-Process shares it;
- an Event-Based Gateway arm in the gateway (`:1526-1527`, parsed from the gateway at `:2132`), any other catch in
  itself (`:1529-1530`), declared at `:1596`, `:3520`;
- a root start in its process, marked (Message `:1026-1032`, Signal `:1033-1037`, `:3518`), apart from that level's
  Event Sub-Process starts.
A start nested in a Scope is taken with its Event Sub-Process. -/
def sites {α : Type} (program : Program) (picks : Picks α) (element : Element) : List (Admission.Subscriptions.Site α) :=
  let id := element.header.id
  let declared (scope : Admission.Subscriptions.EventScope) (start : Bool) (trigger : α) :
      Admission.Subscriptions.Site α := { scope, start, trigger }
  let attached := ((element.envelope?).map fun envelope =>
    let scope : Admission.Subscriptions.EventScope := if envelope.multiInstance.isSome then .body id else .element id
    envelope.boundaries.filterMap fun boundary => (picks.attached boundary).map (declared scope false)).getD []
  let received := ((element.activity?).bind fun (_, payload) => picks.received payload.work).map (declared (.element id) false)
  let handled := (element.scope?).bind fun (header, payload) => (Admission.Scopes.eventSubProcess? payload).bind
    fun (start, _) => (picks.handled start).map (declared (match header.parent with
      | some parent => .element parent
      | none => processLevel program id) false)
  let caught := (element.event?).bind fun (_, payload) => payload.catch?.bind fun subscription =>
    (picks.caught subscription).map (declared (match program.armedBy? payload with
      | some gateway => .element gateway
      | none => .element id) false)
  let started := (element.start?).bind fun (header, payload) =>
    if header.parent.isNone then (payload.subscription.bind picks.started).map (declared (processLevel program id) true)
    else none
  attached ++ received.toList ++ handled.toList ++ caught.toList ++ started.toList

def messages : Picks MessageTrigger :=
  { attached := (·.subscription.trigger.message?), received := (·.receive?.map (·.message)), handled := (·.trigger.message?),
    caught := (·.trigger.message?), started := (·.trigger.message?) }

/-- Every Signal trigger of an element's subscriptions, whatever admission reads of it (`publishedReferences`,
`publishedNames`). -/
def signalTriggers : Picks SignalTrigger :=
  { attached := fun boundary => (triggerView boundary.subscription.trigger).signal
    handled := fun start => (triggerView start.trigger).signal
    caught := fun subscription => (triggerView subscription.trigger).signal
    started := fun start => (triggerView start.trigger).signal }

/-- The Message, Interface, Operation and Signal identifiers the program's subscriptions and Signal throws reference, with
repeats: what a host publishes of them beside an occurrence or start waiting on them and in a throw's broadcast. A
Message throw's references reach no runtime output, so they are not listed. A pure query: the host applies its own
bound. -/
def publishedReferences (program : Program) : List String :=
  (program.elements.flatMap fun element =>
    (sites program messages element).flatMap (fun site =>
        [site.trigger.messageRef, site.trigger.interfaceRef, site.trigger.operationRef]) ++
      (sites program signalTriggers element).map (fun site => site.trigger.signalRef.map (·.localName)) ++
      [((thrown element).bind (·.2.signal)).bind fun signal => signal.signalRef.map (·.localName)]).filterMap id

/-- The literal Message names, and what the profile publishes of each Signal beside its identifier
(`Admission.Subscriptions.publishedSignalNames`), of the program's subscriptions and Signal throws, with repeats; the host
bounds each by `nameWithinBound`. A name an expression gives is bounded where it is evaluated. A Message throw's name
reaches no runtime output, so it is not listed. -/
def publishedNames (program : Program) : List String :=
  let signalNames (trigger : SignalTrigger) :=
    Admission.Subscriptions.publishedSignalNames program.options trigger.signalRef trigger.name
  program.elements.flatMap fun element =>
    (sites program messages element).filterMap (fun site => site.trigger.name.bind ValueSource.literal?) ++
      (sites program signalTriggers element).flatMap (fun site => signalNames site.trigger) ++
      ((((thrown element).bind (·.2.signal)).map signalNames).getD [])

/-- The Signals admission reads where it admits them: a boundary's and a catch Event's (`caught`), an Event Sub-Process
start's and a root start's (`triggered`). -/
def signals (options : ProfileOptions) : Picks SignalTrigger :=
  { attached := fun boundary => (Admission.Subscriptions.caught options {} boundary.subscription).signal
    handled := fun start => (Admission.Subscriptions.triggered options {} true start.trigger).signal
    caught := fun subscription => (Admission.Subscriptions.caught options {} subscription).signal
    started := fun start => (Admission.Subscriptions.triggered options {} false start.trigger).signal }

/-- The Signal names of the whole program: of every Signal it references, then of the subscriptions of each event
scope. -/
def signalDeclarations (program : Program) : Option String :=
  let subscribed := program.elements.flatMap (sites program (signals program.options))
  let throws := program.elements.filterMap fun element => (thrown element).bind (·.2.signal)
  Admission.Subscriptions.signalDefinitionNames program.options (subscribed.map (·.trigger) ++ throws) <|>
    Admission.Subscriptions.signalNames program.options subscribed

/-- The checks an element's kind runs, after its origin's (`element`). `throws` lists the program's throws that begin
compensation handlers: its Compensation throws and Cancel Ends. -/
def kindChecks (program : Program) (throws : List Element) : Element → Option String
  | .activity header payload =>
    envelopeData program header payload.envelope ((payload.work.receive?.map (·.dataOutputs)).getD []) <|>
      Admission.Work.handlerCount payload.envelope <|> Admission.Work.jobs Admission.Subscriptions.retryCycleAdmitted payload.envelope <|>
      (payload.work.call?.bind fun work =>
        Admission.Data.mappings program.options [(site program (some header.id), copiedMappings work.inputs),
          (site program (some header.id), copiedMappings work.outputs)] <|>
          work.businessKeys.findSome? (Admission.Data.valueSource program.options (site program (some header.id)) true) <|>
          Admission.Data.copies program.options.deploymentErrors (copiedMappings (work.inputs ++ work.outputs))) <|>
      Admission.Work.activity program header payload
          (fun dates => Admission.Data.loopAt program.options.bounds { site program (some header.id) with dates }) <|>
      activityOrigin program header payload <|>
      handlerPlacement program header payload.envelope none <|>
      payload.envelope.multiInstance.bind
        (Admission.MultiInstance.activityLoop program.options (Admission.Data.loopExpression program.options.bounds)
          (Admission.Data.loopCardinality program.options.bounds)
          (Admission.Work.instanceBody payload.work) payload.envelope) <|>
      outputTargets program header (payload.envelope.outputs ++ ((payload.work.call?.map (copiedMappings ·.outputs)).getD [])) <|>
      Admission.Subscriptions.boundaries program.options (subscriptionReading program header.parent)
        { transaction := false, escalation := payload.work.isUser || payload.work.call?.isSome } payload.envelope.boundaries <|>
      Admission.Subscriptions.payloadHostLocal (payload.envelope.inputs.map (·.target)) payload.envelope.boundaries <|>
      boundaryData program header payload.envelope.boundaries <|>
      Admission.Scopes.nestedCompensation program interruptingEventSubProcess throws header payload.envelope <|>
      Admission.Flow.Order.boundaryDependency program header
  | .scope header payload =>
    envelopeData program header payload.envelope [] <|>
      Admission.Work.handlerCount payload.envelope <|> Admission.Work.jobs Admission.Subscriptions.retryCycleAdmitted payload.envelope <|>
      Admission.Scopes.scope program header payload <|>
      handlerPlacement program header payload.envelope ((Admission.Scopes.eventSubProcess? payload).map (·.1)) <|>
      processEventSubProcess header payload <|>
      -- A Sub-Process instance submits no output data item, so `submits` is false (PC-MI-10).
      payload.envelope.multiInstance.bind
        (Admission.MultiInstance.activityLoop program.options (Admission.Data.loopExpression program.options.bounds)
          (Admission.Data.loopCardinality program.options.bounds)
          (some false) payload.envelope) <|>
      outputTargets program header payload.envelope.outputs <|>
      (eventSubProcessReading? payload).bind (fun (start, interrupting) =>
        Admission.Subscriptions.carried start <|> Admission.Subscriptions.eventSubProcess start interrupting <|>
          Admission.Subscriptions.eventSubProcessStartEvent start
            ((program.children (some header.id)).filterMap fun child => child.start?.bind (·.2.subscription))) <|>
      Admission.Subscriptions.eventSubProcessDeclarations (eventSubProcessStarts (program.children (some header.id))) <|>
      Admission.Subscriptions.boundaries program.options (subscriptionReading program header.parent)
        { transaction := Admission.Scopes.isTransaction payload, escalation := true } payload.envelope.boundaries <|>
      Admission.Subscriptions.payloadHostLocal (payload.envelope.inputs.map (·.target)) payload.envelope.boundaries <|>
      boundaryData program header payload.envelope.boundaries <|>
      Admission.Scopes.nestedCompensation program interruptingEventSubProcess throws header payload.envelope <|>
      Admission.Flow.Order.boundaryDependency program header
  | .event header payload =>
    Admission.Flow.endOutflow payload <|>
      Admission.Subscriptions.definitionRefs payload.definitionRefs <|>
      (match payload.role with
        | .catch subscription =>
          Admission.Subscriptions.catchEvent program.options (subscriptionReading program (some header.id)) subscription <|>
            subscriptionData program header (some header.id) subscription
        | .throw record =>
          Admission.Propagation.throwRecord program.options (throwSite program header payload.envelope)
            (cancelSite program header) payload.placement record payload.alternativeThrows
        | .linkCatch _ => Admission.Flow.link program header payload
        | .linkThrow _ => Admission.Flow.link program header payload) <|>
      -- An intermediate or End Event's marks stand jobs at the positions `deferredPosition` admits.
      Admission.Work.eventEnvelope Admission.Subscriptions.retryCycleAdmitted none (payload.placement == .finish)
        payload.envelope <|>
      (if payload.placement == .finish || payload.linkThrow?.isSome then none
        else Admission.Flow.continues program.options payload.outgoing) <|>
      (if payload.linkCatch?.isSome then none else Admission.Flow.isEntered payload)
  | .gateway _ payload =>
    Admission.Flow.gateway program payload <|>
      -- A Gateway's marks stand jobs at the positions `deferredPosition` admits.
      Admission.Work.eventEnvelope Admission.Subscriptions.retryCycleAdmitted none false payload.envelope
  | .start header payload =>
    Admission.Work.startExtensions program.options
        { processLevel := header.parent.isNone, called := program.inCalledProcess header.id
          named := (Admission.Flow.siblingStarts program header).filterMap (·.2.initiator) }
        (Admission.Flow.initialStart program header) payload <|>
      Admission.Flow.startCombination program header <|>
      Admission.Scopes.subProcessStart program header payload <|> (payload.subscription.bind fun subscription =>
        Admission.Subscriptions.start program.options (subscriptionReading program (some header.id)) header.parent.isSome subscription <|>
          subscriptionData program header (some header.id) subscription) <|>
      -- A process-level start's Timer job is no job the kernel fails (`Population.timerStart`), so only an empty cycle is
      -- admitted, which leaves its `asyncBefore` job the profile's default (`Hooks.retryCycleOf`, R-37).
      Admission.Work.eventEnvelope
        (if header.parent.isSome then Admission.Subscriptions.retryCycleAdmitted else String.isEmpty)
        (Admission.Work.startPosition (header.parent.isNone && program.inCalledProcess header.id) payload.envelope) false
        payload.envelope <|>
      Admission.Flow.startFlows program header payload

/-- An element's own check: its origin's (`Admission.Data.origin`), which every kind shares, then whether it may be a
compensation handler (`handlerKind`), then its kind's (`kindChecks`), then its asynchronous continuations' run order (`Admission.Work.deferredContinuation`), then whether a
framed or raise-carrying occurrence of it may hold (`Admission.Flow.Concurrency.heldFrame`, `carriesRaise`). `throws`
is `kindChecks`'s. -/
def element (program : Program) (throws : List Element) (entry : Element) : Option String :=
  Admission.Data.origin program entry.header <|> handlerKind program entry <|> kindChecks program throws entry <|>
    Admission.Work.deferredContinuation program.options.branchSchedule (eventSite program entry) entry <|>
    Admission.Flow.Concurrency.heldFrame program entry (carriesRaise entry)

/-- Whether a Terminate ends a Sub-Process or a called process's level, which ends the called instance, not the caller. -/
def terminatedScope (program : Program) : Bool :=
  program.elements.any fun element =>
    (thrown element).any fun (header, reading) =>
      (header.parent.isSome || program.inCalledProcess header.id) && reading.terminates

/-- Whether the program has an interrupting Event Sub-Process. -/
def interruptedScope (program : Program) : Bool :=
  program.elements.any fun element => element.scope?.any fun (_, payload) => interruptingEventSubProcess payload

/-- Whether the program has a Multi-Instance loop, which `Admission.Profile.multiInstance` reads. -/
def loops (program : Program) : Bool :=
  program.elements.any fun element => ((element.envelope?).bind (·.multiInstance)).isSome

/-- Whether a Sub-Process an Error can leave retains compensable work: an element with a compensation handler lies in
a Sub-Process, or is itself a looping one, whose body retains its instances' records until the loop ends. Any work may
raise an Error, so every such Sub-Process counts. -/
def errorExit (program : Program) : Bool :=
  program.elements.any fun element =>
    (element.header.parent.isSome || (element.scope?.any (·.2.envelope.multiInstance.isSome))) &&
      !((element.envelope?.map (·.compensationHandlers)).getD []).isEmpty

/-- Whether a Multi-Instance Task or Call has a compensation handler. -/
def loopedHandler (program : Program) : Bool :=
  program.elements.any fun element =>
    element.activity?.any fun (_, payload) =>
      payload.envelope.multiInstance.isSome && !payload.envelope.compensationHandlers.isEmpty

/-- What `Admission.Flow`'s closure walk reads beyond the IL's footprints, each part from its owner: what an element
and a fired boundary write (`Kernel.writes`, `Kernel.catchWrites`), whether a work may raise (`Admission.Work.traits`),
whether a catch catches a raise, which Error codes it takes or whether it starts compensation (`Admission.Subscriptions`),
whether a throw raises, with which Error code, escalates or begins compensation handlers
(`Admission.Propagation.throwReading`), a loop's own names, whether it may run no instance and whether an instance's
completion may begin another (`Admission.MultiInstance`), and whether a Scope is an interrupting Event Sub-Process
(`interruptingEventSubProcess`). -/
def reading (program : Program) : Admission.Flow.Reading :=
  let thrownOf (element : Element) : Option Admission.Propagation.Thrown :=
    element.event?.bind fun (_, payload) => payload.throw?.map (Admission.Propagation.throwReading program.options {} .caught)
  let traits (element : Element) : Option Admission.Work.Traits :=
    element.activity?.map fun (_, payload) => Admission.Work.traits payload.work
  let loop (element : Element) : Option MultiInstance := element.envelope?.bind (·.multiInstance)
  -- Any raise counts, not only an Error's: `Laws.Flow.ExitCompensates` reads the same over-approximation.
  let exits (element : Element) : Bool :=
    program.options.errorExitCompensation == .compensatesContained &&
      ((traits element).any (·.raises) || (thrownOf element).any (·.raises))
  let read : Admission.Flow.Reading :=
  { writes := Kernel.writes
    locals := fun element => ((loop element).map Admission.MultiInstance.loopLocals).getD []
    fires := fun boundary => { names := catchWrites boundary.subscription }
    raises := fun element => (traits element).any (·.raises) || (thrownOf element).any (·.raises)
    catchesRaise := fun subscription => (Admission.Subscriptions.catchView subscription).raised
    compensates := fun element => (thrownOf element).any (·.compensates) || exits element
    exitCompensates := exits
    compensationStart := Admission.Subscriptions.compensates
    mayRunNone := fun element => (loop element).any Admission.MultiInstance.mayRunNone
    nextInstance := fun element => (loop element).any (Admission.MultiInstance.beginsNext program.options)
    runsAtOnce := fun element => (loop element).any Admission.MultiInstance.runsAtOnce
    interrupts := fun element => element.scope?.any fun (_, payload) => interruptingEventSubProcess payload
    errorCode := fun element =>
      (thrownOf element).bind (·.errorCode) <|> if (traits element).any (·.raises) then some none else none
    catchesError := Admission.Subscriptions.catchesError
    escalates := fun element => (thrownOf element).any (·.escalates)
    releases := Admission.Flow.Level.unblocks program }
  { read with begins := Admission.Flow.handlersBegun read program }

/-- What one closure from `begun` may reach and write, ascending out of Scopes and called processes: the walk every
closure of a run is held to by the closure law (`packages/differential/test/closure-reach.integration-test.ts`). -/
def closureReach (program : Program) (begun : List Admission.Flow.Visit) : Admission.Flow.Closure :=
  Admission.Flow.closureWalk (reading program) program { stop := Admission.Flow.awaitsStimulus, ascends := true } begun

/-- Where `closureReach`'s walk of a start input that starts the root start Event `id` begins: an unmarked start lands
where its entry does (`Admission.Flow.Concurrency.startEntered`), the root level's Conditional Event Sub-Processes
included, so an interrupting one that leaves the start unbegun too; a start whose `asyncBefore` stands its job (R-37)
lands nowhere, its run being the job's (`jobLanding`). -/
def startLanding (program : Program) (id : ElementId) : List Admission.Flow.Visit :=
  match program.rootStart? id, program.element? id with
  | some start, some element =>
    if start.envelope.asyncBefore then [] else Admission.Flow.Concurrency.startEntered program element
  | _, _ => []

/-- Where `closureReach`'s walk of a job's run on the element or boundary `id` begins: a run that begins its element
afresh (`JobPhaseView.beginsAfresh`) enters it, so a Scope's run, an Event Sub-Process's that stood its `asyncBefore`
(R-06) or a Sub-Process's, enters its interior as any entry does (`Program.enteredChildren`), and a root start's lands
where its entry does (`startEntered`); any other completes its element, whose anchor left already; a boundary's job
fires the boundary afresh, leaving by its flows. Admission's own walks cross a job's mark inline, holding every run
within the closure that stood its job, so only the closure law walks from here. -/
def jobLanding (program : Program) (id : ElementId) (beginsAfresh : Bool) : List Admission.Flow.Visit :=
  match program.element? id with
  | some element =>
    if beginsAfresh then
      if (program.standingStart? id).isSome then Admission.Flow.Concurrency.startEntered program element
      else [.enters element]
    else [.completes element]
  | none => ((program.boundary? id).map fun (_, boundary) => [Admission.Flow.Visit.fires boundary]).getD []

/-- Whether `found`, an answer of `closureReach`'s walk from `begun`, passes the walk checker
(`Admission.Flow.walkChecked`), with which KD4's corpus guard
(`packages/differential/test/walk-checker-corpus.integration-test.ts`) holds the search to the law. -/
def closureChecked (program : Program) (begun : List Admission.Flow.Visit) (found : Admission.Flow.Closure) : Bool :=
  Admission.Flow.walkChecked (reading program) program { stop := Admission.Flow.awaitsStimulus, ascends := true } begun
    found

/-- What `closureReach`'s walk costs from the entry of the program's first element, the operation count that shows how a walk
grows with nested Calls (issue #361) and with compensation handlers: the visits it took, the tasks they lead to, and whether
the walk checker accepts them. -/
def closureCost (program : Program) : Nat × Nat × Bool :=
  let begun := (program.elements.head?.map Admission.Flow.Visit.enters).toList
  let found := closureReach program begun
  let tasks := Admission.Flow.tasksLed (reading program) program { stop := Admission.Flow.awaitsStimulus, ascends := true } found
  (found.taken.length, tasks, closureChecked program begun found)

/-- What each closure an input begins may complete (`Admission.Flow.Order.completions`), `none` for one the walk checker
does not accept: the compensation order checks answer from these, and the schedule oracle holds every run's records to them
(`packages/differential/test/schedule-oracle.ts` `unforeseenRecords`). -/
def inputCompletions (program : Program) : List (Option (List ElementId)) :=
  Admission.Flow.Order.completions (reading program) program

/-- Where a run of each element stands (`Admission.Flow.standsIn`), beside whether the element is a compensation handler: every
excuse of the order check rests on this, and the schedule oracle holds each state it reaches to it
(`packages/differential/test/schedule-oracle-places.ts`). -/
def standingPlaces (program : Program) : List (ElementId × Bool × Option (List ElementId)) :=
  let reading := reading program
  program.elements.map fun element => (element.header.id, Admission.Flow.handler reading element,
    (Admission.Flow.standsIn reading program element).map (·.map (·.header.id)))

/-- Whether a looping element's instances race one another where they begin: the closure is
`Admission.Flow`'s, the loop's mode and condition `Admission.MultiInstance`'s. -/
def loopInstances (reading : Admission.Flow.Reading) (program : Program) (element : Element) : Option String :=
  (element.envelope?.bind (·.multiInstance)).bind fun loop =>
    let closure := Admission.Flow.Concurrency.instanceClosure reading program element
    Admission.MultiInstance.concurrentInstances program.options loop closure.races closure.completes

/-- Whether a flow is immediate, then its condition, evaluated in its source's enclosing scope, where a looping source's
instances are gone, then where it may sit, then whether its branch conflicts with a sibling's. -/
def flow (reading : Admission.Flow.Reading) (program : Program) (entry : Flow) : Option String :=
  let source := program.element? entry.source
  let here := { site program (source.bind (·.header.parent)) with
    instances := ((source.bind (·.envelope?)).map (Admission.MultiInstance.instanceNames program.options)).getD [] }
  Admission.Flow.immediate entry <|> Admission.Data.flowCondition program.options.evaluator here entry <|>
    Admission.Flow.conditionalOutflow program entry <|>
    Admission.Scopes.eventSubProcessFlow program entry <|> Admission.Flow.Concurrency.concurrentBranches reading program entry

/-- A process definition's deployment, version and version tag are the population's stamps, which `Population.deploy`
validates against its registry (PC-SCOPE-03); the population has one tenant, so a tenant, the root process's or a
called process's, stays refused (CIB-LIM-0033, R-N2). -/
def definitionBinding (tenant : Option String) : Option String :=
  if tenant.isSome then some "process.definition.binding" else none

/-- A process not marked executable (BPMN 2.0.2 Table 10.1 `isExecutable`) has no execution meaning; pinned
`BpmnParse:560-574` deploys none (CIB-LIM-0008) (PC-BASIC-04). The process-level check also refuses a process's
priorities (`Admission.Work.priorityRefusal`) and a job definition's overriding priority (`job.priorityOverride`), which the
kernel reads nowhere yet (S15). -/
def executable (marked : Bool) : Option String :=
  if marked then none else some "process.notExecutable"

/-- A retained extension passes only where the profile's inert table lists its expanded name and form and its element
type is outside the entry's `readOn` (AD1); every other is refused. -/
def retainedExtension (options : ProfileOptions) (extension : RetainedExtension) : Option String :=
  if options.inertExtensions.any fun inert =>
      inert.name == extension.name && inert.form == extension.form && !inert.readOn.contains extension.elementType
  then none else some "extension.retained"

/-- Whether an End Event that interrupts its flow scope (`Admission.Propagation.Thrown.interruptsFlowScope`) can cancel
`entry`: one at `entry`'s own level other than `entry`, or at the level of a Scope enclosing it, or, for an element of a
called process, one that can cancel any Call Activity, whose called instance goes with it; which process a Call starts is
not read here, so every called process counts. A level is a parent Scope, or a process level (`Program.processOf`). -/
def flowScopeInterrupted (program : Program) (entry : Element) : Bool :=
  let level (element : Element) : Option ElementId × Option String :=
    (element.header.parent, if element.header.parent.isSome then none else (program.processOf element.header).map (·.definition.key))
  let ends := program.elements.filter fun element =>
    element.event?.any fun (_, payload) => payload.throw?.any fun record =>
      (Admission.Propagation.throwReading program.options {} .caught record).interruptsFlowScope
  let reached (element : Element) : Bool :=
    (element :: Admission.Flow.ancestors program program.elements.length element.header.parent).any fun enclosing =>
      ends.any fun interrupting => interrupting.header.id != element.header.id && level interrupting == level enclosing
  reached entry || (program.processOf entry.header).isSome &&
    program.elements.any fun call => call.activity?.any (·.2.work.call?.isSome) && reached call

/-- The execution listeners of every holder, with the source's name for it and its site: each process level, then each
Sequence Flow, then each element and its boundary Events, in program order. -/
def listenerHolders (program : Program) : List (String × Admission.Listeners.Site × List ExecutionListener) :=
  let processes := (program.identity.processId, program.listeners) :: program.processes.map fun process =>
    (process.definition.key, process.listeners)
  let ofElement (entry : Element) : Admission.Listeners.Site × List ExecutionListener :=
    ({ ownErrorHandler := entry.scope?.any fun (_, payload) =>
           (eventSubProcessStarts (payload.children.filterMap program.element?)).any
             fun (start, _) => (Admission.Subscriptions.catchView start).errorCode.isSome
       compensated := entry.envelope?.any (!·.compensationHandlers.isEmpty)
       interruptedOutputs := program.options.errorPathOutputs == .mapped && entry.envelope?.any (!·.outputs.isEmpty)
       flowScopeInterrupted := flowScopeInterrupted program entry },
     entry.executionListeners)
  processes.map (fun (id, listeners) => (id, { process := true }, listeners)) ++
    program.flows.map (fun flow => (flow.id.value, ({} : Admission.Listeners.Site), flow.listeners)) ++
    program.elements.flatMap fun entry =>
      let (site, listeners) := ofElement entry
      (entry.header.id.value, site, listeners) :: ((entry.envelope?.map (·.boundaries)).getD []).map fun boundary =>
        (boundary.id.value, {}, boundary.envelope.listeners)

/-- The code of a deployment fact under `DeploymentErrors.cibDeployment`, which refuses each such form as CIB's deployment
does (CIB-LIM-0075); the standards reading refuses none, as BPMN 2.0.2 or the Camunda schema allows each. -/
def deploymentFact (errors : DeploymentErrors) (kind : DeploymentFactKind) : Option String :=
  if errors == .bpmnValidity then none
  else some (match kind with
    | .signalNameRepeated => "deployment.signal.nameRepeated"
    | .signalWithoutId => "deployment.signal.withoutId"
    | .signalWithoutName => "deployment.signal.unnamed"
    | .errorWithoutId => "deployment.error.withoutId"
    | .escalationWithoutId => "deployment.escalation.withoutId"
    | .messageNameUnparsed => "deployment.message.nameSyntax"
    | .signalNameUnparsed => "deployment.signal.nameSyntax"
    | .collaborationRepeated => "deployment.collaboration.repeated"
    | .planeWithoutElement => "deployment.diagram.planeWithoutElement"
    | .shapeWithoutElement => "deployment.diagram.shapeWithoutElement"
    | .edgeWithoutElement => "deployment.diagram.edgeWithoutElement"
    | .inputOutputRepeated => "deployment.inputOutput.repeated"
    | .eventSubProcessInputOutput => "deployment.inputOutput.eventSubProcess"
    | .formDataRepeated => "deployment.formData.repeated"
    | .validatorWithoutConfig => "deployment.formField.validatorWithoutConfig"
    | .constraintUnregistered => "deployment.formField.constraintUnregistered"
    | .labelUnparsed => "deployment.formField.labelSyntax"
    | .defaultValueUnparsed => "deployment.formField.defaultValueSyntax"
    | .datePatternRejected => "deployment.formField.datePattern"
    | .historyTimeToLiveInvalid => "deployment.historyTimeToLive")

/-- A refusal code, and the element or flow it names when that element's or flow's own check refused. -/
structure AdmissionRefusal where
  code : String
  element : Option String
  /-- The other elements a refusal of several names: the second subject of a pair (`compensation.unorderedDependency`). -/
  related : List String := []
  /-- The refused property of `element`, when the refusal is about one of its properties (`extension.retained`). -/
  property : Option QName := none
  deriving DecidableEq

/-- A check of the whole program, which names no element. -/
def unlocated (code : Option String) : List AdmissionRefusal :=
  code.toList.map ({ code := ·, element := none })

/-- Every one of `items` whose own check refuses, named by `id`, in the order of `items`. -/
def located {α : Type} (items : List α) (id : α → String) (check : α → Option String) : List AdmissionRefusal :=
  items.filterMap fun item => (check item).map ({ code := ·, element := some (id item) })

/-- The process levels, each named by its process: the root process by its identifier, then each called process by its
definition's key, with the elements directly at that level and whether the process is marked executable. -/
def processLevels (program : Program) : List (String × List Element × Bool) :=
  (program.identity.processId, program.children none, program.executable) ::
    program.processes.map fun process => (process.definition.key, process.children.filterMap program.element?, process.executable)

/-- Every process level whose own check refuses, named by its process. -/
def levelRefusals (program : Program) (check : List Element → Bool → Option String) : List AdmissionRefusal :=
  (processLevels program).filterMap fun (id, elements, marked) => (check elements marked).map ({ code := ·, element := some id })

/-- The checks of admission, in the order they run and report: references, membership, profile options, a process not
marked executable, a process's ItemAwareElement whose `isCollection` differs from its ItemDefinition's
(`Admission.Data.declaration`), a retained extension attribute outside the profile's inert table, the execution
listeners (`Admission.Listeners`), the carried DMN resources, then called-process bindings, the process levels' Event
Sub-Processes, flows and elements in program order,
the process levels' start Events (after the elements, so an instantiating gateway or Receive Task names its own
refusal), the instances of each loop, the units each element's run fans out to
(`Admission.Flow.Concurrency.fanOutConflict`), the order of one closure's compensation records
(`Admission.Flow.Order.unorderedRecords`), the Conditional starts of each process level, then the Message and the Signal
names of the whole program, the items an element names from outside their Scope (`itemNamedOutside`), and
last the deployment facts, so a form another rule refuses reports that rule's code
first. `sequence` is the one enumeration of the checks; `prerequisites` and `findings` are their only dispatch. -/
inductive Check where
  | references | membership | options | executable | declarations | retainedExtensions | listeners | decisionResources
  | calledProcesses | eventSubProcesses | flows | elements | processStarts | loopInstances | fanOut
  | compensationOrder | startConditions | messageNames | signalDeclarations | itemsNamedOutside | deploymentFacts
  deriving DecidableEq, Repr

namespace Check

/-- Every check, in the order admission runs them. -/
def sequence : List Check :=
  [.references, .membership, .options, .executable, .declarations, .retainedExtensions, .listeners, .decisionResources,
    .calledProcesses, .eventSubProcesses, .flows, .elements, .processStarts, .loopInstances, .fanOut,
    .compensationOrder, .startConditions, .messageNames, .signalDeclarations, .itemsNamedOutside, .deploymentFacts]

/-- The checks before `check` in `sequence` that later checks read: every one but the four nothing reads. -/
def before (check : Check) : List Check :=
  (sequence.takeWhile (· != check)).filter fun entry =>
    entry != .executable && entry != .retainedExtensions && entry != .listeners && entry != .decisionResources

/-- The checks whose refusal skips `check`, since it reads the guarantee they give (AD2). References gate every check
that looks an element, a flow or a scope up, since each lookup assumes they resolve; membership and the profile options
gate every check after them, which read admitted scopes and options. A process level's executable mark, the
declarations, the retained extensions and the DMN resources read only their own data, and the listeners only marks and
lists their holders carry, so they need no earlier check. No later check reads the mark, a retained extension, a
listener or a resource's admitted shape (an element reads only whether its
decision exists), so their refusals are reported beside the elements'; a later check may read a declaration's
ItemDefinition, so it keeps that prerequisite. The Message and Signal name checks and the deployment facts read only
names and facts the reader recorded, never an element's admitted shape, and the items named from outside only the names an
element's text gives, so they need only the model-wide checks before `flows`, and report beside an element's refusal. -/
def prerequisites (check : Check) : List Check :=
  match check with
  | .references | .executable | .declarations | .retainedExtensions | .listeners | .decisionResources => []
  | .membership | .options | .calledProcesses | .eventSubProcesses | .flows | .elements | .processStarts
  | .loopInstances | .fanOut | .compensationOrder | .startConditions => before check
  | .messageNames | .signalDeclarations | .itemsNamedOutside | .deploymentFacts => before .flows

end Check

/-- The refusals of one check, each naming its subject; a subject's own check reports its first code. -/
def Check.findings (program : Program) (check : Check) : List AdmissionRefusal :=
  let elementId (element : Element) : String := element.header.id.value
  match check with
  | .references => (Admission.Flow.references program).map fun (code, element) => { code, element }
  | .membership => unlocated (Admission.Scopes.membership program)
  | .options => unlocated (Admission.Profile.options
      { terminatedScope := terminatedScope program, interruptedScope := interruptedScope program
        loops := loops program, errorExit := errorExit program
        loopedHandler := loopedHandler program
        defaultRetryCycleOutside := !program.options.defaultRetryCycle.all Admission.Subscriptions.retryCycleAdmitted }
      program.options)
  | .executable => levelRefusals program (fun _ marked => AdmissionRegistry.executable marked) ++
      ((program.identity.processId, program.priorities) :: program.processes.map fun process =>
        (process.definition.key, process.priorities)).filterMap (fun (id, carried) =>
          (Admission.Work.priorityRefusal carried).map ({ code := ·, element := some id })) ++
      (program.jobPriorityOverrides.head?.map fun override =>
        { code := "job.priorityOverride", element := some override.definition.element }).toList
  | .declarations => located (program.declarations ++ program.processes.flatMap (·.declarations)) (·.id) Admission.Data.declaration
  | .retainedExtensions => program.retainedExtensions.filterMap fun extension =>
      (retainedExtension program.options extension).map
        ({ code := ·, element := some extension.element, property := some extension.name })
  | .listeners => (listenerHolders program).filterMap fun (holder, site, declared) =>
      (Admission.Listeners.siteRefusal program.options.bounds (Admission.Work.delegateRoot program) site declared).map ({ code := ·, element := some holder })
  | .decisionResources => unlocated (Admission.Work.Decision.resources program)
  | .calledProcesses => located ((program.identity.processId, program.identity.tenant) ::
      program.processes.map fun process => (process.definition.key, process.definition.tenant)) (·.1) (definitionBinding ·.2)
  | .eventSubProcesses => levelRefusals program fun elements _ => processEventSubProcesses elements
  | .flows => located program.flows (·.id.value) (flow (reading program) program)
  | .elements => located program.elements elementId (element program (program.elements.filter (reading program).compensates))
  | .processStarts => levelRefusals program fun elements _ => processStart elements
  | .loopInstances => located program.elements elementId (AdmissionRegistry.loopInstances (reading program) program)
  | .fanOut => located program.elements elementId (Admission.Flow.Concurrency.fanOutConflict (reading program) program)
  | .compensationOrder => (Admission.Flow.Order.unorderedRecords (reading program) program).toList.map
      fun (code, subject, others) => { code, element := some subject.value, related := others.map (·.value) }
  | .startConditions => levelRefusals program fun elements _ => Admission.Subscriptions.startConditions program.options elements
  | .messageNames =>
    unlocated (Admission.Subscriptions.messageNames program.options (program.elements.flatMap (sites program messages)))
  | .signalDeclarations => unlocated (AdmissionRegistry.signalDeclarations program)
  | .itemsNamedOutside => program.elements.filterMap fun element =>
      (itemNamedOutside program element).map fun name =>
        { code := "data.itemNamedOutside", element := some (elementId element),
          related := (program.itemScope? name).toList.map (·.value) }
  | .deploymentFacts => program.deploymentFacts.filterMap fun fact =>
      (deploymentFact program.options.deploymentErrors fact.kind).map ({ code := ·, element := fact.element })

/-- Every refusal admission reports (AD2), in check order and, within a check, in program order; and the checks it
skipped because a prerequisite refused, so an empty `refusals` with a non-empty `skipped` cannot occur and a host can
tell a complete report from a partial one. -/
structure AdmissionReport where
  refusals : List AdmissionRefusal
  skipped : List Check
  deriving DecidableEq

/-- The report of `checks`, given the checks that already refused. -/
def runChecks (program : Program) : List Check → List Check → AdmissionReport
  | [], _ => { refusals := [], skipped := [] }
  | check :: rest, refused =>
    if check.prerequisites.any refused.contains then
      let report := runChecks program rest refused
      { report with skipped := check :: report.skipped }
    else
      let found := check.findings program
      let report := runChecks program rest (if found.isEmpty then refused else check :: refused)
      { report with refusals := found ++ report.refusals }

/-- Every refusal of `program` and the checks skipped (AD2). -/
def admitAll (program : Program) : AdmissionReport :=
  runChecks program Check.sequence []

/-- The first refusal (`admitAll`'s head): the refusal admission reported when it stopped at the first. A flow's, an
element's or a loop's own refusal names it, so a host can point at the refused element; a deployment fact names its
source element. -/
def admitLocated (program : Program) : Option AdmissionRefusal :=
  (admitAll program).refusals.head?

/-- The code of the first refusal (`admitLocated`). -/
def admit (program : Program) : Option String :=
  (admitLocated program).map (·.code)

end Kernel.AdmissionRegistry
