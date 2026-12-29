module

public import Kernel.Hooks
public import Kernel.IL.Timer

/-! # Host interface

The adapter sees the kernel only through these projections ([architecture](../docs/kernel/ARCHITECTURE-SPEC.md#host-interface)):
what a program needs from its host, what a definition offers before any instance runs, and the open waits and
occurrence facts of a state. Matches no guarded type; every wait is read through `OpenKind.view`.
-/

public section

namespace Kernel.Host

/-- What a program needs from its host. `maxConcurrentWaits` is `none` when the shape bounds nothing, which is every
program that can hold a wait: tokens can multiply through implicit splits and loops, and no finer bound is selected.
Every declared subscription counts as one that can, a Signal or Conditional one included, which no flag names.
`requests` is whether a step can ask the host something it answers inside the transaction (`HostRequest`), so a host
without a request loop refuses the program: every execution listener asks, whatever implements it
(`Feature.Listeners.runAt`). A script expression is the other asker; admission refuses it at every site, and the change
that admits one sets this flag for it. `timers` is whether the host may have to wake an instance at a time: for a Timer,
for the job of an asynchronous continuation, which it fires when due, and for a failed effect's next run, which a retry
cycle moves to a later time. A User Task's timeout listener and a Signal thrown with `camunda:async` would open such
waits too; admission refuses both (`work.user.timeoutListener`, `throw.signal.asynchronous`), and the change that admits
one sets this flag for it. -/
structure Requirements where
  timers : Bool
  messages : Bool
  effects : Bool
  userTasks : Bool
  calls : Bool
  requests : Bool
  maxConcurrentWaits : Option Nat

/-- Every subscription a program declares, with the element that declares it: catch Events, boundaries, starts and
Event Sub-Process starts (declared by the Event Sub-Process). -/
def subscriptions (program : Program) : List (ElementId × Subscription) :=
  program.elements.flatMap fun element =>
    let boundaries := (element.envelope?.map (·.boundaries)).getD [] |>.map fun boundary =>
      (boundary.id, boundary.subscription)
    let catching := ((element.event?.bind fun (_, event) => event.catch?)).toList
    let starting := ((element.start?.bind (·.2.subscription))).toList
    let eventStart := ((element.scope?.bind fun (_, scope) => scope.kind.start?)).toList
    boundaries ++ (catching ++ starting ++ eventStart).map (element.header.id, ·)

def activityWork (program : Program) : List Work :=
  program.elements.filterMap fun element => element.activity?.map (·.2.work)

/-- Every throw a program's throw Events declare. -/
def throws (program : Program) : List Throw :=
  program.elements.filterMap fun element => element.event?.bind (·.2.throw?)

/-- Every Message a program waits for: its subscriptions' and its Receive Tasks'. -/
def awaitedMessages (program : Program) : List MessageTrigger :=
  (subscriptions program).filterMap (·.2.trigger.message?) ++
    (activityWork program).filterMap fun work => work.receive?.map (·.message)

/-- Every Signal a program's subscriptions wait for and its Signal throws send. -/
def namedSignals (program : Program) : List SignalTrigger :=
  (subscriptions program).filterMap (fun entry => (triggerView entry.2.trigger).signal) ++
    (throws program).filterMap fun thrown => (throwView thrown).signal

/-- The Message, Interface, Operation and Signal identifiers the program's subscriptions and Signal throws reference, with
repeats: what a host publishes of them beside an occurrence or start waiting on them and in a throw's broadcast. A
Message throw's references reach no runtime output, so they are not listed. A pure query: the host applies its own
bound. -/
def publishedReferences (program : Program) : List String :=
  ((awaitedMessages program).flatMap (fun message => [message.messageRef, message.interfaceRef, message.operationRef]) ++
    (namedSignals program).map (fun signal => signal.signalRef.map (·.localName))).filterMap id

/-- What a host publishes of a Signal beside its identifier, which `publishedNameCharacters` bounds: under
`SignalNames.identifier` its reference's namespace, part of the qualified address; under `addresses` its literal name, the
address CIB keys by and persists (`ACT_RU_EVENT_SUBSCR.EVENT_NAME_`). A name an expression gives is bounded where it is
evaluated. -/
def publishedSignalName? (options : ProfileOptions) (signal : SignalTrigger) : Option String :=
  match options.signalNames with
  | .identifier => signal.signalRef.bind (·.«namespace»)
  | .addresses => signal.name.bind ValueSource.literal?

/-- The literal Message names, and what the profile publishes of each Signal beside its identifier
(`publishedSignalName?`), of the program's subscriptions and Signal throws, with repeats; the host bounds each by
`nameWithinBound`. A name an expression gives is bounded where it is evaluated. A Message throw's name reaches no runtime
output, so it is not listed. -/
def publishedNames (program : Program) : List String :=
  (awaitedMessages program).filterMap (fun message => message.name.bind ValueSource.literal?) ++
    (namedSignals program).filterMap (publishedSignalName? program.options)

/-- Whether the program declares an execution listener anywhere: on its root or a called process, an element, a boundary
Event or a Sequence Flow. -/
def declaresListeners (program : Program) : Bool :=
  !program.listeners.isEmpty || program.processes.any (!·.listeners.isEmpty) || program.flows.any (!·.listeners.isEmpty) ||
    program.elements.any fun element => !element.executionListeners.isEmpty ||
      ((element.envelope?.map (·.boundaries)).getD []).any (!·.envelope.listeners.isEmpty)

/-- The jobs of asynchronous continuations `element` stands itself, its boundaries' apart, as the state names them
(`JobDefinitionRef`): its `asyncBefore` job, its `asyncAfter` job, then its instances' `asyncBefore` job where it stages
them (`Program.stagesInstances`), a start Event's `asyncBefore`, an Event Sub-Process's, and its instances' `asyncAfter`
job. The one list of these positions, which the job definitions and the host's requirements read. Beside each stands
whether a job can open there, as the run decides it: an arrival's only where a flow arrives (`Step.arrive`), a leave's only
where the leave asks the mark (`Element.asksAsyncAfter`), so neither of a compensation handler's own marks (CIB-LIM-0042),
whose definitions are published all the same; every other position's always. -/
def continuationJobs (program : Program) (element : Element) : List (JobDefinitionRef × Bool) :=
  let job (kind : JobDefinitionKind) (inner : Bool := false) : JobDefinitionRef := { element := element.header.id, kind, inner }
  (if element.jobBefore then [(job .asyncBefore, !element.incoming.isEmpty)] else []) ++
    (if element.jobAfter then [(job .asyncAfter, element.asksAsyncAfter)] else []) ++
    (if program.stagesInstances element.header.id then [(job .asyncBefore true, true)] else []) ++
    (if program.startStands element.header.id then [(job .asyncBefore, true)] else []) ++
    -- A Compensation Event Sub-Process's `asyncBefore` job (R-07, `Element.standsHandler`).
    (if element.standsHandler || element.standsParent then [(job .asyncBefore, true)] else []) ++
    (if element.envelope?.any (·.multiInstance.any (·.asyncAfter)) then [(job .asyncAfter true, true)] else [])

/-- Whether an asynchronous continuation of `element` or of one of its boundaries can stand as a job. -/
def standsJob (program : Program) (element : Element) : Bool :=
  (continuationJobs program element).any (·.2) ||
    ((element.envelope?.map (·.boundaries)).getD []).any (·.envelope.asyncAfter)

/-- Whether a retry cycle may move the next run of an effect that `element` opens to a later time, as `Hooks.retryCycleOf`
reads the cycle: a looping Activity's effects are its instances', whose marks and cycle are the loop's, any other
Activity's its own, each under an asynchronous mark only, and a bound Message throw's under none; an absent or empty text
reads the profile's `defaultRetryCycle`, which delays nothing when it is absent or empty too. Admission lets no other text
through that states no cycle (`Admission.Subscriptions.retryCycleAdmitted`). Only a profile that keeps a failed effect as an
incident runs one again. -/
def delaysRetry (program : Program) (element : Element) : Bool :=
  let cycled (texts : List ValueSource) : Bool :=
    !(texts.head?.all (·.literal? == some "")) || program.options.defaultRetryCycle.any (!·.isEmpty)
  program.options.technicalFailure == .incident &&
    ((element.effectHost && element.envelope?.any fun envelope =>
        match envelope.multiInstance with
        | some loop => (loop.asyncBefore || loop.asyncAfter) && cycled loop.retryCycles
        | none => (envelope.asyncBefore || envelope.asyncAfter) && cycled envelope.retryCycles) ||
      element.event?.any fun (_, payload) => (payload.throw?.bind (·.effect?)).isSome && cycled payload.envelope.retryCycles)

def hostRequirements (program : Program) : Requirements :=
  let triggers := (subscriptions program).map (·.2.trigger)
  let work := activityWork program
  let timers := triggers.any (·.timer?.isSome) || program.elements.any fun element =>
    standsJob program element || delaysRetry program element
  let messages := triggers.any (·.message?.isSome) || work.any (·.receive?.isSome)
  -- A bound Message throw opens an effect item as a Service Task does (`Feature.Propagation.throwMessage`).
  let effects := work.any (·.isService) || (throws program).any (·.effect?.isSome)
  let userTasks := work.any (·.isUser)
  let calls := work.any (·.call?.isSome)
  -- A Script's evaluation is an effect wait too, which the host serves itself (`Element.effectHost`).
  let waits := !triggers.isEmpty || timers || messages || effects || userTasks || calls || program.elements.any (·.effectHost)
  { timers, messages, effects, userTasks, calls, requests := declaresListeners program
    maxConcurrentWaits := if waits then none else some 0 }

/-- A start the host can offer, by how it fires: a Message start on its channel with its literal Message name, a Signal
or a Conditional start, a Timer start with its resolved schedule (`Kernel.Timer.resolve`), or a none start, which sets
none of these. The engine API's start list (`{startEventId, trigger, schedule}`) renders it. -/
structure StartCapability where
  startEventId : ElementId
  channel : Option MessageChannel := none
  messageName : Option String := none
  signal : Bool := false
  condition : Bool := false
  schedule : Option Timer.Resolved := none

/-- A correlated Message subscription as its host routes to it: the public identifier of the element that declares it
and its criteria, each a correlation key and the expression bound to its value, which the kernel evaluates in the
waiting instance when a delivery is matched (`Hooks.correlates`), never the host. -/
structure CorrelatedCatch where
  element : ElementId
  criteria : List CorrelationCriterion

/-- The correlated subscriptions on one Message channel. -/
structure CorrelatedChannel where
  channel : MessageChannel
  catches : List CorrelatedCatch

/-- `relations` are the profile's register entries, as provenance a host can show. -/
structure Capabilities where
  starts : List StartCapability
  correlatedChannels : List CorrelatedChannel
  jobDefinitions : List JobDefinitionKey
  relations : List String

/-- The job definitions of the root process as the state names them (`JobDefinitionRef`), in document order and per
element its `asyncBefore` job, its `asyncAfter`
job, then its instances' `asyncBefore` job where it stages them (`Program.stagesInstances`) and their `asyncAfter` job
(R-04), CIB's at the inner activity, parsed after the body's (`BpmnParse.java:2412-2426`), then each Timer it declares, then per boundary its `asyncAfter` job and its Timer, under the boundary, as CIB parses
a boundary's continuation before its definition (`BpmnParse.java:3281`): every position where the kernel stands a job
(`Element.jobBefore`, `Element.jobAfter`, a start Event's, the root's, a Sub-Process's or an Event Sub-Process's
(`Program.startStands`), as CIB declares a job for every activity's mark and deploys a definition per declaration
(`BpmnParse.java:953`, `:1942-1947`, `BpmnDeployer.java:174-178`), a boundary's `asyncAfter`, R-36) and every Timer,
whose due time is its job's.
Whether a consumer compares CIB's parse-phase order across elements is open (R-36's D13). Which positions stand jobs is
the profile's compiled decision, so a host never re-derives it from the BPMN; a called process's definitions belong to
its own deployed definition. An Event Sub-Process's Timer start is published once, under its start Event, which CIB's
job definition names (`BpmnParse.java:3483`, `JobDefinitionEntity.java:75`); the copy of its subscription the Event
Sub-Process holds (`ScopeKind.eventSubProcess`) names no job definition of its own. -/
def jobDefinitionRefs (program : Program) : List JobDefinitionRef :=
  (program.elements.filter fun element => (program.processOf element.header).isNone).flatMap fun element =>
    let job (id : ElementId) (kind : JobDefinitionKind) : JobDefinitionRef := { element := id, kind, inner := false }
    let timed (subscription : Subscription) : Bool := subscription.trigger.timer?.isSome
    let own := (element.event?.bind fun (_, event) => event.catch?).toList ++ (element.start?.bind (·.2.subscription)).toList
    (continuationJobs program element).map (·.1) ++
      ((own.filter timed).map fun _ => job element.header.id .timer) ++
      (((element.envelope?.map (·.boundaries)).getD []).flatMap fun boundary =>
        (if boundary.envelope.asyncAfter then [job boundary.id .asyncAfter] else []) ++
          if timed boundary.subscription then [job boundary.id .timer] else [])

/-- The published key of the job definition `definition` names (R-31): its element's public identifier, and as subject
the element, for an instance definition or a plain element, or a looping element's Multi-Instance body, CIB's
`<id>#multiInstanceBody` (`BpmnParse.java:2412-2426`), whose marks the body stands (`Element.bodyStanding`). The one
derivation of a key, which publication reads and by which a host names the definition a suspension addresses. -/
def jobDefinitionKey (program : Program) (definition : JobDefinitionRef) : JobDefinitionKey :=
  { element := (program.publicId definition.element).value, kind := definition.kind
    subject := if !definition.inner && (program.element? definition.element).any (·.bodyStanding) then .multiInstanceBody
      else .element }

/-- The job definitions of the root process as their keys (`jobDefinitionRefs`, `jobDefinitionKey`). -/
def jobDefinitions (program : Program) : List JobDefinitionKey :=
  (jobDefinitionRefs program).map (jobDefinitionKey program)

/-- `catches` grouped by channel, each channel once, in the order of its first catch. -/
def byChannel (catches : List (MessageChannel × CorrelatedCatch)) : List CorrelatedChannel :=
  catches.foldl (fun grouped (channel, entry) =>
    if grouped.any (·.channel == channel) then
      grouped.map fun group =>
        if group.channel == channel then { group with catches := group.catches ++ [entry] } else group
    else grouped ++ [{ channel, catches := [entry] }]) []

/-- A Timer start whose schedule does not resolve offers nothing: admission refuses it (`timer.*`), so an admitted
program's every Timer start is offered. -/
def definitionCapabilities (program : Program) : Capabilities :=
  let starts := (program.children none).filterMap (·.start?) |>.filterMap fun (header, payload) =>
    let trigger := payload.subscription.map (triggerView ·.trigger)
    let message := trigger.bind (·.message)
    let offered (schedule : Option Timer.Resolved) : StartCapability :=
      { startEventId := header.id, channel := message.map (·.channel)
        messageName := message.bind (·.name.bind ValueSource.literal?)
        signal := (trigger.bind (·.signal)).isSome, condition := (trigger.bind (·.condition)).isSome, schedule }
    match trigger.bind (·.timer) with
    | none => some (offered none)
    | some timer => (Timer.resolve timer.schedule).toOption.map (offered ∘ some)
  let correlated := (subscriptions program).filterMap fun (element, subscription) =>
    subscription.trigger.message?.bind fun trigger =>
      if trigger.correlation.isEmpty then none
      else some (trigger.channel, { element := program.publicId element, criteria := trigger.correlation })
  { starts, correlatedChannels := byChannel correlated, jobDefinitions := jobDefinitions program
    relations := program.options.relations }

/-- Each root start Event's public identifier with its own, in document order: a population receiver names a start by
its public identifier, the start input it is started with by its own. -/
def rootStarts (program : Program) : List (String × ElementId) :=
  ((program.children none).filterMap (·.start?)).map fun (header, _) => ((program.publicId header.id).value, header.id)

/-- Whether an instance of `program` refuses a Signal that carries variables: a broadcast with variables that reaches
one is `rejected broadcast-variables-not-admitted` before any receiver (`Kernel.Population.broadcast`). -/
def refusesSignalVariables (program : Program) : Bool :=
  program.options.signalPayload == SignalPayload.none

/-- One open wait: its public occurrence identity, the called definition it runs in (`none` in the root instance, whose
definition is the program's) and its view. -/
structure OpenWait where
  id : OccurrenceRef
  definition : Option DefinitionRef
  view : WaitView

/-- The address a population command reaches an open wait by: a Message wait's channel and literal name (`none` when
the name is no literal), or a Signal wait's address. The population ingress registers each one
([population ingress](../docs/kernel/ARCHITECTURE-SPEC.md#population-ingress)). -/
structure WaitAddress where
  occurrence : OccurrenceRef
  message : Option (MessageChannel × Option String) := none
  signal : Option SignalAddress := none

def addressesOf (waits : List OpenWait) : List WaitAddress :=
  waits.filterMap fun wait =>
    match wait.view.channel, wait.view.signal with
    | some channel, _ => some { occurrence := wait.id, message := some (channel, wait.view.name) }
    | none, some signal => some { occurrence := wait.id, signal := some signal.address }
    | none, none => none

/-- `broadcasts` are the Signals the input threw to the population (`State.intents`), which the host publishes once the
input commits (PC-SIGNAL-01); `addresses` are the open waits' addresses (`addressesOf`). -/
structure View where
  status : InstanceStatus
  failure : Option InstanceFailure
  openWaits : List OpenWait
  addresses : List WaitAddress
  journal : List Transition
  broadcasts : List BroadcastIntent := []

def publicRef (program : Program) (ref : OccurrenceRef) : OccurrenceRef :=
  { ref with element := program.publicId ref.element }

def publicKey (program : Program) (key : OccurrenceKey) : OccurrenceKey :=
  { key with element := program.publicId key.element }

def publicName (program : Program) (name : OccurrenceName) : OccurrenceName :=
  { name with element := program.publicId name.element }

/-- Whether publication carries a journal fact of the occurrence `key`: its element publishes occurrences
(`Program.publishesOccurrences`, the observation contract's Link exception) and its role is published
(`ActivationRole.published`: a job's anchor stands for no activity instance, as CIB's job has none, DECISIONS-J item 7).
The one decision of every filter of the published journal. -/
def publicFact (program : Program) (key : OccurrenceKey) : Bool :=
  program.publishesOccurrences key.element && key.role.published

/-- A flow's identifier as its author wrote it, read against `element`, an element of its process. A copy of another
deployment's process renames its flows as its elements, `<id>@<deploymentId>` (`Admission.Data.origin`; `carriedId` in
`packages/bpmn-source/src/kernel-reader/assembly.ts`), so the suffix the element's identifier carries past its authored
one is dropped. Flows of two copies cannot collide: admission refuses a repeated flow identifier anywhere in the
program (`il.reference`, `Admission.Flow.references`), so only their published, authored identifiers coincide, as their
elements' do. -/
def publicFlow (program : Program) (element : ElementId) (flow : FlowId) : FlowId :=
  match program.element? element with
  | none => flow
  | some found =>
    let id := found.header.id.value.toList
    let source := found.header.origin.sourceId.toList
    let suffix := id.drop source.length
    let chars := flow.value.toList
    if source.isPrefixOf id && !suffix.isEmpty && suffix.isSuffixOf chars then
      ⟨String.ofList (chars.take (chars.length - suffix.length))⟩
    else flow

/-- What caused a transition of `element`, with the flow a token arrived on as its author wrote it (`publicFlow`): that flow
ends at `element`. -/
def publicCause (program : Program) (element : Option ElementId) : Cause → Cause
  | .arrive flow => .arrive ((element.map fun target => publicFlow program target flow).getD flow)
  | .input tag => .input tag
  | .signal name => .signal name
  | .idle scope => .idle scope

/-- `transition` as a host publishes it: without its variable writes, its opened items and its decisions, which
`publishedWrites`, `publishedOpened` and `publishedDecisions` give apart. -/
def publicTransition (program : Program) (transition : Transition) : Transition :=
  { transition with
    cause := publicCause program transition.element transition.cause
    element := transition.element.map program.publicId
    started := transition.started.map fun fact =>
      { fact with occurrence := publicKey program fact.occurrence, parent := fact.parent.map (publicKey program) }
    ended := transition.ended.map fun (key, terminal) => (publicKey program key, terminal)
    ready := transition.ready.map (publicKey program)
    activated := (transition.activated.filter (publicFact program)).map (publicKey program)
    instances := transition.instances.map fun fact => { fact with caller := fact.caller.map (publicKey program) }
    writes := []
    dropped := transition.dropped.map (·.map (publicKey program))
    opened := []
    decisions := [] }

/-- The variable writes of the last input in run order, by public element identifiers. Apart from `View`, since a host
reads a view after every input and publishes no write yet: five values at the value bound written in one input, or a
start at its own bound, would outgrow the publication batch's 64 KiB (`packages/temporal-host/src/capacity.ts`), so
publishing them needs paging or stored values (R-33 in the conformance risk register). -/
def publishedWrites (program : Program) (state : State) : List WriteFact :=
  (state.journal.flatMap (·.writes)).map (·.map (publicKey program) id id)

def publicFailure (program : Program) (failure : InstanceFailure) : InstanceFailure :=
  { failure with
    occurrence := publicName program failure.occurrence
    related := failure.related.map fun (role, name) => (role, publicName program name) }

/-- An open User Task's inputs are its occurrence's input-mapped locals as they stand now, which a variable command can
rewrite or remove while it waits (CIB projects `RuntimeService#getVariablesLocal`); an effect's arguments stay the
snapshot taken when it opened. -/
def currentInputs (state : State) (item : OpenItem) (view : WaitView) : WaitView :=
  match view.userTask with
  | none => view
  | some task =>
    let own := state.ownVariables (state.ownScope item.id.occurrence item.scope)
    { view with userTask := some { task with inputs := task.inputs.flatMap fun (name, _) => own.filter (·.1 == name) } }

/-- The called definition of each process instance by its root scope occurrence (`FeatureSlots.instances`). -/
def definitionsByRoot (state : State) : TreeMap ScopeOccurrenceId (Option DefinitionRef) compare :=
  state.slots.instances.map fun _ data => data.definition

/-- A job wait's view with its phase's flow as its author wrote it (`publicFlow`), as `publicRef` publishes its element. -/
def publicJob (program : Program) (element : ElementId) (view : WaitView) : WaitView :=
  { view with job := view.job.map fun job => { job with phase := job.phase.mapFlows (publicFlow program element) } }

/-- The published identity of the open item `item`. -/
def waitRef (program : Program) (state : State) (item : OpenItem) : OccurrenceRef :=
  publicRef program { processInstanceId := (state.instanceOf item.scope).text, element := item.element
                      activation := ((state.occurrence? item.id.occurrence).map (·.activation.number)).getD 0
                      role := ((state.occurrence? item.id.occurrence).map (·.role)).getD .element }

/-- The item the Data Output `output` of `element` is copied to when one Data Association alone copies it; `none` where
none does or several do, since no one value is then the output's. An admitted association with one source copies it
unchanged: a transformation is refused (`mapping.expression`) and an assignment is no part of the IL. -/
def outputItem? (program : Program) (element : ElementId) (output : String) : Option String :=
  let outputs := (((program.element? element).bind (·.envelope?)).map (·.outputs)).getD []
  match outputs.filter (·.sources.contains output) with
  | [association] => some association.target
  | _ => none

/-- The variable or item that completing the open User Task `element` with `name` replaces, `none` where that is no
single one. -/
def replacedBy? (program : Program) (element : ElementId) (name : String) : Option String :=
  match program.options.submission with
  | .installsVariables => some name
  | .outputSet => outputItem? program element name

/-- What the open User Task `task` shows under each of `names` that has a value, in the order of `names`: what a
completion submitting that name replaces (`Work.completeUserTask`). Under CIB-EXT-0005 that is the variable nearest to
the task (`State.visible` from its own scope occurrence); under BPMN's OutputSet the item the Data Output of the name is
copied to (`outputItem?`), whose binding `State.visible` shows from the occurrence of its declaring Scope alone, where
the write lands too. `none` where no such task is open. -/
def taskValues (program : Program) (state : State) (task : OccurrenceRef) (names : List String) :
    Option (List (String × Value)) :=
  ((itemList state.openItems).find? fun item =>
      item.kind.view.userTask.isSome && waitRef program state item == task).map fun item =>
    let seen := state.visible program (state.ownScope item.id.occurrence item.scope)
    names.filterMap fun name =>
      (replacedBy? program item.element name).bind fun held => (seen.find? (·.1 == held)).map fun binding => (name, binding.2)

def openWait (program : Program) (state : State) (definitions : TreeMap ScopeOccurrenceId (Option DefinitionRef) compare)
    (item : OpenItem) : OpenWait :=
  { id := waitRef program state item
    definition := (definitions.get? (state.instanceRoot item.scope)).join
    view := publicJob program item.element (currentInputs state item item.kind.view) }

/-- The open items the last input added, in run order, each with its occurrence and its view as it opened, the ones it
also closed and a job's anchor included, whose role publication otherwise leaves out (`publicFact`). Apart from `View` as
`publishedWrites`, and for its reason: each would add its wait's detail, inputs included, to the publication batch. -/
def publishedOpened (program : Program) (state : State) : List (OccurrenceKey × WaitView) :=
  (state.journal.flatMap (·.opened)).map fun fact =>
    (publicKey program fact.occurrence, publicJob program fact.occurrence.element fact.kind.view)

/-- The decisions the last input evaluated, in run order, by public element identifiers. Apart from `View` as
`publishedWrites`, and for its reason: each would add its inputs and outputs to the publication batch. -/
def publishedDecisions (program : Program) (state : State) : List DecisionFact :=
  (state.journal.flatMap (·.decisions)).map (·.map (publicKey program))

/-- The journal as published: no fact of an occurrence publication does not carry (`publicFact`), and no transition
acting on an element that publishes no occurrences once nothing is left in it. -/
def publicJournal (program : Program) (journal : List Transition) : List Transition :=
  journal.filterMap fun transition =>
    let started := transition.started.filter (publicFact program ·.occurrence)
    let ended := transition.ended.filter (publicFact program ·.1)
    let ready := transition.ready.filter (publicFact program)
    if transition.element.all program.publishesOccurrences || !started.isEmpty || !ended.isEmpty || !ready.isEmpty then
      some (publicTransition program { transition with started, ended, ready })
    else none

def hostView (program : Program) (state : State) : View :=
  -- A committed state holds committed positions only, which every unit order orders alike.
  let definitions := definitionsByRoot state
  let openWaits := (itemsInOrder (Issue.notAfter UnitKey.breadth.val) state.openItems).map (openWait program state definitions)
  { status := state.status, failure := state.failure.map (publicFailure program), openWaits
    addresses := addressesOf openWaits
    journal := publicJournal program state.journal
    broadcasts := state.intents.map fun intent => { intent with origin := publicName program intent.origin } }

end Kernel.Host
