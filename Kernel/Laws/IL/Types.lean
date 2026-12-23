module

public import Kernel.IL.Types
public import Kernel.Laws.IL.Sites
import Kernel.Laws.IL.Types.Work
import all Kernel.IL.Types
import all Kernel.IL.Types.Message

/-! # Laws of the IL's types: what `Kernel.IL.Types`' queries return

What an element's typed views, the program's element lookup and structure, its boundaries, flow lookup and throw views
return, for the proofs that need a query's value rather than its name. This is the one module that sees
`Kernel.IL.Types`' body (guard 5; its submodules `Work` and `Options` are their namesakes'), so an edit of that body
rebuilds only this module and the proofs above it; a query enters here when a proof first needs it. The laws of the
readings derived from these queries, paths and footprints, are `Kernel.Laws.IL`'s. Nothing executable imports this
module.
-/

public section

namespace Kernel.Laws.IL

open Kernel

/-- What each Gateway kind routes (`GatewayKind.routes`), for `Kernel.Laws.Admission.Flow`, whose admission reads it. -/
theorem routes_exclusive (candidates : List FlowId) (default : Option FlowId) :
    (GatewayKind.exclusive candidates default).routes =
      { conditional := some (candidates, default), concurrent := false, waits := false } := by
  simp only [GatewayKind.routes]

theorem routes_inclusive (candidates : List FlowId) (default : Option FlowId) :
    (GatewayKind.inclusive candidates default).routes =
      { conditional := some (candidates, default), concurrent := true, waits := false } := by
  simp only [GatewayKind.routes]

theorem routes_parallel : GatewayKind.parallel.routes = { conditional := none, concurrent := true, waits := false } := by
  simp only [GatewayKind.routes]

theorem routes_eventBased (instantiation : EventGatewayInstantiation) :
    (GatewayKind.eventBased instantiation).routes = { conditional := none, concurrent := false, waits := true } := by
  simp only [GatewayKind.routes]

/-- A Gateway carries no envelope, so no loop or Multi-Instance characteristic wraps its occurrence. -/
theorem envelope?_gateway (header : Header) (payload : GatewayPayload) :
    (Element.gateway header payload).envelope? = none := by
  simp only [Element.envelope?]

/-- An Event carries no envelope, so no Multi-Instance body numbers its occurrences apart. -/
theorem envelope?_event (header : Header) (payload : EventPayload) : (Element.event header payload).envelope? = none := by
  simp only [Element.envelope?]

/-! ## Events

Which elements are Events, for `Laws.State.EventRoles`, and how an Event's marks stand its jobs. -/

/-- An intermediate or End Event carries no envelope, stands each of its marks as a job (`Element.jobBefore`,
`Element.jobAfter`), and its scope begins it without a flow exactly where none arrives; `Laws.Step.marks_of_event`
reads it off any element whose Event view it is. -/
theorem marks_event (header : Header) (payload : EventPayload) :
    (Element.event header payload).envelope? = none ∧
      (Element.event header payload).jobBefore = payload.envelope.asyncBefore ∧
      (Element.event header payload).jobAfter = payload.envelope.asyncAfter ∧
      (Element.event header payload).beginsImplicitly = (Element.event header payload).incoming.isEmpty := by
  simp [Element.jobBefore, Element.jobAfter, Element.jobStanding, Element.bodyStanding, Element.envelope?,
    Element.event?, Element.activity?, Element.scope?, Element.beginsImplicitly, Element.start?,
    Element.isCompensationActivity, Element.gateway?]

/-- A Gateway stands its `asyncBefore` as a job exactly when it is marked so. -/
theorem jobBefore_gateway (header : Header) (payload : GatewayPayload) :
    (Element.gateway header payload).jobBefore = payload.envelope.asyncBefore := by
  simp [Element.jobBefore, Element.jobStanding, Element.bodyStanding, Element.envelope?, Element.event?,
    Element.activity?, Element.scope?, Element.gateway?]

/-- The Event `Program.element?` finds carries the identity it was asked for, which its throw raises from. -/
theorem element?_event {program : Program} {id : ElementId} {header : Header} {payload : EventPayload}
    (found : program.element? id = some (.event header payload)) : header.id = id := by
  unfold Program.element? at found
  simpa only [Element.header, beq_iff_eq] using List.find?_some found

/-- The element `Program.element?` finds carries the identity it was asked for, which a Multi-Instance body's slot
record names as its element. -/
theorem element?_header {program : Program} {id : ElementId} {element : Element}
    (found : program.element? id = some element) : element.header.id = id := by
  unfold Program.element? at found
  simpa only [beq_iff_eq] using List.find?_some found

theorem event?_event (header : Header) (payload : EventPayload) :
    (Element.event header payload).event? = some (header, payload) := by
  simp only [Element.event?]

/-- A catch Event's subscription is the one its role names, which `Laws.IL.Catches` reads. -/
theorem catch?_catch {payload : EventPayload} {subscription : Subscription} (role : payload.role = .catch subscription) :
    payload.catch? = some subscription := by
  -- Closed by `subst` and definitional unfolding, never by `simp` on `catch?`'s match: a proof term holding the
  -- matcher would match the guarded `EventRole` here, outside its owners (`scripts/kernel-dispatch.lean`).
  cases payload
  subst role
  rfl

/-- The element `id` of `program` is a throw Event that throws `thrown`. -/
def ThrowsAt (program : Program) (id : ElementId) (thrown : Throw) : Prop :=
  ((program.element? id).bind (·.event?)).bind (·.2.throw?) = some thrown

theorem ThrowsAt.event {program : Program} {id : ElementId} {thrown : Throw} (throws : ThrowsAt program id thrown) :
    ∃ element header payload, program.element? id = some element ∧ element.event? = some (header, payload) ∧
      payload.throw? = some thrown := by
  unfold ThrowsAt at throws
  obtain ⟨⟨header, payload⟩, event, throws⟩ := Option.bind_eq_some_iff.mp throws
  obtain ⟨element, found, event⟩ := Option.bind_eq_some_iff.mp event
  exact ⟨element, header, payload, found, event, throws⟩

theorem ThrowsAt.of_event {program : Program} {id : ElementId} {header : Header} {payload : EventPayload} {thrown : Throw}
    (event : (program.element? id).bind (·.event?) = some (header, payload)) (throws : payload.throw? = some thrown) :
    ThrowsAt program id thrown := by
  unfold ThrowsAt
  rw [event]
  exact throws

/-- The Call Activity `call` of `program` binds a process of `definition`, as `Feature.Work.Call.calledProcess` reads it
before the called root is entered. -/
def BindsProcess (program : Program) (call : ElementId) (definition : DefinitionRef) : Prop :=
  ∃ element header payload work bound, program.element? call = some element ∧ element.activity? = some (header, payload) ∧
    payload.work.call? = some work ∧ bound ∈ program.calledProcessFor program.options.calledElementResolution
      (program.caller element.header) work ∧ bound.definition = definition

theorem BindsProcess.of_activity {program : Program} {call : ElementId} {header : Header} {payload : ActivityPayload}
    {work : CallWork} {bound : CalledProcess} {element : Element} (found : program.element? call = some element)
    (typed : element.activity? = some (header, payload)) (works : payload.work.call? = some work)
    (among : bound ∈ program.calledProcessFor program.options.calledElementResolution (program.caller element.header) work) :
    BindsProcess program call bound.definition := by
  unfold BindsProcess
  exact ⟨element, header, payload, work, bound, found, typed, works, among, rfl⟩

/-- An element that binds a process is an Activity the program declares. -/
theorem BindsProcess.activity {program : Program} {call : ElementId} {definition : DefinitionRef}
    (binds : BindsProcess program call definition) : ((program.element? call).bind (·.activity?)).isSome = true := by
  unfold BindsProcess at binds
  obtain ⟨_, _, _, _, _, found, typed, _⟩ := binds
  rw [found, Option.bind_some, typed]; rfl

/-- A throw Event's throw, closed like `catch?_catch`. -/
theorem throw?_throw {payload : EventPayload} {thrown : Throw} (role : payload.role = .throw thrown) :
    payload.throw? = some thrown := by
  cases payload
  subst role
  rfl

theorem header_event (header : Header) (payload : EventPayload) : (Element.event header payload).header = header := by
  simp only [Element.header]

theorem header_activity (header : Header) (payload : ActivityPayload) :
    (Element.activity header payload).header = header := by
  simp only [Element.header]

theorem header_scope (header : Header) (payload : ScopePayload) : (Element.scope header payload).header = header := by
  simp only [Element.header]

theorem event?_activity (header : Header) (payload : ActivityPayload) : (Element.activity header payload).event? = none := by
  simp only [Element.event?]

theorem event?_scope (header : Header) (payload : ScopePayload) : (Element.scope header payload).event? = none := by
  simp only [Element.event?]

theorem event?_gateway (header : Header) (payload : GatewayPayload) : (Element.gateway header payload).event? = none := by
  simp only [Element.event?]

theorem event?_start (header : Header) (payload : StartPayload) : (Element.start header payload).event? = none := by
  simp only [Element.event?]

/-! ## Start Events

Which elements are start Events, for `Laws.State.Typed`, which tells an Event Sub-Process start's item from an
Activity's or an intermediate Event's by `Element.start?`. -/

theorem start?_start (header : Header) (payload : StartPayload) :
    (Element.start header payload).start? = some (header, payload) := by
  simp only [Element.start?]

theorem header_start (header : Header) (payload : StartPayload) : (Element.start header payload).header = header := by
  simp only [Element.header]

/-- A start carries no envelope. -/
theorem envelope?_start (header : Header) (payload : StartPayload) : (Element.start header payload).envelope? = none := by
  simp only [Element.envelope?]

theorem start?_activity (header : Header) (payload : ActivityPayload) : (Element.activity header payload).start? = none := by
  simp only [Element.start?]

theorem start?_event (header : Header) (payload : EventPayload) : (Element.event header payload).start? = none := by
  simp only [Element.start?]

theorem start?_scope (header : Header) (payload : ScopePayload) : (Element.scope header payload).start? = none := by
  simp only [Element.start?]

theorem start?_gateway (header : Header) (payload : GatewayPayload) : (Element.gateway header payload).start? = none := by
  simp only [Element.start?]

/-- A Scope is one, and no other element is. -/
theorem scope?_scope (header : Header) (payload : ScopePayload) :
    (Element.scope header payload).scope? = some (header, payload) := by simp only [Element.scope?]

theorem scope?_activity (header : Header) (payload : ActivityPayload) : (Element.activity header payload).scope? = none := by
  simp only [Element.scope?]

theorem scope?_event (header : Header) (payload : EventPayload) : (Element.event header payload).scope? = none := by
  simp only [Element.scope?]

theorem scope?_gateway (header : Header) (payload : GatewayPayload) : (Element.gateway header payload).scope? = none := by
  simp only [Element.scope?]

theorem scope?_start (header : Header) (payload : StartPayload) : (Element.start header payload).scope? = none := by
  simp only [Element.scope?]

/-- An Activity's envelope is its payload's. -/
theorem envelope?_activity (header : Header) (payload : ActivityPayload) :
    (Element.activity header payload).envelope? = some payload.envelope := by
  simp only [Element.envelope?]

/-- A Scope's envelope is its payload's. -/
theorem envelope?_scope (header : Header) (payload : ScopePayload) :
    (Element.scope header payload).envelope? = some payload.envelope := by
  simp only [Element.envelope?]

/-- The envelope of an element the program finds as an Activity. -/
theorem activity_envelope {program : Program} {id : ElementId} {header : Header} {payload : ActivityPayload}
    (activity : (program.element? id).bind (·.activity?) = some (header, payload)) :
    (program.element? id).bind (·.envelope?) = some payload.envelope := by
  obtain ⟨element, found, typed⟩ := Option.bind_eq_some_iff.mp activity
  rw [found]
  cases element <;> simp_all [Element.activity?, Element.envelope?]

/-- The envelope of an element the program finds as a Scope. -/
theorem scope_envelope {program : Program} {id : ElementId} {header : Header} {payload : ScopePayload}
    (inScope : (program.element? id).bind (·.scope?) = some (header, payload)) :
    (program.element? id).bind (·.envelope?) = some payload.envelope := by
  obtain ⟨element, found, typed⟩ := Option.bind_eq_some_iff.mp inScope
  rw [found]
  cases element <;> simp_all [Element.scope?, Element.envelope?]

/-- An element the program finds as a gateway has no envelope. -/
theorem gateway_envelope {program : Program} {id : ElementId} {header : Header} {payload : GatewayPayload}
    (gateway : (program.element? id).bind (·.gateway?) = some (header, payload)) :
    (program.element? id).bind (·.envelope?) = none := by
  obtain ⟨element, found, typed⟩ := Option.bind_eq_some_iff.mp gateway
  rw [found]
  cases element <;> simp_all [Element.gateway?, Element.envelope?]

/-- The start a Call begins (`Program.calledStart?`) is the first None Start Event among its called process's
top-level elements, for `Kernel.Laws.Work`, which reads where it lies. -/
theorem calledStart?_eq (program : Program) (process : CalledProcess) :
    program.calledStart? process = (program.processChildren process).findSome? fun child =>
      child.start?.bind fun (start, payload) => if payload.subscription.isNone then some start else none := by
  simp only [Program.calledStart?]

/-- A process a Call resolves to is one the program declares. -/
theorem calledProcessFor_mem {program : Program} {resolution : CalledElementResolution} {caller : CallerRef}
    {work : CallWork} {process : CalledProcess}
    (member : process ∈ program.calledProcessFor resolution caller work) : process ∈ program.processes :=
  (List.mem_filter.mp member).1

/-- A Call that picks one process picks every process of that definition. -/
theorem calledProcessFor_same {program : Program} {resolution : CalledElementResolution} {caller : CallerRef}
    {work : CallWork} {process other : CalledProcess}
    (member : process ∈ program.calledProcessFor resolution caller work) (declared : other ∈ program.processes)
    (same : other.definition = process.definition) : other ∈ program.calledProcessFor resolution caller work := by
  unfold Program.calledProcessFor at member ⊢
  exact List.mem_filter.mpr ⟨declared, same ▸ (List.mem_filter.mp member).2⟩

/-- A start Event is no Activity, so an Activity's item is never a start Event's. -/
theorem activity?_start (header : Header) (payload : StartPayload) : (Element.start header payload).activity? = none := by
  simp only [Element.activity?]

/-- An Activity is its own Activity, as `Step.dispatch` hands it to `Hooks.enterActivity`. -/
theorem activity?_activity (header : Header) (payload : ActivityPayload) :
    (Element.activity header payload).activity? = some (header, payload) := by
  simp only [Element.activity?]

/-- A gateway is its own gateway, as `Step.dispatch` hands it to `Hooks.arriveGateway`. -/
theorem gateway?_gateway (header : Header) (payload : GatewayPayload) :
    (Element.gateway header payload).gateway? = some (header, payload) := by
  simp only [Element.gateway?]

theorem gateway?_activity (header : Header) (payload : ActivityPayload) :
    (Element.activity header payload).gateway? = none := by simp only [Element.gateway?]

theorem gateway?_scope (header : Header) (payload : ScopePayload) :
    (Element.scope header payload).gateway? = none := by simp only [Element.gateway?]

theorem gateway?_event (header : Header) (payload : EventPayload) :
    (Element.event header payload).gateway? = none := by simp only [Element.gateway?]

theorem gateway?_start (header : Header) (payload : StartPayload) :
    (Element.start header payload).gateway? = none := by simp only [Element.gateway?]

/-- An element waits for an input where its work is a User, Service or Receive Task's or a script an external worker
delivers, or where it is a catching Event. -/
theorem waitsForInput_iff {element : Element} : element.waitsForInput = true ↔
    (∃ header payload, element.activity? = some (header, payload) ∧
      (payload.work.isUser = true ∨ payload.work.isService = true ∨ payload.work.receive?.isSome = true ∨
        ∃ script, payload.work.reader? = some (.inl script))) ∨
    ∃ header payload subscription, element.event? = some (header, payload) ∧ payload.catch? = some subscription := by
  unfold Element.waitsForInput
  refine Bool.or_eq_true_iff.trans (or_congr ⟨fun waits => ?_, ?_⟩ ⟨fun waits => ?_, ?_⟩)
  · obtain ⟨⟨header, payload⟩, has, waits⟩ := (Option.any_eq_true _ _).mp waits
    refine ⟨header, payload, has, ?_⟩
    rcases Bool.or_eq_true_iff.mp waits with waits | reads
    · rcases Bool.or_eq_true_iff.mp waits with waits | receives
      · exact (Bool.or_eq_true_iff.mp waits).imp id .inl
      · exact .inr (.inr (.inl receives))
    · obtain ⟨script | rule, read, left⟩ := (Option.any_eq_true _ _).mp reads
      · exact .inr (.inr (.inr ⟨script, read⟩))
      · cases left
  · rintro ⟨header, payload, has, waits⟩
    refine (Option.any_eq_true _ _).mpr ⟨_, has, ?_⟩
    rcases waits with user | service | receive | ⟨script, reads⟩
    · simp only [user, Bool.true_or]
    · simp only [service, Bool.true_or, Bool.or_true]
    · simp only [receive, Bool.true_or, Bool.or_true]
    · simp only [reads, Option.any_some, Sum.isLeft_inl, Bool.or_true]
  · obtain ⟨⟨header, payload⟩, has, listens⟩ := (Option.any_eq_true _ _).mp waits
    obtain ⟨subscription, listens⟩ := Option.isSome_iff_exists.mp listens
    exact ⟨header, payload, subscription, has, listens⟩
  · rintro ⟨header, payload, subscription, ⟨has, listens⟩⟩
    exact (Option.any_eq_true _ _).mpr ⟨_, has, by simp only [listens, Option.isSome_some]⟩

/-- A gateway's incoming flows are its payload's. -/
theorem incoming_gateway (header : Header) (payload : GatewayPayload) :
    (Element.gateway header payload).incoming = payload.incoming := by
  simp only [Element.incoming]

/-- A gateway's outgoing flows are its payload's. -/
theorem outgoing_gateway (header : Header) (payload : GatewayPayload) :
    (Element.gateway header payload).outgoing = payload.outgoing := by
  simp only [Element.outgoing]

theorem header_gateway (header : Header) (payload : GatewayPayload) :
    (Element.gateway header payload).header = header := by simp only [Element.header]

theorem outgoing_event (header : Header) (payload : EventPayload) :
    (Element.event header payload).outgoing = payload.outgoing := by simp only [Element.outgoing]

theorem activity?_scope (header : Header) (payload : ScopePayload) : (Element.scope header payload).activity? = none := by
  simp only [Element.activity?]

theorem activity?_event (header : Header) (payload : EventPayload) : (Element.event header payload).activity? = none := by
  simp only [Element.activity?]

theorem activity?_gateway (header : Header) (payload : GatewayPayload) :
    (Element.gateway header payload).activity? = none := by simp only [Element.activity?]

/-- A bound Message throw opens its binding's effect, and a throw that raises nothing opens none: what
`Kernel.Laws.Admission.Propagation.throwReading_raises` reads of `Throw.effect?`, whose body only this module sees. -/
theorem effect?_message (payload : MessageThrow) : (Throw.message payload).effect? = payload.binding := by
  simp only [Throw.effect?, throwView]

theorem effect?_none : Throw.none.effect? = none := by simp only [Throw.effect?, throwView]

theorem effect?_signal (payload : SignalThrow) : (Throw.signal payload).effect? = none := by
  simp only [Throw.effect?, throwView]

theorem effect?_compensation (payload : CompensationThrow) : (Throw.compensation payload).effect? = none := by
  simp only [Throw.effect?, throwView]

theorem effect?_terminate : Throw.terminate.effect? = none := by simp only [Throw.effect?, throwView]

theorem effect?_unlisted (form : UnlistedThrow) : (Throw.unlisted form).effect? = none := by
  simp only [Throw.effect?, throwView]

/-! ## Where a reserved identifier comes from

What a reservation's element (`State.reserve`) may be, for the records that require it of a feature's reservations
(`Kernel.Proofs.Frame.OccursAlongside`): a boundary's identifier, or a catching element's that carries no envelope, so
that no reservation `Step` begins is a throw Event's. The predicates are `Kernel.Laws.IL.Sites`'. -/

/-- The timeout listeners of an Activity whose work is a User Task are the task's. -/
theorem timeouts_user {program : Program} {element : ElementId} {header : Header} {payload : ActivityPayload} {task : UserWork}
    (activity : (program.element? element).bind (·.activity?) = some (header, payload)) (user : payload.work = .user task) :
    timeoutsOf program element = task.timeouts := by
  unfold timeoutsOf
  rw [activity]
  simp [user, user?_user]

/-- An element with a timeout listener is an Activity. -/
theorem TimesOut.activity {program : Program} {element : ElementId} (timesOut : TimesOut program element) :
    ((program.element? element).bind (·.activity?)).isSome = true := by
  unfold TimesOut timeoutsOf at timesOut
  cases found : (program.element? element).bind (·.activity?) with
  | none => simp [found] at timesOut
  | some _ => rfl

/-- Whether a program stands an element's handler job reads the element's own `Element.standsHandler` (R-07). -/
theorem standsHandler_program (program : Program) (id : ElementId) :
    program.standsHandler id = (program.element? id).any (·.standsHandler) := by
  simp only [Program.standsHandler]

/-- An element stands a handler job exactly when it is a Scope marked `asyncBefore` whose start is a Compensation one. -/
theorem standsHandler_element (element : Element) :
    element.standsHandler = element.scope?.any fun (_, payload) =>
      payload.envelope.asyncBefore && payload.kind.start?.any (·.trigger.isCompensation) := by
  simp only [Element.standsHandler]

/-- The element `Program.element?` finds is one of the program's. -/
theorem element?_mem {program : Program} {id : ElementId} {element : Element} (found : program.element? id = some element) :
    element ∈ program.elements := by
  unfold Program.element? at found
  exact List.mem_of_find?_eq_some found

/-- The element `Program.element?` finds under one identifier it finds under its own. -/
theorem element?_self {program : Program} {id : ElementId} {element : Element}
    (found : program.element? id = some element) : program.element? element.header.id = some element := by
  rw [element?_header found]
  exact found

/-- `Program.element?` finds an element under the identifier of each of the program's elements. -/
theorem element?_isSome {program : Program} {element : Element} (member : element ∈ program.elements) :
    (program.element? element.header.id).isSome := by
  unfold Program.element?
  exact List.find?_isSome.mpr ⟨element, member, by simp only [BEq.rfl]⟩

/-- `Program.element?` finds nothing under an identifier none of the program's elements carries. -/
theorem element?_none {program : Program} {id : ElementId}
    (absent : ∀ element ∈ program.elements, element.header.id ≠ id) : program.element? id = none := by
  unfold Program.element?
  exact List.find?_eq_none.mpr fun element member => by simpa only [beq_iff_eq, ne_eq] using absent element member

/-- `Program.element?` finds the one element of the program that carries an identifier. -/
theorem element?_unique {program : Program} {id : ElementId} {element : Element} (member : element ∈ program.elements)
    (named : element.header.id = id) (unique : ∀ other ∈ program.elements, other.header.id = id → other = element) :
    program.element? id = some element := by
  cases found : program.element? id with
  | none =>
    unfold Program.element? at found
    simpa only [reduceCtorEq, named, BEq.rfl, not_true_eq_false] using List.find?_eq_none.mp found element member
  | some other => rw [unique other (element?_mem found) (element?_header found)]

/-- In a program whose elements have no parent, every header lies at the top level of the called process listing its
identifier, or of the root process when none does (`Program.processOf`). -/
theorem processOf_parentless {program : Program} {header : Header}
    (parentless : ∀ element ∈ program.elements, element.header.parent = none) :
    program.processOf header = program.processes.find? (·.children.contains header.id) := by
  have top : (program.element? header.id).bind (·.header.parent) = none := by
    cases found : program.element? header.id with
    | none => rfl
    | some element => simpa only [Option.bind_some] using parentless element (element?_mem found)
  unfold Program.processOf
  cases program.elements.length with
  | zero => rfl
  | succ => simp only [Program.processOf.outermost, top]

/-! ## The process an element belongs to

`Program.processOf` climbs the parent chain from an element for as many steps as the program has elements and reads the
called process listing the identifier the climb stops at. A climb that stopped at an element naming no parent answers
what every longer climb answers, so an element and its parent belong to one process wherever the parent's chain ends
(`processOf_parent`). -/

/-- The parent chain `Program.processOf` climbs from `id` reaches an element naming no parent within `fuel` steps: what
`Kernel.Laws.Flow.ChainEnds` states of the parent an element names, read from the identifier the climb starts at.
`ChainEnds` lives in `Laws.Flow.Walk`, which this module does not import, and moving it here would make `Walk` a sixth
direct importer of this module (guard 15); `Kernel.Laws.Admission.Flow.climbs_of_chainEnds` derives this form. -/
@[expose] def Climbs (program : Program) : Nat → ElementId → Prop
  | 0, id => (program.element? id).bind (·.header.parent) = none
  | fuel + 1, id =>
    match (program.element? id).bind (·.header.parent) with
    | none => True
    | some parent => Climbs program fuel parent

private theorem processOf_outermost (program : Program) (header : Header) :
    program.processOf header = program.processes.find? (·.children.contains
      (Program.processOf.outermost program program.elements.length header.id)) := by
  unfold Program.processOf
  rfl

private theorem outermost_top {program : Program} {id : ElementId}
    (top : (program.element? id).bind (·.header.parent) = none) :
    ∀ fuel, Program.processOf.outermost program fuel id = id
  | 0 => by simp only [Program.processOf.outermost]
  | _ + 1 => by simp only [Program.processOf.outermost, top]

private theorem outermost_up {program : Program} {id parent : ElementId}
    (up : (program.element? id).bind (·.header.parent) = some parent) (fuel : Nat) :
    Program.processOf.outermost program (fuel + 1) id = Program.processOf.outermost program fuel parent := by
  simp only [Program.processOf.outermost, up]

private theorem outermost_settled {program : Program} :
    ∀ {fuel : Nat} {id : ElementId}, Climbs program fuel id →
      ∀ {more : Nat}, fuel ≤ more → Program.processOf.outermost program more id = Program.processOf.outermost program fuel id
  | 0, id, top, more, _ => by
    have top : (program.element? id).bind (·.header.parent) = none := top
    rw [outermost_top top, outermost_top top]
  | _ + 1, _, _, 0, bound => absurd bound (by omega)
  | fuel + 1, id, climbs, more + 1, bound => by
    cases up : (program.element? id).bind (·.header.parent) with
    | none => rw [outermost_top up, outermost_top up]
    | some parent =>
      have climbs : Climbs program fuel parent := by simpa only [Climbs, up] using climbs
      rw [outermost_up up, outermost_up up]
      exact outermost_settled climbs (by omega)

/-- An element naming no parent lies at the top level of the called process listing it, or of the root process when
none does. -/
theorem processOf_top {program : Program} {header : Header}
    (top : (program.element? header.id).bind (·.header.parent) = none) :
    program.processOf header = program.processes.find? (·.children.contains header.id) := by
  rw [processOf_outermost, outermost_top top]

/-- Two elements naming one parent belong to one process. -/
theorem processOf_sibling {program : Program} {first second : Header} {parent : ElementId}
    (positive : 0 < program.elements.length) (up : (program.element? first.id).bind (·.header.parent) = some parent)
    (up' : (program.element? second.id).bind (·.header.parent) = some parent) :
    program.processOf first = program.processOf second := by
  obtain ⟨less, length⟩ : ∃ less, program.elements.length = less + 1 := ⟨_, (Nat.succ_pred_eq_of_pos positive).symm⟩
  rw [processOf_outermost, processOf_outermost, length, outermost_up up, outermost_up up']

/-- An element belongs to the process of the parent it names, where the parent's chain ends within one step fewer than
the program has elements. -/
theorem processOf_parent {program : Program} {header : Header} {parent : ElementId} {scope : Element}
    (up : (program.element? header.id).bind (·.header.parent) = some parent) (found : program.element? parent = some scope)
    (climbs : Climbs program (program.elements.length - 1) parent) :
    program.processOf header = program.processOf scope.header := by
  have positive : 0 < program.elements.length := List.length_pos_of_mem (element?_mem found)
  obtain ⟨less, length⟩ : ∃ less, program.elements.length = less + 1 := ⟨_, (Nat.succ_pred_eq_of_pos positive).symm⟩
  rw [length, Nat.add_sub_cancel] at climbs
  rw [processOf_outermost, processOf_outermost, length, outermost_up up, element?_header found,
    outermost_settled climbs (Nat.le_succ less)]

/-- The called process the element or boundary `id` belongs to (`Program.processOf`): an element's by its own header, a
boundary's by its host's (`Program.boundary?`); `none` for the root process and for an identifier naming neither. -/
@[expose] def processAt (program : Program) (id : ElementId) : Option CalledProcess :=
  (((program.element? id).map (·.header)).orElse fun _ => (program.boundary? id).map (·.1.header)).bind program.processOf

theorem processAt_element {program : Program} {id : ElementId} {element : Element}
    (found : program.element? id = some element) : processAt program id = program.processOf element.header := by
  simp only [processAt, found, Option.map_some, Option.orElse_some, Option.bind_some]

theorem processAt_boundary {program : Program} {id : ElementId} {host : Element} {boundary : Boundary}
    (absent : program.element? id = none) (found : program.boundary? id = some (host, boundary)) :
    processAt program id = program.processOf host.header := by
  simp only [processAt, absent, found, Option.map_none, Option.orElse_none, Option.map_some, Option.bind_some]

/-- The authored identifier of an element `Program.element?` finds is its own origin's. -/
theorem publicId_element {program : Program} {id : ElementId} {element : Element}
    (found : program.element? id = some element) : program.publicId id = ⟨element.header.origin.sourceId⟩ := by
  simp only [Program.publicId, found]

/-- A boundary of the envelope of an element `Program.element?` finds is one of the program's. -/
theorem boundaryOf_envelope {program : Program} {id : ElementId} {envelope : Envelope} {boundary : Boundary}
    (found : (program.element? id).bind (·.envelope?) = some envelope) (member : boundary ∈ envelope.boundaries) :
    BoundaryOf program boundary.id := by
  obtain ⟨host, located, has⟩ := Option.bind_eq_some_iff.mp found
  exact ⟨host, element?_mem located, envelope, has, boundary, member, rfl⟩

/-- The boundary `Program.boundary?` finds is one of the program's, under the identifier it was asked for. -/
theorem boundary?_boundaryOf {program : Program} {id : ElementId} {host : Element} {boundary : Boundary}
    (found : program.boundary? id = some (host, boundary)) : BoundaryOf program id ∧ boundary.id = id := by
  unfold Program.boundary? at found
  obtain ⟨element, member, made⟩ := List.exists_of_findSome?_eq_some found
  obtain ⟨located, inside, same⟩ := Option.map_eq_some_iff.mp made
  obtain ⟨envelope, has, find⟩ := Option.bind_eq_some_iff.mp inside
  have named : located.id = id := by simpa only [beq_iff_eq] using List.find?_some find
  have equal : located = boundary := congrArg Prod.snd same
  exact ⟨⟨element, member, envelope, has, located, List.mem_of_find?_eq_some find, named⟩, equal ▸ named⟩

/-- What `Program.executionListeners` reads: an element's own listeners, else a boundary's, else none. -/
theorem executionListeners_eq (program : Program) (id : ElementId) : program.executionListeners id =
    match program.element? id with
    | some element => element.executionListeners
    | none => ((program.boundary? id).map (·.2.envelope.listeners)).getD [] := by
  unfold Program.executionListeners
  rfl

/-- The boundary `Program.boundary?` finds is one its host's envelope declares, under the identifier it was asked for. -/
theorem boundary?_declared {program : Program} {id : ElementId} {host : Element} {boundary : Boundary}
    (found : program.boundary? id = some (host, boundary)) :
    host ∈ program.elements ∧ ∃ envelope, host.envelope? = some envelope ∧ boundary ∈ envelope.boundaries ∧
      boundary.id = id := by
  unfold Program.boundary? at found
  obtain ⟨element, member, made⟩ := List.exists_of_findSome?_eq_some found
  obtain ⟨located, inside, same⟩ := Option.map_eq_some_iff.mp made
  obtain ⟨envelope, has, find⟩ := Option.bind_eq_some_iff.mp inside
  have named : located.id = id := by simpa only [beq_iff_eq] using List.find?_some find
  obtain ⟨hosted, equal⟩ := Prod.mk.inj same
  subst hosted equal
  exact ⟨member, envelope, has, List.mem_of_find?_eq_some find, named⟩

/-- `Program.boundary?` finds something under the identifier of every boundary an element's envelope declares. -/
theorem boundary?_isSome {program : Program} {host : Element} {envelope : Envelope} {boundary : Boundary}
    (member : host ∈ program.elements) (has : host.envelope? = some envelope) (inside : boundary ∈ envelope.boundaries) :
    (program.boundary? boundary.id).isSome := by
  unfold Program.boundary?
  rw [List.findSome?_isSome_iff]
  refine ⟨host, member, ?_⟩
  rw [has, Option.bind_some, Option.isSome_map]
  exact List.find?_isSome.mpr ⟨boundary, inside, beq_self_eq_true _⟩

/-- `Program.boundary?` resolves an identifier the first element declares as its only boundary to that element,
whatever later elements declare. -/
theorem boundary?_first {program : Program} {first : Element} {rest : List Element} {envelope : Envelope}
    {boundary : Boundary} (elements : program.elements = first :: rest) (has : first.envelope? = some envelope)
    (only : envelope.boundaries = [boundary]) : program.boundary? boundary.id = some (first, boundary) := by
  unfold Program.boundary?
  rw [elements, List.findSome?_cons, has, Option.bind_some, only]
  simp only [BEq.rfl, List.find?_cons_of_pos, Option.map_some]

/-- An element declares itself and the boundaries its envelope carries, nothing else (`Element.declares`). -/
theorem declares_eq_true {element : Element} {id : ElementId} :
    element.declares id = true ↔ element.header.id = id ∨
      ∃ envelope, element.envelope? = some envelope ∧ ∃ boundary ∈ envelope.boundaries, boundary.id = id := by
  unfold Element.declares
  simp only [Bool.or_eq_true, beq_iff_eq, Option.any_eq_true, List.any_eq_true]

/-- The flows `Program.outgoing?` finds are an element's own outgoing flows, or, where no element carries the
identity, a boundary's. -/
theorem outgoing?_some {program : Program} {id : ElementId} {flows : List FlowId}
    (found : program.outgoing? id = some flows) :
    (∃ element, program.element? id = some element ∧ flows = element.outgoing) ∨
      ∃ host boundary, program.boundary? id = some (host, boundary) ∧ flows = boundary.outgoing := by
  unfold Program.outgoing? at found
  split at found
  · rename_i element located
    exact .inl ⟨element, located, (Option.some.inj found).symm⟩
  · obtain ⟨⟨host, boundary⟩, bounded, same⟩ := Option.map_eq_some_iff.mp found
    exact .inr ⟨host, boundary, bounded, same.symm⟩

/-- A child `Program.children` lists is one of the program's elements. -/
theorem mem_children {program : Program} {parent : Option ElementId} {element : Element}
    (member : element ∈ program.children parent) : element ∈ program.elements := by
  unfold Program.children at member
  exact (List.mem_filter.mp member).1

/-- A root start is a start Event the root declares. -/
theorem rootStart?_child {program : Program} {id : ElementId} {payload : StartPayload}
    (rooted : program.rootStart? id = some payload) :
    ∃ child ∈ program.children none, ∃ header carried, child.start? = some (header, carried) ∧ header.id = id := by
  unfold Program.rootStart? at rooted
  obtain ⟨child, member, marked⟩ := List.exists_of_findSome?_eq_some rooted
  obtain ⟨⟨header, carried⟩, typed, marked⟩ := Option.bind_eq_some_iff.mp marked
  dsimp only at marked
  split at marked
  · exact ⟨child, member, header, carried, typed, eq_of_beq ‹_›⟩
  · cases marked

/-- An element a called process lists lies in one. -/
theorem inCalledProcess_of {program : Program} {process : CalledProcess} {id : ElementId} (listed : process ∈ program.processes)
    (belongs : id ∈ process.children) : program.inCalledProcess id = true :=
  List.any_eq_true.mpr ⟨process, listed, List.contains_iff_mem.mpr belongs⟩

/-- Only a Conditional trigger reads as one (`Trigger.condition?`). -/
theorem condition?_some {trigger : Trigger} {condition : ConditionTrigger} (found : trigger.condition? = some condition) :
    trigger = .condition condition := by
  unfold Trigger.condition? triggerView at found
  cases trigger <;> cases found
  rfl

/-- A start that stands its `asyncBefore` as a job is a start Event the root declares. -/
theorem standingStart?_child {program : Program} {id : ElementId} {payload : StartPayload}
    (stands : program.standingStart? id = some payload) :
    ∃ child ∈ program.children none, ∃ header carried, child.start? = some (header, carried) ∧ header.id = id := by
  unfold Program.standingStart? at stands
  exact rootStart?_child (Option.filter_eq_some_iff.mp stands).1

/-- What an element of the program declares, read under its identifier as `Feature.Flow.openJob` reads a child, holds
that identifier. -/
theorem element?_declares {program : Program} {element : Element} (member : element ∈ program.elements) :
    (program.element? element.header.id).any (·.declares element.header.id) = true := by
  obtain ⟨found, located⟩ := Option.isSome_iff_exists.mp (element?_isSome member)
  rw [located]
  simp [Element.declares, element?_header located]

/-- An element of the program whose header names a parent is one of that parent's children. -/
theorem children_mem {program : Program} {parent : ElementId} {element : Element} (member : element ∈ program.elements)
    (named : element.header.parent = some parent) : element ∈ program.children (some parent) := by
  unfold Program.children
  exact List.mem_filter.mpr ⟨member, by simp only [named, BEq.rfl, Option.isNone_some, Bool.false_and, Bool.not_false,
      Bool.and_self]⟩

/-- A Scope's start that stands its `asyncBefore` as a job is a start Event among its children, named by its start
view's header, as `standingStart?_child` gives a root start; `Laws.Step.standingScopeStart?_declared` reads it as the
child's own. -/
theorem standingScopeStart?_child {program : Program} {scope start : ElementId}
    (stands : program.standingScopeStart? scope = some start) :
    ∃ child ∈ program.children (some scope), ∃ header payload, child.start? = some (header, payload) ∧ header.id = start := by
  unfold Program.standingScopeStart? at stands
  obtain ⟨child, member, marked⟩ := List.exists_of_findSome?_eq_some stands
  obtain ⟨⟨header, carried⟩, typed, marked⟩ := Option.bind_eq_some_iff.mp marked
  dsimp only at marked
  split at marked
  · cases marked
    exact ⟨child, member, header, carried, typed, rfl⟩
  · cases marked

/-- A child `Program.children` lists names the parent it was listed under. -/
theorem children_parent {program : Program} {parent : Option ElementId} {element : Element}
    (member : element ∈ program.children parent) : element.header.parent = parent := by
  unfold Program.children at member
  have named := (Bool.and_eq_true _ _).mp (List.mem_filter.mp member).2
  simpa only [beq_iff_eq] using named.1

/-- A process-level element of a called process (`Program.processChildren`) is one of the program's elements. -/
theorem mem_processChildren {program : Program} {process : CalledProcess} {element : Element}
    (member : element ∈ program.processChildren process) : element ∈ program.elements := by
  unfold Program.processChildren at member
  obtain ⟨_, _, found⟩ := List.mem_filterMap.mp member
  exact element?_mem found

/-- A child of the root process level names no parent and no called process lists it. -/
theorem children_none {program : Program} {element : Element} (member : element ∈ program.children none) :
    element.header.parent = none ∧ program.processes.find? (·.children.contains element.header.id) = none := by
  unfold Program.children at member
  have named := (Bool.and_eq_true _ _).mp (List.mem_filter.mp member).2
  refine ⟨by simpa only [beq_iff_eq] using named.1, List.find?_eq_none.mpr fun process listed lists => ?_⟩
  simp only [Option.isNone_none, Bool.true_and, Bool.not_eq_true', Program.inCalledProcess, List.any_eq_false] at named
  exact named.2 process listed lists

/-- A process-level element of a called process is the element one of its listed identifiers finds. -/
theorem mem_processChildren_found {program : Program} {process : CalledProcess} {element : Element}
    (member : element ∈ program.processChildren process) : ∃ child ∈ process.children, program.element? child = some element := by
  unfold Program.processChildren at member
  exact List.mem_filterMap.mp member

/-- The level of a header (`Program.siblings`) is the called process listing a parentless header's identifier, else
its parent's children. -/
theorem mem_siblings_cases {program : Program} {header : Header} {element : Element}
    (member : element ∈ program.siblings header) :
    (header.parent = none ∧ ∃ process, program.processes.find? (·.children.contains header.id) = some process ∧
      element ∈ program.processChildren process) ∨
    ((header.parent = none → program.processes.find? (·.children.contains header.id) = none) ∧
      element ∈ program.children header.parent) := by
  unfold Program.siblings at member
  split at member
  · rename_i named found
    exact .inl ⟨named, _, found, member⟩
  · rename_i other
    exact .inr ⟨fun named => by
      cases found : program.processes.find? (·.children.contains header.id) with
      | none => rfl
      | some process => exact absurd found (other process named), member⟩

/-- The level of a child of a Scope is that Scope's children. -/
theorem siblings_child {program : Program} {parent : ElementId} {element : Element}
    (member : element ∈ program.children (some parent)) : program.siblings element.header = program.children (some parent) := by
  have named := children_parent member
  unfold Program.siblings
  split
  · rename_i none _
    rw [named] at none
    cases none
  · rw [named]

/-- An element its identifier finds is on its own level. -/
theorem siblings_self {program : Program} {element : Element} (found : program.element? element.header.id = some element) :
    element ∈ program.siblings element.header := by
  unfold Program.siblings
  split
  · rename_i process _ listing
    refine List.mem_filterMap.mpr ⟨element.header.id, ?_, found⟩
    simpa only [List.contains_iff_mem] using List.find?_some listing
  · rename_i parentless
    unfold Program.children
    refine List.mem_filter.mpr ⟨element?_mem found, ?_⟩
    simp only [BEq.rfl, Bool.true_and, Bool.not_eq_true', Bool.and_eq_false_imp, Option.isNone_iff_eq_none]
    intro named
    refine Bool.eq_false_iff.mpr fun called => ?_
    obtain ⟨process, listed, holds⟩ := List.any_eq_true.mp called
    cases listing : program.processes.find? (·.children.contains element.header.id) with
    | none => exact List.find?_eq_none.mp listing process listed holds
    | some other => exact parentless other named listing

/-- `Program.source?` is the source of the flow `Program.flow?` finds. -/
theorem source?_flow? (program : Program) (flow : FlowId) :
    program.source? flow = (program.flow? flow).map (·.source) := by
  unfold Program.source? Program.flow?
  rfl

/-- The flow `Program.flow?` finds is one the program declares. -/
theorem flow?_mem {program : Program} {id : FlowId} {flow : Flow} (found : program.flow? id = some flow) :
    flow ∈ program.flows := by
  unfold Program.flow? at found
  exact List.mem_of_find?_eq_some found

/-- A flow's target is its declaration's. -/
theorem target?_flow? (program : Program) (flow : FlowId) :
    program.target? flow = (program.flow? flow).map (·.target) := by
  unfold Program.target? Program.flow?
  rfl

/-- An element on a level (`Program.siblings`) is one of the program's elements. -/
theorem mem_siblings {program : Program} {header : Header} {element : Element}
    (member : element ∈ program.siblings header) : element ∈ program.elements := by
  unfold Program.siblings at member
  split at member
  · exact mem_processChildren member
  · exact mem_children member

/-- An Event Sub-Process kind's start subscription is the one it carries, and no other kind carries one. -/
theorem start?_eventSubProcess (start : Subscription) (interrupting : Bool) :
    (ScopeKind.eventSubProcess start interrupting).start? = some start := by
  simp only [ScopeKind.start?]

theorem start?_embedded : ScopeKind.embedded.start? = none := by simp only [ScopeKind.start?]

theorem start?_transaction (record : TransactionScope) : (ScopeKind.transaction record).start? = none := by
  simp only [ScopeKind.start?]

/-! ## Flow lookup -/

/-- A flow the program does not declare has no target. -/
theorem target?_undeclared {program : Program} {flow : FlowId}
    (undeclared : ¬(program.flows.map (·.id)).contains flow = true) : program.target? flow = none := by
  unfold Program.target?
  have missing : program.flows.find? (·.id == flow) = none :=
    List.find?_eq_none.mpr fun found mem same => undeclared (by simpa only [List.contains_eq_mem, List.mem_map,
        decide_eq_true_eq] using ⟨found, mem, by simpa only [beq_iff_eq] using same⟩)
  simp only [missing, Option.map_none]

/-- A flow's target, looked up by its identifier, is that of a flow the program declares. -/
theorem target?_mem {program : Program} {flow : FlowId} {target : ElementId} (ends : program.target? flow = some target) :
    ∃ declared ∈ program.flows, declared.target = target := by
  unfold Program.target? at ends
  obtain ⟨declared, found, named⟩ := Option.map_eq_some_iff.mp ends
  exact ⟨declared, List.mem_of_find?_eq_some found, named⟩

/-- A flow's source and target, looked up by its identifier, are those of one flow the program declares. -/
theorem source?_target? {program : Program} {flow : FlowId} {source target : ElementId}
    (leaves : program.source? flow = some source) (ends : program.target? flow = some target) :
    ∃ declared ∈ program.flows, declared.source = source ∧ declared.target = target := by
  unfold Program.source? at leaves
  unfold Program.target? at ends
  cases found : program.flows.find? (·.id == flow) with
  | none => simp only [found, Option.map_none, reduceCtorEq] at leaves
  | some declared =>
    simp only [found, Option.map_some, Option.some.injEq] at leaves ends
    exact ⟨declared, List.mem_of_find?_eq_some found, leaves, ends⟩

/-! ## Public identifiers -/

/-- **An identifier is among those its public identifier may name** (`Program.publicNamed`): an element's or boundary's
author wrote it, and any other identifier names itself, so a reference by the public identifier reaches it
(`Hooks.Ctx.refOccurrences`). -/
theorem mem_publicNamed_publicId (program : Program) (id : ElementId) : id ∈ program.publicNamed (program.publicId id) := by
  unfold Program.publicNamed Program.publicId
  rw [List.mem_eraseDups]
  cases found : program.element? id with
  | some element =>
    refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨element, element?_mem found, List.mem_append_left _ ?_⟩)
    simp [element?_header found]
  | none =>
    cases located : program.boundary? id with
    | none => exact List.mem_cons_self ..
    | some pair =>
      obtain ⟨host, boundary⟩ := pair
      obtain ⟨member, envelope, declared⟩ := boundary?_declared located
      obtain ⟨has, inside, named⟩ := declared
      refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨host, member, List.mem_append_right _ ?_⟩)
      simp only [Option.map_some, has, Option.getD_some, List.mem_map, List.mem_filter]
      exact ⟨boundary, ⟨inside, beq_self_eq_true _⟩, named⟩

/-- What `List.eraseDups` keeps is a sublist of its list, so a list it keeps whole is its own result. -/
theorem eraseDups_sublist {α : Type} [BEq α] (l : List α) : l.eraseDups.Sublist l := by
  suffices bounded : ∀ n (l : List α), l.length ≤ n → l.eraseDups.Sublist l from bounded _ l (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro l short
    cases l with
    | nil => simp
    | cons => simp at short
  | succ n ih =>
    intro l short
    cases l with
    | nil => simp
    | cons a rest =>
      rw [List.eraseDups_cons]
      exact ((ih _ (Nat.le_trans (List.length_filter_le _ _) (by simpa using short))).trans List.filter_sublist).cons_cons a

/-- `List.eraseDups` leaves no duplicate. -/
theorem eraseDups_nodup {α : Type} [BEq α] [LawfulBEq α] (l : List α) : l.eraseDups.Nodup := by
  suffices bounded : ∀ n (l : List α), l.length ≤ n → l.eraseDups.Nodup from bounded _ l (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro l short
    cases l with
    | nil => simp
    | cons => simp at short
  | succ n ih =>
    intro l short
    cases l with
    | nil => simp
    | cons a rest =>
      rw [List.eraseDups_cons, List.nodup_cons]
      refine ⟨fun inside => ?_, ih _ (Nat.le_trans (List.length_filter_le _ _) (by simpa using short))⟩
      have kept := (List.mem_filter.mp (List.mem_eraseDups.mp inside)).2
      simp at kept

/-- The identifiers a public identifier may name are distinct (`Program.publicNamed`). -/
theorem publicNamed_nodup (program : Program) (id : ElementId) : (program.publicNamed id).Nodup := by
  unfold Program.publicNamed
  exact eraseDups_nodup _

/-! ## Staged instances (R-01)

Which looping elements stand each instance's `asyncBefore` as a job of its own (`Element.instanceStanding`), against
an effect host, whose effect's wait stands for that job (CIB-EXT-0001), and which elements stage their instances
(`Program.stagesInstances`). -/

/-- A looping Activity's instances stand their own jobs exactly where its work does (`Work.standsAsJob`). -/
theorem instanceStanding_activity (header : Header) (payload : ActivityPayload) :
    (Element.activity header payload).instanceStanding =
      (payload.envelope.multiInstance.isSome && payload.work.standsAsJob) := by
  cases works : payload.work.standsAsJob <;>
    simp [Element.instanceStanding, Element.bodyStanding, Element.effectHost, Element.activity?, Element.scope?, works]

/-- A looping Sub-Process's instances stand their own jobs unless it is an Event Sub-Process. -/
theorem instanceStanding_scope (header : Header) (payload : ScopePayload) :
    (Element.scope header payload).instanceStanding =
      (payload.kind.start?.isNone && payload.envelope.multiInstance.isSome) := by
  simp [Element.instanceStanding, Element.bodyStanding, Element.effectHost, Element.activity?, Element.scope?]

/-- No element both stands its instances' jobs and hosts an effect whose wait stands for them (CIB-EXT-0001). -/
theorem instanceStanding_effectHost (element : Element) : (element.instanceStanding && element.effectHost) = false := by
  cases host : element.effectHost <;> simp [Element.instanceStanding, host]

/-- Every looping Activity and every looping Sub-Process other than an Event Sub-Process (`Element.bodyStanding`)
either stands its instances' jobs or hosts an effect whose wait stands for them. -/
theorem instanceStanding_or_effectHost {element : Element} (body : element.bodyStanding = true) :
    element.instanceStanding = true ∨ element.effectHost = true := by
  cases host : element.effectHost <;> simp [Element.instanceStanding, body, host]

/-- An effect host stands no instance's job of its own. -/
theorem instanceStanding_of_effectHost {element : Element} (host : element.effectHost = true) :
    element.instanceStanding = false := by
  simp [Element.instanceStanding, host]

/-- An element that stages its instances is found, stands its instances' jobs and loops under `asyncBefore`. -/
theorem stagesInstances_some {program : Program} {id : ElementId} (staged : program.stagesInstances id = true) :
    ∃ element, program.element? id = some element ∧ element.instanceStanding = true ∧
      ((element.envelope?.bind (·.multiInstance)).any (·.asyncBefore)) = true := by
  unfold Program.stagesInstances at staged
  cases found : program.element? id with
  | none => simp [found] at staged
  | some element => simp only [found, Option.any_some, Bool.and_eq_true] at staged; exact ⟨element, rfl, staged⟩

/-- An element that stages its instances loops under `asyncBefore`, in the terms its loop's readers use. -/
theorem looping_of_stagesInstances {program : Program} {id : ElementId} (staged : program.stagesInstances id = true) :
    (((program.element? id).bind (·.envelope?)).bind (·.multiInstance)).any (·.asyncBefore) = true := by
  obtain ⟨element, found, -, looping⟩ := stagesInstances_some staged
  simpa [found] using looping

/-- Whether an element stages its instances, read off its loop: under its loop's `asyncBefore` exactly where its
instances stand their own jobs. -/
theorem stagesInstances_of_loop {program : Program} {id : ElementId} {element : Element} {loop : MultiInstance}
    (found : program.element? id = some element) (looped : (element.envelope?.bind (·.multiInstance)) = some loop) :
    program.stagesInstances id = (element.instanceStanding && loop.asyncBefore) := by
  simp [Program.stagesInstances, found, looped]

/-! ## What a Timer, Message and Signal trigger shows -/

theorem triggerView_timer (payload : TimerTrigger) : triggerView (.timer payload) = { timer := some payload } := by
  simp only [triggerView]

theorem triggerView_message (payload : MessageTrigger) : triggerView (.message payload) = { message := some payload } := by
  simp only [triggerView]

theorem triggerView_signal (payload : SignalTrigger) : triggerView (.signal payload) = { signal := some payload } := by
  simp only [triggerView]

/-- A schedule of any family is read from the value it carries. -/
theorem schedule_value : (∀ value, (TimerSchedule.duration value).value = value) ∧ (∀ value, (TimerSchedule.date value).value = value) ∧
    ∀ value dialect, (TimerSchedule.cycle value dialect).value = value := by
  simp only [TimerSchedule.value, implies_true, and_self]

/-- A Signal throw is seen whole. -/
theorem broadcast_signal (record : SignalThrow) : (throwView (.signal record)).broadcast = some record := by
  simp only [throwView]

end Kernel.Laws.IL
