module

public import Kernel.Step.Begin
public import Kernel.Laws.Step.Ran
public import Kernel.Laws.Step.Jobs
public import Kernel.Laws.Step.Stale
import all Kernel.Step.Begin

/-! # Laws of the begin pipeline

What a committed stage of R-69's begin pipeline (`Kernel.Step.Begin`) ran: an entry, then, unless it held, the opening
of the begun occurrence's subscriptions (`Hooks.armBegun`) and its behaviour. `Kernel.Laws.Step` reads a begin through
these. Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.Step

open Kernel
open Kernel.Step

/-- What a committed `offerBegun` ran: `Hooks.written` on the writes no stage offered, then the marker. -/
theorem offerBegun_ok {hooks : Hooks} {ctx : Ctx} {state after : State} (ran : offerBegun hooks ctx state = .ok after) :
    ∃ offered, hooks.written ctx (state.writes.drop state.draft.offered) state = .ok offered ∧
      after = { offered with draft := { offered.draft with offered := state.writes.length } } := by
  unfold offerBegun at ran
  obtain ⟨offered, offering, ran⟩ := bind_ok ran
  exact ⟨offered, offering, (Except.ok.inj ran).symm⟩

/-- What a committed `afterEntry` ran: the behaviour on the entered state, with nothing to open, or the offer of the
writes made so far, the opening and then, unless a firing of the opening interrupts the occurrence, the behaviour on the
opened state. -/
theorem afterEntry_ok {hooks : Hooks} {ctx : Ctx} {occurrence : Occurrence} {boundaries : Bool}
    {opened : Option ScopeOccurrenceId} {behave : State → Outcome} {state after : State}
    (ran : afterEntry hooks ctx occurrence boundaries opened behave state = .ok after) :
    behave state = .ok after ∨ ∃ offered armed interrupted, offerBegun hooks ctx state = .ok offered ∧
      hooks.armBegun ctx occurrence boundaries opened offered = .ok (armed, interrupted) ∧
        (after = armed ∨ behave armed = .ok after) := by
  unfold afterEntry at ran
  split at ran
  · exact .inl ran
  · obtain ⟨offered, offering, ran⟩ := bind_ok ran
    obtain ⟨⟨armed, interrupted⟩, arming, ran⟩ := bind_ok ran
    dsimp only at ran
    split at ran
    · exact .inr ⟨offered, armed, interrupted, offering, arming, .inl (Except.ok.inj ran).symm⟩
    · exact .inr ⟨offered, armed, interrupted, offering, arming, .inr ran⟩

/-- With nothing to open, `afterEntry` is its behaviour. -/
theorem afterEntry_idle (hooks : Hooks) (ctx : Ctx) (occurrence : Occurrence) (behave : State → Outcome) (state : State) :
    afterEntry hooks ctx occurrence false none behave state = behave state := by
  unfold afterEntry; rfl

/-- A start Event that starts its instance (`startsInstance`) begins in a scope occurrence the state finds. -/
theorem startsInstance_found {state : State} {scope : ScopeOccurrenceId} (starts : startsInstance state scope = true) :
    ∃ entry, state.scopeOf? scope = some entry := by
  unfold startsInstance at starts
  cases found : state.scopeOf? scope with
  | none => rw [found] at starts; cases starts
  | some entry => exact ⟨entry, rfl⟩

theorem beginStart_eq (hooks : Hooks) (ctx : Ctx) (header : Header) (payload : StartPayload) (trigger : StartTrigger)
    (occurrence : Occurrence) (state : State) :
    beginStart hooks ctx header payload trigger occurrence state =
      afterEntry hooks ctx occurrence false (if startsInstance state occurrence.scope then some occurrence.scope else none)
        (hooks.arriveStart ctx header payload trigger occurrence) state := by
  unfold beginStart; rfl

/-- What a committed `beginActivity` ran: the entry, and unless it held, `afterEntry` with the behaviour. -/
theorem beginActivity_ok {hooks : Hooks} {ctx : Ctx} {header : Header} {payload : ActivityPayload}
    {occurrence : Occurrence} {state after : State}
    (ran : beginActivity hooks ctx header payload occurrence state = .ok after) :
    ∃ entered result, hooks.enterActivity ctx header payload occurrence state = .ok (entered, result) ∧
      ((result = none ∧ after = entered) ∨ ∃ inputs, result = some inputs ∧
        afterEntry hooks ctx occurrence (opensBoundaries payload.envelope) none
          (hooks.behaveActivity ctx header payload occurrence inputs state) entered = .ok after) := by
  unfold beginActivity at ran
  obtain ⟨⟨entered, result⟩, entry, ran⟩ := bind_ok ran
  refine ⟨entered, result, entry, ?_⟩
  rcases result with _ | inputs
  · cases ran; exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨inputs, rfl, ran⟩

/-- What a committed `beginScope` ran: the entry, and unless it held, the start values and `afterEntry` with the
behaviour. -/
theorem beginScope_ok {hooks : Hooks} {ctx : Ctx} {header : Header} {payload : ScopePayload}
    {occurrence : Occurrence} {entry : ScopeEntry} {writes : List (String × Value)} {state after : State}
    (ran : beginScope hooks ctx header payload occurrence entry writes state = .ok after) :
    ∃ entered result, hooks.enterSubProcess ctx header payload occurrence entry state = .ok (entered, result) ∧
      ((result = none ∧ after = entered) ∨ ∃ scope written, result = some scope ∧
        writeStart hooks ctx occurrence.id writes entered = .ok written ∧
        afterEntry hooks ctx occurrence (opensBoundaries payload.envelope) (some scope)
          (hooks.behaveSubProcess ctx header payload entry scope) written = .ok after) := by
  unfold beginScope at ran
  obtain ⟨⟨entered, result⟩, entry_, ran⟩ := bind_ok ran
  refine ⟨entered, result, entry_, ?_⟩
  rcases result with _ | scope
  · cases ran; exact .inl ⟨rfl, rfl⟩
  · obtain ⟨written, write, ran⟩ := bind_ok ran
    exact .inr ⟨scope, written, rfl, write, ran⟩

/-- What a committed `beginBody` ran: the entry, and unless it held the body, `afterEntry` with the body's behaviour in
the scope occurrence the entry entered. -/
theorem beginBody_ok {hooks : Hooks} {ctx : Ctx} {header : Header} {envelope : Envelope} {loop : MultiInstance}
    {occurrence : Occurrence} {state after : State}
    (ran : beginBody hooks ctx header envelope loop occurrence state = .ok after) :
    ∃ entered result, hooks.enterBody ctx header envelope loop occurrence state = .ok (entered, result) ∧
      ((result = none ∧ after = entered) ∨ ∃ scope, result = some scope ∧
        afterEntry hooks ctx occurrence (!envelope.boundaries.isEmpty) none
          (hooks.behaveBody ctx header envelope loop occurrence scope) entered = .ok after) := by
  unfold beginBody at ran
  obtain ⟨⟨entered, result⟩, entry, ran⟩ := bind_ok ran
  refine ⟨entered, result, entry, ?_⟩
  rcases result with _ | scope
  · cases ran; exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨scope, rfl, ran⟩

/-- A committed begin issued the occurrence `State.beginOccurrence` makes, numbered under `Step.roleOf`, and ran its
begin pipeline (`dispatch`), which writes its start's values. -/
theorem begin_ok {hooks : Hooks} {ctx : Ctx} {request : BeginRequest} {state next : State}
    (ran : begin hooks ctx request state = .ok next) :
    ∃ sourceType begun occurrence, ctx.program.sourceType? request.element = some sourceType ∧
      state.beginOccurrence request (roleOf ctx.program request) sourceType = (begun, occurrence) ∧
      dispatch hooks ctx occurrence { inner := request.inner } request.trigger request.writes begun = .ok next := by
  unfold begin at ran
  split at ran
  · rename_i sourceType known
    obtain ⟨_, _, ran⟩ := bind_ok ran
    dsimp only at ran
    exact ⟨sourceType, _, _, known, by simp, deferred_ok ran⟩
  · simp at ran

/-- A begin writes no start values, or writes them outward from the scope occurrence its occurrence owns. -/
theorem writeStart_ok {hooks : Hooks} {ctx : Ctx} {occurrence : OccurrenceId} {writes : List (String × Value)} {state after : State}
    (ran : writeStart hooks ctx occurrence writes state = .ok after) : (writes = [] ∧ after = state) ∨ writes ≠ [] ∧
      ∃ scope, state.localScope? occurrence = some scope ∧ hooks.writeOutputs ctx scope writes .outward state = .ok after := by
  unfold writeStart at ran
  split at ran
  · exact .inl ⟨List.isEmpty_iff.mp ‹_›, (Except.ok.inj ran).symm⟩
  · split at ran
    · exact .inr ⟨fun empty => by simp_all, _, ‹_›, ran⟩
    · simp at ran

/-- An Event's occurrence numbers under its element's counter: an Event has no envelope, so no Multi-Instance body. -/
theorem roleOf_event {program : Program} {request : BeginRequest}
    (event : ((program.element? request.element).bind (·.event?)).isSome = true) : roleOf program request = .element := by
  unfold roleOf
  cases found : program.element? request.element with
  | none => simp [found] at event
  | some element => cases element <;> split <;> simp_all [Laws.IL.envelope?_event, Laws.IL.event?_activity,
      Laws.IL.event?_scope, Laws.IL.event?_gateway, Laws.IL.event?_start]

/-- A begin never numbers on a job counter. -/
theorem roleOf_notJob {program : Program} {request : BeginRequest} : roleOf program request ≠ .job := by
  unfold roleOf
  dsimp only
  split
  · simp
  · split <;> simp

/-- A body numbers apart exactly for an element with a Multi-Instance envelope begun as no instance. -/
theorem roleOf_body {program : Program} {request : BeginRequest} : roleOf program request = .multiInstanceBody ↔
    (((program.element? request.element).bind (·.envelope?)).bind (·.multiInstance)).isSome = true ∧
      ∀ body, request.continuation ≠ .multiInstance body := by
  unfold roleOf
  dsimp only
  generalize (((program.element? request.element).bind (·.envelope?)).bind (·.multiInstance)).isSome = loops
  cases request.continuation <;> cases loops <;> simp

/-- An occurrence of a Gateway goes to its begin (`beginGateway`): a Gateway has no envelope, so no loop wraps it, and
its begin carries no start values. -/
theorem dispatch_gateway {hooks : Hooks} {ctx : Ctx} {occurrence : Occurrence} {entry : ScopeEntry}
    {trigger : StartTrigger} {state : State} {header : Header} {payload : GatewayPayload}
    (element : ctx.program.element? occurrence.element = some (.gateway header payload)) :
    dispatch hooks ctx occurrence entry trigger [] state = beginGateway hooks ctx header payload occurrence state := by
  simp [dispatch, element, bodyLoop?, Laws.IL.envelope?_gateway]

/-- What a committed `beginGateway` ran: the Gateway's arrival, then `afterEntry` over its arms when it asked. -/
theorem beginGateway_ok {hooks : Hooks} {ctx : Ctx} {header : Header} {payload : GatewayPayload}
    {occurrence : Occurrence} {state after : State}
    (ran : beginGateway hooks ctx header payload occurrence state = .ok after) :
    ∃ arrived arms, hooks.arriveGateway ctx header payload occurrence state = .ok (arrived, arms) ∧
      afterEntry hooks ctx occurrence arms none .ok arrived = .ok after := by
  unfold beginGateway at ran
  obtain ⟨⟨arrived, arms⟩, arriving, ran⟩ := bind_ok ran
  exact ⟨arrived, arms, arriving, ran⟩

/-- A committed begin began in a scope occurrence that stands (`Step.requireScope`). -/
theorem begin_scope {hooks : Hooks} {ctx : Ctx} {request : BeginRequest} {state next : State}
    (ran : begin hooks ctx request state = .ok next) : ScopeStands state request.scope := by
  unfold begin at ran
  split at ran
  · obtain ⟨_, required, _⟩ := bind_ok ran
    exact requireScope_stands required
  · simp at ran

/-- A committed dispatch ran a start Event's hook or a Multi-Instance body's begin, writing no start values, or the hook
or begin of its element (`Arrives`), which is no start Event and declares no Multi-Instance envelope if the occurrence is
numbered as a body. -/
theorem dispatch_unstarted {hooks : Hooks} {ctx : Ctx} {occurrence : Occurrence} {entry : ScopeEntry}
    {trigger : StartTrigger} {writes : List (String × Value)} {state after : State}
    (ran : dispatch hooks ctx occurrence entry trigger writes state = .ok after) :
    (∃ header payload, beginStart hooks ctx header payload trigger occurrence state = .ok after) ∨
      BodyArrives hooks ctx occurrence state after ∨
      ((ctx.program.element? occurrence.element).bind (·.start?) = none ∧ (occurrence.role = .multiInstanceBody →
        ((ctx.program.element? occurrence.element).bind (·.envelope?)).bind (·.multiInstance) = none) ∧
        Arrives hooks ctx occurrence entry writes state after) := by
  unfold dispatch at ran
  dsimp only at ran
  have unwritten : ∀ {arrived : Outcome}, (if writes.isEmpty then arrived
      else .error (.semanticFailure .invariant "start-writes-without-scope")) = .ok after → arrived = .ok after :=
    fun ran => by split at ran; exact ran; cases ran
  cases known : ctx.program.element? occurrence.element with
  | none => simp [known] at ran
  | some element =>
    simp only [known] at ran
    cases loop : bodyLoop? element occurrence with
    | some pair =>
      simp only [loop] at ran; unfold bodyLoop? at loop; split at loop
      · obtain ⟨_, found, picked⟩ := Option.bind_eq_some_iff.mp loop
        obtain ⟨_, carried, rfl⟩ := Option.map_eq_some_iff.mp picked
        have named := Laws.IL.element?_header known
        exact .inr (.inl ⟨_, _, _, beq_iff_eq.mp ‹_›, named, by simp [named, known, found, carried], unwritten ran⟩)
      · cases loop
    | none =>
      simp only [loop] at ran
      have single : occurrence.role = .multiInstanceBody →
          ((some element).bind (·.envelope?)).bind (·.multiInstance) = none := fun body => by
        simpa [bodyLoop?, body] using loop
      cases element with
      | start header payload =>
        dsimp only at ran
        split at ran
        · simp at ran
        · exact .inl ⟨_, _, unwritten ran⟩
      | activity header payload =>
        exact .inr (.inr ⟨by simp [Laws.IL.start?_activity], single, .atActivity (Laws.IL.header_activity header payload ▸
          Laws.IL.element?_header known) (by rw [known]; exact Laws.IL.activity?_activity header payload) (unwritten ran)⟩)
      | scope header payload => exact .inr (.inr ⟨by simp [Laws.IL.start?_scope], single,
          .atScope (Laws.IL.header_scope header payload ▸ Laws.IL.element?_header known) ran⟩)
      | gateway header payload => exact .inr (.inr ⟨by simp [Laws.IL.start?_gateway], single,
          .atGateway (by rw [known]; exact Laws.IL.gateway?_gateway header payload) (unwritten ran)⟩)
      | event header payload =>
        refine .inr (.inr ⟨by simp [Laws.IL.start?_event], single, ?_⟩)
        dsimp only at ran
        cases role : payload.role with
        | «catch» subscription =>
          simp only [role] at ran
          exact .atCatch (.inr ⟨_, Laws.IL.element?_mem known, Laws.IL.element?_header known,
            Laws.IL.envelope?_event header payload, .inl (by simp [Laws.IL.event?_event, Laws.IL.catch?_catch role])⟩)
            (by simp [known, Laws.IL.event?_event, Laws.IL.catch?_catch role]) (unwritten ran)
        | «throw» thrown =>
          simp only [role] at ran
          exact .atThrow (Laws.IL.element?_event known) (by rw [known, Option.bind_some, Laws.IL.event?_event]; rfl)
            (unwritten ran)
        | linkCatch name => simp only [role] at ran; exact .atLink ⟨_, known, Laws.IL.header_event _ _⟩ (unwritten ran)
        | linkThrow name => simp only [role] at ran; exact .atLink ⟨_, known, Laws.IL.header_event _ _⟩ (unwritten ran)

/-- The reservations a begin acts on (`Step.beginActs`): a Multi-Instance instance's release names its reservation. -/
theorem beginActs_eq (request : BeginRequest) :
    beginActs request = if request.continuation.body?.isSome then request.reserved.toList else [] := by
  unfold beginActs
  rfl

end Kernel.Laws.Step
