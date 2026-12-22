module

public import Kernel.Hooks
public import Kernel.Laws.State.Triggers
public import Kernel.Laws.IL.Types
public import Kernel.Laws.Flow.Sources
public import Kernel.Laws.Hooks
import Kernel.Laws.State.Counters

/-! # Laws of propagation: the rules

The rules of the [propagation semantics](../../../docs/kernel/semantics/PROPAGATION-SEMANTICS-SPEC.md#finding-the-catcher),
independent of `Kernel.Feature.Propagation`'s and `Kernel.Step`'s code: the search visits its candidate levels from the
raising scope occurrence outward and the first level holding a catcher wins, so a nearer catch-all precedes a farther
exact code, while within one level the lowest precedence wins, an exact code before a catch-all, document order
breaking ties (CIB-INT-0010); at a compensation handler's context the search stops under `failsInstance` and goes on
from the scope occurrence holding the compensated subject's record under `propagatesFromHandler` (I11, #159); a caught interrupting event removes everything
inside the interrupted scope occurrence, keeps every activation counter, and puts exactly one token on each of the
catcher's flows in the parent; an Error no catcher takes fails the instance or ends only the throwing path, as the
profile selects; an Escalation no catcher takes changes nothing beyond its thrower's own leave; and admission keeps
every Cancel throw caught.

The laws take the candidate levels, a catcher's precedence (`rank`, `none` for a candidate that does not catch the
event) and the scope chains as parameters, since computing them is the IL's and `Ctx.catches`'; the proof wave relates
them to the program. Each law has its non-vacuity witness in `Kernel.Laws.Propagation.Witnesses`. Beside the laws, this
module holds the vocabulary `Kernel.Laws.Propagation` states the feature's hooks in, which reads no feature body either,
so that the rules, the witnesses and that vocabulary stay outside `Kernel.Feature.Propagation`'s rebuild cone
(guard 15). Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.Propagation

variable {le : Issue → Issue → Bool}

variable {program : Program}

open Kernel
open Kernel.Laws.State (Steady BegunFrom RaisesFrom RollsBack)

/-! ## The catcher -/

/-- No candidate at a level nearer than `index` catches the event. -/
def NothingNearer (rank : ElementId → Option Nat) (levels : List (List ElementId)) (index : Nat) : Prop :=
  ∀ nearer < index, ∀ other, levels[nearer]? = some other → ∀ candidate ∈ other, rank candidate = none

/-- `catcher` catches with the lowest precedence of `level`, the first in document order among equals. -/
def LeastIn (rank : ElementId → Option Nat) (level : List ElementId) (catcher : ElementId) : Prop :=
  ∃ precedence, rank catcher = some precedence ∧
    ∀ candidate ∈ level, ∀ other, rank candidate = some other →
      precedence < other ∨ (precedence = other ∧ level.idxOf catcher ≤ level.idxOf candidate)

/-- The catcher a raised event's search picks among its candidate levels, nearest first (the raising Activity's
boundaries, then per scope occurrence outward its Event Sub-Processes, then its element's boundaries): a candidate at
the first level that holds a catcher, of the lowest precedence there, the first in document order among equals; none
when no level holds one. -/
def Chosen (rank : ElementId → Option Nat) (levels : List (List ElementId)) : Option ElementId → Prop
  | some catcher => ∃ (index : Nat) (level : List ElementId), (levels[index]? = some level ∧ catcher ∈ level) ∧
      NothingNearer rank levels index ∧ LeastIn rank level catcher
  | none => ∀ level ∈ levels, ∀ candidate ∈ level, rank candidate = none

/-- So within its level the chosen catcher's precedence is the lowest: an exact code is chosen over a catch-all. -/
theorem Chosen.lowest {rank : ElementId → Option Nat} {levels : List (List ElementId)} {catcher : ElementId}
    (law : Chosen rank levels (some catcher)) : ∃ (index : Nat) (level : List ElementId) (precedence : Nat), levels[index]? = some level ∧
      rank catcher = some precedence ∧ ∀ candidate ∈ level, ∀ other, rank candidate = some other → precedence ≤ other := by
  obtain ⟨index, level, located, rest⟩ := law
  obtain ⟨at_, _⟩ := located
  obtain ⟨precedence, ranked, least⟩ := rest.2
  exact ⟨index, level, precedence, at_, ranked, fun candidate mem other ranks =>
    (least candidate mem other ranks).elim Nat.le_of_lt (fun ⟨same, _⟩ => same ▸ Nat.le_refl _)⟩

/-- Where a search that reaches a compensation handler's context (`handlerAt`, its index on the outward chain
`outward`) looks: under `failsInstance` no further than that context; under `propagatesFromHandler` on from the scope
occurrence holding the compensated subject's record, along its own chain `fromRecord`, the handler's model scopes, and
never along the context's parent, the trigger's scope occurrence (I11, D8, #159). A search that meets no handler
context walks the whole chain. -/
def Searched (policy : CompensationHandlerFailure) (outward : List ScopeOccurrenceId) (handlerAt : Option Nat)
    (fromRecord searched : List ScopeOccurrenceId) : Prop :=
  match handlerAt with
  | none => searched = outward
  | some index =>
    (policy = .failsInstance → searched = outward.take (index + 1)) ∧
      (policy = .propagatesFromHandler → searched = outward.take (index + 1) ++ fromRecord)

/-! ## A caught interrupting event -/

/-- A catch that interrupts (`interrupting`) the scope occurrences `inside` removes every one of them with every token
in them, keeps every activation counter monotonic, and adds exactly one token on each of the catcher's flows in
`parent` (§10.5, §13.5.3). -/
def InterruptingCatch (interrupting : Bool) (inside : ScopeOccurrenceId → Prop) (parent : ScopeOccurrenceId)
    (flows : List FlowId) (before after : State) : Prop :=
  interrupting = true →
    (∀ scope ∈ after.scopes, ¬ inside scope.id) ∧
    (∃ kept source, Laws.State.allQueuedTokens after = kept ++ flows.map (Token.flow · parent source) ∧
      ∀ token ∈ kept, token ∈ Laws.State.allQueuedTokens before ∧ ¬ inside token.busyScope) ∧
    ∀ counter ∈ before.counts, ∃ later ∈ after.counts, later.processInstance = counter.processInstance ∧
      later.element = counter.element ∧ later.role = counter.role ∧ counter.count ≤ later.count

/-! ## Events no catcher takes -/

/-- An Error no catcher takes (`caught = false`): under `failsInstance` the input commits a failed instance with no token
left (Table 10.88); under `endsThrowingPath` (CIB-INT-0013) a committed input never fails the instance. -/
def UncaughtError (policy : UnhandledError) (caught : Bool) (result : Except Failure State) : Prop :=
  caught = false →
    (policy = .failsInstance → ∃ after, result = .ok after ∧ after.status = .failed ∧ Laws.State.allQueuedTokens after = []) ∧
      (policy = .endsThrowingPath → ∀ after, result = .ok after → after.status ≠ .failed)

/-- An Escalation no catcher takes changes nothing beyond its thrower's own leave (`leave`), under every profile
(PC-ESCALATION-01, CIB-INT-0021). -/
def UncaughtEscalation (caught : Bool) (leave : State → State) (before after : State) : Prop :=
  caught = false → after = leave before

/-- Admission of a Cancel throw: one whose direct parent is no Transaction is `throw.cancel.outsideTransaction`, one whose
Transaction has no Cancel boundary `throw.cancel.uncaught` (§10.3.5, §10.5.5, I13), so every admitted Cancel is
caught. -/
def CancelAdmission (inTransaction : Bool) (boundaries : Nat) : Option String → Prop
  | some code => (inTransaction = false ∧ code = "throw.cancel.outsideTransaction") ∨
      (inTransaction = true ∧ boundaries = 0 ∧ code = "throw.cancel.uncaught")
  | none => inTransaction = true ∧ 0 < boundaries

theorem CancelAdmission.caught {inTransaction : Bool} {boundaries : Nat}
    (admitted : CancelAdmission inTransaction boundaries none) : 0 < boundaries :=
  admitted.2

/-! ## The vocabulary of the state-invariant lane

What `Kernel.Laws.Propagation` states Propagation's throws and raises over (P2): the two facts of the state a raise
reads (`HostSettled`, `Thrown`), kept by the search steps that move nothing it reads (`Laws.State.Steady`), and
the state operations a throw or raise applies (`PropagationOps`). -/

/-- A raising Activity, the raise's host, is settled (`Laws.State.Settled`). -/
def HostSettled (origin : Origin) (state : State) : Prop :=
  ∀ host, origin.host = some host → Laws.State.Settled state host

/-- The thrower a raise from an Event names has begun, if it stands (`Laws.State.Raisable`). -/
def Thrown (program : Program) (origin : Origin) (state : State) : Prop :=
  ((program.element? origin.element).bind (·.event?)).isSome = true → ∀ occurrence ∈ state.occurrences,
    origin.thrower = some occurrence.id → occurrence.begun = true

theorem HostSettled.steady {origin : Origin} {before after : State} (settled : HostSettled origin before)
    (steady : Steady before after) : HostSettled origin after := fun host named =>
  (settled host named).transport steady.issued (fun _ member _ => .inl (steady.occurrences ▸ member)) steady.queued

theorem Thrown.steady {program : Program} {origin : Origin} {before after : State} (thrown : Thrown program origin before)
    (occurrences : after.occurrences = before.occurrences) : Thrown program origin after := fun event occurrence member =>
  thrown event occurrence (occurrences ▸ member)

/-- The scope occurrence `host` offers the boundary `boundary`, as the search found it (`Feature.Propagation.searchScopes`):
the element it was entered for declares the boundary, and in the state searched, which kept `inv` and held the scope
occurrences of `state`, it was ordinary, neither a loop's instance, whose boundaries are its body's, nor a handler's
context. The role is read there because the steps up to the catch may drop the run that tells it. -/
def OffersBoundary (program : Program) (inv : State → Prop) (state : State) (host : ScopeOccurrence)
    (boundary : ElementId) : Prop :=
  (∃ element envelope, host.element = some element ∧ (program.element? element).bind (·.envelope?) = some envelope ∧
      ∃ attached ∈ envelope.boundaries, attached.id = boundary) ∧
    ∃ searched, inv searched ∧ searched.scopes = state.scopes ∧ scopeRole searched host.id = .ordinary

theorem OffersBoundary.mono {program : Program} {inv weaker : State → Prop} {state : State} {host : ScopeOccurrence}
    {boundary : ElementId} (offers : OffersBoundary program inv state host boundary) (implies : ∀ s, inv s → weaker s) :
    OffersBoundary program weaker state host boundary :=
  ⟨offers.1, offers.2.imp fun _ found => ⟨implies _ found.1, found.2⟩⟩

theorem OffersBoundary.scopes {program : Program} {inv : State → Prop} {before after : State} {host : ScopeOccurrence}
    {boundary : ElementId} (offers : OffersBoundary program inv before host boundary) (same : after.scopes = before.scopes) :
    OffersBoundary program inv after host boundary :=
  ⟨offers.1, offers.2.imp fun _ found => ⟨found.1, found.2.1.trans same.symm, found.2.2⟩⟩

/-- What Propagation's throws and raises need of the state operations they apply, for an invariant `inv`. -/
structure PropagationOps (program : Program) (inv : State → Prop) : Prop where
  /-- The completion of a begun occurrence that stands. -/
  complete : ∀ state occurrence leave writes rule, inv state → occurrence ∈ state.occurrences →
    occurrence.begun = true → (∀ selected, leave = .flows selected → selected = []) →
    inv (state.signal (.complete occurrence.id leave writes rule))
  /-- The leave of a raising Activity, the raise's settled host (`Feature.Propagation.raisedLeave`). -/
  hostLeave : ∀ state host, inv state → Laws.State.Settled state host →
    inv (state.signal (.complete host .raised (.values []) .outward))
  /-- A raise from a begun occurrence that stands, at its element, scope occurrence and activation, which a begin from a
  state that kept `inv` began; a Cancel only from an element that throws one. -/
  raise : ∀ state raised occurrence, inv state → occurrence ∈ state.occurrences → occurrence.begun = true →
    RaisesFrom inv occurrence state → (raised.isCancel = true → Laws.IL.ThrowsAt program occurrence.element .cancel) →
    inv (state.signal (.raise raised
      { element := occurrence.element, scope := occurrence.scope, activation := occurrence.activation,
        thrower := some occurrence.id }))
  /-- An open Signal receiver's firing (`Feature.Propagation.ownReceivers`) by a throw's broadcast, scheduled for a throw
  with `camunda:async` (`Feature.Propagation.thrownFiring`), the one firing this field queues (hub class H4). -/
  fire : ∀ state (item : OpenItem) address reach variables, inv state → item ∈ itemList state.openItems →
    item.kind.view.signal.isSome = true →
    inv (state.signal (.fire item.id (.signal { trigger := .signal address reach, variables })))
  /-- A Signal throw's broadcast intent. -/
  batchIntents : ∀ state batchIntents, inv state → inv { state with batchIntents }
  /-- The compensation a begun occurrence's throw queues, which completes it once it ends by no named flow; the
  occurrence was begun from a state that kept `inv`, is the trigger, and is of an element that throws a compensation. -/
  compensate : ∀ state occurrence scope activity trigger leave, inv state → occurrence ∈ state.occurrences →
    occurrence.begun = true → BegunFrom inv state occurrence → (∀ selected, leave = .flows selected → selected = []) →
    trigger = { processInstanceId := state.instanceOf occurrence.scope, element := occurrence.element,
                activation := occurrence.activation, role := .element } →
    (∃ record, Laws.IL.ThrowsAt program occurrence.element (.compensation record)) →
    inv (state.signal (.compensate scope activity trigger none (some (.complete occurrence.id leave))))
  /-- An Error exit (R-22, `State.failExit`): a left level's compensation queued, at a level a standing occurrence owns
  (`State.exitOwner?`), toward the decided catch, under the one profile value that compensates there. -/
  failScope : ∀ le state level owner code message decided, inv state → state.exitOwner? level = some owner →
    decided.scope ∈ Laws.State.scopeIds state → program.options.errorExitCompensation = .compensatesContained →
    inv (state.failExit le level owner code message decided)
  /-- A Terminate End's clearing of its scope occurrence, keeping its own begun occurrence. -/
  terminate : ∀ le state occurrence, inv state → occurrence ∈ state.occurrences → occurrence.begun = true →
    inv (state.clearInside le occurrence.scope [occurrence.id]) ∧
      occurrence ∈ (state.clearInside le occurrence.scope [occurrence.id]).occurrences
  /-- A Message throw's effect item for a begun occurrence of an element the program declares no start Event, numbered
  under its element's counter: quantified over the effect's payload, the one kind Propagation opens
  (`Feature.Propagation.throwMessage`), so a fact indexed by any other kind holds of it by its kind alone. -/
  openEffect : ∀ state (detail : EffectDetail) occurrence, inv state → occurrence ∈ state.occurrences →
    occurrence.begun = true → (program.element? occurrence.element).bind (·.start?) = none → occurrence.role = .element →
    ((program.element? occurrence.element).bind (·.event?)).isSome = true → inv (state.openItem (.effect detail) occurrence)
  /-- A queued signal keeps the occurrences. -/
  signalOccurrences : ∀ (state : State) signal, (state.signal signal).occurrences = state.occurrences
  /-- A queued signal keeps the open items. -/
  signalItems : ∀ (state : State) signal, (state.signal signal).openItems = state.openItems
  /-- A queued signal keeps the scope occurrences and the instance entries. -/
  signalFrame : ∀ (state : State) signal, (state.signal signal).scopes = state.scopes ∧
    (state.signal signal).slots.instances = state.slots.instances
  /-- A caught Event Sub-Process's begin, naming no reservation, in a scope occurrence that stands and declares it. -/
  begin : ∀ state element scope handled offers, inv state → (∃ entry ∈ state.scopes, entry.id = scope) →
    Laws.Flow.Anchored inv program state element scope → inv (state.signal (.begin { element, scope, handled, offers }))
  /-- The held entries inside a scope occurrence an interrupting catch has decided to remove, withdrawn at once. -/
  withdrawHeld : ∀ state scope, inv state → inv (state.withdrawHeld scope)
  /-- The micro-step's unoffered writes an interrupting catcher carries to its begin, marked offered. -/
  carry : ∀ state carried, inv state → inv (state.carryUnoffered carried).1
  /-- An interrupting boundary's cancellation of its host. -/
  cancel : ∀ state id, inv state → inv (state.signal (.cancel id))
  /-- A caught boundary's fresh occurrence, anchored where it occurs, leaving by flows it lists. -/
  occur : ∀ state element scope leave writes rule offers, inv state → Laws.IL.BoundaryOf program element →
    Laws.Flow.OccurAnchored inv program state element scope leave →
    inv (state.signal (.occur element scope leave writes rule offers))
  /-- An interrupted Scope's output mappings. -/
  write : ∀ state scope writes writer, inv state → inv (state.signal (.write scope writes writer))
  /-- An instance end, with a failure exactly when the instance fails: an Error no catcher takes, at its instance's root or
  at a compensation handler's context, or a Terminate End at the root. -/
  endInstance : ∀ state status failure, inv state → (failure.isSome = true ↔ status = .failed) →
    inv (state.signal (.endInstance status failure))
  /-- A rolled-back Transaction's disarmed boundaries, keeping the scope occurrences. -/
  disarm : ∀ state host, inv state → inv (state.disarm host) ∧ (state.disarm host).scopes = state.scopes
  /-- A caught Cancel's rollback: the scope occurrence, which stands, cleared, then its compensation queued, which takes
  the boundary, anchored where it occurs before the clearing and leaving by flows it lists, once it ends, in `parent`, the
  parent of the scope occurrence that offers it (`OffersBoundary`) and whose occurrence it leaves, and the trigger of the Cancel raise it was
  taken off. -/
  rollBack : ∀ le state scope trigger leave element parent flows, inv state → (∃ entry ∈ state.scopes, entry.id = scope) →
    (∃ host ∈ state.scopes, host.parent = some parent ∧ host.occurrence = leave ∧
      OffersBoundary program inv state host element) →
    Laws.IL.BoundaryOf program element → RollsBack inv trigger state →
    Laws.Flow.Anchored inv program state element parent →
    (∀ selected, flows = .flows selected → ∀ flow ∈ selected, Laws.Flow.Lists program element flow) →
    inv ((state.clearInside le scope).signal (.compensate scope none trigger leave (some (.occur element parent flows))))

/-- Firing each of a Signal throw's receivers, open Signal items, by its broadcast keeps `inv` and the occurrences. -/
theorem fireAll_keeps {inv : State → Prop} (ops : PropagationOps program inv) (address : SignalAddress)
    (reach : SignalReach) (variables : List (String × Value)) :
    ∀ (receivers : List OpenItem) (state : State), inv state →
      (∀ item ∈ receivers, item ∈ itemList state.openItems ∧ item.kind.view.signal.isSome = true) →
      inv (receivers.foldl (fun state item =>
        state.signal (.fire item.id (.signal { trigger := .signal address reach, variables }))) state) ∧
      (receivers.foldl (fun state item =>
        state.signal (.fire item.id (.signal { trigger := .signal address reach, variables }))) state).occurrences =
        state.occurrences
  | [], _, holds, _ => ⟨holds, rfl⟩
  | item :: rest, state, holds, receiving => by
    have ⟨member, signalled⟩ := receiving item List.mem_cons_self
    obtain ⟨kept, same⟩ := fireAll_keeps ops address reach variables rest _
      (ops.fire state item address reach variables holds member signalled)
      fun other inside => by
        rw [ops.signalItems]
        exact receiving other (List.mem_cons_of_mem _ inside)
    exact ⟨kept, same.trans (ops.signalOccurrences _ _)⟩
/-! ## The vocabulary of a Cancel and of a compensation handler's failure

What `Kernel.Laws.Propagation` states a Cancel's raise and the queue a raise leaves in (P5): the facts of the state
operations it reads whose bodies only `Kernel.Laws.State` opens (`RaiseFacts`), the model premise on Event
Sub-Process starts (`NoCancelStart`), how a caught Cancel leaves the state (`CancelCatch`, `CancelTaken`), what a raise
appends to the queue (`Appends`) and which signals a raise's own steps queue (`QuietSteps`). -/

/-- What the lemmas below read of the state operations whose bodies only `Kernel.Laws.State` opens: a queued signal is
appended, the clearing and the disarming a caught Cancel applies queue nothing, and a Cancel is one
(`Raised.isCancel`). -/
structure RaiseFacts : Prop where
  signal : ∀ (state : State) signal, Laws.State.allSignals (state.signal signal) = Laws.State.allSignals state ++ [signal]
  cleared : ∀ (state : State) le scope, Laws.State.allSignals (state.clearInside le scope) = Laws.State.allSignals state
  disarmed : ∀ (state : State) host, Laws.State.allSignals (state.disarm host) = Laws.State.allSignals state
  cancel : Raised.cancel.isCancel = true

/-- No Event Sub-Process a scope occurrence declares starts on a trigger that catches a Cancel: what `start.cancel`
gives, read through the Step context's `catches` and `eventStart`. -/
def NoCancelStart (ctx : Ctx) : Prop :=
  ∀ (state : State) (scope : ScopeOccurrenceId), ∀ child ∈ state.childrenOf ctx.program scope,
    ∀ header payload start interrupting, child.scope? = some (header, payload) →
      ctx.eventStart payload = some (start, interrupting) → ctx.catches .cancel start.trigger = none

/-- `boundary` is a boundary on the element of `occurrence`, in that element's envelope, and catches a Cancel. -/
def CancelCatch (ctx : Ctx) (occurrence : ScopeOccurrence) (boundary : Boundary) : Prop :=
  ∃ element, occurrence.element = some element ∧ ∃ envelope,
    (ctx.program.element? element).bind (·.envelope?) = some envelope ∧ boundary ∈ envelope.boundaries ∧
    (ctx.catches .cancel boundary.subscription.trigger).isSome = true

/-- A boundary that catches a Cancel is one of the program's. -/
theorem CancelCatch.boundaryOf {ctx : Ctx} {occurrence : ScopeOccurrence} {boundary : Boundary}
    (caught : CancelCatch ctx occurrence boundary) : Laws.IL.BoundaryOf ctx.program boundary.id := by
  obtain ⟨_, _, rest⟩ := caught
  obtain ⟨envelope, located, member, _⟩ := rest
  exact Laws.IL.boundaryOf_envelope located member

/-- How a caught Cancel leaves `passed`, the state its search decided in, as `after`: a boundary on a scope occurrence
`occurrence` of `passed`, held in `parent`, catches it (`CancelCatch`); the raise clears the interior of the scope
occurrence it rolls back, which stands, having disarmed the items attached to `occurrence`'s Activity or not, and
queues one compensation of it, triggered by the thrower, whose resume occurs the boundary on its flows in `parent`, so
that the boundary is taken only once the compensation has ended. It fires and begins nothing. -/
def CancelTaken (ctx : Ctx) (origin : Origin) (passed after : State) : Prop :=
  ∃ occurrence ∈ passed.scopes, ∃ parent boundary, occurrence.parent = some parent ∧ CancelCatch ctx occurrence boundary ∧
    ∃ rolledBack terminating, (∃ entry ∈ passed.scopes, entry.id = rolledBack) ∧
      (terminating = passed ∨ ∃ activity, occurrence.occurrence = some activity ∧ terminating = passed.disarm activity) ∧
      after = (terminating.clearInside ctx.positionLe rolledBack).signal (.compensate rolledBack none
        { processInstanceId := passed.instanceOf origin.scope, element := origin.element, activation := origin.activation, role := origin.role }
        occurrence.occurrence (some (.occur boundary.id parent (.flows boundary.outgoing))))

/-- `after` holds `before`'s queued signals followed only by signals `allowed` admits. -/
def Appends (allowed : Signal → Prop) (before after : State) : Prop :=
  ∃ new, Laws.State.allSignals after = Laws.State.allSignals before ++ new ∧ ∀ signal ∈ new, allowed signal

theorem Appends.refl {allowed : Signal → Prop} (state : State) : Appends allowed state state :=
  ⟨[], by simp only [List.append_nil], by simp only [List.not_mem_nil, false_implies, implies_true]⟩

theorem Appends.same {allowed : Signal → Prop} {before after : State} (signals : Laws.State.allSignals after = Laws.State.allSignals before) :
    Appends allowed before after :=
  ⟨[], by simp only [signals, List.append_nil], by simp only [List.not_mem_nil, false_implies, implies_true]⟩

theorem Appends.trans {allowed : Signal → Prop} {first second third : State} (one : Appends allowed first second)
    (two : Appends allowed second third) : Appends allowed first third := by
  obtain ⟨new, made, good⟩ := one
  obtain ⟨more, made', good'⟩ := two
  exact ⟨new ++ more, by rw [made', made, List.append_assoc], fun signal member =>
    (List.mem_append.mp member).elim (good signal) (good' signal)⟩

theorem Appends.mono {allowed wider : Signal → Prop} {before after : State} (widens : ∀ signal, allowed signal → wider signal)
    (appends : Appends allowed before after) : Appends wider before after := by
  obtain ⟨new, made, good⟩ := appends
  exact ⟨new, made, fun signal member => widens signal (good signal member)⟩

theorem Appends.signal {allowed : Signal → Prop} {before after : State} {signal : Signal} (facts : RaiseFacts)
    (appends : Appends allowed before after) (good : allowed signal) : Appends allowed before (after.signal signal) :=
  appends.trans ⟨[signal], facts.signal _ _, by simpa only [List.mem_cons, List.not_mem_nil, or_false, forall_eq] using good⟩

/-- `quiet` admits every signal a raise's own steps queue but a compensation handler's failure: a thrower's leave, an
Event Sub-Process's begin, a boundary's host cancellation and occurrence, an interrupted Scope's outputs, an uncaught
Error's failed end and a caught Cancel's compensation. -/
structure QuietSteps (quiet : Signal → Prop) : Prop where
  complete : ∀ occurrence leave writes rule, quiet (.complete occurrence leave writes rule)
  begin : ∀ request, quiet (.begin request)
  cancel : ∀ occurrence, quiet (.cancel occurrence)
  occur : ∀ element scope leave writes rule offers, quiet (.occur element scope leave writes rule offers)
  write : ∀ scope writes writer, quiet (.write scope writes writer)
  fail : ∀ code message occurrence, quiet (.endInstance .failed (some { code, message, occurrence }))
  compensate : ∀ scope activity trigger leave resume, quiet (.compensate scope activity trigger leave resume)

/-- An interrupting catcher's carry (`State.carryUnoffered`) marks only the draft, so a search step keeps it steady. -/
theorem carryUnoffered_steady (state : State) (carried : List WriteEvent) :
    Laws.State.Steady state (state.carryUnoffered carried).1 := by
  rw [Laws.State.carryUnoffered_eq]
  exact ⟨rfl, rfl, .refl _, rfl, fun _ => id, Laws.State.instanceOf_congr rfl rfl, rfl, fun _ => id,
    ⟨[], by rw [List.append_nil]; rfl, by simp only [List.not_mem_nil, false_implies, implies_true]⟩, .refl _⟩

theorem carryUnoffered_allSignals (state : State) (carried : List WriteEvent) :
    Laws.State.allSignals (state.carryUnoffered carried).1 = Laws.State.allSignals state := by
  rw [Laws.State.carryUnoffered_eq]; rfl

/-- An Event Sub-Process's catch queues nothing by its carry, which it makes only if it interrupts. -/
theorem carriedIf_allSignals (interrupting : Bool) (offers : List WriteEvent) (state : State) :
    Laws.State.allSignals (if interrupting then state.carryUnoffered offers else (state, offers)).1 =
      Laws.State.allSignals state := by
  cases interrupting
  · rfl
  · exact carryUnoffered_allSignals state offers

/-- An interrupting catch's carry keeps `inv`, is steady and keeps the instances. -/
theorem carryUnoffered_keeps {program : Program} {inv : State → Prop} (ops : PropagationOps program inv)
    (offers : List WriteEvent) {state : State} (holds : inv state) :
    inv (state.carryUnoffered offers).1 ∧ Laws.State.Steady state (state.carryUnoffered offers).1 ∧
      (state.carryUnoffered offers).1.slots.instances = state.slots.instances :=
  ⟨ops.carry _ _ holds, carryUnoffered_steady _ _, by rw [Laws.State.carryUnoffered_eq]⟩

/-- An Event Sub-Process's catch keeps `inv` and is steady by its carry, which it makes only if it interrupts. -/
theorem carriedIf_keeps {program : Program} {inv : State → Prop} (ops : PropagationOps program inv) (interrupting : Bool)
    (offers : List WriteEvent) {state : State} (holds : inv state) :
    inv (if interrupting then state.carryUnoffered offers else (state, offers)).1 ∧
      Laws.State.Steady state (if interrupting then state.carryUnoffered offers else (state, offers)).1 ∧
      (if interrupting then state.carryUnoffered offers else (state, offers)).1.slots.instances = state.slots.instances := by
  cases interrupting
  · exact ⟨holds, .refl _, rfl⟩
  · exact carryUnoffered_keeps ops offers holds

/-- A caught boundary, anchored where it occurs and listing its outgoing flows, fires: it cancels its host if it
interrupts one, and a fresh occurrence occurs. -/
theorem boundaryFire_keeps {program : Program} {inv : State → Prop} (ops : PropagationOps program inv) (boundary : Boundary)
    (host : Option OccurrenceId) (scope : ScopeOccurrenceId) (writes : List (String × Value)) (offers : List WriteEvent)
    {state : State} (holds : inv state)
    (bounded : Laws.IL.BoundaryOf program boundary.id) (anchored : Laws.Flow.Anchored inv program state boundary.id scope)
    (listed : ∀ flow ∈ boundary.outgoing, Laws.Flow.Lists program boundary.id flow) :
    inv (boundary.fire host none scope writes offers state) ∧ (boundary.fire host none scope writes offers state).occurrences =
      state.occurrences := by
  rw [Laws.Hooks.fire_eq]
  have interrupted : inv (if boundary.interrupting then host.elim state (state.signal <| .cancel ·) else state) ∧
      (if boundary.interrupting then host.elim state (state.signal <| .cancel ·) else state).occurrences =
        state.occurrences ∧ Laws.Flow.Anchored inv program
          (if boundary.interrupting then host.elim state (state.signal <| .cancel ·) else state) boundary.id scope := by
    split
    · cases host with
      | none => exact ⟨holds, rfl, anchored⟩
      | some owner =>
        exact ⟨ops.cancel _ _ holds, ops.signalOccurrences _ _, anchored.weaken holds
          (Laws.State.signal_grows _ _)
          (fun _ inside => by rwa [Option.elim_some, (ops.signalFrame _ _).1] at inside)
          (fun _ _ inside => by rwa [Option.elim_some, (ops.signalFrame _ _).2] at inside)⟩
    · exact ⟨holds, rfl, anchored⟩
  exact ⟨ops.occur _ _ _ _ _ _ _ interrupted.1 bounded
      (.inl ⟨interrupted.2.2, fun _ same flow inside => by cases same; exact listed flow inside⟩),
    (ops.signalOccurrences _ _).trans interrupted.2.1⟩


end Kernel.Laws.Propagation
