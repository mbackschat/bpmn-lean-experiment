module

public import Kernel.Step
public import Kernel.State.Variables
public import Kernel.Laws.State.Triggers
public import Kernel.Laws.State.Parts
public import Kernel.Laws.IL.Types
public import Kernel.Laws.Flow.Sources
public import Kernel.Laws.Step.Order
public import Kernel.Laws.Step.Triggers

/-! # Laws of the step function: the preservation contract

What `Step.step` needs of the hooks and of the state operations it applies for an invariant of the state to pass through
it: one obligation per field of `Hooks` (`HookContract`) and one per phase `Step` runs itself (`Phases`), each from
what `Step` establishes before it runs them, and what the state operations do to the fields `Step` and the hooks read,
whatever the invariant (`StateFacts`). `Kernel.Laws.Step.Keeps` composes them.

A feature proves the field of each hook it fills generically in the invariant, without importing `Laws.State` or this
module: its `Laws` module states, in `Kernel.State`'s vocabulary, an operations record of what its hooks' bodies need of
the state operations they apply (that each keeps the invariant under the conditions the hook establishes, and the
invariant-free facts it reads), and proves one lemma per hook from it. `Kernel.Proofs.Step` fills each feature's record
from `Operations` and `StateFacts` and assembles the registered hooks' contract; `Laws.State` proves `Operations` and
`Phases` of `Laws.State.WellFormed` and `StateFacts`. Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.Step

open Kernel Kernel.Step

/-- The scope occurrence `scope` stands in `state`. -/
def ScopeStands (state : State) (scope : ScopeOccurrenceId) : Prop := ∃ entry ∈ state.scopes, entry.id = scope

theorem ScopeStands.mem {state : State} {scope : ScopeOccurrenceId} (stands : ScopeStands state scope) :
    scope ∈ Laws.State.standingKeys state :=
  let ⟨entry, inside, named⟩ := stands; List.mem_map.mpr ⟨entry, inside, named⟩

/-- The occurrence `id` stands in `state`. -/
def OccurrenceStands (state : State) (id : OccurrenceId) : Prop := ∃ occurrence ∈ state.occurrences, occurrence.id = id

/-- A staged instance's release (R-01), a begin of the reservation it names continuing into a body, runs in `state` only
where that reservation stands: its work acts on it (`Step.beginActs`), and the closure refuses it otherwise (`Step.gone`). -/
def ReleaseStands (state : State) (request : BeginRequest) : Prop :=
  ∀ body id, request.continuation = .multiInstance body → request.reserved = some id → OccurrenceStands state id

/-- A begin request `Step` may begin in `state`: the reservations it names are distinct, each beginnable in the
request's scope occurrence and claimed by nothing queued or slotted (`Laws.State.ReservationsClaimed`), and its Event
Sub-Process start reservation lies in that scope occurrence, and its continuation is covered for the commit's renaming
(`Laws.State.BeginCovered`). A request an arrival or a start makes names none. -/
def Admitted (state : State) (request : BeginRequest) : Prop :=
  (Laws.State.names request).Nodup ∧ (∀ id ∈ Laws.State.names request,
    Laws.State.Startable state request.scope id ∧ Laws.State.Unclaimed state id) ∧
    Laws.State.InnerPlaced state request ∧ Laws.State.BeginCovered state request ∧
    ∀ id ∈ Laws.State.names request, Laws.State.NamedFits state request id

/-! ## Queued begins

What `Step` reads of the begin requests its queues hold, the ones an invariant over the queued begins sees: the requests
of the `begin` signals and of the deferred begins, each in queue order. -/

/-- The requests of the `begin` signals of `signals`, in queue order. -/
def beginsOf (signals : List Signal) : List BeginRequest :=
  signals.filterMap fun
    | .begin request => some request
    | .raise _ _ | .complete _ _ _ _ | .write _ _ _ | .remove _ _ _
    | .occur _ _ _ _ _ _ | .cancel _ | .fire _ _ | .endInstance _ _ | .compensate _ _ _ _ _
    | .compensationReady _ _ _ | .release _ => none

/-- The requests of the deferred begins of `tokens`, in stack order. -/
def deferredOf (tokens : List Token) : List BeginRequest :=
  tokens.filterMap fun
    | .begin request => some request
    | .flow _ _ _ | .deferred _ _ => none

/-- A request's `begin` signal is queued exactly when the request is among the queued begins. -/
theorem mem_beginsOf {signals : List Signal} {request : BeginRequest} :
    request ∈ beginsOf signals ↔ Signal.begin request ∈ signals := by
  simp only [beginsOf, List.mem_filterMap]
  constructor
  · rintro ⟨signal, member, made⟩
    cases signal <;> simp_all
  · exact fun member => ⟨_, member, rfl⟩

/-- A request's deferred begin is on the stack exactly when the request is among the deferred begins. -/
theorem mem_deferredOf {tokens : List Token} {request : BeginRequest} :
    request ∈ deferredOf tokens ↔ Token.begin request ∈ tokens := by
  simp only [deferredOf, List.mem_filterMap]
  constructor
  · rintro ⟨token, member, made⟩
    cases token <;> simp_all
  · exact fun member => ⟨_, member, rfl⟩

/-- A sublist of `filterMap f` is the image of a sublist, for `f` inverse to `g`. -/
theorem sublist_filterMap_map {α β : Type} {f : α → Option β} {g : β → α} (inverse : ∀ a b, f a = some b ↔ a = g b) :
    ∀ {l : List α} {l₁ : List β}, (l₁.map g).Sublist l ↔ l₁.Sublist (l.filterMap f)
  | [], l₁ => by cases l₁ <;> simp
  | a :: l, l₁ => by
    have rest := @sublist_filterMap_map α β f g inverse l
    rw [List.filterMap_cons]
    cases found : f a with
    | none =>
      rw [← rest]
      refine ⟨fun sub => ?_, fun sub => sub.cons a⟩
      rcases List.sublist_cons_iff.mp sub with tail | ⟨r, same, _⟩
      · exact tail
      · cases l₁ with
        | nil => simp at same
        | cons b _ =>
          simp only [List.map_cons, List.cons.injEq] at same
          rw [(inverse a b).mpr same.1.symm] at found
          cases found
    | some b =>
      obtain rfl := (inverse a b).mp found
      cases l₁ with
      | nil => simp
      | cons c cs =>
        have injective : g c = g b → c = b := fun same => by
          have := (inverse (g c) c).mpr rfl
          rw [same, (inverse (g b) b).mpr rfl] at this
          exact (Option.some.inj this).symm
        simp only [List.map_cons, List.sublist_cons_iff, List.cons.injEq]
        rw [← List.map_cons, rest]
        constructor
        · rintro (tail | ⟨r, ⟨same, rfl⟩, tail⟩)
          · exact .inl tail
          · exact .inr ⟨cs, ⟨injective same, rfl⟩, rest.mp tail⟩
        · rintro (tail | ⟨r, ⟨rfl, rfl⟩, tail⟩)
          · exact .inl tail
          · exact .inr ⟨_, ⟨rfl, rfl⟩, rest.mpr tail⟩

/-- Begin signals lie in queue order exactly as their requests lie among the queued begins. -/
theorem sublist_beginsOf {signals : List Signal} {requests : List BeginRequest} :
    (requests.map Signal.begin).Sublist signals ↔ requests.Sublist (beginsOf signals) :=
  sublist_filterMap_map fun signal request => by cases signal <;> simp

/-- Deferred begins lie in stack order exactly as their requests lie among the deferred begins. -/
theorem sublist_deferredOf {tokens : List Token} {requests : List BeginRequest} :
    (requests.map Token.begin).Sublist tokens ↔ requests.Sublist (deferredOf tokens) :=
  sublist_filterMap_map fun token request => by cases token <;> simp

/-- A `begin` signal precedes another exactly when its request precedes the other's among the queued begins. -/
theorem precedes_beginsOf {signals : List Signal} {first second : BeginRequest} :
    Laws.State.Precedes signals (.begin first) (.begin second) ↔ Laws.State.Precedes (beginsOf signals) first second :=
  sublist_beginsOf (requests := [first, second])

/-- A deferred begin precedes another exactly when its request precedes the other's among the deferred begins. -/
theorem precedes_deferredOf {tokens : List Token} {first second : BeginRequest} :
    Laws.State.Precedes tokens (.begin first) (.begin second) ↔ Laws.State.Precedes (deferredOf tokens) first second :=
  sublist_deferredOf (requests := [first, second])

/-- No signal queues no begin. -/
@[simp] theorem beginsOf_nil : beginsOf [] = [] := List.filterMap_nil

/-- No token defers no begin. -/
@[simp] theorem deferredOf_nil : deferredOf [] = [] := List.filterMap_nil

/-- Queuing signals adds the requests of their begins to the queued begins. -/
theorem beginsOf_append (signals more : List Signal) : beginsOf (signals ++ more) = beginsOf signals ++ beginsOf more :=
  List.filterMap_append

/-- Deferring tokens adds their requests to the deferred begins. -/
theorem deferredOf_append (tokens more : List Token) :
    deferredOf (tokens ++ more) = deferredOf tokens ++ deferredOf more :=
  List.filterMap_append

/-- Flow tokens defer no begin. -/
theorem deferredOf_flows (flows : List FlowId) (scope : ScopeOccurrenceId) (source : Option FlowSource) :
    deferredOf (flows.map (Token.flow · scope source)) = [] := by
  simp [deferredOf, List.filterMap_map]

/-- A begin ahead of other signals queues its request ahead of theirs. -/
@[simp] theorem beginsOf_cons_begin (request : BeginRequest) (signals : List Signal) :
    beginsOf (.begin request :: signals) = request :: beginsOf signals := by
  simp [beginsOf]

/-- A deferred begin ahead of other tokens defers its request ahead of theirs. -/
@[simp] theorem deferredOf_cons_begin (request : BeginRequest) (tokens : List Token) :
    deferredOf (.begin request :: tokens) = request :: deferredOf tokens := by
  simp [deferredOf]

/-- Fewer signals queue no more begins. -/
theorem beginsOf_fewer {after before : List Signal} (fewer : Laws.State.Fewer after before) :
    Laws.State.Fewer (beginsOf after) (beginsOf before) :=
  fewer.filterMap _

/-- Fewer tokens defer no more begins. -/
theorem deferredOf_fewer {after before : List Token} (fewer : Laws.State.Fewer after before) :
    Laws.State.Fewer (deferredOf after) (deferredOf before) :=
  fewer.filterMap _

/-- Reordered signals queue the same begins, reordered. -/
theorem beginsOf_perm {one two : List Signal} (same : one.Perm two) : (beginsOf one).Perm (beginsOf two) :=
  same.filterMap _

/-- Reordered tokens defer the same begins, reordered. -/
theorem deferredOf_perm {one two : List Token} (same : one.Perm two) : (deferredOf one).Perm (deferredOf two) :=
  same.filterMap _

/-! ## Queued reservations

What the closure reads of the reservations its queue still makes: the elements of the `occur` signals and of the
compensations that resume by one, each in queue order, which with the compensation runs' resumes are the reservations
`OccurPending` calls pending. -/

/-- A reservation of `element` still to be made: a queued `Signal.occur`, or the resume of a queued compensation or of a
compensation run that ends by reserving it (`Compensation.advance`). -/
def OccurPending (s : State) (element : ElementId) : Prop :=
  (∃ scope leave writes rule offers, Signal.occur element scope leave writes rule offers ∈ Laws.State.allSignals s) ∨
    (∃ scope activity trigger leave at_ resumed,
      Signal.compensate scope activity trigger leave (some (.occur element at_ resumed)) ∈ Laws.State.allSignals s) ∨
    ∃ run ∈ s.slots.compensation.runs, ∃ at_ leave, run.resume = some (.occur element at_ leave)

/-- `element` is a reservation still to be made in a state that keeps `rel`: where a queued `Signal.occur`, a queued
compensation's resume or a held compensation run's resume came from once the closure has taken it. -/
def PendingIn (rel : State → Prop) (element : ElementId) : Prop :=
  ∃ held, rel held ∧ OccurPending held element

/-- The elements the queued `occur` signals and the queued compensations that resume by one reserve, in queue order. -/
def occursOf (signals : List Signal) : List ElementId :=
  signals.filterMap fun
    | .occur element _ _ _ _ _ => some element
    | .compensate _ _ _ _ resume => resume.bind Resume.occurs?
    | .raise _ _ | .begin _ | .complete _ _ _ _ | .write _ _ _
    | .remove _ _ _ | .cancel _ | .fire _ _ | .endInstance _ _ | .compensationReady _ _ _ | .release _ => none

/-- A release reserves no element, so a proof outside the Signal owners reads this instead of unfolding `occursOf`. -/
theorem occursOf_release (occurrence : OccurrenceId) : occursOf [Signal.release occurrence] = [] := rfl

/-- An element is among the queued reservations exactly when an `occur` signal or a compensation that resumes by
one reserves it. -/
theorem mem_occursOf {signals : List Signal} {element : ElementId} :
    element ∈ occursOf signals ↔ (∃ scope leave writes rule offers, Signal.occur element scope leave writes rule offers ∈ signals) ∨
      ∃ scope activity trigger leave at_ resumed,
        Signal.compensate scope activity trigger leave (some (.occur element at_ resumed)) ∈ signals := by
  simp only [occursOf, List.mem_filterMap]
  constructor
  · rintro ⟨signal, member, made⟩
    cases signal with
    | occur => cases made; exact .inl ⟨_, _, _, _, _, member⟩
    | compensate scope activity trigger leave resume =>
      obtain ⟨waiting, held, reserved⟩ := Option.bind_eq_some_iff.mp made
      obtain ⟨_, _, resumes⟩ := Laws.State.occurs?_eq.mp reserved
      exact .inr ⟨_, _, _, _, _, _, resumes ▸ held ▸ member⟩
    | _ => cases made
  · rintro (queued | resumed)
    · obtain ⟨_, _, _, rest⟩ := queued
      obtain ⟨_, _, member⟩ := rest
      exact ⟨_, member, rfl⟩
    · obtain ⟨_, _, _, rest⟩ := resumed
      obtain ⟨_, _, _, member⟩ := rest
      exact ⟨_, member, rfl⟩

/-- Queuing signals adds the reservations they make to the queued ones. -/
theorem occursOf_append (signals more : List Signal) : occursOf (signals ++ more) = occursOf signals ++ occursOf more :=
  List.filterMap_append

/-- A reservation pending in `t` is pending in `s` when `t`'s queued reservations and compensation runs are among
`s`'s. -/
theorem occurPending_of {s t : State}
    (occurs : ∀ element ∈ occursOf (Laws.State.allSignals t), element ∈ occursOf (Laws.State.allSignals s))
    (runs : ∀ run ∈ t.slots.compensation.runs, run ∈ s.slots.compensation.runs) {element : ElementId}
    (pending : OccurPending t element) : OccurPending s element := by
  rcases pending with queued | resumed | ⟨run, member, rest⟩
  · exact (mem_occursOf.mp (occurs _ (mem_occursOf.mpr (.inl queued)))).elim .inl (.inr ∘ .inl)
  · exact (mem_occursOf.mp (occurs _ (mem_occursOf.mpr (.inr resumed)))).elim .inl (.inr ∘ .inl)
  · exact .inr (.inr ⟨run, runs run member, rest⟩)

/-- A reservation pending in `t` is pending in `s` when each of `t`'s queued signals is `s`'s or reserves nothing, and
`t`'s feature slots are within `s`'s (`Laws.State.SlotsWithin`). A feature transports `OccurPending` across its own
writes through this frame, never through the slots `OccurPending` reads. -/
theorem occurPending_within {s t : State}
    (signals : ∀ signal ∈ Laws.State.allSignals t, signal ∈ Laws.State.allSignals s ∨ occursOf [signal] = [])
    (slots : Laws.State.SlotsWithin s t) {element : ElementId} (pending : OccurPending t element) : OccurPending s element :=
  occurPending_of (fun element inside => by
      unfold occursOf at inside ⊢
      obtain ⟨signal, member, made⟩ := List.mem_filterMap.mp inside
      refine (signals signal member).elim (fun old => List.mem_filterMap.mpr ⟨signal, old, made⟩) fun quiet => ?_
      have reserved : element ∈ occursOf [signal] := List.mem_filterMap.mpr ⟨signal, List.mem_singleton_self _, made⟩
      rw [quiet] at reserved
      cases reserved)
    slots.runs pending

/-- A reservation pending in a state that keeps at most `s`'s queued work and feature slots within `s`'s was pending in
`s`. -/
theorem occurPending_kept {s t : State} (queues : Laws.State.QueuesKept s t) (slots : Laws.State.SlotsWithin s t)
    {element : ElementId} (pending : OccurPending t element) : OccurPending s element :=
  occurPending_within (fun _ member => .inl (queues.signal_mem _ member)) slots pending

/-- A queued begin reserves no element. -/
theorem occursOf_begin (request : BeginRequest) : occursOf [Signal.begin request] = [] := rfl

/-- A reservation pending once `more` is queued behind `s`'s batch was pending in `s` or is one `more` makes. -/
theorem occurPending_append {s : State} {more : List Signal} {element : ElementId}
    (pending : OccurPending { s with batchSignals := s.batchSignals ++ more } element) :
    OccurPending s element ∨ element ∈ occursOf more := by
  have split : element ∈ occursOf (Laws.State.allSignals { s with batchSignals := s.batchSignals ++ more }) →
      OccurPending s element ∨ element ∈ occursOf more := fun inside => by
    rw [Laws.State.allSignals_append, occursOf_append] at inside
    exact (List.mem_append.mp inside).imp_left fun old => (mem_occursOf.mp old).elim .inl (.inr ∘ .inl)
  rcases pending with queued | resumed | held
  · exact split (mem_occursOf.mpr (.inl queued))
  · exact split (mem_occursOf.mpr (.inr resumed))
  · exact .inl (.inr (.inr held))

/-- A queued signal that places work: a `Signal.occur`, which reserves its element in its scope occurrence, a raise, whose catch reads its origin there, and
a completion by named flows, whose tokens it queues there. An invariant over where queued work lies reads them. -/
def placing : Signal → Bool
  | .occur _ _ _ _ _ _ | .raise _ _ => true
  | .complete _ (.flows selected) _ _ => !selected.isEmpty
  | .complete _ .outgoing _ _ | .complete _ .raised _ _ | .begin _ | .write _ _ _
  | .remove _ _ _ | .cancel _ | .fire _ _ | .endInstance _ _ | .compensate _ _ _ _ _ | .compensationReady _ _ _ | .release _ => false

/-- A completion by no named flow places nothing. -/
theorem placing_complete {occurrence : OccurrenceId} {leave : Leave} {writes : Outputs} {rule : WriteRule}
    (unnamed : ∀ selected, leave = .flows selected → selected = []) :
    placing (.complete occurrence leave writes rule) = false := by
  cases leave with
  | flows selected => rw [unnamed selected rfl]; rfl
  | outgoing | raised => rfl

/-- A completion by named flows places work. -/
theorem placing_named {occurrence : OccurrenceId} {selected : List FlowId} {writes : Outputs} {rule : WriteRule}
    (named : selected ≠ []) : placing (.complete occurrence (.flows selected) writes rule) = true := by
  simpa [placing] using named

/-- A looping element is no start Event: only an Activity or a Sub-Process carries an envelope (R-01). -/
theorem looping_unstarted {program : Program} {element : ElementId}
    (looping : program.stagesInstances element = true) :
    ((program.element? element).bind (·.start?)).isSome = false := by
  have looped := Laws.IL.looping_of_stagesInstances looping
  cases found : program.element? element with
  | none => rfl
  | some found' => cases found' <;> simp_all [Laws.IL.envelope?_activity, Laws.IL.envelope?_scope, Laws.IL.envelope?_event,
      Laws.IL.envelope?_gateway, Laws.IL.envelope?_start, Laws.IL.start?_activity, Laws.IL.start?_scope]

/-- An Event carries its element's header and no envelope. -/
theorem event?_bare {element : Element} {header : Header} {payload : EventPayload}
    (typed : element.event? = some (header, payload)) : element.header = header ∧ element.envelope? = none := by
  cases element <;> simp_all [Laws.IL.event?_event, Laws.IL.header_event, Laws.IL.envelope?_event,
    Laws.IL.event?_activity, Laws.IL.event?_scope, Laws.IL.event?_gateway, Laws.IL.event?_start]

/-- A start carries its element's header and no envelope. -/
theorem start?_bare {element : Element} {header : Header} {payload : StartPayload}
    (typed : element.start? = some (header, payload)) : element.header = header ∧ element.envelope? = none := by
  cases element <;> simp_all [Laws.IL.start?_start, Laws.IL.header_start, Laws.IL.envelope?_start,
    Laws.IL.start?_activity, Laws.IL.start?_event, Laws.IL.start?_scope, Laws.IL.start?_gateway]

/-- The root process declares a start that stands its `asyncBefore` as a job. -/
theorem standingStart?_declared {program : Program} {start : ElementId} {payload : StartPayload}
    (stands : program.standingStart? start = some payload) :
    ((program.children none).any fun child => (program.element? child.header.id).any (·.declares start)) = true := by
  obtain ⟨child, member, _, started⟩ := Laws.IL.standingStart?_child stands
  obtain ⟨_, typed, named⟩ := started
  refine List.any_eq_true.mpr ⟨child, member, ?_⟩
  rw [← named, ← (start?_bare typed).1]
  exact Laws.IL.element?_declares (Laws.IL.mem_children member)

/-- An occurrence that continues by its flows is no Multi-Instance instance. -/
theorem flow_ne_multiInstance (body : OccurrenceId) : Continuation.flow ≠ .multiInstance body := nofun

/-- A compensation handler is no Multi-Instance instance. -/
theorem compensation_ne_multiInstance (run : ScopeOccurrenceId) (body : OccurrenceId) :
    Continuation.compensation run ≠ .multiInstance body := nofun

/-- An instance continues into one body. -/
theorem multiInstance_inj {body other : OccurrenceId} (same : Continuation.multiInstance body = .multiInstance other) :
    body = other := by
  injection same

/-- How the closure picks the queued work it runs next: `settle` in `Step.settle`'s fixed order, the head of the
signals in breadth-first key order (`Step.firstBreadth`), else the next token (`Step.nextToken`); `free` any queued
signal, else any queued token, as the closure relation may (`Proofs.Concurrency.fire`). The walk is one over either
(`FireStep`): an invariant whose phases hold under `free` holds whichever unit runs, and one that reads the fixed order,
the numbering of a body's instances (`Proofs.MultiInstance.NumberedBy.beginInstance`), states its phases under
`settle`. -/
inductive Pick where
  | settle
  | free

/-- The closure under `pick` takes the signal `next` queued under `unit` off the queued signals `queued`. -/
def Pick.TakesSignal (pick : Pick) (queued : TreeMap UnitKey Signal compare) (unit : UnitKey) (next : Signal) : Prop :=
  match pick with
  | .settle => firstBreadth queued = some (unit, next)
  | .free => queued[unit]? = some next

/-- The closure under `pick` moves the `token` queued under `unit` of the queued tokens `queued`: under `settle` the
one queued first under `orderInvariant` and the one queued last otherwise, by some run log (`Step.nextToken`). -/
def Pick.MovesToken (pick : Pick) (program : Program) (queued : TreeMap UnitKey Token compare) (unit : UnitKey)
    (token : Token) : Prop :=
  match pick with
  | .settle => ∃ log, (program.options.branchSchedule = .orderInvariant ∧ earliest log queued = some (unit, token)) ∨
      latest log queued = some (unit, token)
  | .free => queued[unit]? = some token

/-- A signal the closure takes is queued under its unit. -/
theorem Pick.TakesSignal.queued {pick : Pick} {queued : TreeMap UnitKey Signal compare} {unit : UnitKey}
    {next : Signal} (picked : pick.TakesSignal queued unit next) : queued[unit]? = some next := by
  cases pick with
  | settle => exact firstBreadth_mem picked
  | free => exact picked

/-- A token the closure moves is queued under its unit. -/
theorem Pick.MovesToken.queued {pick : Pick} {program : Program} {queued : TreeMap UnitKey Token compare}
    {unit : UnitKey} {token : Token} (picked : pick.MovesToken program queued unit token) : queued[unit]? = some token := by
  cases pick with
  | settle =>
    obtain ⟨_, ⟨-, first⟩ | last⟩ := picked
    · exact earliest_mem first
    · exact latest_mem last
  | free => exact picked

/-- With no signal queued, the closure under `pick` took the queued `token` off `queue`, leaving `popped`. -/
def TokenTaken (pick : Pick) (program : Program) (queue : State) (token : Token) (popped : State) : Prop :=
  firstBreadth queue.queuedSignals = none ∧
    ∃ unit, pick.MovesToken program queue.queuedTokens unit token ∧ popped = queue.takeToken unit

/-- The closure under `pick` took the queued begin `request` off `queue`, leaving `popped`: a `begin` signal, or a
deferred begin it took off the work stack (`TokenTaken`). -/
def Dequeued (pick : Pick) (program : Program) (queue : State) (request : BeginRequest) (popped : State) : Prop :=
  (∃ unit, pick.TakesSignal queue.queuedSignals unit (.begin request) ∧
    popped = { queue with queuedSignals := queue.queuedSignals.erase unit }) ∨
    TokenTaken pick program queue (.begin request) popped

/-- A token the closure took was queued under the unit it erased. -/
theorem TokenTaken.found {pick : Pick} {program : Program} {queue : State} {token : Token} {popped : State}
    (taken : TokenTaken pick program queue token popped) :
    ∃ unit, queue.queuedTokens[unit]? = some token ∧ popped = (queue.takeToken unit) :=
  let ⟨_, unit, picked, same⟩ := taken
  ⟨unit, picked.queued, same⟩

/-- A token taken under any pick is one taken under `free`. -/
theorem TokenTaken.free {pick : Pick} {program : Program} {queue : State} {token : Token} {popped : State}
    (taken : TokenTaken pick program queue token popped) : TokenTaken .free program queue token popped :=
  let ⟨quiet, unit, picked, same⟩ := taken
  ⟨quiet, unit, picked.queued, same⟩

/-- A begin the closure took off a queue was queued there: as a signal or as a deferred token. -/
theorem Dequeued.queued {pick : Pick} {program : Program} {queue : State} {request : BeginRequest} {popped : State}
    (dequeued : Dequeued pick program queue request popped) :
    (∃ unit, queue.queuedSignals[unit]? = some (.begin request) ∧
      popped = { queue with queuedSignals := queue.queuedSignals.erase unit }) ∨
    ∃ unit, queue.queuedTokens[unit]? = some (.begin request) ∧
      popped = (queue.takeToken unit) := by
  rcases dequeued with ⟨unit, picked, same⟩ | taken
  · exact .inl ⟨unit, picked.queued, same⟩
  · exact .inr taken.found

/-- `state` is a state the closure reached from a queue that keeps `inv` by taking the flow token on `flow` in `scope`,
left by the element occurrence of activation `source`, its scope occurrences and slots unchanged since: what the flow's
take listeners wrote and fired moves neither (`Step.takeFlow`). -/
def TakenFlow (inv : State → Prop) (program : Program) (flow : FlowId) (scope : ScopeOccurrenceId) (source : Option FlowSource)
    (state : State) : Prop :=
  ∃ queue popped, inv queue ∧ TokenTaken .free program queue (.flow flow scope source) popped ∧
    state.scopes = popped.scopes ∧ state.slots = popped.slots

theorem TakenFlow.mono {inv weaker : State → Prop} {program : Program} {flow : FlowId} {scope : ScopeOccurrenceId}
    {source : Option FlowSource} {state : State} (taken : TakenFlow inv program flow scope source state)
    (implies : ∀ s, inv s → weaker s) : TakenFlow weaker program flow scope source state :=
  have ⟨queue, popped, held, rest⟩ := taken
  ⟨queue, popped, implies _ held, rest⟩

theorem TakenFlow.step {inv : State → Prop} {program : Program} {flow : FlowId} {scope : ScopeOccurrenceId}
    {source : Option FlowSource} {state after : State} (taken : TakenFlow inv program flow scope source state)
    (scopes : after.scopes = state.scopes) (slots : after.slots = state.slots) :
    TakenFlow inv program flow scope source after :=
  have ⟨queue, popped, held, ⟨took, map, kept⟩⟩ := taken
  ⟨queue, popped, held, took, scopes.trans map, slots.trans kept⟩

/-- Where a fresh begin's request comes from: the arrival of a flow token the closure took off a queue that keeps `inv`,
whichever queued token it took (`TakenFlow`), which begins the element the token's flow ends at in the token's scope occurrence,
arriving by that flow (`Step.arrive`), or a start input's begin, in the process root and by no flow, of a root-process
start Event (`Program.children none`). An invariant that places what a token or a start
begins, and the flow it arrived by, reads it (`Proofs.Former.foreign_incoming_rejected`). -/
def FreshSource (inv : Program → State → Prop) (program : Program) (state : State) (request : BeginRequest) : Prop :=
  (∃ flow source, (program.target? flow = some request.element ∧ request.incoming = some flow) ∧
    TakenFlow (inv program) program flow request.scope source state) ∨
  (request.scope = State.root ∧ request.incoming = none ∧
    ∃ element ∈ program.children none, element.header.id = request.element)

/-- Where a begin `Step` runs comes from: a fresh request that continues by its flows and names no reservation, made by
an arrival or a start (`FreshSource`), or a queued begin the closure under `pick` took off a state that keeps `inv`,
which an invariant over the queued begins reads to place the begun occurrence among them, and ran where what it acts on
stands (`ReleaseStands`). -/
def BeginOrigin (pick : Pick) (inv : Program → State → Prop) (program : Program) (state : State)
    (request : BeginRequest) : Prop :=
  (request.continuation = .flow ∧ request.reserved = none ∧ FreshSource inv program state request) ∨
    ∃ queue, inv program queue ∧ Dequeued pick program queue request state ∧ ReleaseStands state request

/-- An origin from states that keep `inv` is one from states that keep what `inv` implies of the same program. -/
theorem BeginOrigin.mono {pick : Pick} {inv weaker : Program → State → Prop} {program : Program}
    (implies : ∀ s, inv program s → weaker program s) {state : State} {request : BeginRequest}
    (origin : BeginOrigin pick inv program state request) : BeginOrigin pick weaker program state request := by
  rcases origin with ⟨flows, fresh, (⟨flow, source, target, taken⟩ | started)⟩ | ⟨queue, held, dequeued, acting⟩
  · exact .inl ⟨flows, fresh, .inl ⟨flow, source, target, taken.mono (implies ·)⟩⟩
  · exact .inl ⟨flows, fresh, .inr started⟩
  · exact .inr ⟨queue, implies _ held, dequeued, acting⟩

/-- An origin under any pick is one under `free`. -/
theorem BeginOrigin.free {pick : Pick} {inv : Program → State → Prop} {program : Program} {state : State}
    {request : BeginRequest} (origin : BeginOrigin pick inv program state request) :
    BeginOrigin .free inv program state request := by
  rcases origin with fresh | ⟨queue, held, ⟨unit, picked, same⟩ | taken, acting⟩
  · exact .inl fresh
  · exact .inr ⟨queue, held, .inl ⟨unit, picked.queued, same⟩, acting⟩
  · exact .inr ⟨queue, held, .inr taken.free, acting⟩

/-- What a phase of the completion pipeline may write (`Step.complete`), in State's parts: the hooks' declared write sets
(KD2′, each in its owner's laws) or a State operation's. The completion's walk reads the scope occurrences and the
called instances across the phases, so no phase writes them. -/
structure PipelineWrites where
  parts : List Laws.State.Part
  scopes : Laws.State.Part.scopeMap ∉ parts
  instances : Laws.State.Part.instances ∉ parts

/-- What `State.closeOwnItems`, the phase `Step` itself runs first, writes. -/
def PipelineWrites.closing : PipelineWrites where
  parts := Laws.State.Writes.closeOwnItems
  scopes := by decide +kernel
  instances := by decide +kernel

/-- What the completion pipeline needs of each phase it runs between closing the completing occurrence's own items and
removing its record (`Step.complete`): the begun occurrences stay and no open item is added, so the record goes with
nothing left waiting for it or hanging on it; and the phase writes within `writes`, so it keeps every other part, the
scope occurrences and the called instances among them. The guarantee is per phase and covers only that stretch:
`State.startReserved` before it, and `State.removeOccurrence` (which leaves the scope occurrences the record owns and
clears their feature slots) and `State.recordEnd` after it, write outside every phase's set. -/
structure PipelineFrame (writes : PipelineWrites) (before after : State) : Prop where
  begun : ∀ occurrence ∈ before.occurrences, occurrence.begun = true → occurrence ∈ after.occurrences
  items : ∀ item ∈ itemList after.openItems, item ∈ itemList before.openItems
  within : Laws.State.KeptOutside writes.parts before after

theorem PipelineFrame.scopes {writes : PipelineWrites} {before after : State} (frame : PipelineFrame writes before after) :
    after.scopes = before.scopes :=
  Laws.State.scopes_congr (frame.within .scopeMap writes.scopes)

theorem PipelineFrame.instances {writes : PipelineWrites} {before after : State}
    (frame : PipelineFrame writes before after) : Laws.State.Keyed.Sub after.slots.instances before.slots.instances :=
  fun _ _ found => by
    have same : after.slots.instances = before.slots.instances := frame.within .instances writes.instances
    rwa [same] at found

/-- The scope occurrence `scope` a Scope occurrence `occurrence` entered (`Feature.Scopes.enter`): it stands, owned by
the occurrence, of the occurrence's element, directly below the occurrence's scope occurrence, no called root and no frame. -/
def ScopeEntered (state : State) (occurrence : Occurrence) (scope : ScopeOccurrenceId) : Prop :=
  ∃ entry ∈ state.scopes, entry.id = scope ∧ entry.occurrence = some occurrence.id ∧
    entry.element = some occurrence.element ∧ entry.parent = some occurrence.scope ∧ entry.calledInstance = none ∧ entry.frame = false

theorem ScopeEntered.stands {state : State} {occurrence : Occurrence} {scope : ScopeOccurrenceId}
    (entered : ScopeEntered state occurrence scope) : ScopeStands state scope :=
  have ⟨entry, inside, named, _⟩ := entered
  ⟨entry, inside, named⟩

/-- What `Step` asks a begun occurrence `host` to open (`Hooks.openBegun`), as `Step.dispatch` decides it from the begin
itself: boundaries only for a loop's body or an element that does not loop, since an instance's are its body's
(`Step.opensBoundaries`), and Event Sub-Process starts only in the scope occurrence a Scope's own entry entered for it,
never a loop body's (`Step.scopeEntry`). -/
structure Opens (program : Program) (host : Occurrence) (state : State) (boundaries : Bool)
    (opened : Option ScopeOccurrenceId) : Prop where
  hosted : boundaries = true → host.role = .multiInstanceBody ∨
    ((program.element? host.element).bind (·.envelope?)).bind (·.multiInstance) = none
  entered : ∀ scope, opened = some scope → host.role = .element ∧ ScopeEntered state host scope

theorem Opens.nothing {program : Program} {host : Occurrence} {state : State} : Opens program host state false none :=
  ⟨nofun, nofun⟩

/-- What a begin's stages between its entry and its behaviour keep (R-69, `Step.afterEntry`), as `PipelineFrame` is the
completion pipeline's: the scope occurrences, every occurrence, adding only ones never issued before, the feature slots,
the issued scope and occurrence keys, every settled occurrence, and every reservation beginnable and unclaimed. Stated over the state alone, so the
feature that opens the subscriptions proves it without reading what the entry or the behaviour is. -/
structure BeginFrame (before after : State) : Prop where
  scopes : after.scopes = before.scopes
  occurrences : ∀ occurrence ∈ before.occurrences, occurrence ∈ after.occurrences
  fresh : ∀ occurrence ∈ after.occurrences, Laws.State.OccurrenceIssued before occurrence.id → occurrence ∈ before.occurrences
  slots : after.slots = before.slots
  grows : Laws.State.ScopeGrows before after
  issued : Laws.State.OccurrenceGrows before after
  settled : ∀ id, Laws.State.Settled before id → Laws.State.Settled after id
  claimable : ∀ scope id, Laws.State.Beginnable before scope id → Laws.State.Unclaimed before id →
    Laws.State.Beginnable after scope id ∧ Laws.State.Unclaimed after id
  kept : Laws.State.StagesKept before after

/-- Every open item of `after` is one of `before` under the same key, hung on the same occurrence. -/
def Hung (before after : State) : Prop :=
  ∀ item ∈ itemList after.openItems, ∃ old ∈ itemList before.openItems, old.id = item.id ∧ old.attachedTo = item.attachedTo

theorem Hung.trans {a b c : State} (first : Hung a b) (second : Hung b c) : Hung a c := fun item inside =>
  have ⟨mid, held, same, hung⟩ := second item inside
  have ⟨old, was, named, on⟩ := first mid held
  ⟨old, was, named.trans same, on.trans hung⟩

theorem BeginFrame.refl (state : State) : BeginFrame state state :=
  ⟨rfl, fun _ inside => inside, fun _ inside _ => inside, rfl, fun _ history => ⟨_, history, fun _ x => x⟩, .refl _,
    fun _ settled => settled, fun _ _ ready free => ⟨ready, free⟩, .refl _⟩

/-- A change that keeps the scope occurrences, the occurrences, the open items, the queues, the counters, the feature
slots and the issue table, as a change of the variable sets alone does, keeps the begin's frame. -/
theorem BeginFrame.of_eqs {before after : State} (scopeMap : after.scopeMap = before.scopeMap)
    (scopeOrdinals : after.scopeOrdinals = before.scopeOrdinals) (occurrenceMap : after.occurrenceMap = before.occurrenceMap)
    (items : after.openItems = before.openItems) (tokens : Laws.State.allQueuedTokens after = Laws.State.allQueuedTokens before)
    (counters : after.occurrenceOrdinals = before.occurrenceOrdinals)
    (signals : Laws.State.allSignals after = Laws.State.allSignals before)
    (instances : ∀ scope, after.instanceOf scope = before.instanceOf scope) (slots : after.slots = before.slots)
    (issued : after.issued = before.issued) : BeginFrame before after := by
  have scopes : after.scopes = before.scopes := Laws.State.scopes_congr scopeMap
  have occurrences : after.occurrences = before.occurrences := Laws.State.occurrences_congr occurrenceMap
  have keys : Laws.State.standingKeys after = Laws.State.standingKeys before := by
    simp only [Laws.State.standingKeys, scopes]
  have grown : Laws.State.OccurrenceGrows before after := .of_same keys scopeOrdinals counters (.of_eq issued)
  have queued : ∀ request, Laws.State.Queued after request → Laws.State.Queued before request := fun request held => by
    unfold Laws.State.Queued at held ⊢
    rw [signals, tokens] at held
    exact held
  refine ⟨scopes, fun _ inside => occurrences ▸ inside, fun _ inside _ => occurrences ▸ inside, slots,
    .of_same keys scopeOrdinals (.of_eq issued), grown,
    fun _ settled => settled.transport grown (fun _ inside _ => .inl (occurrences ▸ inside)) queued,
    fun _ _ ready free => ⟨ready.congr grown occurrences (by rw [items]) scopes instances, ?_⟩,
    .of_scopes scopes (.of_same keys scopeOrdinals (.of_eq issued)) instances slots fun _ inside => .inl (signals ▸ inside)⟩
  obtain ⟨unqueued, uncompleted, unslotted⟩ := free
  exact ⟨fun request held => unqueued request (queued request held),
    fun leave writes rule inside => uncompleted leave writes rule (signals ▸ inside),
    fun slotted => unslotted (Laws.State.SlotCompletes.shrink slots (fun _ inside => signals ▸ inside) slotted)⟩

/-- What a change that queues nothing but firings, and keeps the tokens, leaves queued was queued before it. Here,
in `Signal`'s dispatch owner, because telling a begin from a firing reads `Signal`'s constructors (guard 1). -/
theorem queued_unfired {before after : State}
    (signals : ∀ signal ∈ Laws.State.allSignals after, signal ∈ Laws.State.allSignals before ∨
      ∃ key fired, signal = .fire key fired)
    (tokens : Laws.State.allQueuedTokens after = Laws.State.allQueuedTokens before) {request : BeginRequest}
    (queued : Laws.State.Queued after request) : Laws.State.Queued before request := by
  rcases queued with signal | token
  · rcases signals _ signal with old | ⟨_, _, same⟩
    · exact .inl old
    · cases same
  · exact .inr (tokens ▸ token)

/-- Nothing claims after a change that keeps the slots and the tokens and queues nothing but firings what nothing
claimed before it. -/
theorem unclaimed_unfired {before after : State} (slots : after.slots = before.slots)
    (signals : ∀ signal ∈ Laws.State.allSignals after, signal ∈ Laws.State.allSignals before ∨
      ∃ key fired, signal = .fire key fired)
    (tokens : Laws.State.allQueuedTokens after = Laws.State.allQueuedTokens before) {id : OccurrenceId}
    (free : Laws.State.Unclaimed before id) : Laws.State.Unclaimed after id := by
  have kept : ∀ signal ∈ Laws.State.allSignals after, (∀ key fired, signal ≠ .fire key fired) →
      signal ∈ Laws.State.allSignals before :=
    fun signal inside other => (signals signal inside).elim (fun old => old) fun ⟨key, fired, same⟩ =>
      absurd same (other key fired)
  obtain ⟨unqueued, uncompleted, unslotted⟩ := free
  refine ⟨fun request held => unqueued request (queued_unfired signals tokens held),
    fun leave writes rule inside => uncompleted leave writes rule (kept _ inside fun _ _ same => by cases same),
    fun slotted => unslotted ?_⟩
  rw [Laws.State.SlotCompletes] at slotted
  rw [Laws.State.SlotCompletes, ← slots]
  rcases slotted with parked | bodies | runs | ⟨scope, activity, trigger, rest⟩ | ⟨raised, origin, member, host⟩
  · exact .inl parked
  · exact .inr (.inl bodies)
  · exact .inr (.inr (.inl runs))
  · obtain ⟨leave, resume, member⟩ := rest
    exact .inr (.inr (.inr (.inl ⟨scope, activity, trigger, leave, resume,
      kept _ member (fun _ _ same => by cases same)⟩)))
  · exact .inr (.inr (.inr (.inr ⟨raised, origin, kept _ member (fun _ _ same => by cases same), host⟩)))

/-- A reservation stays beginnable through a change that adds only unbegun occurrences never issued before, and items
on such occurrences or hung on begun ones, keeping the scope occurrences' process instances. -/
theorem beginnable_grow {before after : State} {scope : ScopeOccurrenceId} {id : OccurrenceId}
    (beginnable : Laws.State.Beginnable before scope id) (issued : Laws.State.OccurrenceGrows before after)
    (occurrences : ∀ occurrence ∈ after.occurrences, occurrence ∈ before.occurrences ∨
      (¬ Laws.State.OccurrenceIssued before occurrence.id ∧ occurrence.begun = false))
    (items : ∀ item ∈ itemList after.openItems,
      (∃ old ∈ itemList before.openItems, old.id = item.id ∧ old.attachedTo = item.attachedTo) ∨
        (¬ Laws.State.OccurrenceIssued before item.id.occurrence ∧ ∀ host, item.attachedTo = some host →
          ∃ occurrence ∈ before.occurrences, occurrence.id = host ∧ occurrence.begun = true))
    (scopes : after.scopes = before.scopes) (instances : ∀ x, after.instanceOf x = before.instanceOf x) :
    Laws.State.Beginnable after scope id := by
  obtain ⟨⟨below, facts⟩, unstaged⟩ := beginnable
  refine ⟨⟨issued _ below, fun occurrence member named => ?_⟩, fun occurrence member named => ?_⟩
  · rcases occurrences occurrence member with old | ⟨fresh, _⟩
    · obtain ⟨unbegun, free, instance_, unjob⟩ := facts occurrence old named
      refine ⟨unbegun, fun item present => ?_, fun standing => ?_, unjob⟩
      · rcases items item present with ⟨older, kept, same, hung⟩ | ⟨fresh, hosts⟩
        · rw [← same, ← hung]
          exact free older kept
        · refine ⟨fun reserved => fresh (reserved ▸ below), fun attached => ?_⟩
          obtain ⟨host, present, hostNamed, begun⟩ := hosts id attached
          have := (facts host present hostNamed).1
          rw [begun] at this
          cases this
      · rw [instances, instances]
        exact instance_ (by simpa only [Laws.State.scopeIds, List.mem_map, scopes] using standing)
    · exact absurd (named ▸ below) fresh
  · rcases occurrences occurrence member with old | ⟨fresh, _⟩
    · exact unstaged occurrence old named
    · exact absurd (named ▸ below) fresh


/-- Two frames in a row are one: an occurrence the second keeps fresh of the first's issues stood before both. -/
theorem BeginFrame.trans {a b c : State} (first : BeginFrame a b) (second : BeginFrame b c) : BeginFrame a c :=
  ⟨second.scopes.trans first.scopes, fun _ inside => second.occurrences _ (first.occurrences _ inside),
    fun _ inside old => first.fresh _ (second.fresh _ inside (first.issued _ old)) old, second.slots.trans first.slots,
    first.grows.trans second.grows, first.issued.trans second.issued, fun id settled => second.settled id (first.settled id settled),
    fun scope id ready free =>
      have ⟨ready, free⟩ := first.claimable scope id ready free
      second.claimable scope id ready free, first.kept.trans second.kept⟩

theorem BeginFrame.scopeStands {before after : State} (frame : BeginFrame before after) {scope : ScopeOccurrenceId}
    (stands : ScopeStands before scope) : ScopeStands after scope := by
  obtain ⟨entry, inside, named⟩ := stands
  exact ⟨entry, frame.scopes ▸ inside, named⟩

theorem BeginFrame.entered {before after : State} (frame : BeginFrame before after) {occurrence : Occurrence}
    {scope : ScopeOccurrenceId} (entered : ScopeEntered before occurrence scope) : ScopeEntered after occurrence scope := by
  obtain ⟨entry, inside, rest⟩ := entered
  exact ⟨entry, frame.scopes ▸ inside, rest⟩

/-- A frame keeps a start reservation beginnable and unclaimed where it lies: an occurrence of its identity after the
frame stood before it, since the reservation was issued. -/
theorem BeginFrame.ready {before after : State} (frame : BeginFrame before after) {scope placed : ScopeOccurrenceId}
    {inner : Option OccurrenceId}
    (ready : ∀ id ∈ inner.toList, Laws.State.Beginnable before scope id ∧ Laws.State.Unclaimed before id ∧
      ∀ found ∈ before.occurrences, found.id = id → found.scope = placed) :
    ∀ id ∈ inner.toList, Laws.State.Beginnable after scope id ∧ Laws.State.Unclaimed after id ∧
      ∀ found ∈ after.occurrences, found.id = id → found.scope = placed := fun id inside => by
  obtain ⟨beginnable, free, lies⟩ := ready id inside
  obtain ⟨kept, unclaimed⟩ := frame.claimable scope id beginnable free
  exact ⟨kept, unclaimed, fun found present same =>
    lies found (frame.fresh found present (by rw [same]; exact beginnable.1.1)) same⟩

/-- What each hook must keep of `inv`, given what `Step` establishes before it calls the hook: the occurrence it hands
over stands (a begun occurrence, an idle scope occurrence's owner, a parked join's latest occurrence, the completing
occurrence), and an arrival's is begun, as `Step.begin` hands it over and as a parked join's offer finds it, and an
activity's, catch's or throw's is of an element the program declares no start Event of (`Step.dispatch` sends those to
`Hooks.arriveStart`) and numbered under its element's counter (it sends a Multi-Instance body to
`Hooks.enterBody`, with the header naming the body's element and the loop its envelope carries), a throw's
header naming its element (`Program.element?` finds it by that name); the item it hands over is open; the scope occurrence and occurrence a queued signal names stand (`Step.stale`, `Step.gone`), an arming's
host is begun in the scope occurrence the arming names, a compensation may end as it asks (`Laws.State.Resumable`)
and the reservation it resumes by was pending in a state that kept `inv` (`PendingIn`),
and a raise finds what its origin names and a settled host (`Laws.State.Raisable`); a throw's occurrence was begun from
a state that kept `inv`, and a raise or compensation was taken off a queue that kept it (`Laws.State.BegunFrom`,
`Laws.State.Popped`), which an invariant over the queued triggers reads (`triggersOf`); a completed occurrence's continuation runs while its scope occurrence stands;
an Event Sub-Process's start Event reservation (`ScopeEntry.inner`) is beginnable in, and lies in, the scope occurrence
its occurrence began in, and nothing claims it. The completion pipeline's hooks also keep its frame (`PipelineFrame`),
each writing within `hookWrites`, and `Hooks.leave` leaves nothing hanging on the completing occurrence. `Hooks.delivered`, a query, picks an open item.
Each field keeps `inv` under the program of the hook's context, which is the program the step runs
(`Laws.Step.inputCtx_program`). An outflow's flows are read off states that kept `src`, the invariant of the state the
completion it continues ran on: `inv` but in `Laws.Step.complete_ends`, whose continuation runs under an exemption that
state does not have. Each feature's `Laws` module proves the fields of the hooks it fills. -/
structure HookContract (hooks : Hooks) (hookWrites : PipelineWrites) (inv : Program → State → Prop)
    (src : Program → State → Prop := inv) : Prop where
  arriveStart : ∀ ctx header payload occurrence state after, inv ctx.program state →
    occurrence ∈ state.occurrences →
    occurrence.begun = true → hooks.arriveStart ctx header payload occurrence state = .ok after →
    inv ctx.program after
  /-- An Activity's entry, the first stage of `Step.activityEntry`, gets an occurrence `Step.begin` has just begun, which owns
  no scope occurrence yet (`Phases.unowned`, or `Phases.ownsListed` at a release), as every entry hook does; one
  that proceeds keeps the occurrence where it stands and enters its frame alone. Its element is no Scope. -/
  enterActivity : ∀ ctx header payload occurrence state after result, inv ctx.program state →
    occurrence ∈ state.occurrences → occurrence.begun = true → header.id = occurrence.element →
    (ctx.program.element? occurrence.element).bind (·.scope?) = none →
    Laws.Flow.OwnsNone state occurrence.id →
    hooks.enterActivity ctx header payload occurrence state = .ok (after, result) →
    inv ctx.program after ∧ (result.isSome → occurrence ∈ after.occurrences ∧ ScopeStands after occurrence.scope ∧
      Laws.Flow.OwnsFrame after occurrence.id)
  /-- An entered Activity's behaviour, the last stage, run on a state `state` that kept `inv`, the occurrence standing
  there, of the Activity handed over, of the element role and owning its frame alone. -/
  behaveActivity : ∀ ctx header payload occurrence inputs arrived state after, inv ctx.program state →
    occurrence ∈ state.occurrences →
    occurrence.begun = true → (ctx.program.element? occurrence.element).bind (·.start?) = none →
    occurrence.role = .element → Laws.Flow.OwnsFrame state occurrence.id →
    header.id = occurrence.element → (ctx.program.element? occurrence.element).bind (·.activity?) = some (header, payload) →
    hooks.behaveActivity ctx header payload occurrence inputs arrived state = .ok after → inv ctx.program after
  /-- A body's entry gets the loop its element's envelope carries (`Step.bodyLoop?`), its start the newest the draft
  holds and no running body keyed by it, since `Step.begin` has just begun it (`Phases.newest`, `Phases.unrun`); one that
  proceeds keeps the body where it stands. -/
  enterBody : ∀ ctx header envelope loop occurrence state after result, inv ctx.program state →
    occurrence ∈ state.occurrences → occurrence.begun = true → occurrence.role = .multiInstanceBody →
    header.id = occurrence.element →
    ((ctx.program.element? header.id).bind (·.envelope?)).bind (·.multiInstance) = some loop →
    state.draft.started.getLast?.map (·.occurrence) = some (Laws.State.key state occurrence) →
    Laws.Flow.Unentered state occurrence.id →
    hooks.enterBody ctx header envelope loop occurrence state = .ok (after, result) →
    inv ctx.program after ∧ (∀ scope, result = some scope → occurrence ∈ after.occurrences ∧
      ScopeStands after occurrence.scope)
  /-- A body's behaviour gets the scope occurrence its entry answered from the begun state `begun`, which kept `inv`, held the body,
  and whose draft's newest start was the body's with no running body keyed by it (`Phases.newest`, `Phases.unrun`), and
  the state `entered` that entry left, kept since by the begin's stages (`BeginFrame`). -/
  behaveBody : ∀ ctx header envelope loop occurrence scope begun entered state after, inv ctx.program state →
    occurrence ∈ state.occurrences → occurrence.begun = true → occurrence.role = .multiInstanceBody →
    header.id = occurrence.element →
    ((ctx.program.element? header.id).bind (·.envelope?)).bind (·.multiInstance) = some loop →
    inv ctx.program begun → occurrence ∈ begun.occurrences →
    begun.draft.started.getLast?.map (·.occurrence) = some (Laws.State.key begun occurrence) →
    Laws.Flow.Unentered begun occurrence.id →
    hooks.enterBody ctx header envelope loop occurrence begun = .ok (entered, some scope) → BeginFrame entered state →
    hooks.behaveBody ctx header envelope loop occurrence scope state = .ok after → inv ctx.program after
  /-- A Scope's entry gets an Event Sub-Process's start Event reservation (`ScopeEntry.inner`) beginnable in, and lying
  in, the scope occurrence its occurrence began in, which nothing claims; one that proceeds keeps the occurrence, and
  the scope occurrence it entered stands, owned by the occurrence, of the Scope's element, below the occurrence's scope
  occurrence and no called root, the reservation beginnable in it and still unclaimed. -/
  enterSubProcess : ∀ ctx header payload occurrence entry state after result, inv ctx.program state →
    occurrence ∈ state.occurrences → occurrence.begun = true → header.id = occurrence.element →
    Laws.Flow.OwnsNone state occurrence.id →
    (∀ id ∈ entry.inner.toList, Laws.State.Beginnable state occurrence.scope id ∧ Laws.State.Unclaimed state id ∧
      ∀ found ∈ state.occurrences, found.id = id → found.scope = occurrence.scope) →
    hooks.enterSubProcess ctx header payload occurrence entry state = .ok (after, result) →
    inv ctx.program after ∧ ∀ scope, result = some scope → occurrence ∈ after.occurrences ∧
      ScopeStands after occurrence.scope ∧ ScopeEntered after occurrence scope ∧
      ∀ id ∈ entry.inner.toList, Laws.State.Beginnable after scope id ∧ Laws.State.Unclaimed after id ∧
        ∀ found ∈ after.occurrences, found.id = id → found.scope = occurrence.scope
  /-- A Scope's behaviour gets an occurrence that stands, of the element role, never a loop's body, the scope occurrence its entry
  entered (`ScopeEntered`) and the start reservation still
  beginnable in it and unclaimed, as the begin's stages since kept them (`BeginFrame`). -/
  behaveSubProcess : ∀ ctx header payload occurrence entry scope state after, inv ctx.program state →
    header.id = occurrence.element → occurrence ∈ state.occurrences → occurrence.role = .element →
    ScopeEntered state occurrence scope →
    (∀ id ∈ entry.inner.toList, Laws.State.Beginnable state scope id ∧ Laws.State.Unclaimed state id ∧
      ∀ found ∈ state.occurrences, found.id = id → found.scope = occurrence.scope) →
    hooks.behaveSubProcess ctx header payload entry scope state = .ok after → inv ctx.program after
  /-- The opening, inside a begin (R-69's stage 2), of what a begun occurrence's element and entry leave it to open: anchored
  by the begun host and the scope occurrence it entered, both standing, never by a queued opening; it keeps the begin's
  frame (`BeginFrame`) and what an evaluation reads (`Laws.State.ReadsKept`), so the behaviour reads what the entry read. -/
  openBegun : ∀ ctx (host : Occurrence) boundaries opened state after, inv ctx.program state →
    host ∈ state.occurrences → host.begun = true → ScopeStands state host.scope →
    Opens ctx.program host state boundaries opened →
    hooks.openBegun ctx host boundaries opened state = .ok after →
      inv ctx.program after ∧ BeginFrame state after ∧ Laws.State.ReadsKept state after
  /-- The opening of an Activity's own Timers, stage 2's last part: anchored by the begun Activity, which stands. -/
  openTimers : ∀ ctx header payload (occurrence : Occurrence) state after, inv ctx.program state →
    occurrence ∈ state.occurrences → occurrence.begun = true → ScopeStands state occurrence.scope →
    (ctx.program.element? occurrence.element).bind (·.activity?) = some (header, payload) →
    hooks.openTimers ctx payload occurrence state = .ok after →
      inv ctx.program after ∧ BeginFrame state after ∧ Laws.State.ReadsKept state after
  /-- The first evaluation of the Conditionals a begin opened (stage 4b), or the offer of a completion's end-listener
  writes: it reads the items off the state, so it keeps `inv`, the begin's frame, every item and what an evaluation
  reads from any state that keeps `inv`. -/
  evaluateBegun : ∀ ctx host boundaries opened writes state after interrupted, inv ctx.program state →
    hooks.evaluateBegun ctx host boundaries opened writes state = .ok (after, interrupted) →
    inv ctx.program after ∧ BeginFrame state after ∧ Hung state after ∧ Laws.State.ReadsKept state after
  /-- The offer of a take's listener writes (`Step.takeFlow`): it reads the items off the state, so it keeps `inv` and
  the begin's frame. -/
  evaluateTaken : ∀ ctx scope writes state after interrupted, inv ctx.program state →
    hooks.evaluateTaken ctx scope writes state = .ok (after, interrupted) → inv ctx.program after ∧ BeginFrame state after
  /-- An instance root's first evaluation in the instance-start unit (`Step.openInstance`). -/
  evaluateRoot : ∀ ctx root state after interrupted, inv ctx.program state →
    hooks.evaluateRoot ctx root state = .ok (after, interrupted) → inv ctx.program after ∧ BeginFrame state after
  /-- What a start stood as a job writes is read with the clock moved at most (`Step.standRoot`). -/
  startValues : ∀ ctx payload trigger state after values,
    hooks.startValues ctx payload trigger state = .ok (after, values) → ∃ atMs, after = { state with logicalTimeMs := atMs }
  /-- The opening of the root's Event Sub-Process starts ahead of the start's job, anchored by the root, which stands. -/
  openRoot : ∀ ctx state after, inv ctx.program state → ScopeStands state State.root →
    hooks.openRoot ctx state = .ok after → inv ctx.program after ∧ BeginFrame state after
  arriveGateway : ∀ ctx header payload occurrence state after, inv ctx.program state →
    occurrence ∈ state.occurrences → occurrence.begun = true → Laws.Flow.GatewayOf ctx.program state occurrence header payload →
    hooks.arriveGateway ctx header payload occurrence state = .ok after → inv ctx.program after
  /-- An Event's frame, entered by its begin's entry for the occurrence just begun, which stands after it: what a throw's
  trigger reads is kept (`Laws.State.StagesKept`). -/
  enterEvent : ∀ ctx header payload occurrence state after, inv ctx.program state → occurrence ∈ state.occurrences →
    occurrence.begun = true → header.id = occurrence.element →
    (ctx.program.element? occurrence.element).bind (·.scope?) = none → Laws.Flow.OwnsNone state occurrence.id →
    hooks.enterEvent ctx header payload occurrence state = .ok after →
    inv ctx.program after ∧ occurrence ∈ after.occurrences ∧ Laws.State.StagesKept state after
  /-- A catch Event's own item, opened by its begin's entry for the occurrence just begun, which stands after it. -/
  openCatch : ∀ ctx subscription occurrence state after, inv ctx.program state →
    occurrence ∈ state.occurrences →
    occurrence.begun = true → (ctx.program.element? occurrence.element).bind (·.start?) = none →
    occurrence.role = .element → Laws.IL.Reservable ctx.program occurrence.element →
    (((ctx.program.element? occurrence.element).bind (·.event?)).bind (·.2.catch?)).isSome = true →
    hooks.openCatch ctx subscription occurrence state = .ok after →
    inv ctx.program after ∧ occurrence ∈ after.occurrences ∧ after.scopes = state.scopes
  behaveCatch : ∀ ctx occurrence state after, inv ctx.program state →
    hooks.behaveCatch ctx occurrence state = .ok after → inv ctx.program after
  /-- A throw's occurrence arrives begun from a state that kept `inv`, its begin's stages since kept
  (`Laws.State.BegunFrom`), with the Event's own record and throw, as `Step.eventEntry` reads them. -/
  arriveThrow : ∀ ctx header payload thrown occurrence state after, inv ctx.program state →
    occurrence ∈ state.occurrences → occurrence.begun = true →
    (ctx.program.element? occurrence.element).bind (·.start?) = none → occurrence.role = .element →
    header.id = occurrence.element → (ctx.program.element? occurrence.element).bind (·.event?) = some (header, payload) →
    payload.throw? = some thrown → Laws.State.BegunFrom (inv ctx.program) state occurrence →
    hooks.arriveThrow ctx header payload thrown occurrence state = .ok after → inv ctx.program after
  arriveLink : ∀ ctx header payload occurrence state after, inv ctx.program state → occurrence ∈ state.occurrences →
    occurrence.begun = true → (∃ element, ctx.program.element? occurrence.element = some element ∧
      element.header = header) →
    hooks.arriveLink ctx header payload occurrence state = .ok after → inv ctx.program after
  completeScope : ∀ ctx header payload scope occurrence state after, inv ctx.program state → scope ∈ state.scopes →
    occurrence ∈ state.occurrences → scope.occurrence = some occurrence.id →
    hooks.completeScope ctx header payload scope occurrence state = .ok after → inv ctx.program after
  completeCall : ∀ ctx header payload scope occurrence state after, inv ctx.program state → scope ∈ state.scopes →
    occurrence ∈ state.occurrences → scope.occurrence = some occurrence.id →
    hooks.completeCall ctx header payload scope occurrence state = .ok after → inv ctx.program after
  completeBody : ∀ ctx header envelope loop occurrence state after, inv ctx.program state →
    occurrence ∈ state.occurrences →
    hooks.completeBody ctx header envelope loop occurrence state = .ok after → inv ctx.program after
  /-- A task command, effect result, incident retry or Activity delivery addresses an item of an Activity, or one that
  waits for an effect or an incident, as `Step` finds it. -/
  completeUserTask : ∀ ctx header payload item values state after, inv ctx.program state → item ∈ itemList state.openItems →
    item.kind.view.userTask.isSome = true →
    (ctx.program.element? item.element).bind (·.activity?) = some (header, payload) → hooks.completeUserTask ctx header payload item values state = .ok after → inv ctx.program after
  updateUserTask : ∀ ctx item task update state after, inv ctx.program state → item ∈ itemList state.openItems →
    item.kind.view.userTask = some task → hooks.updateUserTask ctx item task update state = .ok after →
    inv ctx.program after
  effectResult : ∀ ctx item outcome state after, inv ctx.program state → item ∈ itemList state.openItems →
    item.kind.view.effect.isSome = true → hooks.effectResult ctx item outcome state = .ok after → inv ctx.program after
  retryIncident : ∀ ctx item detail state after, inv ctx.program state → item ∈ itemList state.openItems →
    item.kind.view.incident = some detail → hooks.retryIncident ctx item detail state = .ok after → inv ctx.program after
  cancelIncidentProcess : ∀ ctx state after, inv ctx.program state →
    hooks.cancelIncidentProcess ctx state = .ok after → inv ctx.program after
  setJobRetries : ∀ ctx item retries failed state after, inv ctx.program state → item ∈ itemList state.openItems →
    hooks.setJobRetries ctx item retries failed state = .ok after → inv ctx.program after
  triggerActivity : ∀ ctx header payload item fired state after, inv ctx.program state → item ∈ itemList state.openItems →
    (ctx.program.element? item.element).bind (·.activity?) = some (header, payload) → hooks.triggerActivity ctx header payload item fired state = .ok after → inv ctx.program after
  /-- A firing `Step.fireItem` hands on; a job's only as its input's first work (R-01), which `Step.step`'s `timerFire`
  gives and no queued firing reaches (`Laws.State.QueueSound.fires`). -/
  trigger : ∀ ctx item fired state after, inv ctx.program state → item ∈ itemList state.openItems →
    (∀ at_, fired = .timer at_ → Laws.State.InputStart state) → hooks.trigger ctx item fired state = .ok after → inv ctx.program after
  /-- A raise finds what its origin names and a settled host, as the closure takes it off a queue that kept `inv`. -/
  raise : ∀ ctx event origin state after carried, inv ctx.program state → Laws.State.Raisable ctx.program state origin →
    (∀ host, origin.host = some host → Laws.State.Settled state host) →
    Laws.State.Popped (inv ctx.program) (.raise event origin) state → hooks.raise ctx event origin state = .ok (after, carried) →
    inv ctx.program after
  /-- A compensation is taken off a queue that kept `inv`. -/
  compensate : ∀ ctx scope activity trigger leave resume state after, inv ctx.program state → ScopeStands state scope →
    (∀ next, resume = some next → Laws.State.Resumable state next) →
    (∀ element at_ resumed, resume = some (.occur element at_ resumed) →
      PendingIn (inv ctx.program) element) →
    Laws.State.ExitsFrom state scope resume →
    Laws.State.Popped (inv ctx.program) (.compensate scope activity trigger leave resume) state →
    hooks.compensate ctx scope activity trigger leave resume state = .ok after → inv ctx.program after
  /-- A readiness signal is taken off a queue that kept `inv`, so an invariant over the queued readiness work reads
  what that queue said of the work it runs (#196 L1b). -/
  compensationReady : ∀ ctx scope trigger ordinal state after, inv ctx.program state → ScopeStands state scope →
    Laws.State.Popped (inv ctx.program) (.compensationReady scope trigger ordinal) state →
    hooks.compensationReady ctx scope trigger ordinal state = .ok after → inv ctx.program after
  leave : ∀ ctx occurrence state after, inv ctx.program state → occurrence ∈ state.occurrences →
    hooks.leave ctx occurrence state = .ok after →
    inv ctx.program after ∧ PipelineFrame hookWrites state after ∧
      ∀ item ∈ itemList after.openItems, item.attachedTo ≠ some occurrence.id
  /-- The end listeners of a begun occurrence: their writes keep the begin's frame and every item; a raise ends the run. -/
  listen : ∀ ctx occurrence leave carried state after outcome, inv ctx.program state → occurrence ∈ state.occurrences →
    occurrence.begun = true → hooks.listen ctx occurrence leave carried state = .ok (after, outcome) →
    inv ctx.program after ∧ (outcome ≠ .raised → BeginFrame state after ∧ Hung state after)
  /-- The take listeners of a flow whose token the closure took off a queue that kept `inv`, before it reaches its
  target: their writes keep the begin's frame; a raise ends the arrival. -/
  take : ∀ ctx flow scope source target state after outcome, inv ctx.program state → ScopeStands state scope →
    ctx.program.target? flow = some target → TakenFlow (inv ctx.program) ctx.program flow scope source state →
    hooks.take ctx flow scope source state = .ok (after, outcome) →
    inv ctx.program after ∧ (outcome ≠ .raised → BeginFrame state after)
  writeOutputs : ∀ ctx scope writes writer state after, inv ctx.program state → ScopeStands state scope →
    hooks.writeOutputs ctx scope writes writer state = .ok after → inv ctx.program after ∧ PipelineFrame hookWrites state after
  /-- A write keeps a begin's frame: an Event Sub-Process start's values are written between its entry and its
  behaviour (`Step.writeStart`, R-69's D5). -/
  writeFrame : ∀ ctx scope writes writer state after,
    hooks.writeOutputs ctx scope writes writer state = .ok after → BeginFrame state after
  removeVariables : ∀ ctx scope names source state after, inv ctx.program state → ScopeStands state scope →
    hooks.removeVariables ctx scope names source state = .ok after → inv ctx.program after
  completed : ∀ ctx occurrence state after, inv ctx.program state → occurrence ∈ state.occurrences →
    hooks.completed ctx occurrence state = .ok after → inv ctx.program after ∧ PipelineFrame hookWrites state after
  /-- A continuation by flows: `Step.continueAfter`, the one caller, hands no raised leave and only an
  occurrence that continues by its flows, never a loop's instance or a handler (`Laws.Step.continueAfter_ok`). -/
  outflow : ∀ ctx occurrence leave state after, inv ctx.program state → ScopeStands state occurrence.scope →
    leave ≠ .raised → occurrence.continuation = .flow → Laws.Flow.LeavesFrom (src ctx.program) ctx.program state occurrence leave →
    hooks.outflow ctx occurrence leave state = .ok after → inv ctx.program after
  /-- A token's arrival at an element that stands its `asyncBefore` as a job, in a scope occurrence that stands
  (`Step.requireScope`), by a flow that ends at the element (`Step.arrive`), or by none. -/
  standBefore : ∀ ctx element incoming scope state after, inv ctx.program state → ScopeStands state scope →
    (∀ flow, incoming = some flow → ctx.program.target? flow = some element) →
    hooks.standBefore ctx element incoming scope state = .ok after → inv ctx.program after
  instanceCompleted : ∀ ctx body occurrence writes state after, inv ctx.program state →
    ScopeStands state occurrence.scope →
    hooks.instanceCompleted ctx body occurrence writes .counted state = .ok after → inv ctx.program after
  instanceEnded : ∀ ctx body occurrence state after, inv ctx.program state → ScopeStands state occurrence.scope →
    hooks.instanceEnded ctx body occurrence state = .ok after → inv ctx.program after
  handlerCompleted : ∀ ctx occurrence state after, inv ctx.program state → ScopeStands state occurrence.scope →
    hooks.handlerCompleted ctx occurrence state = .ok after → inv ctx.program after
  handlerEnded : ∀ ctx occurrence state after, inv ctx.program state → ScopeStands state occurrence.scope →
    hooks.handlerEnded ctx occurrence state = .ok after → inv ctx.program after
  cancelled : ∀ ctx occurrence state after, inv ctx.program state →
    hooks.cancelled ctx occurrence state = .ok after → inv ctx.program after
  /-- A process's listeners at an instance root: before its first evaluation (`Step.openInstance`) and after a stopping
  micro-step's cancelled end listeners (`Step.processEnd`). -/
  processListen : ∀ ctx event root state after, inv ctx.program state →
    hooks.processListen ctx event root state = .ok after → inv ctx.program after ∧ BeginFrame state after
  written : ∀ ctx writes state after, inv ctx.program state → hooks.written ctx writes state = .ok after →
    inv ctx.program after
  /-- `Hooks.written` keeps a begin's frame and every issued identity (`Step.offerBegun`). -/
  writtenFrame : ∀ ctx writes state after, hooks.written ctx writes state = .ok after →
    BeginFrame state after
  delivered : ∀ ctx data state item fired, hooks.delivered ctx data state = .ok (item, fired) → item ∈ itemList state.openItems
  /-- `Hooks.select`, a query, keeps a completion's leave or picks flows the occurrence's element lists. -/
  select : ∀ ctx occurrence leave state chosen, hooks.select ctx occurrence leave state = .ok chosen →
    chosen = leave ∨ ∃ flows, chosen = .flows flows ∧ ∀ flow ∈ flows, Laws.Flow.Lists ctx.program occurrence.element flow

/-- What holds of a closure between its micro-steps (DC12): the issuer is the seed's root unit, the issue table holds
no issue of it, and that unit has no transition. -/
structure Between (s : State) : Prop where
  untabled : ∀ index, s.issued[Issue.fresh s.issuing index]? = none
  seed : s.transitions.contains (.ofRoot .seed) = false
  seeded : s.issuing = .ofRoot .seed

/-- A micro-step's signal leaves the running batch without its readiness work: `Step.absorb` takes off only the sole
completion it runs, never a compensation run's readiness work. -/
structure Unqueues (state : State) (signals : List Signal) : Prop where
  sublist : signals.Sublist state.batchSignals
  kept : ∀ scope trigger ordinal, Signal.compensationReady scope trigger ordinal ∈ state.batchSignals →
    Signal.compensationReady scope trigger ordinal ∈ signals

/-- What each phase `Step` runs itself in a micro-step's body, before `Step.conclude`, must keep of `inv`, and what the
closure reads of `inv`: the arming a queued signal asks for names issued identities, so one that `Step.stale` lets run
finds them standing, and a host that stands begun in the scope occurrence it names; a queued begin is `Admitted` once it
leaves the queue, and a queued completion completes no reservation a queued begin names; and a queued instance end
records a failure exactly when it fails. Each clause reads a queued signal or token whichever the closure takes, but a
begin's, which reads where its request was taken under `pick` (`BeginOrigin`). The state operations' obligations are
`Laws.State`'s. The phases only the completion pipeline runs are apart (`PipelinePhases`), and so is the reset that
starts an input (`Laws.Step.running_keeps`): an invariant that counts an input's end facts holds across the pipeline
only as a unit and from the input's start only (`Kernel.Laws.Step.Ends`), and so is ordering the journal at the input's
end (`Phases`): an invariant that reads the order of the journal's facts cannot hold both before and after it. -/
structure BodyPhases (inv : Program → State → Prop) (pick : Pick := .free) : Prop where
  clock : ∀ program state atMs, inv program state → inv program { state with logicalTimeMs := atMs }
  /-- A stage or a raise marks the micro-step's writes it offered or carries (`Draft.offered`). -/
  offered : ∀ program state count, inv program state →
    inv program { state with draft := { state.draft with offered := count } }
  /-- Signals leave the running batch: a micro-step's sole completion that `Step.absorb` runs. -/
  dequeue : ∀ program state signals, inv program state → Unqueues state signals →
    inv program { state with batchSignals := signals }
  /-- The closure's next signal leaves the queue, under the unit that runs it. -/
  unqueue : ∀ program state unit, state.issuing = unit → inv program state →
    inv program { state with queuedSignals := state.queuedSignals.erase unit }
  /-- The closure's next token leaves the queue, under the unit that moves it. -/
  untoken : ∀ program state unit, state.issuing = unit → inv program state →
    inv program (state.takeToken unit)
  /-- A variable command queues its write or its removal. -/
  queueWrite : ∀ program state scope writes writer, inv program state →
    inv program (state.signal (.write scope writes writer))
  queueRemove : ∀ program state scope names source, inv program state →
    inv program (state.signal (.remove scope names source))
  /-- A firing the closure takes off its queue is no Timer's (`Laws.State.QueueSound.fires`): a job fires only as its
  input's first work (R-01). -/
  fireUntimed : ∀ program state key fired, inv program state → Signal.fire key fired ∈ Laws.State.allSignals state →
    ∀ at_, fired ≠ .timer at_
  /-- A micro-step's writes queue the releases they may make (`Step.queueReleases`). -/
  queueRelease : ∀ program state occurrence, inv program state → inv program (state.signal (.release occurrence))
  /-- A release takes its occurrence's held entry off (`State.takeHeld`) before the arrival runs again. -/
  takeHeld : ∀ program state id, inv program state → inv program (state.takeHeld id)
  /-- A held Event Sub-Process keeps its start's values for its release (`State.holdWrites`, R-24). -/
  holdWrites : ∀ program state id writes, inv program state → inv program (state.holdWrites id writes)
  /-- A release that proceeds records its occurrence's activation (`Step.recordActivation`). -/
  recordActivation : ∀ program state occurrence, inv program state → inv program (recordActivation state occurrence)
  /-- An occurrence the owner index lists as owning nothing owns no scope occurrence: what a release reads of
  `State.ownedBy` (`Step.releaseHeld`). -/
  ownsListed : ∀ program state id, inv program state → state.ownedBy id = [] → ∀ scope ∈ state.scopes, scope.occurrence ≠ some id
  endRecorded : ∀ program state status failure, inv program state → Signal.endInstance status failure ∈ Laws.State.allSignals state →
    (failure.isSome = true ↔ status = .failed)
  /-- A queued signal or token, a begin, may begin once it leaves the queue, whichever the closure takes. -/
  admittedSignal : ∀ program state unit request, inv program state →
    state.queuedSignals[unit]? = some (.begin request) →
    Admitted { state with queuedSignals := state.queuedSignals.erase unit } request
  admittedToken : ∀ program state request popped, inv program state →
    TokenTaken .free program state (.begin request) popped → Admitted popped request
  completeQueued : ∀ program state id leave writes rule, inv program state →
    Signal.complete id leave writes rule ∈ Laws.State.allSignals state →
    (∀ request, Laws.State.Queued state request → id ∉ Laws.State.names request) ∧
      ∀ occurrence ∈ state.occurrences, occurrence.id = id → ¬ Laws.State.StagedInstance occurrence
  /-- A queued signal, a compensation, may end as it asks once it leaves the queue, an Error exit's re-raise from a
  level naming its owner (`Laws.State.ExitLevel`). -/
  resumable : ∀ program state scope activity trigger leave resume unit, inv program state →
    state.queuedSignals[unit]? = some (.compensate scope activity trigger leave (some resume)) →
    Laws.State.Resumable { state with queuedSignals := state.queuedSignals.erase unit } resume ∧
      ∀ code message decided, resume = .raise code message decided →
        Laws.State.ExitLevel { state with queuedSignals := state.queuedSignals.erase unit } scope
  /-- A queued signal, a raise, finds what its origin names and a settled host once it leaves the queue. -/
  raisable : ∀ program state raised origin unit, inv program state →
    state.queuedSignals[unit]? = some (.raise raised origin) →
    Laws.State.Raisable program { state with queuedSignals := state.queuedSignals.erase unit } origin ∧
      ∀ host, origin.host = some host → Laws.State.Settled { state with queuedSignals := state.queuedSignals.erase unit } host
  /-- An occurrence's scope occurrence stands. -/
  housed : ∀ program state occurrence, inv program state → occurrence ∈ state.occurrences →
    ScopeStands state occurrence.scope
  /-- Every occurrence was issued, so a reservation's key names it alone. -/
  issued : ∀ program state occurrence, inv program state → occurrence ∈ state.occurrences →
    Laws.State.OccurrenceIssued state occurrence.id
  /-- Each open item is under its own key, so an occurrence's items are one key range (`State.closeOwnItems`). -/
  keyed : ∀ program state, inv program state → Laws.State.KeyedBy state.openItems
  /-- The issue table holds none of the running unit's next issues (DC12), so a reservation's fresh key is unissued. -/
  issuer : ∀ program state, inv program state → Laws.State.IssuerFresh state
  /-- An occurrence numbered as a Multi-Instance body is of an element with a Multi-Instance envelope, so a dispatch
  hands every other hook an occurrence of the element role (`Laws.Step.dispatch_unstarted`). -/
  bodied : ∀ program state occurrence, inv program state → occurrence ∈ state.occurrences →
    occurrence.role = .multiInstanceBody →
      (((program.element? occurrence.element).bind (·.envelope?)).bind (·.multiInstance)).isSome = true
  /-- `State.beginOccurrence` journals the start of the occurrence it begins as the draft's newest
  (`Laws.State.Begins.started`). -/
  newest : ∀ program state request role sourceType, inv program state →
    (state.beginOccurrence request role sourceType).1.draft.started.getLast?.map (·.occurrence) =
      some (Laws.State.key (state.beginOccurrence request role sourceType).1 (state.beginOccurrence request role sourceType).2)
  /-- `State.beginOccurrence` of an admitted request in a scope occurrence that stands begins an occurrence no running
  Multi-Instance body is keyed by: a fresh one is issued there under a key never issued, and a reservation is one no
  slot completes (`Laws.State.Unclaimed`). -/
  unrun : ∀ program state request role sourceType, inv program state → ScopeStands state request.scope →
    Admitted state request →
    ∀ run ∈ (state.beginOccurrence request role sourceType).1.slots.multiInstances,
      run.occurrence ≠ (state.beginOccurrence request role sourceType).2.id
  /-- `State.beginOccurrence` of an admitted request in a scope occurrence that stands begins an occurrence that owns no
  scope occurrence: a fresh one is issued there under a key never issued, and a reservation is unbegun, while only a
  begun occurrence owns one (`Laws.State.Owned`). -/
  unowned : ∀ program state request role sourceType, inv program state → ScopeStands state request.scope →
    Admitted state request →
    ∀ scope ∈ (state.beginOccurrence request role sourceType).1.scopes,
      scope.occurrence ≠ some (state.beginOccurrence request role sourceType).2.id
  /-- An occurrence parked at a join is begun while it stands, so a join offered again hands over a begun one. -/
  parkedBegun : ∀ program state waiting occurrence, inv program state → waiting ∈ state.slots.parked →
    occurrence ∈ state.occurrences →
    occurrence.id = waiting.occurrence → occurrence.begun = true
  /-- `Step.endInstance` under any position order, with a failure exactly when the instance fails. -/
  endInstance : ∀ program le state status failure, inv program state → (failure.isSome = true ↔ status = .failed) →
    inv program (endInstance le status failure state)
  /-- `State.beginOccurrence` of an admitted request, in a scope occurrence that stands (`Step.requireScope`); the
  request's start Event reservation stays beginnable, unclaimed and placed in the scope occurrence its begun occurrence
  runs in. The role is the request's (`Step.roleOf`): an Event's occurrence numbers under its element's counter
  (`Laws.Step.roleOf_event`), and a body only an element with a Multi-Instance envelope's (`Laws.Step.roleOf_body`); and
  the request is fresh or was queued and taken under `pick` (`BeginOrigin`). -/
  begin : ∀ program state request role sourceType, inv program state → ScopeStands state request.scope →
    Admitted state request → (((program.element? request.element).bind (·.event?)).isSome = true → role = .element) →
    (role = .multiInstanceBody →
      (((program.element? request.element).bind (·.envelope?)).bind (·.multiInstance)).isSome = true) →
    role = roleOf program request → BeginOrigin pick inv program state request →
    inv program (state.beginOccurrence request role sourceType).1 ∧ ∀ id ∈ request.inner.toList,
      Laws.State.Beginnable (state.beginOccurrence request role sourceType).1
        (state.beginOccurrence request role sourceType).2.scope id ∧
      Laws.State.Unclaimed (state.beginOccurrence request role sourceType).1 id ∧
      ∀ found ∈ (state.beginOccurrence request role sourceType).1.occurrences, found.id = id →
        found.scope = (state.beginOccurrence request role sourceType).2.scope
  /-- `State.reserve` for `Signal.occur`, in a scope occurrence that stands, of an element the signal reserved in a
  state that kept `inv`, taken off a queue that kept it; nothing queued names the reservation. -/
  reserve : ∀ program state element scope, inv program state → ScopeStands state scope →
    PendingIn (inv program) element →
    (∃ leave writes rule offers, Laws.State.Popped (inv program) (.occur element scope leave writes rule offers) state) →
    inv program (state.reserve element scope).1 ∧
    ∀ request, Laws.State.Queued (state.reserve element scope).1 request →
      (state.reserve element scope).2.id ∉ Laws.State.names request
  /-- A cancellation taken off a queue that kept `inv` (`Laws.State.Popped`), which an invariant over what a queued
  cancellation may name reads (`Laws.Step.cancel_parkedSound`). -/
  cancel : ∀ program le state id, inv program state → Laws.State.Popped (inv program) (.cancel id) state →
    inv program (state.cancelOccurrence le id)

/-- An origin under `settle` is one under any pick: `Step.settle`'s order takes queued work every pick may take. -/
theorem BeginOrigin.ofSettle {pick : Pick} {inv : Program → State → Prop} {program : Program} {state : State}
    {request : BeginRequest} (origin : BeginOrigin .settle inv program state request) :
    BeginOrigin pick inv program state request := by
  cases pick with
  | settle => exact origin
  | free => exact origin.free

/-- Phases under any pick hold under `settle`. -/
theorem BodyPhases.settle {inv : Program → State → Prop} {pick : Pick} (phases : BodyPhases inv pick) :
    BodyPhases inv .settle :=
  { phases with
    begin := fun program state request role sourceType holds stands admitted roled bodied assigned origin =>
      phases.begin program state request role sourceType holds stands admitted roled bodied assigned origin.ofSettle }

/-- `BodyPhases` and what `Step.conclude` does once a micro-step's body has run: journal the draft and move the batches.
Apart, so a micro-step's body is known to journal nothing (`Laws.Step.closureStep_concludes`), which an invariant that
reads which unit journalled a transition needs (`Kernel.Proofs.MultiInstance.Begins`). -/
structure ClosurePhases (inv : Program → State → Prop) : Prop extends BodyPhases inv where
  /-- `Step.conclude` journals the draft as the transition of a unit the closure has not run (DC4), and empties it
  and the write log. -/
  journal : ∀ program state unit (transition : Transition), inv program state → state.transitions[unit]? = none →
    transition.started = state.draft.started → transition.ended = state.draft.ended →
    inv program { state with transitions := state.transitions.insert unit transition, offerRounds := state.offerCounted unit, draft := {}, writes := [] }
  /-- `Step.conclude` moves the micro-step's batches under its unit key, which it journalled first, or the seed's at an
  instance start, a body's finish or a run's readiness under its root (`queueBatch`). -/
  queueBatch : ∀ program state unit grouped, GroupsRoots state grouped → GroupsQueued state grouped →
    Laws.State.Journalled state unit → inv program state →
    inv program (state.queueBatch unit grouped)
  /-- `Step.microStep` makes its unit the issuer before the body runs (DC12): a unit the closure has not run and not the
  seed's, from a state `Between` micro-steps, whose issuer is the seed's and holds no issue. -/
  enterUnit : ∀ program state unit, inv program state → state.transitions.contains unit = false →
    unit ≠ .ofRoot .seed → Between state → inv program { state with issuing := unit, issueNext := 0 }
  /-- `Step.conclude` makes the seed the issuer again once the issuer's transition is journalled (DC12), while the issue
  table holds no issue of the seed's. -/
  leaveUnit : ∀ program state, inv program state → state.transitions.contains state.issuing = true →
    (∀ index, state.issued[Issue.fresh (.ofRoot .seed) index]? = none) →
    inv program { state with issuing := .ofRoot .seed, issueNext := 0 }
  /-- `Step.settle` empties the reach reports before each micro-step (`Laws.Step.Unreported`). -/
  unreport : ∀ program state, inv program state → inv program { state with reporting := [] }

/-- The phases of `ClosurePhases` and ordering the journal once the closure has settled (`Step.orderJournal`): what
`Laws.Step.running_keeps` needs for an invariant of the committed state, while `Laws.Step.running_settles` gives the
settled state before the ordering. The ordering compacts the closure's issues onto the counters of the state the
closure started from (`start`, DC12), which the settled state's counters never exceed (`CountersFrom`). -/
structure Phases (inv : Program → State → Prop) : Prop extends ClosurePhases inv where
  runOrder : ∀ program start state log, inv program state → Laws.State.CountersFrom start state →
    state.batchSignals = [] ∧ state.batchTokens = [] ∧ state.batchIntents = [] →
    (keys : ∀ occurrence ∈ state.occurrences, occurrence.id.scope = occurrence.scope) → ∀ after,
    orderJournal program.options.branchSchedule start (.ok (state, log)) = .ok after → inv program after

/-- Where the occurrence `id` a completion pipeline runs on comes from: a `Signal.complete` of it that the closure took
off a state that kept `inv`, changing only that state's signals (`Step.dispatchSignal`, `Step.absorb`), or the
reservation a `Signal.occur` makes in a state that kept `inv`, in a scope occurrence that stands, the `Signal.occur`
taken off a queue that kept `inv` (`Laws.State.Popped`). An invariant that the removal of the occurrence's record must
keep reads what that queue or that fresh key says of it (`Laws.Step.complete_parkedSound`). The popped `Signal.occur` is
what places the fresh reservation: placement design E's queued-completion clause takes it (#379), after K5b. -/
def CompletionFrom (inv : State → Prop) (state : State) (id : OccurrenceId) : Prop :=
  (∃ held, inv held ∧ (∃ leave writes rule, Signal.complete id leave writes rule ∈ Laws.State.allSignals held) ∧
    ∃ queued batch, state = { held with queuedSignals := queued, batchSignals := batch }) ∨
  ∃ held element scope, inv held ∧ ScopeStands held scope ∧ (held.reserve element scope).1 = state ∧
    (held.reserve element scope).2.id = id ∧
    ∃ leave writes rule offers, Laws.State.Popped inv (.occur element scope leave writes rule offers) held

/-- A completion's origin from states that keep `inv` is one from states that keep what `inv` implies. -/
theorem CompletionFrom.mono {inv weaker : State → Prop} (implies : ∀ s, inv s → weaker s) {state : State}
    {id : OccurrenceId} (origin : CompletionFrom inv state id) : CompletionFrom weaker state id := by
  rcases origin with ⟨held, holds, queued, kept⟩ | ⟨held, element, scope, facts⟩
  · exact .inl ⟨held, implies _ holds, queued, kept⟩
  · exact .inr ⟨held, element, scope, implies _ facts.1, facts.2.imp_right <| And.imp_right <| And.imp_right
      fun ⟨leave, writes, rule, rest⟩ => ⟨leave, writes, rule, rest.imp fun _ popped => popped.imp implies⟩⟩

/-- What the completion pipeline's own phases must keep of `inv` (`Step.complete`): starting the completing reservation
and closing its items, removing its record and journalling its end. -/
structure PipelinePhases (inv : Program → State → Prop) : Prop where
  /-- `State.startReserved` of an occurrence no queued begin names, which the completion pipeline starts, then
  `State.closeOwnItems` of it, which closes what waited for it. The completion's origin (`CompletionFrom`) is part of the
  phase, because the started state no longer holds the signal that named the occurrence: placement design E's
  queued-completion clause takes it (#379), after K5b, to exclude a start reserved one level below. -/
  startReserved : ∀ program state occurrence sourceType, inv program state → occurrence ∈ state.occurrences →
    Laws.State.Completable state occurrence → CompletionFrom (inv program) state occurrence.id →
    inv program ((state.startReserved occurrence sourceType).1.closeOwnItems occurrence.id)
  /-- `State.removeOccurrence` of an occurrence on which nothing waits or hangs; its scope occurrence stays. -/
  removeOccurrence : ∀ program le state occurrence, inv program state → occurrence ∈ state.occurrences →
    (∀ item ∈ itemList state.openItems, item.id.occurrence ≠ occurrence.id ∧ item.attachedTo ≠ some occurrence.id) →
    inv program (state.removeOccurrence le occurrence.id) ∧ ScopeStands (state.removeOccurrence le occurrence.id) occurrence.scope
  recordEnd : ∀ program state key terminal, inv program state → inv program (state.recordEnd key terminal)

/-- The completion pipeline keeps `inv`, from a state in which no queued begin names the completing occurrence and
which says where it comes from (`Laws.Flow.LeavesFrom`, `CompletionFrom`):
`Laws.Step.complete_keeps` gives it from the hook contract, `Phases` and `PipelinePhases`, and the walk of
`Laws.Step.Keeps` takes it as a premise. -/
def PipelineKeeps (hooks : Hooks) (inv : Program → State → Prop) : Prop :=
  ∀ (ctx : Ctx) (id : OccurrenceId) (leave : Leave) (writes : Outputs) (rule : WriteRule) (offers : List WriteEvent)
    (state after : State),
    inv ctx.program state → (∀ request, Laws.State.Queued state request → id ∉ Laws.State.names request) →
    (∀ occurrence ∈ state.occurrences, occurrence.id = id → ¬ Laws.State.StagedInstance occurrence) →
    (∀ occurrence ∈ state.occurrences, occurrence.id = id →
      Laws.Flow.LeavesFrom (inv ctx.program) ctx.program state occurrence leave) →
    CompletionFrom (inv ctx.program) state id →
    complete hooks ctx id leave writes rule offers state = .ok after → inv ctx.program after

/-- What the state operations `Step` applies do to the fields it reads, whatever the invariant (`Laws.State`). -/
structure StateFacts : Prop where
  found : ∀ (state : State) id occurrence, state.occurrence? id = some occurrence →
    occurrence ∈ state.occurrences ∧ occurrence.id = id
  begun : ∀ (state : State) request role sourceType,
    (state.beginOccurrence request role sourceType).2 ∈ (state.beginOccurrence request role sourceType).1.occurrences ∧
    (state.beginOccurrence request role sourceType).2.begun = true ∧
    (state.beginOccurrence request role sourceType).2.scope = request.scope ∧
    (state.beginOccurrence request role sourceType).1.scopes = state.scopes
  startReserved : ∀ (state : State) occurrence sourceType, occurrence ∈ state.occurrences →
    (state.startReserved occurrence sourceType).2 ∈ (state.startReserved occurrence sourceType).1.occurrences ∧
    (state.startReserved occurrence sourceType).2.begun = true ∧
    (state.startReserved occurrence sourceType).2.id = occurrence.id ∧
    (state.startReserved occurrence sourceType).2.scope = occurrence.scope ∧
    (state.startReserved occurrence sourceType).1.scopes = state.scopes ∧
    (state.startReserved occurrence sourceType).2.element = occurrence.element ∧
    (state.startReserved occurrence sourceType).2.continuation = occurrence.continuation ∧
    (state.startReserved occurrence sourceType).1.slots.instances = state.slots.instances
  closeOwnItems : ∀ (state : State) id, Laws.State.KeyedBy state.openItems →
    PipelineFrame .closing state (state.closeOwnItems id) ∧ ∀ item ∈ itemList (state.closeOwnItems id).openItems, item.id.occurrence ≠ id
  recordEnd : ∀ (state : State) key terminal, (state.recordEnd key terminal).scopes = state.scopes ∧
    (state.recordEnd key terminal).slots.instances = state.slots.instances
  /-- A reservation adds one occurrence, of its element in its scope occurrence, under a key not issued while that scope
  occurrence stands, when the issue table holds none of the running unit's next issues (DC12). -/
  reserve : ∀ (state : State) element scope,
    (∀ o ∈ (state.reserve element scope).1.occurrences, o ∈ state.occurrences ∨ o = (state.reserve element scope).2) ∧
    (state.reserve element scope).2.element = element ∧ (state.reserve element scope).2.scope = scope ∧
    (Laws.State.IssuerFresh state → scope ∈ Laws.State.standingKeys state →
      ¬ Laws.State.OccurrenceIssued state (state.reserve element scope).2.id) ∧
    (state.reserve element scope).1.scopes = state.scopes ∧
    (state.reserve element scope).1.slots.instances = state.slots.instances ∧
    (state.reserve element scope).2.continuation = .flow
  /-- Removing an occurrence keeps no scope occurrence and no instance entry it did not have. -/
  removeOccurrence : ∀ (state : State) le id, (∀ entry ∈ (state.removeOccurrence le id).scopes, entry ∈ state.scopes) ∧
    Laws.State.Keyed.Sub (state.removeOccurrence le id).slots.instances state.slots.instances
  /-- A variable write or removal changes no scope occurrence, occurrence or open item. -/
  setVariable : ∀ (state : State) target name value, (state.setVariable target name value).scopes = state.scopes ∧
    (state.setVariable target name value).occurrences = state.occurrences ∧
    (state.setVariable target name value).openItems = state.openItems
  removeVariable : ∀ (state : State) target name, (state.removeVariable target name).scopes = state.scopes ∧
    (state.removeVariable target name).occurrences = state.occurrences ∧
    (state.removeVariable target name).openItems = state.openItems
  recordWrites : ∀ (state : State) facts, (state.recordWrites facts).scopes = state.scopes ∧
    (state.recordWrites facts).occurrences = state.occurrences ∧ (state.recordWrites facts).openItems = state.openItems
  holdTransient : ∀ (state : State) target name, (state.holdTransient target name).scopes = state.scopes ∧
    (state.holdTransient target name).occurrences = state.occurrences ∧
    (state.holdTransient target name).openItems = state.openItems
  /-- A scope occurrence a lookup finds stands, or, for `State.owner?`, holds a variable set. -/
  declaring : ∀ (state : State) scope element found, state.declaring? scope element = some found →
    ScopeStands state found
  owner : ∀ (state : State) scope name found, state.owner? scope name = some found → found ∈ state.variables
  /-- The scope occurrence an occurrence owns stands. -/
  localScope : ∀ (state : State) host scope, state.localScope? host = some scope → ScopeStands state scope
  /-- An instance root is the process root or a scope occurrence that stands. -/
  instanceRoot : ∀ (state : State) scope, state.instanceRoot scope = State.root ∨ ScopeStands state (state.instanceRoot scope)
  /-- A scope occurrence with a child is busy. -/
  parentBusy : ∀ (state : State) child, child ∈ state.scopes → ∀ parent, child.parent = some parent →
    parent ∈ state.busyScopes

/-- What the state operations the hooks' bodies apply must keep of `inv`, under the conditions a hook establishes, and
what `inv` tells a hook of the state it runs on: the obligations each feature's operations record draws on (see the
module documentation). An operation enters when a feature proof first needs it. -/
structure Operations (inv : Program → State → Prop) : Prop where
  /-- Every variable set belongs to a scope occurrence that stands. -/
  variablesHoused : ∀ program state, inv program state →
    ∀ scope ∈ state.variables, ScopeStands state scope
  /-- The process root stands. -/
  rootStands : ∀ program state, inv program state → ScopeStands state State.root
  /-- A write to a scope occurrence that stands. -/
  setVariable : ∀ program state target name value, inv program state → ScopeStands state target →
    inv program (state.setVariable target name value)
  /-- A write to a scope occurrence that stands, logged for no Conditional item (`Writer.offered`). -/
  setUnoffered : ∀ program state target name value, inv program state → ScopeStands state target →
    inv program (state.setUnoffered target name value)
  removeVariable : ∀ program state target name, inv program state → inv program (state.removeVariable target name)
  /-- The journal facts of writes. -/
  recordWrites : ∀ program state facts, inv program state → inv program (state.recordWrites facts)
  /-- Holding a variable for the transaction alone. -/
  holdTransient : ∀ program state target name, inv program state → inv program (state.holdTransient target name)
  /-- A cancellation's listeners' writes into the frames its micro-step removed (`State.rewriteFrames`). -/
  rewriteFrames : ∀ program state chain, inv program state → inv program (state.rewriteFrames chain)

end Kernel.Laws.Step
