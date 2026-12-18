module

public import Kernel.Proofs.Concurrency.EqualWrite
public import Kernel.Proofs.Concurrency.EqualEffect

/-! # Spike: each hook's footprint soundness, one clause per `Hooks` field (KD2′)

K5b's per-unit footprint soundness (`Bridge.Sound`, KD2′) stated once per `Hooks` field in the hook's own vocabulary, in
the style of `Laws.Step.HookContract`: a hook run is local to a footprint (`LocalAt`), an effect tells of that footprint
(`Told`) and of what the run does to busy scope occurrences, scope occurrences and queued tokens (`Tells`, the per-unit
content of `Idle.IdleCovers`), and for every unit of work whose walk reaches the visit the hook's arguments name, the
effect lies within that unit's account (`Bridge.Sound`) and places work only where that walk goes or at the hosts of
what it uses (`HookPlaces`, the per-unit content of `Ghost.Birth.Valid.descends`). A hook's visit is read off its own
arguments through the IL (`EntersAt`, `CompletesAt`, `FiresAt`, `ResumesAt`), or is the element they make up
(`Completes`); four hooks name no element of their own and are bound by the visit of the unit that queued their work
(`WritesAt`, `WithdrawsAt`). K5b reads the record through `Registry.hooks` alone; a new hook fills one clause in its own
feature's module. Nothing executable imports this module. -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal

open Kernel Kernel.Laws.Flow Kernel.Proofs.Concurrency.Bridge

/-! ## Where a hook's visit lies in a unit's walk -/

/-- `unit`'s walk enters an element of id `id`. -/
def EntersAt (program : Program) (id : ElementId) (unit : WorkUnit) : Prop :=
  ∃ element tag, element.header.id = id ∧ Walked program unit (.enters element) tag

/-- `unit`'s walk completes an element of id `id`. -/
def CompletesAt (program : Program) (id : ElementId) (unit : WorkUnit) : Prop :=
  ∃ element tag, element.header.id = id ∧ Walked program unit (.completes element) tag

/-- `unit`'s walk completes `element` itself: the visit of a hook whose arguments are the element's header and payload,
whose reads the element's own footprint bounds. -/
def Completes (program : Program) (element : Element) (unit : WorkUnit) : Prop :=
  ∃ tag, Walked program unit (.completes element) tag

/-- `unit`'s walk fires the boundary `id`. -/
def FiresAt (program : Program) (id : ElementId) (unit : WorkUnit) : Prop :=
  ∃ boundary tag, boundary.id = id ∧ Walked program unit (.fires boundary) tag

/-- `unit`'s walk resumes what waits at `id`: a catch completes, a boundary fires, an Event Sub-Process begins. -/
def ResumesAt (program : Program) (id : ElementId) (unit : WorkUnit) : Prop :=
  CompletesAt program id unit ∨ FiresAt program id unit ∨ EntersAt program id unit

/-- A visit of `unit`'s walk writes every name of `names`. -/
def WritesAt (program : Program) (names : List String) (unit : WorkUnit) : Prop :=
  ∃ visit tag found, Walked program unit visit tag ∧ VisitFootprint program unit.walk tag visit found ∧
    ∀ name ∈ names, Bridge.Holds found.writes name

/-- A visit of `unit`'s walk withdraws a region that may remove `id`. -/
def WithdrawsAt (program : Program) (id : ElementId) (unit : WorkUnit) : Prop :=
  ∃ visit tag region, Walked program unit visit tag ∧ VisitWithdraws program unit.walk tag visit region ∧
    MayRemove program region id

/-- `unit`'s walk visits an element of id `id`: enters, completes or passes it, or fires it as a boundary. -/
def WalksTo (program : Program) (unit : WorkUnit) (id : ElementId) : Prop :=
  EntersAt program id unit ∨ CompletesAt program id unit ∨ FiresAt program id unit ∨
    ∃ element tag, element.header.id = id ∧ Walked program unit (.passes element) tag

/-- **`places`**: every place of the effect lies at an element `unit`'s walk visits or at the host of a thing `unit`
uses. With `Walked` closed under continuation, what a unit queues starts inside the walk of the unit that queued it,
which is `Ghost.Birth.Valid.descends`' content per unit. -/
def HookPlaces (program : Program) (unit : WorkUnit) (effect : Effect) : Prop :=
  ∀ place, effect.places place → WalksTo program unit place.element ∨
    ∃ used, unit.uses program used ∧ used.thing.host = place.element

/-! ## One hook run's bound -/

/-- What a run tells of the parts of the state no cell names, read by the idle gate's cascade (`Idle.IdleCovers`'
`busy`, `stays` and `tokenStays`): a scope occurrence it makes busy holds a place of its work; one it removes or whose
frame flag it changes, a removal reaching all of it; a queued token it takes, a removal reaching all of the token's
scope occurrence. -/
structure Tells (s after : State) (effect : Effect) : Prop where
  busy : ∀ scope, s.idle scope = true → after.idle scope = false → ∃ element, effect.places ⟨scope, element⟩
  stays : ∀ scope ∈ s.scopes, (∃ scope' ∈ after.scopes, scope'.id = scope.id ∧ scope'.frame = scope.frame) ∨
    ∃ removed, effect.removes removed ∧ ∀ element, removed ⟨scope.id, element⟩
  tokens : ∀ (key : UnitKey) token, s.queuedTokens[key]? = some token → after.queuedTokens[key]? = some token ∨
    ∃ removed, effect.removes removed ∧ ∀ element, removed ⟨Token.busyScope token, element⟩

/-- A run that fails from `s` fails from every state agreeing with `s` on what it reads (`Local`'s failure half, which
`LocalAt` drops): a failing unit stays failing while units apart from it run, so a schedule that meets it cannot be
completed by one that runs it later. The failure's class and code may differ (P13 F4). -/
def FailsAt {α : Type} (Holds : State → Prop) (step : State → Except Failure (State × α)) (F : Footprint) (s : State) : Prop :=
  ∀ s', Holds s' → (∀ c, F.reads c → c.Agree s s') → ∀ e, step s = .error e → ∃ e', step s' = .error e'

/-- **What one hook run owes, for a chosen effect and footprint**: from `s`, the step is local to `F`, in its successes
and its failures, for the unit `s` issues under; `effect` tells of `F`, meets `extra` and tells what the run does beyond
its cells; and for every unit of work `reaching` admits, `effect` lies within the unit's account and places work where its
walk goes. -/
structure HookWitness {α : Type} (program : Program) (Holds : State → Prop) (bounded : State → Region → (Place → Prop) → Prop)
    (reaching : WorkUnit → Prop) (extra : Effect → Prop) (step : State → Except Failure (State × α)) (s : State)
    (effect : Effect) (F : Footprint) : Prop where
  localAt : LocalAt Holds step F s
  failsAt : FailsAt Holds step F s
  told : Told program s.issuing s effect F
  meets : extra effect
  tells : ∀ after a, step s = .ok (after, a) → Tells s after effect
  sound : ∀ unit, reaching unit → Bridge.Sound program (bounded s) (unit.account program) effect ∧ HookPlaces program unit effect

/-- **One hook run's bound**: some effect and footprint witness it (`HookWitness`). -/
def HookBound {α : Type} (program : Program) (Holds : State → Prop) (bounded : State → Region → (Place → Prop) → Prop)
    (reaching : WorkUnit → Prop) (extra : Effect → Prop) (step : State → Except Failure (State × α)) (s : State) : Prop :=
  ∃ (effect : Effect) (F : Footprint), HookWitness program Holds bounded reaching extra step s effect F

/-- A hook that returns a state, as a step with no result. -/
def asStep (run : State → Outcome) : State → Except Failure (State × Unit) := fun s => (run s).map (·, ())

/-- A query that reads the state and changes nothing, as a step. -/
def asQuery {α : Type} (run : State → Except Failure α) : State → Except Failure (State × α) := fun s => (run s).map (s, ·)

/-- No requirement beyond the bound. -/
def NoExtra (_ : Effect) : Prop := True

/-! ## The record -/

/-- **Each hook's footprint soundness** (KD2′), one clause per `Hooks` field a closure unit runs, each a `HookBound` at
the visit the hook's arguments name, from states where `Holds` holds. Each feature's module proves the clauses of the
hooks it fills; K5b reads them through `Registry.hooks`. Not clauses: the hooks only an input runs (`startValues`,
`completeUserTask`, `effectResult`, `retryIncident`, `cancelIncidentProcess`, `setJobRetries`, `openRoot`,
`delivered`, `startsFired`, `correlates`), which run before the closure the diamond is about, and the queries that read
no state (`evaluate`, `construct`, `opensArms`, `catches`, `eventStart`, `competes`), whose reads their caller's clause
bounds. -/
structure HookSound (hooks : Hooks) (Holds : Program → State → Prop)
    (bounded : State → Region → (Place → Prop) → Prop) : Prop where
  arriveStart : ∀ ctx header payload trigger occurrence s, Holds ctx.program s →
    HookBound ctx.program (Holds ctx.program) bounded (EntersAt ctx.program header.id) NoExtra
      (asStep (hooks.arriveStart ctx header payload trigger occurrence)) s
  enterActivity : ∀ ctx header payload occurrence s, Holds ctx.program s →
    HookBound ctx.program (Holds ctx.program) bounded (EntersAt ctx.program header.id) NoExtra
      (hooks.enterActivity ctx header payload occurrence) s
  behaveActivity : ∀ ctx header payload occurrence locals before s, Holds ctx.program s →
    HookBound ctx.program (Holds ctx.program) bounded (EntersAt ctx.program header.id) NoExtra
      (asStep (hooks.behaveActivity ctx header payload occurrence locals before)) s
  enterBody : ∀ ctx header envelope loop occurrence s, Holds ctx.program s →
    HookBound ctx.program (Holds ctx.program) bounded (EntersAt ctx.program header.id) NoExtra
      (hooks.enterBody ctx header envelope loop occurrence) s
  behaveBody : ∀ ctx header envelope loop occurrence body s, Holds ctx.program s →
    HookBound ctx.program (Holds ctx.program) bounded (EntersAt ctx.program header.id) NoExtra
      (asStep (hooks.behaveBody ctx header envelope loop occurrence body)) s
  enterSubProcess : ∀ ctx header payload occurrence entry s, Holds ctx.program s →
    HookBound ctx.program (Holds ctx.program) bounded (EntersAt ctx.program header.id) NoExtra
      (hooks.enterSubProcess ctx header payload occurrence entry) s
  behaveSubProcess : ∀ ctx header payload entry scope s, Holds ctx.program s →
    HookBound ctx.program (Holds ctx.program) bounded (EntersAt ctx.program header.id) NoExtra
      (asStep (hooks.behaveSubProcess ctx header payload entry scope)) s
  openBegun : ∀ ctx occurrence fresh scope s, Holds ctx.program s →
    HookBound ctx.program (Holds ctx.program) bounded (EntersAt ctx.program occurrence.element) NoExtra
      (asStep (hooks.openBegun ctx occurrence fresh scope)) s
  openTimers : ∀ ctx payload occurrence s, Holds ctx.program s →
    HookBound ctx.program (Holds ctx.program) bounded (EntersAt ctx.program occurrence.element) NoExtra
      (asStep (hooks.openTimers ctx payload occurrence)) s
  evaluateBegun : ∀ ctx occurrence fresh scope s, Holds ctx.program s →
    HookBound ctx.program (Holds ctx.program) bounded (EntersAt ctx.program occurrence.element) NoExtra
      (hooks.evaluateBegun ctx occurrence fresh scope) s
  arriveGateway : ∀ ctx header payload occurrence s, Holds ctx.program s →
    HookBound ctx.program (Holds ctx.program) bounded (EntersAt ctx.program header.id) NoExtra
      (asStep (hooks.arriveGateway ctx header payload occurrence)) s
  enterEvent : ∀ ctx header payload occurrence s, Holds ctx.program s →
    HookBound ctx.program (Holds ctx.program) bounded (EntersAt ctx.program header.id) NoExtra
      (asStep (hooks.enterEvent ctx header payload occurrence)) s
  openCatch : ∀ ctx subscription occurrence s, Holds ctx.program s →
    HookBound ctx.program (Holds ctx.program) bounded (EntersAt ctx.program occurrence.element) NoExtra
      (asStep (hooks.openCatch ctx subscription occurrence)) s
  behaveCatch : ∀ ctx occurrence s, Holds ctx.program s →
    HookBound ctx.program (Holds ctx.program) bounded (ResumesAt ctx.program occurrence.element) NoExtra
      (asStep (hooks.behaveCatch ctx occurrence)) s
  arriveThrow : ∀ ctx header payload thrown occurrence s, Holds ctx.program s →
    HookBound ctx.program (Holds ctx.program) bounded (EntersAt ctx.program header.id) NoExtra
      (asStep (hooks.arriveThrow ctx header payload thrown occurrence)) s
  arriveLink : ∀ ctx header payload occurrence s, Holds ctx.program s →
    HookBound ctx.program (Holds ctx.program) bounded (EntersAt ctx.program header.id) NoExtra
      (asStep (hooks.arriveLink ctx header payload occurrence)) s
  /-- An idle check's completion of a Sub-Process, an Event Sub-Process or the like. It only queues the owner's
  completion: the removal of the scope occurrence and the place `Idle.IdleCovers`' `idleAt` and `idleRemoves` name belong
  to the idle check's unit, whose absorbed completion `Step` runs, so they are no clause here. -/
  completeScope : ∀ ctx header payload scope occurrence s, Kernel.Laws.Hooks.Declared ctx → Holds ctx.program s →
    scope.id ∈ s.scopeMap → (∀ parent, scope.parent = some parent → parent ∈ s.scopeMap) →
    HookBound ctx.program (Holds ctx.program) bounded (Completes ctx.program (.scope header payload)) NoExtra
      (asStep (hooks.completeScope ctx header payload scope occurrence)) s
  completeCall : ∀ ctx header payload scope occurrence s, Holds ctx.program s →
    HookBound ctx.program (Holds ctx.program) bounded (CompletesAt ctx.program header.id) NoExtra
      (asStep (hooks.completeCall ctx header payload scope occurrence)) s
  completeBody : ∀ ctx header envelope loop occurrence s, Holds ctx.program s →
    HookBound ctx.program (Holds ctx.program) bounded (CompletesAt ctx.program header.id) NoExtra
      (asStep (hooks.completeBody ctx header envelope loop occurrence)) s
  triggerActivity : ∀ ctx header payload item fired s, Holds ctx.program s →
    HookBound ctx.program (Holds ctx.program) bounded (ResumesAt ctx.program item.element) NoExtra
      (asStep (hooks.triggerActivity ctx header payload item fired)) s
  trigger : ∀ ctx item fired s, Holds ctx.program s →
    HookBound ctx.program (Holds ctx.program) bounded (ResumesAt ctx.program item.element) NoExtra
      (asStep (hooks.trigger ctx item fired)) s
  raise : ∀ ctx raised origin s, Holds ctx.program s →
    HookBound ctx.program (Holds ctx.program) bounded (EntersAt ctx.program origin.element) NoExtra
      (asStep (hooks.raise ctx raised origin)) s
  compensate : ∀ ctx scope activity trigger leave resume s, Holds ctx.program s →
    HookBound ctx.program (Holds ctx.program) bounded (EntersAt ctx.program trigger.element) NoExtra
      (asStep (hooks.compensate ctx scope activity trigger leave resume)) s
  compensationReady : ∀ ctx scope trigger ordinal s, Holds ctx.program s →
    HookBound ctx.program (Holds ctx.program) bounded (EntersAt ctx.program trigger.element) NoExtra
      (asStep (hooks.compensationReady ctx scope trigger ordinal)) s
  leave : ∀ ctx occurrence s, Holds ctx.program s →
    HookBound ctx.program (Holds ctx.program) bounded (CompletesAt ctx.program occurrence.element) NoExtra
      (asStep (hooks.leave ctx occurrence)) s
  select : ∀ ctx occurrence leave s, Holds ctx.program s →
    HookBound ctx.program (Holds ctx.program) bounded (CompletesAt ctx.program occurrence.element) NoExtra
      (asQuery (hooks.select ctx occurrence leave)) s
  /-- A write of outputs, bound by the visit of the unit that queued it, which writes the names. -/
  writeOutputs : ∀ ctx scope outputs rule s, Holds ctx.program s →
    HookBound ctx.program (Holds ctx.program) bounded (WritesAt ctx.program (outputs.map (·.1))) NoExtra
      (asStep (hooks.writeOutputs ctx scope outputs rule)) s
  /-- A removal of variables, bound by the visit of the unit that queued it, which writes the names. -/
  removeVariables : ∀ ctx scope names s, Holds ctx.program s →
    HookBound ctx.program (Holds ctx.program) bounded (WritesAt ctx.program names) NoExtra
      (asStep (hooks.removeVariables ctx scope names)) s
  completed : ∀ ctx occurrence s, Holds ctx.program s →
    HookBound ctx.program (Holds ctx.program) bounded (CompletesAt ctx.program occurrence.element) NoExtra
      (asStep (hooks.completed ctx occurrence)) s
  outflow : ∀ ctx occurrence leave s, Holds ctx.program s →
    HookBound ctx.program (Holds ctx.program) bounded (CompletesAt ctx.program occurrence.element) NoExtra
      (asStep (hooks.outflow ctx occurrence leave)) s
  standBefore : ∀ ctx element incoming scope s, Holds ctx.program s →
    HookBound ctx.program (Holds ctx.program) bounded (EntersAt ctx.program element) NoExtra
      (asStep (hooks.standBefore ctx element incoming scope)) s
  instanceCompleted : ∀ ctx id occurrence outputs s, Holds ctx.program s →
    HookBound ctx.program (Holds ctx.program) bounded (CompletesAt ctx.program occurrence.element) NoExtra
      (asStep (hooks.instanceCompleted ctx id occurrence outputs)) s
  instanceEnded : ∀ ctx id occurrence s, Holds ctx.program s →
    HookBound ctx.program (Holds ctx.program) bounded (CompletesAt ctx.program occurrence.element) NoExtra
      (asStep (hooks.instanceEnded ctx id occurrence)) s
  handlerCompleted : ∀ ctx occurrence s, Holds ctx.program s →
    HookBound ctx.program (Holds ctx.program) bounded (CompletesAt ctx.program occurrence.element) NoExtra
      (asStep (hooks.handlerCompleted ctx occurrence)) s
  handlerEnded : ∀ ctx occurrence s, Holds ctx.program s →
    HookBound ctx.program (Holds ctx.program) bounded (CompletesAt ctx.program occurrence.element) NoExtra
      (asStep (hooks.handlerEnded ctx occurrence)) s
  /-- A cancelled occurrence, bound by the visit of the unit whose removal took it. -/
  cancelled : ∀ ctx occurrence s, Holds ctx.program s →
    HookBound ctx.program (Holds ctx.program) bounded (WithdrawsAt ctx.program occurrence.element) NoExtra
      (asStep (hooks.cancelled ctx occurrence)) s
  /-- What a unit's writes release and arm, bound by the visit of the unit that wrote them. -/
  written : ∀ ctx events s, Holds ctx.program s →
    HookBound ctx.program (Holds ctx.program) bounded (WritesAt ctx.program (events.map (·.name))) NoExtra
      (asStep (hooks.written ctx events)) s

/-! ## What K5b reads of it, generically -/

/-- Two effects together: what either does. -/
def joinEffect (one two : Effect) : Effect where
  opens thing := one.opens thing ∨ two.opens thing
  uses used := one.uses used ∨ two.uses used
  ends thing := one.ends thing ∨ two.ends thing
  reads cell := one.reads cell ∨ two.reads cell
  writes cell := one.writes cell ∨ two.writes cell
  removes removed := one.removes removed ∨ two.removes removed
  places place := one.places place ∨ two.places place

/-- **What runs tell composes**: the hooks of one unit, run one after the other, tell together what each tells. -/
theorem tells_join {s mid after : State} {one two : Effect} (first : Tells s mid one) (second : Tells mid after two) :
    Tells s after (joinEffect one two) where
  busy scope idle busy := by
    cases between : mid.idle scope with
    | true => obtain ⟨element, placed⟩ := second.busy scope between busy; exact ⟨element, .inr placed⟩
    | false => obtain ⟨element, placed⟩ := first.busy scope idle between; exact ⟨element, .inl placed⟩
  stays scope member := by
    rcases first.stays scope member with ⟨scope', member', same, frame⟩ | ⟨removed, removes, all⟩
    · rcases second.stays scope' member' with ⟨scope'', member'', same', frame'⟩ | ⟨removed, removes, all⟩
      · exact .inl ⟨scope'', member'', same'.trans same, frame'.trans frame⟩
      · exact .inr ⟨removed, .inr removes, fun element => same ▸ all element⟩
    · exact .inr ⟨removed, .inl removes, all⟩
  tokens key token queued := by
    rcases first.tokens key token queued with kept | ⟨removed, removes, all⟩
    · rcases second.tokens key token kept with kept' | ⟨removed, removes, all⟩
      · exact .inl kept'
      · exact .inr ⟨removed, .inr removes, all⟩
    · exact .inr ⟨removed, .inl removes, all⟩

/-- **Soundness composes**: the hooks one unit runs, each within the unit's account, are within it together. -/
theorem sound_join {program : Program} {bounded : Region → (Place → Prop) → Prop} {account : Account} {one two : Effect}
    (first : Bridge.Sound program bounded account one) (second : Bridge.Sound program bounded account two) :
    Bridge.Sound program bounded account (joinEffect one two) where
  reads cell read := read.elim (first.reads cell) (second.reads cell)
  writes cell written := written.elim (first.writes cell) (second.writes cell)
  opens thing opened := opened.elim (first.opens thing) (second.opens thing)
  uses used use := use.elim (first.uses used) (second.uses used)
  ends thing ended := ended.elim (first.ends thing) (second.ends thing)
  withdraws removed removes := removes.elim (first.withdraws removed) (second.withdraws removed)

theorem hookPlaces_join {program : Program} {unit : WorkUnit} {one two : Effect} (first : HookPlaces program unit one)
    (second : HookPlaces program unit two) : HookPlaces program unit (joinEffect one two) :=
  fun place placed => placed.elim (first place) (second place)

end Kernel.Proofs.Concurrency.Equal
