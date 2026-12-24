module

public import Tells
public import Batches
public import Bared
public import Standing
public import Arrived
public import Guarded
import all Tells
import all Bared
import all Standing
import all Arrived
import all Hosts
import all Guarded
public import Inner
public import Dialed
import all Inner
import all Dialed
import all Pair
import all Jobs
import all Opens
import all Unit
import all Leaves
import all Raised
import all Batches
import all Grid
import all Strangers
import all Passes
import all Begun
import all Settles
import all Removes
import all Cancels
import all Crosses
import all Fired
import all Signalled
import all Stages
import all Unit
import all Stays
import all Mixed
import all Lineage
import all Counts
import all Kernel.State
import all Kernel.State.Items
import all Kernel.State.Removal
import all Kernel.Laws.Step

/-! # Spike (K5b, second trial): what one pending unit is, kind by kind

`Kind` names the four units the first trial proved in pairs: an interrupting boundary's firing, the cancellation of a host, the completion of a
fired boundary's occurrence and the begin of a plain User Task; `bare`, the cancellation of a host that owns no scope occurrence; and tokens, `nest` the one that enters a scope occurrence of its own. Every theorem here is about one kind alone: what is known of the unit where it
waits (`Known`), that its footprint is told (`Known.tells`), that it is local (`Known.runs`), and what it may add (`Known.adds`). -/

@[expose] public section

namespace K5bGeneral

open Kernel Kernel.Step Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bOffered K5bUnit K5bSignalled K5bStages K5bPlain K5bWaking K5bWipes K5bBreaks K5bFires K5bDisarms K5bInterrupts K5bFired K5bCarried K5bCancels
open Kernel.Laws.State hiding ordered HangsOn Fired
open Kernel.State (atOrBelow below)
open K5bAccuracy (Wired)
open K5bMixed (Mixed MixedStep)
open K5bPasses (Passer PassStart passes passUnit)
open K5bBared (Baring BareStart BareReads bareUnit)
open K5bBegun (BeginStart PlainTask asks beginCells beginEffect made)

local instance : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t u : State} {v w : UnitKey}

/-- What a pending unit runs: the signal or the token queued under its key. -/
inductive Work where
  | signal (next : Signal)
  | token (flow : FlowId) (scope : ScopeOccurrenceId) (source : Option FlowSource)

def Work.run (ctx : Ctx) (v : UnitKey) : Work → State → Outcome
  | .signal next, s => act ctx v next s
  | .token flow scope source, s => tokenUnit Registry.hooks ctx v (.flow flow scope source) s

def Work.Queued (v : UnitKey) (s : State) : Work → Prop
  | .signal next => s.queuedSignals[v]? = some next
  | .token flow scope source => s.queuedTokens[v]? = some (.flow flow scope source)

structure Work.Site (ctx : Ctx) (v : UnitKey) (work : Work) (s : State) : Prop where
  rest : Rested ctx.program s
  queued : work.Queued v s
  unrun : s.transitions.contains v = false

/-- A pending unit the exchange knows. -/
inductive Kind where
  | fire (item : OpenItem) (fired : Fired) (host : OccurrenceId)
  | cancel (id : OccurrenceId) (x : ScopeOccurrenceId) (o : Occurrence)
  | bare (id : OccurrenceId) (o : Occurrence)
  | pass (o : Occurrence) (flows : List FlowId) (type_ : String)
  | begin (task : ElementId) (scope : ScopeOccurrenceId) (header : Header) (payload : ActivityPayload) (work : UserWork) (type_ : String)
  | job (flow : FlowId) (scope : ScopeOccurrenceId) (source : Option FlowSource) (element : ElementId)
  | enter (flow : FlowId) (scope : ScopeOccurrenceId) (source : Option FlowSource) (task : ElementId) (header : Header) (payload : ActivityPayload) (work : UserWork) (type_ : String)
  | guard (flow : FlowId) (scope : ScopeOccurrenceId) (source : Option FlowSource) (task : ElementId) (header : Header) (payload : ActivityPayload) (work : UserWork) (type_ : String)
  | nest (flow : FlowId) (scope : ScopeOccurrenceId) (source : Option FlowSource) (sub : ElementId) (header : Header) (payload : ScopePayload) (start : ElementId) (type_ : String)
  | dial (flow : FlowId) (scope : ScopeOccurrenceId) (source : Option FlowSource) (task : ElementId) (header : Header) (payload : ActivityPayload) (work : CallWork) (called : K5bCalls.Calling) (type_ : String)

namespace Kind

def next : Kind → Work
  | fire item fired _ => .signal (.fire item.id fired)
  | cancel id _ _ => .signal (.cancel id)
  | bare id _ => .signal (.cancel id)
  | pass o flows _ => .signal (passes o flows)
  | begin task scope _ _ _ _ => .signal (.begin (asks task scope))
  | job flow scope source _ => .token flow scope source
  | enter flow scope source _ _ _ _ _ => .token flow scope source
  | guard flow scope source _ _ _ _ _ => .token flow scope source
  | nest flow scope source _ _ _ _ _ => .token flow scope source
  | dial flow scope source _ _ _ _ _ _ => .token flow scope source

def own : Kind → Own
  | fire _ _ host => ⟨host.scope, some host, false⟩
  | cancel id _ _ => ⟨id.scope, some id, true⟩
  | bare id _ => ⟨id.scope, some id, true⟩
  | pass o _ _ => ⟨o.scope, some o.id, true⟩
  | begin _ scope _ _ _ _ => ⟨scope, none, false⟩
  | job _ scope _ _ => ⟨scope, none, false⟩
  | enter _ scope _ _ _ _ _ _ => ⟨scope, none, false⟩
  | guard _ scope _ _ _ _ _ _ => ⟨scope, none, false⟩
  | nest _ scope _ _ _ _ _ _ => ⟨scope, none, false⟩
  | dial _ scope _ _ _ _ _ _ _ => ⟨scope, none, false⟩

def effect (ctx : Ctx) (s : State) : Kind → Effect
  | fire item _ host => hostEffect ctx item.element host (fun _ => host.element) s
  | cancel id _ _ => hostEffect ctx id.element id (fun _ => id.element) s
  | bare id _ => hostEffect ctx id.element id (fun _ => id.element) s
  | pass o _ _ => K5bQueues.idlingEffect o.id o.element
  | begin task scope header payload _ _ => beginEffect ctx (.activity header payload) task scope
  | job _ scope _ element => K5bLeaves.choosingEffect ⟨scope, element⟩ {}
  | enter _ scope _ task header payload _ _ => beginEffect ctx (.activity header payload) task scope
  | guard _ scope _ task header payload _ _ => K5bHosts.guardEffect ctx header payload task scope
  | nest _ scope _ sub _ _ _ _ => K5bLeaves.choosingEffect ⟨scope, sub⟩ {}
  | dial _ scope _ task _ _ _ _ _ => K5bLeaves.choosingEffect ⟨scope, task⟩ {}

/-- What it touches. -/
def foot (ctx : Ctx) (v : UnitKey) (s : State) : Kind → Foot
  | fire item _ host => fireCells v item host s
  | cancel id x o => cancelUnit v id x o s
  | bare id o => bareUnit v id o s
  | pass o _ _ => passUnit v o s
  | begin task scope header payload _ _ => beginCells ctx v (.activity header payload) task scope s
  | job flow scope _ element => K5bUnit.cells ctx v flow scope element s
  | enter _ scope _ task header payload _ _ => K5bBegun.taskCells ctx v (.activity header payload) task scope s
  | guard _ scope _ task header payload _ _ => K5bHosts.guardCells ctx v task scope header payload s
  | nest _ scope _ _ _ _ _ _ => K5bInner.nestCells v scope s
  | dial _ scope _ _ _ _ _ _ _ => K5bInner.nestCells v scope s

/-- With what its start asks of the state besides. -/
def wide (ctx : Ctx) (v : UnitKey) (s : State) (k : Kind) : Foot :=
  ⟨fun c => (k.foot ctx v s).reads c ∨ c = .token v ∨ c = .scope k.own.home ∨ ∃ item fired host, k = .fire item fired host ∧ c = .record host, (k.foot ctx v s).writes⟩

/-- **What is known of the unit at a state it waits in.** -/
structure CancelKnown (ctx : Ctx) (v : UnitKey) (id : OccurrenceId) (x : ScopeOccurrenceId) (o : Occurrence) (s : State) : Prop where
  unseeded : v ≠ .ofRoot .seed
  site : Site ctx v (.cancel id) s
  ending : Ending ctx id x o s
  unheld : s.slots.heldMap[id]? = none
  untokened : s.queuedTokens[v]? = none

structure BareKnown (ctx : Ctx) (v : UnitKey) (id : OccurrenceId) (o : Occurrence) (s : State) : Prop where
  unseeded : v ≠ .ofRoot .seed
  site : Site ctx v (.cancel id) s
  baring : Baring ctx id o s
  unheld : s.slots.heldMap[id]? = none
  untokened : s.queuedTokens[v]? = none

structure PassKnown (ctx : Ctx) (v : UnitKey) (o : Occurrence) (flows : List FlowId) (type_ : String) (s : State) : Prop where
  unseeded : v ≠ .ofRoot .seed
  passer : Passer ctx o type_
  start : PassStart ctx v o flows s
  stands : o.scope ∈ s.scopeMap
  unheld : s.slots.heldMap[o.id]? = none
  untokened : s.queuedTokens[v]? = none

structure BeginKnown (ctx : Ctx) (v : UnitKey) (task : ElementId) (scope : ScopeOccurrenceId) (header : Header) (payload : ActivityPayload) (work : UserWork) (type_ : String) (s : State) : Prop where
  unseeded : v ≠ .ofRoot .seed
  plain : PlainTask ctx task header payload work
  typed : ctx.program.sourceType? task = some type_
  start : BeginStart ctx v task scope s
  untokened : s.queuedTokens[v]? = none

structure JobKnown (ctx : Ctx) (v : UnitKey) (flow : FlowId) (scope : ScopeOccurrenceId) (source : Option FlowSource) (element : ElementId) (s : State) : Prop where
  unseeded : v ≠ .ofRoot .seed
  target : ctx.program.target? flow = some element
  marked : (ctx.program.element? element).any (·.jobBefore) = true
  goes : ¬ K5bAccuracy.Terminates ctx element
  site : K5bUnit.Site ctx v flow scope source s
  runless : s.slots.compensation.runMap = ∅

structure EnterKnown (ctx : Ctx) (v : UnitKey) (flow : FlowId) (scope : ScopeOccurrenceId) (source : Option FlowSource) (task : ElementId) (header : Header) (payload : ActivityPayload) (work : UserWork) (type_ : String) (s : State) : Prop where
  unseeded : v ≠ .ofRoot .seed
  target : ctx.program.target? flow = some task
  unmarked : (ctx.program.element? task).any (·.jobBefore) = false
  plain : PlainTask ctx task header payload work
  typed : ctx.program.sourceType? task = some type_
  start : K5bArrived.ArriveStart ctx v flow scope source s

structure GuardKnown (ctx : Ctx) (v : UnitKey) (flow : FlowId) (scope : ScopeOccurrenceId) (source : Option FlowSource) (task : ElementId) (header : Header) (payload : ActivityPayload) (work : UserWork) (type_ : String) (s : State) : Prop where
  unseeded : v ≠ .ofRoot .seed
  target : ctx.program.target? flow = some task
  unmarked : (ctx.program.element? task).any (·.jobBefore) = false
  plain : K5bHosts.HostTask ctx task header payload work
  typed : ctx.program.sourceType? task = some type_
  start : K5bArrived.ArriveStart ctx v flow scope source s

structure NestKnown (ctx : Ctx) (v : UnitKey) (flow : FlowId) (scope : ScopeOccurrenceId) (source : Option FlowSource) (sub : ElementId) (header : Header) (payload : ScopePayload) (start : ElementId) (type_ : String) (s : State) : Prop where
  unseeded : v ≠ .ofRoot .seed
  target : ctx.program.target? flow = some sub
  unmarked : (ctx.program.element? sub).any (·.jobBefore) = false
  plain : K5bInner.PlainScope ctx sub header payload start
  typed : ctx.program.sourceType? sub = some type_
  start_ : K5bArrived.ArriveStart ctx v flow scope source s

structure DialKnown (ctx : Ctx) (v : UnitKey) (flow : FlowId) (scope : ScopeOccurrenceId) (source : Option FlowSource) (task : ElementId) (header : Header) (payload : ActivityPayload) (work : CallWork) (called : K5bCalls.Calling) (type_ : String) (s : State) : Prop where
  unseeded : v ≠ .ofRoot .seed
  target : ctx.program.target? flow = some task
  unmarked : (ctx.program.element? task).any (·.jobBefore) = false
  plain : K5bDialed.PlainCall ctx task header payload work called
  typed : ctx.program.sourceType? task = some type_
  start_ : K5bArrived.ArriveStart ctx v flow scope source s

def Known (ctx : Ctx) (v : UnitKey) (s : State) : Kind → Prop
  | fire item fired host => Firing ctx v item fired host ∧ Ready ctx v item fired host s
  | cancel id x o => CancelKnown ctx v id x o s
  | bare id o => BareKnown ctx v id o s
  | pass o flows type_ => PassKnown ctx v o flows type_ s
  | begin task scope header payload work type_ => BeginKnown ctx v task scope header payload work type_ s
  | job flow scope source element => JobKnown ctx v flow scope source element s
  | enter flow scope source task header payload work type_ => EnterKnown ctx v flow scope source task header payload work type_ s
  | guard flow scope source task header payload work type_ => GuardKnown ctx v flow scope source task header payload work type_ s
  | nest flow scope source sub header payload start type_ => NestKnown ctx v flow scope source sub header payload start type_ s
  | dial flow scope source task header payload work called type_ => DialKnown ctx v flow scope source task header payload work called type_ s

/-- What its run needs of a state, its cells named at `s`. -/
def Holds (ctx : Ctx) (v : UnitKey) (s : State) : Kind → State → Prop
  | fire item fired host => Start ctx v item fired host s
  | cancel id x o => CancelStart ctx v id x o s
  | bare id o => BareStart ctx v id o s
  | pass o flows _ => PassStart ctx v o flows
  | begin task scope _ _ _ _ => BeginStart ctx v task scope
  | job flow scope source _ => K5bUnit.Site ctx v flow scope source
  | enter flow scope source _ _ _ _ _ => K5bArrived.ArriveStart ctx v flow scope source
  | guard flow scope source _ _ _ _ _ => K5bArrived.ArriveStart ctx v flow scope source
  | nest flow scope source _ _ _ _ _ => K5bArrived.ArriveStart ctx v flow scope source
  | dial flow scope source _ _ _ _ _ _ => K5bArrived.ArriveStart ctx v flow scope source

theorem Known.unseeded {k : Kind} (known : k.Known ctx v s) : v ≠ .ofRoot .seed := by
  cases k with
  | fire => exact known.1.unseeded
  | cancel => exact CancelKnown.unseeded known
  | bare => exact BareKnown.unseeded known
  | pass => exact PassKnown.unseeded known
  | begin => exact BeginKnown.unseeded known
  | job => exact JobKnown.unseeded known
  | enter => exact EnterKnown.unseeded known
  | guard => exact GuardKnown.unseeded known
  | nest => exact NestKnown.unseeded known
  | dial => exact DialKnown.unseeded known

theorem Known.site {k : Kind} (known : k.Known ctx v s) : k.next.Site ctx v s := by
  have of : ∀ {next : Signal}, Site ctx v next s → (Work.signal next).Site ctx v s := fun site => ⟨site.rest, site.queued, site.unrun⟩
  cases k with
  | fire => exact of known.2.start.site
  | cancel => exact of (CancelKnown.site known)
  | bare => exact of (BareKnown.site known)
  | pass => exact of (PassKnown.start known).site
  | begin => exact of (BeginKnown.start known).site
  | job => have site := JobKnown.site known; exact ⟨site.rest, site.queued, site.unrun⟩
  | enter => have site := (EnterKnown.start known).site; exact ⟨site.rest, site.queued, site.unrun⟩
  | guard => have site := (GuardKnown.start known).site; exact ⟨site.rest, site.queued, site.unrun⟩
  | nest => have site := (NestKnown.start_ known).site; exact ⟨site.rest, site.queued, site.unrun⟩
  | dial => have site := (DialKnown.start_ known).site; exact ⟨site.rest, site.queued, site.unrun⟩

/-- No pending firing stands in a token's way: none of the kinds is a token on its way to a Terminate End. -/
theorem Known.clear {k : Kind} (known : k.Known ctx v s) : K5bMixed.ClearEnd ctx s v := fun flow scope source target queued lands ends => by
  cases k with
  | fire => rw [known.2.untokened] at queued; cases queued
  | cancel => rw [CancelKnown.untokened known] at queued; cases queued
  | bare => rw [BareKnown.untokened known] at queued; cases queued
  | pass => rw [PassKnown.untokened known] at queued; cases queued
  | begin => rw [BeginKnown.untokened known] at queued; cases queued
  | job flow' scope' source' element =>
    have site := (JobKnown.site known).queued
    rw [site] at queued; cases queued
    have := JobKnown.target known
    rw [lands] at this; cases this
    exact absurd ends (JobKnown.goes known)
  | enter flow' scope' source' element =>
    have site := (EnterKnown.start known).site.queued
    rw [site] at queued; cases queued
    have := EnterKnown.target known
    rw [lands] at this; cases this
    obtain ⟨header, payload, event, _⟩ := ends
    rw [(EnterKnown.plain known).declared] at event
    cases event
  | guard flow' scope' source' element =>
    have site := (GuardKnown.start known).site.queued
    rw [site] at queued; cases queued
    have := GuardKnown.target known
    rw [lands] at this; cases this
    obtain ⟨header, payload, event, _⟩ := ends
    rw [(GuardKnown.plain known).declared] at event
    cases event
  | nest flow' scope' source' element =>
    have site := (NestKnown.start_ known).site.queued
    rw [site] at queued; cases queued
    have := NestKnown.target known
    rw [lands] at this; cases this
    obtain ⟨header, payload, event, _⟩ := ends
    rw [(NestKnown.plain known).declared] at event
    cases event
  | dial flow' scope' source' element =>
    have site := (DialKnown.start_ known).site.queued
    rw [site] at queued; cases queued
    have := DialKnown.target known
    rw [lands] at this; cases this
    obtain ⟨header, payload, event, _⟩ := ends
    rw [(DialKnown.plain known).declared] at event
    cases event

theorem Known.holds {k : Kind} (known : k.Known ctx v s) : k.Holds ctx v s s := by
  cases k with
  | fire => exact known.2.start
  | cancel => exact ⟨CancelKnown.site known, (CancelKnown.ending known).cancelable⟩
  | bare => exact ⟨BareKnown.site known, (BareKnown.baring known).bareable⟩
  | pass => exact PassKnown.start known
  | begin => exact BeginKnown.start known
  | job => exact JobKnown.site known
  | enter => exact EnterKnown.start known
  | guard => exact GuardKnown.start known
  | nest => exact NestKnown.start_ known
  | dial => exact DialKnown.start_ known

theorem Known.runs (wired : Wired ctx) {k : Kind} (known : k.Known ctx v s) : Runs (k.Holds ctx v s) (lift (k.next.run ctx v)) (k.foot ctx v s) s := by
  cases k with
  | fire item fired host =>
    obtain ⟨firing, ready⟩ := known
    obtain ⟨owner, boundary, found, interrupts⟩ := firing.found
    exact fire_held wired firing.unseeded firing.queued firing.site firing.hangs found interrupts firing.evented ready.start
  | cancel id x o =>
    obtain ⟨unseeded, site, ending, _, _⟩ := known
    exact cancel_held wired unseeded ending.keyed ending.around ⟨site, ending.cancelable⟩
  | bare id o =>
    obtain ⟨unseeded, site, baring, _, _⟩ := known
    exact K5bBared.bare_held wired unseeded baring.keyed ⟨site, baring.bareable⟩
  | pass o flows type_ =>
    obtain ⟨unseeded, passer, start, _, _, _⟩ := known
    exact K5bPasses.pass_held wired unseeded passer start
  | begin =>
    obtain ⟨unseeded, plain, typed, start, _⟩ := known
    exact K5bBegun.begin_held wired unseeded plain typed start
  | job =>
    obtain ⟨unseeded, target, marked, _, site, runless⟩ := known
    exact (K5bUnit.unit_held wired unseeded target marked site ⟨runless, K5bRaised.unheld_none site.rest.formed runless⟩).1
  | enter =>
    obtain ⟨unseeded, target, unmarked, plain, typed, start⟩ := known
    exact K5bArrived.arrive_held wired plain typed target unmarked unseeded start
  | guard =>
    obtain ⟨unseeded, target, unmarked, plain, typed, start⟩ := known
    exact K5bHosts.guard_held wired plain typed target unmarked unseeded start
  | nest =>
    obtain ⟨unseeded, target, unmarked, plain, typed, start_⟩ := known
    exact K5bInner.nest_held wired plain typed target unmarked unseeded start_
  | dial =>
    obtain ⟨unseeded, target, unmarked, plain, typed, start_⟩ := known
    exact K5bDialed.dial_held wired plain typed target unmarked unseeded start_

theorem Known.seat {k : Kind} (known : k.Known ctx v s) : ∀ id, k.own.acts = some id → id.scope = k.own.home := by
  cases k with
  | fire => rintro _ ⟨⟩; rfl
  | cancel => rintro _ ⟨⟩; rfl
  | bare => rintro _ ⟨⟩; rfl
  | pass => rintro _ ⟨⟩; exact PassStart.seat (PassKnown.start known)
  | begin => rintro _ ⟨⟩
  | job => rintro _ ⟨⟩
  | enter => rintro _ ⟨⟩
  | guard => rintro _ ⟨⟩
  | nest => rintro _ ⟨⟩
  | dial => rintro _ ⟨⟩

theorem idle_of (rest : Rested ctx.program s) : s.issuing = .ofRoot .seed := by
  have run := rest.running
  simp only [runningOf, Prod.mk.injEq] at run; exact run.1

/-- What a unit that ends all `host` owns removes. -/
theorem host_calm (formed : WellFormed ctx.program s) {host : OccurrenceId} {e : ElementId} {bears : ScopeOccurrenceId → ElementId} {ends : Bool} (stands : host.scope ∈ s.scopeMap)
    (interior : ∀ y ∈ s.owners.getD host ∅, ∀ entry, s.scopeMap[y]? = some entry → Interior ctx.program entry) : Calm ctx.program ⟨host.scope, some host, ends⟩ (hostEffect ctx e host bears s) s where
  writes _ no := no
  uses _ no := no
  ends _ no := no
  sole _ no := no
  acts _ same := congrArg some (Eq.symm same)
  homes := stands
  homed := ⟨_, .inl rfl, rfl⟩
  places place places := places.imp (fun same => by rw [show place = _ from same]) fun ⟨x, inside, same⟩ => ⟨host, rfl, by rw [show place = _ from same]; exact inside⟩
  removes _ removes := by obtain ⟨x, inside, rfl⟩ := removes; exact ⟨x, ⟨host, rfl, inside⟩, fun _ reached => reached.2.1⟩
  rooted := fire_rooted formed interior

theorem gone_same {id : OccurrenceId} {o : Occurrence} {c : Cell} (gone : Gone id o (taken v s) c) : Gone id o s c := by
  cases gone with
  | record => exact .record
  | itemOrdinal => exact .itemOrdinal
  | endRaised => exact .endRaised
  | ref => rw [taken_key]; exact .ref

theorem departed_same {id : OccurrenceId} {x : ScopeOccurrenceId} {o : Occurrence} {c : Cell} (departed : Departed id x o (taken v s) c) : Departed id x o s c := by
  cases departed with
  | gone gone => exact .gone (gone_same gone)
  | calls => exact .calls
  | scopeOrdinal lies => exact .scopeOrdinal lies
  | occurrenceOrdinal lies => exact .occurrenceOrdinal lies
  | left found called => exact .left found called

/-- The variables a cancellation touches stand in its region. -/
theorem cancel_bindings {id : OccurrenceId} {x y : ScopeOccurrenceId} {o : Occurrence} {name : String} (stands : x ∈ s.scopeMap)
    (touched : CancelReads id x o s (.binding y name) ∨ CancelWrites id x o s (.binding y name)) : y ∈ s.scopeMap ∧ Above y x := by
  refine ⟨?_, binding_inside touched⟩
  have leaves : Leaves x s (.binding y name) → y ∈ s.scopeMap := fun left => by
    cases left with
    | cleared clears => cases clears with | binding _ _ found => exact Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl)
    | binding => exact stands
  rcases touched with read | written
  · cases read with
    | withdrawn read => cases read with
      | own written _ => cases written with
        | hosted _ written => cases written
        | held _ written => cases written
      | hosted _ read => cases read with | own written => cases written
      | asks asked => cases asked
    | gone gone => cases gone
    | leaves read => cases read with | left left _ => exact leaves left
  · cases written with
    | withdrawn written => cases written with
      | hosted _ written => cases written
      | held _ written => cases written
    | gone gone => cases gone
    | leaves left => exact leaves left

theorem fire_tells (wired : Wired ctx) {item : OpenItem} {fired : Fired} {host : OccurrenceId} (known : (Kind.fire item fired host).Known ctx v s) : Tells (conditionReads ctx) ctx.program v (Kind.fire item fired host).own ((Kind.fire item fired host).effect ctx s) ((Kind.fire item fired host).wide ctx v s) s := by
  have rest := known.site.rest
  have formed := rest.formed
  have untabled := untabled_of formed (idle_of rest) known.site.unrun known.unseeded
  obtain ⟨firing, ready⟩ := known
  have seized := ready.seized
  have told : Told (conditionReads ctx) ctx.program v s _ _ := fire_told (element := fun _ => host.element) firing ready
  refine { unseeded := firing.unseeded, unrun := ready.start.site.unrun, seat := fun _ found => (by rw [ready.untokened] at found; cases found), unheld := nofun, waits := fun other stood same => ?_, calm := host_calm formed seized.stands ready.interior,
           writes := fun c written => .inr (told.writes c written), reads := fun c read => .inr ?_, bindings := fun y name _ read => ?_, unscanned := fun p read => ?_ }
  · exact (seized.waits other stood (Option.some.inj same).symm).2.2
  · rcases read with read | rfl | rfl | ⟨_, _, _, same, rfl⟩
    · exact told.reads c read
    · exact .own .taken
    · exact .placed (place := ⟨host.scope, item.element⟩) (.inl rfl) seized.stands (.scope (List.suffix_refl _))
    · cases same
      refine .known ⟨rfl, seized.record, ⟨⟨host.scope, item.element⟩, .inl rfl, rfl⟩, fun key other found at_ => ?_⟩ rfl
      have named := formed.distinct.items _ _ found
      subst named
      obtain ⟨_, used, free⟩ := seized.waits other found at_
      exact .resumes used ⟨_, rfl, rfl⟩ (by rw [free]; exact at_)
  · rcases read with (rim | read) | no | no | ⟨_, _, _, _, no⟩
    · cases rim
    · cases read with
      | own written => cases written with
        | hosted _ written => cases written
        | held _ written => cases written
      | hosted _ read => cases read with | own written => cases written
      | asks asked => cases asked
    all_goals cases no
  · rcases read with (rim | read) | no | no | ⟨_, _, _, _, no⟩
    · cases rim
    · exact absurd trivial (wipe_plain read)
    all_goals cases no

theorem cancel_tells (wired : Wired ctx) {id : OccurrenceId} {x : ScopeOccurrenceId} {o : Occurrence} (known : (Kind.cancel id x o).Known ctx v s) : Tells (conditionReads ctx) ctx.program v (Kind.cancel id x o).own ((Kind.cancel id x o).effect ctx s) ((Kind.cancel id x o).wide ctx v s) s := by
  have rest := known.site.rest
  have formed := rest.formed
  have untabled := untabled_of formed (idle_of rest) known.site.unrun known.unseeded
  obtain ⟨unseeded, site, ending, unheld, untokened⟩ := known
  have seized := ending.seized
  have inside : Own.region ⟨id.scope, some id, true⟩ s x := ⟨id, rfl, ending.region⟩
  have stands := owned_stands formed ending.region
  have record := ending.cancelable.record
  have told := named_told (e := id.element) (element := fun _ => id.element) site ending
  have extra : ∀ {c}, K5bCancels.Extra id x o (taken v s) c → (CancelReads id x o (taken v s) c ∨ CancelWrites id x o (taken v s) c) → Extra ⟨id.scope, some id, true⟩ s c := fun {c} extra touched => by
    rcases extra with departed | ⟨y, name, rfl⟩
    · exact .departed rfl rfl inside record (departed_same departed)
    · obtain ⟨stood, above⟩ := cancel_bindings (s := taken v s) stands touched
      exact .binding rfl stood inside above
  refine { unseeded, unrun := site.unrun, seat := fun _ found => (by rw [untokened] at found; cases found), unheld := fun _ _ same => Option.some.inj same ▸ unheld, waits := fun other stood same => ?_, calm := host_calm formed seized.stands ending.interior,
           writes := fun c written => ?_, reads := fun c read => ?_, bindings := fun y name _ read => ?_, unscanned := fun p read => ?_ }
  · exact (seized.waits other stood (Option.some.inj same).symm).2.2
  · by_cases is : K5bCancels.Extra id x o (taken v s) c
    · rcases written with rim | written
      · exact .inr (.own rim.owns)
      · exact .inl (extra is (.inr written))
    · exact .inr (told.writes c (written.imp_right fun written => ⟨written, is⟩))
  · rcases read with read | rfl | rfl | ⟨_, _, _, same, rfl⟩
    · by_cases is : K5bCancels.Extra id x o (taken v s) c
      · rcases read with rim | read
        · exact .inr (.own rim.owns)
        · exact .inl (extra is (.inl read))
      · exact .inr (told.reads c (read.imp_right fun read => ⟨read, is⟩))
    · exact .inr (.own .taken)
    · exact .inr (.placed (place := ⟨id.scope, id.element⟩) (.inl rfl) seized.stands (.scope (List.suffix_refl _)))
    · cases same
  · rcases read with (rim | read) | no | no | ⟨_, _, _, _, no⟩
    · cases rim
    · exact .inl (extra (.inr ⟨_, _, rfl⟩) (.inl read))
    all_goals cases no
  · rcases read with (rim | read) | no | no | ⟨_, _, _, _, no⟩
    · cases rim
    · cases read with
      | withdrawn read => exact absurd trivial (wipe_plain read)
      | gone gone => cases gone
      | leaves read => cases read with | left _ keyed => exact absurd trivial keyed
    all_goals cases no

theorem bare_tells (wired : Wired ctx) {id : OccurrenceId} {o : Occurrence} (known : (Kind.bare id o).Known ctx v s) : Tells (conditionReads ctx) ctx.program v (Kind.bare id o).own ((Kind.bare id o).effect ctx s) ((Kind.bare id o).wide ctx v s) s := by
  have rest := known.site.rest
  have formed := rest.formed
  have untabled := untabled_of formed (idle_of rest) known.site.unrun known.unseeded
  obtain ⟨unseeded, site, baring, unheld, untokened⟩ := known
  have seized := baring.seized
  have record := baring.bareable.record
  have told := baring.told (e := id.element) (element := fun _ => id.element) site
  refine { unseeded, unrun := site.unrun, seat := fun _ found => (by rw [untokened] at found; cases found), unheld := fun _ _ same => Option.some.inj same ▸ unheld, waits := fun other stood same => ?_,
           calm := host_calm formed seized.stands fun y inside => (K5bBared.unowned formed baring.bareable.owned y inside).elim,
           writes := fun c written => ?_, reads := fun c read => ?_, bindings := fun y name _ read => ?_, unscanned := fun p read => ?_ }
  · exact (seized.waits other stood (Option.some.inj same).symm).2.2
  · by_cases gone : Gone id o (taken v s) c
    · exact .inl (.gone rfl rfl record (gone_same gone))
    · exact .inr (told.writes c (written.imp_right fun written => ⟨written, gone⟩))
  · rcases read with read | rfl | rfl | ⟨_, _, _, same, rfl⟩
    · by_cases gone : Gone id o (taken v s) c
      · exact .inl (.gone rfl rfl record (gone_same gone))
      · exact .inr (told.reads c (read.imp_right fun read => ⟨read, gone⟩))
    · exact .inr (.own .taken)
    · exact .inr (.placed (place := ⟨id.scope, id.element⟩) (.inl rfl) seized.stands (.scope (List.suffix_refl _)))
    · cases same
  · rcases read with (rim | read) | no | no | ⟨_, _, _, _, no⟩
    · cases rim
    · cases read with
      | withdrawn read => cases read with
        | own written _ => cases written with
          | hosted _ written => cases written
          | held _ written => cases written
        | hosted _ read => cases read with | own written _ => cases written
        | asks asked => cases asked
      | gone gone => cases gone
    all_goals cases no
  · rcases read with (rim | read) | no | no | ⟨_, _, _, _, no⟩
    · cases rim
    · cases read with
      | withdrawn read => exact absurd trivial (wipe_plain read)
      | gone gone => cases gone
    all_goals cases no

theorem pass_tells (wired : Wired ctx) {o : Occurrence} {flows : List FlowId} {type_ : String} (known : (Kind.pass o flows type_).Known ctx v s) : Tells (conditionReads ctx) ctx.program v (Kind.pass o flows type_).own ((Kind.pass o flows type_).effect ctx s) ((Kind.pass o flows type_).wide ctx v s) s := by
  have rest := known.site.rest
  have formed := rest.formed
  have untabled := untabled_of formed (idle_of rest) known.site.unrun known.unseeded
  obtain ⟨unseeded, passer, start, stands, unheld, untokened⟩ := known
  have told := K5bPasses.rest_told start stands
  have seat := PassStart.seat start
  refine { unseeded, unrun := start.site.unrun, seat := fun _ found => (by rw [untokened] at found; cases found), unheld := fun _ _ same => Option.some.inj same ▸ unheld, waits := fun other stood same => ?_, calm := ?_,
           writes := fun c written => ?_, reads := fun c read => ?_, bindings := fun y name stood read => ?_, unscanned := fun p read => ?_ }
  · exact absurd (Option.some.inj same).symm (start.bare other (mem_itemList.mpr ⟨_, stood⟩)).1
  · exact { writes := fun _ no => no, uses := fun _ no => no, ends := fun _ no => no, sole := fun _ no => no, acts := fun _ same => congrArg some (Eq.symm same), homes := stands,
            homed := ⟨_, rfl, seat⟩, places := fun place same => .inl (by rw [show place = _ from same]; exact seat), removes := fun _ no => no.elim, rooted := fun _ reaches => absurd reaches K5bPasses.pass_reaches }
  · by_cases gone : Gone o.id o s c
    · exact .inl (.gone rfl rfl start.record gone)
    · exact .inr (told.writes c ⟨written, gone⟩)
  · have home : Read (conditionReads ctx) ctx.program v s (K5bQueues.idlingEffect o.id o.element) (.scope o.scope) := .placed (place := ⟨o.id.scope, o.element⟩) rfl (seat ▸ stands) (.scope (by rw [seat]; exact List.suffix_refl _))
    rcases read with read | rfl | rfl | ⟨_, _, _, same, rfl⟩
    · by_cases gone : Gone o.id o s c
      · exact .inl (.gone rfl rfl start.record gone)
      · exact .inr (told.reads c ⟨read, gone⟩)
    · exact .inr (.own .taken)
    · exact .inr home
    · cases same
  · rcases read with (brim | read) | no | no | ⟨_, _, _, _, no⟩
    · cases brim with | rim rim => cases rim
    · cases read with
      | own owned => cases owned with | binding _ entered => exact absurd ⟨_, _, _, rfl, entered⟩ (unentered formed untabled stood)
      | gone gone => cases gone
      | placed placed => cases placed
    all_goals cases no
  · rcases read with (brim | read) | no | no | ⟨_, _, _, _, no⟩
    · cases brim with | rim rim => cases rim
    · cases read with
      | own owned => cases owned
      | gone gone => cases gone
      | placed placed => cases placed
    all_goals cases no

theorem begin_tells (wired : Wired ctx) {task : ElementId} {scope : ScopeOccurrenceId} {header : Header} {payload : ActivityPayload} {work : UserWork} {type_ : String} (known : (Kind.begin task scope header payload work type_).Known ctx v s) : Tells (conditionReads ctx) ctx.program v (Kind.begin task scope header payload work type_).own ((Kind.begin task scope header payload work type_).effect ctx s) ((Kind.begin task scope header payload work type_).wide ctx v s) s := by
  have rest := known.site.rest
  have formed := rest.formed
  have untabled := untabled_of formed (idle_of rest) known.site.unrun known.unseeded
  obtain ⟨unseeded, plain, typed, start, untokened⟩ := known
  have told := K5bBegun.begin_told wired plain start
  refine { unseeded, unrun := start.site.unrun, seat := fun _ found => (by rw [untokened] at found; cases found), unheld := nofun, waits := fun _ _ no => (nomatch no), calm := ?_,
           writes := fun c written => .inr (told.writes c written), reads := fun c read => .inr ?_, bindings := fun y name stood read => .inr ?_, unscanned := fun p read => ?_ }
  · exact { writes := fun _ no => no, uses := fun _ no => no, ends := fun _ no => no, sole := fun _ no => no, acts := fun _ no => no.elim, homes := start.stands,
            homed := ⟨_, rfl, rfl⟩, places := fun place same => .inl (by rw [show place = _ from same]; rfl), removes := fun _ no => no.elim, rooted := fun _ reaches => absurd reaches K5bBegun.begin_reaches }
  · rcases read with read | rfl | rfl | ⟨_, _, _, same, rfl⟩
    · exact told.reads c read
    · exact .own .taken
    · exact .placed (place := ⟨scope, task⟩) rfl start.stands (.scope (List.suffix_refl _))
    · cases same
  · rcases read with (rim | read) | no | no | ⟨_, _, _, _, no⟩
    · cases rim
    · cases read with
      | own owned => cases owned with | binding _ entered => exact absurd ⟨_, _, _, rfl, entered⟩ (unentered formed untabled stood)
      | placed placed => cases placed
      | binding above _ => exact above
    all_goals cases no
  · rcases read with (rim | read) | no | no | ⟨_, _, _, _, no⟩
    · cases rim
    · cases read with
      | own owned => cases owned
      | placed placed => cases placed
    all_goals cases no

theorem job_tells (wired : Wired ctx) {flow : FlowId} {scope : ScopeOccurrenceId} {source : Option FlowSource} {element : ElementId} (known : (Kind.job flow scope source element).Known ctx v s) : Tells (conditionReads ctx) ctx.program v (Kind.job flow scope source element).own ((Kind.job flow scope source element).effect ctx s) ((Kind.job flow scope source element).wide ctx v s) s := by
  have rest := known.site.rest
  have formed := rest.formed
  have untabled := untabled_of formed (idle_of rest) known.site.unrun known.unseeded
  obtain ⟨unseeded, target, marked, _, site, runless⟩ := known
  have told := (K5bUnit.unit_held wired unseeded target marked site ⟨runless, K5bRaised.unheld_none formed runless⟩).2
  have stands : scope ∈ s.scopeMap := queued_stands formed site.queued
  have plain : ∀ {c}, (K5bUnit.cells ctx v flow scope element s).reads c → Owns v c ∨ Placed (K5bUnit.opened v s) scope c ∨ c = .clock ∨ c = .calls scope ∨ c = .scope scope := fun {c} read => by
    rcases read with own | read
    · exact .inl own
    · cases read with
      | picks read => cases read <;> simp
      | opens listed read =>
        obtain rfl := List.mem_singleton.mp listed
        cases read with
        | own own => exact .inl own
        | placed placed => exact .inr (.inl placed)
        | hosted hangs => cases hangs
  refine { unseeded, unrun := site.unrun, seat := fun token found => ?_, unheld := nofun, waits := fun _ _ no => (nomatch no), calm := ?_,
           writes := fun c written => .inr (told.writes c written), reads := fun c read => .inr ?_, bindings := fun y name stood read => .inr ?_, unscanned := fun p read => ?_ }
  · rw [site.queued] at found; cases found; rfl
  · exact { writes := fun _ no => no, uses := fun _ no => no, ends := fun _ no => no, sole := fun _ no => no.elim, acts := fun _ no => no.elim, homes := stands,
            homed := ⟨_, rfl, rfl⟩, places := fun place same => .inl (by rw [show place = _ from same]; rfl), removes := fun _ no => no.elim, rooted := fun _ reaches => by obtain ⟨_, _, _, _, no, _⟩ := reaches; exact no.elim }
  · rcases read with read | rfl | rfl | ⟨_, _, _, same, rfl⟩
    · exact told.reads c read
    · exact .own .taken
    · exact .placed (place := ⟨scope, element⟩) rfl stands (.scope (List.suffix_refl _))
    · cases same
  · rcases read with read | no | no | ⟨_, _, _, _, no⟩
    · rcases plain read with own | placed | no | no | no
      · cases own with | binding _ entered => exact absurd ⟨_, _, _, rfl, entered⟩ (unentered formed untabled stood)
      · cases placed
      all_goals cases no
    all_goals cases no
  · rcases read with read | no | no | ⟨_, _, _, _, no⟩
    · rcases plain read with own | placed | no | no | no
      · cases own
      · cases placed
      all_goals cases no
    all_goals cases no

theorem enter_tells (wired : Wired ctx) {flow : FlowId} {scope : ScopeOccurrenceId} {source : Option FlowSource} {task : ElementId} {header : Header} {payload : ActivityPayload} {work : UserWork} {type_ : String} (known : (Kind.enter flow scope source task header payload work type_).Known ctx v s) : Tells (conditionReads ctx) ctx.program v (Kind.enter flow scope source task header payload work type_).own ((Kind.enter flow scope source task header payload work type_).effect ctx s) ((Kind.enter flow scope source task header payload work type_).wide ctx v s) s := by
  have rest := known.site.rest
  have formed := rest.formed
  have untabled := untabled_of formed (idle_of rest) known.site.unrun known.unseeded
  obtain ⟨unseeded, target, _, plain, typed, start⟩ := known
  have stands : scope ∈ s.scopeMap := queued_stands formed start.site.queued
  have told := K5bArrived.arrive_told (v := v) wired plain stands
  refine { unseeded, unrun := start.site.unrun, seat := fun token found => ?_, unheld := nofun, waits := fun _ _ no => (nomatch no), calm := ?_,
           writes := fun c written => .inr (told.writes c written), reads := fun c read => .inr ?_, bindings := fun y name stood read => .inr ?_, unscanned := fun p read => ?_ }
  · rw [start.site.queued] at found; cases found; rfl
  · exact { writes := fun _ no => no, uses := fun _ no => no, ends := fun _ no => no, sole := fun _ no => no, acts := fun _ no => no.elim, homes := stands,
            homed := ⟨_, rfl, rfl⟩, places := fun place same => .inl (by rw [show place = _ from same]; rfl), removes := fun _ no => no.elim, rooted := fun _ reaches => absurd reaches K5bBegun.begin_reaches }
  · rcases read with read | rfl | rfl | ⟨_, _, _, same, rfl⟩
    · exact told.reads c read
    · exact .own .taken
    · exact .placed (place := ⟨scope, task⟩) rfl stands (.scope (List.suffix_refl _))
    · cases same
  · rcases read with read | no | no | ⟨_, _, _, _, no⟩
    · cases read with
      | own owned => cases owned with | binding _ entered => exact absurd ⟨_, _, _, rfl, entered⟩ (unentered formed untabled stood)
      | placed placed => cases placed
      | binding above _ => exact above
    all_goals cases no
  · rcases read with read | no | no | ⟨_, _, _, _, no⟩
    · cases read with
      | own owned => cases owned
      | placed placed => cases placed
    all_goals cases no

theorem guard_tells (wired : Wired ctx) {flow : FlowId} {scope : ScopeOccurrenceId} {source : Option FlowSource} {task : ElementId} {header : Header} {payload : ActivityPayload} {work : UserWork} {type_ : String} (known : (Kind.guard flow scope source task header payload work type_).Known ctx v s) : Tells (conditionReads ctx) ctx.program v (Kind.guard flow scope source task header payload work type_).own ((Kind.guard flow scope source task header payload work type_).effect ctx s) ((Kind.guard flow scope source task header payload work type_).wide ctx v s) s := by
  have rest := known.site.rest
  have formed := rest.formed
  have untabled := untabled_of formed (idle_of rest) known.site.unrun known.unseeded
  obtain ⟨unseeded, target, _, plain, typed, start⟩ := known
  have stands : scope ∈ s.scopeMap := queued_stands formed start.site.queued
  refine { unseeded, unrun := start.site.unrun, seat := fun token found => ?_, unheld := nofun, waits := fun _ _ no => (nomatch no), calm := ?_,
           writes := fun c written => .inr written, reads := fun c read => .inr ?_, bindings := fun y name stood read => .inr ?_, unscanned := fun p read => ?_ }
  · rw [start.site.queued] at found; cases found; rfl
  · exact { writes := fun _ no => no, uses := fun _ no => no, ends := fun _ no => no, sole := fun _ no => no, acts := fun _ no => no.elim, homes := stands,
            homed := ⟨_, rfl, rfl⟩, places := fun place same => .inl (by rw [show place = _ from same]; rfl), removes := fun _ no => no.elim,
            rooted := fun _ reaches => by obtain ⟨_, _, _, _, removes, _⟩ := reaches; exact removes.elim }
  · rcases read with read | rfl | rfl | ⟨_, _, _, same, rfl⟩
    · exact K5bHosts.guard_reads formed read
    · exact .own .taken
    · exact .placed (place := ⟨scope, task⟩) rfl stands (.scope (List.suffix_refl _))
    · cases same
  · rcases read with read | no | no | ⟨_, _, _, _, no⟩
    · exact K5bHosts.guard_binding formed untabled stood read
    all_goals cases no
  · rcases read with read | no | no | ⟨_, _, _, _, no⟩
    · exact read.2 p rfl
    all_goals cases no

theorem nest_tells (wired : Wired ctx) {flow : FlowId} {scope : ScopeOccurrenceId} {source : Option FlowSource} {sub : ElementId} {header : Header} {payload : ScopePayload} {start : ElementId} {type_ : String} (known : (Kind.nest flow scope source sub header payload start type_).Known ctx v s) : Tells (conditionReads ctx) ctx.program v (Kind.nest flow scope source sub header payload start type_).own ((Kind.nest flow scope source sub header payload start type_).effect ctx s) ((Kind.nest flow scope source sub header payload start type_).wide ctx v s) s := by
  have rest := known.site.rest
  have formed := rest.formed
  have untabled := untabled_of formed (idle_of rest) known.site.unrun known.unseeded
  obtain ⟨unseeded, target, _, plain, typed, start_⟩ := known
  have stands : scope ∈ s.scopeMap := queued_stands formed start_.site.queued
  refine { unseeded, unrun := start_.site.unrun, seat := fun token found => ?_, unheld := nofun, waits := fun _ _ no => (nomatch no), calm := ?_,
           writes := fun c written => .inr (.own written), reads := fun c read => .inr ?_, bindings := fun y name stood read => .inr ?_, unscanned := fun p read => ?_ }
  · rw [start_.site.queued] at found; cases found; rfl
  · exact { writes := fun _ no => no, uses := fun _ no => no, ends := fun _ no => no, sole := fun _ no => no.elim, acts := fun _ no => no.elim, homes := stands,
            homed := ⟨_, rfl, rfl⟩, places := fun place same => .inl (by rw [show place = _ from same]; rfl), removes := fun _ no => no.elim, rooted := fun _ reaches => by obtain ⟨_, _, _, _, no, _⟩ := reaches; exact no.elim }
  · rcases read with read | rfl | rfl | ⟨_, _, _, same, rfl⟩
    · cases read with
      | own owned => exact .own owned
      | placed placed => exact .placed (place := ⟨scope, sub⟩) rfl stands placed
    · exact .own .taken
    · exact .placed (place := ⟨scope, sub⟩) rfl stands (.scope (List.suffix_refl _))
    · cases same
  · rcases read with read | no | no | ⟨_, _, _, _, no⟩
    · cases read with
      | own owned => cases owned with | binding _ entered => exact absurd ⟨_, _, _, rfl, entered⟩ (unentered formed untabled stood)
      | placed placed => cases placed
    all_goals cases no
  · rcases read with read | no | no | ⟨_, _, _, _, no⟩
    · cases read with
      | own owned => cases owned
      | placed placed => cases placed
    all_goals cases no

theorem dial_tells (wired : Wired ctx) {flow : FlowId} {scope : ScopeOccurrenceId} {source : Option FlowSource} {task : ElementId} {header : Header} {payload : ActivityPayload} {work : CallWork} {called : K5bCalls.Calling} {type_ : String} (known : (Kind.dial flow scope source task header payload work called type_).Known ctx v s) : Tells (conditionReads ctx) ctx.program v (Kind.dial flow scope source task header payload work called type_).own ((Kind.dial flow scope source task header payload work called type_).effect ctx s) ((Kind.dial flow scope source task header payload work called type_).wide ctx v s) s := by
  have rest := known.site.rest
  have formed := rest.formed
  have untabled := untabled_of formed (idle_of rest) known.site.unrun known.unseeded
  obtain ⟨unseeded, target, _, plain, typed, start_⟩ := known
  have stands : scope ∈ s.scopeMap := queued_stands formed start_.site.queued
  refine { unseeded, unrun := start_.site.unrun, seat := fun token found => ?_, unheld := nofun, waits := fun _ _ no => (nomatch no), calm := ?_,
           writes := fun c written => .inr (.own written), reads := fun c read => .inr ?_, bindings := fun y name stood read => .inr ?_, unscanned := fun p read => ?_ }
  · rw [start_.site.queued] at found; cases found; rfl
  · exact { writes := fun _ no => no, uses := fun _ no => no, ends := fun _ no => no, sole := fun _ no => no.elim, acts := fun _ no => no.elim, homes := stands,
            homed := ⟨_, rfl, rfl⟩, places := fun place same => .inl (by rw [show place = _ from same]; rfl), removes := fun _ no => no.elim, rooted := fun _ reaches => by obtain ⟨_, _, _, _, no, _⟩ := reaches; exact no.elim }
  · rcases read with read | rfl | rfl | ⟨_, _, _, same, rfl⟩
    · cases read with
      | own owned => exact .own owned
      | placed placed => exact .placed (place := ⟨scope, task⟩) rfl stands placed
    · exact .own .taken
    · exact .placed (place := ⟨scope, task⟩) rfl stands (.scope (List.suffix_refl _))
    · cases same
  · rcases read with read | no | no | ⟨_, _, _, _, no⟩
    · cases read with
      | own owned => cases owned with | binding _ entered => exact absurd ⟨_, _, _, rfl, entered⟩ (unentered formed untabled stood)
      | placed placed => cases placed
    all_goals cases no
  · rcases read with read | no | no | ⟨_, _, _, _, no⟩
    · cases read with
      | own owned => cases owned
      | placed placed => cases placed
    all_goals cases no

/-- **Each kind tells its cells**, those its start asks of the state included. -/
theorem Known.tells (wired : Wired ctx) {k : Kind} (known : k.Known ctx v s) : Tells (conditionReads ctx) ctx.program v k.own (k.effect ctx s) (k.wide ctx v s) s := by
  cases k with
  | fire => exact fire_tells wired known
  | cancel => exact cancel_tells wired known
  | bare => exact bare_tells wired known
  | pass => exact pass_tells wired known
  | begin => exact begin_tells wired known
  | job => exact job_tells wired known
  | enter => exact enter_tells wired known
  | guard => exact guard_tells wired known
  | nest => exact nest_tells wired known
  | dial => exact dial_tells wired known

end Kind

end K5bGeneral
