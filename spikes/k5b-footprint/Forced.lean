module

public import Casts
public import Closes
public import Squares
import all Accounts
import all Allots
import all Alone
import all Arrived
import all Bared
import all Batch
import all Begins
import all Begun
import all Born
import all Broods
import all Cancels
import all Casting
import all Casts
import all Caught
import all Closers
import all Closes
import all Counts
import all Crosses
import all Crossing
import all Due
import all Enters
import all EqualBegin
import all EqualBound
import all EqualCompact
import all EqualEffect
import all EqualHook
import all EqualLeave
import all EqualNames
import all EqualScan
import all EqualSettled
import all EqualTask
import all EqualWrite
import all Exchange
import all Exits
import all Fired
import all Fork
import all Growing
import all Guarded
import all Heirs
import all Homing
import all Hosted
import all Hosts
import all Inner
import all Jobs
import all Joining
import all Kernel.Feature.Compensation
import all Kernel.Feature.Data
import all Kernel.Feature.Flow
import all Kernel.Feature.Propagation
import all Kernel.Feature.Propagation.Throws
import all Kernel.Feature.Scopes
import all Kernel.Feature.Subscriptions
import all Kernel.Feature.Subscriptions.Conditions
import all Kernel.Feature.Work
import all Kernel.Hooks
import all Kernel.IL.Types
import all Kernel.Laws.Hooks
import all Kernel.Laws.IL.Reads
import all Kernel.Laws.State
import all Kernel.Laws.Step
import all Kernel.Registry
import all Kernel.State
import all Kernel.State.Busy
import all Kernel.State.Draft
import all Kernel.State.Items
import all Kernel.State.ParkedOrder
import all Kernel.State.Removal
import all Kernel.State.Token
import all Kernel.State.Tree
import all Kernel.State.Wait
import all Kernel.Step
import all Kernel.Step.Begin
import all Kernel.Step.Commit
import all Kernel.Step.Finish
import all Kernel.Step.Jobs
import all Kernel.Step.Offer
import all Kernel.Step.Order
import all Kernel.Step.Outputs
import all Kernel.Step.Release
import all Kernel.Step.Stale
import all Kinds
import all Lanes
import all Leads
import all Leaves
import all Lineage
import all Lines
import all Meeting
import all Mingling
import all Mixed
import all Mixing
import all Moves
import all Neighbours
import all Opens
import all Own
import all Pair
import all Passages
import all Passers
import all Passes
import all Paths
import all Queued
import all Raised
import all Removes
import all Scoped
import all Settles
import all Siblings
import all Signalled
import all Solo
import all Squares
import all Stages
import all Standing
import all Strands
import all Strangers
import all Stretch
import all Survive
import all Swaps
import all Tallied
import all Tells
import all Tended
import all Throughs
import all Thrown
import all Ties
import all Twins
import all Tying
import all Unit
import all Works
import all Writes

/-!
# Spike (K5b, sixteenth pilot): a choice exchanged together with what it forces

Under `Due` a queued signal is offered before any token. A token that reaches a heard Signal throw therefore forces the firings, what each firing withdraws
and completes, and the throw's own completion, before the other token is offered again. The two exchange as such a stretch.
-/

@[expose] public section

namespace K5bCasting

open Kernel Kernel.Step Kernel.Laws.Step Kernel.Proofs.Concurrency Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Metered Kernel.Proofs.Concurrency.Schedules
open K5bDue K5bTies K5bTwins K5bGeneral K5bOffered K5bUnit K5bSignalled Kernel.Proofs.Concurrency.Bridge
open K5bExchange (SquareAt Part Runs)
open Kernel.Laws.State hiding ordered HangsOn Fired
open K5bAccuracy (Wired)

local instance waitsForced : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t u : State} {v w : UnitKey} {flow flow' : FlowId} {source source' : Option FlowSource} {e : ElementId} {scope scope' : ScopeOccurrenceId} {header : Header} {payload : EventPayload} {record : SignalThrow} {type_ : String}

/-- What the closure offers for a waiting token. -/
abbrev offers (w : UnitKey) (flow : FlowId) (scope : ScopeOccurrenceId) (source : Option FlowSource) : Action := .unit (.token w (.flow flow scope source))

/-- A stretch is going on: some signal is queued. -/
def Busy (c : Config) : Prop := c.over = false ∧ c.round = [] ∧ c.state.status = .running ∧ ∃ (k : UnitKey) (sig : Signal), c.state.queuedSignals[k]? = some sig

/-- **The unit beside a stretch**, as a stretch sees it: any unit that writes nothing, whatever kind it is. -/
structure Rival where
  key : UnitKey
  own : Own
  effect : State → Effect
  foot : State → Foot
  wide : State → Foot
  run : State → Outcome
  Known : State → Prop
  Holds : State → State → Prop

/-- It is a neighbour wherever it is known, and stays known beside whatever leaves what it reads. -/
structure Rival.Lasting (ctx : Ctx) (y : Rival) : Prop where
  near : ∀ {s}, Whole ctx s → y.Known s → K5bClosers.Neighbour ctx y.key y.own (y.effect s) (y.foot s) (y.wide s) y.run (y.Holds s) s
  lasts : ∀ {s t} {p : Own}, Whole ctx s → y.Known s → Sep s p y.own → (∀ item : OpenItem, s.openItems[item.id]? = some item → p.acts = some item.id.occurrence → item.attachedTo = none) → Adds p s t → Whole ctx t →
    (∀ c, (y.wide s).reads c → c ≠ .running → c.Agree s t) → y.Known t

/-- A token waits for it, and it queues no signal. -/
structure Rival.Waits_ (ctx : Ctx) (y : Rival) (w : UnitKey) (flow : FlowId) (scope : ScopeOccurrenceId) (source : Option FlowSource) : Prop where
  lasting : y.Lasting ctx
  key : y.key = w
  run : y.run = tokenUnit Registry.hooks ctx w (.flow flow scope source)
  queued : ∀ {s}, y.Known s → s.queuedTokens[w]? = some (.flow flow scope source)
  rest : ∀ {s}, y.Known s → Rested ctx.program s
  quiet : ∀ {s t}, y.Known s → y.run s = .ok t → t.queuedSignals = s.queuedSignals

/-- A kind is such a unit. -/
abbrev rival (ctx : Ctx) (y : Job) : Rival where
  key := y.1
  own := y.2.own
  effect s := y.2.effect ctx s
  foot s := y.2.foot ctx y.1 s
  wide s := y.2.wide ctx y.1 s
  run := y.2.next.run ctx y.1
  Known := y.2.Known ctx y.1
  Holds s := y.2.Holds ctx y.1 s

/-- **What a forced unit says beside a token that waits**: its own footprint, as any unit states it, and that it works elsewhere. -/
structure Aside (ctx : Ctx) (y : Rival) (s : State) (key : UnitKey) (sig : Signal) : Prop where
  unit : ∃ own effect F W Holds, K5bClosers.Neighbour ctx key own effect F W (act ctx key sig) Holds s ∧ Sep s own y.own
  unrelated : Unrelated key y.key

/-- **What must hold in between, and only there**: `J` says of whatever signal is due that it is such a unit, and is kept by it. Which kinds of unit
these are is nobody's concern here. -/
structure Forces (ctx : Ctx) (y : Rival) (J : State → Prop) : Prop where
  aside : ∀ {s key sig}, J s → y.Known s → Whole ctx s → Heads s key sig → Clear s key → Aside ctx y s key sig
  next : ∀ {s t key sig}, J s → y.Known s → Whole ctx s → Heads s key sig → Clear s key → act ctx key sig s = .ok t → J t

/-- What is known at each state of a stretch. **Local to the exchange.** -/
structure Mid (ctx : Ctx) (y : Rival) (J : State → Prop) (c : Config) : Prop where
  over : c.over = false
  round : c.round = []
  running : c.state.status = .running
  whole : Whole ctx c.state
  known : y.Known c.state
  inside : J c.state

theorem silent_of {c : Config} (over : c.over = false) (round : c.round = []) (running : c.state.status = .running) (free : ¬ Busy c) : ∀ k : UnitKey, c.state.queuedSignals[k]? = none := fun k => by
  cases found : c.state.queuedSignals[k]? with
  | none => rfl
  | some sig => exact (free ⟨over, round, running, k, sig, found⟩).elim

/-- Where a signal is queued, the least of all is due. -/
theorem loud_due {k : UnitKey} {sig : Signal} (queued : s.queuedSignals[k]? = some sig) : ∃ e, Due s e := by
  cases first : firstBreadth s.queuedSignals with
  | none =>
    have empty := firstBreadth_eq_none.mp first
    have := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr queued
    rw [empty] at this; cases this
  | some p => exact ⟨_, first_due (u := p.1) (sig := p.2) first⟩

theorem Busy.offers {c : Config} (busy : Busy c) : ∃ a, (closure Registry.hooks ctx).offered c a := by
  obtain ⟨over, round, running, k, sig, queued⟩ := busy
  obtain ⟨e, due⟩ := loud_due queued
  exact ⟨.unit e, over, running, round, due⟩

theorem token_run {c c' : Config} : (closure Registry.hooks ctx).run (offers w flow scope source) c = some c' ↔ ∃ t, tokenUnit Registry.hooks ctx w (.flow flow scope source) c.state = .ok t ∧ c' = ⟨[], false, t⟩ := by
  rw [offers, unit_run]
  have same : ranUnit Registry.hooks ctx (.token w (.flow flow scope source)) c.state = (tokenUnit Registry.hooks ctx w (.flow flow scope source) c.state).toOption := by
    unfold ranUnit
    simp only [tokenUnit, runEnabled]
    cases moveToken Registry.hooks ctx w (.flow flow scope source) (c.state.takeToken w) <;> rfl
  refine exists_congr fun t => and_congr_left fun _ => ?_
  rw [same]
  cases tokenUnit Registry.hooks ctx w (.flow flow scope source) c.state <;> simp [Except.toOption]

theorem token_offered {c : Config} (over : c.over = false) (round : c.round = []) (running : c.state.status = .running) (silent : ∀ k : UnitKey, c.state.queuedSignals[k]? = none) (waits : c.state.queuedTokens[w]? = some (.flow flow scope source)) :
    (closure Registry.hooks ctx).offered c (offers w flow scope source) := ⟨over, running, round, (due_rest silent).mpr (.inl ⟨_, _, rfl, waits⟩)⟩

/-- The offers of a stretch depend on its queue alone. -/
theorem still_due {c : Config} {t : State} {key : UnitKey} {sig : Signal} (same : t.queuedSignals = c.state.queuedSignals) (head : Heads c.state key sig) (clear : Clear c.state key) : Due t (.signal key sig (batchOf key)) :=
  (due_signal (same ▸ head.queued)).mpr ⟨key, sig, rfl, ⟨same ▸ head.queued, fun k other found => head.least k other (same ▸ found)⟩, fun k sig found => clear k sig (same ▸ found)⟩

/-- A unit that goes on with less than the instance leaves its status. -/
theorem neighbour_status {q : Own} {e' : Effect} {F W : Foot} {run : State → Outcome} {Holds : State → Prop} (rest : Rested ctx.program s) (b : K5bClosers.Neighbour ctx w q e' F W run Holds s) (ran : run s = .ok t) : t.status = s.status := by
  have := b.still ran (c := .status) fun written => by
    rcases b.tells.writes _ (b.writes _ written) with extra | wrote
    · cases extra with
      | gone _ _ _ gone => cases gone
      | departed _ _ _ _ departed => cases departed with | gone gone => cases gone
    · cases wrote with
      | own owned => cases owned
      | solely _ _ named => obtain ⟨_, no⟩ := named; cases no
      | acted _ acted => cases acted
      | taken _ _ held => cases held
      | removed _ _ _ _ clears => cases clears
      | closing _ closed => cases closed
      | counting _ counted => cases counted
      | ended removes whole places stands final =>
        obtain ⟨x, ⟨id, acts, inside⟩, reach⟩ := b.tells.calm.removes _ removes
        exact owned_strict rest.formed inside (by rw [b.seat _ acts]; exact reach ⟨q.home, ⟨""⟩⟩ (whole ⟨q.home, ⟨""⟩⟩ b.tells.calm.homes))
      | unhosted _ no => cases no
      | gone _ no => cases no
      | marked _ _ _ no => cases no
  exact this

/-- The other token: a plain User Task's, which queues no signal. -/
theorem begins_quiet {y : Job} (wired : Wired ctx) (begins : Begins ctx w flow scope source y) (known : y.2.Known ctx y.1 s) (ran : y.2.next.run ctx y.1 s = .ok t) : t.queuedSignals = s.queuedSignals := by
  obtain ⟨_, _, _, _, _, rfl, -⟩ := begins
  exact enter_signals wired known ran

theorem begins_token {y : Job} (begins : Begins ctx w flow scope source y) : y.1 = w ∧ y.2.next = .token flow scope source := by
  obtain ⟨_, _, _, _, _, rfl, -⟩ := begins; exact ⟨rfl, rfl⟩

theorem begins_run {y : Job} (begins : Begins ctx w flow scope source y) {c c' : Config} : (closure Registry.hooks ctx).run (offers w flow scope source) c = some c' ↔ ∃ t, y.2.next.run ctx y.1 c.state = .ok t ∧ c' = ⟨[], false, t⟩ := by
  obtain ⟨one, two⟩ := begins_token begins
  rw [token_run, one, two]; rfl

theorem Rival.Waits_.runs {y : Rival} (waits : y.Waits_ ctx w flow scope source) {c c' : Config} : (closure Registry.hooks ctx).run (offers w flow scope source) c = some c' ↔ ∃ t, y.run c.state = .ok t ∧ c' = ⟨[], false, t⟩ := by
  rw [token_run, waits.run]

/-- **A kind lasts beside any stretch.** -/
theorem kind_lasting (wired : Wired ctx) (asked : Asked ctx.program) (y : Job) : (rival ctx y).Lasting ctx where
  near whole known := K5bClosers.known_neighbour wired asked whole known
  lasts whole known sep waits adds whole' same := (K5bClosers.kind_lasts wired whole.bound known sep waits adds whole'.mixed.placed.1 fun {c} reads own => same c reads own).1

/-- A token about to begin a plain User Task. -/
theorem begins_waits (wired : Wired ctx) (asked : Asked ctx.program) {y : Job} (begins : Begins ctx w flow scope source y) : (rival ctx y).Waits_ ctx w flow scope source where
  lasting := kind_lasting wired asked y
  key := (begins_token begins).1
  run := by obtain ⟨one, two⟩ := begins_token begins; funext s; show y.2.next.run ctx y.1 s = _; rw [one, two]; rfl
  queued known := by have queued := known.site.queued; obtain ⟨one, two⟩ := begins_token begins; rw [one, two] at queued; exact queued
  rest known := known.site.rest
  quiet known ran := begins_quiet wired begins known ran

theorem signal_run {key : UnitKey} {sig : Signal} {b : UnitKey} {c c' : Config} : (closure Registry.hooks ctx).run (.unit (.signal key sig b)) c = some c' ↔ ∃ t, act ctx key sig c.state = .ok t ∧ c' = ⟨[], false, t⟩ := by
  rw [unit_run]
  have same : ranUnit Registry.hooks ctx (.signal key sig b) c.state = (act ctx key sig c.state).toOption := by
    unfold ranUnit
    simp only [act, runEnabled]
    cases microStep Registry.hooks ctx key (.signal (signalName sig)) none State.root (dispatchSignal Registry.hooks ctx sig) { c.state with queuedSignals := c.state.queuedSignals.erase key } <;> rfl
  refine exists_congr fun t => and_congr_left fun _ => ?_
  rw [same]
  cases act ctx key sig c.state <;> simp [Except.toOption]

section stretch
variable (wired : Wired ctx) (asked : Asked ctx.program) {y : Rival} {J : State → Prop} (waits : y.Waits_ ctx w flow scope source) (forces : Forces ctx y J)
include wired asked waits forces

/-- **One cell**: what the stretch offers next and the token that waits run in either order, and the stretch goes on. -/
theorem Mid.cell {c : Config} (mid : Mid ctx y J c) (busy : Busy c) {a : Action} (offered : (closure Registry.hooks ctx).offered c a) :
    (∀ {c'}, (closure Registry.hooks ctx).run a c = some c' → Mid ctx y J c' ∧
      ∀ {u}, (closure Registry.hooks ctx).run (offers w flow scope source) c' = some u → ∃ b, (closure Registry.hooks ctx).run (offers w flow scope source) c = some b ∧ (closure Registry.hooks ctx).offered b a ∧ (closure Registry.hooks ctx).run a b = some u) ∧
    ∀ {b u}, (closure Registry.hooks ctx).run (offers w flow scope source) c = some b → (closure Registry.hooks ctx).run a b = some u →
      ∃ c', (closure Registry.hooks ctx).run a c = some c' ∧ (closure Registry.hooks ctx).run (offers w flow scope source) c' = some u := by
  obtain ⟨-, round, -, k, sig, queued⟩ := busy
  obtain ⟨e, rfl, due⟩ := K5bLanes.only_units round (loud_due queued).choose_spec offered
  obtain ⟨key, sig, rfl, head, clear⟩ := (due_signal queued).mp due
  obtain ⟨own, effect, F, W, Holds, near, sep⟩ := (forces.aside mid.inside mid.known mid.whole head clear).unit
  have unrelated := (forces.aside mid.inside mid.known mid.whole head clear).unrelated
  have rest := (waits.rest mid.known)
  have token := waits.lasting.near mid.whole mid.known
  constructor
  · intro c' ran
    obtain ⟨t, made, rfl⟩ := signal_run.mp ran
    have cells := (tells_apart rest.formed (Kind.idle_of rest) mid.whole.called near.tells token.tells sep unrelated near.seat token.seat).1
    have stays := waits.lasting.lasts mid.whole mid.known sep near.tells.waits (near.adds t made) (near.whole t made) fun c reads own => near.still made fun written => (cells c (near.writes c written) own).1 reads
    refine ⟨⟨rfl, rfl, (neighbour_status rest near made).trans mid.running, near.whole t made, stays, forces.next mid.inside mid.known mid.whole head clear made⟩, fun {u} ran' => ?_⟩
    obtain ⟨z, made', rfl⟩ := waits.runs.mp ran'
    obtain ⟨b, one, two⟩ := K5bClosers.neighbours_meet mid.whole rest near token sep unrelated made made'
    exact ⟨⟨[], false, b⟩, waits.runs.mpr ⟨b, one, rfl⟩, ⟨rfl, (neighbour_status rest token one).trans mid.running, rfl, still_due (waits.quiet mid.known one) head clear⟩, signal_run.mpr ⟨z, two, rfl⟩⟩
  · intro b u ran ran'
    obtain ⟨b, made, rfl⟩ := waits.runs.mp ran
    obtain ⟨z, made', rfl⟩ := signal_run.mp ran'
    obtain ⟨t, one, two⟩ := K5bClosers.neighbours_meet mid.whole rest token near sep.symm (K5bGeneral.Unrelated.symm unrelated) made made'
    exact ⟨⟨[], false, t⟩, signal_run.mpr ⟨t, one, rfl⟩, waits.runs.mpr ⟨z, two, rfl⟩⟩

omit forces in
theorem Mid.token_rests {c b : Config} (mid : Mid ctx y J c) (ran : (closure Registry.hooks ctx).run (offers w flow scope source) c = some b) :
    b.over = false ∧ b.round = [] ∧ b.state.status = .running ∧ b.state.queuedSignals = c.state.queuedSignals := by
  obtain ⟨t, made, rfl⟩ := waits.runs.mp ran
  exact ⟨rfl, rfl, (neighbour_status (waits.rest mid.known) (waits.lasting.near mid.whole mid.known) made).trans mid.running, waits.quiet mid.known made⟩

omit wired asked forces in
theorem Mid.token_waits {c : Config} (mid : Mid ctx y J c) : c.state.queuedTokens[w]? = some (.flow flow scope source) := by
  exact waits.queued mid.known

/-- **The token moves in front of the whole stretch.** -/
theorem Mid.before {c m : Config} {as : List Action} (mid : Mid ctx y J c) (part : Part (closure Registry.hooks ctx) Busy c as m) :
    Mid ctx y J m ∧ ∀ {u}, (closure Registry.hooks ctx).run (offers w flow scope source) m = some u → ∃ b, (closure Registry.hooks ctx).run (offers w flow scope source) c = some b ∧ Runs (closure Registry.hooks ctx) b as u := by
  induction part with
  | nil => exact ⟨mid, fun ran => ⟨_, ran, .nil⟩⟩
  | snoc part busy offered ran ih =>
    obtain ⟨there, back⟩ := ih
    obtain ⟨next, swap⟩ := (there.cell wired asked waits forces busy offered).1 ran
    refine ⟨next, fun ran' => ?_⟩
    obtain ⟨b, one, stands, two⟩ := swap ran'
    obtain ⟨a', first, run⟩ := back one
    exact ⟨a', first, run.snoc stands two⟩

/-- **The token moves behind the whole stretch.** -/
theorem Mid.behind {c b m : Config} {as : List Action} (mid : Mid ctx y J c) (ran : (closure Registry.hooks ctx).run (offers w flow scope source) c = some b) (part : Part (closure Registry.hooks ctx) Busy b as m) :
    ∃ l, Runs (closure Registry.hooks ctx) c as l ∧ Mid ctx y J l ∧ (closure Registry.hooks ctx).run (offers w flow scope source) l = some m := by
  induction part with
  | nil => exact ⟨c, .nil, mid, ran⟩
  | @snoc as m next t part busy offered made ih =>
    obtain ⟨l, run, there, last⟩ := ih
    obtain ⟨_, _, _, same⟩ := there.token_rests wired asked waits last
    have busy' : Busy l := ⟨there.over, there.round, there.running, same ▸ busy.2.2.2⟩
    have offered' : (closure Registry.hooks ctx).offered l next := by
      obtain ⟨e, rfl, due⟩ := K5bLanes.only_units busy.2.1 (loud_due busy.2.2.2.choose_spec.choose_spec).choose_spec offered
      obtain ⟨_, _, _, k, sig, queued⟩ := busy
      obtain ⟨key, sig', rfl, head, clear⟩ := (due_signal queued).mp due
      exact ⟨there.over, there.running, there.round, still_due same.symm head clear⟩
    have cell := there.cell wired asked waits forces busy' offered'
    obtain ⟨c', one, two⟩ := cell.2 last made
    exact ⟨c', run.snoc offered' one, (cell.1 one).1, two⟩

/-- What waits where a token is about to reach a heard throw, beside another token. -/
structure Fork_ (ctx : Ctx) (v : UnitKey) (flow : FlowId) (scope : ScopeOccurrenceId) (source : Option FlowSource) (e : ElementId) (header : Header) (payload : EventPayload) (record : SignalThrow) (type_ : String) (w : UnitKey) (flow' : FlowId) (scope' : ScopeOccurrenceId) (source' : Option FlowSource) (y : Rival) (J : State → Prop) (c : Config) : Prop where
  over : c.over = false
  round : c.round = []
  running : c.state.status = .running
  silent : ∀ k : UnitKey, c.state.queuedSignals[k]? = none
  whole : Whole ctx c.state
  cast : CastKnown ctx v flow scope source e header payload record type_ c.state
  waits : y.Waits_ ctx w flow' scope' source'
  known : y.Known c.state
  beside : Beside_ ctx v flow e scope type_ header payload record w y.own (y.effect c.state) c.state
  forces : Forces ctx y J
  hears : ∀ t, castRun ctx v flow scope source c.state = .ok t → J t

omit waits forces in
/-- The stretch starts in what holds in between. -/
theorem Fork_.mid {c a : Config} (fork : Fork_ ctx v flow scope source e header payload record type_ w flow' scope' source' y J c) (ran : (closure Registry.hooks ctx).run (offers v flow scope source) c = some a) : Mid ctx y J a := by
  obtain ⟨over, round, running, silent, whole, cast, waits, known, beside, forces, hears⟩ := fork
  have near := waits.lasting.near whole known
  obtain ⟨t, made, rfl⟩ := token_run.mp ran
  have cells := cast_apart wired cast near.tells beside.idle beside.rests (waits.key ▸ beside.unrelated) beside.apart
  obtain ⟨_, _, kept⟩ := (cast.runs wired).located c.state cast.start (fun c _ => .refl c _) t () (lift_ok.mpr made)
  have stays := waits.lasting.lasts (p := castOwn scope) whole known (idle_sep rfl beside.idle) (fun _ _ no => nomatch no) (cast.adds wired made) (cast.whole wired asked whole made) fun c read own => ((kept c).2 fun written => (cells.1 c written own).1 read).1
  exact ⟨rfl, rfl, (cast.status wired made).trans running, cast.whole wired asked whole made, stays, hears t made⟩

omit waits forces in
/-- The other token leaves the throw where it is. -/
theorem Fork_.left {c b : Config} (fork : Fork_ ctx v flow scope source e header payload record type_ w flow' scope' source' y J c) (ran : (closure Registry.hooks ctx).run (offers w flow' scope' source') c = some b) :
    b.over = false ∧ b.round = [] ∧ b.state.status = .running ∧ (∀ k : UnitKey, b.state.queuedSignals[k]? = none) ∧ b.state.queuedTokens[v]? = some (.flow flow scope source) := by
  obtain ⟨over, round, running, silent, whole, cast, waits, known, beside, forces, hears⟩ := fork
  have near := waits.lasting.near whole known
  obtain ⟨t, made, rfl⟩ := waits.runs.mp ran
  have ⟨_, before⟩ := cast_between wired asked whole cast near (waits.key ▸ beside)
  exact ⟨rfl, rfl, (neighbour_status cast.start.site.rest near made).trans running, fun k => by rw [waits.quiet known made]; exact silent k, (before t made).start.site.queued⟩

omit waits forces in
/-- **A token that reaches a heard Signal throw exchanges with another token, together with all it forces**, in both orders. The two orders take equally
many units, and either fails where the other does. -/
theorem cast_square {c : Config} (fork : Fork_ ctx v flow scope source e header payload record type_ w flow' scope' source' y J c) :
    SquareAt (closure Registry.hooks ctx) Eq c (offers v flow scope source) (offers w flow' scope' source') ∧ SquareAt (closure Registry.hooks ctx) Eq c (offers w flow' scope' source') (offers v flow scope source) := by
  have mid := fun {a} ran => fork.mid wired asked (a := a) ran
  have left := fun {b} ran => fork.left wired asked (b := b) ran
  obtain ⟨over, round, running, silent, whole, cast, waits, known, beside, forces, hears⟩ := fork
  have near := waits.lasting.near whole known
  have beside := waits.key ▸ beside
  constructor
  · refine SquareAt.ofStretches Busy Busy.offers (fun ran part free => ?_) fun {a xs t u ys m} ran part free ran' part' free' => ?_
    · have there := ((mid ran).before wired asked waits forces part).1
      exact token_offered there.over there.round there.running (silent_of there.over there.round there.running free) (there.token_waits waits)
    · obtain ⟨there, back⟩ := (mid ran).before wired asked waits forces part
      obtain ⟨a', one, run⟩ := back ran'
      obtain ⟨over', round', running', same⟩ := there.token_rests wired asked waits ran'
      have quiet : ¬ Busy u := fun busy => free ⟨there.over, there.round, there.running, same ▸ busy.2.2.2⟩
      have ended : ys = [] ∧ m = u := by
        clear free'
        induction part' with
        | nil => exact ⟨rfl, rfl⟩
        | snoc _ busy _ _ ih => obtain ⟨_, rfl⟩ := ih; exact (quiet busy).elim
      obtain ⟨rfl, rfl⟩ := ended
      obtain ⟨t', made, rfl⟩ := token_run.mp ran
      obtain ⟨y, made', rfl⟩ := waits.runs.mp one
      obtain ⟨b, first, second⟩ := cast_then wired asked whole cast near beside made made'
      have ranY := waits.runs.mpr ⟨b, first, rfl⟩
      obtain ⟨o, r, g, q, k⟩ := left ranY
      exact ⟨_, ranY, _, .cons (token_offered o r g q k) (token_run.mpr ⟨y, second, rfl⟩) run, rfl⟩
  · refine SquareAt.ofStretches Busy Busy.offers (fun {b xs t} ran part free => ?_) fun {b xs t u ys m} ran part free ran' part' free' => ?_
    all_goals
      obtain ⟨o, r, g, q, k⟩ := left ran
      have still : xs = [] ∧ t = b := by
        clear ran
        clear free
        try clear ran'
        induction part with
        | nil => exact ⟨rfl, rfl⟩
        | snoc _ busy _ _ ih =>
          obtain ⟨_, rfl⟩ := ih
          obtain ⟨_, _, _, key, sig, found⟩ := busy
          rw [q] at found; cases found
      obtain ⟨rfl, rfl⟩ := still
    · exact token_offered o r g q k
    · obtain ⟨b', made, rfl⟩ := waits.runs.mp ran
      obtain ⟨y, made', rfl⟩ := token_run.mp ran'
      obtain ⟨a, first, second⟩ := then_cast wired asked whole cast near beside made made'
      have ranX := token_run.mpr ⟨a, first, rfl⟩
      obtain ⟨l, run, there, last⟩ := (mid ranX).behind wired asked waits forces (waits.runs.mpr ⟨y, second, rfl⟩) part'
      obtain ⟨_, _, _, same⟩ := there.token_rests wired asked waits last
      have quiet : ¬ Busy l := fun busy => free' (by obtain ⟨o', r', g', s'⟩ := there.token_rests wired asked waits last; exact ⟨o', r', g', s'.symm ▸ busy.2.2.2⟩)
      exact ⟨_, ranX, _, run.append (.cons (token_offered there.over there.round there.running (silent_of there.over there.round there.running quiet) (there.token_waits waits)) last .nil), rfl⟩
end stretch

end K5bCasting

#print axioms K5bCasting.cast_square
