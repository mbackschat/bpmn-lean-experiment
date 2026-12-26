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
open K5bDue K5bTies K5bTwins K5bGeneral
open K5bExchange (SquareAt Part Runs)
open Kernel.Laws.State hiding ordered HangsOn Fired
open K5bAccuracy (Wired)

local instance waitsForced : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t u : State} {v w : UnitKey} {flow flow' : FlowId} {source source' : Option FlowSource} {e : ElementId} {scope scope' : ScopeOccurrenceId} {header : Header} {payload : EventPayload} {record : SignalThrow} {type_ : String}

/-- What the closure offers for a waiting token. -/
abbrev offers (w : UnitKey) (flow : FlowId) (scope : ScopeOccurrenceId) (source : Option FlowSource) : Action := .unit (.token w (.flow flow scope source))

/-- A stretch is going on: some signal is queued. -/
def Busy (c : Config) : Prop := c.over = false ∧ c.round = [] ∧ c.state.status = .running ∧ ∃ (k : UnitKey) (sig : Signal), c.state.queuedSignals[k]? = some sig

/-- What is known at each state of a stretch: all that waits, and the other token among it. **Local to the exchange.** -/
structure Mid (ctx : Ctx) (w : UnitKey) (flow : FlowId) (scope : ScopeOccurrenceId) (source : Option FlowSource) (c : Config) : Prop where
  over : c.over = false
  round : c.round = []
  running : c.state.status = .running
  waits : c.state.queuedTokens[w]? = some (.flow flow scope source)
  inv : ∃ jobs, Inv ctx jobs c.state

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

/-- **What a stretch offers is a known signal's unit**, apart from the token that waits, which queues no signal. -/
theorem Mid.pick {c : Config} (mid : Mid ctx w flow scope source c) (wired : Wired ctx) (busy : Busy c) {a : Action} (offered : (closure Registry.hooks ctx).offered c a) :
    ∃ jobs, Inv ctx jobs c.state ∧ ∃ x ∈ jobs, ∃ y ∈ jobs, x.2.Known ctx x.1 c.state ∧ y.2.Known ctx y.1 c.state ∧ a = .unit (offer x) ∧ Due c.state (offer x) ∧ (∃ key sig, offer x = .signal key sig (batchOf key) ∧ Heads c.state key sig ∧ Clear c.state key) ∧
      Apart c.state x y ∧ y.1 = w ∧ y.2.next = .token flow scope source ∧ ∀ {t}, y.2.next.run ctx y.1 c.state = .ok t → t.queuedSignals = c.state.queuedSignals := by
  obtain ⟨jobs, inv⟩ := mid.inv
  obtain ⟨over, round, running, k, sig, queued⟩ := busy
  obtain ⟨e', due'⟩ := loud_due queued
  obtain ⟨e, rfl, due⟩ := K5bLanes.only_units round due' offered
  obtain ⟨x, inX, knownX, rfl⟩ := due_job inv (fun quiet => by rw [quiet] at queued; cases queued) due
  obtain ⟨kind, f, sc, so, inY, work, same⟩ := inv.tokens _ _ mid.waits
  cases same
  have knownY := inv.known inY (by rw [work]; exact mid.waits)
  have signal := (due_signal queued).mp due
  have other : offer x ≠ offer (w, kind) := fun same => by
    obtain ⟨_, _, is, _⟩ := signal
    rw [is] at same; simp [offer, work] at same
  refine ⟨jobs, inv, x, inX, (w, kind), inY, knownX, knownY, rfl, due, signal, inv.row.meets inv.whole.mixed inX inY knownX knownY (offer_apart inv inX inY knownX other), rfl, work, fun {t} ran => ?_⟩
  have shape := inv.shaped _ inY
  cases shape with
  | enter => exact enter_signals wired knownY ran
  | _ => cases work

/-- The offers of a stretch depend on its queue alone. -/
theorem still_due {c : Config} {t : State} {key : UnitKey} {sig : Signal} (same : t.queuedSignals = c.state.queuedSignals) (head : Heads c.state key sig) (clear : Clear c.state key) : Due t (.signal key sig (batchOf key)) :=
  (due_signal (same ▸ head.queued)).mpr ⟨key, sig, rfl, ⟨same ▸ head.queued, fun k other found => head.least k other (same ▸ found)⟩, fun k sig found => clear k sig (same ▸ found)⟩

section stretch
variable (wired : Wired ctx) (asked : Asked ctx.program)
include wired asked

/-- **One cell**: what the stretch offers next and the token that waits run in either order, and the stretch goes on. -/
theorem Mid.cell {c : Config} (mid : Mid ctx w flow scope source c) (busy : Busy c) {a : Action} (offered : (closure Registry.hooks ctx).offered c a) :
    (∀ {c'}, (closure Registry.hooks ctx).run a c = some c' → Mid ctx w flow scope source c' ∧
      ∀ {u}, (closure Registry.hooks ctx).run (offers w flow scope source) c' = some u → ∃ b, (closure Registry.hooks ctx).run (offers w flow scope source) c = some b ∧ (closure Registry.hooks ctx).offered b a ∧ (closure Registry.hooks ctx).run a b = some u) ∧
    ∀ {b u}, (closure Registry.hooks ctx).run (offers w flow scope source) c = some b → (closure Registry.hooks ctx).run a b = some u →
      ∃ c', (closure Registry.hooks ctx).run a c = some c' ∧ (closure Registry.hooks ctx).run (offers w flow scope source) c' = some u := by
  obtain ⟨jobs, inv, x, inX, ⟨w', kind⟩, inY, knownX, knownY, rfl, due, ⟨key, sig, is, head, clear⟩, apart, rfl, work, mute⟩ := mid.pick wired busy offered
  dsimp only at work knownY mute
  have token : ∀ {s t : State}, tokenUnit Registry.hooks ctx w' (.flow flow scope source) s = .ok t ↔ kind.next.run ctx w' s = .ok t := fun {s t} => by rw [work]; rfl
  constructor
  · intro c' ran
    obtain ⟨t, made, rfl⟩ := unit_run.mp ran
    have made := job_run.mp made
    have stays := knownY.survives wired asked inv.whole.mixed inv.whole.called inv.whole.bound knownX apart.symm.sep apart.symm.unrelated made
    refine ⟨⟨rfl, rfl, (known_status wired knownX made).trans mid.running, ?_, inv.next wired asked inX knownX made⟩, fun {u} ran' => ?_⟩
    · have := stays.1.site.queued; rw [work] at this; exact this
    · obtain ⟨y, made', rfl⟩ := token_run.mp ran'
      obtain ⟨b, one, two⟩ := kinds_meet wired asked inv.whole knownX knownY apart.sep apart.unrelated made (token.mp made')
      refine ⟨⟨[], false, b⟩, token_run.mpr ⟨b, token.mpr one, rfl⟩, ⟨rfl, (known_status wired (c := (w', kind)) knownY one).trans mid.running, rfl, ?_⟩, unit_run.mpr ⟨y, job_run.mpr two, rfl⟩⟩
      rw [is]; exact still_due (mute one) head clear
  · intro b u ran ran'
    obtain ⟨b, made, rfl⟩ := token_run.mp ran
    obtain ⟨y, made', rfl⟩ := unit_run.mp ran'
    obtain ⟨t, one, two⟩ := kinds_meet wired asked inv.whole knownY knownX apart.symm.sep apart.symm.unrelated (token.mp made) (job_run.mp made')
    exact ⟨⟨[], false, t⟩, unit_run.mpr ⟨t, job_run.mpr one, rfl⟩, token_run.mpr ⟨y, token.mpr two, rfl⟩⟩

theorem Mid.token_rests {c b : Config} (mid : Mid ctx w flow scope source c) (ran : (closure Registry.hooks ctx).run (offers w flow scope source) c = some b) :
    b.over = false ∧ b.round = [] ∧ b.state.status = .running ∧ b.state.queuedSignals = c.state.queuedSignals := by
  obtain ⟨t, made, rfl⟩ := token_run.mp ran
  obtain ⟨jobs, inv⟩ := mid.inv
  obtain ⟨kind, f, sc, so, inY, work, same⟩ := inv.tokens _ _ mid.waits
  cases same
  have known := inv.known inY (by rw [work]; exact mid.waits)
  have made : kind.next.run ctx w c.state = .ok t := by rw [work]; exact made
  refine ⟨rfl, rfl, (known_status wired (c := (w, kind)) known made).trans mid.running, ?_⟩
  have shape := inv.shaped _ inY
  cases shape with
  | enter => exact enter_signals wired known made
  | _ => cases work

/-- **The token moves in front of the whole stretch.** -/
theorem Mid.before {c m : Config} {as : List Action} (mid : Mid ctx w flow scope source c) (part : Part (closure Registry.hooks ctx) Busy c as m) :
    Mid ctx w flow scope source m ∧ ∀ {u}, (closure Registry.hooks ctx).run (offers w flow scope source) m = some u → ∃ b, (closure Registry.hooks ctx).run (offers w flow scope source) c = some b ∧ Runs (closure Registry.hooks ctx) b as u := by
  induction part with
  | nil => exact ⟨mid, fun ran => ⟨_, ran, .nil⟩⟩
  | snoc part busy offered ran ih =>
    obtain ⟨there, back⟩ := ih
    obtain ⟨next, swap⟩ := (there.cell wired asked busy offered).1 ran
    refine ⟨next, fun ran' => ?_⟩
    obtain ⟨b, one, stands, two⟩ := swap ran'
    obtain ⟨a', first, run⟩ := back one
    exact ⟨a', first, run.snoc stands two⟩

/-- **The token moves behind the whole stretch.** -/
theorem Mid.behind {c b m : Config} {as : List Action} (mid : Mid ctx w flow scope source c) (ran : (closure Registry.hooks ctx).run (offers w flow scope source) c = some b) (part : Part (closure Registry.hooks ctx) Busy b as m) :
    ∃ l, Runs (closure Registry.hooks ctx) c as l ∧ Mid ctx w flow scope source l ∧ (closure Registry.hooks ctx).run (offers w flow scope source) l = some m := by
  induction part with
  | nil => exact ⟨c, .nil, mid, ran⟩
  | @snoc as m next t part busy offered made ih =>
    obtain ⟨l, run, there, last⟩ := ih
    obtain ⟨_, _, _, same⟩ := there.token_rests wired asked last
    have busy' : Busy l := ⟨there.over, there.round, there.running, same ▸ busy.2.2.2⟩
    have offered' : (closure Registry.hooks ctx).offered l next := by
      obtain ⟨e, rfl, due⟩ := K5bLanes.only_units busy.2.1 (loud_due busy.2.2.2.choose_spec.choose_spec).choose_spec offered
      obtain ⟨_, _, _, k, sig, queued⟩ := busy
      obtain ⟨key, sig', rfl, head, clear⟩ := (due_signal queued).mp due
      exact ⟨there.over, there.running, there.round, still_due same.symm head clear⟩
    have cell := there.cell wired asked busy' offered'
    obtain ⟨c', one, two⟩ := cell.2 last made
    exact ⟨c', run.snoc offered' one, (cell.1 one).1, two⟩

/-- What waits where a token is about to reach a heard throw, beside another token. -/
structure Fork_ (ctx : Ctx) (v : UnitKey) (flow : FlowId) (scope : ScopeOccurrenceId) (source : Option FlowSource) (e : ElementId) (header : Header) (payload : EventPayload) (record : SignalThrow) (type_ : String) (w : UnitKey) (flow' : FlowId) (scope' : ScopeOccurrenceId) (source' : Option FlowSource) (c : Config) : Prop where
  over : c.over = false
  round : c.round = []
  running : c.state.status = .running
  silent : ∀ k : UnitKey, c.state.queuedSignals[k]? = none
  whole : Whole ctx c.state
  cast : CastKnown ctx v flow scope source e header payload record type_ c.state
  enters : ∃ y : Job, Begins ctx w flow' scope' source' y ∧ y.2.Known ctx w c.state ∧ Beside_ ctx v flow e scope type_ header payload record w y.2.own (y.2.effect ctx c.state) c.state
  /-- What waits where the throw has run is of the known kinds, and the other token among it. -/
  hears : ∀ t, castRun ctx v flow scope source c.state = .ok t → ∃ jobs, Inv ctx jobs t

/-- **A token that reaches a heard Signal throw exchanges with another token, together with all it forces**, in both orders. The two orders take equally
many units, and either fails where the other does. -/
theorem cast_square {c : Config} (fork : Fork_ ctx v flow scope source e header payload record type_ w flow' scope' source' c) :
    SquareAt (closure Registry.hooks ctx) Eq c (offers v flow scope source) (offers w flow' scope' source') ∧ SquareAt (closure Registry.hooks ctx) Eq c (offers w flow' scope' source') (offers v flow scope source) := by
  obtain ⟨over, round, running, silent, whole, cast, ⟨⟨w', kind⟩, begins, known, beside⟩, hears⟩ := fork
  obtain ⟨task, header', payload', work, type', same, target, unmarked, plain, typed⟩ := begins
  cases same
  have near := K5bClosers.known_neighbour wired asked whole known
  have ⟨_, before⟩ := cast_between wired asked whole cast near beside
  have status : ∀ {t}, castRun ctx v flow scope source c.state = .ok t → t.status = c.state.status := fun ran => cast.status wired ran
  have mid : ∀ {a}, (closure Registry.hooks ctx).run (offers v flow scope source) c = some a → Mid ctx w flow' scope' source' a := fun {a} ran => by
    obtain ⟨t, made, rfl⟩ := token_run.mp ran
    exact ⟨rfl, rfl, (status made).trans running, (waits_on wired asked whole cast near beside (.inr (.inl rfl)) made).trans known.site.queued, hears t made⟩
  have left : ∀ {b}, (closure Registry.hooks ctx).run (offers w flow' scope' source') c = some b → b.over = false ∧ b.round = [] ∧ b.state.status = .running ∧ (∀ k : UnitKey, b.state.queuedSignals[k]? = none) ∧ b.state.queuedTokens[v]? = some (.flow flow scope source) := fun {b} ran => by
    obtain ⟨t, made, rfl⟩ := token_run.mp ran
    exact ⟨rfl, rfl, (known_status wired (c := (w, _)) known made).trans running, fun k => by rw [enter_signals wired known made]; exact silent k, (before t made).start.site.queued⟩
  constructor
  · refine SquareAt.ofStretches Busy Busy.offers (fun ran part free => ?_) fun {a xs t u ys m} ran part free ran' part' free' => ?_
    · have there := ((mid ran).before wired asked part).1
      exact token_offered there.over there.round there.running (silent_of there.over there.round there.running free) there.waits
    · obtain ⟨there, back⟩ := (mid ran).before wired asked part
      obtain ⟨a', one, run⟩ := back ran'
      obtain ⟨over', round', running', same⟩ := there.token_rests wired asked ran'
      have quiet : ¬ Busy u := fun busy => free ⟨there.over, there.round, there.running, same ▸ busy.2.2.2⟩
      have ended : ys = [] ∧ m = u := by
        clear free'
        induction part' with
        | nil => exact ⟨rfl, rfl⟩
        | snoc _ busy _ _ ih => obtain ⟨_, rfl⟩ := ih; exact (quiet busy).elim
      obtain ⟨rfl, rfl⟩ := ended
      obtain ⟨t', made, rfl⟩ := token_run.mp ran
      obtain ⟨y, made', rfl⟩ := token_run.mp one
      obtain ⟨b, first, second⟩ := cast_then wired asked whole cast near beside made made'
      have ranY := token_run.mpr ⟨b, first, rfl⟩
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
    · obtain ⟨b', made, rfl⟩ := token_run.mp ran
      obtain ⟨y, made', rfl⟩ := token_run.mp ran'
      obtain ⟨a, first, second⟩ := then_cast wired asked whole cast near beside made made'
      have ranX := token_run.mpr ⟨a, first, rfl⟩
      obtain ⟨l, run, there, last⟩ := (mid ranX).behind wired asked (token_run.mpr ⟨y, second, rfl⟩) part'
      obtain ⟨_, _, _, same⟩ := there.token_rests wired asked last
      have quiet : ¬ Busy l := fun busy => free' (by obtain ⟨o', r', g', s'⟩ := there.token_rests wired asked last; exact ⟨o', r', g', s'.symm ▸ busy.2.2.2⟩)
      exact ⟨_, ranX, _, run.append (.cons (token_offered there.over there.round there.running (silent_of there.over there.round there.running quiet) there.waits) last .nil), rfl⟩
end stretch

end K5bCasting

#print axioms K5bCasting.cast_square
