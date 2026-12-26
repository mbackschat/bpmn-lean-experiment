module

public import Hears
public import Family
import all Accounts
import all Acting
import all Allots
import all Alone
import all Always
import all Arrived
import all Arriving
import all Bared
import all Batch
import all Begins
import all Begun
import all Born
import all Bounded
import all Breaks
import all Broods
import all Cancels
import all Casting
import all Casts
import all Caught
import all Closers
import all Closes
import all Completed
import all Counts
import all Crosses
import all Crossing
import all Disarms
import all Drained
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
import all Extra
import all Family
import all Fired
import all Fires
import all Forced
import all Fork
import all Freely
import all Grid
import all Growing
import all Guarded
import all Hears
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
import all Kernel.Feature.Starts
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
import all Leaving
import all Lineage
import all Lines
import all Meeting
import all Mingling
import all Mixed
import all Mixing
import all Moves
import all Needs
import all Neighbours
import all Offered
import all Opens
import all Own
import all Owned
import all Pair
import all Parking
import all Parks
import all Passages
import all Passers
import all Passes
import all Paths
import all Queued
import all Raised
import all Removes
import all Scoped
import all Settles
import all Shifting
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
import all Turns
import all Twins
import all Tying
import all Unit
import all Works
import all Writes

/-!
# Spike (K5b, seventeenth pilot): a heard throw exchanged with an entry that queues a signal

A token that enters a plain Sub-Process queues the begin of its None Start, and that begin runs before any token is offered again. So each side of the
square forces a stretch: the throw's shots on one, that one begin on the other. The begin is a unit any other may stand beside (`begin_neighbour`), and
each cell of the throw's stretch passes the entry and the begin together.
-/

@[expose] public section

namespace K5bCasting

open Kernel Kernel.Step Kernel.Laws.Step Kernel.Proofs.Concurrency Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Metered Kernel.Proofs.Concurrency.Schedules
open K5bDue K5bTies K5bTwins K5bGeneral K5bOffered K5bUnit K5bSignalled K5bClosers K5bAlways Kernel.Proofs.Concurrency.Bridge
open K5bExchange (SquareAt Part Runs)
open Kernel.Laws.State hiding ordered HangsOn Fired
open K5bAccuracy (Wired)

local instance waitsNested : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t u : State} {v w : UnitKey} {flow flow' : FlowId} {source source' : Option FlowSource} {e sub start : ElementId} {scope scope' : ScopeOccurrenceId} {header : Header} {payload : EventPayload} {record : SignalThrow} {type_ : String} {y : Job}

/-- The level the entry opens, the key of the begin it queues, and that begin. -/
abbrev level (w : UnitKey) (sub : ElementId) (scope : ScopeOccurrenceId) : ScopeOccurrenceId := scope.child sub (.fresh w 2)
abbrev opening (w : UnitKey) : UnitKey := w.signalUnit 0
abbrev starting (w : UnitKey) (sub start : ElementId) (scope : ScopeOccurrenceId) : Signal := .begin (K5bBegun.asks start (level w sub scope))
abbrev begun_ (w : UnitKey) (sub start : ElementId) (scope : ScopeOccurrenceId) : Action := .unit (.signal (opening w) (starting w sub start scope) (batchOf (opening w)))

/-- **A token that enters a plain Sub-Process whose None Start runs through.** All of it is the model's. -/
structure Entry (ctx : Ctx) (w : UnitKey) (flow : FlowId) (scope : ScopeOccurrenceId) (source : Option FlowSource) (sub start : ElementId) (y : Job) : Prop where
  nests : ∃ header payload type_, y = (w, .nest flow scope source sub header payload start type_)
  child : ∃ element, ctx.program.element? start = some element ∧ Kernel.Laws.Flow.EnteredChildren ctx.program sub element
  passes : ∃ type_ leave flows, K5bThroughs.Through ctx start type_ leave flows ∧ ∀ (o : Occurrence) (u : State), o.element = start → o.incoming = none → startsInstance u o.scope = false → K5bThroughs.Sends ctx leave o u

theorem Entry.idles (entry : Entry ctx w flow scope source sub start y) : Idles w flow scope source y := by
  obtain ⟨_, _, _, rfl⟩ := entry.nests; exact ⟨⟨rfl, rfl⟩, rfl⟩

/-- What stands once it has entered. -/
structure Inside (ctx : Ctx) (w : UnitKey) (sub start : ElementId) (scope : ScopeOccurrenceId) (s t : State) : Prop where
  signals : t.queuedSignals = s.queuedSignals.insert (opening w) (starting w sub start scope)
  absent : s.queuedSignals[opening w]? = none
  new : level w sub scope ∉ s.scopeMap
  at_ : BeginAt ctx (opening w) start (level w sub scope) t
  whole : Whole ctx t

theorem Entry.inside (wired : Wired ctx) (asked : Asked ctx.program) (whole : Whole ctx s) (entry : Entry ctx w flow scope source sub start y) (known : y.2.Known ctx y.1 s) (ran : y.2.next.run ctx y.1 s = .ok t) : Inside ctx w sub start scope s t := by
  have near := known_neighbour wired asked whole known
  have whole' := near.whole t ran
  have rest' := near.rested ran
  obtain ⟨header, payload, type_, rfl⟩ := entry.nests
  obtain ⟨unseeded, target, unmarked, plain, typed, start_⟩ := known
  have ran : tokenUnit Registry.hooks ctx w (.flow flow scope source) s = .ok t := ran
  obtain ⟨slots, _, tokens, signals, _, _, ⟨room, id_, _, _, uncalled, scopes⟩, _⟩ := K5bInner.nest_leaves wired plain typed target unmarked unseeded start_ ran
  have fresh := childless whole.mixed unseeded start_.site.unrun 0
  have untabled := start_.untabled unseeded
  have stands : t.scopeMap[level w sub scope]? = some room := by rw [scopes]; exact Std.ExtTreeMap.getElem?_insert_self
  have rootless : level w sub scope ≠ State.root := fun same => by have := congrArg (·.segments) same; simp [ScopeOccurrenceId.child_segments, State.root] at this
  have past : t.transitions.contains (opening w) = false := by
    rw [Std.ExtTreeMap.contains_eq_isSome_getElem?, (K5bLanes.nest_marks (R := fun _ => True) wired ⟨plain, typed, unmarked, trivial, entry.child⟩ target unseeded start_ ran).2 _ (K5bStands.signalUnit_ne w 0), ← Std.ExtTreeMap.contains_eq_isSome_getElem?]
    exact fresh.1
  refine ⟨signals, fresh.2.2, fun stood => K5bPlain.unentered start_.site.rest.formed untabled stood ⟨_, _, _, rfl, ⟨2, rfl⟩⟩, ⟨⟨⟨rest', ?_, past⟩, Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [stands]; rfl), whole'.bound, by rw [slots]; exact start_.runless⟩, ?_, ?_⟩, whole'⟩
  · rw [signals]; exact Std.ExtTreeMap.getElem?_insert_self
  · rw [tokens, Std.ExtTreeMap.getElem?_erase]; split
    · rfl
    · exact fresh.2.1
  · unfold startsInstance State.scopeOf?
    rw [show t.scopeMap[level w sub scope]? = some room from stands]
    simp only [Option.filter, id_, beq_self_eq_true, Option.any]
    split <;> simp_all

/-- The begin it queues is a unit any other may stand beside. -/
theorem Entry.begin (wired : Wired ctx) (asked : Asked ctx.program) (entry : Entry ctx w flow scope source sub start y) (inside : Inside ctx w sub start scope s t) :
    ∃ F W, Neighbour ctx (opening w) ⟨level w sub scope, none, false⟩ (K5bLeaves.choosingEffect ⟨level w sub scope, start⟩ {}) F W (act ctx (opening w) (starting w sub start scope)) (BeginAt ctx (opening w) start (level w sub scope)) t := by
  obtain ⟨type_, leave, flows, through, sends⟩ := entry.passes
  exact ⟨_, _, begin_neighbour wired asked inside.whole through (fun u inner => sends _ u rfl rfl inner) (child_unseeded 0) K5bLanes.signalUnit_unoffered inside.at_⟩

/-- It queues tokens and no signal: what waited before the entry waits after it. -/
theorem Entry.quiet (wired : Wired ctx) (entry : Entry ctx w flow scope source sub start y) (inside : Inside ctx w sub start scope s t) (ran : act ctx (opening w) (starting w sub start scope) t = .ok u) : u.queuedSignals = s.queuedSignals := by
  obtain ⟨type_, leave, flows, through, sends⟩ := entry.passes
  have at_ := inside.at_
  have passed := signal_passes_ wired through (child_unseeded 0) K5bLanes.signalUnit_unoffered at_.1 at_.2.1 (fun u alike => sends _ u rfl rfl ((begins_alike (by rw [alike])).trans at_.2.2)) ran
  rw [passed.signals, inside.signals]
  refine Std.ExtTreeMap.ext_getElem? fun k => ?_
  rw [Std.ExtTreeMap.getElem?_erase, Std.ExtTreeMap.getElem?_insert]
  split
  · rename_i same; rw [← Std.LawfulEqCmp.eq_of_compare same]; exact inside.absent.symm
  · rfl

/-- **Both always run**: nothing of the state can refuse either. -/
theorem Entry.runs (wired : Wired ctx) (asked : Asked ctx.program) (whole : Whole ctx s) (entry : Entry ctx w flow scope source sub start y) (known : y.2.Known ctx y.1 s) :
    ∃ t u, y.2.next.run ctx y.1 s = .ok t ∧ act ctx (opening w) (starting w sub start scope) t = .ok u := by
  obtain ⟨t, ran⟩ : ∃ t, y.2.next.run ctx y.1 s = .ok t := by
    obtain ⟨_, _, _, rfl⟩ := entry.nests
    obtain ⟨unseeded, target, unmarked, plain, typed, start_⟩ := known
    obtain ⟨_, same⟩ := K5bInner.nest_stages wired plain typed target unmarked unseeded s start_
    exact ⟨_, lift_ok.mp same⟩
  have at_ := (entry.inside wired asked whole known ran).at_
  obtain ⟨type_, leave, flows, through, sends⟩ := entry.passes
  have fresh := signal_fresh_ (type_ := type_) (child_unseeded 0) K5bLanes.signalUnit_unoffered at_.1
  exact ⟨t, _, ran, K5bThroughs.signal_through wired through (child_unseeded 0) at_.1 fresh.1 (sends _ _ rfl rfl ((begins_alike (by rw [fresh.2])).trans at_.2.2))⟩

/-- A unit apart from the entry is apart from what it opens. -/
theorem inner_apart (whole : Whole ctx s) {e' : Effect} {F W : Foot} {run : State → Outcome} {Holds : State → Prop} (near : Neighbour ctx v ⟨scope, none, false⟩ e' F W run Holds s) (inside : Inside ctx w sub start scope s t) (ran : run s = .ok t) {q : Own} (record : ∀ id, q.acts = some id → ∃ o, s.occurrenceMap[id]? = some o) (sep : Sep s ⟨scope, none, false⟩ q) :
    Sep t q ⟨level w sub scope, none, false⟩ := by
  refine ⟨fun _ _ no => (nomatch no), fun x region => ⟨fun above => ?_, fun _ ⟨_, no, _⟩ => (nomatch no)⟩, fun _ ⟨_, no, _⟩ => (nomatch no)⟩
  have old := region_kept whole near ran record sep region
  unfold Above at above
  rw [ScopeOccurrenceId.child_segments, List.suffix_cons_iff] at above
  rcases above with same | above
  · obtain ⟨id, _, owned⟩ := old
    have owned := (whole.mixed.placed.1.owners.members _ _).mp owned
    unfold ownerIn at owned
    obtain ⟨room, found, _⟩ := Option.bind_eq_some_iff.mp owned
    exact inside.new (by rw [show level w sub scope = x from ScopeOccurrenceId.ext ((ScopeOccurrenceId.child_segments ..).trans same.symm)]; exact Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl))
  · exact (sep.clear' x old).1 above

/-- **An unmapped arrival uses, opens and ends nothing**, so no throw is in its way. -/
theorem cast_quiet {place : Place} : Apart' (castEffect ctx v flow e scope type_ header payload record s) (K5bLeaves.choosingEffect place {}) where
  footprint := fun _ => ⟨fun both => both.1, fun both => both.1⟩
  handling := ⟨fun _ _ contends => by
    rcases contends with ⟨_, no, _⟩ | ⟨_, opens | ends⟩
    · exact no
    · exact opens
    · exact ends, fun _ no => no.elim⟩
  withdraws := fun _ _ => ⟨fun all => (nomatch all.1.1), fun all => all.1⟩

theorem idles_run (idles : Idles w flow scope source y) {c c' : Config} : (closure Registry.hooks ctx).run (offers w flow scope source) c = some c' ↔ ∃ t, y.2.next.run ctx y.1 c.state = .ok t ∧ c' = ⟨[], false, t⟩ := by
  rw [token_run, idles.token.1, idles.token.2]; rfl

/-! ## The entry and its begin, beside a throw's stretch -/

/-- **What is forced beside the entry is forced beside the begin**: the entry leaves the unit known, and apart from what it opened. -/
theorem drain_after (wired : Wired ctx) (asked : Asked ctx.program) (whole : Whole ctx s) (entry : Entry ctx w flow scope source sub start y) (known : y.2.Known ctx y.1 s) {jobs : List Job} {l : Option Leaver} (drain : Drain ctx (rival ctx y) jobs l s) {key : UnitKey} {sig : Signal}
    (queued : s.queuedSignals[key]? = some sig) (ran : y.2.next.run ctx y.1 s = .ok t) :
    ∃ own effect F W Holds, Neighbour ctx key own effect F W (act ctx key sig) Holds t ∧ Sep t own ⟨level w sub scope, none, false⟩ ∧ Unrelated key (opening w) := by
  have inside := entry.inside wired asked whole known ran
  have near := known_neighbour wired asked whole known
  have mine := entry.idles.own
  rw [mine] at near
  have other : key ≠ opening w := fun same => by rw [same, inside.absent] at queued; cases queued
  have queued' : t.queuedSignals[key]? = some sig := by
    rw [inside.signals, Std.ExtTreeMap.getElem?_insert]
    split
    · rename_i same; exact (other (Std.LawfulEqCmp.eq_of_compare same).symm).elim
    · exact queued
  have away : ∀ {own effect F W Holds}, Neighbour ctx key own effect F W (act ctx key sig) Holds t → Unrelated key (opening w) := fun forced =>
    bred_unrelated inside.whole.mixed queued' inside.at_.1.site.queued forced.tells.unrun inside.at_.1.site.unrun forced.tells.unseeded (child_unseeded 0) other (.inl rfl) (.inl rfl)
  rcases drain.signals _ _ queued with ⟨kind, there, work⟩ | ⟨r, rfl, rfl, rfl⟩
  · have stood := drain.known whole there work queued
    have apart := drain.beside _ there
    have sep := apart.1; rw [show (rival ctx y).own = _ from mine] at sep
    have after := known_neighbour wired asked inside.whole (known_beside wired whole near stood sep.symm (K5bGeneral.Unrelated.symm apart.2) ran)
    rw [work] at after
    exact ⟨_, _, _, _, _, after, inner_apart whole near inside ran (fun id acts => stood.record id acts) sep.symm, away after⟩
  · have stands := (drain.leaver r rfl).1
    obtain ⟨sep, unrelated⟩ := drain.apart_last rfl
    rw [show (rival ctx y).own = _ from mine] at sep
    have after := (stands.beside wired asked whole near sep.symm (K5bGeneral.Unrelated.symm unrelated) known.site.rest ran).near wired asked inside.whole
    exact ⟨_, _, _, _, _, after, inner_apart whole near inside ran (fun id acts => by cases acts; exact ⟨_, stands.at_.1.record⟩) sep.symm, away after⟩

/-- What is known at each state of the throw's stretch. **Local to the exchange.** -/
structure Between (ctx : Ctx) (y : Job) (c : Config) : Prop where
  over : c.over = false
  round : c.round = []
  running : c.state.status = .running
  whole : Whole ctx c.state
  known : y.2.Known ctx y.1 c.state
  inside : ∃ jobs l, Drain ctx (rival ctx y) jobs l c.state

/-- The entry ran, and its begin. -/
def Crossed (ctx : Ctx) (w : UnitKey) (flow : FlowId) (scope : ScopeOccurrenceId) (source : Option FlowSource) (sub start : ElementId) (c b : Config) : Prop :=
  ∃ m, (closure Registry.hooks ctx).run (offers w flow scope source) c = some m ∧ (closure Registry.hooks ctx).run (begun_ w sub start scope) m = some b

section stretch
variable (wired : Wired ctx) (asked : Asked ctx.program) (entry : Entry ctx w flow scope source sub start y)
include wired asked entry

theorem Between.rests {c b : Config} (between : Between ctx y c) (crossed : Crossed ctx w flow scope source sub start c b) :
    b.over = false ∧ b.round = [] ∧ b.state.status = .running ∧ b.state.queuedSignals = c.state.queuedSignals := by
  obtain ⟨m, ranY, ranB⟩ := crossed
  obtain ⟨d, madeY, rfl⟩ := (idles_run entry.idles).mp ranY
  obtain ⟨z, madeB, rfl⟩ := signal_run.mp ranB
  have inside := entry.inside wired asked between.whole between.known madeY
  obtain ⟨_, _, begins⟩ := entry.begin wired asked inside
  exact ⟨rfl, rfl, ((neighbour_status inside.at_.1.site.rest begins madeB).trans (neighbour_status between.known.site.rest (known_neighbour wired asked between.whole between.known) madeY)).trans between.running, entry.quiet wired inside madeB⟩

/-- **One cell**: what the stretch offers next passes the entry, then the begin. -/
theorem Between.cell {c : Config} (between : Between ctx y c) (busy : Busy c) {a : Action} (offered : (closure Registry.hooks ctx).offered c a) :
    (∀ {c'}, (closure Registry.hooks ctx).run a c = some c' → Between ctx y c' ∧
      ∀ {u}, Crossed ctx w flow scope source sub start c' u → ∃ b, Crossed ctx w flow scope source sub start c b ∧ (closure Registry.hooks ctx).offered b a ∧ (closure Registry.hooks ctx).run a b = some u) ∧
    ∀ {b u}, Crossed ctx w flow scope source sub start c b → (closure Registry.hooks ctx).run a b = some u → ∃ c', (closure Registry.hooks ctx).run a c = some c' ∧ Crossed ctx w flow scope source sub start c' u := by
  obtain ⟨-, round, -, k, sig, queued⟩ := busy
  obtain ⟨e, rfl, due⟩ := K5bLanes.only_units round (loud_due queued).choose_spec offered
  obtain ⟨key, sig, rfl, head, clear⟩ := (due_signal queued).mp due
  obtain ⟨jobs, l, drain⟩ := between.inside
  have ⟨⟨own, effect, F, W, Holds, near, sep⟩, unrelated⟩ := (drains wired asked (rival ctx y)).aside ⟨_, _, drain⟩ between.known between.whole head clear
  have rest := between.known.site.rest
  have token := known_neighbour wired asked between.whole between.known
  constructor
  · intro c' ran
    obtain ⟨t, made, rfl⟩ := signal_run.mp ran
    refine ⟨⟨rfl, rfl, (neighbour_status rest near made).trans between.running, near.whole t made, known_beside wired between.whole near between.known sep unrelated made, (drains wired asked (rival ctx y)).next ⟨_, _, drain⟩ between.known between.whole head clear made⟩, fun {u} crossed => ?_⟩
    obtain ⟨m, ranY, ranB⟩ := crossed
    obtain ⟨d, madeY, rfl⟩ := (idles_run entry.idles).mp ranY
    obtain ⟨z, madeB, rfl⟩ := signal_run.mp ranB
    obtain ⟨b, one, two⟩ := neighbours_meet between.whole rest near token sep unrelated made madeY
    have inside := entry.inside wired asked between.whole between.known one
    obtain ⟨_, _, _, _, _, near', sep', unrelated'⟩ := drain_after wired asked between.whole entry between.known drain head.queued one
    obtain ⟨_, _, begins⟩ := entry.begin wired asked inside
    obtain ⟨b', three, four⟩ := neighbours_meet inside.whole inside.at_.1.site.rest near' begins sep' unrelated' two madeB
    have crossed : Crossed ctx w flow scope source sub start c ⟨[], false, b'⟩ := ⟨_, (idles_run entry.idles).mpr ⟨b, one, rfl⟩, signal_run.mpr ⟨b', three, rfl⟩⟩
    obtain ⟨_, _, running, same⟩ := between.rests wired asked entry crossed
    exact ⟨_, crossed, ⟨rfl, running, rfl, still_due same head clear⟩, signal_run.mpr ⟨z, four, rfl⟩⟩
  · intro b u crossed ran
    obtain ⟨m, ranY, ranB⟩ := crossed
    obtain ⟨d, madeY, rfl⟩ := (idles_run entry.idles).mp ranY
    obtain ⟨z, madeB, rfl⟩ := signal_run.mp ranB
    obtain ⟨q, made, rfl⟩ := signal_run.mp ran
    have inside := entry.inside wired asked between.whole between.known madeY
    obtain ⟨_, _, _, _, _, near', sep', unrelated'⟩ := drain_after wired asked between.whole entry between.known drain head.queued madeY
    obtain ⟨_, _, begins⟩ := entry.begin wired asked inside
    obtain ⟨p, one, two⟩ := neighbours_meet inside.whole inside.at_.1.site.rest begins near' sep'.symm (K5bGeneral.Unrelated.symm unrelated') madeB made
    obtain ⟨t, three, four⟩ := neighbours_meet between.whole rest token near sep.symm (K5bGeneral.Unrelated.symm unrelated) madeY one
    exact ⟨_, signal_run.mpr ⟨t, three, rfl⟩, _, (idles_run entry.idles).mpr ⟨p, four, rfl⟩, signal_run.mpr ⟨q, two, rfl⟩⟩

/-- **Both move in front of the whole stretch.** -/
theorem Between.before {c m : Config} {as : List Action} (between : Between ctx y c) (part : Part (closure Registry.hooks ctx) Busy c as m) :
    Between ctx y m ∧ ∀ {u}, Crossed ctx w flow scope source sub start m u → ∃ b, Crossed ctx w flow scope source sub start c b ∧ Runs (closure Registry.hooks ctx) b as u := by
  induction part with
  | nil => exact ⟨between, fun crossed => ⟨_, crossed, .nil⟩⟩
  | snoc part busy offered ran ih =>
    obtain ⟨there, back⟩ := ih
    obtain ⟨next, swap⟩ := (there.cell wired asked entry busy offered).1 ran
    refine ⟨next, fun crossed => ?_⟩
    obtain ⟨b, one, stands, two⟩ := swap crossed
    obtain ⟨a', first, run⟩ := back one
    exact ⟨a', first, run.snoc stands two⟩

/-- **Both move behind the whole stretch.** -/
theorem Between.behind {c b m : Config} {as : List Action} (between : Between ctx y c) (crossed : Crossed ctx w flow scope source sub start c b) (part : Part (closure Registry.hooks ctx) Busy b as m) :
    ∃ l, Runs (closure Registry.hooks ctx) c as l ∧ Between ctx y l ∧ Crossed ctx w flow scope source sub start l m := by
  induction part with
  | nil => exact ⟨c, .nil, between, crossed⟩
  | @snoc as m next t part busy offered made ih =>
    obtain ⟨l, run, there, last⟩ := ih
    obtain ⟨_, _, _, same⟩ := there.rests wired asked entry last
    have busy' : Busy l := ⟨there.over, there.round, there.running, same ▸ busy.2.2.2⟩
    have offered' : (closure Registry.hooks ctx).offered l next := by
      obtain ⟨e, rfl, due⟩ := K5bLanes.only_units busy.2.1 (loud_due busy.2.2.2.choose_spec.choose_spec).choose_spec offered
      obtain ⟨_, _, _, k, sig, queued⟩ := busy
      obtain ⟨key, sig', rfl, head, clear⟩ := (due_signal queued).mp due
      exact ⟨there.over, there.running, there.round, still_due same.symm head clear⟩
    have cell := there.cell wired asked entry busy' offered'
    obtain ⟨c', one, two⟩ := cell.2 last made
    exact ⟨c', run.snoc offered' one, (cell.1 one).1, two⟩

omit wired asked in
theorem Between.waits {c : Config} (between : Between ctx y c) : c.state.queuedTokens[w]? = some (.flow flow scope source) := by
  have queued := between.known.site.queued
  obtain ⟨one, two⟩ := entry.idles.token
  rw [one, two] at queued; exact queued
end stretch

/-! ## The entry's own stretch is one begin -/

theorem lone_signal {c : Config} {k : UnitKey} {sig : Signal} (round : c.round = []) (over : c.over = false) (running : c.state.status = .running) (silent : ∀ k : UnitKey, s.queuedSignals[k]? = none) (signals : c.state.queuedSignals = s.queuedSignals.insert k sig) :
    Busy c ∧ (closure Registry.hooks ctx).offered c (.unit (.signal k sig (batchOf k))) ∧ ∀ a, (closure Registry.hooks ctx).offered c a → a = .unit (.signal k sig (batchOf k)) := by
  have queued : c.state.queuedSignals[k]? = some sig := by rw [signals]; exact Std.ExtTreeMap.getElem?_insert_self
  have only : ∀ e, Due c.state e → e = .signal k sig (batchOf k) := fun e due => by
    obtain ⟨key, other, rfl, head, _⟩ := (due_signal queued).mp due
    have found := head.queued
    rw [signals, Std.ExtTreeMap.getElem?_insert] at found
    split at found
    · rename_i same; cases found; rw [Std.LawfulEqCmp.eq_of_compare same]
    · rw [silent] at found; cases found
  obtain ⟨e, due⟩ := loud_due queued
  refine ⟨⟨over, round, running, _, _, queued⟩, ⟨over, running, round, only e due ▸ due⟩, fun a offered => ?_⟩
  obtain ⟨e', rfl, due'⟩ := K5bLanes.only_units round due offered
  rw [only e' due']

/-- A stretch that offers one thing and is over after it is that thing. -/
theorem lone_part {u m : Config} {ys : List Action} {b : Action} (busy : Busy u) (only : ∀ a, (closure Registry.hooks ctx).offered u a → a = b) (ends : ∀ {m'}, (closure Registry.hooks ctx).run b u = some m' → ¬ Busy m') (part : Part (closure Registry.hooks ctx) Busy u ys m) (free : ¬ Busy m) :
    ys = [b] ∧ (closure Registry.hooks ctx).run b u = some m := by
  have either : (ys = [] ∧ m = u) ∨ ys = [b] ∧ (closure Registry.hooks ctx).run b u = some m := by
    clear free
    induction part with
    | nil => exact .inl ⟨rfl, rfl⟩
    | snoc _ held offered ran ih =>
      rcases ih with ⟨rfl, rfl⟩ | ⟨rfl, done⟩
      · cases only _ offered; exact .inr ⟨rfl, ran⟩
      · exact (ends done held).elim
  rcases either with ⟨-, rfl⟩ | done
  · exact (free busy).elim
  · exact done

/-- Wherever no signal waits, the entry's own stretch is its begin. -/
theorem Between.lone (wired : Wired ctx) (asked : Asked ctx.program) (entry : Entry ctx w flow scope source sub start y) {t u m : Config} {ys : List Action} (there : Between ctx y t) (still : ∀ k : UnitKey, t.state.queuedSignals[k]? = none)
    (ran : (closure Registry.hooks ctx).run (offers w flow scope source) t = some u) (part : Part (closure Registry.hooks ctx) Busy u ys m) (free : ¬ Busy m) :
    (closure Registry.hooks ctx).offered u (begun_ w sub start scope) ∧ ys = [begun_ w sub start scope] ∧ Crossed ctx w flow scope source sub start t m := by
  have ranY := ran
  obtain ⟨d, made, rfl⟩ := (idles_run entry.idles).mp ran
  have inside := entry.inside wired asked there.whole there.known made
  have near := known_neighbour wired asked there.whole there.known
  obtain ⟨busy, offered, only⟩ := lone_signal (ctx := ctx) (c := ⟨[], false, d⟩) rfl rfl ((neighbour_status there.known.site.rest near made).trans there.running) still inside.signals
  obtain ⟨same, ranB⟩ := lone_part busy only (fun {m'} ranB busy' => by
    obtain ⟨_, _, _, same⟩ := there.rests wired asked entry ⟨_, ranY, ranB⟩
    obtain ⟨_, _, _, k, sig, found⟩ := busy'
    rw [same, still] at found; cases found) part free
  exact ⟨offered, same, _, ranY, ranB⟩

/-- The begin is offered where the entry ran and nothing else waits. -/
theorem Between.opens (wired : Wired ctx) (asked : Asked ctx.program) (entry : Entry ctx w flow scope source sub start y) {t u : Config} (there : Between ctx y t) (still : ∀ k : UnitKey, t.state.queuedSignals[k]? = none)
    (ran : (closure Registry.hooks ctx).run (offers w flow scope source) t = some u) : (closure Registry.hooks ctx).offered u (begun_ w sub start scope) := by
  obtain ⟨d, made, rfl⟩ := (idles_run entry.idles).mp ran
  have near := known_neighbour wired asked there.whole there.known
  exact (lone_signal (ctx := ctx) (c := ⟨[], false, d⟩) rfl rfl ((neighbour_status there.known.site.rest near made).trans there.running) still (entry.inside wired asked there.whole there.known made).signals).2.1

section square
variable (wired : Wired ctx) (asked : Asked ctx.program) {c : Config} (over : c.over = false) (round : c.round = []) (running : c.state.status = .running) (silent : ∀ k : UnitKey, c.state.queuedSignals[k]? = none) (whole : Whole ctx c.state)
  (cast : CastKnown ctx v flow scope source e header payload record type_ c.state) (entry : Entry ctx w flow' scope' source' sub start y) (known : y.2.Known ctx y.1 c.state) (unrelated : Unrelated v w)

include entry unrelated in
theorem entry_beside {s : State} : Beside_ ctx v flow e scope type_ header payload record y.1 y.2.own (y.2.effect ctx s) s := by
  obtain ⟨_, _, _, rfl⟩ := entry.nests
  exact ⟨rfl, fun _ no => no, unrelated, cast_quiet⟩

include wired asked running silent whole cast entry known unrelated in
/-- Where the throw ran. -/
theorem cast_opens (finish : payload.placement = .finish) (goes : Goes ctx (thrower v flow e scope) type_ [])
    (audience : ∀ receivers firing, Receives ctx header payload record (thrower v flow e scope) (arrived v flow e scope type_ c.state) receivers firing → Audience ctx scope scope' receivers firing c.state)
    {a : Config} (ran : (closure Registry.hooks ctx).run (offers v flow scope source) c = some a) : Between ctx y a := by
  have near := known_neighbour wired asked whole known
  have beside := entry_beside (flow := flow) (e := e) (scope := scope) (type_ := type_) (header := header) (payload := payload) (record := record) entry unrelated (s := c.state)
  obtain ⟨t, made, rfl⟩ := token_run.mp ran
  have cells := cast_apart wired cast near.tells beside.idle beside.rests beside.unrelated beside.apart
  obtain ⟨_, _, kept⟩ := (cast.runs wired).located c.state cast.start (fun c _ => .refl c _) t () (lift_ok.mpr made)
  have stays := (kind_lasts (p := castOwn scope) wired whole.bound known (idle_sep rfl beside.idle) (fun _ _ no => nomatch no) (cast.adds wired made) (cast.rested wired asked whole made).formed fun {c} read own => ((kept c).2 fun written => (cells.1 c written own).1 read).1).1
  refine ⟨rfl, rfl, (cast.status wired made).trans running, cast.whole wired asked whole made, stays, ?_⟩
  obtain ⟨item, others, firing, u, picked, threw, rfl⟩ := cast_leaves wired cast.plain cast.typed cast.target cast.unmarked cast.unseeded cast.start made
  have leave : K5bThrown.leaving payload (thrower v flow e scope) = K5bPasses.passes (thrower v flow e scope) [] := by unfold K5bThrown.leaving Kernel.Feature.Propagation.throwLeave; rw [finish]
  have left := cast_of (flow := flow) (scope := scope) (e := e) threw
  rw [leave] at left
  obtain ⟨jobs, l, drain, _⟩ := cast_drains wired asked whole cast left made silent goes (audience _ firing picked) entry.idles.sits stays unrelated
  exact ⟨jobs, l, drain⟩

include wired asked running silent whole cast entry known unrelated in
/-- Where the entry ran, and where its begin did: the throw waits as it did. -/
theorem entry_opens {d : State} (made : y.2.next.run ctx y.1 c.state = .ok d) : Inside ctx w sub start scope' c.state d ∧ CastKnown ctx v flow scope source e header payload record type_ d ∧ d.status = .running ∧
    Beside_ ctx v flow e scope type_ header payload record (opening w) ⟨level w sub scope', none, false⟩ (K5bLeaves.choosingEffect ⟨level w sub scope', start⟩ {}) d ∧
    ∀ {z}, act ctx (opening w) (starting w sub start scope') d = .ok z → z.status = .running ∧ (∀ k : UnitKey, z.queuedSignals[k]? = none) ∧ z.queuedTokens[v]? = some (.flow flow scope source) := by
  have near := known_neighbour wired asked whole known
  have inside := entry.inside wired asked whole known made
  have castD := (cast_between wired asked whole cast near (entry_beside entry unrelated)).2 d made
  have run := (neighbour_status known.site.rest near made).trans running
  have beyond : Beside_ ctx v flow e scope type_ header payload record (opening w) ⟨level w sub scope', none, false⟩ (K5bLeaves.choosingEffect ⟨level w sub scope', start⟩ {}) d :=
    ⟨rfl, fun _ no => no, K5bGeneral.Unrelated.symm (bred_token inside.whole.mixed inside.at_.1.site.unrun inside.at_.2.1 castD.start.site.queued castD.unseeded (K5bGeneral.Unrelated.symm unrelated) (.inl rfl)), cast_quiet⟩
  refine ⟨inside, castD, run, beyond, fun {z} madeB => ?_⟩
  obtain ⟨_, _, begins⟩ := entry.begin wired asked inside
  exact ⟨(neighbour_status inside.at_.1.site.rest begins madeB).trans run, fun k => by rw [entry.quiet wired inside madeB]; exact silent k,
    ((cast_between wired asked inside.whole castD begins beyond).2 z madeB).start.site.queued⟩

include wired asked over round running silent whole cast entry known unrelated in
theorem cast_first (opens : ∀ {a}, (closure Registry.hooks ctx).run (offers v flow scope source) c = some a → Between ctx y a) : SquareAt (closure Registry.hooks ctx) Eq c (offers v flow scope source) (offers w flow' scope' source') := by
  refine SquareAt.ofStretches Busy Busy.offers (fun ran part free => ?_) fun {a xs t u ys m} ran part free ran' part' free' => ?_
  · have there := ((opens ran).before wired asked entry part).1
    exact token_offered there.over there.round there.running (silent_of there.over there.round there.running free) (there.waits entry)
  · obtain ⟨there, back⟩ := (opens ran).before wired asked entry part
    obtain ⟨-, rfl, crossed⟩ := there.lone wired asked entry (silent_of there.over there.round there.running free) ran' part' free'
    obtain ⟨a', ⟨_, ranY, ranB⟩, run⟩ := back crossed
    obtain ⟨t', made, rfl⟩ := token_run.mp ran
    obtain ⟨d, madeY, rfl⟩ := (idles_run entry.idles).mp ranY
    obtain ⟨z, madeB, rfl⟩ := signal_run.mp ranB
    obtain ⟨b, one, two⟩ := cast_then wired asked whole cast (known_neighbour wired asked whole known) (entry_beside entry unrelated) made madeY
    obtain ⟨inside, castB, run_, beyond, left⟩ := entry_opens wired asked running silent whole cast entry known unrelated one
    obtain ⟨_, _, begins⟩ := entry.begin wired asked inside
    obtain ⟨b', three, four⟩ := cast_then wired asked inside.whole castB begins beyond two madeB
    obtain ⟨status, still, waits⟩ := left three
    refine ⟨_, (idles_run entry.idles).mpr ⟨b, one, rfl⟩, _, .cons ?_ (signal_run.mpr ⟨b', three, rfl⟩) (.cons (token_offered rfl rfl status still waits) (token_run.mpr ⟨z, four, rfl⟩) run), rfl⟩
    exact (lone_signal (ctx := ctx) (c := ⟨[], false, b⟩) rfl rfl run_ silent inside.signals).2.1

include wired asked running silent whole cast entry known unrelated in
/-- The entry's stretch from where both wait is its begin as well. -/
theorem entry_alone {b t : Config} {xs : List Action} (ran : (closure Registry.hooks ctx).run (offers w flow' scope' source') c = some b) (part : Part (closure Registry.hooks ctx) Busy b xs t) (free : ¬ Busy t) :
    xs = [begun_ w sub start scope'] ∧ ∃ d z, y.2.next.run ctx y.1 c.state = .ok d ∧ act ctx (opening w) (starting w sub start scope') d = .ok z ∧ t = ⟨[], false, z⟩ := by
  obtain ⟨d, made, rfl⟩ := (idles_run entry.idles).mp ran
  obtain ⟨inside, castD, run, _, left⟩ := entry_opens wired asked running silent whole cast entry known unrelated made
  obtain ⟨busy, offered, only⟩ := lone_signal (ctx := ctx) (c := ⟨[], false, d⟩) rfl rfl run silent inside.signals
  obtain ⟨same, ranB⟩ := lone_part busy only (fun {m'} ranB busy' => by
    obtain ⟨z, madeB, rfl⟩ := signal_run.mp ranB
    obtain ⟨_, _, _, k, sig, found⟩ := busy'
    rw [(left madeB).2.1] at found; cases found) part free
  obtain ⟨z, madeB, rfl⟩ := signal_run.mp ranB
  exact ⟨same, d, z, made, madeB, rfl⟩

include wired asked over round running silent whole cast entry known unrelated in
theorem entry_first (opens : ∀ {a}, (closure Registry.hooks ctx).run (offers v flow scope source) c = some a → Between ctx y a) : SquareAt (closure Registry.hooks ctx) Eq c (offers w flow' scope' source') (offers v flow scope source) := by
  have alone := fun {b xs t} => entry_alone wired asked running silent whole cast entry known unrelated (b := b) (xs := xs) (t := t)
  intro f first
  refine SquareAt.ofStretches Busy Busy.offers (fun ran part free => ?_) (fun {b xs t u ys m} ran part free ran' part' free' => ?_) first
  · obtain ⟨-, d, z, made, madeB, rfl⟩ := alone ran part free
    obtain ⟨_, _, _, _, left⟩ := entry_opens wired asked running silent whole cast entry known unrelated made
    obtain ⟨status, still, waits⟩ := left madeB
    exact token_offered rfl rfl status still waits
  · obtain ⟨rfl, d, z, madeY, madeB, rfl⟩ := alone ran part free
    obtain ⟨x, madeX, rfl⟩ := token_run.mp ran'
    obtain ⟨inside, castD, run_, beyond, _⟩ := entry_opens wired asked running silent whole cast entry known unrelated madeY
    obtain ⟨_, _, begins⟩ := entry.begin wired asked inside
    obtain ⟨p, one, two⟩ := then_cast wired asked inside.whole castD begins beyond madeB madeX
    obtain ⟨a, three, four⟩ := then_cast wired asked whole cast (known_neighbour wired asked whole known) (entry_beside entry unrelated) madeY one
    have ranX := token_run.mpr ⟨a, three, rfl⟩
    obtain ⟨l, run, there, m', lastY, lastB⟩ := (opens ranX).behind wired asked entry ⟨_, (idles_run entry.idles).mpr ⟨p, four, rfl⟩, signal_run.mpr ⟨x, two, rfl⟩⟩ part'
    obtain ⟨o', r', g', same⟩ := there.rests wired asked entry ⟨_, lastY, lastB⟩
    have still := silent_of there.over there.round there.running fun busy => free' ⟨o', r', g', same.symm ▸ busy.2.2.2⟩
    exact ⟨_, ranX, _, run.append (.cons (token_offered there.over there.round there.running still (there.waits entry)) lastY (.cons (there.opens wired asked entry still lastY) lastB .nil)), rfl⟩
end square

/-- **The square of a heard throw and an entry that queues a signal**, asked where the two tokens wait. The throw, its firings, the cancellations, the
boundaries' completions and its own completion on one side; the token that enters a plain Sub-Process and the begin of its None Start on the other. -/
theorem thrown_entry (wired : Wired ctx) (asked : Asked ctx.program) {c : Config} (over : c.over = false) (round : c.round = []) (running : c.state.status = .running) (silent : ∀ k : UnitKey, c.state.queuedSignals[k]? = none) (whole : Whole ctx c.state)
    (cast : CastKnown ctx v flow scope source e header payload record type_ c.state) (finish : payload.placement = .finish) (goes : Goes ctx (thrower v flow e scope) type_ [])
    (entry : Entry ctx w flow' scope' source' sub start y) (known : y.2.Known ctx y.1 c.state) (unrelated : Unrelated v w)
    (audience : ∀ receivers firing, Receives ctx header payload record (thrower v flow e scope) (arrived v flow e scope type_ c.state) receivers firing → Audience ctx scope scope' receivers firing c.state) :
    SquareAt (closure Registry.hooks ctx) Eq c (offers v flow scope source) (offers w flow' scope' source') ∧ SquareAt (closure Registry.hooks ctx) Eq c (offers w flow' scope' source') (offers v flow scope source) :=
  have opens := fun {a} ran => cast_opens wired asked running silent whole cast entry known unrelated finish goes audience (a := a) ran
  ⟨cast_first wired asked over round running silent whole cast entry known unrelated opens, entry_first wired asked over round running silent whole cast entry known unrelated opens⟩

end K5bCasting

#print axioms K5bCasting.thrown_entry
#print axioms K5bCasting.Entry.runs
