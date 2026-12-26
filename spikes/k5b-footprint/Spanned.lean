module

public import Clusters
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
import all Besieging
import all Born
import all Bounded
import all Breaks
import all Broods
import all Cancels
import all Casting
import all Casts
import all Caught
import all Claiming
import all Closers
import all Closes
import all Clusters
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
import all Framing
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
import all Interrupting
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
import all Placing
import all Queued
import all Raised
import all Removes
import all Removing
import all Scoped
import all Settles
import all Shifting
import all Siblings
import all Signalled
import all Solo
import all Spans
import all Squares
import all Stages
import all Standing
import all Stilled
import all Strands
import all Strangers
import all Stretch
import all Survive
import all Swaps
import all Tallied
import all Tells
import all Tended
import all Threw
import all Throughs
import all Thrown
import all Ties
import all Told
import all Turns
import all Twins
import all Tying
import all Unit
import all Withdrawing
import all Works
import all Writes
@[expose] public section

namespace K5bFrame

open Kernel Kernel.Step Kernel.Laws.Step Kernel.Proofs.Concurrency Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge
open Kernel.Laws.State hiding ordered HangsOn Fired
open K5bWaking (conditionReads)
open K5bAccuracy (Wired)
open K5bPasses (passes)
open K5bStrands (Below)
open K5bDue K5bTwins K5bGeneral K5bOffered K5bUnit K5bSignalled K5bClosers K5bAlways K5bCasting

local instance waitsSpanned : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {program : Program} {s t u : State} {v w k : UnitKey} {σ scope : ScopeOccurrenceId} {H : Hold} {y : Job} {jobs : List Job} {l : Option Leaver} {T : OccurrenceId → Prop}

/-! ## The least whole holding is whole -/

/-- What owns a scope occurrence, or has something hanging on it, has begun. -/
theorem begun_of (formed : WellFormed program s) {h : OccurrenceId} (is_ : (∃ (x : ScopeOccurrenceId) (r : ScopeOccurrence), s.scopeMap[x]? = some r ∧ r.occurrence = some h) ∨ ∃ (key : ItemKey) (item : OpenItem), s.openItems[key]? = some item ∧ item.attachedTo = some h) :
    ∃ o, s.occurrenceMap[h]? = some o ∧ o.begun = true := by
  have given : ∃ o ∈ s.occurrences, o.id = h ∧ o.begun = true := by
    rcases is_ with ⟨x, r, found, owns⟩ | ⟨key, item, found, hangs⟩
    · exact formed.owned.scopeOwners r (by rw [scopes_eq]; exact mem_scopeList.mpr ⟨_, found⟩) h owns
    · obtain ⟨o, inside, is_, begun, -⟩ := formed.owned.attachments item (mem_itemList.mpr ⟨_, found⟩) h hangs
      exact ⟨o, inside, is_, begun⟩
  obtain ⟨o, inside, is_, begun⟩ := given
  obtain ⟨_, record⟩ := mem_occurrenceList.mp inside
  exact ⟨o, by rw [← is_, formed.distinct.occurrencesKeyed _ _ record]; exact record, begun⟩

theorem all_entire (formed : WellFormed program s) : (all_of T v s).Entire s := by
  have top : ∀ {key : ItemKey} {item : OpenItem} {h h' : OccurrenceId}, s.openItems[key]? = some item → item.attachedTo = some h → key.occurrence = h' → ((∃ (x : ScopeOccurrenceId) (r : ScopeOccurrence), s.scopeMap[x]? = some r ∧ r.occurrence = some h') ∨ ∃ (key : ItemKey) (item : OpenItem), s.openItems[key]? = some item ∧ item.attachedTo = some h') → False :=
    fun found hangs same is_ => by
      obtain ⟨o, record, begun⟩ := begun_of formed is_
      subst same
      rw [hung_unbegun formed found hangs record] at begun; cases begun
  refine ⟨fun key item h found hangs has => ?_, fun x r h found owns has => ?_, fun x id has inside => ?_, fun x has => ?_⟩
  · rcases has with inT | ⟨h', key', item', inT, found', hangs', same⟩ | ⟨x, r, h', inT, found', owns, above⟩
    · exact .inr (.inl ⟨h, key, item, inT, found, hangs, rfl⟩)
    · exact (top found' hangs' same (.inr ⟨_, _, found, hangs⟩)).elim
    · exact .inr (.inr ⟨x, r, h', inT, found', owns, by rw [item_level formed found hangs]; exact above⟩)
  · rcases has with inT | ⟨h', key', item', inT, found', hangs', same⟩ | ⟨y, r', h', inT, found', owns', above⟩
    · exact ⟨x, r, r, h, h, inT, found, owns, List.suffix_rfl, found, owns⟩
    · exact (top found' hangs' same (.inl ⟨_, _, found, owns⟩)).elim
    · exact ⟨y, r', r, h', h, inT, found', owns', List.IsSuffix.trans above (K5bCounts.above_of_parent (owned_parent formed found owns)), found, owns⟩
  · obtain ⟨y, r, _, h, _, inT, found, owns, above, _⟩ := has
    exact .inr (.inr ⟨y, r, h, inT, found, owns, List.IsSuffix.trans above inside⟩)
  · obtain ⟨y, r, r', h, h', inT, found, owns, above, found', owns'⟩ := has
    have parent := owned_parent formed found' owns'
    refine ⟨Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [found']; rfl), h', ?_, parent⟩
    rcases above_or_eq above parent with outer | same
    · exact .inr (.inr ⟨y, r, h, inT, found, owns, outer⟩)
    · subst same; rw [found] at found'; cases found'; rw [owns] at owns'; cases owns'; exact .inl inT

/-! ## What the units of a drain take and leave in the queue -/

theorem erased_old {m : TreeMap UnitKey Signal compare} {key : UnitKey} {other : Signal} (found : (m.erase k)[key]? = some other) : m[key]? = some other := by
  rw [Std.ExtTreeMap.getElem?_erase] at found
  split at found
  · cases found
  · exact found

section asks
variable {q : Own} {signal : Signal} {id : OccurrenceId}

theorem taken_goes (named : K5bAlways.names signal = some id) (lies : home signal = some id.scope) (goes : Goes_ q t id) :
    (∀ id', K5bAlways.names signal = some id' → Goes_ q t id') ∧ ∀ z, home signal = some z → (holding q t k).Reaches t q.home z :=
  ⟨fun _ same => Option.some.inj (named.symm.trans same) ▸ goes, fun _ same => Option.some.inj (lies.symm.trans same) ▸ reach_goes goes⟩

theorem left_goes (named : K5bAlways.names signal = some id) (lies : home signal = some id.scope) (goes : Goes_ q t id) :
    (∀ id', K5bAlways.names signal = some id' → Goes_ q t id' ∨ t.occurrenceMap[id']? = none ∧ (holding q t k).Reaches t q.home id'.scope) ∧ ∀ z, home signal = some z → (holding q t k).Reaches t q.home z :=
  ⟨fun id' same => .inl ((taken_goes (k := k) named lies goes).1 id' same), (taken_goes named lies goes).2⟩

/-- A unit that takes its own signal and leaves none. -/
theorem mute_asks (queued : t.queuedSignals[k]? = some signal) (named : K5bAlways.names signal = some id) (lies : home signal = some id.scope) (goes : Goes_ q t id) (quiet : u.queuedSignals = t.queuedSignals.erase k) : Asks q k t u :=
  ⟨fun _ found => Option.some.inj (queued.symm.trans found) ▸ taken_goes named lies goes, fun _ _ found => .inl (erased_old (quiet ▸ found))⟩
end asks

theorem fire_asks (wired : Wired ctx) {item : OpenItem} {fired : Fired} {host : OccurrenceId} {child : Kind} {o bear : Occurrence} {flows : List FlowId} {type_ : String} (known : (Kind.fire item fired host).Known ctx k t) (heir : Heir ctx item host child o bear flows type_ t)
    (queued : t.queuedSignals[k]? = some (.fire item.id fired)) (ran : (Kind.fire item fired host).next.run ctx k t = .ok u) : Asks (Kind.fire item fired host).own k t u := by
  have hung : Goes_ (Kind.fire item fired host).own t item.id.occurrence := .inr (.inl ⟨host, item.id, item, rfl, known.2.start.stands, known.1.hangs, rfl⟩)
  refine ⟨fun signal found => Option.some.inj (queued.symm.trans found) ▸ taken_goes rfl rfl hung, fun key signal found => ?_⟩
  rw [fire_signals wired known heir ran, Std.ExtTreeMap.getElem?_insert] at found
  split at found
  · exact .inr (Option.some.inj found ▸ left_goes (id := bear.id) rfl rfl (heir.named ▸ hung))
  · rw [Std.ExtTreeMap.getElem?_insert] at found
    split at found
    · exact .inr (Option.some.inj found ▸ left_goes (id := host) rfl rfl (.inl rfl))
    · exact .inl (erased_old found)

theorem job_asks (wired : Wired ctx) (whole : Whole ctx t) (drain : Drain ctx y jobs l t) {kind : Kind} {sig : Signal} (inside : (k, kind) ∈ jobs) (work : kind.next = .signal sig) (queued : t.queuedSignals[k]? = some sig) (ran : kind.next.run ctx k t = .ok u) :
    Asks kind.own k t u := by
  have known := drain.known whole inside work queued
  have drawn := drain.drawn _ inside
  cases drawn with
  | fire heir => exact fire_asks wired known heir (queued.trans (congrArg some (Work.signal.inj work).symm)) ran
  | cancel => exact mute_asks (queued.trans (congrArg some (Work.signal.inj work).symm)) rfl rfl (.inl rfl) (cancel_signals wired known ran)
  | bare => exact mute_asks (queued.trans (congrArg some (Work.signal.inj work).symm)) rfl rfl (.inl rfl) (bare_signals wired known ran)
  | pass => exact mute_asks (queued.trans (congrArg some (Work.signal.inj work).symm)) rfl rfl (.inl rfl) (K5bSolo.pass_shape wired known.unseeded known.passer known.start ran).2.1
  | waits token => rw [work] at token; cases token

theorem leaver_asks (wired : Wired ctx) {r : Leaver} (stands : r.Stands ctx t) (ran : act ctx r.key (passes r.o r.flows) t = .ok u) : Asks (leaveOwn r.o) r.key t u := by
  have left := act_left wired stands.goes stands.unseeded stands.at_.1 (left_fresh stands.own stands.at_.1 stands.unoffered) ran
  refine ⟨fun signal found => ?_, fun key signal found => ?_⟩
  · rw [stands.at_.1.site.queued] at found; cases found
    exact ⟨fun id same => by cases same; exact .inl rfl, fun z same => by cases same; exact reach_goes (own := leaveOwn r.o) (.inl rfl)⟩
  · rw [left.signals, Std.ExtTreeMap.getElem?_erase] at found
    split at found
    · cases found
    · exact .inl found

/-- **Any unit with a known footprint and a known queue says the one sentence.** -/
theorem near_step {q : Own} {e : Effect} {F W : Foot} {run : State → Outcome} {Holds : State → Prop} (near : Neighbour ctx w q e F W run Holds t) (seat : ∀ id, q.acts = some id → id.scope = q.home) (whole : Whole ctx t) (rest : Rested ctx.program t) (ran : run t = .ok u) (asks : Asks q w t u) :
    Step_ (holding q t w) w q.home t u :=
  Told_.step (e := e) (W := W) ⟨whole, rest, near.whole u ran, near.tells, seat, near.adds u ran, asks, fun _ unwritten => near.still ran fun written => unwritten (near.writes _ written)⟩

/-! ## The whole stretch -/

/-- What a unit of the stretch goes on with, where it works and its key, seen from the start. -/
structure Fits (s : State) (H : Hold) (v : UnitKey) (σ : ScopeOccurrenceId) (q : Own) (w : UnitKey) : Prop where
  acts : ∀ h, q.acts = some h → Has_ s H σ h
  works : H.Reaches s σ q.home
  key : Below v w

/-- **At every state of the stretch: from its start it was one step.** -/
structure Over (ctx : Ctx) (s : State) (H : Hold) (v : UnitKey) (σ : ScopeOccurrenceId) (y : Job) (t : State) : Prop where
  drains : ∃ jobs l, Drain ctx y jobs l t ∧ (∀ b ∈ jobs, b = y ∨ Fits s H v σ b.2.own b.1) ∧ ∀ r, l = some r → Fits s H v σ (leaveOwn r.o) r.key
  says : Step_ H v σ s t

theorem Over.next (wired : Wired ctx) (asked : Asked ctx.program) (formed : WellFormed ctx.program s) (entire : H.Entire s) (seated : ∀ (f : Fact) k z, f.In s → f.key = some k → f.place = some z → z ∈ s.scopeMap)
    (over : Over ctx s H v σ y t) (whole : Whole ctx t) (rest : Rested ctx.program t) (knownY : y.2.Known ctx y.1 t) {sig : Signal} (queued : t.queuedSignals[k]? = some sig) (ran : act ctx k sig t = .ok u) : Over ctx s H v σ y u := by
  obtain ⟨jobs, l, drain, fits, leaves⟩ := over.drains
  rcases drain.signals _ _ queued with ⟨kind, inside, work⟩ | ⟨r, rfl, rfl, rfl⟩
  · have known := drain.known whole inside work queued
    have ran : kind.next.run ctx k t = .ok u := by rw [work]; exact ran
    obtain ⟨jobs', next, fewer⟩ := drain.next wired asked whole knownY inside work known ran
    have fit := (fits _ inside).resolve_left fun same => drain.other knownY inside work known (congrArg Prod.fst same)
    exact ⟨⟨jobs', l, next, fun b there => fits b (fewer b there), leaves⟩,
      Step_.then formed entire over.says (of_known formed whole.mixed.placed.1 entire over.says fit.acts fit.works fit.key) (near_step (known_neighbour wired asked whole known) known.seat whole rest ran (job_asks wired whole drain inside work queued ran)) seated⟩
  · have fit := leaves r rfl
    have stands := (drain.leaver r rfl).1
    exact ⟨⟨jobs, none, drain.leaves wired asked whole ran, fits, fun _ no => nomatch no⟩,
      Step_.then formed entire over.says (of_known formed whole.mixed.placed.1 entire over.says fit.acts fit.works fit.key) (near_step (stands.near wired asked whole) (fun _ is => by cases is; exact stands.at_.1.seat) whole rest ran (leaver_asks wired stands ran)) seated⟩

/-- At rest every queued thing lies in a scope occurrence that stands. -/
theorem seated_rest (formed : WellFormed program s) (silent : ∀ k : UnitKey, s.queuedSignals[k]? = none) : ∀ (f : Fact) k z, f.In s → f.key = some k → f.place = some z → z ∈ s.scopeMap := fun f k z there keyed at_ => by
  cases f with
  | token k' one =>
    cases at_
    have member : one ∈ allQueuedTokens s := List.mem_append_left _ (Laws.State.mem_values.mpr ⟨_, there⟩)
    exact standing_in formed (formed.owned.tokenScopes one member)
  | signal k' one => exact nomatch (silent k').symm.trans there
  | record => cases keyed
  | room => cases keyed
  | item => cases keyed
  | parked => cases keyed
  | held => cases keyed
  | loop => cases keyed
  | mark => cases keyed
  | ran => cases at_

/-! ## The throw, to its end -/

/-- A run of what is due, each unit the head of its batch. -/
inductive Stretch (ctx : Ctx) : State → State → Prop where
  | done {t : State} : Stretch ctx t t
  | next {t u r : State} {k : UnitKey} {sig : Signal} : Heads t k sig → Clear t k → act ctx k sig t = .ok u → Stretch ctx u r → Stretch ctx t r

theorem Over.run (wired : Wired ctx) (asked : Asked ctx.program) (formed : WellFormed ctx.program s) (entire : H.Entire s) (seated : ∀ (f : Fact) k z, f.In s → f.key = some k → f.place = some z → z ∈ s.scopeMap)
    (stretch : Stretch ctx t u) : Over ctx s H v σ y t → Whole ctx t → y.2.Known ctx y.1 t → Over ctx s H v σ y u ∧ Whole ctx u ∧ y.2.Known ctx y.1 u := by
  induction stretch with
  | done => exact fun over whole known => ⟨over, whole, known⟩
  | next head clear ran _ rest =>
    intro over whole known
    have drains := K5bCasting.drains wired asked y
    obtain ⟨jobs, l, drain, _⟩ := over.drains
    have beside := drains.aside ⟨jobs, l, drain⟩ known whole head clear
    obtain ⟨⟨_, _, _, _, _, near, sep⟩, unrelated⟩ := beside
    exact rest (over.next wired asked formed entire seated whole known.site.rest known head.queued ran) (near.whole _ ran) (known_beside wired whole near known sep unrelated ran)

variable {flow flow' : FlowId} {scope' : ScopeOccurrenceId} {source source' : Option FlowSource} {e : ElementId} {header : Header} {payload : EventPayload} {record : SignalThrow} {type_ : String}

/-- What the throw takes: its own occurrence, and the hosts of all that hear it. -/
def struck (v : UnitKey) (flow : FlowId) (e : ElementId) (scope : ScopeOccurrenceId) (receivers : List OpenItem) (id : OccurrenceId) : Prop := id = (thrower v flow e scope).id ∨ ∃ item ∈ receivers, item.attachedTo = some id

theorem heard_whole {receivers : List OpenItem} (hosted : ∀ item ∈ receivers, s.openItems[item.id]? = some item ∧ ∃ h, item.attachedTo = some h) {f : Fact} (says : Says (heard v (thrower v flow e scope) receivers) v scope s f) :
    Says (all_of (struck v flow e scope receivers) v s) v scope s f := by
  have more : ∀ {id}, (heard v (thrower v flow e scope) receivers).occ id → (all_of (struck v flow e scope receivers) v s).occ id := fun {id} has => by
    rcases has with same | ⟨item, inside, same⟩
    · exact .inl (.inl same)
    · obtain ⟨stands, h, hangs⟩ := hosted item inside
      exact .inr (.inl ⟨h, _, item, .inr ⟨item, inside, hangs⟩, stands, hangs, same⟩)
  have near : ∀ {z}, (heard v (thrower v flow e scope) receivers).Reaches s scope z → (all_of (struck v flow e scope receivers) v s).Reaches s scope z := fun reaches =>
    reaches.imp_right (Or.imp (fun ⟨id, has, up⟩ => ⟨id, more has, up⟩) fun ⟨_, no, _⟩ => no.elim)
  exact ⟨fun id named => (says.1 id named).imp more fun ⟨a, b⟩ => ⟨a, near b⟩, fun z about => (says.2.1 z about).imp_right fun ⟨_, no, _⟩ => no.elim, fun z at_ => near (says.2.2.1 z at_),
    fun k keyed => (says.2.2.2 k keyed).imp_right (Or.imp (fun ⟨_, _, _, _, _, _, no, _⟩ => no.elim) fun ⟨z, e, n, belongs, root⟩ => ⟨z, e, n, belongs.imp fun r => .imp_right (Or.imp (.imp fun _ => .imp_right more) fun ⟨_, no, _⟩ => no.elim), root⟩)⟩

/-- **After the throw the stretch has begun**, held by the throw's occurrence and the hosts of all that hear it, with all that lies in them. -/
theorem thrown_over (wired : Wired ctx) (asked : Asked ctx.program) (whole : Whole ctx s) (silent : ∀ k : UnitKey, s.queuedSignals[k]? = none) (known : CastKnown ctx v flow scope source e header payload record type_ s)
    {receivers : List OpenItem} {firing : SignalFiring} (cast : Cast_ v (thrower v flow e scope) receivers firing (passes (thrower v flow e scope) []) s t) (marks : t.interrupted = s.interrupted) (journal : ∀ k : UnitKey, k ≠ v → t.transitions[k]? = s.transitions[k]?)
    (ran : castRun ctx v flow scope source s = .ok t) (goes : Goes ctx (thrower v flow e scope) type_ []) (audience : Audience ctx scope scope' receivers firing s) (idles : Idles w flow' scope' source' y) (knownY : y.2.Known ctx y.1 t) (unrelated : Unrelated v w) :
    Over ctx s (all_of (struck v flow e scope receivers) v s) v scope y t := by
  have formed := known.start.toArriveStart.site.rest.formed
  have token : ∀ one, s.queuedTokens[v]? = some one → one.busyScope = scope := fun one found => by have := known.start.toArriveStart.site.queued; rw [this] at found; cases found; rfl
  have hosted : ∀ item ∈ receivers, s.openItems[item.id]? = some item ∧ ∃ h, item.attachedTo = some h := fun item inside => by
    obtain ⟨host, _, _, _, _, _, hear⟩ := audience.hears item inside
    exact ⟨hear.stands, host, hear.hangs⟩
  have says := cast_says (scope := scope) cast ⟨rfl, rfl⟩ silent token marks journal
  obtain ⟨jobs, l, drain, units, last⟩ := cast_drains wired asked whole known cast ran silent goes audience idles knownY unrelated
  refine ⟨⟨jobs, l, drain, fun b inside => ?_, fun r is => ?_⟩, ⟨fun f changed => heard_whole hosted (says.changes f changed), says.made⟩⟩
  · refine (units b inside).imp_right fun ⟨below, item, hears, host, bear, hangs, named, seat, post⟩ => ?_
    have one : (all_of (struck v flow e scope receivers) v s).occ host := .inl (.inr ⟨item, hears, hangs⟩)
    have two : (all_of (struck v flow e scope receivers) v s).occ bear.id := .inr (.inl ⟨host, _, item, .inr ⟨item, hears, hangs⟩, (hosted item hears).1, hangs, named.symm⟩)
    generalize b.2.own = q at post
    cases post with
    | host => exact ⟨fun h same => by cases same; exact .inl one, has_reaches (.inl one), below⟩
    | bear => exact ⟨fun h same => by cases same; exact .inl two, by dsimp only; rw [← seat]; exact has_reaches (.inl two), below⟩
  · obtain ⟨same, below⟩ := last r is
    rw [same]
    exact ⟨fun h is_ => by cases is_; exact .inl (.inl (.inl rfl)), .inl fun _ _ above => above, below⟩

/-- **Every claim beside a throw lasts to the end of all it sets off**, whatever the claim is on: it reads only what it holds, and holds nothing of the throw's hosts. -/
theorem claim_over {P : State → Prop} {C : Hold} (wired : Wired ctx) (asked : Asked ctx.program) (formed : WellFormed ctx.program s) (silent : ∀ k : UnitKey, s.queuedSignals[k]? = none)
    (over : Over ctx s (all_of T v s) v σ y t) (whole : Whole ctx t) (known : y.2.Known ctx y.1 t) (stretch : Stretch ctx t u)
    (claim : Local_ (fun s => WellFormed ctx.program s) C P) (apart : Separate s C (all_of T v s) v σ) (here : P s) : P u := by
  obtain ⟨over, whole, _⟩ := over.run wired asked formed (all_entire formed) (seated_rest formed silent) stretch whole known
  exact lasts claim formed whole.mixed.placed.1 over.says apart here

end K5bFrame

#print axioms K5bFrame.all_entire
#print axioms K5bFrame.Over.next
#print axioms K5bFrame.seated_rest
#print axioms K5bFrame.thrown_over
#print axioms K5bFrame.claim_over
