module

public import Drained
public import Joining
public import Turns
import Std.Data.ExtTreeSet.Lemmas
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
# Spike (K5b, sixteenth pilot): the stretch of a throw End Event that interrupting boundaries hear

All that is asked is asked where the token waits. What the throw leaves then satisfies the stretch's invariant, so the square holds.
-/

@[expose] public section

namespace K5bCasting

open Kernel Kernel.Step Kernel.Laws.Step Kernel.Proofs.Concurrency Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge
open K5bDue K5bTwins K5bGeneral K5bOffered K5bUnit K5bSignalled K5bClosers K5bAlways K5bThrown K5bDisarms K5bFires K5bBreaks
open Kernel.Laws.State hiding ordered HangsOn Fired
open K5bAccuracy (Wired)
open K5bPasses (passes)
open K5bExchange (SquareAt)
open K5bHosts (firesEnded)

local instance waitsHears : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t u : State} {v w : UnitKey} {flow flow' : FlowId} {source source' : Option FlowSource} {e : ElementId} {scope scope' : ScopeOccurrenceId} {header : Header} {payload : EventPayload} {record : SignalThrow} {type_ : String}

/-! ## The keys of a batch -/

theorem batchKey_plain (i : Nat) : batchKey v (fun _ => none) i = v.signalUnit i := by
  rw [batchKey_none rfl]
  refine congrArg _ ?_
  induction i with
  | zero => rfl
  | succ i ih => simp [signalPlace, ih]

theorem shot_queued : ∀ (l : List Signal) (n : Nat) (m : TreeMap UnitKey Signal compare) (i : Nat) (sig : Signal), l[i]? = some sig →
    ((l.zipIdx n).foldl (fun signals (signal, index) => signals.insert (batchKey v (fun _ => none) index) signal) m)[v.signalUnit (n + i)]? = some sig
  | [], _, _, _, _, no => by simp at no
  | a :: l, n, m, 0, sig, at_ => by
    cases at_
    have away : ∀ (l : List Signal) (k : Nat) (m : TreeMap UnitKey Signal compare), n < k → m[v.signalUnit n]? = some a →
        ((l.zipIdx k).foldl (fun signals (signal, index) => signals.insert (batchKey v (fun _ => none) index) signal) m)[v.signalUnit n]? = some a := fun l => by
      induction l with
      | nil => exact fun _ _ _ found => found
      | cons b l ih =>
        intro k m above found
        rw [List.zipIdx_cons, List.foldl_cons]
        refine ih (k + 1) _ (by omega) ?_
        rw [Std.ExtTreeMap.getElem?_insert, ite_eq_right fun same => ?_]
        · exact found
        · have := Std.LawfulEqCmp.eq_of_compare same
          rw [batchKey_plain] at this
          have := (UnitKey.signalUnit_inj.mp this).2; omega
    rw [List.zipIdx_cons, List.foldl_cons, Nat.add_zero]
    exact away l (n + 1) _ (by omega) (by rw [Std.ExtTreeMap.getElem?_insert, ite_eq_left (by rw [batchKey_plain]; exact Std.ReflCmp.compare_self)])
  | a :: l, n, m, i + 1, sig, at_ => by
    rw [List.zipIdx_cons, List.foldl_cons, show n + (i + 1) = n + 1 + i by omega]
    exact shot_queued l (n + 1) _ i sig at_

/-! ## What stands once the unit is over -/

/-- Against the state the token waited in. -/
structure Cast_ (v : UnitKey) (o : Occurrence) (receivers : List OpenItem) (firing : SignalFiring) (leave : Signal) (s t : State) : Prop where
  scopes : t.scopeMap = s.scopeMap
  slots : t.slots = s.slots
  items : t.openItems = s.openItems
  tokens : t.queuedTokens = s.queuedTokens.erase v
  records : t.occurrenceMap = s.occurrenceMap.insert o.id o
  queued : ∀ i sig, (shots receivers firing leave)[i]? = some sig → t.queuedSignals[v.signalUnit i]? = some sig
  only : ∀ (k : UnitKey) sig, t.queuedSignals[k]? = some sig → s.queuedSignals[k]? = some sig ∨ ∃ i, k = v.signalUnit i ∧ (shots receivers firing leave)[i]? = some sig

theorem cast_of {o : Occurrence} {receivers : List OpenItem} {firing : SignalFiring} {leave : Signal} (threw : Threw v o leave receivers firing s u) : Cast_ v o receivers firing leave s (firesEnded v flow scope e u) := by
  obtain ⟨scopes, items, records, slots, -, tokens, -⟩ := K5bHosts.fires_ended (v := v) (flow := flow) (scope := scope) (task := e) threw.bare
  have shape : (firesEnded v flow scope e u).queuedSignals = (shots receivers firing leave).zipIdx.foldl (fun signals (signal, index) => signals.insert (batchKey v (fun _ => none) index) signal) s.queuedSignals := by
    rw [← threw.batch, ← threw.queue]
    simp [firesEnded, queueBatch_grouped_eq, Kernel.Laws.Step.journalDraft_eq]
  refine ⟨scopes.trans threw.scopes, slots.trans threw.slots, items.trans threw.items, tokens.trans threw.tokens, records.trans threw.records, fun i sig at_ => ?_, fun k sig found => ?_⟩
  · rw [shape]; simpa using shot_queued (v := v) _ 0 s.queuedSignals i sig at_
  · rw [shape] at found
    refine (inserted_signals (w := v) _ found).imp_right fun ⟨i, inside, same⟩ => ⟨i, same.trans (batchKey_plain i), List.mem_zipIdx_iff_getElem?.mp inside⟩

/-! ## Who hears it -/

/-- **A receiver, as it waits**: an interrupting boundary on a host that stands, whose own completion leaves by flows. `outside` and `away`: neither the
throw nor the other token lies in what its firing withdraws. -/
structure Hearer (ctx : Ctx) (scope scope' : ScopeOccurrenceId) (item : OpenItem) (firing : SignalFiring) (host : OccurrenceId) (k : Kind) (o b : Occurrence) (flows : List FlowId) (type_ : String) (s : State) : Prop where
  fired : K5bFires.Queued (.signal firing)
  stands : s.openItems[item.id]? = some item
  site : item.site = .boundary host
  hangs : item.attachedTo = some host
  found : ∃ owner boundary, ctx.program.boundary? item.element = some (owner, boundary) ∧ boundary.interrupting = true
  evented : ((ctx.program.element? item.element).bind (·.activity?)) = none
  seized : Seized ctx s host
  interior : ∀ x ∈ s.owners.getD host ∅, ∀ entry, s.scopeMap[x]? = some entry → Interior ctx.program entry
  heir : Heir ctx item host k o b flows type_ s
  outside : ∀ x ∈ s.owners.getD host ∅, ¬ Above scope x
  away : ∀ x ∈ s.owners.getD host ∅, ¬ Above scope' x

theorem owners_same (formed : WellFormed ctx.program s) (formed' : WellFormed ctx.program t) (scopes : t.scopeMap = s.scopeMap) {h : OccurrenceId} {x : ScopeOccurrenceId} : x ∈ t.owners.getD h ∅ ↔ x ∈ s.owners.getD h ∅ := by
  rw [formed.owners.members, formed'.owners.members]; unfold ownerIn; rw [scopes]

/-- Who hears it, and that no two hear on hosts that withdraw each other. -/
structure Audience (ctx : Ctx) (scope scope' : ScopeOccurrenceId) (receivers : List OpenItem) (firing : SignalFiring) (s : State) : Prop where
  hears : ∀ item ∈ receivers, ∃ host k o b flows type_, Hearer ctx scope scope' item firing host k o b flows type_ s
  separate : receivers.Pairwise fun a b => ∀ h h', a.attachedTo = some h → b.attachedTo = some h' → K5bFired.Separate s h h'

theorem CastKnown.journals (asked : Asked ctx.program) (mixed : K5bMixed.Mixed ctx s) (known : CastKnown ctx v flow scope source e header payload record type_ s) (ran : castRun ctx v flow scope source s = .ok t) {key : UnitKey} (other : key ≠ v) (unseeded : key ≠ .ofRoot .seed)
    (unrun : s.transitions.contains key = false) : t.transitions.contains key = false := by
  have queued := known.start.site.queued
  unfold castRun tokenUnit at ran
  cases moved : moveToken Registry.hooks ctx v (.flow flow scope source) (s.takeToken v) with
  | error e => rw [moved] at ran; cases ran
  | ok a =>
    rw [moved] at ran; cases ran
    obtain ⟨ran, -⟩ := K5bMixed.ran_mixed asked mixed (.token queued moved)
    exact Bool.eq_false_iff.mpr fun found => ((ran.journal key).mp (.inl found)).elim (fun old => old.elim (fun old => by rw [unrun] at old; cases old) unseeded) other

section over
variable {o : Occurrence} {receivers : List OpenItem} {firing : SignalFiring} {leave : Signal} (cast : Cast_ v o receivers firing leave s t) (fresh : s.occurrenceMap[o.id]? = none) (formed : WellFormed ctx.program s) (rest : Rested ctx.program t)
include cast fresh formed rest

omit formed rest in
theorem Cast_.old {id : OccurrenceId} {r : Occurrence} (found : s.occurrenceMap[id]? = some r) : t.occurrenceMap[id]? = some r := by
  rw [cast.records, Std.ExtTreeMap.getElem?_insert, ite_eq_right fun same => ?_]
  · exact found
  · rw [← Std.LawfulEqCmp.eq_of_compare same, fresh] at found; cases found

theorem Cast_.heir {item : OpenItem} {host : OccurrenceId} {k : Kind} {r b : Occurrence} {flows : List FlowId} {type_ : String} (heir : Heir ctx item host k r b flows type_ s) : Heir ctx item host k r b flows type_ t := by
  refine { heir with record := cast.old fresh heir.record, cancels := ?_, unheld := by rw [cast.slots]; exact heir.unheld, reserved := cast.old fresh heir.reserved }
  have same : t.owners.getD host ∅ = s.owners.getD host ∅ := Std.ExtTreeMap.ext_mem_unit fun x => owners_same formed rest.formed cast.scopes
  have kept : (t.ownedBy host).map (·.id) = (s.ownedBy host).map (·.id) := by rw [K5bWipes.owned_ids formed, K5bWipes.owned_ids rest.formed, same]
  rw [kept]; exact heir.cancels

theorem Cast_.seized {host : OccurrenceId} (seized : Seized ctx s host) : Seized ctx t host := by
  have riding : ∀ {other : OpenItem}, Riding ctx s other → Riding ctx t other := fun r =>
    ⟨r.timed, r.unnamed, r.calm, r.record.imp fun _ => cast.old fresh, fun key other found => r.alone key other (cast.items ▸ found), fun key other found => r.bare key other (cast.items ▸ found), fun x entry found => r.unowning x entry (cast.scopes ▸ found)⟩
  refine ⟨seized.record.imp fun _ => cast.old fresh, cast.scopes ▸ seized.stands, fun other hung => (seized.hung other ⟨cast.items ▸ hung.1, hung.2⟩).imp (fun ⟨f, used⟩ => ⟨⟨f.record.imp fun _ => cast.old fresh, f.addressed, fun key other found => f.alone key other (cast.items ▸ found),
    fun key other found at_ => (f.bare key other (cast.items ▸ found) at_).imp_right riding, fun x entry found => f.unowning x entry (cast.scopes ▸ found)⟩, used⟩) riding, fun other found => seized.waits other (cast.items ▸ found)⟩

theorem Cast_.known (runless : t.slots.compensation.runMap = ∅) {item : OpenItem} {host : OccurrenceId} {k : Kind} {r b : Occurrence} {flows : List FlowId} {type_ : String} (hear : Hearer ctx scope scope' item firing host k r b flows type_ s) {i : Nat} (at_ : receivers[i]? = some item)
    (unrun : t.transitions.contains (v.signalUnit i) = false) (untokened : t.queuedTokens[v.signalUnit i]? = none) : (Kind.fire item (.signal firing) host).Known ctx (v.signalUnit i) t := by
  have stands : t.openItems[item.id]? = some item := cast.items ▸ hear.stands
  have inside := (List.getElem?_eq_some_iff.mp at_).1
  have queued : t.queuedSignals[v.signalUnit i]? = some (.fire item.id (.signal firing)) := cast.queued i _ (by
    unfold shots
    rw [List.getElem?_append_left (by simpa using inside), List.getElem?_map, at_]; rfl)
  exact ⟨⟨child_unseeded i, hear.fired, hear.site, hear.hangs, hear.found, hear.evented⟩, ⟨⟨⟨rest, queued, unrun⟩, stands, alike_self rest.formed runless, (hung_alone rest.formed ⟨stands, hear.hangs⟩).2.2.2.2⟩, cast.seized fresh formed rest hear.seized,
    fun x inside entry found => hear.interior x ((owners_same formed rest.formed cast.scopes).mp inside) entry (cast.scopes ▸ found), untokened⟩⟩
end over

/-- One entry each. -/
theorem listed_ {α β : Type} {f : β → α} {P : β → Prop} : ∀ {l : List α}, (∀ x ∈ l, ∃ b, f b = x ∧ P b) → ∃ bs : List β, bs.map f = l ∧ ∀ b ∈ bs, P b
  | [], _ => ⟨[], rfl, fun _ no => nomatch no⟩
  | x :: _, each => by
    obtain ⟨b, named, holds⟩ := each x (.head _)
    obtain ⟨bs, keys, all⟩ := listed_ fun x inside => each x (.tail _ inside)
    exact ⟨b :: bs, by rw [List.map_cons, named, keys], fun y inside => (List.mem_cons.mp inside).elim (fun same => same ▸ holds) (all y)⟩

/-- **Whatever a firing brings, its keys are unrelated to a token that waits.** -/
theorem bred_token (mixed : K5bMixed.Mixed ctx t) {i : Nat} (unrun : t.transitions.contains (v.signalUnit i) = false) (untokened : t.queuedTokens[v.signalUnit i]? = none) {token : Token} (queued : t.queuedTokens[w]? = some token) (unseeded : w ≠ .ofRoot .seed) (apart : Unrelated v w) {a : UnitKey} (bred : Bred (v.signalUnit i) a) : Unrelated a w := by
  have hung : K5bDue.Hung t w := mixed.rooted.tokens _ (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [queued]; rfl))
  have orphan : ∀ {p : UnitKey} step, t.transitions.contains p = false → p ≠ .ofRoot .seed → w ≠ p.push step := fun step no no' same =>
    (hung _ step same).elim (fun ran => by rw [no] at ran; cases ran) no'
  have child := fun j => (childless mixed (child_unseeded i) unrun j).1
  have away : v.signalUnit i ≠ w := fun same => by rw [same, queued] at untokened; cases untokened
  rcases bred with rfl | ⟨j, rfl⟩
  · exact ⟨away, fun k => ⟨UnitKey.signalUnit_ne_tokenUnit _ _ _ _, fun same => apart.1 (UnitKey.signalUnit_inj.mp same).1, orphan _ unrun (child_unseeded i), orphan _ unrun (child_unseeded i)⟩⟩
  · exact ⟨fun same => orphan _ unrun (child_unseeded i) same.symm, fun k => ⟨UnitKey.signalUnit_ne_tokenUnit _ _ _ _, fun same => away (UnitKey.signalUnit_inj.mp same).1, orphan _ (child j) (child_unseeded j), orphan _ (child j) (child_unseeded j)⟩⟩

/-! ## The invariant holds where the throw has run -/

/-- The throw's occurrence. -/
abbrev thrower (v : UnitKey) (flow : FlowId) (e : ElementId) (scope : ScopeOccurrenceId) : Occurrence := begunTask v flow e scope

/-- The throw's own completion, at its place in the batch. -/
abbrev leaver (v : UnitKey) (flow : FlowId) (e : ElementId) (scope : ScopeOccurrenceId) (type_ : String) (n : Nat) : Leaver := ⟨v.signalUnit n, thrower v flow e scope, [], type_⟩

section hears
variable (wired : Wired ctx) (asked : Asked ctx.program) (whole : Whole ctx s) (known : CastKnown ctx v flow scope source e header payload record type_ s)
  {receivers : List OpenItem} {firing : SignalFiring} (cast : Cast_ v (thrower v flow e scope) receivers firing (passes (thrower v flow e scope) []) s t) (ran : castRun ctx v flow scope source s = .ok t)
include asked whole known cast ran

theorem child_waits (i : Nat) : t.transitions.contains (v.signalUnit i) = false ∧ t.queuedTokens[v.signalUnit i]? = none := by
  have none_ := childless whole.mixed known.unseeded known.start.site.unrun i
  refine ⟨known.journals asked whole.mixed ran (K5bStands.signalUnit_ne v i) (child_unseeded i) none_.1, ?_⟩
  rw [cast.tokens, Std.ExtTreeMap.getElem?_erase]
  split
  · rfl
  · exact none_.2.1

include wired
/-- The throw's completion waits, on a record nothing else names. -/
theorem leaver_stands (goes : Goes ctx (thrower v flow e scope) type_ []) : (leaver v flow e scope type_ receivers.length).Stands ctx t := by
  have at_ := known.start.toArriveStart
  have formed := at_.site.rest.formed
  have fresh : s.occurrenceMap[(thrower v flow e scope).id]? = none := at_.absent known.unseeded
  have rest := known.rested wired asked whole ran
  have stands : scope ∈ s.scopeMap := queued_stands formed at_.site.queued
  obtain ⟨unrun, untokened⟩ := child_waits asked whole known cast ran receivers.length
  have absent : ∀ {r : Occurrence}, r ∈ s.occurrences → r.id ≠ (thrower v flow e scope).id := fun {r} inside same => by
    obtain ⟨key, found⟩ := mem_occurrenceList.mp inside
    rw [← formed.distinct.occurrencesKeyed _ _ found, same, fresh] at found; cases found
  refine ⟨goes, ⟨rfl, rfl, rfl⟩, K5bLanes.signalUnit_unoffered, child_unseeded _, ⟨⟨⟨rest, cast.queued _ _ ?_, unrun⟩, ?_, fun other inside => ?_, ?_, ?_⟩, untokened⟩, cast.scopes ▸ stands, ?_⟩
  · unfold shots; rw [List.getElem?_append_right (by simp)]; simp
  · rw [cast.records]; exact Std.ExtTreeMap.getElem?_insert_self
  · rw [cast.items] at inside
    exact ⟨fun same => by obtain ⟨r, there, named, _⟩ := formed.owned.itemOccurrences other inside; exact absent there (named.trans same), fun same => by obtain ⟨r, there, named, _⟩ := formed.owned.attachments other inside _ same; exact absent there named⟩
  · refine K5bThroughs.set_empty _ fun x inside => ?_
    have owned := (formed.owners.members _ _).mp ((owners_same formed rest.formed cast.scopes).mp inside)
    unfold ownerIn at owned
    obtain ⟨entry, found, named⟩ := Option.bind_eq_some_iff.mp owned
    exact absurd named (Kernel.Proofs.Concurrency.ownerless formed fresh entry (mem_scopeList.mpr ⟨_, found⟩))
  · rw [cast.slots]; exact start_unlooped known.unseeded at_
  · rw [cast.slots]
    cases found : s.slots.heldMap[(thrower v flow e scope).id]? with
    | none => rfl
    | some held =>
      have tabled := (formed.covered.held _ _ found).2.2.2.2.2 v 0 rfl
      rcases formed.issuer.ran v 0 _ tabled with ran | same
      · rw [at_.site.unrun] at ran; cases ran
      · have idle := at_.site.rest.running; simp only [runningOf, Prod.mk.injEq] at idle
        exact absurd (same.trans idle.1) known.unseeded

end hears

/-- All a stretch asks of the token beside: it waits there, and its unit goes on with no occurrence. -/
structure Idles (w : UnitKey) (flow : FlowId) (scope : ScopeOccurrenceId) (source : Option FlowSource) (y : Job) : Prop where
  token : y.1 = w ∧ y.2.next = .token flow scope source
  own : y.2.own = ⟨scope, none, false⟩

theorem begins_idles {y : Job} (begins : Begins ctx w flow scope source y) : Idles w flow scope source y := ⟨begins_token begins, by obtain ⟨_, _, _, _, _, rfl, -⟩ := begins; rfl⟩

/-- What a volley asks of the unit beside: a token waits for it, and it goes on with no occurrence. -/
structure Rival.Sits (y : Rival) (w : UnitKey) (flow : FlowId) (scope : ScopeOccurrenceId) (source : Option FlowSource) : Prop where
  key : y.key = w
  own : y.own = ⟨scope, none, false⟩
  queued : ∀ {s}, y.Known s → s.queuedTokens[w]? = some (.flow flow scope source)
  unseeded : ∀ {s}, y.Known s → w ≠ .ofRoot .seed

theorem Idles.sits {y : Job} (idles : Idles w flow scope source y) : (rival ctx y).Sits w flow scope source :=
  ⟨idles.token.1, idles.own, fun known => by have := known.site.queued; rw [idles.token.1, idles.token.2] at this; exact this, fun known => idles.token.1 ▸ known.unseeded⟩

/-- One shot that waits, with who it hits. -/
structure Shot (ctx : Ctx) (v : UnitKey) (scope scope' : ScopeOccurrenceId) (receivers : List OpenItem) (firing : SignalFiring) (s t : State) (strike : Strike) : Prop where
  hear : Hearer ctx scope scope' strike.item firing strike.host strike.kind strike.o strike.bear strike.flows strike.type_ s
  brood : Brood ctx strike.key strike.item strike.fired strike.host strike.kind strike.o strike.bear strike.flows strike.type_ t
  place : ∃ i, strike.key = v.signalUnit i ∧ receivers[i]? = some strike.item

section shot
variable {receivers : List OpenItem} {firing : SignalFiring} {strike : Strike} (shot : Shot ctx v scope scope' receivers firing s t strike)
include shot

theorem Shot.post {b : Job} (inside : b ∈ strike.jobs) : Bred strike.key b.1 ∧ Post strike.host strike.bear b.2.own := by
  rcases Strike.mem_jobs inside with rfl | rfl | rfl
  · exact ⟨.inl rfl, .host⟩
  · exact ⟨.inr ⟨0, rfl⟩, by dsimp only; rw [shot.brood.heir.own.1]; exact .host⟩
  · exact ⟨.inr ⟨1, rfl⟩, .bear⟩

/-- What a firing withdraws lies in its host. -/
theorem Shot.within (formed : WellFormed ctx.program s) (formed' : WellFormed ctx.program t) (scopes : t.scopeMap = s.scopeMap) {p : Own} (lies : Post strike.host strike.bear p) {z : ScopeOccurrenceId} (region : p.region t z) : z ∈ s.owners.getD strike.host ∅ := by
  obtain ⟨id, acts, inside⟩ := region
  have bare := (shot.brood.facts formed').2.2.2.1
  cases lies <;> cases acts
  · exact (owners_same formed formed' scopes).mp inside
  · exact (bare _ inside).elim

/-- It lies apart from the token beside. -/
theorem Shot.token (formed : WellFormed ctx.program s) (whole : Whole ctx t) (scopes : t.scopeMap = s.scopeMap) (waits : ∀ i, t.transitions.contains (v.signalUnit i) = false ∧ t.queuedTokens[v.signalUnit i]? = none)
    {y : Rival} (idles : y.Sits w flow' scope' source') (knownY : y.Known t) (unrelated : Unrelated v w) {b : Job} (inside : b ∈ strike.jobs) : Sep t b.2.own y.own ∧ Unrelated b.1 y.key := by
  have ownY : y.own = ⟨scope', none, false⟩ := idles.own
  obtain ⟨i, key, _⟩ := shot.place
  obtain ⟨bred, post⟩ := shot.post inside
  refine ⟨?_, by rw [idles.key]; exact bred_token whole.mixed (waits i).1 (waits i).2 (idles.queued knownY) (idles.unseeded knownY) unrelated (key ▸ bred)⟩
  rw [ownY]
  exact ⟨fun _ _ no => (nomatch no), fun z region => ⟨shot.hear.away z (shot.within formed whole.mixed.placed.1 scopes post region), fun _ ⟨_, no, _⟩ => (nomatch no)⟩, fun _ ⟨_, no, _⟩ => (nomatch no)⟩

/-- And from the throw's completion. -/
theorem Shot.leaver (formed : WellFormed ctx.program s) (whole : Whole ctx t) (scopes : t.scopeMap = s.scopeMap) {o : Occurrence} (at_ : o.scope = scope) (fresh : s.occurrenceMap[o.id]? = none) (unowning : t.owners.getD o.id ∅ = ∅) {n : Nat} {next : Signal}
    (queued : t.queuedSignals[v.signalUnit n]? = some next) (unrun : t.transitions.contains (v.signalUnit n) = false) (beyond : receivers.length ≤ n) {b : Job} (inside : b ∈ strike.jobs) : K5bGeneral.Sep t (leaveOwn o) b.2.own ∧ Unrelated (v.signalUnit n) b.1 := by
  obtain ⟨i, key, place⟩ := shot.place
  obtain ⟨bred, post⟩ := shot.post inside
  have bare : ∀ z, ¬ (leaveOwn o).region t z := fun z ⟨_, acts, inside⟩ => by cases acts; rw [unowning] at inside; simp at inside
  refine ⟨⟨fun id one two => ?_, fun z region => (bare z region).elim, fun z region => ⟨by show ¬ Above o.scope z; rw [at_]; exact shot.hear.outside z (shot.within formed whole.mixed.placed.1 scopes post region), fun z' region' => (bare z' region').elim⟩⟩, ?_⟩
  · cases one
    generalize b.2.own = p at two post
    cases post <;> have two := Option.some.inj two
    · have := shot.hear.heir.record; rw [two, fresh] at this; cases this
    · have := shot.hear.heir.reserved; rw [two, fresh] at this; cases this
  · refine bred_unrelated whole.mixed (v := v.signalUnit n) (w := strike.key) queued shot.brood.known.site.queued unrun shot.brood.known.site.unrun (child_unseeded _) shot.brood.known.unseeded (fun same => ?_) (.inl rfl) bred
    have := (UnitKey.signalUnit_inj.mp (same.trans key)).2
    have := (List.getElem?_eq_some_iff.mp place).1; omega

/-- Two shots on separate hosts lie apart. -/
theorem Shot.across (whole : Whole ctx t) {strike' : Strike} (shot' : Shot ctx v scope scope' receivers firing s t strike') (other : strike.key ≠ strike'.key) (separate : K5bFired.Separate t strike.host strike'.host) {a b : Job} (inA : a ∈ strike.jobs) (inB : b ∈ strike'.jobs) : Apart t a b :=
  ⟨shot.brood.apart shot'.brood whole.mixed.placed.1 separate (shot.post inA).2 (shot'.post inB).2,
    bred_unrelated whole.mixed shot.brood.known.site.queued shot'.brood.known.site.queued shot.brood.known.site.unrun shot'.brood.known.site.unrun shot.brood.known.unseeded shot'.brood.known.unseeded other (shot.post inA).1 (shot'.post inB).1⟩
end shot

theorem separate_same (formed : WellFormed ctx.program s) (formed' : WellFormed ctx.program t) (scopes : t.scopeMap = s.scopeMap) {h h' : OccurrenceId} (separate : K5bFired.Separate s h h') : K5bFired.Separate t h h' :=
  have same := fun {h x} => owners_same formed formed' scopes (h := h) (x := x)
  ⟨separate.hosts, fun x inside => ⟨(separate.outside x (same.mp inside)).1, fun y other => (separate.outside x (same.mp inside)).2 y (same.mp other)⟩, fun y inside => ⟨(separate.outside' y (same.mp inside)).1, fun x other => (separate.outside' y (same.mp inside)).2 x (same.mp other)⟩⟩

/-- The batch's entries, in pairs. -/
theorem entries_pair {S : OpenItem → OpenItem → Prop} : ∀ {l : List OpenItem} (n : Nat), l.Pairwise S → ((l.zipIdx n).map fun (item, i) => (item, v.signalUnit i)).Pairwise fun p q => p.2 ≠ q.2 ∧ S p.1 q.1
  | [], _, _ => .nil
  | a :: l, n, pairs => by
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp pairs
    rw [List.zipIdx_cons, List.map_cons]
    refine .cons (fun q inside => ?_) (entries_pair (n + 1) rest)
    obtain ⟨⟨b, j⟩, there, rfl⟩ := List.mem_map.mp inside
    refine ⟨fun same => ?_, first b (List.fst_mem_of_mem_zipIdx there)⟩
    have := List.le_snd_of_mem_zipIdx there
    have := (UnitKey.signalUnit_inj.mp same).2
    simp only at *; omega

section hears
variable (wired : Wired ctx) (asked : Asked ctx.program) (whole : Whole ctx s) (known : CastKnown ctx v flow scope source e header payload record type_ s)
  {receivers : List OpenItem} {firing : SignalFiring} (cast : Cast_ v (thrower v flow e scope) receivers firing (passes (thrower v flow e scope) []) s t) (ran : castRun ctx v flow scope source s = .ok t)
include wired asked whole known cast ran

/-- The shots, listed in the order of the batch. -/
theorem shots_stand (audience : Audience ctx scope scope' receivers firing s) : ∃ strikes : List Strike, strikes.map (fun strike => (strike.item, strike.key)) = receivers.zipIdx.map (fun (item, i) => (item, v.signalUnit i)) ∧ ∀ strike ∈ strikes, Shot ctx v scope scope' receivers firing s t strike := by
  have at_ := known.start.toArriveStart
  have formed := at_.site.rest.formed
  have fresh : s.occurrenceMap[(thrower v flow e scope).id]? = none := at_.absent known.unseeded
  have rest := known.rested wired asked whole ran
  have waits := child_waits asked whole known cast ran
  have runless : t.slots.compensation.runMap = ∅ := by rw [cast.slots]; exact at_.runless
  refine listed_ fun x inside => ?_
  obtain ⟨⟨item, i⟩, there, rfl⟩ := List.mem_map.mp inside
  have place := List.mem_zipIdx_iff_getElem?.mp there
  obtain ⟨host, k, o, b, flows, type_, hear⟩ := audience.hears item (List.mem_of_getElem? place)
  exact ⟨⟨v.signalUnit i, item, .signal firing, host, k, o, b, flows, type_⟩, rfl, hear, ⟨cast.known fresh formed rest runless hear place (waits i).1 (waits i).2, cast.heir fresh formed rest hear.heir⟩, i, rfl, place⟩

end hears

/-- The shots of one throw, where they wait. -/
structure Volley (ctx : Ctx) (v : UnitKey) (scope scope' : ScopeOccurrenceId) (receivers : List OpenItem) (firing : SignalFiring) (s t : State) (strikes : List Strike) : Prop where
  keys : strikes.map (fun strike => (strike.item, strike.key)) = receivers.zipIdx.map (fun (item, i) => (item, v.signalUnit i))
  all : ∀ strike ∈ strikes, Shot ctx v scope scope' receivers firing s t strike
  separate : receivers.Pairwise fun a b => ∀ h h', a.attachedTo = some h → b.attachedTo = some h' → K5bFired.Separate s h h'
  formed : WellFormed ctx.program s
  whole : Whole ctx t
  scopes : t.scopeMap = s.scopeMap
  waits : ∀ i, t.transitions.contains (v.signalUnit i) = false ∧ t.queuedTokens[v.signalUnit i]? = none

section volley
variable {receivers : List OpenItem} {firing : SignalFiring} {strikes : List Strike} (volley : Volley ctx v scope scope' receivers firing s t strikes) {y : Rival}
include volley

omit volley in
theorem volley_split {b : Job} (inside : b ∈ strikes.flatMap Strike.jobs) : ∃ strike ∈ strikes, b ∈ strike.jobs := List.mem_flatMap.mp inside

omit volley in
theorem volley_bred {strike : Strike} (there : strike ∈ strikes) {b : Job} (inside : b ∈ strike.jobs) : b ∈ strikes.flatMap Strike.jobs := List.mem_flatMap.mpr ⟨_, there, inside⟩

theorem Volley.row : Row ctx t (strikes.flatMap Strike.jobs) := by
  have formedT := volley.whole.mixed.placed.1
  have pairs : strikes.Pairwise fun a b => a.key ≠ b.key ∧ ∀ h h', a.item.attachedTo = some h → b.item.attachedTo = some h' → K5bFired.Separate s h h' := by
    have := entries_pair (v := v) 0 volley.separate
    rw [← volley.keys, List.pairwise_map] at this
    exact this
  refine ⟨fun b inside => ?_, List.pairwise_flatMap.mpr ⟨fun strike there => ((volley.all strike there).brood.row formedT).apart, ?_⟩⟩
  · obtain ⟨strike, there, at_⟩ := volley_split inside
    exact (((volley.all strike there).brood.row formedT).status b at_).imp id fun ⟨a, one, child⟩ => ⟨a, volley_bred there one, child⟩
  · refine pairs.imp_of_mem fun {a b} inA inB ⟨other, separate⟩ x inX y inY => .inl ((volley.all a inA).across volley.whole (volley.all b inB) other (separate_same volley.formed formedT volley.scopes (separate _ _ (volley.all a inA).hear.hangs (volley.all b inB).hear.hangs)) inX inY)

theorem Volley.beside (idles : y.Sits w flow' scope' source') (knownY : y.Known t) (unrelated : Unrelated v w) {b : Job} (inside : b ∈ strikes.flatMap Strike.jobs) : Sep t b.2.own y.own ∧ Unrelated b.1 y.key := by
  obtain ⟨strike, there, at_⟩ := volley_split inside
  exact (volley.all strike there).token volley.formed volley.whole volley.scopes volley.waits idles knownY unrelated at_

theorem Volley.drawn {b : Job} (inside : b ∈ strikes.flatMap Strike.jobs) : Drawn ctx t (strikes.flatMap Strike.jobs) b := by
  obtain ⟨strike, there, at_⟩ := volley_split inside
  have brood := (volley.all strike there).brood
  rcases Strike.mem_jobs at_ with rfl | rfl | rfl
  · exact .fire brood.heir (volley_bred there (.tail _ (.head _))) (volley_bred there (.tail _ (.tail _ (.head _))))
  · rcases brood.heir.cancels with ⟨_, same, _⟩ | ⟨same, _⟩ <;> rw [same]
    · exact .cancel
    · exact .bare
  · exact .pass

/-- What is queued under the throw's keys is a shot, or its own completion. -/
theorem Volley.queued {leave : Signal} {i : Nat} {sig : Signal} (found : t.queuedSignals[v.signalUnit i]? = some sig) (at_ : (shots receivers firing leave)[i]? = some sig) :
    (∃ kind, (v.signalUnit i, kind) ∈ strikes.flatMap Strike.jobs ∧ kind.next = .signal sig) ∨ i = receivers.length ∧ sig = leave := by
  unfold shots at at_
  by_cases inside : i < receivers.length
  · obtain ⟨item, place⟩ : ∃ item, receivers[i]? = some item := ⟨_, List.getElem?_eq_getElem inside⟩
    have entry : (item, v.signalUnit i) ∈ strikes.map (fun strike => (strike.item, strike.key)) := volley.keys ▸ List.mem_map.mpr ⟨(item, i), List.mem_zipIdx_iff_getElem?.mpr place, rfl⟩
    obtain ⟨strike, there, same⟩ := List.mem_map.mp entry
    have key : strike.key = v.signalUnit i := congrArg Prod.snd same
    have queued := (volley.all strike there).brood.known.site.queued
    rw [key] at queued
    exact .inl ⟨_, key ▸ volley_bred there (.head _), congrArg _ (Option.some.inj (queued.symm.trans found))⟩
  · rw [List.getElem?_append_right (by simpa using inside)] at at_
    obtain ⟨less, last⟩ := List.getElem?_eq_some_iff.mp at_
    simp only [List.length_map, List.length_singleton] at less
    exact .inr ⟨by omega, by simpa using last.symm⟩

theorem Volley.leaver {o : Occurrence} (at_ : o.scope = scope) (fresh : s.occurrenceMap[o.id]? = none) (unowning : t.owners.getD o.id ∅ = ∅) {next : Signal} (queued : t.queuedSignals[v.signalUnit receivers.length]? = some next)
    {b : Job} (inside : b ∈ strikes.flatMap Strike.jobs) : K5bGeneral.Sep t (leaveOwn o) b.2.own ∧ Unrelated (v.signalUnit receivers.length) b.1 := by
  obtain ⟨strike, there, in_⟩ := volley_split inside
  exact (volley.all strike there).leaver volley.formed volley.whole volley.scopes at_ fresh unowning queued (volley.waits _).1 (Nat.le_refl _) in_
end volley

/-- **What the throw leaves is a stretch of known units.** -/
theorem cast_drains (wired : Wired ctx) (asked : Asked ctx.program) (whole : Whole ctx s) (known : CastKnown ctx v flow scope source e header payload record type_ s)
    {receivers : List OpenItem} {firing : SignalFiring} (cast : Cast_ v (thrower v flow e scope) receivers firing (passes (thrower v flow e scope) []) s t) (ran : castRun ctx v flow scope source s = .ok t)
    (silent : ∀ k : UnitKey, s.queuedSignals[k]? = none) (goes : Goes ctx (thrower v flow e scope) type_ []) (audience : Audience ctx scope scope' receivers firing s) {y : Rival} (idles : y.Sits w flow' scope' source') (knownY : y.Known t) (unrelated : Unrelated v w) : ∃ jobs l, Drain ctx y jobs l t ∧
      (∀ b ∈ jobs, K5bStrands.Below v b.1 ∧ ∃ item ∈ receivers, ∃ (host : OccurrenceId) (bear : Occurrence), item.attachedTo = some host ∧ bear.id = item.id.occurrence ∧ bear.id.scope = bear.scope ∧ Post host bear b.2.own) ∧
      ∀ r, l = some r → r.o = thrower v flow e scope ∧ K5bStrands.Below v r.key := by
  have at_ := known.start.toArriveStart
  have fresh : s.occurrenceMap[(thrower v flow e scope).id]? = none := at_.absent known.unseeded
  have stands := leaver_stands wired asked whole known cast ran goes
  obtain ⟨strikes, keys, all⟩ := shots_stand wired asked whole known cast ran audience
  have volley : Volley ctx v scope scope' receivers firing s t strikes := ⟨keys, all, audience.separate, at_.site.rest.formed, known.whole wired asked whole ran, cast.scopes, child_waits asked whole known cast ran⟩
  have deep : ∀ (v : UnitKey) (i : Nat), K5bStrands.Below v (v.signalUnit i) := fun _ _ => ⟨rfl, List.suffix_cons _ _⟩
  refine ⟨_, some (leaver v flow e scope type_ receivers.length), ⟨volley.row, fun b inside => volley.drawn inside, by rw [idles.own], fun b inside => volley.beside idles knownY unrelated inside, fun k sig found => ?_, fun r is => ?_, fun r is => ?_⟩, fun b inside => ?_, fun r is => ?_⟩
  · rcases cast.only k sig found with old | ⟨i, rfl, place⟩
    · rw [silent] at old; cases old
    · refine (volley.queued found place).imp_right fun ⟨last, same⟩ => ?_
      subst last; exact ⟨_, rfl, rfl, same⟩
  · cases is
    exact ⟨stands, fun b inside => volley.leaver (o := thrower v flow e scope) rfl fresh stands.at_.1.unowning stands.at_.1.site.queued inside⟩
  · cases is
    show Unrelated (v.signalUnit receivers.length) y.key
    rw [idles.key]
    exact bred_token volley.whole.mixed (volley.waits _).1 (volley.waits _).2 (idles.queued knownY) (idles.unseeded knownY) unrelated (.inl rfl)
  · obtain ⟨strike, there, in_⟩ := volley_split inside
    · have shot := volley.all strike there
      obtain ⟨bred, post⟩ := shot.post in_
      obtain ⟨i, key, listed⟩ := shot.place
      refine ⟨?_, strike.item, List.mem_of_getElem? listed, strike.host, strike.bear, shot.hear.hangs, shot.brood.heir.named, volley.whole.mixed.placed.1.owned.occurrenceKeys _ (mem_occurrenceList.mpr ⟨_, shot.brood.heir.reserved⟩), post⟩
      have top : K5bStrands.Below v strike.key := key ▸ deep v i
      rcases bred with same | ⟨j, same⟩
      · exact same ▸ top
      · exact same ▸ top.trans (deep _ j)
  · cases is; exact ⟨rfl, deep v _⟩

/-- A token whose element is run through, as the unit beside a stretch: an End Event without a trigger, inside a Sub-Process or not. -/
abbrev through_rival (ctx : Ctx) (w : UnitKey) (flow : FlowId) (scope : ScopeOccurrenceId) (source : Option FlowSource) (e : ElementId) : Rival where
  key := w
  own := ⟨scope, none, false⟩
  effect _ := K5bLeaves.choosingEffect ⟨scope, e⟩ {}
  foot s := K5bClosers.passFoot w scope s
  wide s := K5bClosers.passWide w scope s
  run := tokenUnit Registry.hooks ctx w (.flow flow scope source)
  Known := K5bClosers.TokenAt ctx w flow scope source
  Holds _ := K5bClosers.TokenAt ctx w flow scope source

theorem through_waits (wired : Wired ctx) (asked : Asked ctx.program) {leave : Leave} {flows : List FlowId} (through : K5bThroughs.Through ctx e type_ leave flows) (target : ctx.program.target? flow = some e) (unmarked : (ctx.program.element? e).any (·.jobBefore) = false)
    (quiet : ¬ K5bAccuracy.Terminates ctx e) (sends : ∀ u, K5bThroughs.Sends ctx leave (begunTask w flow e scope) u) (unseeded : w ≠ .ofRoot .seed) (unoffered : ∀ s' : State, s'.issuing = w → offerFiring ctx s' = false) : (through_rival ctx w flow scope source e).Waits_ ctx w flow scope source := by
  have near := fun {s} (whole : Whole ctx s) (start : K5bClosers.TokenAt ctx w flow scope source s) => K5bClosers.token_neighbour wired asked whole through target unmarked quiet sends unseeded unoffered start
  exact { lasting := ⟨near, fun whole known sep waits adds whole' same => ((near whole known).lasts _ _ sep waits adds whole' same).1⟩, key := rfl, run := rfl, queued := fun known => known.1.site.queued, rest := fun known => known.1.site.rest
          quiet := fun known ran => (K5bClosers.token_passes_ wired through target unmarked unseeded unoffered known.1 known.2 sends ran).signals.trans (Std.ExtTreeMap.ext_getElem? fun k => by
            rw [Std.ExtTreeMap.getElem?_erase]
            split
            · rename_i same; rw [← Std.LawfulEqCmp.eq_of_compare same]; exact known.2.symm
            · rfl) }

/-- **The square of a throw that interrupting boundaries hear**, asked where the two tokens wait. A throw End Event reaches its receivers while another
token waits: the throw, every firing, every cancellation of a host, every boundary's completion and the throw's own completion
on one side, the one token on the other. -/
theorem thrown_square (wired : Wired ctx) (asked : Asked ctx.program) {c : K5bTies.Config} (over : c.over = false) (round : c.round = []) (running : c.state.status = .running) (silent : ∀ k : UnitKey, c.state.queuedSignals[k]? = none) (whole : Whole ctx c.state)
    (known : CastKnown ctx v flow scope source e header payload record type_ c.state) (finish : payload.placement = .finish) (goes : Goes ctx (thrower v flow e scope) type_ [])
    {y : Rival} (waits : y.Waits_ ctx w flow' scope' source') (own : y.own = ⟨scope', none, false⟩) (knownY : y.Known c.state) (beside : Beside_ ctx v flow e scope type_ header payload record w y.own (y.effect c.state) c.state)
    (audience : ∀ receivers firing, Receives ctx header payload record (thrower v flow e scope) (arrived v flow e scope type_ c.state) receivers firing → Audience ctx scope scope' receivers firing c.state) :
    SquareAt (K5bTies.closure Registry.hooks ctx) Eq c (offers v flow scope source) (offers w flow' scope' source') ∧ SquareAt (K5bTies.closure Registry.hooks ctx) Eq c (offers w flow' scope' source') (offers v flow scope source) := by
  let J : State → Prop := fun s => y.Known s ∧ Whole ctx s → ∃ jobs l, Drain ctx y jobs l s
  refine cast_square wired asked (y := y) (J := J) ⟨over, round, running, silent, whole, known, waits, knownY, beside, ?_, fun t ran both => ?_⟩
  · have drains := drains wired asked y
    exact ⟨fun inside knownY whole => drains.aside (inside ⟨knownY, whole⟩) knownY whole, fun inside knownY whole head clear ran _ => drains.next (inside ⟨knownY, whole⟩) knownY whole head clear ran⟩
  · obtain ⟨item, rest, firing, u, picked, threw, rfl⟩ := cast_leaves wired known.plain known.typed known.target known.unmarked known.unseeded known.start ran
    have leave : leaving payload (thrower v flow e scope) = passes (thrower v flow e scope) [] := by unfold leaving Kernel.Feature.Propagation.throwLeave; rw [finish]
    have cast := cast_of (flow := flow) (scope := scope) (e := e) threw
    rw [leave] at cast
    obtain ⟨jobs, l, drain, _⟩ := cast_drains wired asked whole known cast ran silent goes (audience _ firing picked) ⟨waits.key, own, waits.queued, fun _ => waits.key ▸ (waits.lasting.near whole knownY).tells.unseeded⟩ both.1 beside.unrelated
    exact ⟨jobs, l, drain⟩

end K5bCasting

#print axioms K5bCasting.thrown_square
