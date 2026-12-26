module

public import Always
public import Swaps
public import Moves
public import Meeting
public import Closes
public import Paths
public import Mingling
public import Passers
public import Homing
import all Homing
import all Mingling
import all Passers
import all Neighbours
import all Mixing
import all EqualLeave
import all EqualEffect
import all Tended
import all Broods
import all Meeting
import all Paths
import all Closes
import all Queued
import all Lanes
import all Allots
import all Passages
import all Throughs
import all Crossing
import all Exits
import all Closers
import all Born
import all Lines
import all Kinds
import all Batch
import all Survive
import all Inner
import all Solo
import all Signalled
import all Tallied
import all Writes
import all Strangers
import all Siblings
import all Passes
import all Counts
import all Settles
import all Removes
import all Works
import all Cancels
import all Crosses
import all Fired
import all Stages
import all Unit
import all Leaves
import all Mixed
import all Lineage
import all EqualWrite
import all EqualNames
import all Kernel.State
import all Kernel.State.Items
import all Kernel.State.Wait
import all Kernel.State.Token
import all Kernel.State.Removal
import all Kernel.State.Busy
import all Kernel.State.Draft
import all Kernel.Hooks
import all Kernel.IL.Types
import all Kernel.Step
import all Kernel.Step.Begin
import all Kernel.Step.Stale
import all Kernel.Step.Outputs
import all Kernel.Step.Release
import all Kernel.Registry
import all Kernel.Feature.Flow
import all Kernel.Feature.Data
import all Kernel.Feature.Compensation
import all Kernel.Feature.Subscriptions
import all Kernel.Laws.Step
import all Kernel.Step.Finish
import all Kernel.State.Tree
import all Kernel.Feature.Scopes
import all Kernel.Laws.Hooks
import all Accounts
import all Fork
import all Alone
import all Twins
import all Ties
import all Exchange
import all Growing
import all Due
import all Heirs
import all Tells
import all Bared
import all Arrived
import all Begun
import all Strands
import all Kernel.State.ParkedOrder
import all Kernel.Laws.State
import all Kernel.Step.Order
import all Kernel.Step.Offer
import all Moves
import all Tying
import all Swaps
import all Always
import all Swaps
import all Homing
import all Arriving

/-!
# Spike (K5b, twelfth pilot): what the kinds of the earlier pilots do, said of themselves alone

Each theorem says of one kind what its unit does (`Moved`), from the general record and the claim of the unit's own thing. None speaks of another kind, and what a
unit leaves new is asked to be of the class, whichever that is.
-/

@[expose] public section

namespace K5bAlways

open Kernel Kernel.Step Kernel.Laws.Step Kernel.Proofs.Concurrency Kernel.Proofs.Concurrency.Equal
open Kernel.Laws.State hiding ordered HangsOn Fired
open Kernel.State (atOrBelow below)
open K5bGeneral K5bClosers
open K5bTallied (tally Less Bare Idles)
open K5bAccuracy (Wired)
open K5bTwins (Busies)
open K5bThroughs (queuing Passed)
open K5bLanes (Nested Halted Homed queuing_other queuing_back erased_other erased_back)

local instance waitsShifting : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t : State} {v w : UnitKey} {σ y : ScopeOccurrenceId} {entry : ScopeOccurrence} {o : Occurrence}
variable {Loose : ElementId → Prop} {Cls : State → Thing → Prop} {e : Enabled}

/-! ## What the record alone gives -/

/-- Nothing waits under a key that a unit not run yet will give out. -/
theorem Always.childless (always : Always ctx s) (unrun : s.transitions.contains v = false) (unseeded : v ≠ .ofRoot .seed) : (∀ i, s.queuedTokens[v.tokenUnit i]? = none) ∧ ∀ i, s.queuedSignals[v.signalUnit i]? = none := by
  have dead : ∀ {k : UnitKey}, K5bDue.Hung s k → ∀ step, k = v.push step → False := fun hung step same => (hung v step same).elim (fun ran => by rw [unrun] at ran; cases ran) unseeded
  refine ⟨fun i => ?_, fun i => ?_⟩
  · cases there : s.queuedTokens[v.tokenUnit i]? with
    | none => rfl
    | some _ => exact (dead (always.whole.mixed.rooted.tokens _ (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [there]; rfl))) _ rfl).elim
  · cases there : s.queuedSignals[v.signalUnit i]? with
    | none => rfl
    | some _ => exact (dead (always.whole.mixed.rooted.signals _ (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [there]; rfl))) _ rfl).elim

/-- **A key is one thing's.** -/
theorem Always.alone (always : Always ctx s) {a b : Thing} (there : There s a) (there' : There s b) (one : KeyOf v a) (two : KeyOf v b) : a = b := by
  have idle : ∀ {y : ScopeOccurrenceId}, UnitKey.idleUnit? y = some v → (∀ token, s.queuedTokens[v]? ≠ some token) ∧ ∀ signal, s.queuedSignals[v]? ≠ some signal := fun {y} unit =>
    ⟨fun token found => by obtain ⟨p, i, same⟩ := always.tokenKeys _ _ found; exact (K5bLanes.idleUnit_other (ctx := ctx) unit).2.1 p i same, fun signal found => (always.signalKeys _ _ found).2 y unit⟩
  have both : ∀ {token signal}, s.queuedTokens[v]? = some token → s.queuedSignals[v]? = some signal → False := fun found found' => by
    obtain ⟨p, i, same⟩ := always.tokenKeys _ _ found; exact (always.signalKeys _ _ found').1 p i same
  cases a with
  | arrival => exact one.elim
  | token key token =>
    cases one
    cases b with
    | arrival => exact two.elim
    | token key' token' => cases two; cases there.symm.trans there'; rfl
    | signal key' signal' => cases two; exact (both there there').elim
    | room y entry => exact ((idle two).1 _ there).elim
  | signal key signal =>
    cases one
    cases b with
    | arrival => exact two.elim
    | token key' token' => cases two; exact (both there' there).elim
    | signal key' signal' => cases two; cases there.symm.trans there'; rfl
    | room y entry => exact ((idle two).2 _ there).elim
  | room y entry =>
    cases b with
    | arrival => exact two.elim
    | token key' token' => cases two; exact ((idle one).1 _ there').elim
    | signal key' signal' => cases two; exact ((idle one).2 _ there').elim
    | room y' entry' =>
      have formed := always.rest.formed
      have stands : ∀ {z : ScopeOccurrenceId} {r}, s.scopeMap[z]? = some r → z ∈ scopeIds s := fun {z r} found => List.mem_map.mpr ⟨r, mem_scopeList.mpr ⟨_, found⟩, formed.distinct.scopesKeyed _ _ found⟩
      have same := K5bLanes.idleUnit_inj formed (stands there.1) (stands there'.1) one two
      subst same; cases there.1.symm.trans there'.1; rfl

/-- An idle scope occurrence is none where something counts. -/
theorem Idling.away (always : Always ctx s) (idle : Idling s entry) (busy : ∃ c, Busies s σ c) : entry.id ≠ σ := fun same => by
  obtain ⟨_, _, _, free⟩ := (K5bTwins.idle_iff always.rest.formed (drained always)).mp ⟨entry, idle.1, rfl⟩
  obtain ⟨c, busy⟩ := busy
  exact free c (same ▸ busy)

theorem Tidy.fewer (tidy : Tidy s y) (records : ∀ (id : OccurrenceId) r, t.occurrenceMap[id]? = some r → s.occurrenceMap[id]? = some r ∨ r.begun = true)
    (items : ∀ (key : ItemKey) item, t.openItems[key]? = some item → s.openItems[key]? = some item ∨ item.passive = false)
    (retained : ∀ (issue : Issue) record, t.slots.compensation.retained[issue]? = some record → s.slots.compensation.retained[issue]? = some record) : Tidy t y :=
  ⟨fun id r found at_ => (records id r found).elim (fun was => tidy.records id r was at_) fun h => h, fun key item found at_ => (items key item found).elim (fun was => tidy.items key item was at_) fun h => h,
    fun issue r found => tidy.retained issue r (retained issue r found)⟩

/-- A unit that is neither idle check nor accounts for an occurrence. -/
theorem quiet_others (always : Always ctx s) (waits : There s (thing e)) (key : Keyed v e) : ∀ th, There s th → th ≠ thing e → ¬ KeyOf v th ∧ ∀ id, on s th = some id → ¬ False :=
  fun _ there other => ⟨fun one => other (always.alone there waits one key), fun _ _ => id⟩

/-! ## An element run through in one unit -/

/-- **A token or a queued begin that runs its element through.** -/
theorem passed_moved (always : Always ctx s) (waits : There s (thing e)) (key : Keyed v e) (busy : ∀ y entry, thing e ≠ .room y entry) (unrun : s.transitions.contains v = false) (unseeded : v ≠ .ofRoot .seed)
    {flows : List FlowId} {source : Option FlowSource} (passed : Passed v (flows.map (Token.flow · σ source)) s t) (away : ∀ entry, Idling s entry → entry.id ≠ σ)
    (onward : ∀ (i : Nat) flow, flows[i]? = some flow → Cls t (.token (v.tokenUnit i) (.flow flow σ source))) : Moved Loose Cls (· = thing e) (fun _ => False) v σ s t := by
  have childless := always.childless unrun unseeded
  have others := quiet_others always waits key
  have back : ∀ (key : UnitKey) token, t.queuedTokens[key]? = some token → key ≠ v ∧ s.queuedTokens[key]? = some token ∨ ∃ flow i, flows[i]? = some flow ∧ token = .flow flow σ source ∧ key = v.tokenUnit i := fun key token found => by
    rw [passed.tokens] at found
    rcases K5bSolo.inserted_tokens _ found with was | ⟨i, inside, same⟩
    · exact .inl (erased_back was)
    · obtain ⟨flow, inside, made⟩ := Option.map_eq_some_iff.mp (List.getElem?_map ▸ List.mem_zipIdx_iff_getElem?.mp inside); exact .inr ⟨flow, i, inside, made.symm, same⟩
  have old : ∀ {th : Thing}, There s th → ¬ KeyOf v th → There s th ∧ ¬ th = thing e := fun there no => ⟨there, fun same => no (same ▸ key)⟩
  refine { ran := passed.ran, status := passed.durable.2, keeps := fun th there other => ?_, back := fun th there => ?_, away := fun entry idle _ => away entry idle, others := others, housed := fun _ y entry _ _ _ _ same => busy y entry same.symm,
           tokens := fun k token found => ?_, signals := fun k signal found => .inl (erased_back (passed.signals ▸ found)).2, held := fun id r found _ => passed.records ▸ found, records := fun id r found => .inl (passed.records ▸ found),
           scopes := fun z r found => .inl (passed.scopes ▸ found), items := fun k item found => .inl (passed.items ▸ found), parked := fun id r found => .inl (passed.slots ▸ found), waiting := fun id r found => .inl (passed.slots ▸ found),
           bodies := fun id run found => .inl ⟨run, passed.slots ▸ found⟩, marks := fun z => .inr ⟨by rw [passed.marks], fun entry same => busy z entry same.symm⟩,
           tidies := fun z tidy => .inl (tidy.fewer (fun id r found => .inl (passed.records ▸ found)) (fun k item found => .inl (passed.items ▸ found)) fun issue r found => passed.slots ▸ found) }
  · have no := (others th there other).1
    cases th with
    | token k token =>
      show t.queuedTokens[k]? = some token
      rw [passed.tokens, queuing_other fun i same => (by have := there; rw [same] at this; exact nomatch (childless.1 i).symm.trans this), erased_other no]; exact there
    | signal k signal => show t.queuedSignals[k]? = some signal; rw [passed.signals, erased_other no]; exact there
    | room y entry => exact ⟨passed.scopes ▸ there.1, there.2⟩
    | arrival id flow => show t.slots.parkedMap[id]? = some flow; rw [passed.slots]; exact there
  · cases th with
    | token k token =>
      rcases back k token there with ⟨other, was⟩ | ⟨flow, i, inside, rfl, rfl⟩
      · exact .inl (old (th := .token k token) was other)
      · exact .inr (onward i flow inside)
    | signal k signal => have := erased_back (m := s.queuedSignals) (passed.signals ▸ (show t.queuedSignals[k]? = some signal from there)); exact .inl (old (th := .signal k signal) this.2 this.1)
    | room y entry => exact .inl ⟨⟨passed.scopes ▸ there.1, there.2⟩, fun same => busy y entry same.symm⟩
    | arrival id flow => exact .inl ⟨(show s.slots.parkedMap[id]? = some flow from passed.slots ▸ there), fun same => by cases e <;> cases same⟩
  · exact (back k token found).imp And.right fun ⟨_, i, _, same, there⟩ => ⟨.at (by rw [same]; rfl), i, there⟩

/-! ## A User Task's begin, where a token waits -/

theorem halted_moved (always : Always ctx s) {token : Token} (waits : s.queuedTokens[v]? = some token) (at_ : token.busyScope = σ) {item : OpenItem} (halted : Halted v σ o item s t) (counts : item.passive = false) (free : item.attachedTo = none) :
    Moved Loose Cls (· = .token v token) (fun _ => False) v σ s t := by
  have others := quiet_others (e := .token v token) (v := v) always waits rfl
  have unsignalled : ∀ {signal}, s.queuedSignals[v]? ≠ some signal := fun found => by obtain ⟨p, i, same⟩ := always.tokenKeys _ _ waits; exact (always.signalKeys _ _ found).1 p i same
  have old : ∀ {th : Thing}, There s th → ¬ KeyOf v th → There s th ∧ ¬ th = .token v token := fun there no => ⟨there, fun same => no (same ▸ rfl)⟩
  have record : ∀ {id : OccurrenceId} {r}, t.occurrenceMap[id]? = some r → s.occurrenceMap[id]? = some r ∨ r = o := fun {id r} found => by
    rw [halted.records, Std.ExtTreeMap.getElem?_insert] at found
    split at found
    · cases found; exact .inr rfl
    · exact .inl found
  have opened : ∀ {k : ItemKey} {one}, t.openItems[k]? = some one → s.openItems[k]? = some one ∨ k = item.id ∧ one = item := fun {k one} found => by
    rw [halted.items, Std.ExtTreeMap.getElem?_insert] at found
    split at found
    · rename_i same; cases found; exact .inr ⟨(Std.LawfulEqCmp.eq_of_compare same).symm, rfl⟩
    · exact .inl found
  refine { ran := halted.ran, status := halted.status, keeps := fun th there other => ?_, back := fun th there => ?_, away := fun entry idle _ => idle.away always ⟨_, .token waits at_⟩, others := others, housed := fun _ y entry _ _ _ _ same => (nomatch same),
           tokens := fun k token found => .inl (erased_back (halted.tokens ▸ found)).2, signals := fun k signal found => .inl (halted.signals ▸ found), held := fun id r found _ => ?_, records := fun id r found => (record found).imp (fun h => h) fun same => .at (by rw [same]; exact halted.own.2.1),
           scopes := fun z r found => .inl (halted.scopes ▸ found), items := fun k one found => (opened found).imp (fun h => h) fun ⟨same, is_⟩ => ⟨.inr (by rw [same, halted.named]; exact halted.absent), is_ ▸ .at halted.within, fun h hangs => by rw [is_, free] at hangs; cases hangs⟩,
           parked := fun id r found => .inl (halted.slots ▸ found), waiting := fun id r found => .inl (halted.slots ▸ found), bodies := fun id run found => .inl ⟨run, halted.slots ▸ found⟩, marks := fun z => .inr ⟨by rw [halted.marks], fun entry same => nomatch same⟩,
           tidies := fun z tidy => .inl (tidy.fewer (fun id r found => (record found).imp (fun h => h) fun same => by rw [same]; exact halted.own.1) (fun k one found => (opened found).imp (fun h => h) fun same => by rw [same.2]; exact counts) fun issue r found => halted.slots ▸ found) }
  · have no := (others th there other).1
    cases th with
    | token k token => show t.queuedTokens[k]? = some token; rw [halted.tokens, erased_other no]; exact there
    | signal k signal => show t.queuedSignals[k]? = some signal; rw [halted.signals]; exact there
    | room y entry => exact ⟨halted.scopes ▸ there.1, there.2⟩
    | arrival id flow => show t.slots.parkedMap[id]? = some flow; rw [halted.slots]; exact there
  · cases th with
    | token k token => have := erased_back (m := s.queuedTokens) (halted.tokens ▸ (show t.queuedTokens[k]? = some token from there)); exact .inl (old (th := .token k token) this.2 this.1)
    | signal k signal => have was : s.queuedSignals[k]? = some signal := halted.signals ▸ there; exact .inl (old (th := .signal k signal) was fun same => unsignalled (same ▸ was))
    | room y entry => exact .inl ⟨⟨halted.scopes ▸ there.1, there.2⟩, fun same => nomatch same⟩
    | arrival id flow => exact .inl ⟨(show s.slots.parkedMap[id]? = some flow from halted.slots ▸ there), fun same => nomatch same⟩
  · rw [halted.records, Std.ExtTreeMap.getElem?_insert, ite_eq_right fun same => ?_]
    · exact found
    · have := halted.absent; rw [Std.LawfulEqCmp.eq_of_compare same, found] at this; cases this

/-! ## A Sub-Process entered -/

/-- **A token that enters a Sub-Process**: a room is new, and a begin that waits in it. -/
theorem nested_moved (always : Always ctx s) {token : Token} (waits : s.queuedTokens[v]? = some token) (at_ : token.busyScope = σ) {sub start : ElementId} (nested : Nested v σ sub start o entry s t) (status : t.status = s.status) (host : o.scope = σ) (parent : entry.parent = some σ)
    (begins : Cls t (.signal (v.signalUnit 0) (K5bInner.inward sub start v σ))) (room : Cls t (.room (σ.child sub (.fresh v 2)) entry)) (unrun : s.transitions.contains v = false) (unseeded : v ≠ .ofRoot .seed) :
    Moved Loose Cls (· = .token v token) (fun _ => False) v σ s t := by
  have others := quiet_others (e := .token v token) (v := v) always waits rfl
  have childless := always.childless unrun unseeded
  have unsignalled : ∀ {signal}, s.queuedSignals[v]? ≠ some signal := fun found => by obtain ⟨p, i, same⟩ := always.tokenKeys _ _ waits; exact (always.signalKeys _ _ found).1 p i same
  have record : ∀ {id : OccurrenceId} {r}, t.occurrenceMap[id]? = some r → s.occurrenceMap[id]? = some r ∨ r = o := fun {id r} found => by
    rw [nested.records, Std.ExtTreeMap.getElem?_insert] at found
    split at found
    · cases found; exact .inr rfl
    · exact .inl found
  have below : Works s σ (σ.child sub (.fresh v 2)) := .inl fun y stands above => (above_or_eq above (ScopeOccurrenceId.parent?_child ..)).resolve_right fun same => by
    subst same; rw [Std.ExtTreeMap.mem_iff_isSome_getElem?, nested.unentered] at stands; cases stands
  have lies : ∀ {z : ScopeOccurrenceId} {r}, t.scopeMap[z]? = some r → s.scopeMap[z]? = some r ∨ z = σ.child sub (.fresh v 2) ∧ r = entry := fun {z r} found => by
    rw [nested.scopes, Std.ExtTreeMap.getElem?_insert] at found
    split at found
    · rename_i same; cases found; exact .inr ⟨(Std.LawfulEqCmp.eq_of_compare same).symm, rfl⟩
    · exact .inl found
  have queued : ∀ {k : UnitKey} {signal}, t.queuedSignals[k]? = some signal → s.queuedSignals[k]? = some signal ∨ k = v.signalUnit 0 ∧ signal = K5bInner.inward sub start v σ := fun {k signal} found => by
    rw [nested.signals] at found
    exact (K5bLines.inserted.mp found).symm.imp And.right fun h => h
  refine { ran := nested.ran, status := status, keeps := fun th there other => ?_, back := fun th there => ?_, away := fun entry idle _ => idle.away always ⟨_, .token waits at_⟩, others := others, housed := fun _ y entry _ _ _ _ same => (nomatch same),
           tokens := fun k token found => .inl (erased_back (nested.tokens ▸ found)).2,
           signals := fun k signal found => (queued found).imp (fun h => h) fun ⟨at_, same⟩ => ⟨⟨0, at_⟩, (fun id named => by rw [same] at named; cases named), (fun y inside => by rw [same] at inside; cases inside; exact below)⟩,
           held := fun id r found _ => ?_, records := fun id r found => (record found).imp (fun h => h) fun same => .at (by rw [same]; exact host),
           scopes := fun z r found => (lies found).imp (fun h => h) fun ⟨here, same⟩ => by subst same; exact ⟨here ▸ below, fun h owns => .inr (by cases nested.owns.symm.trans owns; exact nested.unhosted)⟩,
           items := fun k one found => .inl (nested.items ▸ found), parked := fun id r found => .inl (nested.slots ▸ found), waiting := fun id r found => .inl (nested.slots ▸ found), bodies := fun id run found => .inl ⟨run, nested.slots ▸ found⟩, marks := fun z => .inr ⟨by rw [nested.marks], fun entry same => nomatch same⟩,
           tidies := fun z tidy => .inl (tidy.fewer (fun id r found => (record found).imp (fun h => h) fun same => by rw [same]; exact nested.host_.2.1) (fun k one found => .inl (nested.items ▸ found)) fun issue r found => nested.slots ▸ found) }
  · have no := (others th there other).1
    cases th with
    | token k token => show t.queuedTokens[k]? = some token; rw [nested.tokens, erased_other no]; exact there
    | signal k signal =>
      show t.queuedSignals[k]? = some signal
      rw [nested.signals, Std.ExtTreeMap.getElem?_insert, ite_eq_right fun same => ?_]
      · exact there
      · have := childless.2 0; rw [Std.LawfulEqCmp.eq_of_compare same] at this; exact nomatch this.symm.trans there
    | room y entry =>
      refine ⟨?_, there.2⟩
      rw [nested.scopes, Std.ExtTreeMap.getElem?_insert, ite_eq_right fun same => ?_]
      · exact there.1
      · have := nested.unentered; rw [Std.LawfulEqCmp.eq_of_compare same] at this; exact nomatch this.symm.trans there.1
    | arrival id flow => show t.slots.parkedMap[id]? = some flow; rw [nested.slots]; exact there
  · cases th with
    | token k token => have := erased_back (m := s.queuedTokens) (nested.tokens ▸ (show t.queuedTokens[k]? = some token from there)); exact .inl ⟨this.2, fun same => this.1 (by cases same; rfl)⟩
    | signal k signal =>
      rcases queued (show t.queuedSignals[k]? = some signal from there) with was | ⟨rfl, rfl⟩
      · exact .inl ⟨was, fun same => nomatch same⟩
      · exact .inr begins
    | room y entry =>
      rcases lies there.1 with was | ⟨rfl, rfl⟩
      · exact .inl ⟨⟨was, there.2⟩, fun same => nomatch same⟩
      · exact .inr room
    | arrival id flow => exact .inl ⟨(show s.slots.parkedMap[id]? = some flow from nested.slots ▸ there), fun same => nomatch same⟩
  · rw [nested.records, Std.ExtTreeMap.getElem?_insert, ite_eq_right fun same => ?_]
    · exact found
    · have := nested.unhosted; rw [Std.LawfulEqCmp.eq_of_compare same, found] at this; cases this

/-- What no table names was not issued. -/
theorem unissued {id : OccurrenceId} (untabled : Untabled v s) (own : Of v id.ordinal) : ¬ OccurrenceIssued s id := fun ⟨_, issued⟩ => by
  obtain ⟨index, same⟩ := own
  have := issued.2.2 v index same
  rw [untabled index] at this; cases this

/-- What an issued scope occurrence lies below was issued. -/
theorem issued_below {z : ScopeOccurrenceId} (old : ScopeIssued s z) (under : below y.segments z.segments = true) : ScopeIssued s y := by
  obtain ⟨H, history, inside⟩ := old
  obtain ⟨front, joined⟩ : y.segments <:+ z.segments := by
    unfold State.below at under; simp only [Bool.and_eq_true, beq_iff_eq] at under
    have := List.drop_suffix (z.segments.length - y.segments.length) z.segments
    rwa [under.2] at this
  have climb : ∀ (front : List ScopeSegment), H (.ofSegments (front ++ y.segments)) → H (.ofSegments y.segments) := by
    intro front
    induction front with
    | nil => exact fun held => held
    | cons segment front ih => exact fun held => ih (history.closed segment _ held)
  refine ⟨H, history, ?_⟩
  rw [← ScopeOccurrenceId.ofSegments_eta y]
  exact climb front (by rw [joined, ScopeOccurrenceId.ofSegments_eta]; exact inside)

/-- **The claim on the room it leaves**, all of it told by the unit itself and the record. -/
theorem nested_room (always : Always ctx s) (always' : Always ctx t) {sub start : ElementId} (nested : Nested v σ sub start o entry s t) (strict : ¬ Loose sub) (unrun : s.transitions.contains v = false) (unseeded : v ≠ .ofRoot .seed) (own : Of v o.id.ordinal) (host : o.scope = σ)
    (issued : ∀ (key : UnitKey) signal, s.queuedSignals[key]? = some signal → ∀ id, names signal = some id → OccurrenceIssued s id) : Room ctx Loose (σ.child sub (.fresh v 2)) entry (v.push (.idle 2)) o t := by
  have formed := always.rest.formed
  have run := always.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  have untabled : Untabled v s := untabled_of formed run.1 unrun unseeded
  have new := fun {id : OccurrenceId} (same : id = o.id) (old : OccurrenceIssued s id) => unissued untabled (same ▸ own) old
  have hostless : ∀ {r : Occurrence}, r ∈ occurrenceList s.occurrenceMap → r.id ≠ o.id := fun {r} inside same => by
    obtain ⟨k, found⟩ := mem_occurrenceList.mp inside
    have := formed.distinct.occurrencesKeyed _ _ found
    rw [← this, same, nested.unhosted] at found; cases found
  have settledBody : ∀ {id : OccurrenceId} {r}, s.slots.multiInstanceMap[id]? = some r → OccurrenceIssued s id := fun {id r} found =>
    (formed.settled.bodies (r.asRun id) (by rw [Laws.State.multiInstances_eq, mem_multiInstanceList]; simpa using found)).1
  have outside : σ.child sub (.fresh v 2) ∉ scopeIds s := fun inside => by
    obtain ⟨r, among, same⟩ := List.mem_map.mp inside
    obtain ⟨k, there⟩ := mem_scopeList.mp among
    rw [← formed.distinct.scopesKeyed _ _ there, same, nested.unentered] at there; cases there
  have strictly : σ ≠ σ.child sub (.fresh v 2) := fun same => by have := congrArg (·.segments.length) same; simp at this
  have unentered : ¬ ScopeIssued s (σ.child sub (.fresh v 2)) := fun issued => scope_untabled untabled issued ⟨2, rfl⟩
  refine ⟨by unfold UnitKey.idleUnit?; simp, ?_, nested.uncalled, nested.owns, nested.host_.1 ▸ nested.element, by rw [nested.records]; simp, nested.host_.2.1, nested.host_.2.2.1, nested.host_.2.2.2, nested.host_.1 ▸ strict, fun key item found => ?_, ?_, ?_, ?_, ?_, fun key signal found same => ?_, fun z r found owns => ?_, ⟨fun id r found at_ => ?_, fun key item found at_ => ?_, fun issue r found => ?_⟩⟩
  · rw [nested.ran _ fun same => by have := congrArg (·.path.length) same; simp [UnitKey.push] at this]
    cases done : s.transitions[v.push (.idle 2)]? with
    | none => rfl
    | some _ =>
      have hung := always.whole.mixed.rooted.ran _ (.inl (by rw [Std.ExtTreeMap.contains_eq_isSome_getElem?, done]; rfl))
      exact ((hung _ _ rfl).elim (fun ran => by rw [unrun] at ran; cases ran) unseeded).elim
  · rw [nested.items] at found
    have inside : item ∈ itemList s.openItems := mem_itemList.mpr ⟨_, found⟩
    refine ⟨fun same => ?_, fun hangs => ?_⟩
    · obtain ⟨one, among, is_, _⟩ := formed.owned.itemOccurrences item inside
      exact hostless among (is_.trans ((congrArg (·.occurrence) (formed.distinct.items _ _ found)).trans same))
    · obtain ⟨one, among, is_, _⟩ := formed.owned.attachments item inside _ hangs; exact hostless among is_
  · rw [nested.slots]
    cases found : s.slots.heldMap[o.id]? with
    | none => rfl
    | some r => exact (new rfl (formed.covered.held _ _ found).2.2).elim
  · rw [nested.slots]
    cases found : s.slots.multiInstanceMap[o.id]? with
    | none => rfl
    | some r => exact (new rfl (settledBody found)).elim
  · rw [nested.marks]
    exact (always.marks _).elim id fun ⟨r, there⟩ => nomatch nested.unentered.symm.trans there
  · rw [nested.slots]
    cases found : s.slots.parkedMap[o.id]? with
    | none => rfl
    | some r => exact (new rfl (formed.settled.parked ⟨o.id, r⟩ (mem_parkedList.mpr found)).1).elim
  · rw [nested.signals] at found
    rcases K5bLines.inserted.mp found with ⟨_, rfl⟩ | ⟨_, was⟩
    · cases same
    · exact new rfl (issued key signal was _ same)
  · rw [nested.scopes, Std.ExtTreeMap.getElem?_insert] at found
    split at found
    · rename_i same; exact (Std.LawfulEqCmp.eq_of_compare same).symm
    · obtain ⟨one, among, is_, _⟩ := formed.owned.scopeOwners r (mem_scopeList.mpr ⟨_, found⟩) _ owns; exact (hostless among is_).elim
  · rw [nested.records, Std.ExtTreeMap.getElem?_insert] at found
    split at found
    · cases found; exact nested.host_.2.1
    · exact (outside (at_ ▸ formed.owned.occurrenceScopes _ (mem_occurrenceList.mpr ⟨_, found⟩))).elim
  · rw [nested.items] at found
    exact (outside (at_ ▸ formed.owned.itemScopes _ (mem_itemList.mpr ⟨_, found⟩))).elim
  · rw [nested.slots] at found
    have old := (formed.covered.records.retained _ _ found).2.1
    exact ⟨fun same => unentered (same ▸ old), fun under => unentered (issued_below old under)⟩

/-! ## A Sub-Process completed -/

/-- What the completion leaves of parked arrivals: those that stood. -/
theorem closer_parks (wired : Wired ctx) {header : Header} {payload : ScopePayload} {type_ : String} {writes : List (String × Value)} {flows : List FlowId} (model : Model ctx o header payload type_ writes flows) (closes : Closes ctx v y entry o s) (ran : tally ctx v y entry s = .ok t) (id : OccurrenceId) :
    t.slots.parkedMap[id]? = s.slots.parkedMap[id]? := by
  obtain ⟨_, _, kept⟩ := (closer_held wired model closes).located s ⟨closes, rfl⟩ (fun c _ => .refl c s) t () (lift_ok.mpr ran)
  refine ((kept (.parked id)).2 ?_).1
  rintro (mine | written)
  · cases mine with
    | brim brim => cases brim with | rim rim => cases rim
    | inner kept => cases kept
  · cases written

theorem homed_moved (always : Always ctx s) (room : Room ctx Loose entry.id entry v o s) (idle : Idling s entry) {flows : List FlowId} {source : Option FlowSource} (homed : Homed v entry.id o (flows.map (Token.flow · o.scope source)) s t)
    (parks : ∀ id : OccurrenceId, t.slots.parkedMap[id]? = s.slots.parkedMap[id]?) (onward : ∀ (i : Nat) flow, flows[i]? = some flow → Cls t (.token (v.tokenUnit i) (.flow flow o.scope source))) :
    Moved Loose Cls (· = .room entry.id entry) (· = o.id) v o.scope s t := by
  have found := entry_at always idle.1
  have rootless : entry.id ≠ State.root := (K5bLanes.idle_free always.rest.formed ⟨_, idle.1, rfl⟩).2.1
  have here : There s (.room entry.id entry) := ⟨found, rootless⟩
  obtain ⟨unseeded, untoken, unsignal, _⟩ := K5bLanes.idleUnit_other (ctx := ctx) room.unit
  have childless := always.childless (v := v) (by rw [Std.ExtTreeMap.contains_eq_isSome_getElem?, room.unrun]; rfl) unseeded
  obtain ⟨r, less, _, _, _, slots, _⟩ := homed.left.less
  have back : ∀ (key : UnitKey) token, t.queuedTokens[key]? = some token → s.queuedTokens[key]? = some token ∨ ∃ flow i, flows[i]? = some flow ∧ token = .flow flow o.scope source ∧ key = v.tokenUnit i := fun key token found => by
    by_cases new : ∃ i, key = v.tokenUnit i
    · obtain ⟨i, rfl⟩ := new
      rw [homed.born i (childless.1 i), List.getElem?_map] at found
      obtain ⟨flow, taken, made⟩ := Option.map_eq_some_iff.mp found
      exact .inr ⟨flow, i, taken, made.symm, rfl⟩
    · exact .inl ((homed.queue key fun i same => new ⟨i, same⟩).symm.trans found)
  have unowned : ∀ {id : OccurrenceId} {flow}, s.slots.parkedMap[id]? = some flow → id ≠ o.id := fun at_ same => by rw [same, room.unparked] at at_; cases at_
  refine { ran := homed.ran, status := homed.status, keeps := fun th there other => ?_, back := fun th there => ?_, away := fun entry' idle' _ => idle'.away always ⟨_, .record room.record room.begun rfl⟩, others := fun th there other => ⟨fun one => other (always.alone there here one room.unit), fun id rests mine => ?_⟩,
           housed := fun th y entry' there _ inside _ same => ?_, tokens := fun k token found => (back k token found).imp (fun h => h) fun ⟨_, i, _, same, key⟩ => ⟨.at (by rw [same]; rfl), i, key⟩, signals := fun k signal found => .inl (homed.signals ▸ found),
           held := fun id r found other => (homed.records id other).trans found, records := fun id r found => .inl (homed.recorded found).2, scopes := fun z r found => .inl (homed.stood found).2, items := fun k one found => .inl (by rw [← homed.items]; exact found),
           parked := fun id r found => .inl ((parks id).symm.trans found), waiting := fun id r found => .inl (less.held id r (slots ▸ found)), bodies := fun id run found => .inl ((less.bodies id run (slots ▸ found)).imp fun _ both => both.1), marks := fun z => (homed.marks z).elim .inl fun same => if at_ : z = entry.id then .inl (by subst at_; exact same.trans room.unmarked) else .inr ⟨same, fun r is_ => at_ (by cases is_; rfl)⟩,
           tidies := fun z tidy => .inl (tidy.fewer (fun id r found => .inl (homed.recorded found).2) (fun k one found => .inl (by rw [← homed.items]; exact found)) fun issue r found => less.retained issue r (slots ▸ found)) }
  · cases th with
    | token k token => exact (homed.queue k fun i same => by have := there; rw [same] at this; exact nomatch (childless.1 i).symm.trans this).trans there
    | signal k signal => show t.queuedSignals[k]? = some signal; rw [homed.signals]; exact there
    | room z r => exact ⟨(homed.scopes z fun same => other (by subst same; cases found.symm.trans there.1; rfl)).trans there.1, there.2⟩
    | arrival id flow => exact (parks id).trans there
  · cases th with
    | token k token =>
      rcases back k token there with was | ⟨flow, i, inside, rfl, rfl⟩
      · exact .inl ⟨was, fun same => nomatch same⟩
      · exact .inr (onward i flow inside)
    | signal k signal => exact .inl ⟨(show s.queuedSignals[k]? = some signal from homed.signals ▸ there), fun same => nomatch same⟩
    | room z r => exact .inl ⟨⟨(homed.stood there.1).2, there.2⟩, fun same => (homed.stood there.1).1 (by cases same; rfl)⟩
    | arrival id flow => exact .inl ⟨(parks id).symm.trans there, fun same => nomatch same⟩
  · subst mine
    cases th with
    | token => cases rests
    | signal k signal => exact room.unnamed k signal there rests
    | room z r => exact other (by obtain rfl := room.alone z r there.1 rests; cases found.symm.trans there.1; rfl)
    | arrival id flow => cases rests; exact unowned there rfl
  · obtain rfl : y = entry.id := by cases same; rfl
    cases th with
    | token k token => exact idle.away always ⟨_, .token there (Option.some.inj inside)⟩ rfl
    | signal k signal => exact idle.2 k signal there inside
    | room => cases inside
    | arrival id flow => exact idle.away always ⟨_, .parked there (Option.some.inj inside)⟩ rfl

end K5bAlways

#print axioms K5bAlways.nested_moved
#print axioms K5bAlways.nested_room
#print axioms K5bAlways.homed_moved
#print axioms K5bAlways.closer_parks
#print axioms K5bAlways.Always.alone
#print axioms K5bAlways.passed_moved
#print axioms K5bAlways.halted_moved
