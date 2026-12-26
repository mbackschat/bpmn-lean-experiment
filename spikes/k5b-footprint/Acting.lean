module

public import Stilled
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
import all Shifting
import all Queued
import all Mingling
import all Mixing
import all Exchange
import all Ties
import all Due
import all Paths
import all Closes
import all Squares

/-!
# Spike (K5b, twelfth pilot): exchange and agreement, for any class of kinds

A kind owes one thing: what each of its waiting units does (`Acts`). From that alone any two waiting units change places, whoever they are. The closure is compared
in a freer system, `freely`, where whatever waits may run, a signal only as the head of its batch: there each square is of two units, however many signals a unit
queues and however many batches stand beside each other. The kernel's schedules are runs of it.
-/

@[expose] public section

namespace K5bAlways

open Kernel Kernel.Step Kernel.Laws.Step Kernel.Proofs.Concurrency Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge
open Kernel.Laws.State hiding ordered HangsOn Fired
open Kernel.Proofs.Concurrency.Metered Kernel.Proofs.Concurrency.Schedules
open Kernel.State (atOrBelow below)
open K5bGeneral K5bClosers K5bDue K5bTies K5bExchange K5bUnit
open K5bTallied (tally)
open K5bAccuracy (Wired)
open K5bTwins (Busies)

local instance waitsActing : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t : State} {v w : UnitKey} {Loose : ElementId → Prop} {Cls : State → Thing → Prop} {e e' : Enabled}

/-- **What a kind owes of a unit that waits**: it is a neighbour that writes no variable, or the completion of a Sub-Process, and what it does to what waits. A
neighbour may end scope occurrences, its region: nothing else that waits is there or rests on what it goes on with. -/
inductive Acts (ctx : Ctx) (Loose : ElementId → Prop) (Cls : State → Thing → Prop) (v : UnitKey) (e : Enabled) (s : State) : Prop where
  | unit {own : K5bGeneral.Own} {effect : Effect} {F W : Foot} {run : State → Outcome} {Holds : State → Prop} {spent : Thing → Prop} {mine : OccurrenceId → Prop} (beside : Neighbour ctx v own effect F W run Holds s) (runs : ∀ u y, ranUnit Registry.hooks ctx e u = some y ↔ run u = .ok y)
      (seat : sits (thing e) = some own.home) (stands : own.home ∈ scopeIds s) (takes : spent (thing e) ∧ ∀ key signal, spent (.signal key signal) → .signal key signal = thing e) (leaves : ∀ e', Waits s e' → thing e' ≠ thing e → ¬ spent (thing e')) (acts : (∀ id, own.acts = some id → mine id) ∧ ∀ id o, s.occurrenceMap[id]? = some o → Within own s id.scope → mine id)
      (clear : ∀ x, own.region s x → ∀ e', Waits s e' → thing e' ≠ thing e → (∀ z, sits (thing e') = some z → z ∈ scopeIds s → ¬ Above z x) ∧ ∀ entry, e' = .idle entry → ¬ Above entry.id x)
      (rests : (∀ id, own.acts = some id → on s (thing e) = some id) ∨ ∀ id, own.acts = some id → Onto s (thing e) id ∧ ∀ e', Waits s e' → thing e' ≠ thing e → ¬ Onto s (thing e') id) (unread : ∀ o writes, (∀ x, own.region s x → ¬ Above o.scope x) → Apart' (closerEffect o writes) effect)
      (owed : ∀ id, mine id → Onto s (thing e) id ∨ (∃ (key : ItemKey) (item : OpenItem) (h : OccurrenceId), s.openItems[key]? = some item ∧ Onto s (thing e) h ∧ item.attachedTo = some h ∧ key.occurrence = id) ∨ (∃ y entry, spent (.room y entry) ∧ There s (.room y entry) ∧ Above id.scope y) ∨ Free s spent id)
      (owns : WellFormed ctx.program s → ∀ h x r, Onto s (thing e) h → There s (.room x r) → r.occurrence = some h → spent (.room x r))
      (rooms : ∀ y entry, spent (.room y entry) → There s (.room y entry) → (∀ o, entry.occurrence = some o → mine o) ∧ ((∀ x, Shut s x → Above x y → ∃ idle, Idling s idle ∧ idle.id = x ∧ spent (.room x idle)) ∨ ∃ z r h, Onto s (thing e) h ∧ There s (.room z r) ∧ spent (.room z r) ∧ r.occurrence = some h ∧ Above y z) ∧ ∀ th, There s th → ¬ spent th → ∀ z, lies th = some z → z ∈ s.scopeMap → ¬ Above z y)
      (moved : ∀ t, ranUnit Registry.hooks ctx e s = some t → Moved Loose Cls spent mine v own.home s t)
  | writes {entry : ScopeOccurrence} {o : Occurrence} {header : Header} {payload : ScopePayload} {type_ : String} {writes : List (String × Value)} {flows : List FlowId} (is_ : e = .idle entry) (room : Room ctx Loose entry.id entry v o s)
      (model : Model ctx o header payload type_ writes flows) (moved : ∀ t, ranUnit Registry.hooks ctx e s = some t → Moved Loose Cls (· = thing e) (· = o.id) v o.scope s t)

/-- **A neighbour that ends no scope occurrence**, and goes on with nothing but what its thing rests on. -/
theorem Acts.quiet {own : K5bGeneral.Own} {effect : Effect} {F W : Foot} {run : State → Outcome} {Holds : State → Prop} (beside : Neighbour ctx v own effect F W run Holds s) (runs : ∀ u y, ranUnit Registry.hooks ctx e u = some y ↔ run u = .ok y)
    (seat : sits (thing e) = some own.home) (stands : own.home ∈ scopeIds s) (bare : ∀ x, ¬ own.region s x) (rests : ∀ id, own.acts = some id → on s (thing e) = some id) (unread : ∀ o writes, Apart' (closerEffect o writes) effect)
    (moved : ∀ t, ranUnit Registry.hooks ctx e s = some t → Moved Loose Cls (· = thing e) (fun id => own.acts = some id) v own.home s t)
    (full : ∀ h, Onto s (thing e) h → own.acts = some h := by rintro h (no | ⟨_, _, _, _, no, _⟩) <;> first | exact no | cases no) : Acts ctx Loose Cls v e s :=
  have roomless : ∀ {y entry}, ¬ Thing.room y entry = thing e := fun same => by rw [← same] at seat; cases seat
  .unit (spent := (· = thing e)) (mine := fun id => own.acts = some id) beside runs seat stands ⟨rfl, fun _ _ same => same⟩ (fun _ _ other => other) ⟨fun _ same => same, fun _ _ _ ⟨x, inside, _⟩ => (bare x inside).elim⟩ (fun x inside => (bare x inside).elim) (.inl rests) (fun o writes _ => unread o writes) (fun id same => .inl (.inl (rests id same))) (fun formed h x r onto there owned => (bare x ⟨h, full h onto, (formed.owners.members _ _).mpr (by unfold ownerIn; rw [there.1]; exact owned)⟩).elim) (fun _ _ same => (roomless same).elim) moved

/-- What a class of kinds is: claims that last, and a unit known of each. -/
structure Class (ctx : Ctx) (Loose : ElementId → Prop) (Cls : State → Thing → Prop) : Prop where
  keeps : Keeps ctx Loose Cls
  acts : ∀ {s : State} {e : Enabled} {v : UnitKey}, Good ctx Cls s → Waits s e → Keyed v e → s.transitions.contains v = false → v ≠ .ofRoot .seed → Acts ctx Loose Cls v e s
  /-- Two completions that wait write apart. -/
  fair : ∀ {s : State} {entry entry' : ScopeOccurrence} {v w : UnitKey} {o o' : Occurrence} {header header' : Header} {payload payload' : ScopePayload} {type_ type' : String} {writes writes' : List (String × Value)} {flows flows' : List FlowId}, Good ctx Cls s →
    Idling s entry → Idling s entry' → entry ≠ entry' → Room ctx Loose entry.id entry v o s → Room ctx Loose entry'.id entry' w o' s → Model ctx o header payload type_ writes flows → Model ctx o' header' payload' type' writes' flows' →
    Apart' (closerEffect o writes) (closerEffect o' writes')

theorem thing_inj {a b : Enabled} (one : ∀ k signal batch, a = .signal k signal batch → batch = batchOf k) (two : ∀ k signal batch, b = .signal k signal batch → batch = batchOf k) (same : thing a = thing b) : a = b := by
  cases a <;> cases b <;> simp only [thing, Thing.token.injEq, Thing.signal.injEq, Thing.room.injEq, reduceCtorEq] at same
  · obtain ⟨rfl, rfl⟩ := same; rw [one _ _ _ rfl, two _ _ _ rfl]
  · obtain ⟨rfl, rfl⟩ := same; rfl
  · obtain ⟨_, rfl⟩ := same; rfl

theorem Waits.there (always : Always ctx s) (waits : Waits s e) : There s (thing e) := by
  cases e with
  | token => exact waits
  | signal => exact waits.1
  | idle entry => exact ⟨entry_at always waits.1, (K5bLanes.idle_free always.rest.formed ⟨_, waits.1, rfl⟩).2.1⟩

theorem Waits.other (waits : Waits s e) (waits' : Waits s e') (other : e ≠ e') : thing e' ≠ thing e := fun same => other (thing_inj (fun _ _ _ is_ => by subst is_; exact waits.2) (fun _ _ _ is_ => by subst is_; exact waits'.2) same.symm)

theorem Waits.keyed (cls : Good ctx Cls s) (rooms : ∀ entry, Idling s entry → ∃ v, UnitKey.idleUnit? entry.id = some v) (waits : Waits s e) : ∃ v, Keyed v e := by
  cases e with
  | token key _ => exact ⟨key, rfl⟩
  | signal key _ _ => exact ⟨key, rfl⟩
  | idle entry => exact rooms entry waits

/-- What runs had not run before. -/
theorem ran_fresh (key : Keyed v e) (waits : Waits s e) (unrun : ∀ entry, e = .idle entry → s.transitions[v]? = none) (ran : ranUnit Registry.hooks ctx e s = some t) : s.transitions.contains v = false ∧ v ≠ .ofRoot .seed := by
  cases e with
  | token _ token => cases key; exact K5bLanes.token_unran (K5bLanes.token_run.mp ran)
  | signal _ signal batch => cases key; obtain ⟨_, step, _⟩ := K5bSignalled.act_steps waits.1 (K5bLanes.signal_run.mp ran); exact Laws.Step.fireStep_fresh step
  | idle entry => exact ⟨by rw [Std.ExtTreeMap.contains_eq_isSome_getElem?, unrun entry rfl]; rfl, (K5bLanes.idleUnit_other (ctx := ctx) key).1⟩

/-- Nothing else that waits or stands is in an idle scope occurrence. -/
theorem Idling.outside (always : Always ctx s) {entry : ScopeOccurrence} (idle : Idling s entry) {th : Thing} (there : There s th) (other : ¬ th = .room entry.id entry) {z : ScopeOccurrenceId} (at_ : lies th = some z) (stands : z ∈ s.scopeMap) : ¬ Above z entry.id := fun above => by
  have formed := always.rest.formed
  have inside := atOrBelow_suffix.mpr above
  simp only [atOrBelow, Bool.or_eq_true, beq_iff_eq] at inside
  rcases inside with same | under
  · subst same
    cases th with
    | token k token => exact idle.away always ⟨_, .token there (Option.some.inj at_)⟩ rfl
    | signal k signal => exact idle.2 k signal there at_
    | room y r => cases at_; obtain rfl := Option.some.inj (there.1.symm.trans (entry_at always idle.1)); exact other rfl
    | arrival id flow => exact idle.away always ⟨_, .parked there (Option.some.inj at_)⟩ rfl
  · obtain ⟨_, _, free⟩ := K5bLanes.idle_free formed ⟨entry, idle.1, rfl⟩
    exact K5bLanes.idle_leaf formed free (Option.some_get (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp stands)).symm under

/-- A completion's step, and where it is. -/
theorem closer_stepped (good : Good ctx Cls s) {entry : ScopeOccurrence} (idle : Idling s entry) (waits : Waits s (.idle entry)) {o : Occurrence} (room : Room ctx Loose entry.id entry v o s) (items : ∀ key : ItemKey, t.openItems[key]? = s.openItems[key]?)
    (moved : Moved Loose Cls (· = thing (.idle entry)) (· = o.id) v o.scope s t) : Stepped Loose Cls (· = thing (.idle entry)) (· = o.id) v o.scope s t where
  toMoved := moved
  seat := by
    have scope : o.id.scope = o.scope := good.always.rest.formed.owned.occurrenceKeys _ (mem_occurrenceList.mpr ⟨_, room.record⟩)
    exact ⟨_, waits.there good.always, rfl, .inr ⟨_, _, rfl, scope ▸ owned_parent good.always.rest.formed (entry_at good.always idle.1) room.owner⟩⟩
  stands := by
    obtain ⟨_, found⟩ := parent_there good.always.rest.formed (entry_at good.always idle.1) ((owned_parent good.always.rest.formed (entry_at good.always idle.1) room.owner).trans (by rw [good.always.rest.formed.owned.occurrenceKeys _ (mem_occurrenceList.mpr ⟨_, room.record⟩)]))
    exact Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl)
  wholly _ _ _ _ _ same := nomatch same
  owed id same := .inl ⟨_, waits.there good.always, rfl, .inl (.inl (same ▸ room.owner))⟩
  rooms y one same _ := by
    obtain ⟨rfl, rfl⟩ := Thing.room.inj same
    exact ⟨fun x owns => Option.some.inj (owns.symm.trans room.owner), .inl (.inl idle)⟩
  kept key item found _ _ := (items key).trans found
  outside th at_ other z sat stands y one same _ := by
    obtain ⟨rfl, rfl⟩ := Thing.room.inj same
    exact idle.outside good.always at_ other sat stands

/-- What a neighbour that does not account for an item leaves of it. -/
theorem neighbour_kept (always : Always ctx s) {own : K5bGeneral.Own} {effect : Effect} {F W : Foot} {run : State → Outcome} {Holds : State → Prop} {mine : OccurrenceId → Prop} (beside : Neighbour ctx v own effect F W run Holds s) (made : run s = .ok t)
    (acts : (∀ id, own.acts = some id → mine id) ∧ ∀ id o, s.occurrenceMap[id]? = some o → Within own s id.scope → mine id) (key : ItemKey) (item : OpenItem) (found : s.openItems[key]? = some item) (free : ¬ mine key.occurrence)
    (unhung : ∀ (key' : ItemKey) item' h, s.openItems[key']? = some item' → item'.attachedTo = some h → mine h → key'.occurrence ≠ key.occurrence) : t.openItems[key]? = some item := by
  have formed := always.rest.formed
  have run := always.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  have named := formed.distinct.items _ _ found
  refine Eq.trans (beside.still made (c := .item key) fun written => ?_) found
  rcases beside.tells.item formed (untabled_of formed run.1 beside.tells.unrun beside.tells.unseeded) (beside.writes _ written) found with here | within | ⟨key', item', h, found', here, hangs, same⟩
  · exact free (acts.1 _ here)
  · obtain ⟨o, record⟩ := waits_at formed (by rw [named]; exact found)
    exact free (acts.2 _ o (named ▸ record) within)
  · exact unhung key' item' h found' hangs (acts.1 _ here) same

/-- **A unit leaves the class**, and every other one still waits. -/
theorem Acts.leaves (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (keeps : Keeps ctx Loose Cls) (good : Good ctx Cls s) (waits : Waits s e) (acts : Acts ctx Loose Cls v e s) (ran : ranUnit Registry.hooks ctx e s = some t) :
    Good ctx Cls t ∧ ∃ (spent : Thing → Prop) (mine : OccurrenceId → Prop) (σ : ScopeOccurrenceId), (∀ e', Waits s e' → thing e' ≠ thing e → ¬ spent (thing e')) ∧ σ ∈ s.scopeMap ∧ Moved Loose Cls spent mine v σ s t := by
  have there := waits.there good.always
  cases acts with
  | unit beside runs seat stands takes_ leaves acts _ _ _ owed owns rooms moved =>
    have made := (runs s t).mp ran
    obtain ⟨takes, only⟩ := takes_
    refine ⟨good.moved keeps (beside.whole t made) (beside.rested made) { moved t ran with
      seat := ⟨_, there, takes, .inl seat⟩, stands := scopeMap_of_ids good.always.rest.formed.distinct stands, wholly := fun k signal h x r taken _ onto stands owned => owns good.always.rest.formed h x r (only k signal taken ▸ onto) stands owned, owed := fun id same => ?_, rooms := fun y entry one two => ?_, outside := fun th at_ other z sat stands y entry one two => (rooms y entry one two).2.2 th at_ other z sat stands
      kept := neighbour_kept good.always beside made acts }, _, _, _, leaves, scopeMap_of_ids good.always.rest.formed.distinct stands, moved t ran⟩
    rcases owed id same with here | hung | ⟨y, entry, one, two, inside⟩ | free
    · exact .inl ⟨_, there, takes, .inl here⟩
    · exact .inl ⟨_, there, takes, .inr (.inl hung)⟩
    · exact .inl ⟨_, two, one, .inr (.inr ⟨y, entry, rfl, inside⟩)⟩
    · exact .inr free
    · obtain ⟨owner, clear | ⟨z, r, h, onto, stands, taken, owns, above⟩, _⟩ := rooms y entry one two
      · exact ⟨owner, .inl (.inr clear)⟩
      · exact ⟨owner, .inr ⟨thing e, z, r, h, there, takes, fun (y' : ScopeOccurrenceId) (entry' : ScopeOccurrence) (same : thing e = .room y' entry') => (by rw [same] at seat; cases seat), onto, stands, taken, owns, above⟩⟩
  | @writes entry o _ _ _ _ _ is_ room model moved =>
    subst is_
    have pends := room.pends good.always asked waits.1
    have bare : s.queuedTokens[v]? = none := by
      cases found : s.queuedTokens[v]? with
      | none => rfl
      | some token => obtain ⟨p, i, same⟩ := good.always.tokenKeys _ _ found; exact ((K5bLanes.idleUnit_other (ctx := ctx) room.unit).2.1 p i same).elim
    have made := (K5bLanes.idle_run room.unit).mp ran
    have left := closer_left wired model pends.closes made
    have whole := closer_whole wired asked good.always.whole pends bare left.bound made
    have scope : o.id.scope = o.scope := good.always.rest.formed.owned.occurrenceKeys _ (mem_occurrenceList.mpr ⟨_, room.record⟩)
    exact ⟨good.moved keeps whole ⟨whole.mixed.placed.1, left.compact, left.quiet, left.running⟩ (closer_stepped good waits waits room (K5bLanes.closer_homes wired model pends.closes made).items (moved t ran)), (· = thing (.idle entry)), (· = o.id), o.scope, fun _ _ other => other, (closer_stepped good waits waits room (K5bLanes.closer_homes wired model pends.closes made).items (moved t ran)).stands, moved t ran⟩

/-- What an idle scope occurrence's owner is in is outside what the scope occurrence is outside of. -/
theorem room_clear (always : Always ctx s) {entry : ScopeOccurrence} (idle : Idling s entry) {o : Occurrence} (room : Room ctx Loose entry.id entry v o s) {x : ScopeOccurrenceId} (clear : ¬ Above entry.id x) : ¬ Above o.scope x := fun above => by
  have formed := always.rest.formed
  have parent := owned_parent formed (entry_at always idle.1) room.owner
  rw [formed.owned.occurrenceKeys _ (mem_occurrenceList.mpr ⟨_, room.record⟩)] at parent
  exact clear (above.trans (K5bCounts.above_of_parent parent))

/-! ## Any two change places -/

theorem Acts.seat (acts : Acts ctx Loose Cls v e s) (always : Always ctx s) (waits : Waits s e) {entry : ScopeOccurrence} (idle : Idling s entry) (other : e ≠ .idle entry) {own : K5bGeneral.Own} (at_ : sits (thing e) = some own.home) (stands : own.home ∈ scopeIds s) : ¬ Above own.home entry.id := fun above => by
  have formed := always.rest.formed
  have inside := atOrBelow_suffix.mpr above
  simp only [atOrBelow, Bool.or_eq_true, beq_iff_eq] at inside
  rcases inside with same | under
  · cases e with
    | token k token => exact idle.away always ⟨_, .token waits (Option.some.inj at_)⟩ (by first | exact same | exact same.symm)
    | signal k signal batch => exact idle.2 k signal waits.1 (by rw [show home signal = some own.home from at_]; first | rw [same] | rw [← same])
    | idle entry' => cases at_
  · obtain ⟨r, among, named⟩ := List.mem_map.mp stands
    obtain ⟨k, there⟩ := mem_scopeList.mp among
    have := formed.distinct.scopesKeyed _ _ there
    obtain ⟨_, _, free⟩ := K5bLanes.idle_free formed ⟨entry, idle.1, rfl⟩
    exact K5bLanes.idle_leaf formed free (this ▸ there) (named ▸ under)

/-- Neither key is one the other gives out. -/
theorem unparented (always : Always ctx s) (waits : Waits s e) (key : Keyed v e) (unrun : s.transitions.contains w = false) (unseeded : w ≠ .ofRoot .seed) : ∀ i, v ≠ w.tokenUnit i ∧ v ≠ w.signalUnit i := fun i => by
  obtain ⟨tokens, signals⟩ := always.childless unrun unseeded
  cases e with
  | token _ token =>
    cases key
    obtain ⟨p, j, shape⟩ := always.tokenKeys _ _ waits
    exact ⟨fun same => (by have := tokens i; rw [← same] at this; cases this.symm.trans waits), fun same => K5bLanes.unlike (shape.symm.trans same)⟩
  | signal _ signal batch =>
    cases key
    exact ⟨(always.signalKeys _ _ waits.1).1 w i, fun same => by have := signals i; rw [← same] at this; cases this.symm.trans waits.1⟩
  | idle entry => exact ⟨(K5bLanes.idleUnit_other (ctx := ctx) key).2.1 w i, (K5bLanes.idleUnit_other (ctx := ctx) key).2.2.1 w i⟩

theorem untokened (always : Always ctx s) {y : ScopeOccurrenceId} (unit : UnitKey.idleUnit? y = some v) : s.queuedTokens[v]? = none := by
  cases found : s.queuedTokens[v]? with
  | none => rfl
  | some token => obtain ⟨p, i, same⟩ := always.tokenKeys _ _ found; exact ((K5bLanes.idleUnit_other (ctx := ctx) unit).2.1 p i same).elim

/-- A scope occurrence a unit may end lies right below where the unit works. -/
theorem region_child {program : Program} (formed : WellFormed program s) {own : K5bGeneral.Own} (seat : ∀ id, own.acts = some id → id.scope = own.home) {x y : ScopeOccurrenceId} (inside : own.region s y) (above : Above y x) (other : y ≠ x) (out : ¬ Above own.home x) : False := by
  obtain ⟨_, id, entry, acts, found, owns⟩ := region_stands formed inside
  have parent := owned_parent formed found owns
  rw [seat _ acts] at parent
  obtain ⟨_, segments⟩ := ScopeOccurrenceId.parent?_eq_some.mp parent
  have above : x.segments <:+ y.segments := above
  rw [segments, List.suffix_cons_iff] at above
  rcases above with same | under
  · exact other (Kernel.Laws.State.ScopeOccurrenceId.ext (segments.trans same.symm))
  · exact out under

theorem regions_apart {program : Program} (formed : WellFormed program s) {own own' : K5bGeneral.Own} (differ : ∀ id, own.acts = some id → own'.acts ≠ some id) {x : ScopeOccurrenceId} (one : own.region s x) (two : own'.region s x) : False := by
  obtain ⟨_, id, entry, acts, found, owns⟩ := region_stands formed one
  obtain ⟨_, id', entry', acts', found', owns'⟩ := region_stands formed two
  cases found.symm.trans found'; cases owns.symm.trans owns'
  exact differ id acts acts'

/-- An idle Sub-Process's completion and a neighbour beside it. -/
theorem closer_sep (always : Always ctx s) (asked : K5bDue.Asked ctx.program) {entry : ScopeOccurrence} {o : Occurrence} (idle : Idling s entry) (room : Room ctx Loose entry.id entry v o s) {own : K5bGeneral.Own} (seat : ∀ id, own.acts = some id → id.scope = own.home)
    (out : ¬ Above own.home entry.id) (differ : own.acts ≠ some o.id) (clear : ∀ x, own.region s x → ¬ Above entry.id x) : Sep s (closerOwn o) own := by
  have formed := always.rest.formed
  have pends := room.pends always asked idle.1
  have found := entry_at always idle.1
  have scope : o.id.scope = o.scope := formed.owned.occurrenceKeys _ (mem_occurrenceList.mpr ⟨_, room.record⟩)
  obtain ⟨_, segments⟩ := ScopeOccurrenceId.parent?_eq_some.mp (scope ▸ owned_parent formed found room.owner)
  have different : ∀ {y}, own.region s y → y ≠ entry.id := fun {y} inside same => by
    obtain ⟨_, id, one, acts, at_, owns⟩ := region_stands formed inside
    rw [same, found] at at_; cases at_
    cases owns.symm.trans room.owner; exact differ acts
  refine ⟨fun id one two => ?_, fun x inside => ?_, fun y inside => ⟨fun above => clear y inside ?_, fun x at_ above => clear y inside ?_⟩⟩
  · cases one; exact differ two
  · rw [pends.closes.regions inside]
    exact ⟨out, fun y at_ above => region_child formed seat at_ above (different at_) out⟩
  · obtain ⟨front, same⟩ := (show y.segments <:+ o.scope.segments from above)
    exact ⟨_ :: front, by rw [segments, ← same]; rfl⟩
  · rw [pends.closes.regions at_] at above; exact above

/-- **Any two waiting units change places**, whatever their kinds. -/
theorem exchange (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (cls : Class ctx Loose Cls) (good : Good ctx Cls s) (waits : Waits s e) (waits' : Waits s e') (other : e ≠ e') (key : Keyed v e) (key' : Keyed w e')
    (acts : Acts ctx Loose Cls v e s) (acts' : Acts ctx Loose Cls w e' s) (unrelated : Unrelated v w) {y : State} (ran : ranUnit Registry.hooks ctx e s = some t) (ran' : ranUnit Registry.hooks ctx e' t = some y) :
    ∃ u, ranUnit Registry.hooks ctx e' s = some u ∧ ranUnit Registry.hooks ctx e u = some y := by
  have always := good.always
  have there := waits.there always
  have there' := waits'.there always
  have formed := always.rest.formed
  have others := waits.other waits' other
  have others' := waits'.other waits other.symm
  cases acts with
  | @unit own effect F W run Holds spent mine a runs seat stands takes leaves acts clear rests unread owed owns rooms moved =>
    have apart := (moved t ran).others _ there' (leaves _ waits' others)
    cases acts' with
    | @unit own' effect' F' W' run' Holds' spent' mine' b runs' seat' stands' takes' leaves' actsB clear' rests' unread' owed' owns' rooms' moved' =>
      have differ : ∀ id, own.acts = some id → own'.acts ≠ some id := fun id one two => by
        rcases rests' with rests' | rests'
        · exact apart.2 id (rests' id two) (acts.1 id one)
        · rcases rests with rests | rests
          · exact (rests' id two).2 _ waits others' (.inl (rests id one))
          · exact (rests' id two).2 _ waits others' (rests id one).1
      have sep : Sep s own own' := by
        refine ⟨differ, fun x inside => ⟨(clear x inside _ waits' others).1 _ seat' stands', fun y inside' above => ?_⟩, fun x inside => ⟨(clear' x inside _ waits others').1 _ seat stands, fun y inside' above => ?_⟩⟩
        · exact region_child formed b.seat inside' above (fun same => regions_apart formed differ inside (same ▸ inside')) ((clear x inside _ waits' others).1 _ seat' stands')
        · exact region_child formed a.seat inside' above (fun same => regions_apart formed differ (same ▸ inside') inside) ((clear' x inside _ waits others').1 _ seat stands)
      obtain ⟨u, c, d⟩ := neighbours_meet always.whole always.rest a b sep unrelated ((runs _ _).mp ran) ((runs' _ _).mp ran')
      exact ⟨u, (runs' _ _).mpr c, (runs _ _).mpr d⟩
    | @writes entry o _ _ _ _ _ is_ room model moved' =>
      subst is_
      have pends := room.pends always asked waits'.1
      have sep := closer_sep always asked waits' room a.seat (Acts.seat (.unit a runs seat stands takes leaves acts clear rests unread owed owns rooms moved) always waits waits' other seat stands) (fun one => apart.2 _ room.owner (acts.1 _ one)) fun x inside => (clear x inside _ waits' others).2 _ rfl
      obtain ⟨u, c, d⟩ := neighbour_closer_meet wired asked always.whole model pends (untokened always room.unit) a sep (K5bGeneral.Unrelated.symm unrelated) (unread _ _ fun x inside => room_clear always waits' room ((clear x inside _ waits' others).2 _ rfl)) ((runs _ _).mp ran) ((K5bLanes.idle_run key').mp ran')
      exact ⟨u, (K5bLanes.idle_run key').mpr c, (runs _ _).mpr d⟩
  | @writes entry o _ _ _ _ _ is_ room model moved =>
    subst is_
    have pends := room.pends always asked waits.1
    have mine := (moved t ran).others _ there' (waits.other waits' other)
    cases acts' with
    | @unit own' effect' F' W' run' Holds' spent' mine' b runs' seat' stands' takes' leaves' actsB clear' rests' unread' owed' owns' rooms' moved' =>
      have sep := closer_sep always asked waits room b.seat (Acts.seat (.unit b runs' seat' stands' takes' leaves' actsB clear' rests' unread' owed' owns' rooms' moved') always waits' waits other.symm seat' stands')
        (fun one => rests'.elim (fun rests => mine.2 _ (rests _ one) rfl) fun rests => (rests _ one).2 _ waits others' (.inl room.owner)) fun x inside => (clear' x inside _ waits others').2 _ rfl
      obtain ⟨u, c, d⟩ := closer_neighbour_meet wired asked always.whole model pends (untokened always room.unit) b sep unrelated (unread' _ _ fun x inside => room_clear always waits room ((clear' x inside _ waits others').2 _ rfl)) ((K5bLanes.idle_run key).mp ran) ((runs' _ _).mp ran')
      exact ⟨u, (runs' _ _).mpr c, (K5bLanes.idle_run key).mpr d⟩
    | @writes entry' o' _ _ _ _ _ is_ room' model' moved' =>
      subst is_
      have pends' := room'.pends always asked waits'.1
      have distinct : entry ≠ entry' := fun same => other (by rw [same])
      obtain ⟨u, c, d⟩ := closers_meet wired asked always.whole model model' pends pends' ⟨unrelated, fun same => mine.2 o'.id room'.owner same.symm⟩ (untokened always room.unit) (untokened always room'.unit)
        (cls.fair good waits waits' distinct room room' model model') ((K5bLanes.idle_run key).mp ran) ((K5bLanes.idle_run key').mp ran')
      exact ⟨u, (K5bLanes.idle_run key').mpr c, (K5bLanes.idle_run key).mpr d⟩

end K5bAlways

#print axioms K5bAlways.Acts.leaves
#print axioms K5bAlways.exchange
