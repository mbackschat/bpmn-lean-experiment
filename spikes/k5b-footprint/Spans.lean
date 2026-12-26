module

public import Threw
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
open K5bDue K5bGeneral K5bAlways K5bStrands

local instance waitsSpans : K5bAccuracy.Waits := .all

variable {s t u : State} {v w : UnitKey} {σ σ' z x : ScopeOccurrenceId} {C H H' : Hold}

/-! ## Two steps are one -/

/-- **A holding is whole**: with an occurrence it has what hangs on that, the scope occurrences that owns, and all that lies in those. -/
structure Hold.Entire (H : Hold) (s : State) : Prop where
  hung : ∀ (key : ItemKey) (item : OpenItem) h, s.openItems[key]? = some item → item.attachedTo = some h → H.occ h → H.occ key.occurrence
  owns : ∀ (x : ScopeOccurrenceId) (r : ScopeOccurrence) h, s.scopeMap[x]? = some r → r.occurrence = some h → H.occ h → H.under x
  inner : ∀ x id, H.under x → Above id.scope x → H.occ id
  around : ∀ x, H.under x → x ∈ s.scopeMap ∧ ∃ id, H.occ id ∧ x.parent? = some id.scope

/-- An occurrence a stretch holds, or one made since it started. -/
def Has_ (s : State) (H : Hold) (σ : ScopeOccurrenceId) (id : OccurrenceId) : Prop := H.occ id ∨ s.occurrenceMap[id]? = none ∧ H.Reaches s σ id.scope

/-- **A unit of a stretch**, seen from where the stretch started: it holds what the stretch holds, or what was made since; it works where the stretch may; and its key is below the first. -/
structure Of_ (s : State) (H : Hold) (v : UnitKey) (σ : ScopeOccurrenceId) (H' : Hold) (w : UnitKey) (σ' : ScopeOccurrenceId) : Prop where
  occ : ∀ id, H'.occ id → Has_ s H σ id
  under : ∀ x, H'.under x → (∃ y, H.under y ∧ Above x y) ∨ x ∉ s.scopeMap ∧ H.Reaches s σ x
  works : H.Reaches s σ σ'
  key : Below v w

section reach
variable {a : ScopeOccurrenceId}

theorem has_reaches {id : OccurrenceId} (has : Has_ s H σ id) : H.Reaches s σ id.scope := has.elim (fun holds => .inr (.inl ⟨id, holds, fun _ _ above => above⟩)) (·.2)

/-- What is no nearer to anything that stood than a place the stretch reaches, it reaches. -/
theorem Hold.Entire.reaches (entire : H.Entire s) (from_ : H.Reaches s σ a) (near : (¬ ∃ x, H.under x ∧ Above z x) → ∀ y ∈ s.scopeMap, Above z y → Above a y) : H.Reaches s σ z := by
  by_cases inside : ∃ x, H.under x ∧ Above z x
  · exact .inr (.inr inside)
  have near := near inside
  rcases from_ with one | ⟨id, holds, one⟩ | ⟨x, holds, above⟩
  · exact .inl fun y in_ up => one y in_ (near y in_ up)
  · exact .inr (.inl ⟨id, holds, fun y in_ up => one y in_ (near y in_ up)⟩)
  · obtain ⟨_, id, has, parent⟩ := entire.around x holds
    refine .inr (.inl ⟨id, has, fun y in_ up => ?_⟩)
    rcases above_linear (near y in_ up) above with deeper | higher
    · exact (inside ⟨x, holds, List.IsSuffix.trans deeper up⟩).elim
    · rcases above_or_eq higher parent with outer | same
      · exact outer
      · exact (inside ⟨x, holds, same ▸ up⟩).elim

variable {program : Program} (formed : WellFormed program s) (entire : H.Entire s) (first : Step_ H v σ s t)
include formed entire first

/-- A scope occurrence that stood and lies in none the stretch holds stands still. -/
theorem still_stands {y : ScopeOccurrenceId} (in_ : y ∈ s.scopeMap) (free : ¬ ∃ x, H.under x ∧ Above y x) : y ∈ t.scopeMap := by
  obtain ⟨r, found⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp in_)
  refine Classical.byContradiction fun gone => ?_
  exact ((first.changes (.room y r) fun same => gone (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_iff_exists.mpr ⟨r, same.mp found⟩))).2.1 y rfl).elim (fun new => new in_) free

theorem reaches_then (one : Of_ s H v σ H' w σ') (two : H'.Reaches t σ' z) : H.Reaches s σ z := by
  have step : ∀ {a}, H.Reaches s σ a → (∀ y ∈ t.scopeMap, Above z y → Above a y) → H.Reaches s σ z := fun from_ near =>
    entire.reaches from_ fun free y in_ up => near y (still_stands formed entire first in_ fun ⟨x, holds, above⟩ => free ⟨x, holds, List.IsSuffix.trans above up⟩) up
  rcases two with near | ⟨id, holds, near⟩ | ⟨x, holds, inside⟩
  · exact step one.works near
  · exact step (has_reaches (one.occ id holds)) near
  · rcases one.under x holds with ⟨y, has, above⟩ | ⟨new, near⟩
    · exact .inr (.inr ⟨y, has, List.IsSuffix.trans above inside⟩)
    · exact entire.reaches near fun _ y in_ up => (above_linear up inside).elim (fun higher => (new (around_stands formed in_ higher)).elim) id

/-- What belongs to the second step belongs to both, or was made since. -/
theorem owned_then (one : Of_ s H v σ H' w σ') (belongs : Owned_ t H' z) : Owned_ s H z ∨ Made v z := by
  obtain ⟨r', found', holds⟩ := belongs
  by_cases same : (Fact.room z r').In s ↔ (Fact.room z r').In t
  · have found := same.mpr found'
    refine .inl ⟨r', found, holds.imp (fun ⟨id, owns, has⟩ => ⟨id, owns, (one.occ id has).resolve_right fun new => ?_⟩) fun ⟨x, has, inside⟩ => ?_⟩
    · obtain ⟨o, inside, rfl, _⟩ := formed.owned.scopeOwners r' (by rw [scopes_eq]; exact mem_scopeList.mpr ⟨_, found⟩) _ owns
      rw [occurrences_eq] at inside
      obtain ⟨_, stands⟩ := mem_occurrenceList.mp inside
      exact nomatch (formed.distinct.occurrencesKeyed _ _ stands ▸ new.1).symm.trans stands
    · rcases one.under x has with ⟨y, has, above⟩ | ⟨new, _⟩
      · exact ⟨y, has, List.IsSuffix.trans above inside⟩
      · exact (new (around_stands formed (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_iff_exists.mpr ⟨_, found⟩)) inside)).elim
  · refine (first.made z (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_iff_exists.mpr ⟨r', found'⟩))).imp_left fun stood => ?_
    obtain ⟨r, found⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp stood)
    exact ⟨r, found, .inr (((first.changes _ same).2.1 z rfl).resolve_left fun new => new stood)⟩

/-- **Two steps, one after the other, are one step**: the second is said from where the first started. -/
theorem Step_.then (one : Of_ s H v σ H' w σ') (second : Step_ H' w σ' t u) (seated : ∀ (f : Fact) k z, f.In s → f.key = some k → f.place = some z → z ∈ s.scopeMap) : Step_ H v σ s u := ⟨fun f changed => by
  by_cases already : f.In s ↔ f.In t
  · obtain ⟨names_, self_, place_, key_⟩ := second.changes f fun same => changed (already.trans same)
    refine ⟨fun id named => ?_, fun z about => ?_, fun z at_ => reaches_then formed entire first one (place_ z at_), fun k keyed => ?_⟩
    · rcases names_ id named with holds | ⟨new, near⟩
      · exact one.occ id holds
      · have near := reaches_then formed entire first one near
        cases found : s.occurrenceMap[id]? with
        | none => exact .inr ⟨rfl, near⟩
        | some o => exact found ▸ (first.changes (.record id o) fun same => nomatch new.symm.trans (same.mp found)).1 id rfl
    · rcases self_ z about with new | ⟨x, holds, inside⟩
      · by_cases stood : z ∈ s.scopeMap
        · obtain ⟨r, found⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp stood)
          exact (first.changes (.room z r) fun same => new (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_iff_exists.mpr ⟨r, same.mp found⟩))).2.1 z rfl
        · exact .inl stood
      · rcases one.under x holds with ⟨y, has, above⟩ | ⟨new, _⟩
        · exact .inr ⟨y, has, List.IsSuffix.trans above inside⟩
        · exact .inl fun stood => new (around_stands formed stood inside)
    · rcases key_ k keyed with below | ⟨g, z, x, there, keyed', at_, holds, inside⟩ | ⟨z, e, n, belongs, root⟩
      · exact .inl (one.key.trans below)
      · by_cases old : g.In s
        · rcases one.under x holds with ⟨y, has, above⟩ | ⟨new, _⟩
          · exact .inr (.inl ⟨g, z, y, old, keyed', at_, has, List.IsSuffix.trans above inside⟩)
          · exact (new (around_stands formed (seated g k z old keyed' at_) inside)).elim
        · exact (first.changes g fun same => old (same.mpr there)).2.2.2 k keyed'
      · exact (owned_then formed entire first one belongs).elim (fun old => .inr (.inr ⟨z, e, n, old, root⟩)) fun made => .inl (made.finish root)
  · exact first.changes f already, fun z stands => (second.made z stands).elim (first.made z) fun ⟨p, e, u, i, same, below⟩ => .inr ⟨p, e, u, i, same, one.key.trans below⟩⟩

end reach

/-! ## A stretch of units whose footprints are known -/

theorem id_ {p : Prop} (h : p) : p := h

/-- **A unit of a stretch owes three things**: what it goes on with, where it works and its key. The rest follows of what was said before it. -/
theorem of_known {ctx : Ctx} {own : Own} (formed : WellFormed ctx.program s) (formed' : WellFormed ctx.program t) (entire : H.Entire s) (first : Step_ H v σ s t)
    (acts : ∀ h, own.acts = some h → Has_ s H σ h) (works : H.Reaches s σ own.home) (key : Below v w) : Of_ s H v σ (holding own t w) w own.home := by
  have old : ∀ {h}, Has_ s H σ h → s.occurrenceMap[h]? ≠ none → H.occ h := fun has stands => has.resolve_right fun new => stands new.1
  have under : ∀ {x r h}, t.scopeMap[x]? = some r → r.occurrence = some h → Has_ s H σ h → H.under x ∨ (∃ y, H.under y ∧ Above x y) ∨ x ∉ s.scopeMap ∧ H.Reaches s σ x := fun {x r h} found owns has => by
    by_cases before : s.scopeMap[x]? = some r
    · obtain ⟨o, inside, is_, _⟩ := formed.owned.scopeOwners r (by rw [scopes_eq]; exact mem_scopeList.mpr ⟨_, before⟩) h owns
      obtain ⟨_, record⟩ := mem_occurrenceList.mp inside
      have record : s.occurrenceMap[h]? = some o := by rw [← is_, formed.distinct.occurrencesKeyed _ _ record]; exact record
      exact .inl (entire.owns x r h before owns (old has (by rw [record]; exact Option.some_ne_none _)))
    · obtain ⟨_, self_, place_, _⟩ := first.changes (.room x r) fun same => before (same.mpr found)
      exact .inr ((self_ x rfl).elim (fun new => .inr ⟨new, place_ x rfl⟩) .inl)
  refine ⟨fun id goes => ?_, fun x region => ?_, works, key⟩
  · rcases goes with same | ⟨h, k, item, same, found, hangs, rfl⟩ | ⟨x, region, inside⟩
    · exact acts id same
    · by_cases before : s.openItems[k]? = some item
      · obtain ⟨o, inside, is_, _⟩ := formed.owned.attachments item (mem_itemList.mpr ⟨_, before⟩) h hangs
        obtain ⟨_, record⟩ := mem_occurrenceList.mp inside
        have record : s.occurrenceMap[h]? = some o := by rw [← is_, formed.distinct.occurrencesKeyed _ _ record]; exact record
        exact .inl (entire.hung k item h before hangs (old (acts h same) (by rw [record]; exact Option.some_ne_none _)))
      · exact (first.changes (.item k item) fun same => before (same.mpr found)).1 _ (.inl rfl)
    · obtain ⟨_, h, r, same, found, owns⟩ := region_stands formed' region
      have within : ∀ {y}, H.under y → Above x y → Has_ s H σ id := fun has above => .inl (entire.inner _ id has (List.IsSuffix.trans above inside))
      rcases under found owns (acts h same) with has | ⟨y, has, above⟩ | ⟨new, near⟩
      · exact within has List.suffix_rfl
      · exact within has above
      · have none_ : s.occurrenceMap[id]? = none := by
          cases record : s.occurrenceMap[id]? with
          | none => rfl
          | some o =>
            have member := mem_occurrenceList.mpr ⟨_, record⟩
            have stands := formed.owned.occurrenceScopes o member
            have named := formed.distinct.occurrencesKeyed _ _ record
            rw [← formed.owned.occurrenceKeys o member, named] at stands
            exact (new (around_stands formed (standing_in formed stands) inside)).elim
        exact .inr ⟨none_, entire.reaches near fun _ y in_ up => (above_linear up inside).elim (fun higher => (new (around_stands formed in_ higher)).elim) id_⟩
  · obtain ⟨_, h, r, same, found, owns⟩ := region_stands formed' region
    exact (under found owns (acts h same)).elim (fun has => .inl ⟨x, has, List.suffix_rfl⟩) id_

/-! ## The least whole holding of some occurrences -/

/-- Some occurrences that hang on nothing, with all that goes with them and lies in what they own. -/
def all_of (T : OccurrenceId → Prop) (v : UnitKey) (s : State) : Hold where
  occ id := T id ∨ (∃ (h : OccurrenceId) (key : ItemKey) (item : OpenItem), T h ∧ s.openItems[key]? = some item ∧ item.attachedTo = some h ∧ key.occurrence = id) ∨
    ∃ (x : ScopeOccurrenceId) (r : ScopeOccurrence) (h : OccurrenceId), T h ∧ s.scopeMap[x]? = some r ∧ r.occurrence = some h ∧ Above id.scope x
  rooms _ := False
  under x := ∃ (y : ScopeOccurrenceId) (r r' : ScopeOccurrence) (h h' : OccurrenceId), T h ∧ s.scopeMap[y]? = some r ∧ r.occurrence = some h ∧ Above x y ∧ s.scopeMap[x]? = some r' ∧ r'.occurrence = some h'
  key k := k = v

/-! ## One notion for all pairs: no fact is held twice -/

/-- **Nothing that stands is held by two.** Of holders of any sort: tokens, queued signals, idle scope occurrences, parked arrivals, open items. -/
def Exclusive {ι : Type} (stands : ι → Prop) (hold : ι → Hold) (s : State) : Prop := ∀ i j, stands i → stands j → i ≠ j → ∀ f : Fact, f.In s → (hold i).Guards f → ¬ (hold j).Guards f

/-- What a holding names stands. -/
structure Hold.Stood (H : Hold) (s : State) : Prop where
  occ : ∀ id, H.occ id → s.occurrenceMap[id]? ≠ none
  rooms : ∀ z, H.rooms z → z ∈ s.scopeMap
  under : ∀ x, H.under x → x ∈ s.scopeMap

/-- **Two that hold no fact in common are separate**: the premise of the frame lemma, for every pair at once. -/
theorem separate_of (none_ : ∀ f : Fact, f.In s → C.Guards f → ¬ H.Guards f) (stood : C.Stood s) (stood' : H.Stood s) (aside : ∀ k, C.key k → ¬ Below v k ∧ ¬ Grouped s H k)
    (seat : ∃ (f : Fact) (z : ScopeOccurrenceId), f.In s ∧ H.Guards f ∧ f.place = some z ∧ Above z σ) : Separate s C H v σ := by
  have room : ∀ {z}, z ∈ s.scopeMap → ∃ r, (Fact.room z r).In s := fun stands => Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp stands)
  refine ⟨fun id has => ⟨fun holds => ?_, stood.occ id has⟩, fun z has => ⟨stood.rooms z has, fun x holds above => ?_⟩, fun x has => ⟨stood.under x has, fun above => ?_, fun id holds above => ?_, fun y holds => ⟨fun above => ?_, fun above => ?_⟩⟩, aside, fun k has f there keyed z x at_ holds above => ?_⟩
  · obtain ⟨o, found⟩ := Option.ne_none_iff_exists'.mp (stood.occ id has)
    exact none_ (.record id o) found (.inl ⟨id, has, rfl⟩) (.inl ⟨id, holds, rfl⟩)
  · obtain ⟨r, found⟩ := room (stood.rooms z has)
    exact none_ (.room z r) found (.inr (.inl ⟨z, has, rfl⟩)) (.inr (.inr (.inl ⟨z, x, holds, .inl rfl, above⟩)))
  · obtain ⟨f, z, there, held, at_, near⟩ := seat
    exact none_ f there (.inr (.inr (.inl ⟨z, x, has, .inl at_, List.IsSuffix.trans above near⟩))) held
  · obtain ⟨o, found⟩ := Option.ne_none_iff_exists'.mp (stood'.occ id holds)
    exact none_ (.record id o) found (.inr (.inr (.inl ⟨_, x, has, .inl rfl, above⟩))) (.inl ⟨id, holds, rfl⟩)
  · obtain ⟨r, found⟩ := room (stood.under x has)
    exact none_ (.room x r) found (.inr (.inr (.inl ⟨x, x, has, .inl rfl, List.suffix_rfl⟩))) (.inr (.inr (.inl ⟨x, y, holds, .inl rfl, above⟩)))
  · obtain ⟨r, found⟩ := room (stood'.under y holds)
    exact none_ (.room y r) found (.inr (.inr (.inl ⟨y, x, has, .inl rfl, above⟩))) (.inr (.inr (.inl ⟨y, y, holds, .inl rfl, List.suffix_rfl⟩)))
  · exact none_ f there (.inr (.inr (.inr ⟨k, has, keyed⟩))) (.inr (.inr (.inl ⟨z, x, holds, .inl at_, above⟩)))

/-- **It is kept by any step or stretch that hands on only what it took**, and by no word on any other holder: what is new holds, of what stood, only what one of those taken held, and no
two of the new hold the same. -/
theorem Exclusive.next {ι : Type} {stands stands' : ι → Prop} {hold hold' : ι → Hold} {taken : ι → Prop} (alone : Exclusive stands hold s)
    (each : ∀ i, stands' i → (stands i ∧ ¬ taken i ∧ hold' i = hold i ∧ ∀ f, (hold i).Guards f → (f.In s ↔ f.In t)) ∨ ¬ stands i ∧ ∀ f : Fact, f.In s → (hold' i).Guards f → ∃ k, taken k ∧ stands k ∧ (hold k).Guards f)
    (births : ∀ i j, stands' i → stands' j → ¬ stands i → ¬ stands j → i ≠ j → ∀ f : Fact, f.In t → (hold' i).Guards f → ¬ (hold' j).Guards f) : Exclusive stands' hold' t := by
  have mixed : ∀ {i j}, (stands i ∧ ¬ taken i ∧ hold' i = hold i ∧ ∀ f, (hold i).Guards f → (f.In s ↔ f.In t)) → (∀ f : Fact, f.In s → (hold' j).Guards f → ∃ k, taken k ∧ stands k ∧ (hold k).Guards f) → ∀ f : Fact, f.In t → (hold' i).Guards f → ¬ (hold' j).Guards f :=
    fun {i j} ⟨old, free, same, kept⟩ new f there mine yours => by
      rw [same] at mine
      have before := (kept f mine).mpr there
      obtain ⟨k, took, stood, held⟩ := new f before yours
      exact alone i k old stood (fun is_ => free (is_ ▸ took)) f before mine held
  intro i j one two other f there mine yours
  rcases each i one with old | new <;> rcases each j two with old' | new'
  · have same := old.2.2.1; have same' := old'.2.2.1
    rw [same] at mine; rw [same'] at yours
    exact alone i j old.1 old'.1 other f ((old.2.2.2 f mine).mpr there) mine yours
  · exact mixed old new'.2 f there mine yours
  · exact mixed old' new.2 f there yours mine
  · exact births i j one two new.1 new'.1 other f there mine yours

end K5bFrame

#print axioms K5bFrame.Step_.then
#print axioms K5bFrame.of_known
#print axioms K5bFrame.separate_of
#print axioms K5bFrame.Exclusive.next
