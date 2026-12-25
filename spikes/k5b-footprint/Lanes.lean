module

public import Allots
public import Passages
public import Lines
import all Passages
import all Throughs
import all Crossing
import all Exits
import all Closers
import all Lines
import all Born
import all Solo
import all Kinds
import all Batch
import all Survive
import all Inner
import all Guarded
import all Mixed
import all Wipes
import all Kernel.State.Issue
import all Kernel.State.Tree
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
import all Signalled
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

/-! # Spike (K5b, third pilot): the lineage from a split's birth to two idle Sub-Processes

What waits is a token, a queued begin or a scope occurrence whose idle check is due. A step hands its item's lineage on to what it leaves; a split
adds a branch to each of its tokens. So where two Sub-Processes stand idle, their lineages part at the split. -/

@[expose] public section

namespace K5bLanes

open Kernel Kernel.Step Kernel.Proofs.Concurrency.Equal
open Kernel.Laws.State hiding ordered HangsOn Fired
open Kernel.State (atOrBelow below)
open Kernel.Laws.Flow (WorkUnit Account Shared Walked Targets AwaitsStimulus SplitClosing Stops Continuing Handler)
open Kernel.Proofs.Concurrency.Ghost
open Kernel.Proofs.Concurrency.Paired (Item Lineage)
open K5bLines (Free birthOf)
open K5bGeneral (Whole)
open K5bAccuracy (Wired)
open K5bClosers (Model Pends Closes)

local instance waitsLanes : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {program : Program} {R : ElementId → Prop} {s t : State} {v : UnitKey}

/-! ## What waits and what covers it -/

/-- What may run, now or later. A scope occurrence whose start's begin still waits holds nothing the kernel counts, yet is not idle. -/
def Live (s : State) : Item → Prop
  | .token key => ∃ token, s.queuedTokens[key]? = some token
  | .signal key => ∃ signal, s.queuedSignals[key]? = some signal
  | .idle x => (∃ entry ∈ idleChecks s, entry.id = x) ∧ ∀ (key : UnitKey) request, s.queuedSignals[key]? = some (.begin request) → request.scope ≠ x
  | .parked _ => False

/-- That the walk of `unit` has reached what the item does next. -/
def Meets (program : Program) (s : State) (unit : WorkUnit) : Item → Prop
  | .token key => ∃ flow scope source, s.queuedTokens[key]? = some (.flow flow scope source) ∧ ∀ target, Targets program flow target → Shared program unit (.enters target)
  | .signal key => ∃ request element, s.queuedSignals[key]? = some (.begin request) ∧ program.element? request.element = some element ∧ Shared program unit (.enters element)
  | .idle x => ∃ entry id element, s.scopeMap[x]? = some entry ∧ entry.element = some id ∧ program.element? id = some element ∧ Shared program unit (.completes element)
  | .parked _ => False

/-- A walk that goes on through the Sub-Processes `R` names, and stops only where a stimulus or a split's own join does. -/
structure Ascends (program : Program) (R : ElementId → Prop) (unit : WorkUnit) : Prop where
  ascends : unit.walk.ascends = true
  into : ∀ sub, R sub → unit.walk.ascendsInto sub
  stops : ∀ element, unit.walk.stop element → AwaitsStimulus element ∨ ∃ source, SplitClosing program source (some element.header.id)

def Covers (program : Program) (R : ElementId → Prop) (s : State) (account : Account) (x : Item) : Prop := ∃ unit : WorkUnit, account = unit.account program ∧ Ascends program R unit ∧ Meets program s unit x

/-- **The lineage**: any two items that wait part at a fan-out's branches, none of them ordered. -/
structure Lined (program : Program) (R : ElementId → Prop) (s : State) (g : Lineage program) : Prop where
  holds : Holds program (Live s) (Covers program R s) g
  free : Free g

/-- **A step carries the lineage** where it takes one item, leaves the others as they are, and its births are reached by what reached it. -/
theorem Lined.carried {g : Lineage program} (lined : Lined program R s g) {x : Item} {born : Item → Prop} {ext : Item → List (Branch program)} (live : Live s x) (gone : ¬ Live t x)
    (old : ∀ y, Live t y → ¬ born y → Live s y ∧ ∀ unit, Meets program s unit y → Meets program t unit y)
    (descends : ∀ y, Live t y → born y → ∀ unit, Ascends program R unit → Meets program s unit x → Meets program t unit y)
    (plain : ∀ y, ∀ a ∈ ext y, ∀ p q, ¬ a.fan.ordered p q)
    (siblings : ∀ y z, Live t y → Live t z → born y → born z → y ≠ z → ∀ lu : List (Branch program), ∃ a b, Parts (lu ++ ext y) (lu ++ ext z) a b ∧ Covers program R t (a.against b) y ∧ Covers program R t (b.against a) z) :
    ∃ g', Lined program R t g' := by
  have valid : (birthOf program born ext).Valid (Live s) (Live t) (Covers program R s) (Covers program R t) g x := by
    refine ⟨⟨live, gone⟩, fun y there ⟨_, other⟩ => ?_, fun y lu there _ is_ _ a _ b covered => ?_, Birth.provenance_whole _ fun _ _ _ => Nat.le_refl _, fun y z lu there there' _ _ one two other _ => ?_, fun _ _ no => no.elim, fun _ _ _ _ no => no.elim⟩
    · obtain ⟨was, keeps⟩ := old y there other
      exact ⟨was, fun A ⟨unit, same, ascends, meets⟩ => ⟨unit, same, ascends, keeps unit meets⟩⟩
    · obtain ⟨unit, same, ascends, meets⟩ := covered
      exact ⟨unit, same, ascends, descends y there is_ unit ascends meets⟩
    · obtain ⟨a, b, parts, covers⟩ := siblings y z there there' one two other lu
      exact ⟨a, b, by simpa [birthOf] using parts, covers⟩
  refine ⟨_, valid.carries lined.holds, fun y l held a inside p q => ?_⟩
  rcases held with ⟨no, _⟩ | ⟨_, _, lu, was, rfl⟩ | ⟨_, _, was⟩
  · exact no.elim
  · rcases List.mem_append.mp inside with inside | inside
    · exact lined.free _ _ was _ (List.mem_of_mem_take inside) p q
    · exact plain _ _ inside p q
  · exact lined.free _ _ was _ inside p q

/-- One item alone has the empty lineage. -/
theorem lone (x : Item) (only : ∀ y, Live s y → y = x) : Lined program R s fun _ l => l = [] :=
  ⟨⟨fun _ _ => ⟨[], rfl⟩, fun y z live live' other => (other ((only y live).trans (only z live').symm)).elim⟩, fun _ _ none_ _ inside => by rw [none_] at inside; cases inside⟩

/-! ## The states of such a path -/

/-- **What is known at every state of the path**: nothing waits but tokens and queued begins, and what stands is Sub-Processes `R` names, each entered by
one occurrence of its own. -/
structure Flat (ctx : Ctx) (R : ElementId → Prop) (s : State) : Prop where
  whole : Whole ctx s
  rest : Rested ctx.program s
  unlooped : s.slots.multiInstanceMap = ∅
  runless : s.slots.compensation.runMap = ∅
  unretained : s.slots.compensation.retained = ∅
  unheld : s.slots.heldMap = ∅
  unparked : s.slots.parkedMap = ∅
  unmarked : s.interrupted = ∅
  itemless : ∀ (key : ItemKey) item, s.openItems[key]? = some item → item.passive = false
  begun : ∀ (id : OccurrenceId) o, s.occurrenceMap[id]? = some o → o.begun = true
  tokens : ∀ (key : UnitKey) token, s.queuedTokens[key]? = some token → ∃ (p : UnitKey) (i : Nat), key = p.tokenUnit i
  signals : ∀ (key : UnitKey) signal, s.queuedSignals[key]? = some signal → ∃ (p : UnitKey) (i : Nat), key = p.signalUnit i
  unrun : ∀ (x : ScopeOccurrenceId) entry w, s.scopeMap[x]? = some entry → x ≠ State.root → UnitKey.idleUnit? x = some w → s.transitions[w]? = none
  rooms : ∀ (x : ScopeOccurrenceId) entry, s.scopeMap[x]? = some entry → x ≠ State.root → (UnitKey.idleUnit? x).isSome = true ∧ entry.calledInstance = none ∧
    ∃ o : Occurrence, entry.occurrence = some o.id ∧ s.occurrenceMap[o.id]? = some o ∧ entry.element = some o.element ∧ R o.element ∧ o.role = .element ∧ o.continuation = .flow
  /-- What a Sub-Process entered by an occurrence is entered by holds no item itself. -/
  unhosted : ∀ (x : ScopeOccurrenceId) entry h, s.scopeMap[x]? = some entry → entry.occurrence = some h → ∀ item ∈ itemList s.openItems, item.id.occurrence ≠ h ∧ item.attachedTo ≠ some h
  /-- Work waits at the level its scope occurrence opened. -/
  level : ∀ (key : UnitKey) flow scope source, s.queuedTokens[key]? = some (.flow flow scope source) → ∀ target, Targets ctx.program flow target → ∀ entry, s.scopeMap[scope]? = some entry → scope ≠ State.root → target.header.parent = entry.element
  starts : ∀ (key : UnitKey) request, s.queuedSignals[key]? = some (.begin request) → ∀ element, ctx.program.element? request.element = some element → ∀ entry, s.scopeMap[request.scope]? = some entry → request.scope ≠ State.root → element.header.parent = entry.element
  stands : ∀ (key : UnitKey) request, s.queuedSignals[key]? = some (.begin request) → request.scope ≠ State.root ∧ ∃ entry, s.scopeMap[request.scope]? = some entry
  sole : ∀ (x y : ScopeOccurrenceId) entry entry' h, s.scopeMap[x]? = some entry → s.scopeMap[y]? = some entry' → entry.occurrence = some h → entry'.occurrence = some h → x = y

/-- The program of such a path: each Sub-Process it enters is one a completion that writes is known of. -/
def Modelled (ctx : Ctx) (R : ElementId → Prop) : Prop := ∀ o : Occurrence, R o.element → o.begun = true → o.role = .element → o.continuation = .flow →
  ∃ header payload type_ writes flows, Model ctx o header payload type_ writes flows

theorem idleUnit_shape {x : ScopeOccurrenceId} {w : UnitKey} (keyed : UnitKey.idleUnit? x = some w) : (∃ (p : UnitKey) (n : Nat), w = p.push (.idle n)) ∨ ∃ path, w = .ofRoot (.idle path) := by
  unfold UnitKey.idleUnit? at keyed
  split at keyed
  · cases keyed; exact .inr ⟨_, rfl⟩
  · split at keyed
    · cases keyed; exact .inl ⟨_, _, rfl⟩
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp keyed; exact .inr ⟨_, rfl⟩

/-- An idle check's key is no token's, no signal's, no offer's and not the seed. -/
theorem idleUnit_other {x : ScopeOccurrenceId} {w : UnitKey} (keyed : UnitKey.idleUnit? x = some w) : w ≠ .ofRoot .seed ∧ (∀ (p : UnitKey) i, w ≠ p.tokenUnit i) ∧ (∀ (p : UnitKey) i, w ≠ p.signalUnit i) ∧ ∀ s' : State, s'.issuing = w → offerFiring ctx s' = false := by
  rcases idleUnit_shape keyed with ⟨p, n, rfl⟩ | ⟨path, rfl⟩
  · refine ⟨UnitKey.push_ne_ofRoot _ _ _, fun q i same => UnitStep.noConfusion (UnitKey.push_inj.mp same).2, fun q i same => UnitStep.noConfusion (UnitKey.push_inj.mp same).2, fun s' at_ => ?_⟩
    unfold offerFiring; rw [at_]; simp; split <;> rfl
  · refine ⟨fun same => by simpa using congrArg UnitKey.root same, fun q i same => UnitKey.push_ne_ofRoot _ _ _ same.symm, fun q i same => UnitKey.push_ne_ofRoot _ _ _ same.symm, fun s' at_ => ?_⟩
    unfold offerFiring; rw [at_]; simp; split <;> rfl

theorem idle_free (formed : WellFormed ctx.program s) {x : ScopeOccurrenceId} (idle : ∃ entry ∈ idleChecks s, entry.id = x) : (∃ entry, s.scopeMap[x]? = some entry) ∧ x ≠ State.root ∧ x ∉ s.busyScopes := by
  obtain ⟨entry, inside, rfl⟩ := idle
  rw [Laws.Step.idleChecks_eq] at inside
  obtain ⟨member, holds⟩ := List.mem_filter.mp inside
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at holds
  obtain ⟨key, found⟩ := mem_scopeList.mp member
  refine ⟨⟨entry, ?_⟩, holds.1.1, fun busy => ?_⟩
  · rw [formed.distinct.scopesKeyed _ _ found]; exact found
  · have free := holds.1.2
    rw [Laws.State.idle_busyScopes formed.busy, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem] at free
    exact free busy

/-- Below an idle scope occurrence stands none. -/
theorem idle_leaf (formed : WellFormed ctx.program s) {x y : ScopeOccurrenceId} (free : x ∉ s.busyScopes) {entry : ScopeOccurrence} (found : s.scopeMap[y]? = some entry) : ¬ below x.segments y.segments = true := by
  suffices h : ∀ n (y : ScopeOccurrenceId) (entry : ScopeOccurrence), y.segments.length = n → s.scopeMap[y]? = some entry → ¬ below x.segments y.segments = true from h _ y entry rfl found
  intro n
  induction n with
  | zero => intro y _ long _ under; simp [below, long] at under
  | succ n ih =>
    intro y entry long found under
    have named := formed.distinct.scopesKeyed _ _ found
    have member : entry ∈ s.scopes := mem_scopeList.mpr ⟨_, found⟩
    cases segs : y.segments with
    | nil => rw [segs] at long; cases long
    | cons segment rest =>
      have up : y.parent? = some (.ofSegments rest) := ScopeOccurrenceId.parent?_cons_eq segs
      have parent : entry.parent = some (.ofSegments rest) := by rw [ScopeOccurrence.parent_eq, named]; exact up
      have within := Laws.State.atOrBelow_parent up (w := x) (by simp [atOrBelow, under]) (fun same => by subst same; simp [below] at under)
      obtain ⟨holder, stands, at_⟩ := List.mem_map.mp (parent_stands formed member (segment := segment) (rest := rest) (by rw [named]; exact segs))
      obtain ⟨key, there⟩ := mem_scopeList.mp stands
      have keyed := formed.distinct.scopesKeyed _ _ there
      have there : s.scopeMap[(.ofSegments rest : ScopeOccurrenceId)]? = some holder := by rw [← at_, keyed]; exact there
      simp only [atOrBelow, Bool.or_eq_true, beq_iff_eq] at within
      rcases within with same | within
      · exact free (same ▸ by rw [busyScopes_eq]; simp only [List.mem_append]; exact .inl (.inr (List.mem_filterMap.mpr ⟨entry, member, parent⟩)))
      · refine ih _ holder ?_ there within
        rw [segs] at long; simpa using long

/-- **An idle Sub-Process's completion is pending.** -/
theorem Flat.pends (flat : Flat ctx R s) {x : ScopeOccurrenceId} (idle : ∃ entry ∈ idleChecks s, entry.id = x) :
    ∃ v entry o, Pends ctx v x entry o s ∧ R o.element ∧ o.begun = true ∧ o.role = .element ∧ o.continuation = .flow ∧ s.queuedTokens[v]? = none := by
  have formed := flat.rest.formed
  obtain ⟨⟨entry, found⟩, below_, free⟩ := idle_free formed idle
  have leaf : ∀ {y : ScopeOccurrenceId} {e}, s.scopeMap[y]? = some e → ¬ below x.segments y.segments = true := fun there => idle_leaf formed free there
  obtain ⟨keyed, uncalled, o, owns, record, element, room, role, continues⟩ := flat.rooms x entry found below_
  obtain ⟨v, unit⟩ := Option.isSome_iff_exists.mp keyed
  obtain ⟨unseeded, untoken, -, unoffered⟩ := idleUnit_other (ctx := ctx) unit
  have begun := flat.begun _ _ record
  -- What stands at a scope occurrence that stands lies neither below the idle one nor, where it counts, in it.
  have outside : ∀ {y : ScopeOccurrenceId}, y ∈ scopeIds s → y ∈ s.busyScopes → ¬ atOrBelow x y = true := fun {y} stands busy inside => by
    simp only [atOrBelow, Bool.or_eq_true, beq_iff_eq] at inside
    rcases inside with rfl | under
    · exact free busy
    · obtain ⟨e, member, rfl⟩ := List.mem_map.mp stands
      obtain ⟨key, there⟩ := mem_scopeList.mp member
      have := formed.distinct.scopesKeyed _ _ there
      exact leaf (this ▸ there) under
  have busy := busyScopes_eq s
  refine ⟨v, entry, o, ⟨⟨flat.rest, ⟨⟨s, flat.rest, rfl, rfl, rfl⟩, ?_, unseeded, unoffered, formed.distinct.scopesKeyed _ _ found, owns, element, record, flat.unhosted x entry _ found owns, ?_, ?_, ?_, ?_⟩, ?_, flat.whole.bound⟩, found, unit, by rw [flat.unheld]; simp⟩, room, begun, role, continues, ?_⟩
  · rw [Std.ExtTreeMap.contains_eq_isSome_getElem?, flat.unrun x entry v found below_ unit]; rfl
  · rw [K5bWipes.owned_ids formed]
    have members : ∀ y, y ∈ (s.owners.getD o.id ∅).keys ↔ y = x := fun y => by
      rw [Std.ExtTreeMap.mem_keys, formed.owners.members]
      unfold ownerIn
      constructor
      · intro held
        obtain ⟨e, there, named⟩ := Option.bind_eq_some_iff.mp held
        exact flat.sole _ _ _ _ _ there found named owns
      · rintro rfl; rw [found]; exact owns
    have once : (s.owners.getD o.id ∅).keys.Nodup := Std.ExtTreeMap.nodup_keys
    generalize (s.owners.getD o.id ∅).keys = l at members once
    match l, members, once with
    | [], members, _ => exact absurd ((members x).mpr rfl) (by simp)
    | [y], members, _ => rw [(members y).mp (.head _)]
    | y :: z :: rest, members, once =>
      have a := (members y).mp (.head _); have b := (members z).mp (.tail _ (.head _))
      subst a; subst b; simp at once
  · rw [flat.unmarked]; simp
  · rw [Laws.State.retainedWithin_eq (K5bTallied.Indexed.of formed).records, flat.unretained]; rfl
  · rw [flat.unlooped]; simp
  · refine ⟨⟨entry, found, owns, uncalled⟩, fun y e there => leaf there, fun id r there => ?_, fun key item there => ?_, fun unit token there => ?_, fun id flow there => ?_, fun id e there => ?_, fun id run there => ?_, fun issue r there => ?_, fun key r there => ?_, fun context key member => ?_⟩
    · have among : r ∈ occurrenceList s.occurrenceMap := mem_occurrenceList.mpr ⟨_, there⟩
      have at_ : r.id.scope = r.scope := formed.owned.occurrenceKeys _ among
      rw [← formed.distinct.occurrencesKeyed _ _ there, at_]
      exact outside (formed.owned.occurrenceScopes _ among) (by rw [busy]; simp only [List.mem_append]; exact .inl (.inl (.inr (List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨among, flat.begun _ _ there⟩, rfl⟩))))
    · have among : item ∈ itemList s.openItems := mem_itemList.mpr ⟨_, there⟩
      rw [← formed.distinct.items _ _ there]
      have at_ : item.id.occurrence.scope = item.scope := by
        obtain ⟨r, inside, same, _, lies⟩ := formed.owned.itemOccurrences _ among
        rw [← same, formed.owned.occurrenceKeys _ inside, lies]
      rw [at_]
      exact outside (formed.owned.itemScopes _ among) (by rw [busy]; simp only [List.mem_append]; exact .inl (.inl (.inl (.inr (List.mem_map.mpr ⟨item, List.mem_filter.mpr ⟨among, by simp [flat.itemless _ _ there]⟩, rfl⟩)))))
    · have among : token ∈ allQueuedTokens s := List.mem_append_left _ (Laws.State.mem_values.mpr ⟨unit, there⟩)
      exact outside (formed.owned.tokenScopes _ among) (by rw [busy]; simp only [List.mem_append]; exact .inl (.inl (.inl (.inl (List.mem_map.mpr ⟨token, among, rfl⟩)))))
    · rw [flat.unparked] at there; simp at there
    · rw [flat.unheld] at there; simp at there
    · rw [flat.unlooped] at there; simp at there
    · rw [flat.unretained] at there; simp at there
    · rw [flat.runless] at there; simp at there
    · obtain ⟨run, there, _⟩ := (formed.holders context key).mp member
      rw [flat.runless] at there; simp at there
  · cases there : s.queuedTokens[v]? with
    | none => rfl
    | some token => obtain ⟨p, i, same⟩ := flat.tokens _ _ there; exact (untoken p i same).elim

/-! ## What a step leaves idle -/

/-- **A step makes only the scope occurrence its item stood in idle.** -/
theorem idle_back (formed : WellFormed ctx.program s) (formed' : WellFormed ctx.program t) (drained : s.batchTokens = []) {σ : ScopeOccurrenceId}
    (tokens : ∀ (key : UnitKey) token, s.queuedTokens[key]? = some token → t.queuedTokens[key]? = some token ∨ token.busyScope = σ) (scopes : ∀ (y : ScopeOccurrenceId) entry, s.scopeMap[y]? = some entry → t.scopeMap[y]? = some entry)
    (records : ∀ (id : OccurrenceId) o, s.occurrenceMap[id]? = some o → t.occurrenceMap[id]? = some o) (items : t.openItems = s.openItems) (slots : t.slots = s.slots) {x : ScopeOccurrenceId} (stood : ∃ entry, s.scopeMap[x]? = some entry)
    (other : x ≠ σ) (idle : ∃ entry ∈ idleChecks t, entry.id = x) : ∃ entry ∈ idleChecks s, entry.id = x := by
  obtain ⟨entry, found⟩ := stood
  obtain ⟨last, inside, named⟩ := idle
  obtain ⟨⟨e, there⟩, rootless, free⟩ := idle_free formed' ⟨last, inside, named⟩
  rw [Laws.Step.idleChecks_eq] at inside
  obtain ⟨member, holds⟩ := List.mem_filter.mp inside
  obtain ⟨key, at_⟩ := mem_scopeList.mp member
  have same : last = entry := by
    have keyed := formed'.distinct.scopesKeyed _ _ at_
    rw [← keyed, named, scopes x entry found] at at_; exact (Option.some.inj at_).symm
  subst same
  refine ⟨last, ?_, named⟩
  rw [Laws.Step.idleChecks_eq]
  refine List.mem_filter.mpr ⟨mem_scopeList.mpr ⟨_, found⟩, ?_⟩
  simp only [Bool.and_eq_true] at holds ⊢
  refine ⟨⟨holds.1.1, ?_⟩, holds.2⟩
  rw [named, Laws.State.idle_busyScopes formed.busy, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem]
  refine fun busy => free ?_
  rw [busyScopes_eq] at busy ⊢
  simp only [List.mem_append] at busy ⊢
  rcases busy with (((busy | busy) | busy) | busy) | busy
  · obtain ⟨token, inside, rfl⟩ := List.mem_map.mp busy
    unfold allQueuedTokens at inside
    rw [drained, List.append_nil] at inside
    obtain ⟨key, found⟩ := Laws.State.mem_values.mp inside
    rcases tokens key token found with there | gone
    · exact .inl (.inl (.inl (.inl (List.mem_map.mpr ⟨token, List.mem_append_left _ (Laws.State.mem_values.mpr ⟨key, there⟩), rfl⟩))))
    · exact (other gone).elim
  · exact .inl (.inl (.inl (.inr (items ▸ busy))))
  · obtain ⟨o, inside, rfl⟩ := List.mem_map.mp busy
    obtain ⟨inside, begun⟩ := List.mem_filter.mp inside
    obtain ⟨id, found⟩ := mem_occurrenceList.mp inside
    exact .inl (.inl (.inr (List.mem_map.mpr ⟨o, List.mem_filter.mpr ⟨mem_occurrenceList.mpr ⟨id, records _ _ found⟩, begun⟩, rfl⟩)))
  · obtain ⟨e, inside, up⟩ := List.mem_filterMap.mp busy
    obtain ⟨y, found⟩ := mem_scopeList.mp inside
    exact .inl (.inr (List.mem_filterMap.mpr ⟨e, mem_scopeList.mpr ⟨y, scopes _ _ found⟩, up⟩))
  · exact .inr (slots ▸ busy)

/-- A token's scope occurrence is busy, so not idle. -/
theorem token_busy {key : UnitKey} {token : Token} (formed : WellFormed ctx.program s) (found : s.queuedTokens[key]? = some token) : ¬ ∃ entry ∈ idleChecks s, entry.id = token.busyScope := fun idle =>
  (idle_free formed idle).2.2 (by rw [busyScopes_eq]; simp only [List.mem_append]; exact .inl (.inl (.inl (.inl (List.mem_map.mpr ⟨token, List.mem_append_left _ (Laws.State.mem_values.mpr ⟨key, found⟩), rfl⟩)))))

/-! ## An element run through in one unit -/

/-- **What the program says of an element a path runs through**: it waits for nothing, closes no split and ends no scope; its tokens go on at its level; where
it leaves by several flows it is a split that lies in no Sub-Process `R` names. All of it is a program's, none a state's. -/
structure Passing (ctx : Ctx) (R : ElementId → Prop) (e : ElementId) (element : Element) (flows : List FlowId) : Prop where
  declared : ctx.program.element? e = some element
  unawaited : ¬ AwaitsStimulus element
  unjoined : ∀ source, ¬ SplitClosing ctx.program source (some e)
  quiet : ¬ K5bAccuracy.Terminates ctx e
  onward : ∀ flow ∈ flows, ∀ target, Targets ctx.program flow target → Continuing ctx.program element target ∧ target.header.parent = element.header.parent
  ends : flows = [] → (∀ target, ¬ Continuing ctx.program element target) ∧ ¬ Handler element
  splits : flows.length ≤ 1 ∨ Laws.Flow.Forks ctx.program e ∧ flows.Nodup ∧ (∀ flow ∈ flows, Laws.Flow.Leaving ctx.program e flow) ∧ (∀ id, Laws.Flow.Leaving ctx.program e id → ∃ flow ∈ ctx.program.flows, flow.id = id ∧ flow.source = e) ∧
    ∀ origin, Laws.Flow.OriginOf ctx.program e origin → ∀ sub, R sub → ¬ Laws.Flow.Encloses ctx.program origin.header.id sub

/-- **The state's facts are kept** by a unit that runs an element through. -/
theorem Flat.passes (flat : Flat ctx R s) {flows : List FlowId} {e : ElementId} {element : Element} (passing : Passing ctx R e element flows) {σ : ScopeOccurrenceId} {source : Option FlowSource} (whole : Whole ctx t)
    (passed : K5bThroughs.Passed v (flows.map (Token.flow · σ source)) s t) (shaped : (∃ (p : UnitKey) (i : Nat), v = p.tokenUnit i) ∨ ∃ (p : UnitKey) (i : Nat), v = p.signalUnit i)
    (level : ∀ entry, s.scopeMap[σ]? = some entry → σ ≠ State.root → element.header.parent = entry.element) : Flat ctx R t := by
  obtain ⟨scopes, records, items, slots, marks, _, tokens, signals, ran, compact, quiet, running, _⟩ := passed
  have either : ∀ (key : UnitKey) token, t.queuedTokens[key]? = some token → (∃ i flow, flow ∈ flows ∧ key = v.tokenUnit i ∧ token = .flow flow σ source) ∨ s.queuedTokens[key]? = some token := fun key token found => by
    rw [tokens] at found
    rcases K5bSolo.inserted_tokens _ found with old | ⟨i, inside, same⟩
    · rw [Std.ExtTreeMap.getElem?_erase] at old
      split at old
      · cases old
      · exact .inr old
    · have at_i := List.mem_zipIdx_iff_getElem?.mp inside
      obtain ⟨flow, among, made⟩ := List.mem_map.mp (List.mem_of_getElem? at_i)
      exact .inl ⟨i, flow, among, same, made.symm⟩
  have fewer : ∀ (key : UnitKey) signal, t.queuedSignals[key]? = some signal → s.queuedSignals[key]? = some signal := fun key signal found => by
    rw [signals, Std.ExtTreeMap.getElem?_erase] at found
    split at found
    · cases found
    · exact found
  refine ⟨whole, ⟨whole.mixed.placed.1, compact, quiet, running⟩, slots ▸ flat.unlooped, slots ▸ flat.runless, slots ▸ flat.unretained, slots ▸ flat.unheld, slots ▸ flat.unparked, marks ▸ flat.unmarked, items ▸ flat.itemless, records ▸ flat.begun, fun key token found => ?_,
    fun key signal found => flat.signals _ _ (fewer _ _ found), fun x entry w found rootless keyed => ?_, by rw [scopes, records]; exact flat.rooms, by rw [scopes, items]; exact flat.unhosted, fun key flow scope source' found target lands entry stands rootless => ?_,
    fun key request found => by rw [scopes]; exact flat.starts _ _ (fewer _ _ found), fun key request found => by rw [scopes]; exact flat.stands _ _ (fewer _ _ found), by rw [scopes]; exact flat.sole⟩
  · rcases either _ _ found with ⟨i, _, _, same, _⟩ | old
    · exact ⟨v, i, same⟩
    · exact flat.tokens _ _ old
  · rw [scopes] at found
    obtain ⟨-, noToken, noSignal, -⟩ := idleUnit_other (ctx := ctx) keyed
    rw [ran w (fun same => shaped.elim (fun ⟨p, i, is_⟩ => noToken p i (same.trans is_)) fun ⟨p, i, is_⟩ => noSignal p i (same.trans is_))]
    exact flat.unrun x entry w found rootless keyed
  · rw [scopes] at stands
    rcases either _ _ found with ⟨i, flow', among, _, same⟩ | old
    · cases same
      exact (passing.onward _ among _ lands).2.trans (level _ stands rootless)
    · exact flat.level _ _ _ _ old _ lands _ stands rootless

/-- A walk that begins such an element goes on past it. -/
theorem Passing.unstopped {e : ElementId} {element : Element} {flows : List FlowId} (passing : Passing ctx R e element flows) {unit : WorkUnit} (ascends : Ascends ctx.program R unit) : ¬ Stops unit.walk element := fun stops => by
  rcases ascends.stops _ stops.1 with waits | ⟨source, closes⟩
  · exact passing.unawaited waits
  · rw [Laws.IL.element?_header passing.declared] at closes; exact passing.unjoined source closes

/-- A split's branch is such a walk. -/
theorem branch_ascends {e : ElementId} {closing : Option ElementId} (closes : SplitClosing program e closing) (outside : ∀ origin, Laws.Flow.OriginOf program e origin → ∀ sub, R sub → ¬ Laws.Flow.Encloses program origin.header.id sub) (flow : FlowId) :
    Ascends program R (Laws.Flow.branch program e closing flow) :=
  ⟨rfl, fun sub named ⟨origin, from_, inside⟩ => outside origin from_ sub named inside, fun element stops => by
    rcases stops with waits | same
    · exact .inl waits
    · exact .inr ⟨e, same ▸ closes⟩⟩

/-- A split as a fan-out, by what a birth asks of it. -/
theorem split_fan {e : ElementId} {flows : List FlowId} (forks : Laws.Flow.Forks program e) (leaving : ∀ flow ∈ flows, Laws.Flow.Leaving program e flow) (resolved : ∀ id, Laws.Flow.Leaving program e id → ∃ flow ∈ program.flows, flow.id = id ∧ flow.source = e)
    (outside : ∀ origin, Laws.Flow.OriginOf program e origin → ∀ sub, R sub → ¬ Laws.Flow.Encloses program origin.header.id sub) :
    ∃ fan : FanOut program, (∀ flow ∈ flows, fan.tags (.flow flow)) ∧ (∀ p q, ¬ fan.ordered p q) ∧
      ∀ flow tag, ∃ unit : WorkUnit, fan.arm (.flow flow) tag = unit.account program ∧ Ascends program R unit ∧ ∀ target, Targets program flow target → Shared program unit (.enters target) := by
  obtain ⟨closing, closes⟩ := K5bBorn.closing_exists program e
  exact ⟨splitFan program e closing forks closes resolved, fun flow inside => leaving flow inside, fun _ _ no => no, fun flow _ => ⟨_, rfl, branch_ascends closes outside flow, fun target lands => .start ⟨target, lands, rfl⟩⟩⟩

/-- What such a unit leaves waiting anew. -/
def Born (v : UnitKey) (flows : List FlowId) (σ : ScopeOccurrenceId) (y : Item) : Prop := (∃ i flow, flows[i]? = some flow ∧ y = .token (v.tokenUnit i)) ∨ flows = [] ∧ y = .idle σ

/-- What the lineage asks of a unit that runs an element through, but how its tokens part. -/
structure Shifts (program : Program) (R : ElementId → Prop) (v : UnitKey) (flows : List FlowId) (σ : ScopeOccurrenceId) (source : Option FlowSource) (x : Item) (s t : State) : Prop where
  gone : ¬ Live t x
  old : ∀ y, Live t y → ¬ Born v flows σ y → Live s y ∧ ∀ unit, Meets program s unit y → Meets program t unit y
  descends : ∀ y, Live t y → Born v flows σ y → ∀ unit, Ascends program R unit → Meets program s unit x → Meets program t unit y
  born : ∀ i token, t.queuedTokens[v.tokenUnit i]? = some token → ∃ flow, flows[i]? = some flow ∧ token = .flow flow σ source

/-- **A unit that runs an element through hands its item on**: to its tokens, or where it leaves none, to the scope occurrence it leaves idle. -/
theorem Flat.shifts (flat : Flat ctx R s) (flat' : Flat ctx R t) (modelled : Modelled ctx R) {flows : List FlowId} {e : ElementId} {element : Element} (passing : Passing ctx R e element flows) {σ : ScopeOccurrenceId} {source : Option FlowSource}
    (passed : K5bThroughs.Passed v (flows.map (Token.flow · σ source)) s t) (level : ∀ entry, s.scopeMap[σ]? = some entry → σ ≠ State.root → element.header.parent = entry.element) {x : Item} (own : x = .token v ∨ x = .signal v)
    (live : Live s x) (tokenAt : ∀ token, s.queuedTokens[v]? = some token → token.busyScope = σ) (beginAt : ∀ request, s.queuedSignals[v]? = some (.begin request) → request.scope = σ)
    (alone : x = .signal v → s.queuedTokens[v]? = none) (alone' : x = .token v → s.queuedSignals[v]? = none) (unran : s.transitions.contains v = false) (unseeded : v ≠ .ofRoot .seed) (enters : ∀ unit, Meets ctx.program s unit x → Shared ctx.program unit (.enters element)) :
    Shifts ctx.program R v flows σ source x s t := by
  have fresh : ∀ i, s.queuedTokens[v.tokenUnit i]? = none := fun i => by
    cases found : s.queuedTokens[v.tokenUnit i]? with
    | none => rfl
    | some _ =>
      have hung := flat.whole.mixed.rooted.tokens _ (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl))
      exact ((hung v _ rfl).elim (fun ran => by rw [unran] at ran; cases ran) unseeded).elim
  have either : ∀ (key : UnitKey) token, t.queuedTokens[key]? = some token → (∃ i flow, flows[i]? = some flow ∧ key = v.tokenUnit i ∧ token = .flow flow σ source) ∨ s.queuedTokens[key]? = some token ∧ key ≠ v := fun key token found => by
    rw [passed.tokens] at found
    rcases K5bSolo.inserted_tokens _ found with old | ⟨i, inside, same⟩
    · rw [Std.ExtTreeMap.getElem?_erase] at old
      split at old
      · cases old
      · rename_i other; exact .inr ⟨old, fun is_ => other (by simp [is_])⟩
    · have at_i := List.mem_zipIdx_iff_getElem?.mp inside
      rw [List.getElem?_map] at at_i
      obtain ⟨flow, taken, made⟩ := Option.map_eq_some_iff.mp at_i
      exact .inl ⟨i, flow, taken, same, made.symm⟩
  have keeps : ∀ (key : UnitKey) token, s.queuedTokens[key]? = some token → key ≠ v → t.queuedTokens[key]? = some token := fun key token found other => by
    rw [passed.tokens]
    refine ((inserted_getElem? (fun x : Token × Nat => v.tokenUnit x.2) (·.1) _ (m := s.queuedTokens.erase v) (m' := s.queuedTokens.erase v)).2 fun x _ same => ?_).trans ?_
    · rw [← same, fresh] at found; cases found
    · rw [Std.ExtTreeMap.getElem?_erase, ite_eq_right (fun eq => other (Std.LawfulEqCmp.eq_of_compare eq).symm)]; exact found
  have fewer : ∀ (key : UnitKey) signal, t.queuedSignals[key]? = some signal ↔ s.queuedSignals[key]? = some signal ∧ key ≠ v := fun key signal => by rw [passed.signals]; exact K5bLines.erased
  have formed := flat.rest.formed
  have formed' := flat'.rest.formed
  -- What was idle, or is where a token of the unit's was the last.
  have rests : ∀ {y}, Live t (.idle y) → (flows = [] ∧ y = σ) ∨ y ≠ σ ∧ Live s (.idle y) := fun {y} ⟨idle, clear⟩ => by
    by_cases here : y = σ
    · subst here
      refine .inl ⟨?_, rfl⟩
      cases flows with
      | nil => rfl
      | cons flow rest =>
        have there : t.queuedTokens[v.tokenUnit 0]? = some (.flow flow y source) := by
          rw [passed.tokens]
          simp only [List.map_cons, List.zipIdx_cons, List.foldl_cons]
          refine ((inserted_getElem? (fun x : Token × Nat => v.tokenUnit x.2) (·.1) _ (m := (s.queuedTokens.erase v).insert (v.tokenUnit 0) (.flow flow y source)) (m' := ∅)).2 fun (token, i) inside same => ?_).trans Std.ExtTreeMap.getElem?_insert_self
          have after := (List.mem_zipIdx inside).1
          have zero := (Laws.State.UnitKey.tokenUnit_inj.mp same).2
          dsimp only at zero
          omega
        exact (token_busy formed' there idle).elim
    · refine .inr ⟨here, idle_back formed formed' (by have run := flat.rest.running; simp only [runningOf, Prod.mk.injEq] at run; exact run.2.2.1) (σ := σ) (fun key token found => ?_) (fun y e found => passed.scopes ▸ found) (fun id o found => passed.records ▸ found) passed.items passed.slots
        (passed.scopes ▸ (idle_free formed' idle).1) here idle, fun key request found => ?_⟩
      · by_cases same : key = v
        · subst same; exact .inr (tokenAt _ found)
        · exact .inl (keeps _ _ found same)
      · by_cases same : key = v
        · subst same; rw [beginAt _ found]; exact fun is_ => here is_.symm
        · exact clear _ _ ((fewer _ _).mpr ⟨found, same⟩)
  have reached : ∀ {unit}, Ascends ctx.program R unit → Meets ctx.program s unit x → ∀ flow ∈ flows, ∀ target, Targets ctx.program flow target → Shared ctx.program unit (.enters target) := fun ascends meets flow among target lands =>
    .enters (enters _ meets) (.inr (.inr ⟨passing.unstopped ascends, .inl (.blind (.next (passing.onward flow among target lands).1))⟩))
  have old : ∀ y, Live t y → ¬ Born v flows σ y → Live s y ∧ ∀ unit, Meets ctx.program s unit y → Meets ctx.program t unit y := fun y there new => by
    cases y with
    | parked => exact there.elim
    | token key =>
      obtain ⟨token, found⟩ := there
      rcases either _ _ found with ⟨i, flow, at_i, rfl, _⟩ | ⟨was, _⟩
      · exact (new (.inl ⟨i, flow, at_i, rfl⟩)).elim
      · exact ⟨⟨token, was⟩, fun unit ⟨flow, scope, src, at_, reached⟩ => ⟨flow, scope, src, by rw [found, ← was]; exact at_, reached⟩⟩
    | signal key =>
      obtain ⟨signal, found⟩ := there
      have was := ((fewer _ _).mp found).1
      exact ⟨⟨signal, was⟩, fun unit ⟨request, el, at_, reached⟩ => ⟨request, el, by rw [found, ← was]; exact at_, reached⟩⟩
    | idle y =>
      rcases rests there with ⟨none_, same⟩ | ⟨_, was⟩
      · exact (new (.inr ⟨none_, by rw [same]⟩)).elim
      · exact ⟨was, fun unit ⟨entry, id, el, at_, more⟩ => ⟨entry, id, el, passed.scopes ▸ at_, more⟩⟩
  have gone : ¬ Live t x := fun still => by
    rcases own with rfl | rfl
    · obtain ⟨token, found⟩ := still
      rcases either _ _ found with ⟨i, _, _, same, _⟩ | ⟨_, no⟩
      · have := congrArg (fun k : UnitKey => k.path.length) same; simp [UnitKey.tokenUnit] at this
      · exact no rfl
    · obtain ⟨signal, found⟩ := still; exact ((fewer _ _).mp found).2 rfl
  have descends : ∀ y, Live t y → Born v flows σ y → ∀ unit, Ascends ctx.program R unit → Meets ctx.program s unit x → Meets ctx.program t unit y := fun y there new unit ascends meets => by
    rcases new with ⟨i, flow, at_i, rfl⟩ | ⟨none_, rfl⟩
    · obtain ⟨token, found⟩ := there
      rcases either _ _ found with ⟨j, flow', at_j, same, rfl⟩ | ⟨was, _⟩
      · exact ⟨flow', _, _, found, reached ascends meets flow' (List.mem_of_getElem? at_j)⟩
      · rw [fresh] at was; cases was
    · obtain ⟨⟨entry, found⟩, rootless, -⟩ := idle_free formed' there.1
      obtain ⟨-, -, o, -, record, named, room, role, continues⟩ := flat'.rooms _ entry found rootless
      obtain ⟨header, payload, _, _, _, model⟩ := modelled o room (flat'.begun _ _ record) role continues
      refine ⟨entry, o.element, _, found, named, model.declared, .enters (enters _ meets) (.inr (.inr ⟨passing.unstopped ascends, .inl (.blind (.parent ascends.ascends (passing.ends none_).1 (passing.ends none_).2 ?_ (ascends.into _ room) model.declared))⟩))⟩
      exact (level entry (passed.scopes ▸ found) rootless).trans named
  refine ⟨gone, old, descends, fun i token found => ?_⟩
  rcases either _ _ found with ⟨j, flow, at_j, same, made⟩ | ⟨was, _⟩
  · cases (Laws.State.UnitKey.tokenUnit_inj.mp same).2; exact ⟨flow, at_j, made⟩
  · rw [fresh] at was; cases was

/-- **It carries the lineage**: each of its tokens takes the item's with its own branch, where there are several. -/
theorem Lined.passes {flows : List FlowId} {e : ElementId} {element : Element} (passing : Passing ctx R e element flows) {σ : ScopeOccurrenceId} {source : Option FlowSource} {x : Item} (shifts : Shifts ctx.program R v flows σ source x s t) (live : Live s x)
    {g : Lineage ctx.program} (lined : Lined ctx.program R s g) : ∃ g', Lined ctx.program R t g' := by
  obtain ⟨gone, old, descends, fresh⟩ := shifts
  rcases passing.splits with few | ⟨forks, once, leaving, resolved, outside⟩
  · refine lined.carried (born := Born v flows σ) (ext := fun _ => []) live gone old descends (fun _ _ no => nomatch no) fun y z _ _ one two other _ => (other ?_).elim
    rcases one with ⟨i, _, at_i, rfl⟩ | ⟨none_, rfl⟩ <;> rcases two with ⟨j, _, at_j, rfl⟩ | ⟨none', rfl⟩
    · have a := (List.getElem?_eq_some_iff.mp at_i).1; have b := (List.getElem?_eq_some_iff.mp at_j).1
      rw [show i = j by omega]
    · rw [none'] at at_i; cases at_i
    · rw [none_] at at_j; cases at_j
    · rfl
  · obtain ⟨fan, tags, unordered, arms⟩ := split_fan forks leaving resolved outside
    refine lined.carried (born := Born v flows σ) (ext := K5bBorn.branchOf fan v t) live gone old descends (fun y a inside p q => by rw [K5bBorn.branchOf_fan inside]; exact unordered p q) fun y z there there' one two other lu => ?_
    have token : ∀ {y}, Live t y → Born v flows σ y → (∃ z, Born v flows σ z ∧ z ≠ y ∧ Live t z) → ∃ i flow, flows[i]? = some flow ∧ y = .token (v.tokenUnit i) ∧ t.queuedTokens[v.tokenUnit i]? = some (.flow flow σ source) := fun {y} there new ⟨z, more, apart, _⟩ => by
      rcases new with ⟨i, flow, at_i, rfl⟩ | ⟨none_, rfl⟩
      · obtain ⟨token, found⟩ := there
        obtain ⟨flow', at_, rfl⟩ := fresh i token found
        exact ⟨i, flow', at_, rfl, found⟩
      · rcases more with ⟨i, flow, at_i, _⟩ | ⟨_, same⟩
        · rw [none_] at at_i; cases at_i
        · exact (apart same).elim
    obtain ⟨i, flow, at_i, rfl, found⟩ := token there one ⟨z, two, other.symm, there'⟩
    obtain ⟨j, flow', at_j, rfl, found'⟩ := token there' two ⟨_, one, other, there⟩
    have distinct : flow ≠ flow' := fun same => by
      subst same
      exact other (by rw [(List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp at_i).1 once).mp (at_i.trans at_j.symm)])
    have tagged : ∀ {i flow}, flows[i]? = some flow → fan.tags (.flow flow) := fun at_ => tags _ (List.mem_of_getElem? at_)
    refine ⟨⟨fan, v, .flow flow, tagged at_i⟩, ⟨fan, v, .flow flow', tagged at_j⟩, ⟨⟨rfl, rfl, fun same => distinct (Tag.flow.inj same)⟩, lu, ⟨[], ?_⟩, [], ?_⟩, ?_, ?_⟩
    · simp only [K5bBorn.branchOf, found]; exact congrArg (lu ++ ·) (dite_eq_left (tagged at_i))
    · simp only [K5bBorn.branchOf, found']; exact congrArg (lu ++ ·) (dite_eq_left (tagged at_j))
    · obtain ⟨unit, same, ascends, starts⟩ := arms flow (.flow flow')
      exact ⟨unit, same, ascends, flow, _, _, found, starts⟩
    · obtain ⟨unit, same, ascends, starts⟩ := arms flow' (.flow flow)
      exact ⟨unit, same, ascends, flow', _, _, found', starts⟩

/-! ## A Sub-Process entered -/

/-- What the program says of a Sub-Process a path enters. -/
structure Nesting (ctx : Ctx) (R : ElementId → Prop) (sub : ElementId) (header : Header) (payload : ScopePayload) (start : ElementId) (type_ : String) : Prop where
  plain : K5bInner.PlainScope ctx sub header payload start
  typed : ctx.program.sourceType? sub = some type_
  unmarked : (ctx.program.element? sub).any (·.jobBefore) = false
  room : R sub
  child : ∃ element, ctx.program.element? start = some element ∧ Laws.Flow.EnteredChildren ctx.program sub element

open K5bInner in
theorem nest_marks (wired : Wired ctx) {sub start : ElementId} {header : Header} {payload : ScopePayload} {type_ : String} (nesting : Nesting ctx R sub header payload start type_) {flow : FlowId} {scope : ScopeOccurrenceId} {source : Option FlowSource}
    (target : ctx.program.target? flow = some sub) (unseeded : v ≠ .ofRoot .seed) (start_ : K5bArrived.ArriveStart ctx v flow scope source s) (ran : tokenUnit Registry.hooks ctx v (.flow flow scope source) s = .ok t) :
    t.interrupted = s.interrupted ∧ ∀ w : UnitKey, w ≠ v → t.transitions[w]? = s.transitions[w]? := by
  obtain ⟨_, same⟩ := nest_stages wired nesting.plain nesting.typed target nesting.unmarked unseeded s start_
  have whole_ : lift (tokenUnit Registry.hooks ctx v (.flow flow scope source)) s = .ok (t, ()) := lift_ok.mpr ran
  rw [same] at whole_
  simp only [andThen, Except.mapError, Except.ok.injEq, Prod.mk.injEq, and_true] at whole_
  subst whole_
  have shape : (nests sub start (begunTask v flow sub scope) (openedTask v flow sub scope type_ s).1).interrupted = s.interrupted ∧ (nests sub start (begunTask v flow sub scope) (openedTask v flow sub scope type_ s).1).transitions = s.transitions := by
    unfold nests; rw [recordOwned_nil]; simp [enterScope_eq, State.signal, openedTask, beginOccurrence_eq, takeToken_eq]
  refine ⟨.trans ?_ shape.1, fun w other => .trans ?_ (congrArg (·[w]?) shape.2)⟩
  · simp [K5bHosts.firesEnded, queueBatch_grouped_eq, Laws.Step.journalDraft_eq]
  · simp only [K5bHosts.firesEnded, queueBatch_grouped_eq, Laws.Step.journalDraft_eq]
    rw [Std.ExtTreeMap.getElem?_insert, ite_eq_right (fun same => other (Std.LawfulEqCmp.eq_of_compare same).symm)]

/-- What entering a Sub-Process leaves. -/
structure Nested (v : UnitKey) (scope : ScopeOccurrenceId) (sub start : ElementId) (host : Occurrence) (entry : ScopeOccurrence) (s t : State) : Prop where
  slots : t.slots = s.slots
  items : t.openItems = s.openItems
  tokens : t.queuedTokens = s.queuedTokens.erase v
  signals : t.queuedSignals = s.queuedSignals.insert (v.signalUnit 0) (K5bInner.inward sub start v scope)
  records : t.occurrenceMap = s.occurrenceMap.insert host.id host
  scopes : t.scopeMap = s.scopeMap.insert (scope.child sub (.fresh v 2)) entry
  marks : t.interrupted = s.interrupted
  ran : ∀ w : UnitKey, w ≠ v → t.transitions[w]? = s.transitions[w]?
  owns : entry.occurrence = some host.id
  element : entry.element = some sub
  uncalled : entry.calledInstance = none
  /-- The host and the scope occurrence are new. -/
  unhosted : s.occurrenceMap[host.id]? = none
  unentered : s.scopeMap[(scope.child sub (.fresh v 2) : ScopeOccurrenceId)]? = none
  host_ : host.element = sub ∧ host.begun = true ∧ host.role = .element ∧ host.continuation = .flow

/-- **The state's facts are kept** by the unit that enters a Sub-Process. -/
theorem Flat.nests (flat : Flat ctx R s) {sub start : ElementId} {header : Header} {payload : ScopePayload} {type_ : String} (nesting : Nesting ctx R sub header payload start type_) {scope : ScopeOccurrenceId} {host : Occurrence} {entry : ScopeOccurrence}
    (whole : Whole ctx t) (rest : Rested ctx.program t) (nested : Nested v scope sub start host entry s t) (unran : s.transitions.contains v = false) (unseeded : v ≠ .ofRoot .seed) (shaped : ∃ (p : UnitKey) (i : Nat), v = p.tokenUnit i) : Flat ctx R t := by
  obtain ⟨slots, items, tokens, signals, records, scopes, marks, ran, owns, element, uncalled, unhosted, unentered, atHost, begun, role, continues⟩ := nested
  have formed := flat.rest.formed
  obtain ⟨p, i, rfl⟩ := shaped
  generalize known : (scope.child sub (.fresh (p.tokenUnit i) 2) : ScopeOccurrenceId) = x at scopes unentered
  have keyed : UnitKey.idleUnit? x = some ((p.tokenUnit i).push (.idle 2)) := by subst known; unfold UnitKey.idleUnit?; simp
  have rootless : x ≠ State.root := by subst known; intro same; have := congrArg (·.segments.length) same; simp [State.root] at this
  have at_ : ∀ (y : ScopeOccurrenceId) e, t.scopeMap[y]? = some e → (y = x ∧ e = entry) ∨ y ≠ x ∧ s.scopeMap[y]? = some e := fun y e found => by
    rw [scopes, Std.ExtTreeMap.getElem?_insert] at found
    split at found
    · rename_i same; cases found; exact .inl ⟨(Std.LawfulEqCmp.eq_of_compare same).symm, rfl⟩
    · rename_i other; exact .inr ⟨fun same => other (by simp [same]), found⟩
  have fewer : ∀ (key : UnitKey) token, t.queuedTokens[key]? = some token → s.queuedTokens[key]? = some token := fun key token found => by
    rw [tokens, Std.ExtTreeMap.getElem?_erase] at found
    split at found
    · cases found
    · exact found
  have either : ∀ (key : UnitKey) signal, t.queuedSignals[key]? = some signal → (key = (p.tokenUnit i).signalUnit 0 ∧ signal = K5bInner.inward sub start (p.tokenUnit i) scope) ∨ s.queuedSignals[key]? = some signal := fun key signal found => by
    rw [signals] at found
    exact (K5bLines.inserted.mp found).imp id And.right
  have hostless : ∀ {o : Occurrence}, o ∈ occurrenceList s.occurrenceMap → o.id ≠ host.id := fun {o} inside same => by
    obtain ⟨k, found⟩ := mem_occurrenceList.mp inside
    rw [← formed.distinct.occurrencesKeyed _ _ found, same, unhosted] at found; cases found
  have ownerless : ∀ (y : ScopeOccurrenceId) e, s.scopeMap[y]? = some e → e.occurrence ≠ some host.id := fun y e found named => by
    obtain ⟨o, inside, same, _⟩ := formed.owned.scopeOwners e (mem_scopeList.mpr ⟨y, found⟩) _ named
    exact hostless inside same
  refine ⟨whole, rest, slots ▸ flat.unlooped, slots ▸ flat.runless, slots ▸ flat.unretained, slots ▸ flat.unheld, slots ▸ flat.unparked, marks ▸ flat.unmarked, items ▸ flat.itemless, fun id o found => ?_, fun key token found => flat.tokens _ _ (fewer _ _ found),
    fun key signal found => ?_, fun y e w found other keyed' => ?_, fun y e found other => ?_, fun y e h found named => ?_, fun key flow σ source found target lands e stands other => ?_, fun key request found el declared e stands other => ?_, fun key request found => ?_, fun y z e e' h found found' named named' => ?_⟩
  · rw [records, Std.ExtTreeMap.getElem?_insert] at found
    split at found
    · cases found; exact begun
    · exact flat.begun _ _ found
  · rcases either _ _ found with ⟨rfl, _⟩ | old
    · exact ⟨_, _, rfl⟩
    · exact flat.signals _ _ old
  · obtain ⟨-, noToken, -, -⟩ := idleUnit_other (ctx := ctx) keyed'
    rw [ran w (noToken p i)]
    rcases at_ _ _ found with ⟨rfl, _⟩ | ⟨_, old⟩
    · rw [keyed] at keyed'; cases keyed'
      cases done : s.transitions[(p.tokenUnit i).push (.idle 2)]? with
      | none => rfl
      | some _ =>
        have hung := flat.whole.mixed.rooted.ran _ (.inl (by rw [Std.ExtTreeMap.contains_eq_isSome_getElem?, done]; rfl))
        exact ((hung _ _ rfl).elim (fun ran => by rw [unran] at ran; cases ran) unseeded).elim
    · exact flat.unrun _ _ _ old other keyed'
  · rcases at_ _ _ found with ⟨rfl, rfl⟩ | ⟨_, old⟩
    · exact ⟨by rw [keyed]; rfl, uncalled, host, owns, by rw [records]; simp, atHost ▸ element, atHost ▸ nesting.room, role, continues⟩
    · obtain ⟨a, b, o, c, d, more⟩ := flat.rooms _ _ old other
      refine ⟨a, b, o, c, ?_, more⟩
      rw [records, Std.ExtTreeMap.getElem?_insert, ite_eq_right (fun same => ?_)]
      · exact d
      · rw [Std.LawfulEqCmp.eq_of_compare same, d] at unhosted; cases unhosted
  · rw [items]
    rcases at_ _ _ found with ⟨rfl, rfl⟩ | ⟨_, old⟩
    · cases owns.symm.trans named
      intro item inside
      obtain ⟨one, among, same, _⟩ := formed.owned.itemOccurrences item inside
      exact ⟨fun is_ => hostless among (same.trans is_), fun hangs => by
        obtain ⟨other, among, same, _⟩ := formed.owned.attachments item inside _ hangs
        exact hostless among same⟩
    · exact flat.unhosted _ _ _ old named
  · have was := fewer _ _ found
    rcases at_ _ _ stands with ⟨rfl, _⟩ | ⟨_, old⟩
    · have := formed.owned.tokenScopes _ (List.mem_append_left _ (Laws.State.mem_values.mpr ⟨key, was⟩))
      obtain ⟨e', inside, same⟩ := List.mem_map.mp this
      obtain ⟨k, there⟩ := mem_scopeList.mp inside
      rw [← formed.distinct.scopesKeyed _ _ there, same] at there
      change s.scopeMap[σ]? = some e' at there
      rw [unentered] at there; cases there
    · exact flat.level _ _ _ _ was _ lands _ old other
  · rcases either _ _ found with ⟨_, same⟩ | old
    · cases same
      obtain ⟨el', declared', child⟩ := nesting.child
      cases declared.symm.trans declared'
      rcases at_ _ _ stands with ⟨_, rfl⟩ | ⟨no, _⟩
      · rw [element]; exact Laws.IL.children_parent child.1
      · exact (no known).elim
    · obtain ⟨_, e', there⟩ := flat.stands _ _ old
      rcases at_ _ _ stands with ⟨same, _⟩ | ⟨_, was⟩
      · rw [same, unentered] at there; cases there
      · exact flat.starts _ _ old _ declared _ was other
  · rcases either _ _ found with ⟨_, same⟩ | old
    · cases same; dsimp only; rw [known]; exact ⟨rootless, entry, by rw [scopes]; simp⟩
    · obtain ⟨other, e', there⟩ := flat.stands _ _ old
      refine ⟨other, e', ?_⟩
      rw [scopes, Std.ExtTreeMap.getElem?_insert, ite_eq_right (fun same => ?_)]
      · exact there
      · rw [← Std.LawfulEqCmp.eq_of_compare same, unentered] at there; cases there
  · rcases at_ _ _ found with ⟨rfl, rfl⟩ | ⟨_, old⟩ <;> rcases at_ _ _ found' with ⟨rfl, rfl⟩ | ⟨_, old'⟩
    · rfl
    · cases owns.symm.trans named; exact (ownerless _ _ old' named').elim
    · cases owns.symm.trans named'; exact (ownerless _ _ old named).elim
    · exact flat.sole _ _ _ _ _ old old' named named'

/-- **The unit that enters a Sub-Process carries the lineage**: its start's begin takes the token's. The scope occurrence it enters is not idle, for that
begin waits in it. -/
theorem Lined.nests (flat : Flat ctx R s) (flat' : Flat ctx R t) {sub start : ElementId} {header : Header} {payload : ScopePayload} {type_ : String} (nesting : Nesting ctx R sub header payload start type_) {flow : FlowId} {scope : ScopeOccurrenceId} {source : Option FlowSource}
    {host : Occurrence} {entry : ScopeOccurrence} (nested : Nested v scope sub start host entry s t) (queued : s.queuedTokens[v]? = some (.flow flow scope source)) (target : ctx.program.target? flow = some sub) (unran : s.transitions.contains v = false) (unseeded : v ≠ .ofRoot .seed) {g : Lineage ctx.program} (lined : Lined ctx.program R s g) :
    ∃ g', Lined ctx.program R t g' := by
  obtain ⟨slots, items, tokens, signals, records, scopes, marks, ran, owns, element, uncalled, unhosted, unentered, atHost, begun, role, continues⟩ := nested
  have formed := flat.rest.formed
  have formed' := flat'.rest.formed
  have fewer : ∀ (key : UnitKey) token, t.queuedTokens[key]? = some token → s.queuedTokens[key]? = some token ∧ key ≠ v := fun key token found => by
    rw [tokens, Std.ExtTreeMap.getElem?_erase] at found
    split at found
    · cases found
    · rename_i other; exact ⟨found, fun same => other (by simp [same])⟩
  have more : ∀ (y : ScopeOccurrenceId) e, s.scopeMap[y]? = some e → t.scopeMap[y]? = some e := fun y e found => by
    rw [scopes, Std.ExtTreeMap.getElem?_insert, ite_eq_right (fun same => ?_)]
    · exact found
    · rw [← Std.LawfulEqCmp.eq_of_compare same, unentered] at found; cases found
  have waits : t.queuedSignals[v.signalUnit 0]? = some (K5bInner.inward sub start v scope) := by rw [signals]; simp
  have unsignalled : s.queuedSignals[v.signalUnit 0]? = none := by
    cases found : s.queuedSignals[v.signalUnit 0]? with
    | none => rfl
    | some _ =>
      have hung := flat.whole.mixed.rooted.signals _ (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl))
      exact ((hung v _ rfl).elim (fun ran => by rw [unran] at ran; cases ran) unseeded).elim
  refine lined.carried (x := .token v) (born := (· = .signal (v.signalUnit 0))) (ext := fun _ => []) ⟨_, queued⟩ (fun ⟨_, still⟩ => (fewer _ _ still).2 rfl) (fun y there other => ?_) (fun y there is_ unit ascends meets => ?_)
    (fun _ _ no => nomatch no) fun y z _ _ one two other _ => (other (one.trans two.symm)).elim
  · cases y with
    | parked => exact there.elim
    | token key =>
      obtain ⟨token, found⟩ := there
      have was := (fewer _ _ found).1
      exact ⟨⟨token, was⟩, fun unit ⟨flow, scope, src, at_, reached⟩ => ⟨flow, scope, src, by rw [found, ← was]; exact at_, reached⟩⟩
    | signal key =>
      obtain ⟨signal, found⟩ := there
      have was : s.queuedSignals[key]? = some signal := by
        rw [signals] at found
        exact ((K5bLines.inserted.mp found).resolve_left fun both => other (by rw [both.1])).2
      exact ⟨⟨signal, was⟩, fun unit ⟨request, el, at_, reached⟩ => ⟨request, el, by rw [found, ← was]; exact at_, reached⟩⟩
    | idle y =>
      obtain ⟨idle, clear⟩ := there
      obtain ⟨⟨e, found⟩, rootless, free⟩ := idle_free formed' idle
      have new : scope.child sub (.fresh v 2) ≠ y := clear _ _ waits
      have old : s.scopeMap[y]? = some e := by
        rw [scopes, Std.ExtTreeMap.getElem?_insert, ite_eq_right (fun same => new (Std.LawfulEqCmp.eq_of_compare same))] at found; exact found
      have apart : y ≠ scope := fun same => free (by
        subst same
        have there : t.scopeMap[(y.child sub (.fresh v 2) : ScopeOccurrenceId)]? = some entry := by rw [scopes]; simp
        have named := formed'.distinct.scopesKeyed _ _ there
        rw [busyScopes_eq]; simp only [List.mem_append]
        exact .inl (.inr (List.mem_filterMap.mpr ⟨entry, mem_scopeList.mpr ⟨_, there⟩, by rw [ScopeOccurrence.parent_eq, named]; simp⟩)))
      refine ⟨⟨idle_back formed formed' (by have run := flat.rest.running; simp only [runningOf, Prod.mk.injEq] at run; exact run.2.2.1) (σ := scope) (fun key token at_ => ?_) more (fun id o at_ => ?_) items slots ⟨e, old⟩ apart idle, fun key request at_ => ?_⟩,
        fun unit ⟨e', id, el, at_, rest⟩ => ⟨e', id, el, more _ _ at_, rest⟩⟩
      · by_cases same : key = v
        · subst same; rw [queued] at at_; cases at_; exact .inr rfl
        · refine .inl ?_
          rw [tokens, Std.ExtTreeMap.getElem?_erase, ite_eq_right (fun eq => same (Std.LawfulEqCmp.eq_of_compare eq).symm)]; exact at_
      · rw [records, Std.ExtTreeMap.getElem?_insert, ite_eq_right (fun same => ?_)]
        · exact at_
        · rw [← Std.LawfulEqCmp.eq_of_compare same, unhosted] at at_; cases at_
      · refine clear key request ?_
        rw [signals]
        exact K5bLines.inserted.mpr (.inr ⟨fun same => (by rw [same, unsignalled] at at_; cases at_), at_⟩)
  · subst is_
    obtain ⟨flow', scope', source', at_, reached⟩ := meets
    rw [queued] at at_; cases at_
    obtain ⟨el, declared, child⟩ := nesting.child
    refine ⟨_, el, waits, declared, .enters (reached _ ⟨sub, target, nesting.plain.declared⟩) (.inl ⟨.child (header := header) (payload := payload) rfl ?_, rfl⟩)⟩
    rw [show header.id = sub from Laws.IL.element?_header nesting.plain.declared]; exact child

/-! ## The path -/

/-- **A step of the path**: a token or a queued begin that runs one element through, or a token that enters a Sub-Process. Beside what waits and that the
unit ran, each names facts of the program alone. -/
inductive Walks (ctx : Ctx) (R : ElementId → Prop) (s t : State) : Prop
  | token {v : UnitKey} {flow : FlowId} {scope : ScopeOccurrenceId} {source : Option FlowSource} {e : ElementId} {element : Element} {type_ : String} {leave : Leave} {flows : List FlowId} :
      s.queuedTokens[v]? = some (.flow flow scope source) → ctx.program.target? flow = some e → element.jobBefore = false → K5bThroughs.Through ctx e type_ leave flows →
      Passing ctx R e element (Feature.Flow.queued ctx false flows) → (∀ u, K5bThroughs.Sends ctx leave (begunTask v flow e scope) u) → tokenUnit Registry.hooks ctx v (.flow flow scope source) s = .ok t → Walks ctx R s t
  | begins {v : UnitKey} {scope : ScopeOccurrenceId} {e : ElementId} {element : Element} {type_ : String} {leave : Leave} {flows : List FlowId} :
      s.queuedSignals[v]? = some (.begin (K5bBegun.asks e scope)) → K5bThroughs.Through ctx e type_ leave flows → Passing ctx R e element (Feature.Flow.queued ctx false flows) →
      (∀ u, startsInstance u scope = false → K5bThroughs.Sends ctx leave (K5bBegun.made v e scope) u) → K5bSignalled.act ctx v (.begin (K5bBegun.asks e scope)) s = .ok t → Walks ctx R s t
  | nests {v : UnitKey} {flow : FlowId} {scope : ScopeOccurrenceId} {source : Option FlowSource} {sub start : ElementId} {header : Header} {payload : ScopePayload} {type_ : String} :
      s.queuedTokens[v]? = some (.flow flow scope source) → ctx.program.target? flow = some sub → Nesting ctx R sub header payload start type_ → tokenUnit Registry.hooks ctx v (.flow flow scope source) s = .ok t → Walks ctx R s t

theorem token_whole (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (whole : Whole ctx s) {flow : FlowId} {scope : ScopeOccurrenceId} {source : Option FlowSource} {e : ElementId} (queued : s.queuedTokens[v]? = some (.flow flow scope source)) (target : ctx.program.target? flow = some e)
    (quiet : ¬ K5bAccuracy.Terminates ctx e) (same : t.scopeMap = s.scopeMap ∧ t.variables = s.variables) (ran : tokenUnit Registry.hooks ctx v (.flow flow scope source) s = .ok t) : Whole ctx t := by
  unfold tokenUnit at ran
  cases moved : moveToken Registry.hooks ctx v (.flow flow scope source) (s.takeToken v) with
  | error e => rw [moved] at ran; cases ran
  | ok a =>
    rw [moved] at ran; cases ran
    exact ⟨K5bFired.Mixed.unreport wired (whole.mixed.step wired asked (fun _ _ _ _ found lands ends => by rw [queued] at found; cases found; rw [target] at lands; cases lands; exact (quiet ends).elim) (.token queued moved)),
      K5bGeneral.unreported_calls (K5bGeneral.calls_mixed ⟨whole.mixed.placed.1, whole.calls⟩ whole.mixed.between (.token queued moved)), whole.references, whole.apart, whole.bound.frame same.1 same.2⟩

theorem token_unran {token : Token} (ran : tokenUnit Registry.hooks ctx v token s = .ok t) : s.transitions.contains v = false ∧ v ≠ .ofRoot .seed := by
  unfold tokenUnit at ran
  cases moved : moveToken Registry.hooks ctx v token (s.takeToken v) with
  | error e => rw [moved] at ran; cases ran
  | ok a => have fresh := Laws.Step.moveToken_fresh moved; rw [takeToken_eq] at fresh; exact fresh

theorem tokenUnit_unoffered {p : UnitKey} {i : Nat} (s' : State) (at_ : s'.issuing = p.tokenUnit i) : offerFiring ctx s' = false := by
  unfold offerFiring; rw [at_]; simp [UnitKey.tokenUnit]; split <;> rfl

theorem signalUnit_unoffered {p : UnitKey} {i : Nat} (s' : State) (at_ : s'.issuing = p.signalUnit i) : offerFiring ctx s' = false := by
  unfold offerFiring; rw [at_]; simp [UnitKey.signalUnit]; split <;> rfl

theorem unlike {p q : UnitKey} {i j : Nat} : p.tokenUnit i ≠ q.signalUnit j := fun same => UnitStep.noConfusion (UnitKey.push_inj.mp same).2

theorem step_token (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (modelled : Modelled ctx R) (flat : Flat ctx R s) {flow : FlowId} {scope : ScopeOccurrenceId} {source : Option FlowSource} {e : ElementId} {element : Element} {type_ : String} {leave : Leave} {flows : List FlowId}
    (queued : s.queuedTokens[v]? = some (.flow flow scope source)) (target : ctx.program.target? flow = some e) (unmarked : element.jobBefore = false) (through : K5bThroughs.Through ctx e type_ leave flows)
    (passing : Passing ctx R e element (Feature.Flow.queued ctx false flows)) (sends : ∀ u, K5bThroughs.Sends ctx leave (begunTask v flow e scope) u) (ran : tokenUnit Registry.hooks ctx v (.flow flow scope source) s = .ok t) {g : Lineage ctx.program} (lined : Lined ctx.program R s g) :
    Flat ctx R t ∧ ∃ g', Lined ctx.program R t g' := by
  obtain ⟨unran, unseeded⟩ := token_unran ran
  have shaped := flat.tokens _ _ queued
  have unsignalled : s.queuedSignals[v]? = none := by
    cases found : s.queuedSignals[v]? with
    | none => rfl
    | some _ => obtain ⟨p, i, one⟩ := shaped; obtain ⟨q, j, two⟩ := flat.signals _ _ found; exact (unlike (one.symm.trans two)).elim
  have passed := K5bThroughs.token_passes wired through target (by rw [passing.declared]; exact unmarked) unseeded (by obtain ⟨p, i, rfl⟩ := shaped; exact tokenUnit_unoffered) ⟨⟨flat.rest, queued, unran⟩, flat.whole.bound, flat.runless⟩ flat.unlooped unsignalled sends ran
  have whole' := token_whole wired asked flat.whole queued target passing.quiet ⟨passed.scopes, passed.variables⟩ ran
  have level := fun entry found rootless => flat.level _ _ _ _ queued _ ⟨e, target, passing.declared⟩ entry found rootless
  have flat' := flat.passes passing whole' passed (.inl shaped) level
  exact ⟨flat', lined.passes passing (flat.shifts flat' modelled passing passed level (.inl rfl) ⟨_, queued⟩ (fun token at_ => by rw [queued] at at_; cases at_; rfl) (fun _ at_ => by rw [unsignalled] at at_; cases at_) (fun no => nomatch no) (fun _ => unsignalled) unran unseeded
    fun unit ⟨_, _, _, at_, reached⟩ => by rw [queued] at at_; cases at_; exact reached _ ⟨e, target, passing.declared⟩) ⟨_, queued⟩⟩

end K5bLanes
