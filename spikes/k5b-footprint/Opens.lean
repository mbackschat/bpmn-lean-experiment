module

public import Leaves
import all Kernel.State
import all Kernel.State.Items
import all Kernel.State.Busy
import all Kernel.Hooks
import all Kernel.Feature.Subscriptions
import all Kernel.Feature.Flow

/-! Scratch (K5b Q3, second half): the hooks that open a subscription's item.

One step, `State.openSubscription`, opens every item that stands on a reservation of its own: a boundary's, an arm's, an Event
Sub-Process start's and a job's. It is local from any state the running unit's own issues are fresh in (`Opening`): it writes what
the unit owns, the scans its item enters and the index of the host it hangs on. -/

@[expose] public section

namespace K5bOpens

open Kernel Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bOffered K5bWaking K5bQueues K5bLeaves
open Kernel.Laws.State hiding ordered HangsOn
open Kernel.Laws.IL (SameAt)
open K5bAccuracy (Wired)

local instance : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s : State} {v : UnitKey}

/-- The unit `v` runs, and nothing in the state is under an issue it has yet to make. -/
structure Opening (v : UnitKey) (s : State) : Prop where
  issuing : s.issuing = v
  unheld : ∀ (id : OccurrenceId) index, s.issueNext ≤ index → id.ordinal = .fresh v index → s.occurrenceMap[id]? = none
  unwaited : ∀ (key : ItemKey) index, s.issueNext ≤ index → key.occurrence.ordinal = .fresh v index → s.openItems[key]? = none
  unowning : ∀ (x : ScopeOccurrenceId) (entry : ScopeOccurrence) (o : OccurrenceId) index, s.issueNext ≤ index → s.scopeMap[x]? = some entry →
    entry.occurrence = some o → o.ordinal ≠ .fresh v index
  unissued : ∀ index, s.issueNext ≤ index → s.issued[Issue.fresh v index]? = none

/-- **A well-formed state is one of its running unit's**: an issue is made once, and every occurrence, item and owner is numbered by one. -/
theorem Opening.of {program : Program} (formed : WellFormed program s) : Opening s.issuing s := by
  have unissued : ∀ index, s.issueNext ≤ index → s.issued[Issue.fresh s.issuing index]? = none := fun index above => by
    cases found : s.issued[Issue.fresh s.issuing index]? with
    | none => rfl
    | some slot => have := formed.issuer.below index slot found; omega
  have unheld : ∀ (id : OccurrenceId) index, s.issueNext ≤ index → id.ordinal = .fresh s.issuing index → s.occurrenceMap[id]? = none := fun id index above named => by
    cases found : s.occurrenceMap[id]? with
    | none => rfl
    | some occurrence =>
      have keyed := formed.distinct.occurrencesKeyed _ _ found
      have := (formed.issued.occurrences occurrence (mem_occurrenceList.mpr ⟨_, found⟩)).2.2.2 s.issuing index (by rw [keyed]; exact named)
      rw [unissued index above] at this; cases this
  have unborne : ∀ occurrence ∈ s.occurrences, ∀ index, s.issueNext ≤ index → occurrence.id.ordinal ≠ .fresh s.issuing index := fun occurrence member index above named => by
    obtain ⟨id, found⟩ := mem_occurrenceList.mp member
    have keyed := formed.distinct.occurrencesKeyed _ _ found
    rw [unheld id index above (keyed ▸ named)] at found; cases found
  refine ⟨rfl, unheld, fun key index above named => ?_, fun x entry o index above found owned named => ?_, unissued⟩
  · cases found : s.openItems[key]? with
    | none => rfl
    | some item =>
      obtain ⟨occurrence, member, same, -⟩ := formed.owned.itemOccurrences _ (mem_itemList.mpr ⟨_, found⟩)
      exact absurd (by rw [same, formed.distinct.items _ _ found]; exact named) (unborne occurrence member index above)
  · obtain ⟨occurrence, member, same, -⟩ := formed.owned.scopeOwners _ (by rw [scopes_eq]; exact mem_scopeList.mpr ⟨_, found⟩) _ owned
    exact unborne occurrence member index above (same ▸ named)

/-- `State.openSubscription`, but the reservation it opens its item on has the role and the continuation given. A staged loop instance's job
and a completed one's (`State.openInstanceJob`, `State.openInstanceAfterJob`) open alike, on a reservation that goes on with the loop's body. -/
def opensAt (role : ActivationRole) (continuation : Continuation) (state : State) (kind : OpenKind) (element : ElementId) (scope : ScopeOccurrenceId)
    (site : ItemSite) (released : Option FlowSource) : State :=
  let kind := kind.created (state.definitionSuspended scope) element
  let (state, occurrence) := state.reserve element scope role continuation released
  let (state, position) := state.issuePosition
  let (state, id) := state.issueItem occurrence.id .subscription
  let item : OpenItem := { id, position, kind, element, scope, site }
  state.putItem item occurrence

theorem opens_subscription (t : State) (kind : OpenKind) (element : ElementId) (scope : ScopeOccurrenceId) (site : ItemSite) (released : Option FlowSource) :
    (t.openSubscription kind element scope site released).1 = opensAt site.role .flow t kind element scope site released := by rfl

theorem opensAt_eq (role : ActivationRole) (continuation : Continuation) (state : State) (kind : OpenKind) (element : ElementId) (scope : ScopeOccurrenceId)
    (site : ItemSite) (released : Option FlowSource) :
    opensAt role continuation state kind element scope site released =
      State.putItem { (state.reserve element scope role continuation released).1 with
          issueNext := (state.reserve element scope role continuation released).1.issueNext + 2
          issued := ((state.reserve element scope role continuation released).1.issued.insert
            (.fresh (state.reserve element scope role continuation released).1.issuing (state.reserve element scope role continuation released).1.issueNext) .position).insert
            (.fresh (state.reserve element scope role continuation released).1.issuing ((state.reserve element scope role continuation released).1.issueNext + 1))
            (.item (state.reserve element scope role continuation released).2.id) }
        { id := ⟨(state.reserve element scope role continuation released).2.id, .subscription,
            .fresh (state.reserve element scope role continuation released).1.issuing ((state.reserve element scope role continuation released).1.issueNext + 1)⟩,
          position := .fresh (state.reserve element scope role continuation released).1.issuing (state.reserve element scope role continuation released).1.issueNext,
          kind := kind.created (state.definitionSuspended scope) element, element, scope, site }
        (state.reserve element scope role continuation released).2 := by
  simp only [opensAt, State.issuePosition, State.issueItem, State.issue]

/-- That reservation. -/
abbrev anchor (role : ActivationRole) (continuation : Continuation) (v : UnitKey) (n : Nat) (element : ElementId) (scope : ScopeOccurrenceId) (released : Option FlowSource) : Occurrence :=
  { id := ⟨scope, element, .fresh v n⟩, element, scope, activation := .fresh v (n + 1), position := .fresh v n
    role, begun := false, continuation, released }

/-- Its item. -/
abbrev hung (v : UnitKey) (n : Nat) (kind : OpenKind) (element : ElementId) (scope : ScopeOccurrenceId) (site : ItemSite) : OpenItem :=
  { id := ⟨⟨scope, element, .fresh v n⟩, .subscription, .fresh v (n + 3)⟩, position := .fresh v (n + 2), kind, element, scope, site }

theorem opensAt_shape (role : ActivationRole) (continuation : Continuation) {t : State} (at_ : Opening v t) (kind : OpenKind) (element : ElementId) (scope : ScopeOccurrenceId)
    (site : ItemSite) (released : Option FlowSource) :
    ∃ busy reach reporting elements,
      (opensAt role continuation t kind element scope site released) = { t with
        issueNext := t.issueNext + 4
        issued := (((t.issued.insert (.fresh v t.issueNext) (.occurrence ⟨scope, element⟩)).insert (.fresh v (t.issueNext + 1))
          (.activation ⟨t.instanceOf scope, element, role⟩)).insert (.fresh v (t.issueNext + 2)) .position).insert
          (.fresh v (t.issueNext + 3)) (.item ⟨scope, element, .fresh v t.issueNext⟩)
        occurrenceMap := t.occurrenceMap.insert ⟨scope, element, .fresh v t.issueNext⟩ (anchor role continuation v t.issueNext element scope released)
        refs := t.refs.insert ⟨t.instanceOf scope, element, .fresh v (t.issueNext + 1), role⟩ ⟨scope, element, .fresh v t.issueNext⟩
        draft := { t.draft with opened := t.draft.opened ++ [{ occurrence := ⟨t.instanceOf scope, element, .fresh v (t.issueNext + 1), role⟩, kind := kind.created (t.definitionSuspended scope) element }] }
        openItems := t.openItems.insert (hung v t.issueNext (kind.created (t.definitionSuspended scope) element) element scope site).id
          (hung v t.issueNext (kind.created (t.definitionSuspended scope) element) element scope site)
        attached := itemsPut t.attached (hung v t.issueNext kind element scope site).id site.host?
        idled := idleReport t.idled v []
        busyCount := busy, reachIn := reach, reporting := reporting, elements := elements } := by
  have none_ : t.occurrenceMap[(⟨scope, element, .fresh v t.issueNext⟩ : OccurrenceId)]? = none := at_.unheld _ _ (Nat.le_refl _) rfl
  have free : t.openItems[(⟨⟨scope, element, .fresh v t.issueNext⟩, .subscription, .fresh v (t.issueNext + 3)⟩ : ItemKey)]? = none :=
    at_.unwaited _ _ (Nat.le_refl _) rfl
  have absent : ¬ (⟨scope, element, .fresh v t.issueNext⟩ : OccurrenceId) ∈ t.occurrenceMap := by
    rw [Std.ExtTreeMap.mem_iff_isSome_getElem?, none_]; simp
  have fresh : t.occurrenceMap.insertIfNew ⟨scope, element, .fresh v t.issueNext⟩ (anchor role continuation v t.issueNext element scope released) =
      t.occurrenceMap.insert ⟨scope, element, .fresh v t.issueNext⟩ (anchor role continuation v t.issueNext element scope released) := by
    refine Std.ExtTreeMap.ext_getElem? fun k => ?_
    simp [Std.ExtTreeMap.getElem?_insertIfNew, Std.ExtTreeMap.getElem?_insert, absent]
  let made := (opensAt role continuation t kind element scope site released)
  refine ⟨made.busyCount, made.reachIn, made.reporting, made.elements, ?_⟩
  dsimp only [made]
  rw [opensAt_eq role continuation t kind element scope site released, putItem_eq]
  simp only [State.reserve, State.activate, State.issueOccurrence, State.issue, at_.issuing, State.keyOf, Nat.add_assoc, Nat.reduceAdd]
  have bare : ∀ u : State, u.scopeMap = t.scopeMap → u.instanceId = t.instanceId → u.instanceOf scope = t.instanceOf scope :=
    fun u scopes named => instanceOf_congr scopes named scope
  simp (disch := rfl) only [bare, free, fresh, Std.ExtTreeMap.contains_eq_isSome_getElem?, none_, Option.isSome_none, Bool.false_eq_true, ite_false,
    Option.bind_none, itemsDrop, Option.toList_none, List.flatMap_nil, OpenItem.attachedTo]

/-- The unit stays one whose next issues are fresh. -/
theorem opensAt_opening (role : ActivationRole) (continuation : Continuation) {t : State} (at_ : Opening v t) (kind : OpenKind) (element : ElementId) (scope : ScopeOccurrenceId)
    (site : ItemSite) (released : Option FlowSource) : Opening v (opensAt role continuation t kind element scope site released) := by
  obtain ⟨_, _, _, _, shape⟩ := opensAt_shape role continuation at_ kind element scope site released
  rw [shape]
  refine ⟨at_.issuing, fun id index above named => ?_, fun key index above named => ?_, fun x entry o index above found owned =>
    at_.unowning x entry o index (by have : t.issueNext + 4 ≤ index := above; omega) found owned,
    fun index above => ?_⟩
  · have above : t.issueNext + 4 ≤ index := above
    have other : (⟨scope, element, .fresh v t.issueNext⟩ : OccurrenceId) ≠ id := fun same => by
      subst same; have := (Issue.fresh.inj named).2; omega
    simp only [Std.ExtTreeMap.getElem?_insert, Std.compare_eq_iff_eq, other, ite_false]
    exact at_.unheld id index (by omega) named
  · have above : t.issueNext + 4 ≤ index := above
    have other : (⟨⟨scope, element, .fresh v t.issueNext⟩, .subscription, .fresh v (t.issueNext + 3)⟩ : ItemKey) ≠ key := fun same => by
      subst same; have := (Issue.fresh.inj named).2; omega
    simp only [Std.ExtTreeMap.getElem?_insert, Std.compare_eq_iff_eq, other, ite_false]
    exact at_.unwaited key index (by omega) named
  · have above : t.issueNext + 4 ≤ index := above
    have other : ∀ k, k < 4 → (Issue.fresh v (t.issueNext + k)) ≠ .fresh v index := fun k small same => by
      have := (Issue.fresh.inj same).2; omega
    have zero := other 0 (by omega)
    rw [Nat.add_zero] at zero
    simp only [Std.ExtTreeMap.getElem?_insert, Std.compare_eq_iff_eq, zero, other 1 (by omega), other 2 (by omega), other 3 (by omega), ite_false]
    exact at_.unissued index (by omega)

theorem openSubscription_opening {t : State} (at_ : Opening v t) (kind : OpenKind) (element : ElementId) (scope : ScopeOccurrenceId)
    (site : ItemSite) (released : Option FlowSource) : Opening v (t.openSubscription kind element scope site released).1 :=
  opensAt_opening site.role .flow at_ kind element scope site released

/-- What the step reads: the unit's own cells, the place it opens in and the index of the host it hangs on. -/
inductive SubscribeReads (v : UnitKey) (scope : ScopeOccurrenceId) (site : ItemSite) (s : State) : Cell → Prop where
  | own {c} : Owns v c → SubscribeReads v scope site s c
  | placed {c} : Placed s scope c → SubscribeReads v scope site s c
  | hosted {host} : site.host? = some host → SubscribeReads v scope site s (.attached host)

/-- What it writes: the unit's own cells, that index, and each scan its item enters. -/
inductive SubscribeWrites (v : UnitKey) (element : ElementId) (scope : ScopeOccurrenceId) (site : ItemSite) (kind : OpenKind) : Cell → Prop where
  | own {c} : Owns v c → SubscribeWrites v element scope site kind c
  | hosted {host} : site.host? = some host → SubscribeWrites v element scope site kind (.attached host)
  | scanned {p} {item : OpenItem} : Of v item.id.occurrence.ordinal → item.element = element → item.scope = scope → item.site = site →
      (∃ suspended, item.kind = kind.created suspended element) → p item = true → SubscribeWrites v element scope site kind (.itemsWhere p)

theorem subscribe_covers {element : ElementId} {scope : ScopeOccurrenceId} {site : ItemSite} {kind : OpenKind} (c : Cell)
    (writes : SubscribeWrites v element scope site kind c) (keyed : ¬ c.Scan) : SubscribeReads v scope site s c := by
  cases writes with
  | own owned => exact .own owned
  | hosted hangs => exact .hosted hangs
  | scanned => exact absurd trivial keyed

/-- **Opening a subscription is local.** -/
theorem opensAt_local (role : ActivationRole) (continuation : Continuation) (kind : OpenKind) (element : ElementId) (scope : ScopeOccurrenceId) (site : ItemSite) (released : Option FlowSource)
    {t : State} (at_ : Opening v t) :
    LocalAt (Opening v) (fun t => .ok (opensAt role continuation t kind element scope site released, ()))
      ⟨SubscribeReads v scope site t, SubscribeWrites v element scope site kind⟩ t := by
  refine LocalAt.step subscribe_covers fun t' at' agree => ⟨rfl, fun c => ?_⟩
  have run := agree _ (.own .running)
  simp only [Cell.Agree, runningOf, Prod.mk.injEq] at run
  obtain ⟨-, r2, r3, r4, r5, r6, r7⟩ := run
  have report := agree _ (.own .idled)
  simp only [Cell.Agree] at report
  have chain : ∀ c, Chain scope c → c.Agree t t' := fun c seen => by cases seen with | scope above => exact agree _ (.placed (.scope above))
  have suspended : t'.definitionSuspended scope = t.definitionSuspended scope := funext <|
    definitionSuspended_seen chain fun x above => agree _ (.placed (.calls above))
  have place : t'.instanceOf scope = t.instanceOf scope := instanceOf_seen chain (agree _ (.placed .instanceId))
  have none_ := at_.unwaited ⟨⟨scope, element, .fresh v t.issueNext⟩, .subscription, .fresh v (t.issueNext + 3)⟩ _ (Nat.le_refl _) rfl
  have none' := at'.unwaited ⟨⟨scope, element, .fresh v t.issueNext⟩, .subscription, .fresh v (t.issueNext + 3)⟩ _ (Nat.le_of_eq r2) rfl
  obtain ⟨_, _, _, _, shape⟩ := opensAt_shape role continuation at_ kind element scope site released
  obtain ⟨_, _, _, _, shape'⟩ := opensAt_shape role continuation at' kind element scope site released
  dsimp only
  rw [shape, shape']
  simp only [r2, suspended, place]
  cases c
  case running => exact .inl ⟨.own .running, fun _ => by simp [Cell.Agree, runningOf, r3, r4, r5, r6, r7, at_.issuing, at'.issuing]⟩
  case record id =>
    by_cases same : (⟨scope, element, .fresh v t.issueNext⟩ : OccurrenceId) = id
    · subst same; exact .inl ⟨.own (.record ⟨_, rfl⟩), fun _ => by simp [Cell.Agree]⟩
    · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, Std.ExtTreeMap.getElem?_insert, same]
  case ref key =>
    by_cases same : (⟨t.instanceOf scope, element, .fresh v (t.issueNext + 1), role⟩ : OccurrenceKey) = key
    · subst same; exact .inl ⟨.own (.ref ⟨_, rfl⟩), fun _ => by simp [Cell.Agree]⟩
    · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, Std.ExtTreeMap.getElem?_insert, same]
  case issued issue =>
    by_cases made : ∃ index, Issue.fresh v index = issue
    · obtain ⟨index, rfl⟩ := made
      refine .inl ⟨.own (.issued ⟨_, rfl⟩), fun _ => ?_⟩
      have before := agree _ (.own (.issued ⟨index, rfl⟩))
      simp only [Cell.Agree] at before
      simp only [Cell.Agree, Std.ExtTreeMap.getElem?_insert, before]
    · have other : ∀ index, Issue.fresh v index ≠ issue := fun index same => made ⟨index, same⟩
      refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, Std.ExtTreeMap.getElem?_insert, other]
  case item key =>
    by_cases same : (⟨⟨scope, element, .fresh v t.issueNext⟩, .subscription, .fresh v (t.issueNext + 3)⟩ : ItemKey) = key
    · subst same; exact .inl ⟨.own (.item ⟨_, rfl⟩), fun _ => by simp [Cell.Agree]⟩
    · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, Std.ExtTreeMap.getElem?_insert, same]
  case itemsWhere p =>
    let item := hung v t.issueNext (kind.created (t.definitionSuspended scope) element) element scope site
    cases hit : p item with
    | true => exact .inl ⟨.scanned (item := item) ⟨_, rfl⟩ rfl rfl rfl ⟨_, rfl⟩ hit, fun before => scan_insert item p (before trivial)⟩
    | false => exact .inr ⟨scan_other item p hit fun o found => (by have := none_.symm.trans found; cases this),
        scan_other item p hit fun o found => by have := none'.symm.trans found; cases this⟩
  case attached host =>
    by_cases hangs : site.host? = some host
    · refine .inl ⟨.hosted hangs, fun _ => ?_⟩
      have before := agree _ (.hosted hangs)
      simp only [Cell.Agree] at before
      simp only [Cell.Agree, itemsPut, hangs, insert_settled, settled_getElem?, Std.ExtTreeMap.getD_eq_getD_getElem?, before]
    · refine .inr ⟨?_, ?_⟩ <;>
        exact attached_other _ _ none _ fun moved => moved.elim (fun h => by cases h) fun h => hangs (by simpa using h)
  case idled unit =>
    by_cases same : v = unit
    · subst same; exact .inl ⟨.own .idled, fun _ => idleReport_congr _ report⟩
    · exact .inr ⟨idleReport_other _ _ same, idleReport_other _ _ same⟩
  all_goals exact .inr ⟨rfl, rfl⟩

theorem openSubscription_local (kind : OpenKind) (element : ElementId) (scope : ScopeOccurrenceId) (site : ItemSite) (released : Option FlowSource)
    {t : State} (at_ : Opening v t) :
    LocalAt (Opening v) (fun t => .ok ((t.openSubscription kind element scope site released).1, ()))
      ⟨SubscribeReads v scope site t, SubscribeWrites v element scope site kind⟩ t :=
  opensAt_local site.role .flow kind element scope site released at_

/-! ## A run of openings -/

/-- What an opening leaves as it was: all that a hook reads to pick what the next one waits for. -/
structure Still (s t : State) : Prop where
  scopes : t.scopeMap = s.scopeMap
  variables : t.variables = s.variables
  slots : t.slots = s.slots
  clock : t.logicalTimeMs = s.logicalTimeMs
  instanceId : t.instanceId = s.instanceId
  owners : t.owners = s.owners
  /-- An occurrence some scope occurrence belongs to keeps its record. -/
  owning : ∀ (x : ScopeOccurrenceId) (entry : ScopeOccurrence) (o : OccurrenceId), s.scopeMap[x]? = some entry → entry.occurrence = some o →
    t.occurrenceMap[o]? = s.occurrenceMap[o]?
  /-- What was issued stays issued. -/
  issued : ∀ (issue : Issue) slot, s.issued[issue]? = some slot → t.issued[issue]? = some slot

theorem Still.refl (s : State) : Still s s := ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ _ _ => rfl, fun _ _ => id⟩

theorem Still.trans {s t u : State} (one : Still s t) (two : Still t u) : Still s u :=
  ⟨two.scopes.trans one.scopes, two.variables.trans one.variables, two.slots.trans one.slots, two.clock.trans one.clock,
    two.instanceId.trans one.instanceId, two.owners.trans one.owners, fun x entry o found owned =>
      (two.owning x entry o (one.scopes ▸ found) owned).trans (one.owning x entry o found owned),
    fun issue slot found => two.issued issue slot (one.issued issue slot found)⟩

theorem Still.placed {s t : State} (still : Still s t) {scope : ScopeOccurrenceId} {c : Cell} (placed : Placed t scope c) : Placed s scope c :=
  placed.congr still.scopes fun x entry o owner found owned stands => (still.owning x entry o found owned) ▸ stands

theorem opensAt_still (role : ActivationRole) (continuation : Continuation) {t : State} (at_ : Opening v t) (kind : OpenKind) (element : ElementId) (scope : ScopeOccurrenceId)
    (site : ItemSite) (released : Option FlowSource) : Still t (opensAt role continuation t kind element scope site released) := by
  obtain ⟨_, _, _, _, shape⟩ := opensAt_shape role continuation at_ kind element scope site released
  rw [shape]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun x entry o found owned => ?_, fun issue slot found => ?_⟩
  · have other : (⟨scope, element, .fresh v t.issueNext⟩ : OccurrenceId) ≠ o := fun same => by
      subst same; exact at_.unowning x entry _ _ (Nat.le_refl _) found owned rfl
    simp only [Std.ExtTreeMap.getElem?_insert, Std.compare_eq_iff_eq, other, ite_false]
  · have other : ∀ k, (Issue.fresh v (t.issueNext + k)) ≠ issue := fun k same => by
      subst same; rw [at_.unissued _ (by omega)] at found; cases found
    have zero := other 0
    rw [Nat.add_zero] at zero
    simp only [Std.ExtTreeMap.getElem?_insert, Std.compare_eq_iff_eq, zero, other, ite_false]
    exact found

theorem openSubscription_still {t : State} (at_ : Opening v t) (kind : OpenKind) (element : ElementId) (scope : ScopeOccurrenceId)
    (site : ItemSite) (released : Option FlowSource) : Still t (t.openSubscription kind element scope site released).1 :=
  opensAt_still site.role .flow at_ kind element scope site released

/-- What an opening waits for, if it opens anything, and the source its anchor keeps. -/
abbrev Pick := State → Except Failure (Option (OpenKind × Option FlowSource))

/-- One opening of a run: its element, the scope occurrence it stands in, where it hangs, and what it waits for. -/
structure Opened where
  element : ElementId
  scope : ScopeOccurrenceId
  site : ItemSite
  pick : Pick

/-- Open what it picks, if it picks anything. -/
def Opened.step (one : Opened) (t : State) : Outcome :=
  (one.pick t).map fun picked => match picked with
    | none => t
    | some (kind, released) => (t.openSubscription kind one.element one.scope one.site released).1

/-- From a state of `Site`, what it picks it reads in `R`, and no opening changes it. -/
structure Opened.Seen (Site : State → Prop) (R : Cell → Prop) (one : Opened) : Prop where
  alike : ∀ s s', Site s → Site s' → (∀ c, R c → c.Agree s s') → one.pick s' = one.pick s
  still : ∀ s t, Site s → Still s t → one.pick t = one.pick s

/-- What a run of openings reads: what each picks by, the place it stands in, and the index of each host. -/
inductive RunReads (v : UnitKey) (R : Cell → Prop) (run : List Opened) (s : State) : Cell → Prop where
  | picks {c} : R c → RunReads v R run s c
  | opens {one c} : one ∈ run → SubscribeReads v one.scope one.site s c → RunReads v R run s c

/-- What it writes: what each opening does of what it picks. -/
def RunWrites (v : UnitKey) (run : List Opened) (s : State) (c : Cell) : Prop :=
  ∃ one ∈ run, ∃ kind released, one.pick s = .ok (some (kind, released)) ∧ SubscribeWrites v one.element one.scope one.site kind c

theorem run_covers {R : Cell → Prop} {run : List Opened} (c : Cell) (writes : RunWrites v run s c) (keyed : ¬ c.Scan) :
    RunReads v R run s c := by
  obtain ⟨one, inside, _, _, _, writes⟩ := writes
  exact .opens inside (subscribe_covers c writes keyed)

theorem step_runs {Site : State → Prop} {R : Cell → Prop} {one : Opened} (seen : one.Seen Site R) (opens : ∀ s, Site s → Opening v s) {t : State} (site : Site t) :
    Runs Site (lift (one.step)) ⟨RunReads v R [one] t, RunWrites v [one] t⟩ t := by
  have at_ := opens t site
  refine ⟨fun t' site' agree u a ran => ?_, fun t' site' agree e ran => ?_⟩
  · have same := seen.alike t t' site site' fun c reads => agree c (.picks reads)
    rw [lift_ok, Opened.step] at ran
    cases picked : one.pick t with
    | error => rw [picked] at ran; cases ran
    | ok found =>
      rw [picked] at ran
      cases found with
      | none =>
        cases ran
        refine ⟨t', by rw [lift_ok, Opened.step, same, picked]; rfl, fun c => ⟨fun writes => ?_, fun _ => ⟨.refl c _, .refl c _⟩⟩⟩
        obtain ⟨_, inside, _, _, chosen, _⟩ := writes
        cases List.mem_singleton.mp inside
        rw [picked] at chosen; cases chosen
      | some made =>
        obtain ⟨kind, released⟩ := made
        cases ran
        obtain ⟨u', ran', cells⟩ := openSubscription_local kind one.element one.scope one.site released at_ t' (opens t' site')
          (fun c reads => agree c (.opens (List.mem_singleton.mpr rfl) reads)) _ _ rfl
        refine ⟨u', ?_, fun c => ⟨fun writes => ?_, fun other => (cells c).2 fun writes =>
          other ⟨one, List.mem_singleton.mpr rfl, kind, released, picked, writes⟩⟩⟩
        · cases ran'
          rw [lift_ok, Opened.step, same, picked]; rfl
        · obtain ⟨_, inside, _, _, chosen, writes⟩ := writes
          cases List.mem_singleton.mp inside
          rw [picked] at chosen; cases chosen
          exact (cells c).1 writes
  · have same := seen.alike t t' site site' fun c reads => agree c (.picks reads)
    refine ⟨e, ?_⟩
    unfold lift Opened.step at ran ⊢
    rw [same]
    cases picked : one.pick t with
    | error => rw [picked] at ran; exact ran
    | ok => rw [picked] at ran; cases ran

theorem step_keeps {one : Opened} {t u : State} (at_ : Opening v t) (ran : one.step t = .ok u) :
    Opening v u ∧ Still t u := by
  unfold Opened.step at ran
  cases picked : one.pick t with
  | error => rw [picked] at ran; cases ran
  | ok found =>
    rw [picked] at ran
    cases found with
    | none => cases ran; exact ⟨at_, .refl t⟩
    | some made => cases ran; exact ⟨openSubscription_opening at_ .., openSubscription_still at_ ..⟩

/-- The run. -/
def openAll (run : List Opened) (t : State) : Outcome := run.foldlM (fun t one => one.step t) t

theorem openAll_keeps : ∀ {run : List Opened} {t u : State}, Opening v t → openAll run t = .ok u → Opening v u ∧ Still t u
  | [], t, _, at_, ran => by cases ran; exact ⟨at_, .refl t⟩
  | one :: rest, t, u, at_, ran => by
    rw [openAll, List.foldlM_cons] at ran
    cases first : one.step t with
    | error => rw [first] at ran; cases ran
    | ok mid =>
      rw [first] at ran
      obtain ⟨at', still⟩ := step_keeps at_ first
      obtain ⟨at'', still'⟩ := openAll_keeps at' ran
      exact ⟨at'', still.trans still'⟩

/-- **A run of openings is local, in success and in failure**, whatever each picks. -/
theorem openAll_runs {Site : State → Prop} {R : Cell → Prop} (opens : ∀ s, Site s → Opening v s) (keeps : ∀ s t, Site s → Opening v t → Still s t → Site t) :
    ∀ {run : List Opened} {t : State}, (∀ one ∈ run, one.Seen Site R) → Site t →
    Runs Site (lift (openAll run)) ⟨RunReads v R run t, RunWrites v run t⟩ t
  | [], t, _, _ => by
    refine ⟨fun t' at' agree u a ran => ?_, fun _ _ _ e ran => by cases ran⟩
    rw [lift_ok] at ran; cases ran
    exact ⟨t', rfl, fun c => ⟨fun writes => (by obtain ⟨_, inside, _⟩ := writes; cases inside), fun _ => ⟨.refl c _, .refl c _⟩⟩⟩
  | one :: rest, t, seen, site => by
    have at_ := opens t site
    have first := (step_runs (seen one (.head _)) opens site).widen (G := ⟨RunReads v R (one :: rest) t, RunWrites v (one :: rest) t⟩)
      (fun c reads => by
        cases reads with
        | picks reads => exact .picks reads
        | opens inside reads => cases List.mem_singleton.mp inside; exact .opens (.head _) reads)
      (fun c writes => by
        obtain ⟨_, inside, found⟩ := writes
        cases List.mem_singleton.mp inside
        exact ⟨one, .head _, found⟩)
      run_covers
    refine (Runs.next (Then := Site) (g := fun _ => lift (openAll rest)) run_covers first site (fun mid _ ran => ?_)
      fun s' mid _ site' _ ran => (step_keeps (opens s' site') (lift_ok.mp ran)).elim (keeps s' mid site')).map id fun u => ?_
    · obtain ⟨at', still⟩ := step_keeps at_ (lift_ok.mp ran)
      refine (openAll_runs opens keeps (fun other inside => seen other (.tail _ inside)) (keeps _ _ site at' still)).widen (fun c reads => ?_) (fun c writes => ?_) run_covers
      · cases reads with
        | picks reads => exact .picks reads
        | opens inside reads =>
          refine .opens (.tail _ inside) ?_
          cases reads with
          | own owned => exact .own owned
          | placed placed => exact .placed (still.placed placed)
          | hosted hangs => exact .hosted hangs
      · obtain ⟨other, inside, kind, released, picked, writes⟩ := writes
        exact ⟨other, .tail _ inside, kind, released, by rw [← (seen other (.tail _ inside)).still _ _ site still]; exact picked, writes⟩
    · unfold andThen lift openAll
      rw [List.foldlM_cons]
      cases one.step u with
      | error => rfl
      | ok mid => simp only [bind, Except.bind, Except.map]; cases List.foldlM (fun t one => Opened.step one t) mid rest <;> rfl

end K5bOpens

#print axioms K5bOpens.openAll_runs
#print axioms K5bOpens.Opening.of
