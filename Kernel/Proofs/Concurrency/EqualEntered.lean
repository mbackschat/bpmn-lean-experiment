module

public import Kernel.Proofs.Concurrency.EqualRecorded
public import Kernel.Laws.State.Begin
import all Kernel.State
import all Kernel.State.Tree
import all Kernel.Hooks
import all Kernel.Feature.Subscriptions.Conditions

/-! # Spike: an occurrence's own scope occurrence moves no open Conditional

A begin enters an occurrence's own scope occurrence before anything hangs on the occurrence (`begin_unwaited`), so the scope
occurrence a standing Conditional's condition is read in stays, and so do the bindings seen from it. The premise is one of the
state's open items, as the begin's owning no scope occurrence is one of its scope occurrences. -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal

open Kernel Kernel.Laws.State Kernel.Feature.Subscriptions

/-- No open item waits for the occurrence `id` or hangs on it. -/
def Unwaited (s : State) (id : OccurrenceId) : Prop := ∀ item ∈ itemList s.openItems, item.id.occurrence ≠ id ∧ item.attachedTo ≠ some id

/-- Nothing waits for or hangs on the occurrence an admitted begin has just begun: a fresh one was never issued, and a reservation a
begin may name is one nothing waits for (`Startable`). -/
theorem begin_unwaited {program : Program} {s : State} (formed : WellFormed program s) (request : BeginRequest) (role : ActivationRole) (sourceType : String)
    (stands : request.scope ∈ scopeIds s) (admitted : ∀ id ∈ names request, Startable s request.scope id ∧ Unclaimed s id) :
    Unwaited (s.beginOccurrence request role sourceType).1 (s.beginOccurrence request role sourceType).2.id := by
  intro item member
  have begins := beginOccurrence_begins (state := s) request (fun _ => formed.distinct.occurrencesKeyed) role sourceType
  rw [begins.itemMap.1] at member
  have never : (∀ id, OccurrenceIssued s id → id ≠ (s.beginOccurrence request role sourceType).2.id) →
      item.id.occurrence ≠ (s.beginOccurrence request role sourceType).2.id ∧ item.attachedTo ≠ some (s.beginOccurrence request role sourceType).2.id := by
    intro unissued
    obtain ⟨waited, present, named, _⟩ := formed.owned.itemOccurrences item member
    refine ⟨unissued _ (named ▸ formed.issued.occurrences waited present), fun hangs => ?_⟩
    obtain ⟨host, present, named, _⟩ := formed.owned.attachments item member _ hangs
    exact unissued _ (named ▸ formed.issued.occurrences host present) rfl
  rcases begins.source with ⟨reserved, facts⟩ | ⟨_, rekeyed⟩ | issued
  · have startable := (admitted reserved.id (by simp [names, facts.named])).1
    have same : (s.beginOccurrence request role sourceType).2.id = reserved.id := facts.id
    rw [same]
    exact (startable.2 reserved facts.member rfl).2.1 item member
  · exact never fun id below same => rekeyed.fresh formed.issuer stands (same ▸ below)
  · exact never fun id below same => issued.fresh formed.issuer stands (same ▸ below)

/-- What stands stands below scope occurrences that stand. -/
theorem stands_above {program : Program} {s : State} (formed : WellFormed program s) : ∀ {segments : List ScopeSegment} {base x : ScopeOccurrenceId},
    base.segments = segments → base ∈ scopeIds s → Above base x → x ∈ scopeIds s := by
  intro segments
  induction segments with
  | nil =>
    intro base x same stands above
    have : x = base := ScopeOccurrenceId.ext (by unfold Above at above; rw [same] at above ⊢; exact List.suffix_nil.mp above)
    exact this ▸ stands
  | cons segment rest ih =>
    intro base x same stands above
    by_cases here : x = base
    · exact here ▸ stands
    obtain ⟨entry, member, rfl⟩ := List.mem_map.mp stands
    refine ih (base := .ofSegments rest) (ScopeOccurrenceId.ofSegments_segments _) (parent_stands formed member same) ?_
    unfold Above at above ⊢
    rw [same] at above
    rcases List.suffix_cons_iff.mp above with equal | below
    · exact absurd (ScopeOccurrenceId.ext (equal.trans same.symm)) here
    · rwa [ScopeOccurrenceId.ofSegments_segments]

/-- A standing item's condition is read in a scope occurrence that stands. -/
theorem home_stands {program : Program} {s : State} (formed : WellFormed program s) {item : OpenItem} (member : item ∈ itemList s.openItems) :
    homeScope s item ∈ scopeIds s := by
  unfold homeScope State.ownScope State.localScope?
  cases found : (s.ownedBy (homeOwner item)).find? (·.calledInstance.isNone) with
  | none => exact formed.owned.itemScopes item member
  | some entry =>
    have owned := (mem_ownedBy (List.mem_of_find?_eq_some found)).1
    exact List.mem_map_of_mem (f := ScopeOccurrence.id) owned

/-- A scope occurrence entered for `owner` under a key none holds leaves what `Awaited` says of the items nothing of `owner`. -/
theorem entered_awaited {ctx : Ctx} {s t : State} (formed : WellFormed ctx.program s) {writes : List WriteEvent} (awaited : Awaited ctx writes s)
    {owner : OccurrenceId} (unwaited : Unwaited s owner) {entry : ScopeOccurrence} {bound : Variables} (owned : entry.occurrence = some owner)
    (unheld : ∀ old ∈ s.scopes, old.id ≠ entry.id) (absent : s.scopeMap[entry.id]? = none) (items : t.openItems = s.openItems)
    (clock : t.logicalTimeMs = s.logicalTimeMs) (scopes : t.scopeMap = s.scopeMap.insert entry.id entry)
    (variables : t.variables = s.variables.insert entry.id bound)
    (index : ∀ host, host ≠ owner → t.owners.getD host ∅ = s.owners.getD host ∅) : Awaited ctx writes t := by
  intro k item found names
  rw [items] at found
  have member : item ∈ itemList s.openItems := mem_itemList.mpr ⟨k, found⟩
  have other : homeOwner item ≠ owner := by
    obtain ⟨waits, hangs⟩ := unwaited item member
    unfold homeOwner
    cases host : item.attachedTo with
    | none => exact waits
    | some id => exact fun same => hangs (by rw [host]; exact congrArg some same)
  have home : homeScope t item = homeScope s item := by
    have listed : t.ownedBy (homeOwner item) = s.ownedBy (homeOwner item) := by
      rw [ownedBy_def, ownedBy_def, ownedIn_def, ownedIn_def, index _ other]
      refine filterMap_same _ fun x _ => ?_
      rw [scopes]
      by_cases here : x = entry.id
      · subst here
        simp [absent, owned, Option.filter, Ne.symm other]
      · rw [Std.ExtTreeMap.getElem?_insert, if_neg (by simpa using Ne.symm here)]
    simp only [homeScope, State.ownScope, State.localScope?]
    rw [listed]
  have stands := home_stands formed member
  have apart : ∀ {x : ScopeOccurrenceId}, Above (homeScope s item) x → entry.id ≠ x := by
    intro x above same
    obtain ⟨old, inside, named⟩ := List.mem_map.mp (stands_above formed rfl stands above)
    exact unheld old inside (named.trans same.symm)
  have kept : ∀ {x : ScopeOccurrenceId}, Above (homeScope s item) x → (Cell.scope x).Agree s t := fun {x} above => by
    simp only [Cell.Agree, scopes, Std.ExtTreeMap.getElem?_insert, Std.LawfulEqCmp.compare_eq_iff_eq, if_neg (apart above)]
  have context : t.evalContext ctx.program (homeScope s item) = s.evalContext ctx.program (homeScope s item) := by
    refine evalContext_seen fun c reads => ?_
    cases reads with
    | clock => exact clock
    | seen seen =>
      cases seen with
      | scope above => exact kept above
      | binding name above =>
        simp only [Cell.Agree, variables, Std.ExtTreeMap.getElem?_insert, Std.LawfulEqCmp.compare_eq_iff_eq, if_neg (apart above)]
  rcases awaited k item found names with recorded | ⟨write, inside, offered⟩
  · refine .inl fun trigger detail conditioned held => ?_
    obtain ⟨value, last, read⟩ := recorded trigger detail conditioned held
    refine ⟨value, last, ?_⟩
    rw [← read]; simp only [reading, home, predicateHolds, context]
  · refine .inr ⟨write, inside, ?_⟩
    simp only [offer, home, inSubtree_seen (fun y above => kept above) write.scope] at offered ⊢
    exact offered

/-- **The keeper at `State.enterScope`**: a scope occurrence entered for an occurrence nothing waits for leaves every open
Conditional's value recorded, or awaiting the write that reaches it. -/
theorem enterScope_awaited {ctx : Ctx} {s : State} (formed : WellFormed ctx.program s) {writes : List WriteEvent} (awaited : Awaited ctx writes s)
    (element : ElementId) (parent : ScopeOccurrenceId) (locals : List (String × Value)) {owner : OccurrenceId} (unwaited : Unwaited s owner) (frame : Bool) :
    Awaited ctx writes (s.enterScope element parent locals (some owner) frame).1 := by
  have unheld := scopes_fresh formed (parent := parent) (element := element)
  have absent : s.scopeMap[parent.child element (.fresh s.issuing s.issueNext)]? = none := by
    cases found : s.scopeMap[parent.child element (.fresh s.issuing s.issueNext)]? with
    | none => rfl
    | some entry =>
      exact absurd (formed.distinct.scopesKeyed _ _ found) (unheld entry (by rw [scopes_eq]; exact mem_scopeList.mpr ⟨_, found⟩))
  have unowned : ownerIn s.scopeMap (parent.child element (.fresh s.issuing s.issueNext)) = none := by unfold ownerIn; rw [absent]; rfl
  rw [enterScope_eq]
  refine entered_awaited formed awaited unwaited (entry := { id := parent.child element (.fresh s.issuing s.issueNext), element := some element, position := .fresh s.issuing (s.issueNext + 1), occurrence := some owner, frame }) (bound := Variables.ofBindings locals) rfl
    unheld absent rfl rfl rfl rfl fun host other => ?_
  dsimp only
  rw [unowned, ownersDrop_none, ownersPut_some, Std.ExtTreeMap.getD_insert, if_neg (by simpa using Ne.symm other)]

end Kernel.Proofs.Concurrency.Equal
