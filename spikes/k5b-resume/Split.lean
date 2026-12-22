module

public import Kernel.Laws.Step.Nested
public import Kernel.Laws.Step.Context
public import Kernel.Laws.Propagation.Rules
import all Kernel.Laws.State.Nested

/-! Trial T1: a scope occurrence lies on its parent's level, or on its parent's own element as a loop's instance does.
Stage one only: no handler's context stands. -/

@[expose] public section
namespace K5bSplit
open Kernel Kernel.Laws.State

variable {program : Program} {s t : State}

/-- The IL level a scope occurrence holds work of. -/
def level (holder : ScopeOccurrence) : Option ElementId := if holder.calledInstance.isSome then none else holder.element

/-- `holder` is a scope occurrence of `id` that calls no instance. -/
def Self (holder : ScopeOccurrence) (id : ElementId) : Prop :=
  holder.element = some id ∧ holder.calledInstance.isSome = false

/-- Where work of `id` lies by its continuation: on the level if it continues by its flows, in its element's own scope
occurrence if it continues into its loop's body. -/
def At (program : Program) (continuation : Continuation) (holder : ScopeOccurrence) (id : ElementId) : Prop :=
  (continuation = .flow ∧ ilParent program id = level holder) ∨ (continuation.body?.isSome = true ∧ Self holder id)

/-- An entry lies where its owner does, and one without an owner is a loop's instance. -/
def EntryAt (program : Program) (s : State) (holder : ScopeOccurrence) (element : ElementId) : Option OccurrenceId → Prop
  | none => Self holder element
  | some owner => ∃ o ∈ s.occurrences, o.id = owner ∧ At program o.continuation holder element

/-- **The split.** -/
def Split (program : Program) (s : State) : Prop :=
  ∀ entry ∈ s.scopes, ∀ holder ∈ s.scopes, entry.parent = some holder.id →
    ∃ element, entry.element = some element ∧ EntryAt program s holder element entry.occurrence

/-- What the split reads of the work that stands, clauses of the lane it belongs to. `uncompensated` is stage one's. -/
structure Work (program : Program) (s : State) : Prop where
  begun : ∀ o ∈ s.occurrences, o.begun = true → ∀ holder ∈ s.scopes, holder.id = o.scope →
    At program o.continuation holder o.element
  runs : ∀ run ∈ s.slots.multiInstances, ∀ holder ∈ s.scopes, holder.id = run.scope → Self holder run.element
  uncompensated : s.slots.compensation.runs = []

/-- **An entry names its owner's own element and stands where its owner does**, so neither `G` for `W` inside `G`
(`anchor23.bpmn`) nor `G` below its own instance for the loop's body is an entry. -/
theorem source_owner {element : ElementId} {parent : ScopeOccurrenceId} {o : Occurrence} (distinct : Distinct s)
    (member : o ∈ s.occurrences) (source : Laws.Flow.EntrySource s element parent (some o.id)) :
    o.element = element ∧ o.scope = parent ∧ o.begun = true := by
  rcases source with ⟨other, inside, same, begun, rest⟩ | ⟨none_, -⟩
  · obtain rfl := nodup_map_eq distinct.occurrences inside member (Option.some.inj same).symm
    exact ⟨rest.1, rest.2, begun⟩
  · cases none_

/-- Control `anchor23.bpmn`: no entry of `element` names an owner of another element. -/
theorem refused_element {element : ElementId} {parent : ScopeOccurrenceId} {o : Occurrence} (distinct : Distinct s)
    (member : o ∈ s.occurrences) (other : o.element ≠ element) :
    ¬ Laws.Flow.EntrySource s element parent (some o.id) := fun source => other (source_owner distinct member source).1

/-- Control: no entry below one scope occurrence names an owner that stands in another, the loop's body at the root for
an entry below its instance included. -/
theorem refused_scope {element : ElementId} {parent : ScopeOccurrenceId} {o : Occurrence} (distinct : Distinct s)
    (member : o ∈ s.occurrences) (other : o.scope ≠ parent) :
    ¬ Laws.Flow.EntrySource s element parent (some o.id) := fun source => other (source_owner distinct member source).2.1

/-- An entry source places the entry. -/
theorem source_at (work : Work program s) {element : ElementId} {holder : ScopeOccurrence} (inside : holder ∈ s.scopes)
    {owner : Option OccurrenceId} (keyed : (s.scopes.map (·.id)).Nodup)
    (source : Laws.Flow.EntrySource s element holder.id owner) : EntryAt program s holder element owner := by
  rcases source with ⟨o, member, rfl, begun, rfl, scope⟩ | ⟨rfl, ⟨run, held, rfl, scope⟩ | ⟨entry, member, id, named, called⟩ | ⟨run, held, -⟩⟩
  · exact ⟨o, member, rfl, work.begun o member begun holder inside scope.symm⟩
  · exact work.runs run held holder inside scope.symm
  · obtain rfl := nodup_map_eq keyed member inside id
    exact ⟨named, by rw [called]; rfl⟩
  · rw [work.uncompensated] at held; cases held

/-- **Entering a scope occurrence keeps the split.** -/
theorem enterScope_split {frame : Bool} (formed : WellFormed program s) (split : Split program s) (work : Work program s)
    {element : ElementId} {parent : ScopeOccurrenceId} (stands : parent ∈ scopeIds s) {owner : Option OccurrenceId}
    (source : Laws.Flow.EntrySource s element parent owner) (locals : List (String × Value)) :
    Split program (s.enterScope element parent locals owner frame).1 := by
  have keyed : (s.scopes.map (·.id)).Nodup := formed.distinct.scopes
  have fresh := scopes_fresh formed (parent := parent) (element := element)
  rw [enterScope_eq]
  intro entry inside holder held linked
  rw [scopes_eq] at inside held
  rcases mem_scopeList_insert_sub held with rfl | old
  · -- Nothing lies below a key never issued.
    exfalso
    have up : parent.child element (.fresh s.issuing s.issueNext) ∈ scopeIds s ∨
        entry.id = parent.child element (.fresh s.issuing s.issueNext) := by
      rcases mem_scopeList_insert_sub inside with rfl | kept
      · exact .inr rfl
      · exact .inl (parent_mem formed.rooted (by rw [scopes_eq]; exact kept) linked)
    rcases up with standing | same
    · obtain ⟨old, member, named⟩ := List.mem_map.mp standing
      exact fresh old member named
    · rcases mem_scopeList_insert_sub inside with rfl | kept
      · simp only [ScopeOccurrence.parent, ScopeOccurrenceId.parent?_child, Option.some.injEq] at linked
        obtain ⟨old, member, named⟩ := List.mem_map.mp stands
        exact fresh old member (named.trans linked)
      · exact fresh entry (by rw [scopes_eq]; exact kept) same
  · have old : holder ∈ s.scopes := by rw [scopes_eq]; exact old
    rcases mem_scopeList_insert_sub inside with rfl | kept
    · simp only [ScopeOccurrence.parent, ScopeOccurrenceId.parent?_child, Option.some.injEq] at linked
      subst linked
      exact ⟨element, rfl, source_at work old keyed source⟩
    · exact split entry (by rw [scopes_eq]; exact kept) holder old linked

/-- What a change must keep for the split: no new scope occurrence, and each kept one's owner as it was. -/
theorem Split.shrink (split : Split program s) (scopes : ∀ entry ∈ t.scopes, entry ∈ s.scopes)
    (owners : ∀ entry ∈ t.scopes, ∀ owner, entry.occurrence = some owner → ∀ o ∈ s.occurrences, o.id = owner →
      ∃ kept ∈ t.occurrences, kept.id = owner ∧ kept.continuation = o.continuation) : Split program t := by
  intro entry inside holder held linked
  obtain ⟨element, named, at_⟩ := split entry (scopes entry inside) holder (scopes holder held) linked
  refine ⟨element, named, ?_⟩
  cases owned : entry.occurrence with
  | none => rw [owned] at at_; exact at_
  | some owner =>
    rw [owned] at at_
    obtain ⟨o, member, same, lies⟩ := at_
    obtain ⟨kept, stands, id, continuation⟩ := owners entry inside owner owned o member same
    exact ⟨kept, stands, id, continuation ▸ lies⟩

/-- **Every removal keeps the split**: a scope occurrence that still stands has its owner still (`Owned.scopeOwners`). -/
theorem Split.removed (split : Split program s) (formed : WellFormed program s) (after : WellFormed program t)
    (scopes : ∀ entry ∈ t.scopes, entry ∈ s.scopes) (occurrences : ∀ o ∈ t.occurrences, o ∈ s.occurrences) :
    Split program t :=
  split.shrink scopes fun entry inside owner owned o member same => by
    obtain ⟨kept, stands, id, -⟩ := after.owned.scopeOwners entry inside owner owned
    obtain rfl := nodup_map_eq formed.distinct.occurrences (occurrences kept stands) member (id.trans same.symm)
    exact ⟨kept, stands, id, rfl⟩

/-- **Putting an occurrence keeps the split**: an owner has begun, so a reservation begun or replaced is none. -/
theorem Split.put (split : Split program s) (formed : WellFormed program s) (scopes : t.scopes = s.scopes)
    (occurrences : ∀ o ∈ s.occurrences, o.begun = true → o ∈ t.occurrences) : Split program t :=
  split.shrink (fun _ inside => scopes ▸ inside) fun entry inside owner owned o member same => by
    obtain ⟨own, stands, id, begun⟩ := formed.owned.scopeOwners entry (scopes ▸ inside) owner owned
    obtain rfl := nodup_map_eq formed.distinct.occurrences stands member (id.trans same.symm)
    exact ⟨own, occurrences own stands begun, id, rfl⟩

/-- **A real search keeps the place.** At a scope occurrence the search reads as ordinary, the element it was entered for
is on the level of the one around it, so its boundaries fire on their level. `covered` is the fact the hook contract
owes: an unowned scope occurrence below another is an instance of a running loop. -/
theorem search_level (split : Split program s) (formed : WellFormed program s)
    (covered : ∀ entry ∈ s.scopes, entry.occurrence = none → entry.parent.isSome = true →
      instanceRunning (fun body => (s.scopeOf? body).bind (·.occurrence)) s.slots.multiInstanceMap entry.id = true)
    {entry holder : ScopeOccurrence} (inside : entry ∈ s.scopes) (held : holder ∈ s.scopes)
    (linked : entry.parent = some holder.id) (ordinary : scopeRole s entry.id = .ordinary) :
    ∃ element, entry.element = some element ∧ ilParent program element = level holder := by
  obtain ⟨element, named, at_⟩ := split entry inside holder held linked
  refine ⟨element, named, ?_⟩
  have found := scopeOf?_of_mem formed.distinct.scopesKeyed inside
  rw [Laws.Hooks.scopeRole_def] at ordinary
  cases owned : entry.occurrence with
  | none =>
    have runs := covered entry inside owned (by rw [linked]; rfl)
    simp only [runs, Bool.or_true, if_true] at ordinary
    split at ordinary <;> cases ordinary
  | some owner =>
    rw [owned] at at_
    obtain ⟨o, member, same, ⟨-, lies⟩ | ⟨body, -⟩⟩ := at_
    · exact lies
    · have looked : s.occurrence? owner = some o := same ▸ occurrence?_of_mem formed.distinct.occurrencesKeyed member
      simp only [found, Option.bind_some, owned, looked, Option.any_some, body, Bool.true_or, if_true] at ordinary
      split at ordinary <;> cases ordinary

end K5bSplit

#print axioms K5bSplit.enterScope_split
#print axioms K5bSplit.search_level
