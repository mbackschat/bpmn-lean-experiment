module

public import Kernel.Proofs.Concurrency.EqualHandlers
public import Kernel.Laws.Compensation
import all Kernel.Feature.Compensation
import all Kernel.State

/-! # Spike: what a Compensation throw takes is what `HandlersOf` names

The producer itself: the walk of `Feature.Compensation.visibleScopes` climbs the chain every scope occurrence carries, so a
record `Signal.compensate` takes into its run has its handler among those `HandlersOf` names for the throw. -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Throw

open Kernel Kernel.Laws.Flow Kernel.Laws.State
open Kernel.Proofs.Concurrency.Bridge
open Kernel.Proofs.Concurrency.Seat

/-- Every scope occurrence carries how it was entered, and the context of a handler is one its run still holds. -/
structure Walked (ctx : Ctx) (s : State) : Prop where
  distinct : Distinct s
  rooted : Rooted s
  chained : ∀ x ∈ s.scopes, ∃ under, Chain ctx.program s x under
  held : ∀ x ∈ s.scopes, x.occurrence = none → ∀ own element, x.element = some own → ctx.program.element? own = some element →
    Handler element → ctx.scopeRole s x.id = .compensationHandler
  starts : ∀ payload start, ctx.eventStart payload = some start → payload.kind.start?.isSome = true

theorem visible_sees {ctx : Ctx} {s : State} (il : ILThrows ctx.program) (walked : Walked ctx s) {thrower : ElementId}
    (known : (ctx.program.element? thrower).isSome = true) {scope at_ : ScopeOccurrenceId}
    (stands : ∃ holder ∈ s.scopes, holder.id = scope ∧ Chain ctx.program s holder none ∧ Sees ctx.program thrower holder)
    (seen : at_ ∈ Feature.Compensation.visibleScopes ctx s scope) :
    ∃ holder ∈ s.scopes, holder.id = at_ ∧ Chain ctx.program s holder none ∧ Sees ctx.program thrower holder := by
  unfold Feature.Compensation.visibleScopes at seen
  suffices climbs : ∀ fuel id, (∃ holder ∈ s.scopes, holder.id = id ∧ Chain ctx.program s holder none ∧
      Sees ctx.program thrower holder) → at_ ∈ Feature.Compensation.visibleScopes.go ctx s fuel id →
      ∃ holder ∈ s.scopes, holder.id = at_ ∧ Chain ctx.program s holder none ∧ Sees ctx.program thrower holder from
    climbs _ _ stands seen
  intro fuel
  induction fuel with
  | zero => intro _ _ seen; simp only [Feature.Compensation.visibleScopes.go, List.not_mem_nil] at seen
  | succ fuel climbs =>
    intro id stands seen
    obtain ⟨holder, inside, named, chain, sees⟩ := stands
    simp only [Feature.Compensation.visibleScopes.go] at seen
    generalize found : s.scopeOf? id = entry at seen
    rcases entry with _ | entry
    · simp only [Option.bind_none, List.mem_singleton] at seen
      exact ⟨holder, inside, named.trans seen.symm, chain, sees⟩
    have same : entry = holder := scope_unique walked.distinct (scopeOf?_some found).1 inside ((scopeOf?_some found).2.trans named.symm)
    subst same
    rcases parentOf : entry.parent with _ | parent
    · simp only [Option.bind_some, parentOf, List.mem_singleton] at seen
      exact ⟨entry, inside, named.trans seen.symm, chain, sees⟩
    simp only [Option.bind_some, parentOf] at seen
    split at seen
    · rename_i climbing
      rcases List.mem_cons.mp seen with same | deeper
      · exact ⟨entry, inside, named.trans same.symm, chain, sees⟩
      refine climbs parent ?_ deeper
      simp only [Bool.and_eq_true, Bool.or_eq_true, Option.any_eq_true, Option.any_some, bne_iff_ne, ne_eq] at climbing
      obtain ⟨ordinary, climbing⟩ := climbing
      -- The scope occurrence climbed out of is of an Event Sub-Process the throw lies in, or the throw's own frame.
      obtain ⟨own, element, ownOf, elementOf, kind⟩ : ∃ own element, entry.element = some own ∧
          ctx.program.element? own = some element ∧ (EventSubProcess element ∨ element.event?.isSome = true) := by
        rcases climbing with ⟨⟨header, payload⟩, scopeOf, started⟩ | frame
        · obtain ⟨element, bound, typed⟩ := Option.bind_eq_some_iff.mp scopeOf
          obtain ⟨own, ownOf, elementOf⟩ := Option.bind_eq_some_iff.mp bound
          obtain ⟨start, started⟩ := Option.isSome_iff_exists.mp started
          obtain ⟨subscription, starts⟩ := Option.isSome_iff_exists.mp (walked.starts _ _ started)
          exact ⟨own, element, ownOf, elementOf, .inl ⟨subscription, header, payload, typed, starts⟩⟩
        · simp only [State.eventFrame, Bool.and_eq_true] at frame
          obtain ⟨event, bound⟩ := Option.isSome_iff_exists.mp frame.2
          obtain ⟨element, bound, typed⟩ := Option.bind_eq_some_iff.mp bound
          obtain ⟨own, ownOf, elementOf⟩ := Option.bind_eq_some_iff.mp bound
          exact ⟨own, element, ownOf, elementOf, .inr (by rw [typed]; rfl)⟩
      have inactive : element.activity? = none := by
        rcases kind with ⟨_, _, _, typed, _⟩ | event
        · rcases activity : element.activity? with _ | found
          · rfl
          · rw [il.nested.activityUnscoped element (by rw [activity]; rfl)] at typed; cases typed
        · exact Laws.Step.event?_activity? event
      have through : Through ctx.program thrower own := by
        obtain ⟨step, climbs, interior | same⟩ := sees
        · obtain ⟨stepElement, stepAt⟩ := climbs.known known
          have up := interior_child interior ownOf elementOf inactive stepAt
          rcases kind with sub | event
          · exact .up climbs stepAt up elementOf sub
          · obtain ⟨scope, scopeAt, isScope⟩ := il.nested.parentsScoped _ _ _ stepAt up
            rw [elementOf] at scopeAt; cases scopeAt
            rw [Laws.Step.event?_scope? event] at isScope; cases isScope
        · rw [ownOf] at same; cases same; exact climbs
      cases chain with
      | root top => rw [parentOf] at top; cases top
      | @entered up _ own' above link named' known' chained seat =>
        rw [ownOf] at named'; cases named'
        exact ⟨up, above, (Option.some.inj (parentOf.symm.trans link)).symm, chained, .climb through known' seat⟩
      | handler _ link named' found' bare _ _ begins =>
        rw [ownOf] at named'; cases named'
        have role := walked.held _ inside bare _ _ ownOf found' begins.1
        rw [named] at role
        exact (ordinary role).elim
    · simp only [List.mem_singleton] at seen
      exact ⟨entry, inside, named.trans seen.symm, chain, sees⟩

/-- A retained record names a handler of its subject and stands where its subject was handed up to, or, an instance's, in the
scope occurrence its Multi-Instance body holds its instances in. -/
def RetainedSeated (program : Program) (s : State) : Prop :=
  ∀ record ∈ s.slots.compensation.retained.values, ∀ holder ∈ s.scopes, holder.id = record.scope →
    (KeptAt program holder record.subject ∨ holder.element = some record.subject) ∧ ∀ handler, record.handler = some handler →
      ∃ subject found, program.element? record.subject = some subject ∧ handler ∈ handlersAt subject ∧
        program.element? handler = some found

/-- **The records a Compensation throw takes name handlers of the throw** (`Feature.Compensation.compensate`'s `selected`). -/
theorem taken_handlersOf {ctx : Ctx} {s : State} (il : ILThrows ctx.program) (walked : Walked ctx s)
    (seated : RetainedSeated ctx.program s) {thrower : Element} (thrown : ctx.program.element? thrower.header.id = some thrower)
    (throws : thrower.event?.isSome = true) {scope : ScopeOccurrenceId}
    (stands : ∃ holder ∈ s.scopes, holder.id = scope ∧ Chain ctx.program s holder none ∧ Sees ctx.program thrower.header.id holder)
    (indexed : RetainedIndexed s.slots.compensation) {record : Compensable}
    (unbodied : ∀ holder ∈ s.scopes, Sees ctx.program thrower.header.id holder → holder.element ≠ some record.subject)
    (taken : record ∈ s.slots.compensation.retainedWithin (Feature.Compensation.visibleScopes ctx s scope)) :
    ∀ handler, record.handler = some handler → ∃ found, ctx.program.element? handler = some found ∧
      HandlersOf ctx.program thrower found := by
  intro handler names
  rw [retainedWithin_eq indexed] at taken
  have within := List.mem_filter.mp taken
  obtain ⟨holder, inside, named, _, sees⟩ := visible_sees il walked (by rw [thrown]; rfl) stands (List.contains_iff_mem.mp within.2)
  obtain ⟨kept, handles⟩ := seated record within.1 holder inside named
  obtain ⟨subject, found, here, listed, known⟩ := handles handler names
  exact ⟨found, known, handlersOf_seen il thrown throws sees (kept.resolve_right (unbodied holder inside sees)) here listed known⟩

/-! ## The records a completion leaves -/

/-- **A completed Scope without a handler hands its records up** (`Feature.Compensation.completed`): they stand where the
Scope's own occurrence does, at the level above it or, a handler's, in its context. -/
theorem kept_moved {program : Program} (il : ILThrows program) {owned target : ScopeOccurrence} {scope : ElementId} {found : Element}
    {subject : ElementId} (known : program.element? scope = some found) (isScope : found.scope?.isSome = true)
    (free : handlersAt found = []) (of_ : owned.element = some scope)
    (kept : ∃ level, Handed program subject level ∧ Interior program owned level) (subjectAt : (program.element? subject).isSome = true)
    (seat : Interior program target scope ∨ target.element = some scope) : KeptAt program target subject := by
  obtain ⟨level, handed, lies⟩ := kept
  obtain ⟨element, at_⟩ : ∃ element, program.element? level = some element := by
    cases handed with
    | refl => exact Option.isSome_iff_exists.mp subjectAt
    | up _ _ _ known => exact ⟨_, known⟩
  have inactive : found.activity? = none := by
    rcases activity : found.activity? with _ | work
    · rfl
    · rw [il.nested.activityUnscoped found (by rw [activity]; rfl)] at isScope; cases isScope
  have parent := interior_child lies of_ known inactive at_
  rcases seat with interior | own
  · exact ⟨scope, .up handed at_ parent known free, .inl interior⟩
  · exact ⟨level, handed, .inl (.inside own (by rw [ilParent_of_element at_]; exact parent))⟩

/-- **The record of an occurrence that leaves by its flows** stands at the level it lies at. -/
theorem kept_retained {program : Program} {target : ScopeOccurrence} {subject : ElementId} (lies : Interior program target subject) :
    KeptAt program target subject := ⟨subject, .refl, .inl lies⟩

/-- A chain stands in every state that holds more scope occurrences. -/
theorem _root_.Kernel.Proofs.Concurrency.Seat.Chain.grow {program : Program} {s t : State} (more : ∀ x ∈ s.scopes, x ∈ t.scopes)
    {x : ScopeOccurrence} {under : Option ElementId} (chain : Chain program s x under) : Chain program t x under := by
  induction chain with
  | root top bare => exact .root top bare
  | entered inside link named known _ seat owned ih => exact .entered (more _ inside) link named known ih seat owned
  | handler inside link named found bare _ throws begins ih => exact .handler (more _ inside) link named found bare ih throws begins
  | group inside link named found plain bare apart _ throws ih =>
    exact .group (more _ inside) link named found plain bare apart ih throws

/-- **The context a run enters for a record its throw took** carries its chain, and every other scope occurrence keeps its
own: `RunsOps.enter` for the sharpened seats. -/
theorem entered_chained {ctx : Ctx} {s t : State} (walked : Walked ctx s) {thrower handler : Element} {up entry : ScopeOccurrence}
    {under : Option ElementId} (scopes : t.scopeMap = s.scopeMap.insert entry.id entry) (unheld : entry.id ∉ scopeIds s)
    (keyed : ScopesKeyed s.scopeMap) (inside : up ∈ s.scopes) (link : entry.parent = some up.id)
    (named : entry.element = some handler.header.id) (bare : entry.occurrence = none)
    (found : ctx.program.element? handler.header.id = some handler) (chain : Chain ctx.program s up under)
    (throws : Throwing ctx.program up under thrower) (begins : HandlersOf ctx.program thrower handler) :
    ∀ x ∈ t.scopes, ∃ under, Chain ctx.program t x under := by
  have old : ∀ x ∈ s.scopes, x ∈ t.scopes := fun x member => by
    rw [scopes_eq] at member ⊢
    rw [scopes]
    refine mem_scopeList.mpr ⟨x.id, ?_⟩
    have at_ := (mem_scopeList_keyed keyed).mp member
    rw [Std.ExtTreeMap.getElem?_insert]
    split
    · rename_i same
      exact (unheld (Std.LawfulEqOrd.eq_of_compare same ▸ List.mem_map.mpr ⟨x, by rw [scopes_eq]; exact member, rfl⟩)).elim
    · exact at_
  intro x member
  rw [scopes_eq, scopes] at member
  obtain ⟨k, at_⟩ := mem_scopeList.mp member
  rw [Std.ExtTreeMap.getElem?_insert] at at_
  split at at_
  · cases at_
    exact ⟨none, .handler (old _ inside) link named found bare (chain.grow old) throws begins⟩
  · obtain ⟨under', chained⟩ := walked.chained x (by rw [scopes_eq]; exact mem_scopeList.mpr ⟨k, at_⟩)
    exact ⟨under', chained.grow old⟩

end Kernel.Proofs.Concurrency.Throw
