module

public import Kernel.Proofs.Concurrency.EqualThrow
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

/-- A retained record names a handler of its subject and stands where its subject was handed up to. -/
def RetainedSeated (program : Program) (s : State) : Prop :=
  ∀ record ∈ s.slots.compensation.retained.values, ∀ holder ∈ s.scopes, holder.id = record.scope →
    KeptAt program holder record.subject ∧ ∀ handler, record.handler = some handler →
      ∃ subject found, program.element? record.subject = some subject ∧ handler ∈ handlersAt subject ∧
        program.element? handler = some found

/-- **The records a Compensation throw takes name handlers of the throw** (`Feature.Compensation.compensate`'s `selected`). -/
theorem taken_handlersOf {ctx : Ctx} {s : State} (il : ILThrows ctx.program) (walked : Walked ctx s)
    (seated : RetainedSeated ctx.program s) {thrower : Element} (thrown : ctx.program.element? thrower.header.id = some thrower)
    (throws : thrower.event?.isSome = true) {scope : ScopeOccurrenceId}
    (stands : ∃ holder ∈ s.scopes, holder.id = scope ∧ Chain ctx.program s holder none ∧ Sees ctx.program thrower.header.id holder)
    (indexed : RetainedIndexed s.slots.compensation) {record : Compensable}
    (taken : record ∈ s.slots.compensation.retainedWithin (Feature.Compensation.visibleScopes ctx s scope)) :
    ∀ handler, record.handler = some handler → ∃ found, ctx.program.element? handler = some found ∧
      HandlersOf ctx.program thrower found := by
  intro handler names
  rw [retainedWithin_eq indexed] at taken
  have within := List.mem_filter.mp taken
  obtain ⟨holder, inside, named, _, sees⟩ := visible_sees il walked (by rw [thrown]; rfl) stands (List.contains_iff_mem.mp within.2)
  obtain ⟨kept, handles⟩ := seated record within.1 holder inside named
  obtain ⟨subject, found, here, listed, known⟩ := handles handler names
  exact ⟨found, known, handlersOf_seen il thrown throws sees kept here listed known⟩

end Kernel.Proofs.Concurrency.Throw
