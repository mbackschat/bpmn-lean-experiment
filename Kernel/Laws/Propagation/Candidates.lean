module

public import Kernel.Hooks
public import Kernel.Laws.Propagation.Rules
import Kernel.Laws.Step.Elements
import Kernel.Laws.State
public import Kernel.Feature.Propagation.Candidates
import all Kernel.Feature.Propagation.Candidates

/-! # Laws of propagation: the catchers a level of the search offers

What `Kernel.Feature.Propagation.Candidates` offers at a level of the search, read from its bodies: the catcher
`best?` picks is a candidate that catches; a boundary `boundariesOf` lists hangs on the element and is the program's;
the Event Sub-Processes a scope occurrence offers are ones it declares; and what a compensation handler's context fires
is a non-interrupting boundary of the completed subject from a scope occurrence that declares it, while a subject that
does not enclose the handler offers nothing. `Kernel.Laws.Propagation` states the search over them. Nothing
executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.Propagation

open Kernel

/-- No candidate catches among none. -/
theorem best?_nil {α : Type} {ctx : Ctx} {raised : Raised} {trigger : α → Trigger} :
    Feature.Propagation.best? ctx raised trigger [] = none := by
  simp [Feature.Propagation.best?]

/-- The candidate `Propagation.best?` picks is one of the candidates. -/
theorem best?_mem {α : Type} {ctx : Ctx} {raised : Raised} {trigger : α → Trigger} {candidates : List α}
    {chosen : α} {writes : List (String × Value)}
    (found : Feature.Propagation.best? ctx raised trigger candidates = some (chosen, writes)) : chosen ∈ candidates := by
  unfold Feature.Propagation.best? at found
  obtain ⟨⟨caught, candidate⟩, folded, same⟩ := Option.map_eq_some_iff.mp found
  have named : candidate = chosen := congrArg Prod.fst same
  subst named
  refine Laws.State.foldl_keeps (fun chosen => ∀ pair ∈ chosen, pair.2 ∈ candidates) _ candidates none
    (fun chosen candidate inside held pair member => ?_) (by simp) _ folded
  split at member
  · exact held pair member
  · cases member
    exact inside
  · split at member
    · cases member
      exact inside
    · exact held pair member

/-- A fold whose step yields nothing exactly when it started from nothing and the element fails `P` yields nothing
exactly when it starts from nothing and every element fails `P`. -/
theorem foldl_eq_none {β γ : Type} {step : Option β → γ → Option β} {P : γ → Prop}
    (stepNone : ∀ chosen element, step chosen element = none ↔ chosen = none ∧ P element) :
    ∀ (elements : List γ) (start : Option β), elements.foldl step start = none ↔ start = none ∧ ∀ element ∈ elements, P element
  | [], _ => by simp
  | head :: rest, start => by
    rw [List.foldl_cons, foldl_eq_none stepNone rest, stepNone]
    simp [and_assoc]

/-- No candidate is chosen exactly when none catches the raise. -/
theorem best?_eq_none {α : Type} {ctx : Ctx} {raised : Raised} {trigger : α → Trigger} {candidates : List α} :
    Feature.Propagation.best? ctx raised trigger candidates = none ↔
      ∀ candidate ∈ candidates, ctx.catches raised (trigger candidate) = none := by
  unfold Feature.Propagation.best?
  rw [Option.map_eq_none_iff, foldl_eq_none (P := fun candidate => ctx.catches raised (trigger candidate) = none)
    (fun chosen candidate => by
      cases ctx.catches raised (trigger candidate) <;> cases chosen <;> simp
      split <;> simp) candidates none]
  simp

/-- The candidates `Propagation.decidedOnly` keeps are candidates. -/
theorem decidedOnly_mem {α : Type} {origin : Origin} {decidedAt : ScopeOccurrenceId → Bool} {element : α → ElementId}
    {candidates : List α} {kept : α} (inside : kept ∈ Feature.Propagation.decidedOnly origin decidedAt element candidates) :
    kept ∈ candidates := by
  unfold Feature.Propagation.decidedOnly at inside
  split at inside
  · exact inside
  · split at inside
    · exact (List.mem_filter.mp inside).1
    · cases inside

/-- A raise without a decided catch is offered every candidate, so an ordinary thrower's search is unchanged. -/
theorem decidedOnly_ordinary {α : Type} {origin : Origin} {decidedAt : ScopeOccurrenceId → Bool}
    {element : α → ElementId} {candidates : List α} (ordinary : origin.decided = none) :
    Feature.Propagation.decidedOnly origin decidedAt element candidates = candidates := by
  simp [Feature.Propagation.decidedOnly, ordinary]

/-- A re-raise is offered only the element its throw decided, and only where the scope occurrence it decided it in is
accepted: at a level, that level; among the host's boundaries, the scope occurrence the host owns. -/
theorem decidedOnly_decided {α : Type} {origin : Origin} {decidedAt : ScopeOccurrenceId → Bool}
    {element : α → ElementId} {candidates : List α} {kept : α} {decided : DecidedCatch}
    (recorded : origin.decided = some decided)
    (inside : kept ∈ Feature.Propagation.decidedOnly origin decidedAt element candidates) :
    element kept = decided.element ∧ decidedAt decided.scope = true := by
  simp only [Feature.Propagation.decidedOnly, recorded] at inside
  split at inside
  · exact ⟨beq_iff_eq.mp (List.mem_filter.mp inside).2, ‹_›⟩
  · cases inside

/-- What a re-raise catches at a scope occurrence is the catch its throw decided: the scope occurrence and the element
that the detour taken there records again (`exitDetour_records`), so every detour of one throw records the first
search's decision. -/
theorem best?_decidedOnly_records {α : Type} {ctx : Ctx} {raised : Raised} {trigger : α → Trigger} {origin : Origin}
    {scope : ScopeOccurrenceId} {element : α → ElementId} {candidates : List α} {chosen : α}
    {writes : List (String × Value)} {decided : DecidedCatch} (recorded : origin.decided = some decided)
    (found : Feature.Propagation.best? ctx raised trigger
      (Feature.Propagation.decidedOnly origin (· == scope) element candidates) = some (chosen, writes)) :
    ({ scope, element := element chosen } : DecidedCatch) = decided := by
  obtain ⟨named, here⟩ := decidedOnly_decided recorded (best?_mem found)
  cases decided
  simp only [beq_iff_eq] at named here
  rw [named, here]

/-- What a re-raise catches among its host's boundaries is the element its throw decided, at a scope occurrence the
host owns: the catch is checked, not inferred from the host being the owner. -/
theorem best?_decidedOnly_host {α : Type} {ctx : Ctx} {raised : Raised} {trigger : α → Trigger} {origin : Origin}
    {state : State} {element : α → ElementId} {candidates : List α} {chosen : α} {writes : List (String × Value)}
    {decided : DecidedCatch} (recorded : origin.decided = some decided)
    (found : Feature.Propagation.best? ctx raised trigger (Feature.Propagation.decidedOnly origin
      (fun scope => (state.exitOwner? scope).any fun owner => origin.host == some owner.id) element candidates) =
        some (chosen, writes)) :
    element chosen = decided.element ∧ ∃ owner, state.exitOwner? decided.scope = some owner ∧ origin.host = some owner.id := by
  obtain ⟨named, here⟩ := decidedOnly_decided recorded (best?_mem found)
  cases owned : state.exitOwner? decided.scope with
  | none => simp [owned] at here
  | some owner =>
    simp only [owned, Option.any_some, beq_iff_eq] at here
    exact ⟨named, owner, rfl, here⟩

/-- Where nothing catches, nothing kept by `Propagation.decidedOnly` catches. -/
theorem best?_decidedOnly {α : Type} {ctx : Ctx} {raised : Raised} {trigger : α → Trigger} {origin : Origin}
    {decidedAt : ScopeOccurrenceId → Bool} {element : α → ElementId} {candidates : List α}
    (none_ : Feature.Propagation.best? ctx raised trigger candidates = none) :
    Feature.Propagation.best? ctx raised trigger (Feature.Propagation.decidedOnly origin decidedAt element candidates) = none :=
  best?_eq_none.mpr fun _ inside => best?_eq_none.mp none_ _ (decidedOnly_mem inside)

/-- A boundary `Propagation.boundariesOf` lists lies in the envelope of the element it was asked for. -/
theorem boundariesOf_envelope {ctx : Ctx} {element : ElementId} {boundary : Boundary}
    (member : boundary ∈ Feature.Propagation.boundariesOf ctx element) :
    ∃ envelope, (ctx.program.element? element).bind (·.envelope?) = some envelope ∧ boundary ∈ envelope.boundaries := by
  unfold Feature.Propagation.boundariesOf at member
  cases found : (ctx.program.element? element).bind (·.envelope?) with
  | none => simp [found] at member
  | some envelope =>
    rw [found] at member
    exact ⟨envelope, rfl, member⟩

/-- A boundary `Propagation.boundariesOf` lists is one of the program's. -/
theorem boundariesOf_boundaryOf {ctx : Ctx} {element : ElementId} {boundary : Boundary}
    (member : boundary ∈ Feature.Propagation.boundariesOf ctx element) : Laws.IL.BoundaryOf ctx.program boundary.id :=
  let ⟨_, found, inside⟩ := boundariesOf_envelope member
  Laws.IL.boundaryOf_envelope found inside

/-- A boundary `Propagation.boundariesOf` lists hangs on the element it was asked for and lists its own outgoing
flows. -/
theorem boundariesOf_sourced {ctx : Ctx} {element : ElementId} {boundary : Boundary}
    (member : boundary ∈ Feature.Propagation.boundariesOf ctx element) :
    Laws.Flow.Linked ctx.program element boundary.id ∧
      ∀ flow ∈ boundary.outgoing, Laws.Flow.Lists ctx.program boundary.id flow := by
  obtain ⟨envelope, found, member⟩ := boundariesOf_envelope member
  obtain ⟨host, located, has⟩ := Option.bind_eq_some_iff.mp found
  exact ⟨.inr (.inr (.inr (.inl ⟨host, envelope, located, has, boundary, member, rfl⟩))),
    fun _ inside => .inr ⟨host, Laws.IL.element?_mem located, envelope, has, boundary, member, rfl, inside⟩⟩

/-- The candidate `Propagation.best?` picks catches the event. -/
theorem best?_catches {α : Type} {ctx : Ctx} {raised : Raised} {trigger : α → Trigger} {candidates : List α}
    {chosen : α} {writes : List (String × Value)}
    (found : Feature.Propagation.best? ctx raised trigger candidates = some (chosen, writes)) :
    (ctx.catches raised (trigger chosen)).isSome := by
  unfold Feature.Propagation.best? at found
  obtain ⟨⟨caught, candidate⟩, folded, same⟩ := Option.map_eq_some_iff.mp found
  have named : candidate = chosen := congrArg Prod.fst same
  subst named
  have kept : ctx.catches raised (trigger candidate) = some caught := by
    refine Laws.State.foldl_keeps (fun chosen => ∀ pair ∈ chosen, ctx.catches raised (trigger pair.2) = some pair.1) _
      candidates none (fun chosen candidate _ held pair member => ?_) (by simp) _ folded
    split at member
    · exact held pair member
    · cases member
      assumption
    · split at member
      · cases member
        assumption
      · exact held pair member
  simp [kept]

/-- An Event Sub-Process `Propagation.eventSubProcesses` offers is a child the scope occurrence declares, started by
the subscription `Ctx.eventStart` reads of it, under its own identifier. -/
theorem eventSubProcesses_mem {ctx : Ctx} {state : State} {occurrence : ScopeOccurrence}
    {handler : ElementId × Subscription × Bool}
    (member : handler ∈ Feature.Propagation.eventSubProcesses ctx state occurrence) :
    ∃ child ∈ state.childrenOf ctx.program occurrence.id, ∃ header payload, child.scope? = some (header, payload) ∧
      ctx.eventStart payload = some (handler.2.1, handler.2.2) ∧ header.id = handler.1 := by
  unfold Feature.Propagation.eventSubProcesses Feature.Propagation.startsOf at member
  obtain ⟨child, inside, made⟩ := List.mem_filterMap.mp member
  obtain ⟨⟨header, payload⟩, isScope, made⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨⟨start, interrupting⟩, started, same⟩ := Option.map_eq_some_iff.mp made
  cases same
  exact ⟨child, inside, header, payload, isScope, started, rfl⟩

/-- The candidates `Propagation.handlerCandidates` offers are Event Sub-Processes the scope occurrence declares. -/
theorem handlerCandidates_mem {ctx : Ctx} {origin : Origin} {state : State} {occurrence : ScopeOccurrence}
    {handler : ElementId × Subscription × Bool}
    (member : handler ∈ Feature.Propagation.handlerCandidates ctx origin state occurrence) :
    handler ∈ Feature.Propagation.eventSubProcesses ctx state occurrence := by
  unfold Feature.Propagation.handlerCandidates at member
  dsimp only at member
  split at member
  · cases member
  · split at member
    · exact member
    · split at member
      · cases member
      · exact (List.mem_filter.mp member).1

/-- A raise whose chain holds nothing inside `occurrence` and whose origin element is none of the Event Sub-Processes
`occurrence` declares is offered every one of them: every raise but an Error exit's re-raise from an Event Sub-Process
(R-22), whose origin alone names one, keeps the candidates it had before its origin element counted as held. -/
theorem handlerCandidates_ordinary {ctx : Ctx} {origin : Origin} {state : State} {occurrence : ScopeOccurrence}
    (unheld : Feature.Propagation.heldOnChain state occurrence.id (state.scopeMap.size + 1) origin.scope = none)
    (ordinary : ∀ handler ∈ Feature.Propagation.eventSubProcesses ctx state occurrence, handler.1 ≠ origin.element) :
    Feature.Propagation.handlerCandidates ctx origin state occurrence =
      Feature.Propagation.eventSubProcesses ctx state occurrence := by
  have absent : (Feature.Propagation.eventSubProcesses ctx state occurrence).find? (·.1 == origin.element) = none :=
    List.find?_eq_none.mpr fun handler inside same => ordinary handler inside (beq_iff_eq.mp same)
  simp [Feature.Propagation.handlerCandidates, unheld, Feature.Propagation.wrapsOwnScope, absent]

/-- An Event Sub-Process re-raising from directly inside `occurrence`, with nothing inside `occurrence` held on the
chain, is not offered to itself, and an interrupting one, still standing, leaves `occurrence` offering none. -/
theorem handlerCandidates_origin {ctx : Ctx} {origin : Origin} {state : State} {occurrence : ScopeOccurrence}
    {start : Subscription} {interrupting : Bool}
    (unheld : Feature.Propagation.heldOnChain state occurrence.id (state.scopeMap.size + 1) origin.scope = none)
    (running : (Feature.Propagation.eventSubProcesses ctx state occurrence).find? (·.1 == origin.element) =
      some (origin.element, start, interrupting)) :
    Feature.Propagation.handlerCandidates ctx origin state occurrence =
      if interrupting then [] else
        (Feature.Propagation.eventSubProcesses ctx state occurrence).filter (·.1 != origin.element) := by
  simp [Feature.Propagation.handlerCandidates, unheld, Feature.Propagation.wrapsOwnScope, running]

/-- Right after a compensation handler's context the search offers Event Sub-Processes the scope occurrence declares,
every one unless an interrupting one runs there (`Propagation.jumpCandidates`). -/
theorem jumpCandidates_mem {ctx : Ctx} {state : State} {occurrence : ScopeOccurrence}
    {handler : ElementId × Subscription × Bool}
    (member : handler ∈ Feature.Propagation.jumpCandidates ctx state occurrence) :
    handler ∈ Feature.Propagation.eventSubProcesses ctx state occurrence := by
  unfold Feature.Propagation.jumpCandidates at member
  dsimp only at member
  split at member
  · cases member
  · exact member

/-- The candidates an ordinary scope occurrence offers (`Propagation.levelCandidates`) are Event Sub-Processes it
declares. -/
theorem levelCandidates_mem {ctx : Ctx} {origin : Origin} {state : State} {occurrence : ScopeOccurrence}
    {jumped : Option (Option ElementId)} {handler : ElementId × Subscription × Bool}
    (member : handler ∈ Feature.Propagation.levelCandidates ctx origin state occurrence jumped) :
    handler ∈ Feature.Propagation.eventSubProcesses ctx state occurrence := by
  cases jumped with
  | none => exact handlerCandidates_mem member
  | some _ => exact jumpCandidates_mem member

/-- The Event Sub-Processes a search's candidates at an ordinary scope occurrence name are ones it declares
(`Feature.Propagation.eventSubProcesses`). -/
theorem levelCandidates_children {ctx : Ctx} {origin : Origin} {state : State} {occurrence : ScopeOccurrence}
    {jumped : Option (Option ElementId)} {handler : ElementId × Subscription × Bool}
    (member : handler ∈ Feature.Propagation.levelCandidates ctx origin state occurrence jumped) :
    ∃ child ∈ state.childrenOf ctx.program occurrence.id, child.header.id = handler.1 := by
  obtain ⟨child, inside, header, rest⟩ := eventSubProcesses_mem (levelCandidates_mem member)
  obtain ⟨_, scoped_, -, named⟩ := rest
  exact ⟨child, inside, by rw [Laws.Step.scope?_header scoped_]; exact named⟩

/-- The boundaries a compensation handler's context offers are the compensated subject's. -/
theorem contextCandidates_boundaries {ctx : Ctx} {state : State} {record : Compensable} {raising : Option ElementId}
    {boundary : Boundary} (member : boundary ∈ (Feature.Propagation.contextCandidates ctx state record raising).2) :
    boundary ∈ Feature.Propagation.boundariesOf ctx record.subject := by
  unfold Feature.Propagation.contextCandidates at member
  dsimp only at member
  split at member
  · exact member
  · simp at member

/-- What a compensation handler's context fires (`Propagation.contextCatcher`): one of the compensated subject's
boundaries, neither interrupting nor catching a Cancel, from a scope occurrence that stands, is no compensation context
and declares the subject. -/
theorem contextCatcher_some {ctx : Ctx} {raised : Raised} {state : State} {record : Compensable}
    {raising : Option ElementId} {boundary : Boundary}
    {writes : List (String × Value)}
    (found : Feature.Propagation.contextCatcher ctx raised state record raising = .ok (some (boundary, writes))) :
    boundary ∈ Feature.Propagation.boundariesOf ctx record.subject ∧ boundary.interrupting = false ∧
      raised.isCancel = false ∧ (∃ entry ∈ state.scopes, entry.id = record.scope) ∧
      (∃ child ∈ state.childrenOf ctx.program record.scope, child.header.id = record.subject) ∧
      ctx.scopeRole state record.scope ≠ .compensationHandler := by
  unfold Feature.Propagation.contextCatcher at found
  dsimp only at found
  split at found
  · simp at found
  · split at found
    · simp at found
    · rename_i chosen writes bounded
      have inside := contextCandidates_boundaries (best?_mem bounded)
      split at found
      · simp at found
      · rename_i interrupts
        split at found
        · simp at found
        · rename_i placed
          cases found
          simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at interrupts
          simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, List.any_eq_true, beq_iff_eq]
            at placed
          obtain ⟨⟨standing, ordinary⟩, child, childIn, childNamed⟩ := placed
          exact ⟨inside, interrupts.1, interrupts.2, Laws.State.mem_of_stands standing, ⟨child, childIn, childNamed⟩,
            by simpa using ordinary⟩

/-- A compensation handler's context offers nothing of a subject that does not enclose the handler the raise runs in,
`raising` (R1 of the #159 review): the search goes on from the scope occurrence holding the record. -/
theorem contextCatcher_unenclosed {ctx : Ctx} {raised : Raised} {state : State} {record : Compensable}
    {raising : Option ElementId}
    (apart : raising.any (Feature.Propagation.within ctx record.subject (ctx.program.elements.length + 1)) = false) :
    Feature.Propagation.contextCatcher ctx raised state record raising = .ok none := by
  simp [Feature.Propagation.contextCatcher, Feature.Propagation.contextCandidates, apart, Feature.Propagation.best?]

end Kernel.Laws.Propagation
