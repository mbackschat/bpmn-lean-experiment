module

public import Kernel.Proofs.Former.LevelLane

/-! # Proofs: the former lanes, the level lane across a step's own phases

What begins, reserves and starts keeps the level lane (`Kernel.Proofs.Former.LevelLane`), read off where the step took it
from: a begin off the flow token, the queued begin or the root's top level (`LevelLane.begunAt`), a reservation off the
queued occurrence that asks for it, and a completing reservation off the queued completion that names it
(`LevelLane.startedAt`), which is the one phase that needs `CompletesInPlace`. Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Proofs.Former

open Kernel
open Kernel.Laws.State (WellFormed scopeIds ilParent Queued Within StrictlyWithin)

variable {program : Program} {s t : State} {le : Issue → Issue → Bool}

/-- `WellFormed` with the placement lane and the level lane. -/
def Leveled (program : Program) (s : State) : Prop := WellFormed program s ∧ PlacedLane program s ∧ LevelLane program s

/-- The root holds a process's top level. -/
theorem root_level (formed : WellFormed program s) (placed : PlacedLane program s) {holder : ScopeOccurrence}
    (inside : holder ∈ s.scopes) (named : holder.id = State.root) : scopeLevel holder = none := by
  unfold scopeLevel
  rw [(placed.rootBare holder inside).mpr ((formed.rooted.2.1 holder inside).mpr named)]
  split <;> rfl

/-- An element found by its own identifier lies in its header's parent. -/
theorem ilParent_member (refs : Laws.IL.ReferencesPlaced program) {element : Element} (member : element ∈ program.elements) :
    ilParent program element.header.id = element.header.parent :=
  Laws.State.ilParent_of_element (element?_member refs.ids member)

/-! ## Beginning -/

/-- The element a taken flow token ends at is on the level its scope occurrence holds. -/
theorem takenFlow_level {flow : FlowId} {scope : ScopeOccurrenceId} {source : Option FlowSource} {target : ElementId}
    (taken : Laws.Step.TakenFlow (Leveled program) program flow scope source s) (ends : program.target? flow = some target) :
    OnLevel program s target scope := by
  obtain ⟨queue, popped, held, ⟨took, scopes, -⟩⟩ := taken
  obtain ⟨_, found, made⟩ := took.found
  refine (held.2.2.tokens flow scope source (Laws.State.mem_allQueuedTokens_of found) target ends).under fun _ inside _ => ?_
  rw [scopes, made, Laws.State.takeToken_eq] at inside
  exact inside

/-- **Where a begin's work lies**, read off its origin (`Laws.Step.BeginOrigin`). -/
theorem beginOrigin_lies (refs : Laws.IL.ReferencesPlaced program) (formed : WellFormed program s)
    (placed : PlacedLane program s) {pick : Laws.Step.Pick} {request : BeginRequest}
    (origin : Laws.Step.BeginOrigin pick (fun _ => Leveled program) program s request) : BeginLies program s request := by
  rcases origin with ⟨flows, unreserved, fresh⟩ | ⟨queue, held, dequeued, -⟩
  · refine ⟨flows ▸ OnLevel.lies ?_, fun _ named => by rw [unreserved] at named; cases named⟩
    rcases fresh with ⟨flow, left, ⟨ends, -⟩, taken⟩ | ⟨rooted, -, top, ⟨member, named⟩⟩
    · exact takenFlow_level taken ends
    · intro holder inside at_
      rw [root_level formed placed inside (at_.trans rooted), ← named, ilParent_member refs (Laws.IL.mem_children member)]
      exact Laws.IL.children_parent member
  · rcases dequeued.queued with ⟨_, found, made⟩ | ⟨_, found, made⟩
    · subst made
      exact (held.2.2.begins request (.inl (Laws.State.mem_allSignals_of found))).under fun _ inside _ => inside
    · rw [Laws.State.takeToken_eq] at made
      subst made
      exact (held.2.2.begins request (.inr (Laws.State.mem_allQueuedTokens_of found))).under fun _ inside _ => inside

/-- **A begin keeps the lane** (`Work.begun` for work that begins): the begun occurrence is of the requested element or of
the reservation the request names, continues as the request says, and lies where the request does. -/
theorem LevelLane.begunAt (formed : WellFormed program s) (lane : LevelLane program s) {request : BeginRequest}
    {role : ActivationRole} {sourceType : String} (stands : Laws.Step.ScopeStands s request.scope)
    (admitted : Laws.Step.Admitted s request)
    (bodied : role = .multiInstanceBody → ∀ body, request.continuation ≠ .multiInstance body) (lies : BeginLies program s request) :
    LevelLane program (s.beginOccurrence request role sourceType).1 := by
  have begins := Laws.State.beginOccurrence_begins (state := s) request (fun _ => formed.distinct.occurrencesKeyed) role sourceType
  have present : request.scope ∈ Laws.State.standingKeys s := stands_present stands
  have claim : ∀ id, request.reserved = some id → Laws.State.Startable s request.scope id ∧ Laws.State.Unclaimed s id :=
    fun id named => admitted.2.1 id (by simp [Laws.State.names, named])
  have fresh : ¬ Laws.State.OccurrenceIssued s (s.beginOccurrence request role sourceType).2.id →
      ∀ leave writes rule, Signal.complete (s.beginOccurrence request role sourceType).2.id leave writes rule ∉
        Laws.State.allSignals s := fun unissued leave writes rule queued =>
    unissued (formed.queue.completes _ leave writes rule queued).1
  refine lane.within formed begins.scopes (fun o inside begun => ?_) (fun o inside => ?_)
    (fun _ inside => .inl (begins.slots ▸ inside)) (fun _ inside => .inl (begins.tokens ▸ inside))
    (fun _ inside => .inl (begins.signals ▸ inside))
  · -- What the begin replaces is unbegun.
    refine (begins.occurrences formed.distinct.occurrencesKeyed).mem_iff.mpr
      (List.mem_append_left _ (List.mem_filter.mpr ⟨inside, ?_⟩))
    have unnamed : request.reserved ≠ some o.id := fun named => by
      have := ((claim o.id named).1.2 o inside rfl).1
      rw [begun] at this; cases this
    have other : o.id ≠ (s.beginOccurrence request role sourceType).2.id := fun same => by
      rcases begins.source with ⟨reserved, kept⟩ | ⟨_, moved⟩ | made
      · exact unnamed (by rw [same, kept.id]; exact kept.named)
      · exact moved.fresh formed.issuer present (same ▸ formed.issued.occurrences o inside)
      · exact made.fresh formed.issuer present (same ▸ formed.issued.occurrences o inside)
    simpa using ⟨other, unnamed⟩
  · rcases begins.mem_occurrences inside with old | rfl
    · exact .inl old
    refine .inr ⟨fun _ => ?_, fun unbegun => ?_, fun body => ⟨begins.isBegun, ?_⟩, .inr ?_⟩
    · rw [begins.scope, begins.continued]
      rcases begins.source with ⟨reserved, kept⟩ | ⟨reserved, moved⟩ | made
      · rw [kept.element, ← formed.owned.occurrenceElements reserved kept.member]; exact lies.reserved _ kept.named
      · rw [moved.element, ← formed.owned.occurrenceElements reserved moved.member]; exact lies.reserved _ moved.named
      · rw [made.element]; exact lies.element
    · rw [begins.isBegun] at unbegun; cases unbegun
    · -- A reservation is no body, and a fresh body's request begins no instance.
      have unbodied : ∀ reserved ∈ s.occurrences, request.reserved = some reserved.id → reserved.role ≠ .multiInstanceBody :=
        fun reserved inside named body => by
          have := ((claim _ named).1.2 reserved inside rfl).1
          rw [(lane.bodies reserved inside body).1] at this; cases this
      rcases begins.source with ⟨reserved, kept⟩ | ⟨reserved, moved⟩ | made
      · exact absurd (kept.role ▸ body) (unbodied reserved kept.member kept.named)
      · exact absurd (moved.role ▸ body) (unbodied reserved moved.member moved.named)
      · rw [begins.continued]
        have free := bodied (made.roled ▸ body)
        cases into : request.continuation.body? with
        | none => rfl
        | some _ =>
          obtain ⟨body, same⟩ := Continuation.body?_isSome.mp (by rw [into]; rfl)
          exact absurd same (free body)
    · rcases begins.source with ⟨reserved, kept⟩ | ⟨_, moved⟩ | made
      · rw [kept.id]; exact (claim _ kept.named).2.2.1
      · exact fresh (moved.fresh formed.issuer present)
      · exact fresh (made.fresh formed.issuer present)

/-! ## Reserving -/

/-- A reservation that lies as the lane reads one keeps it: its key was never issued. -/
theorem LevelLane.reservedAt (formed : WellFormed program s) (lane : LevelLane program s) {element : ElementId}
    {scope : ScopeOccurrenceId} (stands : scope ∈ scopeIds s) {role : ActivationRole} {continuation : Continuation}
    {released : Option FlowSource}
    (unbodied : role ≠ .multiInstanceBody) (lies : LiesAt program s continuation element scope ∨
      (role = .element ∧ continuation = .flow ∧ StartBelow program s element scope)) :
    LevelLane program (s.reserve element scope role continuation released).1 := by
  have reserves := Laws.State.reserve_reserves s element scope role continuation released
  refine lane.within formed reserves.scopes (fun o inside _ => ?_) (fun o inside => ?_)
    (fun _ inside => .inl (reserves.slots ▸ inside)) (fun _ inside => .inl (reserves.tokens ▸ inside))
    (fun _ inside => .inl (reserves.signals ▸ inside))
  · exact reserves.mem_of inside
  rcases reserves.mem_occurrences inside with old | rfl
  · exact .inl old
  have unissued := reserves.fresh formed.issuer (by rw [reserves.placed]; exact stands)
  refine .inr ⟨fun begun => (by rw [reserves.unbegun] at begun; cases begun), fun _ => ?_,
    fun body => absurd (reserves.role ▸ body) unbodied, .inr fun leave writes rule queued => unissued (formed.queue.completes _ leave writes rule queued).1⟩
  unfold ReservedAt
  rw [reserves.kind, reserves.placed, reserves.continued, reserves.role]
  exact lies

/-- A reservation taken off a queue that kept the lane is on the level it reserves at (`Laws.State.Popped`). -/
theorem popped_level {element : ElementId} {scope : ScopeOccurrenceId} {leave : Leave} {writes : List (String × Value)}
    {rule : WriteRule} {offers : List WriteEvent}
    (popped : Laws.State.Popped (Leveled program) (.occur element scope leave writes rule offers) s) :
    OnLevel program s element scope := by
  obtain ⟨queue, _, held, ⟨found, made⟩⟩ := popped
  subst made
  exact (held.2.2.occurs _ _ _ _ _ _ (Laws.State.mem_allSignals_of found)).under fun _ inside _ => inside

/-! ## Completing -/

/-- Starting a completing reservation keeps the lane where its work will lie where it stands. -/
theorem LevelLane.started (formed : WellFormed program s) (lane : LevelLane program s) {occurrence : Occurrence}
    (member : occurrence ∈ s.occurrences) (sourceType : String)
    (lies : occurrence.begun = false → LiesAt program s occurrence.continuation occurrence.element occurrence.scope) :
    LevelLane program (s.startReserved occurrence sourceType).1 := by
  cases begun : occurrence.begun with
  | true => rw [Laws.State.startReserved_begun s sourceType begun]; exact lane
  | false =>
    have starts := Laws.State.startReserved_starts s sourceType begun
    refine lane.within formed starts.scopes (fun o inside begun' => ?_) (fun o inside => ?_)
      (fun _ inside => .inl (starts.slots ▸ inside)) (fun _ inside => .inl (starts.tokens ▸ inside))
      (fun _ inside => .inl (starts.signals ▸ inside))
    · refine (starts.occurrences formed.distinct.occurrencesKeyed member).mem_iff.mpr (List.mem_map.mpr ⟨o, inside, ?_⟩)
      refine ite_eq_right fun same => ?_
      rw [Laws.State.nodup_map_eq formed.distinct.occurrences inside member same, begun] at begun'; cases begun'
    · rcases starts.mem_occurrences inside with old | rfl
      · exact .inl old
      · exact .inr ⟨fun _ => lies begun, fun unbegun => (by cases unbegun),
          fun body => ⟨rfl, (lane.bodies occurrence member body).2⟩, .inl ⟨occurrence, member, rfl, rfl, rfl⟩⟩

/-- **The completion pipeline's start phase keeps the lane** (`Laws.Step.PipelinePhases.startReserved`) once the queue the
completion was taken from completes in place: a completion names an occurrence whose work lies where it stands, and the
reservation a queued occurrence makes lies on its level. -/
theorem LevelLane.startedAt (formed : WellFormed program s) (lane : LevelLane program s) {occurrence : Occurrence}
    (member : occurrence ∈ s.occurrences) (sourceType : String)
    (origin : Laws.Step.CompletionFrom (fun t => Leveled program t ∧ CompletesInPlace program t) s occurrence.id) :
    LevelLane program ((s.startReserved occurrence sourceType).1.closeOwnItems occurrence.id) := by
  have started := lane.started formed member sourceType fun unbegun => by
    rcases origin with ⟨held, holds, ⟨leave, writes, rule, queued⟩, ⟨_, _, rfl⟩⟩ |
        ⟨held, element, scope, ⟨holds, stands, rfl, ⟨named, leave, writes, ⟨rule, offers, popped⟩⟩⟩⟩
    · exact (holds.2 _ leave writes rule queued occurrence member rfl unbegun).under fun _ inside _ => inside
    · have reserves := Laws.State.reserve_reserves held element scope
      have fresh := reserves.fresh holds.1.1.issuer (by rw [reserves.placed]; exact stands_present stands)
      obtain rfl : occurrence = (held.reserve element scope).2 := by
        rcases reserves.mem_occurrences member with old | new
        · exact absurd (named ▸ holds.1.1.issued.occurrences occurrence old) fresh
        · exact new
      rw [reserves.kind, reserves.placed, reserves.continued]
      exact (popped_level (popped.imp fun _ held => held.1)).lies.under fun _ inside _ => reserves.scopes ▸ inside
  refine started.frame ?_
  rw [Laws.State.closeOwnItems_def]
  exact .same (idle := .unmark (marked := []) (by rw [Laws.State.busyMark_nil] <;> rfl) rfl fun _ inside => inside)
    (reachStep := .shift [] _ (by simp only [Laws.State.reachMark_nil] <;> rfl) rfl rfl)

end Kernel.Proofs.Former
