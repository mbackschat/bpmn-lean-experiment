module

public import Kernel.Proofs.Former.LevelSites

/-! # Proofs: the former lanes, no completion starts a reservation below its level

The completion pipeline may start a standing reservation where it stands (`Laws.Step.PipelinePhases.startReserved`). An
Event Sub-Process's start is reserved one level below its scope occurrence, so starting it there would put begun work off
its level. No feature queues such a completion, and `CompletesInPlace` says so of the queue. It carries across every
operation from what the producer knows of the occurrence it completes (`NoStart`), but not across
`Proofs.Frame.Unmoved`, which admits any completion that names no flow (`completion_unframed`); so it is apart from
`LevelLane`, and `LevelLane.startedAt` takes it. Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Proofs.Former

open Kernel
open Kernel.Laws.State (WellFormed scopeIds ilParent Queued Within StrictlyWithin)

variable {program : Program} {s t : State}

/-- Every standing occurrence `id` names has begun, is no reservation on its element's own counter, or is no start Event of
an Event Sub-Process. -/
def NoStart (program : Program) (s : State) (id : OccurrenceId) : Prop :=
  ∀ o ∈ s.occurrences, o.id = id → o.begun = true ∨ o.role ≠ .element ∨ ∀ sub, ¬ Laws.State.StartsUnder program o.element sub

/-- A reservation that is no start lies where its work will. -/
theorem NoStart.lies {id : OccurrenceId} (known : NoStart program s id) (lane : LevelLane program s) {o : Occurrence}
    (member : o ∈ s.occurrences) (named : o.id = id) (unbegun : o.begun = false) :
    LiesAt program s o.continuation o.element o.scope := by
  rcases lane.reserved o member unbegun with lies | ⟨role, -, sub, ⟨starts, -⟩⟩
  · exact lies
  · rcases known o member named with begun | other | none_
    · rw [unbegun] at begun; cases begun
    · exact absurd role other
    · exact absurd starts (none_ sub)

/-! ## Carrying it -/

/-- It carries to a state whose reservations `s` held or completes nowhere, which reads each scope occurrence they stand in
as `s` did, and whose completions `s` queued or lie there. -/
theorem CompletesInPlace.carry (inPlace : CompletesInPlace program s) (scopes : ∀ o ∈ t.occurrences, Under s t o.scope)
    (occurrences : ∀ o ∈ t.occurrences, o.begun = false → o ∈ s.occurrences ∨
      ∀ leave writes rule, Signal.complete o.id leave writes rule ∉ Laws.State.allSignals s)
    (signals : ∀ id leave writes rule, Signal.complete id leave writes rule ∈ Laws.State.allSignals t →
      Signal.complete id leave writes rule ∈ Laws.State.allSignals s ∨ ∀ o ∈ t.occurrences, o.id = id → o.begun = false →
        LiesAt program t o.continuation o.element o.scope) : CompletesInPlace program t := by
  intro id leave writes rule queued o member named unbegun
  rcases signals id leave writes rule queued with old | new
  · rcases occurrences o member unbegun with kept | none_
    · exact (inPlace id leave writes rule old o kept named unbegun).under (scopes o member)
    · exact absurd (named ▸ old) (none_ _ _ _)
  · exact new o member named unbegun

/-- Every removal, and every change that queues no completion and adds no reservation, keeps it. -/
theorem CompletesInPlace.shrink (inPlace : CompletesInPlace program s) (scopes : ∀ entry ∈ t.scopes, entry ∈ s.scopes)
    (occurrences : ∀ o ∈ t.occurrences, o.begun = false → o ∈ s.occurrences)
    (signals : ∀ id leave writes rule, Signal.complete id leave writes rule ∈ Laws.State.allSignals t →
      Signal.complete id leave writes rule ∈ Laws.State.allSignals s) : CompletesInPlace program t :=
  inPlace.carry (fun _ _ _ inside _ => scopes _ inside) (fun o member unbegun => .inl (occurrences o member unbegun))
    fun id leave writes rule queued => .inl (signals id leave writes rule queued)

/-- **Queuing a completion** of what its producer knows is no start reserved below keeps it. -/
theorem CompletesInPlace.completed (inPlace : CompletesInPlace program s) (lane : LevelLane program s) {id : OccurrenceId}
    {leave : Leave} {writes : Outputs} {rule : WriteRule} (known : NoStart program s id) :
    CompletesInPlace program (s.signal (.complete id leave writes rule)) := by
  rw [Laws.State.signal_eq]
  refine inPlace.carry (fun _ _ _ inside _ => inside) (fun _ member _ => .inl member) fun other leave writes rule queued => ?_
  rw [Laws.State.allSignals_append] at queued
  rcases List.mem_append.mp queued with old | new
  · exact .inl old
  · cases List.mem_singleton.mp new
    exact .inr fun o member named unbegun => (known.lies lane member named unbegun).under fun _ inside _ => inside

/-- Queuing any other signal keeps it. -/
theorem CompletesInPlace.signalled (inPlace : CompletesInPlace program s) {signal : Signal}
    (other : ∀ id leave writes rule, signal ≠ .complete id leave writes rule) : CompletesInPlace program (s.signal signal) := by
  rw [Laws.State.signal_eq]
  refine inPlace.shrink (fun _ inside => inside) (fun _ member _ => member) fun id leave writes rule queued => ?_
  rw [Laws.State.allSignals_append] at queued
  exact (List.mem_append.mp queued).elim (·) fun new => absurd (List.mem_singleton.mp new).symm (other _ _ _ _)

/-- A begin keeps it: it adds a begun occurrence. -/
theorem CompletesInPlace.begunAt (inPlace : CompletesInPlace program s) (formed : WellFormed program s)
    (request : BeginRequest) (role : ActivationRole) (sourceType : String) :
    CompletesInPlace program (s.beginOccurrence request role sourceType).1 := by
  have begins := Laws.State.beginOccurrence_begins (state := s) request (fun _ => formed.distinct.occurrencesKeyed) role sourceType
  refine inPlace.shrink (fun _ inside => begins.scopes ▸ inside) (fun o member unbegun => ?_) fun _ _ _ _ queued => begins.signals ▸ queued
  rcases begins.mem_occurrences member with old | rfl
  · exact old
  · rw [begins.isBegun] at unbegun; cases unbegun

/-- Starting a completing reservation keeps it: the record has begun. -/
theorem CompletesInPlace.started (inPlace : CompletesInPlace program s) (occurrence : Occurrence) (sourceType : String) :
    CompletesInPlace program (s.startReserved occurrence sourceType).1 := by
  cases begun : occurrence.begun with
  | true => rw [Laws.State.startReserved_begun s sourceType begun]; exact inPlace
  | false =>
    have starts := Laws.State.startReserved_starts s sourceType begun
    refine inPlace.shrink (fun _ inside => starts.scopes ▸ inside) (fun o member unbegun => ?_)
      fun _ _ _ _ queued => starts.signals ▸ queued
    rcases starts.mem_occurrences member with old | rfl
    · exact old
    · cases unbegun

/-- A reservation keeps it: its key was never issued, so no completion names it. -/
theorem CompletesInPlace.reservedAt (inPlace : CompletesInPlace program s) (formed : WellFormed program s) {element : ElementId}
    {scope : ScopeOccurrenceId} (stands : scope ∈ scopeIds s) (role : ActivationRole) (continuation : Continuation)
    (released : Option FlowSource) : CompletesInPlace program (s.reserve element scope role continuation released).1 := by
  have reserves := Laws.State.reserve_reserves s element scope role continuation released
  refine inPlace.carry (fun _ _ _ inside _ => reserves.scopes ▸ inside) (fun o member _ => ?_)
    fun _ _ _ _ queued => .inl (reserves.signals ▸ queued)
  rcases reserves.mem_occurrences member with old | rfl
  · exact .inl old
  · exact .inr fun leave writes rule queued => reserves.fresh formed.issuer (by rw [reserves.placed]; exact stands)
      (formed.queue.completes _ leave writes rule queued).1

/-- A scope occurrence entered under a key never issued keeps it. -/
theorem CompletesInPlace.entered (inPlace : CompletesInPlace program s) (formed : WellFormed program s)
    {entry : ScopeOccurrence} (unissued : ¬ Laws.State.ScopeIssued s entry.id) (scopes : t.scopeMap = s.scopeMap.insert entry.id entry)
    (occurrences : t.occurrences = s.occurrences) (signals : Laws.State.allSignals t = Laws.State.allSignals s) :
    CompletesInPlace program t := by
  refine inPlace.carry (fun o member holder inside named => ?_) (fun _ member _ => .inl (occurrences ▸ member))
    fun _ _ _ _ queued => .inl (signals ▸ queued)
  rw [Laws.State.scopes_eq, scopes] at inside
  rcases Laws.State.mem_scopeList_insert_sub inside with rfl | old
  · exact absurd (named ▸ present_issued formed (formed.owned.occurrenceScopes o (occurrences ▸ member))) unissued
  · rw [Laws.State.scopes_eq]; exact old

/-- Nothing queued completes nothing: after a commit, and in a start's fresh instance. -/
theorem CompletesInPlace.quiet (quiet : Laws.State.allSignals s = []) : CompletesInPlace program s :=
  fun _ _ _ _ queued => by rw [quiet] at queued; cases queued

/-! ## What the producers know -/

/-- What has settled has begun: `JoinOps.complete`, `MultiInstanceOps.complete`, `PropagationOps.hostLeave`,
`RunsOps.complete`, and, with `Settled` of a begun occurrence, every field that takes one. -/
theorem settled_noStart {id : OccurrenceId} (settled : Laws.State.Settled s id) : NoStart program s id :=
  fun o member named => .inl (settled.2.1 o member named)

theorem begun_noStart (formed : WellFormed program s) {o : Occurrence} (member : o ∈ s.occurrences) (begun : o.begun = true) :
    NoStart program s o.id := fun other inside named => by
  obtain rfl := Laws.State.nodup_map_eq formed.distinct.occurrences inside member named
  exact .inl begun

/-- A job's anchor numbers on the job counter: `SubscriptionsOps.jobBegin`, `jobHandler`, `jobOccur` and `deliver`. -/
theorem job_noStart (formed : WellFormed program s) {item : OpenItem} (member : item ∈ itemList s.openItems)
    (role : item.site.role = .job) : NoStart program s item.id.occurrence := fun o inside named =>
  .inr (.inl (by rw [formed.itemRoles item member o inside named, role]; simp))

/-- An item of no start Event: `WorkOps.complete`. `SubscriptionsOps.closeComplete`, `interruptComplete` and `reopenComplete`
exclude a staged instance's site and not a start's, and `WorkOps.closeTimeout` and `followTimeout` name a Timer and not its
site, so each owes `known`, which its callers have. -/
theorem item_noStart (refs : Laws.IL.ReferencesPlaced program) (formed : WellFormed program s) {item : OpenItem}
    (member : item ∈ itemList s.openItems) (known : (program.element? item.element).bind (·.start?) = none) :
    NoStart program s item.id.occurrence := fun o inside named => by
  refine .inr (.inr fun sub ⟨start, listed, same, parent⟩ => ?_)
  obtain ⟨own, present, id, ⟨element, -⟩⟩ := formed.owned.itemOccurrences item member
  obtain rfl := Laws.State.nodup_map_eq formed.distinct.occurrences inside present (named.trans id.symm)
  rw [← element, ← same, element?_member refs.ids listed, Option.bind_some] at known
  rw [known] at parent; cases parent

/-! ## Why no frame carries it -/

/-- **`Proofs.Frame.Unmoved` admits a completion of any occurrence** that names no flow, so what a frame keeps cannot say
which occurrences the queue completes: a start reserved below is completed by an unmoved state. -/
theorem completion_unframed {o : Occurrence} (member : o ∈ s.occurrences) (unbegun : o.begun = false)
    (below : ¬ LiesAt program s o.continuation o.element o.scope) :
    ∃ t, Proofs.Frame.Unmoved s t ∧ ¬ CompletesInPlace program t := by
  refine ⟨s.signal (.complete o.id .outgoing (.values []) .outward), ?_, fun inPlace => ?_⟩
  · rw [Laws.State.signal_eq]
    have quiet : Laws.Step.beginsOf [Signal.complete o.id .outgoing (.values []) .outward] = [] ∧
        Laws.Step.occursOf [Signal.complete o.id .outgoing (.values []) .outward] = [] ∧
        Laws.Step.triggersOf [Signal.complete o.id .outgoing (.values []) .outward] = [] ∧
        Laws.Step.resumesOf [Signal.complete o.id .outgoing (.values []) .outward] = [] := ⟨rfl, rfl, rfl, rfl⟩
    have pending := fun pending => Laws.Step.occurPending_of (s := s)
      (t := { s with batchSignals := s.batchSignals ++ [Signal.complete o.id .outgoing (.values []) .outward] })
      (fun element inside => by
        rwa [Laws.State.allSignals_append, Laws.Step.occursOf_append, quiet.2.1, List.append_nil] at inside)
      (fun _ member => member) (element := pending)
    exact .same (begins := by rw [Laws.Step.beginsOf_append, quiet.1, List.append_nil])
      (triggers := by rw [Laws.State.allSignals_append, Laws.Step.triggersOf_append, quiet.2.2.1, List.append_nil])
      (resumes := by rw [Laws.State.allSignals_append, Laws.Step.resumesOf_append, quiet.2.2.2, List.append_nil])
      (pending := pending)
      (placings := fun queued inside placed => by
        rw [Laws.State.allSignals_append] at inside
        rcases List.mem_append.mp inside with old | new
        · exact old
        · rw [List.mem_singleton.mp new, Laws.Step.placing_complete fun _ same => (by cases same)] at placed; cases placed)
  · refine below ?_
    rw [Laws.State.signal_eq] at inPlace
    exact inPlace o.id .outgoing (.values []) .outward
      (by rw [Laws.State.allSignals_append]; exact List.mem_append_right _ (List.mem_singleton_self _)) o member rfl unbegun

end Kernel.Proofs.Former
