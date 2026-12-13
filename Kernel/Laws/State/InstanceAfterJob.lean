module

public import Kernel.Laws.State.Keeps

/-! # Laws of the kernel state: an instance's `asyncAfter` job (R-04)

What `State.openInstanceAfterJob` keeps: its anchor is a fresh reservation on the element's job counter, continuing
into the issued body, and carries one job at the `job` site, so it is no staged instance (`StagedInstance` reads the
element role) and every item on it is a job's. Stated beside `openInstanceJob_wellFormed`, R-01's mirror, over the
opener's equation (`openInstanceAfterJob_eq`). Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.State

variable {program : Program}

open Kernel

/-- A job-role occurrence is no element-role one: `ActivationRole` is matched only by its owners (guard 1). -/
theorem element_ne_job : ActivationRole.element ≠ .job := nofun

/-- An instance's `asyncAfter` job (R-04) opened in a scope occurrence that stands keeps a state well-formed: its
anchor is fresh, so no item and nothing queued names it, continues into the issued body `body` on the job counter of
an element that may anchor a job, no start Event, and carries only its job, at the `job` site, where its `counted` job
stands (`sited`, which the phase's owner discharges: `JobPhase` is matched only there, guard 1). -/
theorem openInstanceAfterJob_wellFormed {s : State} (formed : WellFormed program s) (dueMs : Nat) {element : ElementId}
    {scope : ScopeOccurrenceId} (stands : scope ∈ scopeIds s) {body : OccurrenceId} (issuedBody : OccurrenceIssued s body)
    (sited : Sited program (.job { phase := .counted, dueMs }) element)
    (unstarted : ((program.element? element).bind (·.start?)).isSome = false) :
    WellFormed program (s.openInstanceAfterJob dueMs element scope body).1 := by
  rw [openInstanceAfterJob_eq s dueMs element scope body]
  have reserves := reserve_reserves s element scope .job (.multiInstance body)
  obtain ⟨reserved, unnamed⟩ := reserves.wellFormed formed ⟨fun _ same => by cases same; exact issuedBody, nofun⟩ stands
    (reserves.busy formed.busy formed.distinct.occurrencesKeyed) (reserves.reach formed.reach)
    (reserve_refs formed.refs element scope .job (.multiInstance body)) (fun _ => .inr rfl) nofun
    (fun _ => unstarted)
  generalize s.reserve element scope .job (.multiInstance body) = pair at reserves reserved unnamed
  obtain ⟨t, reservation⟩ := pair
  dsimp only at reserves reserved unnamed ⊢
  have positioned := issue_wellFormed reserved .position nofun
  have counted := issue_wellFormed positioned (.item reservation.id) nofun
  have next := nextItem_issued positioned reservation.id .subscription
  have fresh : ¬ OccurrenceIssued s reservation.id := reserves.fresh formed.issuer (reserves.placed ▸ stands)
  have above : ∀ other ∈ itemList t.openItems, other.id.occurrence ≠ reservation.id := fun other inside same => by
    obtain ⟨waited, present, named, _⟩ := formed.owned.itemOccurrences other (reserves.items ▸ inside)
    exact fresh (by rw [← same, ← named]; exact formed.issued.occurrences waited present)
  have unbegun : Unbegun t reservation.id := fun occurrence present named => by
    rcases reserves.mem_occurrences present with old | new
    · exact absurd (named ▸ formed.issued.occurrences occurrence old) fresh
    · rw [new]
      exact reserves.unbegun
  have waits := job_awaits { phase := .counted, dueMs }
  refine addItem_wellFormed (item :=
      { id := ⟨reservation.id, .subscription, .fresh t.issuing (t.issueNext + 1)⟩, position := .fresh t.issuing t.issueNext,
        kind := .job { phase := .counted, dueMs }, element, scope, site := .job })
    (positioned := fun _ _ same => by
      obtain ⟨rfl, rfl⟩ := Issue.fresh.inj same.symm
      rw [Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getElem?_insert_self]
      simp)
    (committed := fun committed => absurd committed (by simp only [isFresh_fresh, Bool.true_eq_false, not_false_eq_true]))
    (unfired := nextItem_unfired positioned reservation.id .subscription) counted next.1 next.2
    ⟨reservation, reserves.reserved_mem formed.distinct.occurrencesKeyed
      (fun other inside same => fresh (same ▸ formed.issued.occurrences other inside)), rfl, reserves.kind, reserves.placed⟩
    (fun _ hung => by simp at hung)
    (fun other inside same => absurd same (above other (items_same inside rfl))) unnamed (fun attached => by simp at attached)
    (fun started => by simp [unstarted] at started) (fun working => absurd waits working)
    (fun found present same => ?_)
    ⟨sited, fun job found occurrence present named => ?_, fun timed => by simp at timed, _, rfl,
      nofun⟩
    (fun found present named holds => ?_)
  -- The anchor is fresh and numbered on its element's job counter.
  · rcases reserves.mem_occurrences present with old | new
    · simp only at same
      exact absurd (same ▸ formed.issued.occurrences found old) fresh
    · rw [new, reserves.role]
      nofun
  -- The job's anchor is the fresh reservation: unbegun, on its element's job counter.
  · rw [job_view] at found
    cases found
    rcases reserves.mem_occurrences present with old | new
    · simp only at named
      exact absurd (named ▸ formed.issued.occurrences occurrence old) fresh
    · rw [new, reserves.role]
      exact ⟨reserves.unbegun, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, nofun⟩
  -- The anchor is of the job role, so no staged instance.
  · rcases reserves.mem_occurrences present with old | new
    · simp only at named
      exact absurd (named ▸ formed.issued.occurrences found old) fresh
    · rw [new] at holds
      exact (not_stagedInstance_job reserves.role holds).elim

/-- An instance's `asyncAfter` job (R-04) keeps what has settled: its anchor is fresh and unbegun, and it queues
nothing. -/
theorem openInstanceAfterJob_settled {s : State} (formed : WellFormed program s) (dueMs : Nat) (element : ElementId)
    {scope : ScopeOccurrenceId} (stands : scope ∈ scopeIds s) (body : OccurrenceId) {id : OccurrenceId}
    (settled : Settled s id) : Settled (s.openInstanceAfterJob dueMs element scope body).1 id := by
  rw [openInstanceAfterJob_eq s dueMs element scope body, putItem_eq]
  have reserves := reserve_reserves s element scope .job (.multiInstance body)
  have fresh : ¬ OccurrenceIssued s (s.reserve element scope .job (.multiInstance body)).2.id :=
    reserves.fresh formed.issuer (by rw [reserves.placed]; exact stands)
  refine settled.transport ((reserves.occurrenceGrows formed.issuer).trans
      (.of_same rfl rfl rfl (TableGrows.insert_insert (reserves.issuer formed.issuer) rfl)))
    (fun occurrence present _ => ?_) fun request queued =>
      queued.shrink (fun _ member => reserves.signals ▸ member) (fun _ member => reserves.tokens ▸ member)
  rcases reserves.mem_occurrences present with old | new
  · exact .inl old
  · rw [new]; exact .inr fresh

/-- An instance's `asyncAfter` job (R-04) keeps the issuing unit and, under a fresh issuer, every occurrence's
identity, issuing no fewer. -/
theorem openInstanceAfterJob_grows {s : State} (fresh : IssuerFresh s) (dueMs : Nat) (element : ElementId)
    (scope : ScopeOccurrenceId) (body : OccurrenceId) :
    OccurrenceGrows s (s.openInstanceAfterJob dueMs element scope body).1 := by
  have reserves := reserve_reserves s element scope .job (.multiInstance body)
  rw [openInstanceAfterJob_eq s dueMs element scope body, putItem_eq]
  exact OccurrenceGrows.of_same (by simp only [standingKeys, State.scopes]; rw [reserves.scopeMap]) reserves.scopeOrdinals
    reserves.occurrenceOrdinals ((reserves.table fresh).trans (TableGrows.insert_insert (reserves.issuer fresh) rfl))

/-- An occurrence that has not begun owns no scope occurrence: every owner has begun (`Owned.scopeOwners`), and the
occurrences are keyed. So removing one, a job's anchor among them, leaves no scope occurrence (`State.removeOccurrence`). -/
theorem ownedBy_unbegun {program : Program} {s : State} (formed : WellFormed program s) {occurrence : Occurrence}
    (member : occurrence ∈ s.occurrences) (unbegun : occurrence.begun = false) : s.ownedBy occurrence.id = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun entry owned => by
    obtain ⟨inside, named⟩ := mem_ownedBy owned
    obtain ⟨owner, present, same, begun⟩ := formed.owned.scopeOwners entry inside occurrence.id named
    rw [formed.distinct.occurrencesKeyed.eq_of_id present member same] at begun
    rw [begun] at unbegun
    cases unbegun

end Kernel.Laws.State
