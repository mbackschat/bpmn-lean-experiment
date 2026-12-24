module

public import Cancels
import all Cancels
import all Crosses
import all Fired
import all Signalled
import all Wipes
import all Mixed
import all Lineage
import all Breaks
import all Kernel.State
import all Kernel.State.Removal
import all Kernel.State.Items
import all Kernel.Laws.Step

/-! # Spike (K5b, repricing): removing a region exchanges with the other stretch's pending firing

The one signal cancels a host and removes the scope occurrence it owns; the other, pending under a key of its own, fires a boundary whose host
stands beside that. -/

@[expose] public section

namespace K5bCancels

open Kernel Kernel.Step Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bOffered K5bUnit K5bSignalled K5bWaking K5bWipes K5bBreaks K5bFires K5bDisarms K5bInterrupts K5bFired
open Kernel.Laws.State hiding ordered HangsOn Fired
open Kernel.State (atOrBelow below)
open K5bAccuracy (Wired)
open K5bMixed (Mixed MixedStep)

local instance : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t u : State} {v w : UnitKey} {id : OccurrenceId} {x : ScopeOccurrenceId} {o : Occurrence} {item : OpenItem} {fired : Fired} {host : OccurrenceId} {e : ElementId}
  {element : ScopeOccurrenceId → ElementId}

/-! ## The indices stay compact -/

theorem clear_compact {le : Issue → Issue → Bool} (at_ : Compact t) (x : ScopeOccurrenceId) : Compact (t.clearInside le x) := by
  obtain ⟨_, made⟩ := clearInside_eq (le := le) t x []
  have dropped := dropScopes_compact at_.registry (t.subtree le x)
  have taken : ∀ (l : List ScopeOccurrenceId) (acc : TokenIndex × List UnitKey × List ScopeOccurrenceId), NoEmpty acc.1 → NoEmpty (l.foldl tokensTakeOne acc).1 := fun l => by
    induction l with
    | nil => exact fun _ => _root_.id
    | cons y rest ih => exact fun acc full => ih _ (by rw [tokensTakeOne_def]; exact NoEmpty.erase full y)
  rw [made]
  exact ⟨NoZero.unmark at_.busyCount, NoZero.unmark at_.calledIn, at_.offerRounds, by dsimp only; rw [tokensTake_def]; exact taken _ _ at_.tokensIn, by dsimp only; exact NoEmpty.reachUnmark at_.reachIn,
    ⟨dropped.holders, dropped.resumes, dropped.triggers, dropRetained_compact at_.registry.retainedIn _⟩⟩

theorem erased_compact (at_ : Compact t) : Compact (erased x t) := by
  have kept := at_.registry
  refine ⟨NoZero.unmark at_.busyCount, NoZero.unmark at_.calledIn, at_.offerRounds, at_.tokensIn, NoEmpty.reachUnmark at_.reachIn, ⟨?_, ?_, ?_, dropRetained_compact kept.retainedIn _⟩⟩
  all_goals simp only [erased, dropRetainedIn_eq]
  · exact kept.holders
  · exact kept.resumes
  · exact kept.triggers

theorem cancel_compact (record : u.occurrenceMap[id]? = some o) (keyed : o.id = id) (formed : WellFormed ctx.program u) (owned : (u.ownedBy id).map (·.id) = [x]) (le : Issue → Issue → Bool)
    (at_ : Compact u) : Compact (u.cancelOccurrence le id) := by
  rw [cancel_eq record keyed formed owned, leave_erased]
  have folds : ∀ {β : Type} {f : State → β → State}, (∀ t b, Compact t → Compact (f t b)) → ∀ (l : List β) (t : State), Compact t → Compact (l.foldl f t) := fun {β f} each l => by
    induction l with
    | nil => exact fun _ => _root_.id
    | cons b rest ih => exact fun t at_ => ih _ (each t b at_)
  have own : Compact (u.closeOwnItems id) := by unfold State.closeOwnItems; compacts at_
  have disarmed : Compact ((u.closeOwnItems id).disarm id) := by unfold State.disarm; compacts own
  have withdrawn : Compact (u.withdrawOccurrence id) := by
    unfold State.withdrawOccurrence
    exact folds (f := fun t (scope : ScopeOccurrence) => t.withdrawInside scope.id) (fun t _ at_ => by unfold State.withdrawInside; compacts at_) _ _ disarmed
  have gone := erased_compact (x := x) (clear_compact (le := le) (withoutRecord_compact withdrawn id) x)
  exact ⟨gone.busyCount, gone.calledIn, gone.offerRounds, gone.tokensIn, gone.reachIn, gone.registry⟩

/-! ## Its cells lie apart from the pending firing's -/

/-- What of the cancellation no kind of write names, with the variables of the region: a firing that interrupts reads and writes none. -/
def Extra (id : OccurrenceId) (x : ScopeOccurrenceId) (o : Occurrence) (s : State) (c : Cell) : Prop := Departed id x o s c ∨ ∃ y name, c = .binding y name

/-- The rest of its cells. -/
def named (id : OccurrenceId) (x : ScopeOccurrenceId) (o : Occurrence) (s : State) : Foot :=
  ⟨fun c => CancelReads id x o s c ∧ ¬ Extra id x o s c, fun c => CancelWrites id x o s c ∧ ¬ Extra id x o s c⟩

theorem ending_taken (site : Site ctx v (.cancel id) s) (ending : Ending ctx id x o s) : Ending ctx id x o (taken v s) :=
  ⟨(CancelStart.body ⟨site, ending.cancelable⟩).held, ending.keyed, seized_taken ending.seized, ending.interior⟩

theorem named_told (site : Site ctx v (.cancel id) s) (ending : Ending ctx id x o s) :
    Told (conditionReads ctx) ctx.program v s (hostEffect ctx e id element s) (around v (named id x o (taken v s))) := by
  obtain ⟨writes, reads⟩ := (ending_taken site ending).tells (v := v) (e := e) (element := element) rfl
  exact around_told (F := named id x o (taken v s)) ⟨fun c written => (writes c written.1).resolve_left fun gone => written.2 (.inl gone), fun c read => (reads c read.1).resolve_left fun gone => read.2 (.inl gone)⟩

/-- **What the host's end leaves by, the other firing does not touch.** -/
theorem extra_untouched (site : Site ctx v (.cancel id) s) (ending : Ending ctx id x o s) (ready : Ready ctx w item fired host s) {c : Cell} (extra : Extra id x o (taken v s) c) :
    ¬ (fireCells w item host s).reads c ∧ ¬ (fireCells w item host s).writes c := by
  have formed := site.rest.formed
  have run := site.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  obtain ⟨entry, found, named⟩ := owned_entry formed ending.cancelable.owned
  -- the host is no reservation that hangs on the other's host: it owns a scope occurrence, and none of those does
  have apart : ∀ other, Hung host (taken w s) other → other.id.occurrence ≠ id := fun other hung same => by
    rcases ready.seized.hung other ⟨hung.1, hung.2⟩ with ⟨fires, _⟩ | riding
    · exact fires.unowning x entry found (same ▸ named)
    · exact riding.unowning x entry found (same ▸ named)
  have keys : ∀ other occurrence, Hung host (taken w s) other → (taken w s).occurrenceMap[other.id.occurrence]? = some occurrence → key (taken w s) occurrence ≠ key (taken v s) o := fun other occurrence hung at_ same => by
    rw [taken_key, taken_key] at same
    have one := (formed.refs (key s o) id).mpr ⟨o, ending.cancelable.record, rfl⟩
    have two := (formed.refs (key s o) other.id.occurrence).mpr ⟨occurrence, at_, same⟩
    exact apart other hung (Option.some.inj (two.symm.trans one))
  have which : c = .record id ∨ c = .itemOrdinal id ∨ c = .ref (key (taken v s) o) ∨ (∃ i, c = .endRaised i) ∨ (∃ y, c = .calls y) ∨ (∃ slot, c = .scopeOrdinal slot) ∨ (∃ slot, c = .occurrenceOrdinal slot) ∨ (∃ name, c = .left name) ∨
      ∃ y name, c = .binding y name := by
    rcases extra with extra | extra
    · cases extra with
      | gone gone => cases gone <;> simp
      | _ => simp
    · simp [extra]
  have disarm : ¬ DisarmWrites host (taken w s) c := fun written => by
    cases written with
    | record hung => simp at which; exact apart _ hung which
    | itemOrdinal hung => simp at which; exact apart _ hung which
    | ref hung at_ => simp at which; exact keys _ _ hung at_ which
    | _ => simp at which
  have wiped : ¬ WipeWrites (boundaryArea item host (taken w s)) (taken w s) c := fun written => by
    cases written with
    | hosted at_ written => cases (show _ = host from at_); exact disarm written
    | held _ written => cases written <;> simp at which
    | _ => simp at which
  have rim : ¬ Rim w c := fun rim => by cases rim <;> simp at which
  refine ⟨fun read => ?_, fun written => written.elim rim wiped⟩
  rcases read with read | read
  · exact rim read
  · cases read with
    | own written _ => exact wiped written
    | hosted at_ read =>
      cases (show _ = host from at_)
      cases read with
      | own written _ => exact disarm written
      | _ => simp at which
    | asks at_ => cases (show c = .owners host from at_); simp at which

end K5bCancels
