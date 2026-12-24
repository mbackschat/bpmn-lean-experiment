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

variable {ctx : Ctx} {s t u : State} {v w : UnitKey} {id : OccurrenceId} {x : ScopeOccurrenceId} {o : Occurrence} {item : OpenItem} {fired : Fired} {host : OccurrenceId} {e e' : ElementId}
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

theorem cancel_beside (apart : Separate s id host) (site : Site ctx v (.cancel id) s) (ending : Ending ctx id x o s) (untokened : s.queuedTokens[v]? = none) :
    Beside (conditionReads ctx) ctx.program v s (hostEffect ctx e' host element s) (hostEffect ctx e id element s) (around v (named id x o (taken v s))) where
  stands place places := by
    rcases places with rfl | ⟨y, inside, rfl⟩
    · exact ending.seized.stands
    · exact owned_stands site.rest.formed inside
  seat token found := by rw [untokened] at found; cases found
  named scope name _ reads := by
    rcases reads with (rim | read) | written
    · cases rim
    · exact absurd (.inr ⟨_, _, rfl⟩) read.2
    · exact written.elim
  seen p _ _ reads := by
    rcases reads with rim | ⟨read, _⟩
    · cases rim
    · cases read with
      | withdrawn read => exact absurd trivial (wipe_plain read)
      | gone gone => cases gone
      | leaves read => cases read with | left _ keyed => exact absurd trivial keyed
  outside place places y _ reaches above _ _ := by
    obtain ⟨z, inside, within⟩ := reaches_region site.rest.formed reaches
    exact absurd (List.IsSuffix.trans within above) (apart.symm.unplaced inside places)
  rooted := fire_rooted site.rest.formed ending.interior

/-- What each of the two is known by at the state both are offered at. -/
structure Offered (ctx : Ctx) (v : UnitKey) (id : OccurrenceId) (x : ScopeOccurrenceId) (o : Occurrence) (w : UnitKey) (item : OpenItem) (fired : Fired) (host : OccurrenceId) (s : State) : Prop where
  unseeded : v ≠ .ofRoot .seed
  site : Site ctx v (.cancel id) s
  ending : Ending ctx id x o s
  untokened : s.queuedTokens[v]? = none
  firing : Firing ctx w item fired host
  ready : Ready ctx w item fired host s
  apart : Separate s id host
  unrelated : Unrelated v w
  called : CalledOnce s

/-- **The removal's cells and the pending firing's lie apart.** -/
theorem Offered.cells (at_ : Offered ctx v id x o w item fired host s) :
    (∀ c, (cancelUnit v id x o s).writes c → c ≠ .running → ¬ (fireCells w item host s).reads c ∧ (¬ c.Scan → ¬ (fireCells w item host s).writes c)) ∧
      ∀ c, (fireCells w item host s).writes c → c ≠ .running → ¬ (cancelUnit v id x o s).reads c := by
  obtain ⟨unseeded, site, ending, untokened, firing, ready, apart, unrelated, called⟩ := at_
  have formed := site.rest.formed
  have run := site.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  let bears : ScopeOccurrenceId → ElementId := fun _ => id.element
  obtain ⟨one, two⟩ := told_apart formed run.1 unrelated ⟨site.unrun, unseeded⟩ ⟨ready.start.site.unrun, firing.unseeded⟩ (apart.apart (e := id.element) (e' := item.element) (element := bears))
    (named_told site ending) (fire_told firing ready) (fun _ => cancel_beside apart site ending untokened) (fun _ => fire_beside apart.symm ready formed) (fun _ _ => called)
    ⟨fun _ no => no.elim, fun _ no => no.elim⟩ (fun _ both => apart.hosts (both.1.symm.trans both.2)) (fun _ _ => ⟨fun no => no.elim, fun no => no.elim⟩)
    (fun _ _ vacates _ places => apart.unplaced (vacates_region formed vacates) places) (fun _ _ vacates _ places => apart.symm.unplaced (vacates_region formed vacates) places)
    (fire_rooted formed ending.interior) (fire_rooted formed ready.interior)
  refine ⟨fun c written own => ?_, fun c written own read => ?_⟩
  · by_cases extra : Extra id x o (taken v s) c
    · exact ⟨(extra_untouched site ending ready extra).1, fun _ => (extra_untouched site ending ready extra).2⟩
    · exact one c (written.imp_right fun written => ⟨written, extra⟩) own
  · by_cases extra : Extra id x o (taken v s) c
    · exact (extra_untouched site ending ready extra).2 written
    · exact two c written own (read.imp_right fun read => ⟨read, extra⟩)

/-! ## What the removal leaves -/

/-- **The removal's unit writes no keyed cell that holds nothing**: what is absent before it is absent after it. -/
theorem cancel_absent (wired : Wired ctx) (unseeded : v ≠ .ofRoot .seed) (ending : Ending ctx id x o s) (site : Site ctx v (.cancel id) s) (ran : act ctx v (.cancel id) s = .ok t) :
    (∀ key : ItemKey, s.openItems[key]? = none → t.openItems[key]? = none) ∧ (∀ i : OccurrenceId, s.slots.heldMap[i]? = none → t.slots.heldMap[i]? = none) ∧
      (∀ i : OccurrenceId, s.slots.multiInstanceMap[i]? = none → t.slots.multiInstanceMap[i]? = none) ∧ (∀ unit : UnitKey, s.queuedTokens[unit]? = none → t.queuedTokens[unit]? = none) ∧
      t.slots.compensation.runMap = ∅ ∧ Compact t ∧ t.reporting = [] ∧ runningOf t = (.ofRoot .seed, 0, [], [], [], [], {}) := by
  have start : CancelStart ctx v id x o s s := ⟨site, ending.cancelable⟩
  obtain ⟨_, _, kept⟩ := (cancel_held wired unseeded ending.keyed ending.around start).located s start (fun c _ => .refl c s) t () (lift_ok.mpr ran)
  have still : ∀ c, ¬ (cancelUnit v id x o s).writes c → c.Agree s t := fun c unwritten => ((kept c).2 unwritten).1
  obtain ⟨left, dispatched, -, rfl⟩ := act_ended wired unseeded (cancel_works ending.keyed (taken v s)) site start.body ran
  have body := start.body.held
  rw [dispatch_cancel body.record ending.keyed] at dispatched
  cases dispatched
  have rest := site.rest.compact
  have compact := cancel_compact body.record ending.keyed body.alike.formed body.owned ctx.positionLe ⟨rest.busyCount, rest.calledIn, rest.offerRounds, rest.tokensIn, rest.reachIn, rest.registry⟩
  refine ⟨fun key none_ => ?_, fun i none_ => ?_, fun i none_ => ?_, fun unit none_ => ?_, Std.ExtTreeMap.ext_getElem? fun key => ?_, ended_compact compact, rfl, ended_running⟩
  · have := still (.item key) fun written => by
      rcases written with rim | written
      · cases rim
      · cases written with
        | withdrawn written => cases written with
          | item found _ => cases (show s.openItems[key]? = _ from found).symm.trans none_
          | hosted _ written => cases written with | item hung => cases (show s.openItems[_]? = _ from hung.1).symm.trans none_
          | held _ written => cases written
        | gone gone => cases gone
        | leaves left => cases left with | cleared clears => cases clears with | item _ found => cases (show s.openItems[key]? = _ from found).symm.trans none_
    simp only [Cell.Agree] at this; exact this.trans none_
  · have := still (.held i) fun written => by
      rcases written with rim | written
      · cases rim
      · cases written with
        | withdrawn written => cases written with
          | hosted _ written => cases written
          | held _ written => cases written with | held _ found => cases (show s.slots.heldMap[i]? = _ from found).symm.trans none_
        | gone gone => cases gone
        | leaves left => cases left with | cleared clears => cases clears with | held _ found => cases (show s.slots.heldMap[i]? = _ from found).symm.trans none_
    simp only [Cell.Agree] at this; exact this.trans none_
  · have := still (.body i) fun written => by
      rcases written with rim | written
      · cases rim
      · cases written with
        | withdrawn written => cases written with
          | hosted _ written => cases written
          | held _ written => cases written
        | gone gone => cases gone
        | leaves left => cases left with | cleared clears => cases clears with | body _ found => cases (show s.slots.multiInstanceMap[i]? = _ from found).symm.trans none_
    simp only [Cell.Agree] at this; exact this.trans none_
  · have := still (.token unit) fun written => by
      rcases written with rim | written
      · cases rim
      · cases written with
        | withdrawn written => cases written with
          | hosted _ written => cases written
          | held _ written => cases written
        | gone gone => cases gone
        | leaves left => cases left with | cleared clears => cases clears with | token _ found => cases (show s.queuedTokens[unit]? = _ from found).symm.trans none_
    simp only [Cell.Agree] at this; exact this.trans none_
  · have runless : s.slots.compensation.runMap = ∅ := ending.cancelable.alike.runless
    have none_ : s.slots.compensation.runMap[key]? = none := by rw [runless]; simp
    have := still (.run key) fun written => by
      rcases written with rim | written
      · cases rim
      · cases written with
        | withdrawn written => cases written with
          | hosted _ written => cases written
          | held _ written => cases written
        | gone gone => cases gone
        | leaves left => cases left with | cleared clears => cases clears with | run _ found => cases (show s.slots.compensation.runMap[key]? = _ from found).symm.trans none_
    simp only [Cell.Agree] at this; rw [this, none_]; simp

end K5bCancels
