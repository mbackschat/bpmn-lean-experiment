module

public import Unit
public import EqualSettled
public import Kernel.Proofs.Step
import all Kernel.State
import all Kernel.Laws.IL.Reads
import all Kernel.State.Items
import all Kernel.Step
import all Kernel.Step.Stale
import all Kernel.Step.Release

/-! # Spike (K5b, measurement 1 of the repricing): two real units, both orders

Two queued tokens that each stand an `asyncBefore` job, offered together: whichever runs first, the other still runs and both orders
meet in one state (`jobs_commute`). Nothing is assumed of the states between: each unit's own proof (`Unit.unit_held`) gives its cells
and its effect, `told_apart` parts them, and the walk's own law gives the invariant after a whole unit. -/

@[expose] public section

namespace K5bPair

open Kernel Kernel.Step Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bOffered K5bLeaves K5bOpens K5bUnit K5bWaking
open Kernel.Laws.State hiding ordered HangsOn
open K5bAccuracy (Wired)

variable {ctx : Ctx} {s t : State} {v : UnitKey} {flow : FlowId} {scope : ScopeOccurrenceId} {source : Option FlowSource} {element : ElementId}

/-- Between two units, nothing queued but tokens. -/
structure Calm (s : State) : Prop where
  between : Laws.Step.Between s
  silent : firstBreadth s.queuedSignals = none

/-- Standing a job keeps the indices compact and queues no signal. -/
theorem step_leaves {one : Opened} {t w : State} (ran : one.step t = .ok w) : (Compact t → Compact w) ∧ w.queuedSignals = t.queuedSignals := by
  unfold Opened.step at ran
  cases picked : one.pick t with
  | error => rw [picked] at ran; cases ran
  | ok found =>
    rw [picked] at ran
    cases found with
    | none => cases ran; exact ⟨id, rfl⟩
    | some made =>
      cases ran
      constructor
      · intro at_
        dsimp only
        rw [openSubscription_eq t made.1 one.element one.scope one.site made.2, putItem_eq]
        simp only [State.reserve, State.activate, State.issueOccurrence, State.issue]
        compacts at_
      · dsimp only; rw [openSubscription_eq t made.1 one.element one.scope one.site made.2, putItem_eq]; simp [State.reserve, State.activate, State.issueOccurrence, State.issue]

/-- **What one such unit leaves**, every fact another of its kind starts from but its own token. -/
theorem job_leaves (wired : Wired ctx) (unseeded : v ≠ .ofRoot .seed) (target : ctx.program.target? flow = some element)
    (marked : (ctx.program.element? element).any (·.jobBefore) = true) (site : Site ctx v flow scope source s) (calm : Calm s)
    (ran : tokenUnit Registry.hooks ctx v (.flow flow scope source) s = .ok t) : Rested ctx.program t ∧ Calm t := by
  have unlistened := K5bSilent.silent wired.stage.admitted
  obtain ⟨_, stages⟩ := unit_stages wired unlistened unseeded target marked s site
  have whole : lift (tokenUnit Registry.hooks ctx v (.flow flow scope source)) s = .ok (t, ()) := lift_ok.mpr ran
  rw [stages] at whole
  have carried : WellFormed ctx.program t ∧ Laws.Step.Between t := by
    unfold tokenUnit at ran
    cases moved : moveToken Registry.hooks ctx v (.flow flow scope source) (s.takeToken v) with
    | error e => rw [moved] at ran; cases ran
    | ok a =>
      rw [moved] at ran; cases ran
      have contract := Proofs.Step.registered_contract Proofs.Step.registeredOps_wellFormed Proofs.State.stateFacts
      obtain ⟨formed, between⟩ := Laws.Step.fireStep_carries contract Proofs.Step.phases.toClosurePhases Proofs.State.stateFacts
        (Laws.Step.complete_keeps contract Proofs.Step.phases.toBodyPhases Proofs.Step.pipelinePhases Proofs.State.stateFacts) Proofs.Step.registered_framing (fun _ _ holds => holds) site.rest.formed calm.between (.token (pick := .free) calm.silent site.queued moved)
      exact ⟨Proofs.Step.phases.unreport _ _ formed, ⟨between.untabled, between.seed, between.seeded⟩⟩
  cases stood_ : (stood ctx flow scope element).step (opened v s) with
  | error e => simp [andThen, lift, stood_, Except.map, Except.mapError] at whole
  | ok w =>
    have open_ := stood_open (opened_open unseeded site) stood_
    simp only [andThen, lift, stood_, Except.map, Except.mapError, Except.ok.injEq, Prod.mk.injEq, and_true] at whole
    subst whole
    refine ⟨⟨carried.1, ?_, rfl, writeEnded_running (ctx := ctx) open_.written⟩, carried.2, ?_⟩
    · have at_ : Compact (opened v s) := by
        have taken := takeToken_compact site.rest.compact v
        exact ⟨taken.busyCount, taken.calledIn, taken.offerRounds, taken.tokensIn, taken.reachIn, taken.registry⟩
      have made : Compact w := (step_leaves stood_).1 at_
      have ends := writeEnded_compact made ctx v (.arrive flow) (some element) scope
      exact ⟨ends.busyCount, ends.calledIn, ends.offerRounds, ends.tokensIn, ends.reachIn, ends.registry⟩
    · have silent : w.queuedSignals = s.queuedSignals := (step_leaves stood_).2.trans (by simp [opened, takeToken_eq])
      have none_ : releases ctx w.writes w = [] := by rw [open_.unwritten]; simp [releases]
      have : (ended ctx v flow scope element w).queuedSignals = w.queuedSignals := by
        simp [ended, writeEnded, none_, queueBatch_grouped_eq, Laws.Step.journalDraft_eq]
      rw [this, silent]; exact calm.silent

/-- **Two of them commute.** -/
theorem jobs_commute {u : State} {v' : UnitKey} {flow' : FlowId} {scope' : ScopeOccurrenceId} {source' : Option FlowSource} {element' : ElementId}
    (wired : Wired ctx) (unrelated : Unrelated v v') (calm : Calm s)
    (unseeded : v ≠ .ofRoot .seed) (target : ctx.program.target? flow = some element) (marked : (ctx.program.element? element).any (·.jobBefore) = true)
    (unseeded' : v' ≠ .ofRoot .seed) (target' : ctx.program.target? flow' = some element') (marked' : (ctx.program.element? element').any (·.jobBefore) = true)
    (site : Site ctx v flow scope source s) (site' : Site ctx v' flow' scope' source' s)
    (runless : s.slots.compensation.runMap = ∅ ∧ ∀ x, s.slots.compensation.holders.getD x ∅ = ∅)
    (ran : tokenUnit Registry.hooks ctx v (.flow flow scope source) s = .ok t) (ran' : tokenUnit Registry.hooks ctx v' (.flow flow' scope' source') s = .ok u) :
    ∃ x, tokenUnit Registry.hooks ctx v' (.flow flow' scope' source') t = .ok x ∧ tokenUnit Registry.hooks ctx v (.flow flow scope source) u = .ok x := by
  have run := site.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  obtain ⟨runs, told⟩ := unit_held wired unseeded target marked site runless
  obtain ⟨runs', told'⟩ := unit_held wired unseeded' target' marked' site' runless
  have none_ : ∀ {p : Place} {base : ScopeOccurrenceId}, ¬ Reaches ctx.program s (choosingEffect p {}) base := fun ⟨_, _, _, _, no, _⟩ => no
  have quiet : ∀ {w : UnitKey} {p : Place} {id x}, ¬ Vacates (conditionReads ctx) ctx.program w s (choosingEffect p {}) id x := by
    exact fun vacates => vacates.ending.acts
  have unread : ∀ cell : ScopeOccurrenceId × String, ¬ Laws.IL.Holds ({} : NameSet) cell.2 := fun _ no => by simp [Laws.IL.Holds] at no
  obtain ⟨apart, apart'⟩ := told_apart site.rest.formed run.1 unrelated ⟨site.unrun, unseeded⟩ ⟨site'.unrun, unseeded'⟩
    (own := choosingEffect ⟨scope, element⟩ {}) (other := choosingEffect ⟨scope', element'⟩ {})
    ⟨fun cell => ⟨fun no => no.1, fun no => no.1⟩, ⟨fun _ no => no.elim, fun _ no => no.elim⟩, fun _ _ => ⟨fun no => no.1, fun no => no.1⟩⟩ told told'
    (fun ⟨_, no⟩ => (none_ no).elim) (fun ⟨_, no⟩ => (none_ no).elim) (fun ⟨_, no⟩ => (none_ no).elim) ⟨fun _ no => no.elim, fun _ no => no.elim⟩ (fun _ no => no.1)
    (fun _ _ => ⟨fun no => no.elim, fun no => no.elim⟩) (fun _ _ no => (quiet no).elim) (fun _ _ no => (quiet no).elim) (fun _ no => (none_ no).elim) (fun _ no => (none_ no).elim)
  obtain ⟨restT, calmT⟩ := job_leaves wired unseeded target marked site calm ran
  obtain ⟨restU, calmU⟩ := job_leaves wired unseeded' target' marked' site' calm ran'
  obtain ⟨_, _, keptT⟩ := runs.located s site (fun c _ => .refl c s) t () (lift_ok.mpr ran)
  obtain ⟨_, _, keptU⟩ := runs'.located s site' (fun c _ => .refl c s) u () (lift_ok.mpr ran')
  have siteT : Site ctx v' flow' scope' source' t := by
    have token := ((keptT (.token v')).2 fun wrote => (apart _ wrote (by intro no; cases no)).1 (.inl .taken)).1
    have unrun := ((keptT (.transition v')).2 fun wrote => (apart _ wrote (by intro no; cases no)).1 (.inl .transition)).1
    simp only [Cell.Agree] at token unrun
    exact ⟨restT, token ▸ site'.queued, (Std.ExtTreeMap.contains_eq_isSome_getElem?.trans (unrun ▸ rfl)).trans (Std.ExtTreeMap.contains_eq_isSome_getElem?.symm.trans site'.unrun)⟩
  have siteU : Site ctx v flow scope source u := by
    have token := ((keptU (.token v)).2 fun wrote => apart' _ wrote (by intro no; cases no) (.inl .taken)).1
    have unrun := ((keptU (.transition v)).2 fun wrote => apart' _ wrote (by intro no; cases no) (.inl .transition)).1
    simp only [Cell.Agree] at token unrun
    exact ⟨restU, token ▸ site.queued, (Std.ExtTreeMap.contains_eq_isSome_getElem?.trans (unrun ▸ rfl)).trans (Std.ExtTreeMap.contains_eq_isSome_getElem?.symm.trans site.unrun)⟩
  have first : lift (tokenUnit Registry.hooks ctx v (.flow flow scope source)) s = .ok (t, ()) := lift_ok.mpr ran
  have second : lift (tokenUnit Registry.hooks ctx v' (.flow flow' scope' source')) s = .ok (u, ()) := lift_ok.mpr ran'
  obtain ⟨x, one, two⟩ := units_commute_beside runs.located runs'.located site site' siteT siteU site.rest restT restU
    (fun x b ran => (job_leaves wired unseeded' target' marked' siteT calmT (lift_ok.mp ran)).1) (fun x a ran => (job_leaves wired unseeded target marked siteU calmU (lift_ok.mp ran)).1)
    first second apart apart'
  exact ⟨x, lift_ok.mp one, lift_ok.mp two⟩

#print axioms jobs_commute

end K5bPair
