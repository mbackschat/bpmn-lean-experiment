module

public import Pair
import all Kernel.State
import all Kernel.Laws.IL.Reads
import all Kernel.State.Items
import all Kernel.Step
import all Kernel.Step.Stale
import all Kernel.Step.Release

/-! # Spike (K5b, pilot): `Pair.job_leaves` over any hooks

A module of the class that takes contracts of the registered hooks. `staged` is what `Unit.unit_stages` gives once `Unit` itself is over hooks. -/

@[expose] public section

namespace K5bPairOver

open Kernel Kernel.Step Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bOffered K5bLeaves K5bOpens K5bUnit K5bWaking K5bPair
open Kernel.Laws.State hiding ordered HangsOn

variable {hooks : Hooks} {writes : Laws.Step.PipelineWrites} {ctx : Ctx} {s t : State} {v : UnitKey} {flow : FlowId} {scope : ScopeOccurrenceId} {source : Option FlowSource} {element : ElementId}

/-- The contracts of the closure's own laws, each a type `Kernel.Laws.Step` already states over any hooks. -/
structure Kept (hooks : Hooks) (writes : Laws.Step.PipelineWrites) : Prop where
  contract : Laws.Step.HookContract hooks writes WellFormed
  framing : Laws.Step.Framing hooks writes WellFormed
  phases : Laws.Step.Phases WellFormed
  pipeline : Laws.Step.PipelinePhases WellFormed
  facts : Laws.Step.StateFacts

/-- **What one such unit leaves**, every fact another of its kind starts from but its own token. -/
theorem job_leaves (kept : Kept hooks writes) (unseeded : v ≠ .ofRoot .seed) (target : ctx.program.target? flow = some element)
    (marked : (ctx.program.element? element).any (·.jobBefore) = true) (site : Site ctx v flow scope source s) (calm : Calm s)
    (staged : ∃ h : Failure → Failure, lift (tokenUnit hooks ctx v (.flow flow scope source)) s =
      (andThen (fun s => .ok (opened v s, ())) (fun _ => andThen (lift (stood ctx flow scope element).step) fun _ t => .ok (ended ctx v flow scope element t, ())) s).mapError h)
    (ran : tokenUnit hooks ctx v (.flow flow scope source) s = .ok t) : Rested ctx.program t ∧ Calm t := by
  obtain ⟨_, stages⟩ := staged
  have whole : lift (tokenUnit hooks ctx v (.flow flow scope source)) s = .ok (t, ()) := lift_ok.mpr ran
  rw [stages] at whole
  have carried : WellFormed ctx.program t ∧ Laws.Step.Between t := by
    unfold tokenUnit at ran
    cases moved : moveToken hooks ctx v (.flow flow scope source) (s.takeToken v) with
    | error e => rw [moved] at ran; cases ran
    | ok a =>
      rw [moved] at ran; cases ran
      have step : Laws.Step.FireStep .free hooks ctx v s a := .token (pick := .free) calm.silent site.queued moved
      have pipeline := Laws.Step.complete_keeps kept.contract kept.phases.toBodyPhases kept.pipeline kept.facts
      obtain ⟨formed, between⟩ := Laws.Step.fireStep_carries kept.contract kept.phases.toClosurePhases kept.facts pipeline kept.framing (fun _ _ holds => holds) site.rest.formed calm.between step
      exact ⟨kept.phases.unreport _ _ formed, ⟨between.untabled, between.seed, between.seeded⟩⟩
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


theorem registered : Kept Registry.hooks Proofs.Step.registeredWrites where
  contract := Proofs.Step.registered_contract Proofs.Step.registeredOps_wellFormed Proofs.State.stateFacts
  framing := Proofs.Step.registered_framing
  phases := Proofs.Step.phases
  pipeline := Proofs.Step.pipelinePhases
  facts := Proofs.State.stateFacts

end K5bPairOver
