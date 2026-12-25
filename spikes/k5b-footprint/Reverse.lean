module

public import Kernel.Proofs.Compensation.Registered
public import Waits
import all Kernel.Feature.Compensation

/-! # Spike (K5b, stage two): the reverse wait of two records one trigger claims

Sentence 3 of the checkpoint, on the registered hooks and under every schedule. `Waits` gives it for the dependency the records themselves show
(`depends`). What a run really did, `earlier`, is the parameter of the premise `Recorded`, which admission has to guarantee: the check that is to
guarantee it is being corrected, and seven models it admits at `514e30934` refute the premise. -/

@[expose] public section

namespace K5bReverse

open Kernel Kernel.Proofs.Compensation K5bWaits
open Kernel.Laws.State (WellFormed)
open Kernel.Laws.Compensation (claimed CompletedBefore)

variable {program : Program}

/-- What really happened between two records of `s`: something the first one's subject did wrote what something the second one's did read, or both are
records of one subject and the first is the earlier. A Sub-Process's record stands for all its subject did, begun work included. -/
abbrev Earlier := State → Compensable → Compensable → Prop

/-- One trigger holds both, pending or running. Two records of different groups part in the run that holds the groups' records. -/
def Together (s : State) (a b : Compensable) : Prop := ∃ run ∈ s.slots.compensation.runs, a ∈ claimed run ∧ b ∈ claimed run

/-- **The premise admission must guarantee**: for two records one trigger holds together, what really happened is ordered by the records themselves.
`reached` is for the discharge to choose, the states an admitted program's inputs reach: of every state `Whole` allows the premise is false, since such a
state may hold two records of one subject and closure (`repeated_unordered`). -/
def Recorded (program : Program) (earlier : Earlier) (reached : State → Prop) : Prop :=
  ∀ s, reached s → ∀ a b, Together s a b → earlier s a b → depends program a b

/-- The registered relations a closure carries. -/
def Whole (program : Program) (s : State) : Prop := RegisteredFormed program s ∧ Ordered program s

/-- **The reverse wait, under every schedule**: at every state the closure relation reaches, whichever enabled unit ran at each step, no handler that
has begun has a later record the run still holds, pending or running; a claim that is immediate is no exception. -/
theorem reverse_wait {earlier : Earlier} {reached : State → Prop} {ctx : Ctx} {d d' : Option UnitKey} {log log' : Step.RunLog} {state after : State}
    (recorded : Recorded ctx.program earlier reached) (there : reached after)
    (reach : Proofs.Concurrency.Reaches Registry.hooks ctx d log state d' log' after) (holds : Whole ctx.program state)
    (between : Laws.Step.Between state) {run : CompensationRun} (stands : run ∈ after.slots.compensation.runs) {a b : Compensable}
    (begun : a ∈ run.running.values) (waits : b ∈ claimed run) : ¬ earlier after a b := fun really =>
  have ordered := (reaches_ordered reach ⟨holds.1.1, holds.2⟩ between).1.2
  ordered run stands a begun b waits (recorded after there a b ⟨run, stands, List.mem_append_right _ begun, waits⟩ really)

/-- **So a group's records wait with it**: while `owner` holds the later record, no run stands in the context of the earlier group, so none of the
handlers of its records has begun. -/
theorem reverse_wait_group {earlier : Earlier} {reached : State → Prop} {ctx : Ctx} {d d' : Option UnitKey} {log log' : Step.RunLog} {state after : State}
    (recorded : Recorded ctx.program earlier reached) (there : reached after)
    (reach : Proofs.Concurrency.Reaches Registry.hooks ctx d log state d' log' after) (holds : Whole ctx.program state)
    (between : Laws.Step.Between state) {owner inner : CompensationRun} (stands : owner ∈ after.slots.compensation.runs) {group b : Compensable}
    (waits : b ∈ claimed owner) (really : earlier after group b) : owner.running[inner.scope]? ≠ some group := fun held =>
  reverse_wait recorded there reach holds between stands (Laws.State.Keyed.mem_values_iff.mpr ⟨_, held⟩) waits really

/-- A committed input starts the next closure from the same relations. -/
theorem commit_whole {before : Option State} {input : Input} {after : State}
    (entry : ∀ state, before = some state → Whole program state ∧ Laws.State.Committed state ∧ Laws.Step.Rested Registry.hooks program state)
    (ran : Step.step Registry.hooks program before input = .ok after) :
    Whole program after ∧ Laws.State.Committed after ∧ Laws.Step.Rested Registry.hooks program after := by
  have ordered := step_ordered (fun state named => have ⟨whole, rest⟩ := entry state named; ⟨⟨whole.1.1, whole.2⟩, rest⟩) ran
  have formed : RegisteredFormed program after := by
    cases before with
    | none => exact (registeredFormed_start ran).1
    | some state =>
      obtain ⟨whole, committed, rested⟩ := entry state rfl
      exact (registeredFormed_stepKeeps whole.1 committed rested ran).1
  exact ⟨⟨formed, ordered.1.2⟩, ordered.2⟩

/-- **A record leaves the run only once its handler has begun**: what a hook finds pending the run still holds after it. -/
theorem pending_stays {ctx : Ctx} {state after : State} (holds : Whole ctx.program state) (same : Step.context Registry.hooks ctx.program = ctx)
    (ran : (∃ scope activity trigger leave resume, FreshCall state scope trigger ∧
        Registry.hooks.compensate ctx scope activity trigger leave resume state = .ok after) ∨
      (∃ occurrence, Laws.Step.ScopeStands state occurrence.scope ∧ Registry.hooks.handlerCompleted ctx occurrence state = .ok after) ∨
      ∃ scope trigger ordinal, Laws.Step.ScopeStands state scope ∧ Registry.hooks.compensationReady ctx scope trigger ordinal state = .ok after)
    {run next : CompensationRun} (before : run ∈ state.slots.compensation.runs) (stands : next ∈ after.slots.compensation.runs)
    (trigger : next.trigger = run.trigger) (scope : next.scope = run.scope) {b : Compensable} (waits : b ∈ run.pending.values) :
    b ∈ claimed next := by
  have formed := holds.1.2
  unfold DependsIn at formed
  rw [same] at formed
  obtain ⟨released, started, advances, pending, -⟩ := registered_handlersInOrder ctx state after run next holds.1.1 formed ran before stands trigger scope
  exact (advances.claims b).mpr (List.mem_append_left _ (pending ▸ waits))

/-! ## What discharging the premise takes -/

/-- **The premise, taken apart**: it follows from three laws of the program, of which the second and the third are the order check's. The first is a
footprint's; an earlier closure needs none. -/
theorem recorded_of {earlier : Earlier} {reached : State → Prop}
    (linked : ∀ s, reached s → ∀ a b, Together s a b → earlier s a b →
      a.subject = b.subject ∨ flowReaches program [a.subject] b.subject = true ∨
        ∃ name ∈ footprintReads (Step.context Registry.hooks program) b.subject, name ∈ footprintWrites (Step.context Registry.hooks program) a.subject)
    (within : ∀ s, reached s → ∀ a b, Together s a b → earlier s a b → a.closure = b.closure → CompletedBefore program a b)
    (forward : ∀ s, reached s → ∀ a b, Together s a b → earlier s a b → a.closure ≤ b.closure) : Recorded program earlier reached :=
  fun s held a b together really => .inr ⟨by
    rcases Nat.lt_or_eq_of_le (forward s held a b together really) with less | same
    · exact .inl less
    · exact within s held a b together really same, linked s held a b together really⟩

/-- **Two records of one subject and one closure never wait for each other** under the order of `orderInvariant`, whose ranks tie: for them the premise
is only true of a program that has no such two records, so there it is a refusal, not a law of the order. -/
theorem repeated_unordered {a b : Compensable} (subject : a.subject = b.subject) (closure : a.closure = b.closure) (rank : a.rank = b.rank)
    (_outside : flowReaches program (attachedBoundaries program a.subject) b.subject = false) : ¬ depends program a b := by
  rintro (⟨apart, -⟩ | ⟨before, -⟩)
  · exact apart subject
  · rcases before with less | ⟨-, ranked | ⟨-, structure_⟩⟩
    · omega
    · rw [rank] at ranked; simp [Feature.Compensation.rankBefore] at ranked
    · rw [subject] at structure_; rw [Laws.IL.structurallyBefore_irrefl] at structure_; cases structure_

end K5bReverse
