module

public import Kernel.Laws.Step.Commits
public import Kernel.Laws.State.Begin
public import Kernel.Laws.State.Chain
public import Kernel.Laws.State.Variables
public import Kernel.Laws.Data
public import Kernel.Laws.Population
public import Kernel.Laws.State.Writes

/-! # Proofs: the state invariant (P2)

The statements of the proof wave's state-invariant lane ([PLAN, P2](../../docs/PLAN.md#proof-wave)): `Step` and
`Population`'s calls of it keep `Laws.State.WellFormed`, through every feature's hooks and the closure loop. Each is
stated over a hooks parameter and closes when `Kernel.Proofs.Step` proves it of `Registry.hooks`. The state premise is
`WellFormed` of the before-state under the program the step runs, which the after-state keeps: `WellFormed` is relative
to the program, since which kind of item an element opens only the program says (`Laws.State.Typed`), and no instance
migrates between programs, as `Population` runs each under its deployment's.

A variable set binds each name at most once by its type (`Variables`, keyed by name), whatever binding list an input
carries: a start's variables and the locals a scope occurrence installs go through `Variables.ofBindings`, which keeps
the last binding of each name ([#147](https://github.com/mbackschat/bpmn-lean-experiment/issues/147)), and every other
binding list is written one binding at a time through `State.setVariable`. An input's binding lists never repeat a
name: the kernel's codecs refuse one that repeats a name or breaks the wire contract's canonical order as
`codec.bindingOrder` ([#152](https://github.com/mbackschat/bpmn-lean-experiment/issues/152)), so a repeated name
reaches `Variables.ofBindings` only from an element's own mappings.

The closure is proved through `WellFormed` itself, which holds between any two micro-steps of a closure: queued work
naming a scope occurrence an interruption removed (`Kernel/Step/Stale.lean`) keeps it, since `Laws.State.QueueSound`
asks only that what queued work names was issued, and is inert (`Laws.Step.perform_stale`). `stepKeepsWellFormed`
composes the per-hook and per-phase obligations of `Laws.Step` (`Laws.Step.HookContract`, `Laws.Step.Phases`,
`Laws.Step.PipelinePhases`) into the invariant's preservation. `Kernel.Proofs.Step` proves the phases of `WellFormed`
(`Kernel.Proofs.Step.phases`, `Kernel.Proofs.Step.pipelinePhases`) and the registered hooks' contract, and so the three
statements of `Registry.hooks` (`Kernel.Proofs.Step.registered_stepKeeps`, `Kernel.Proofs.Step.registered_startIs`,
`Kernel.Proofs.Step.registered_populationKeeps`).
Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Proofs.State

variable {le : Issue → Issue → Bool}

open Kernel
open Kernel.Laws.State (WellFormed)

/-- A committed input keeps a state at rest under the program it runs (`Laws.Step.AtRest`: well-formed, committed
and rested, so that no join slot outside the commit's seed can be offered). -/
def StepKeepsWellFormed (hooks : Hooks) : Prop :=
  ∀ (program : Program) (input : Input) (before after : State), Laws.Step.AtRest hooks program before →
    Step.step hooks program (some before) input = .ok after → Laws.Step.AtRest hooks program after

/-- A committed start makes a state at rest under the program it runs. -/
def StartIsWellFormed (hooks : Hooks) : Prop :=
  ∀ (program : Program) (input : Input) (after : State),
    Step.step hooks program none input = .ok after → Laws.Step.AtRest hooks program after

/-- Every instance a committed population run holds is well-formed under its deployment's program: `Population`
reaches an instance only through `Step.step` of that program, from no state or from one it holds. -/
def PopulationKeepsWellFormed (hooks : Hooks) : Prop :=
  ∀ (admission : Program → Option String) (stimuli : List Population.Stimulus) (result : Population.Result),
    Population.runStimuli hooks admission stimuli = .ok result →
      ∀ instance_ ∈ result.instances, WellFormed instance_.deployment.program instance_.state

/-! ## The composition -/

/-- Leaving scope occurrences keeps no scope occurrence or instance entry the state did not have. -/
private theorem leaveAll_kept : ∀ (scopes : List ScopeOccurrence) (t : State),
    (∀ entry ∈ (scopes.foldl (fun t entry => t.leaveScope le entry.id) t).scopes, entry ∈ t.scopes) ∧
      Laws.State.Keyed.Sub (scopes.foldl (fun t entry => t.leaveScope le entry.id) t).slots.instances t.slots.instances
  | [], _ => ⟨fun _ kept => kept, fun _ _ kept => kept⟩
  | entry :: rest, t => by
    obtain ⟨scopes, instances⟩ := leaveAll_kept rest (t.leaveScope le entry.id)
    obtain ⟨draft, cleared⟩ := Laws.State.clearInside_eq (le := le) t entry.id []
    refine ⟨fun found member => ?_, fun k v found => ?_⟩
    · have inLeft := scopes found member
      exact (Laws.State.clearInside_shrinks t entry.id []).1.subset ((Laws.State.leaveScope_scopes_sublist t entry.id).subset inLeft)
    · have inLeft := instances k v found
      rw [Laws.State.leaveScope_slots_eq, cleared] at inLeft
      exact Laws.State.Keyed.Sub.filter _ _ k v (Laws.State.Keyed.getElem?_erase_of inLeft)

/-- What the state operations `Step` applies do to the fields it reads (`Laws.State`). -/
theorem stateFacts : Laws.Step.StateFacts where
  found _ _ _ found := Laws.State.occurrence?_some found
  begun := Laws.State.beginOccurrence_mem
  startReserved _ _ sourceType member := by
    obtain ⟨inside, begun, id, facts⟩ := Laws.State.startReserved_facts sourceType member
    obtain ⟨scope, scopes, element, slots⟩ := facts
    exact ⟨inside, begun, id, scope, Laws.State.scopes_congr scopes, element,
      Laws.State.startReserved_continuation _ _ sourceType, by rw [slots]⟩
  closeOwnItems state id keyed := by
    obtain ⟨-, occurrences, fewer, free⟩ := Laws.State.closeOwnItems_facts state id keyed
    exact ⟨⟨fun occurrence member _ => occurrences ▸ member, fewer, Laws.State.closeOwnItems_keptOutside state id⟩, free⟩
  recordEnd state key terminal := ⟨Laws.State.recordEnd_scopes state key terminal, by rw [Laws.State.recordEnd_eq]⟩
  reserve state element scope := by
    have reserves := Laws.State.reserve_reserves state element scope
    exact ⟨fun _ member => reserves.mem_occurrences member, reserves.kind, reserves.placed,
      fun fresh standing => reserves.fresh fresh (by rw [reserves.placed]; exact standing), reserves.scopes,
      by rw [Laws.State.reserve_slots], reserves.continued⟩
  removeOccurrence state le id := by
    rw [Laws.State.removeOccurrence_def]
    obtain ⟨scopes, instances⟩ := leaveAll_kept (le := le) _ (State.withoutRecord state id)
    rw [Laws.State.withoutRecord_scopes] at scopes
    have held : (State.withoutRecord state id).slots.instances = state.slots.instances := by rw [Laws.State.withoutRecord_eq]
    rw [held] at instances
    exact ⟨scopes, instances⟩
  setVariable := Laws.State.setVariable_frame
  removeVariable := Laws.State.removeVariable_frame
  recordWrites _ _ := by rw [Laws.State.recordWrites_eq]; exact ⟨rfl, rfl, rfl⟩
  holdTransient _ _ _ := by rw [Laws.State.holdTransient_eq]; exact ⟨rfl, rfl, rfl⟩
  declaring _ _ _ _ found := Laws.State.declaring?_stands found
  owner _ _ _ _ found := Laws.State.owner?_holds found
  localScope _ _ _ found := Laws.State.localScope?_stands found
  instanceRoot := Laws.State.instanceRoot_stands
  parentBusy := Laws.State.busyScopes_parent

/-- What the state operations the hooks apply keep of `WellFormed` (`Laws.State`). -/
theorem operations : Laws.Step.Operations WellFormed where
  variablesHoused _ _ formed variables member := by
    obtain ⟨entry, inside, same⟩ := List.mem_map.mp (formed.owned.variableScopes variables member)
    exact ⟨entry, inside, same⟩
  rootStands _ _ formed := by
    obtain ⟨entry, inside, same⟩ := List.mem_map.mp formed.rooted.1
    exact ⟨entry, inside, same⟩
  setVariable _ _ _ _ _ formed stands := by
    obtain ⟨entry, inside, same⟩ := stands
    exact Laws.State.setVariable_wellFormed formed (List.mem_map.mpr ⟨entry, inside, same⟩)
  setUnoffered _ _ _ _ _ formed stands := by
    obtain ⟨entry, inside, same⟩ := stands
    exact Laws.State.setUnoffered_wellFormed formed (List.mem_map.mpr ⟨entry, inside, same⟩)
  removeVariable _ _ _ _ formed := Laws.State.removeVariable_wellFormed formed
  recordWrites _ _ facts formed := Laws.State.recordWrites_wellFormed formed facts
  holdTransient _ _ target name formed := Laws.State.holdTransient_wellFormed formed target name
  rewriteFrames _ _ chain formed := Laws.State.rewriteFrames_wellFormed formed chain

/-- `Step.endInstance` keeps `WellFormed` (`Laws.Step.Phases.endInstance`). -/
theorem endInstance_wellFormed {program : Program} {le : Issue → Issue → Bool} {state : State} {status : InstanceStatus}
    {failure : Option InstanceFailure} (formed : WellFormed program state) (recorded : failure.isSome = true ↔ status = .failed) :
    WellFormed program (Step.endInstance le status failure state) :=
  Laws.Step.endInstance_eq ▸ Laws.State.endInstance_wellFormed (le := le) formed recorded

/-- What a closure keeps relative to the state it starts from beside `WellFormed`: the counters the commit compacts
under and every occurrence under its own scope occurrence's key (`Laws.Step.Phases.runOrder`, DC12, DC26). -/
abbrev KeysAux (start : State) (program : Program) (s : State) : Prop :=
  WellFormed program s ∧ Laws.State.CountersFrom start s ∧
    ∀ occurrence ∈ s.occurrences, occurrence.id.scope = occurrence.scope

/-- A start's fresh instance holds no issue, no transition and no occurrence, as every fresh instance (`Laws.State.initial_committed`). -/
theorem initial_between (instanceId : String) (variables : List (String × Value)) (businessKey : Option String) :
    Laws.Step.Between
      ((State.initial instanceId variables businessKey).queueBatch (.ofRoot .seed)) ∧
      ∀ occurrence ∈ ((State.initial instanceId variables businessKey).queueBatch
        (.ofRoot .seed)).occurrences, occurrence.id.scope = occurrence.scope := by
  have committed := Laws.State.initial_committed instanceId variables businessKey
  rw [Laws.State.queueBatch_grouped_eq]
  exact ⟨⟨fun _ => by simp [committed.issued], by simp [committed.closed], committed.seeded⟩, committed.keyed⟩

/-- `Step.step` keeps `inv`, an invariant beside `WellFormed`, for hooks that keep their contract, from a committed
before-state that keeps it, or, for a start, when a fresh instance keeps it, and commits: the walk of `Laws.Step.step_keeps`, with the closure's start relative to `KeysAux`. -/
theorem step_keeps {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} {inv : Program → State → Prop} (contract : Laws.Step.HookContract hooks hookWrites inv)
    (phases : Laws.Step.Phases inv) (pipeline : Laws.Step.PipelineKeeps hooks inv)
    (framing : Laws.Step.Framing hooks hookWrites WellFormed) (counters : Laws.Step.StartKeeps hooks hookWrites KeysAux)
    (based : ∀ program s, inv program s → WellFormed program s)
    (reset : ∀ program state, inv program state → Laws.State.Committed state →
      inv program { state with journal := [], intents := [], transitions := ∅, offerRounds := ∅, outboxes := ∅, draft := {}, writes := [], completionBase := state.nextOrder })
    {program : Program}
    (initial : ∀ instanceId variables businessKey,
      inv program (State.initial instanceId variables businessKey))
    {before : Option State} {input : Input} {after : State}
    (held : ∀ state, before = some state →
      inv program state ∧ Laws.State.Committed state ∧ Laws.Step.Rested hooks program state)
    (ran : Step.step hooks program before input = .ok after) :
    inv program after ∧ Laws.State.Committed after ∧ Laws.Step.Rested hooks program after :=
  Laws.Step.step_keeps contract phases stateFacts pipeline counters framing based (fun _ _ _ held => held.1)
    (fun _ _ formed keys => ⟨based _ _ formed, .refl _, keys⟩) (fun _ _ _ held => held.2.1)
    (fun _ _ _ held _ => held.2.2) (fun state unit grouped => Laws.State.queueBatch_unbatched state unit grouped) reset initial
    initial_between held ran

/-- `Step.step` on a running instance keeps `inv`, an invariant beside `WellFormed`, for hooks that keep their contract,
from a committed before-state whose input start keeps it, and leaves a committed state: the walk of
`Laws.Step.running_keeps`, with the closure's start relative to `KeysAux`. -/
theorem running_keeps {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} {inv : Program → State → Prop} (contract : Laws.Step.HookContract hooks hookWrites inv)
    (phases : Laws.Step.Phases inv) (pipeline : Laws.Step.PipelineKeeps hooks inv)
    (framing : Laws.Step.Framing hooks hookWrites WellFormed) (counters : Laws.Step.StartKeeps hooks hookWrites KeysAux)
    (based : ∀ program s, inv program s → WellFormed program s) {program : Program} {before : State} {input : Input}
    {after : State} (committed : Laws.State.Committed before) (rested : Laws.Step.Rested hooks program before)
    (holds : inv program { before with journal := [], intents := [], transitions := ∅, offerRounds := ∅, outboxes := ∅, draft := {}, writes := [], completionBase := before.nextOrder })
    (ran : Step.step hooks program (some before) input = .ok after) :
    inv program after ∧ Laws.State.Committed after ∧ Laws.Step.Rested hooks program after :=
  Laws.Step.running_keeps contract phases stateFacts pipeline counters framing based (fun _ _ _ held => held.1)
    (fun _ _ formed keys => ⟨based _ _ formed, .refl _, keys⟩) (fun _ _ _ held => held.2.1)
    (fun _ _ _ held _ => held.2.2) (fun state unit grouped => Laws.State.queueBatch_unbatched state unit grouped) committed
    rested holds ran

/-- The composition of the state-invariant lane: hooks that keep their contract (`Laws.Step.HookContract`) and the
phases of `Step` (`Laws.Step.Phases`, `Laws.Step.PipelinePhases`) keep `WellFormed` through every committed input, with
the issuer resets (`Laws.Step.Framing`) and what the commit compacts under (`KeysAux`). -/
theorem stepKeepsWellFormed {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} (contract : Laws.Step.HookContract hooks hookWrites WellFormed)
    (phases : Laws.Step.Phases WellFormed) (pipeline : Laws.Step.PipelinePhases WellFormed)
    (framing : Laws.Step.Framing hooks hookWrites WellFormed) (counters : Laws.Step.StartKeeps hooks hookWrites KeysAux) :
    StepKeepsWellFormed hooks :=
  fun _ _ _ _ rest ran =>
    let ⟨formed, committed, rested⟩ := running_keeps contract phases
      (Laws.Step.complete_keeps contract phases.toBodyPhases pipeline stateFacts) framing counters (fun _ _ => id)
      rest.committed rest.rested (Laws.State.reset_wellFormed rest.formed rest.committed) ran
    ⟨formed, committed, rested⟩

/-- A committed start makes a well-formed state, from the same obligations and a well-formed fresh instance. -/
theorem startIsWellFormed {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} (contract : Laws.Step.HookContract hooks hookWrites WellFormed)
    (phases : Laws.Step.Phases WellFormed) (pipeline : Laws.Step.PipelinePhases WellFormed)
    (framing : Laws.Step.Framing hooks hookWrites WellFormed) (counters : Laws.Step.StartKeeps hooks hookWrites KeysAux)
    (initial : ∀ program instanceId variables businessKey,
      WellFormed program (State.initial instanceId variables businessKey)) :
    StartIsWellFormed hooks :=
  fun program _ _ ran =>
    let ⟨formed, committed, rested⟩ := step_keeps contract phases (Laws.Step.complete_keeps contract phases.toBodyPhases
      pipeline stateFacts) framing counters (fun _ _ => id) (fun _ _ => Laws.State.reset_wellFormed) (initial program)
      (fun _ given => by simp at given) ran
    ⟨formed, committed, rested⟩

/-- A population run keeps every instance well-formed under its deployment's program when `Step.step` does
(`Laws.Population.runStimuli_held`): every state it holds is committed, so each step starts from a committed one. -/
theorem populationKeepsWellFormed {hooks : Hooks} (steps : StepKeepsWellFormed hooks) (starts : StartIsWellFormed hooks) :
    PopulationKeepsWellFormed hooks :=
  fun _ _ _ ran instance_ member =>
    (Laws.Population.runStimuli_held (good := Laws.Step.AtRest hooks)
      ⟨fun _ _ _ _ holds stepped => steps _ _ _ _ holds stepped, fun _ _ _ stepped => starts _ _ _ stepped⟩
      ran instance_ member).formed

end Kernel.Proofs.State
