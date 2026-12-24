module
public import Kernel.Proofs.Step
public import Kernel.Proofs.Cancellation.Registered
public import Kernel.Laws.IL.Nested
public import Kernel.Laws.State.Nested

/-! # Spike (K5b, third step): what an occurrence enters is of its own element

`EntersOwn.element` says it of every scope occurrence but a called root. `State.enterCalled` enters a called root for the Call's element too,
so the clause holds of all of them. It is carried as `EntersOwn` is (`Kernel/Proofs/Concurrency/Sole.lean`, whose proofs these are); on
landing it replaces that clause. -/

@[expose] public section
namespace K5bOwned
open Kernel Kernel.Proofs.Frame
open Kernel.Laws.State (WellFormed scopeIds)

variable {program : Program}

/-- Every scope occurrence an occurrence owns is of its element, a Call's called root too. -/
structure EntersOwn (program : Program) (s : State) : Prop where
  element : ∀ entry ∈ s.scopes, ∀ o, entry.occurrence = some o → entry.element = some o.element

theorem EntersOwn.fewer {s t : State} (kept : EntersOwn program s) (fewer : ∀ entry ∈ t.scopes, entry ∈ s.scopes) : EntersOwn program t :=
  ⟨fun entry inside => kept.element entry (fewer entry inside)⟩

theorem own_transfers : Transfers [.scopeMap] (EntersOwn program) := fun _ _ agree kept =>
  kept.fewer fun _ inside => Laws.State.scopes_congr (agree .scopeMap (by decide +kernel)) ▸ inside

/-- One entry more, of its owner's element. -/
theorem EntersOwn.enter {s t : State} (kept : EntersOwn program s) {new : ScopeOccurrence} (entries : ∀ entry ∈ t.scopes, entry ∈ s.scopes ∨ entry = new)
    (fresh : ∀ o, new.occurrence = some o → new.element = some o.element) : EntersOwn program t where
  element entry inside o owns := by
    rcases entries entry inside with old | rfl
    · exact kept.element entry old o owns
    · exact fresh o owns

theorem own_frame (program : Program) : FrameAlongside program (EntersOwn program) :=
  .derive [.scopeMap] own_transfers
    (enterScope := .given fun s element parent locals owner formed _ _ source _ kept => by
      rw [Laws.State.enterScope_eq]
      refine kept.enter (fun entry inside => Laws.State.mem_scopeList_insert_cases inside) fun o owns => ?_
      dsimp only at owns ⊢
      rcases source with ⟨occurrence, member, named, rest⟩ | ⟨unowned, -⟩
      · obtain rfl := Option.some.inj (owns.symm.trans named)
        rw [formed.owned.occurrenceElements occurrence member, rest.2.1]
      · rw [unowned] at owns; cases owns)
    (leaveScope := .given fun le s scope _ _ _ kept =>
      kept.fewer fun _ inside => (Laws.State.clearInside_shrinks s scope []).1.subset ((Laws.State.leaveScope_scopes_sublist s scope).subset inside))
    (clearInside := .given fun le s scope keep _ _ _ kept =>
      kept.fewer fun _ inside => (Laws.State.clearInside_shrinks s scope keep).1.subset inside)

theorem own_alongside (program : Program) : Alongside program (EntersOwn program) :=
  { own_frame program with
    instanceBegin := fun s request _ _ _ kept => by rw [Laws.State.signal_eq]; exact kept.fewer fun _ inside => inside
    defer := fun s requests _ _ _ kept => by rw [Laws.State.deferBegins_eq]; exact kept.fewer fun _ inside => inside
    leaveInstance := fun le s _ scope _ _ _ _ kept =>
      kept.fewer fun _ inside => (Laws.State.clearInside_shrinks s scope []).1.subset ((Laws.State.leaveScope_scopes_sublist s scope).subset inside)
    runs := fun _ _ _ _ _ kept => kept.fewer fun _ inside => inside }

theorem own_stores (program : Program) : StoresAlongside program (EntersOwn program) :=
  { own_frame program with storeRuns := fun _ _ _ _ _ kept _ _ => kept.fewer fun _ inside => inside }

theorem own_occurs (program : Program) : OccursAlongside program (EntersOwn program) where
  reserve s element scope role continuation released _ _ _ _ kept :=
    kept.fewer fun _ inside => (Laws.State.reserve_reserves s element scope role continuation released).scopes ▸ inside
  occur s _ _ _ _ _ _ _ _ _ kept := by rw [Laws.State.signal_eq]; exact kept.fewer fun _ inside => inside
  compensate s _ _ _ _ _ _ _ _ _ _ kept := by rw [Laws.State.signal_eq]; exact kept.fewer fun _ inside => inside
  throwCompensate s _ _ _ _ _ _ _ _ _ kept := by rw [Laws.State.signal_eq]; exact kept.fewer fun _ inside => inside
  errorCompensate s _ _ _ _ _ _ _ kept := by rw [Laws.State.signal_eq]; exact kept.fewer fun _ inside => inside
  raise s _ _ _ _ kept := by rw [Laws.State.signal_eq]; exact kept.fewer fun _ inside => inside
  enterCalled s call variables definition businessKey formed member _ _ _ _ kept := by
    rw [Laws.State.enterCalled_eq _ _ _ _ _]
    refine kept.enter (fun entry inside => Laws.State.mem_scopeList_insert_cases inside) fun o owns => ?_
    obtain rfl := Option.some.inj owns
    rw [formed.owned.occurrenceElements call member]

theorem own_step (program : Program) : StepAlongside program (EntersOwn program) where
  toFrameAlongside := own_frame program
  journal _ _ _ _ kept _ _ _ := kept.fewer fun _ inside => inside
  unreport _ kept := kept.fewer fun _ inside => inside
  queueBatch s unit grouped _ _ kept := by rw [Laws.State.queueBatch_grouped_eq]; exact kept.fewer fun _ inside => inside
  dequeue _ _ _ _ kept := kept.fewer fun _ inside => inside
  unqueue _ _ _ kept := kept.fewer fun _ inside => inside
  untoken _ _ _ _ kept := by rw [Laws.State.takeToken_eq]; exact kept.fewer fun _ inside => inside
  begin s request role sourceType formed _ _ _ _ kept :=
    kept.fewer fun _ inside => (Laws.State.beginOccurrence_begins (state := s) request
      (fun _ => formed.distinct.occurrencesKeyed) role sourceType).scopes ▸ inside
  cancel le _ _ formed kept := (own_frame program).cancelOccurrence le
    (fun _ _ _ _ kept => by rw [Laws.State.withoutRecord_eq]; exact kept.fewer fun _ inside => inside)
    (fun _ _ _ kept => kept.fewer fun _ inside => inside) formed kept
  runOrder start s log formed kept counted batches _ after made := by
    have ran := Laws.Step.orderJournal_spec formed counted batches made
    refine ⟨fun entry inside o owns => ?_⟩
    obtain ⟨old, was, renamed⟩ := Laws.Step.compact_scope_of ran inside
    rw [renamed.occurrence] at owns
    obtain ⟨x, named, rfl⟩ := Option.map_eq_some_iff.mp owns
    rw [renamed.element, Laws.State.renameId_element]
    exact kept.element old was x named

/-! ## Of every reached state -/

/-- `WellFormed` with it beside. -/
def Held (program : Program) (s : State) : Prop := WellFormed program s ∧ EntersOwn program s

theorem own_contract : Laws.Step.HookContract Registry.hooks Proofs.Step.registeredWrites Held :=
  Proofs.Step.registered_contract (Proofs.Cancellation.registeredOps_alongside Proofs.Step.registeredOps_wellFormed own_alongside
    own_stores own_occurs) Proofs.State.stateFacts

theorem own_phases : Laws.Step.Phases Held :=
  phases_alongside Proofs.Step.phases own_step fun _ _ _ kept => kept.fewer fun _ inside => inside

theorem own_pipeline (pipeline : Laws.Step.PipelinePhases WellFormed) : Laws.Step.PipelinePhases Held where
  startReserved program s occurrence sourceType holds member unnamed origin := by
    refine ⟨pipeline.startReserved _ _ occurrence sourceType holds.1 member unnamed (origin.mono fun _ held => held.1), ?_⟩
    rw [Laws.State.closeOwnItems_def]
    refine EntersOwn.fewer (s := (s.startReserved occurrence sourceType).1) ?_ fun _ inside => inside
    cases begun : occurrence.begun
    · exact holds.2.fewer fun _ inside => (Laws.State.startReserved_starts s sourceType begun).scopes ▸ inside
    · rw [Laws.State.startReserved_begun s sourceType begun]; exact holds.2
  removeOccurrence _ le s occurrence holds member free :=
    have removed := pipeline.removeOccurrence _ le _ occurrence holds.1 member free
    ⟨⟨removed.1, (own_frame _).removeOccurrence le (fun _ _ _ _ kept => by
      rw [Laws.State.withoutRecord_eq]; exact kept.fewer fun _ inside => inside) holds.1 holds.2⟩, removed.2⟩
  recordEnd _ _ key terminal holds := ⟨pipeline.recordEnd _ _ key terminal holds.1, by
    rw [Laws.State.recordEnd_eq]; exact holds.2.fewer fun _ inside => inside⟩

theorem own_complete : Laws.Step.PipelineKeeps Registry.hooks Held :=
  Laws.Step.complete_keeps own_contract own_phases.toBodyPhases (own_pipeline Proofs.Step.pipelinePhases) Proofs.State.stateFacts

theorem own_initial (instanceId : String) (variables : List (String × Value)) (businessKey : Option String) :
    EntersOwn program (State.initial instanceId variables businessKey) := by
  have unowned : ∀ entry ∈ (State.initial instanceId variables businessKey).scopes, entry.occurrence = none := by
    intro entry inside
    rw [Laws.State.initial_eq] at inside
    rcases Laws.State.mem_scopeList_insert_cases inside with old | rfl
    · obtain ⟨_, at_⟩ := Laws.State.mem_scopeList.mp old
      simp at at_
    · rfl
  exact ⟨fun entry inside o owns => by rw [unowned entry inside] at owns; cases owns⟩

/-- **A committed start or input leaves it**, from a state that has it. -/
theorem step_own {before : Option State} {input : Input} {after : State}
    (entry : ∀ state, before = some state → Held program state ∧ Laws.State.Committed state ∧ Laws.Step.Rested Registry.hooks program state)
    (ran : Step.step Registry.hooks program before input = .ok after) :
    Held program after ∧ Laws.State.Committed after ∧ Laws.Step.Rested Registry.hooks program after :=
  Proofs.State.step_keeps own_contract own_phases own_complete Proofs.Step.registered_framing
    Proofs.Step.registered_keysAux (fun _ _ holds => holds.1)
    (fun _ _ holds committed => ⟨Laws.State.reset_wellFormed holds.1 committed, holds.2.fewer fun _ inside => inside⟩)
    (fun instanceId variables businessKey => ⟨Proofs.Step.initial_wellFormed _ instanceId variables businessKey,
      own_initial instanceId variables businessKey⟩)
    entry ran

/-- **Every state the closure relation reaches has it**, whichever enabled unit runs at each step. -/
theorem reaches_own {ctx : Ctx} {d d' : Option UnitKey} {log log' : Step.RunLog} {state after : State}
    (reach : Proofs.Concurrency.Reaches Registry.hooks ctx d log state d' log' after) (holds : Held ctx.program state)
    (between : Laws.Step.Between state) : Held ctx.program after ∧ Laws.Step.Between after :=
  Proofs.Concurrency.reaches_carries own_contract own_phases.toClosurePhases Proofs.State.stateFacts own_complete
    Proofs.Step.registered_framing (fun _ _ held => held.1) reach holds between

end K5bOwned
