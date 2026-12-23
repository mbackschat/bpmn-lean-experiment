module

public import Kernel.Proofs.Step
public import Kernel.Proofs.Cancellation.Registered

/-! # Proofs: only a looping element's occurrence continues into a Multi-Instance body

An instance is an occurrence, or a queued begin, of its body's element, which loops. So a catch Event's completion, or a
boundary's, goes on by its flows and never counts an instance: K5b's firing argument reads it where a condition's firing
runs that completion in its own unit, which then ends no loop. -/

@[expose] public section
namespace Kernel.Proofs.Concurrency.Looped
open Kernel Kernel.Proofs.Frame
open Kernel.Laws.State (WellFormed Queued allSignals allQueuedTokens)
open Kernel.Laws.MultiInstance (LoopOf)

variable {program : Program} {s t : State}

/-- Every occurrence under its element's own counter, and every queued begin, that continues into a body is of an element
that loops; and the reservation such a begin names is of its own element, which it keeps. An instance's `asyncAfter` anchor, on
the job counter, is outside it (R-04). -/
structure OfLoops (program : Program) (s : State) : Prop where
  occurrences : ∀ o ∈ s.occurrences, ∀ body, o.continuation = .multiInstance body → o.role = .element →
    ∃ loop, LoopOf program o.element loop
  queued : ∀ request, Queued s request → ∀ body, request.continuation = .multiInstance body →
    (∃ loop, LoopOf program request.element loop) ∧ ∀ id, request.reserved = some id → id.element = request.element

theorem OfLoops.move (kept : OfLoops program s)
    (occurrences : ∀ o ∈ t.occurrences, ∃ old ∈ s.occurrences, old.continuation = o.continuation ∧ old.role = o.role ∧ old.element = o.element)
    (queued : ∀ request, Queued t request → ∀ body, request.continuation = .multiInstance body → Queued s request) :
    OfLoops program t where
  occurrences o inside body on role := by
    obtain ⟨old, was, continued, counter, element⟩ := occurrences o inside
    rw [← element]; exact kept.occurrences old was body (continued.trans on) (counter.trans role)
  queued request inside body on := kept.queued request (queued request inside body on) body on

/-- Fewer occurrences and queued entries. -/
theorem OfLoops.shrink (kept : OfLoops program s) (occurrences : ∀ o ∈ t.occurrences, o ∈ s.occurrences)
    (signals : ∀ signal ∈ allSignals t, signal ∈ allSignals s) (tokens : ∀ token ∈ allQueuedTokens t, token ∈ allQueuedTokens s) :
    OfLoops program t :=
  kept.move (fun o inside => ⟨o, occurrences o inside, rfl, rfl, rfl⟩) fun _ inside _ _ => inside.shrink signals tokens

theorem OfLoops.same (kept : OfLoops program s) (occurrences : t.occurrences = s.occurrences)
    (signals : allSignals t = allSignals s) (tokens : allQueuedTokens t = allQueuedTokens s) : OfLoops program t :=
  kept.shrink (fun _ inside => occurrences ▸ inside) (fun _ inside => signals ▸ inside) fun _ inside => tokens ▸ inside

/-- Queuing a signal, whose begin, if it is one that continues into a body, is an instance's. -/
theorem OfLoops.signal (kept : OfLoops program s) (signal : Signal)
    (loops : ∀ request, signal = .begin request → ∀ body, request.continuation = .multiInstance body →
      (∃ loop, LoopOf program request.element loop) ∧ ∀ id, request.reserved = some id → id.element = request.element :=
        by exact fun _ other => nomatch other) :
    OfLoops program (s.signal signal) := by
  rw [Laws.State.signal_eq]
  refine ⟨fun o inside => kept.occurrences o inside, fun request inside body on => ?_⟩
  rcases inside with signals | tokens
  · rw [Laws.State.allSignals_append] at signals
    rcases List.mem_append.mp signals with old | new
    · exact kept.queued request (.inl old) body on
    · exact loops request (List.mem_singleton.mp new).symm body on
  · exact kept.queued request (.inr tokens) body on

/-- A reservation continues by its flows, or into the body of an element that stages its instances. -/
theorem OfLoops.reserve (kept : OfLoops program s) (element : ElementId) (scope : ScopeOccurrenceId)
    (role : ActivationRole := .element) (continuation : Continuation := .flow) (released : Option FlowSource := none)
    (loops : ∀ body, continuation = .multiInstance body → role = .element → ∃ loop, LoopOf program element loop :=
      by exact fun body same => absurd same (Laws.Step.flow_ne_multiInstance body)) :
    OfLoops program (s.reserve element scope role continuation released).1 := by
  have reserves := Laws.State.reserve_reserves s element scope role continuation released
  refine ⟨fun o inside body on counter => ?_, fun request inside body on => kept.queued request
    (inside.shrink (fun _ held => reserves.signals ▸ held) fun _ held => reserves.tokens ▸ held) body on⟩
  rcases reserves.mem_occurrences inside with old | new
  · exact kept.occurrences o old body on counter
  · subst new
    rw [reserves.kind]
    exact loops body (reserves.continued ▸ on) (reserves.role ▸ counter)

theorem loops_transfers : Transfers [.occurrences, .begins, .deferred, .queuedSignals, .queuedTokens] (OfLoops program) :=
  fun s t agree kept => by
    have occurrences : t.occurrences = s.occurrences := agree .occurrences (by decide +kernel)
    have begins : Laws.Step.beginsOf t.batchSignals = Laws.Step.beginsOf s.batchSignals := agree .begins (by decide +kernel)
    have deferred : Laws.Step.deferredOf t.batchTokens = Laws.Step.deferredOf s.batchTokens := agree .deferred (by decide +kernel)
    have signals : t.queuedSignals = s.queuedSignals := agree .queuedSignals (by decide +kernel)
    have tokens : t.queuedTokens = s.queuedTokens := agree .queuedTokens (by decide +kernel)
    refine kept.move (fun o inside => ⟨o, occurrences ▸ inside, rfl, rfl, rfl⟩) fun request inside _ _ => ?_
    rcases inside with signal | token
    · rw [allSignals, signals] at signal
      rcases List.mem_append.mp signal with keyed | batch
      · exact .inl (List.mem_append_left _ keyed)
      · exact .inl (List.mem_append_right _ (Laws.Step.mem_beginsOf.mp (begins ▸ Laws.Step.mem_beginsOf.mpr batch)))
    · rw [allQueuedTokens, tokens] at token
      rcases List.mem_append.mp token with keyed | batch
      · exact .inr (List.mem_append_left _ keyed)
      · exact .inr (List.mem_append_right _ (Laws.Step.mem_deferredOf.mp (deferred ▸ Laws.Step.mem_deferredOf.mpr batch)))

theorem loops_frame (program : Program) : FrameAlongside program (OfLoops program) :=
  .derive [.occurrences, .begins, .deferred, .queuedSignals, .queuedTokens] loops_transfers
    (signalBegin := .given fun s request formed fits _ kept => kept.signal _ fun _ same body on => by
      cases same
      rcases fits with ⟨other, _⟩ | ⟨_, held, present, named, _, role, _, element, continues, _⟩
      · exact absurd on (other body)
      · rw [element]
        exact ⟨kept.occurrences held present body (continues ▸ on) role, fun id same => by
          rw [← Option.some.inj (named.symm.trans same)]; exact formed.owned.occurrenceElements held present⟩)
    (reserve := .given fun _ element scope _ _ _ _ kept => kept.reserve element scope)
    (leaveScope := .given fun le _ _ formed present _ kept =>
      have left := Laws.State.leaveScope_left (le := le) formed present
      kept.shrink (fun _ inside => left.occurrencesSublist.subset inside) (fun _ held => left.signals ▸ held)
        fun _ held => left.tokensSublist.subset held)
    (clearInside := .given fun le _ _ keep formed present _ kept =>
      have cleared := Laws.State.clearInside_cleared (le := le) formed present keep
      kept.shrink (fun _ held => cleared.occurrencesSublist.subset held) (fun _ held => cleared.signals ▸ held)
        fun _ held => cleared.tokensSublist.subset held)
    (disarm := .given fun s host _ kept => by
      have within := fun o (inside : o ∈ (s.disarm host).occurrences) => (Laws.State.disarm_occurrences s host).subset inside
      rw [Laws.State.disarm_def] at within ⊢
      exact kept.shrink within (fun _ held => held) fun _ held => held)
    (removeVariable := .given fun s target name _ kept =>
      have same := Laws.State.removeVariable_same s target name
      kept.same same.occurrences same.signals same.tokens)

theorem loops_alongside (program : Program) : Alongside program (OfLoops program) :=
  { loops_frame program with
    instanceBegin := fun _ request _ begins _ kept => kept.signal _ fun _ same _ _ => by
      cases same; exact ⟨begins.2.1, fun _ named => by rw [begins.2.2] at named; cases named⟩
    defer := fun s requests _ begins _ kept => by
      have tokens := Laws.State.allQueuedTokens_deferBegins s requests
      rw [Laws.State.deferBegins_eq] at tokens ⊢
      refine ⟨fun o inside => kept.occurrences o inside, fun request inside body on => ?_⟩
      rcases inside with signals | queued
      · exact kept.queued request (.inl signals) body on
      · rw [tokens] at queued
        rcases List.mem_append.mp queued with old | new
        · exact kept.queued request (.inr old) body on
        · obtain ⟨other, listed, same⟩ := List.mem_map.mp (List.mem_reverse.mp new)
          cases same; exact ⟨(begins request listed).2.1, fun _ named => by rw [(begins request listed).2.2] at named; cases named⟩
    leaveInstance := fun le _ _ _ formed _ _ present kept =>
      have left := Laws.State.leaveScope_left (le := le) formed present
      kept.shrink (fun _ inside => left.occurrencesSublist.subset inside) (fun _ held => left.signals ▸ held)
        fun _ held => left.tokensSublist.subset held
    runs := fun _ _ _ _ _ kept => kept.same rfl rfl rfl }

theorem loops_stores (program : Program) : StoresAlongside program (OfLoops program) :=
  { loops_frame program with storeRuns := fun _ _ _ _ _ kept _ _ => kept.same rfl rfl rfl }

theorem loops_occurs (program : Program) : OccursAlongside program (OfLoops program) where
  reserve _ element scope role continuation released _ _ admitted _ kept :=
    kept.reserve element scope role continuation released fun body on counter => by
      rcases admitted with ⟨_, flows, _⟩ | ⟨_, flows⟩ | ⟨_, _, reserved⟩
      · exact absurd (flows ▸ on) (Laws.Step.flow_ne_multiInstance body)
      · exact absurd (flows ▸ on) (Laws.Step.flow_ne_multiInstance body)
      · obtain ⟨loop, looped, -⟩ := (Option.any_eq_true _ _).mp (Laws.IL.looping_of_stagesInstances (reserved.stages counter))
        exact ⟨loop, looped⟩
  occur _ _ _ _ _ _ _ _ _ _ kept := kept.signal _
  compensate _ _ _ _ _ _ _ _ _ _ _ kept := kept.signal _
  throwCompensate _ _ _ _ _ _ _ _ _ _ kept := kept.signal _
  errorCompensate _ _ _ _ _ _ _ _ kept := kept.signal _
  raise _ _ _ _ _ kept := kept.signal _
  enterCalled _ _ _ _ _ _ _ _ _ _ _ kept := by rw [Laws.State.enterCalled_eq _ _ _ _ _]; exact kept.same rfl rfl rfl

theorem loops_step (program : Program) : StepAlongside program (OfLoops program) where
  toFrameAlongside := loops_frame program
  journal _ _ _ _ kept _ _ _ := kept.same rfl rfl rfl
  unreport _ kept := kept.same rfl rfl rfl
  queueBatch s unit grouped _ _ kept := by
    have signals := Laws.State.allSignals_queueBatch s unit grouped
    have tokens := Laws.State.allQueuedTokens_queueBatch s unit grouped
    rw [Laws.State.queueBatch_grouped_eq] at signals tokens ⊢
    exact kept.shrink (fun _ inside => inside) (fun _ held => signals.subset held) fun _ held => tokens.subset held
  dequeue _ _ _ fewer kept := kept.shrink (fun _ inside => inside) (Laws.State.allSignals_batch fewer) fun _ held => held
  unqueue _ _ _ kept := kept.shrink (fun _ inside => inside) Laws.State.allSignals_unqueue fun _ held => held
  untoken _ _ _ _ kept := by
    rw [Laws.State.takeToken_eq]
    exact kept.shrink (fun _ inside => inside) (fun _ held => held) fun _ held => (Laws.State.values_erase_fewer.append_right _).subset held
  begin s request role sourceType formed _ _ _ origin kept := by
    have begins := Laws.State.beginOccurrence_begins (state := s) request (fun _ => formed.distinct.occurrencesKeyed) role sourceType
    refine ⟨fun o inside body on counter => ?_, fun other inside body on => kept.queued other
      (inside.shrink (fun _ held => begins.signals ▸ held) fun _ held => begins.tokens ▸ held) body on⟩
    rcases begins.mem_occurrences inside with old | new
    · exact kept.occurrences o old body on counter
    · subst new
      rw [begins.continued] at on
      rcases origin with ⟨flows, _, _⟩ | ⟨queue, held, dequeued, -⟩
      · exact (Laws.Step.flow_ne_multiInstance body (flows.symm.trans on)).elim
      · have inQueue : Queued queue request := by
          rcases dequeued.queued with ⟨unit, found, _⟩ | ⟨unit, found, _⟩
          · exact .inl (List.mem_append_left _ (Laws.State.mem_values.mpr ⟨unit, found⟩))
          · exact .inr (List.mem_append_left _ (Laws.State.mem_values.mpr ⟨unit, found⟩))
        obtain ⟨loops, own⟩ := held.2.queued request inQueue body on
        rcases begins.source with ⟨reserved, source⟩ | ⟨reserved, source⟩ | fresh
        · rw [source.element, ← formed.owned.occurrenceElements reserved source.member, own _ source.named]; exact loops
        · rw [source.element, ← formed.owned.occurrenceElements reserved source.member, own _ source.named]; exact loops
        · rw [fresh.element]; exact loops
  cancel le _ _ formed kept := (loops_frame program).cancelOccurrence le
    (fun s id _ _ kept => by
      have fewer := (Laws.State.withoutRecord_occurrences_sublist s id).subset
      rw [Laws.State.withoutRecord_eq] at fewer ⊢
      exact kept.shrink (fun _ inside => fewer inside) (fun _ held => held) fun _ held => held)
    (fun _ _ _ kept => kept.same rfl rfl rfl) formed kept
  runOrder start s log formed kept counted batches _ after made := by
    have ran := Laws.Step.orderJournal_spec formed counted batches made
    have facts := Laws.Step.ordered_facts log formed counted batches
    have quiet := Laws.Step.compact_quiet ran ⟨facts.quietSignals, facts.quietTokens⟩
    refine ⟨fun o inside body on counter => ?_, fun request inside => ?_⟩
    · obtain ⟨old, was, rfl⟩ := Laws.Step.compact_occurrence_eq ran inside
      obtain ⟨earlier, continued, -⟩ := Continuation.rekey_eq_multiInstance on
      exact kept.occurrences old was earlier continued counter
    · rcases inside with signal | token
      · rw [quiet.1] at signal; cases signal
      · rw [quiet.2] at token; cases token

/-! ## Of every reached state -/

/-- `WellFormed` with it beside. -/
def Held (program : Program) (s : State) : Prop := WellFormed program s ∧ OfLoops program s

theorem loops_contract : Laws.Step.HookContract Registry.hooks Proofs.Step.registeredWrites Held :=
  Proofs.Step.registered_contract (Proofs.Cancellation.registeredOps_alongside Proofs.Step.registeredOps_wellFormed loops_alongside
    loops_stores loops_occurs) Proofs.State.stateFacts

theorem loops_phases : Laws.Step.Phases Held :=
  phases_alongside Proofs.Step.phases loops_step fun _ _ _ kept => kept.same rfl rfl rfl

theorem loops_pipeline (pipeline : Laws.Step.PipelinePhases WellFormed) : Laws.Step.PipelinePhases Held where
  startReserved program s occurrence sourceType holds member unnamed origin := by
    refine ⟨pipeline.startReserved _ _ occurrence sourceType holds.1 member unnamed (origin.mono fun _ held => held.1), ?_⟩
    rw [Laws.State.closeOwnItems_def]
    refine OfLoops.same (s := (s.startReserved occurrence sourceType).1) ?_ rfl rfl rfl
    cases begun : occurrence.begun
    · have starts := Laws.State.startReserved_starts s sourceType begun
      refine holds.2.move (fun o inside => ?_) fun _ inside _ _ =>
        inside.shrink (fun _ held => starts.signals ▸ held) fun _ held => starts.tokens ▸ held
      rcases starts.mem_occurrences inside with old | rfl
      · exact ⟨o, old, rfl, rfl, rfl⟩
      · exact ⟨occurrence, member, rfl, rfl, rfl⟩
    · rw [Laws.State.startReserved_begun s sourceType begun]; exact holds.2
  removeOccurrence _ le s occurrence holds member free :=
    have removed := pipeline.removeOccurrence _ le _ occurrence holds.1 member free
    ⟨⟨removed.1, (loops_frame _).removeOccurrence le (fun s id _ _ kept => by
      have fewer := (Laws.State.withoutRecord_occurrences_sublist s id).subset
      rw [Laws.State.withoutRecord_eq] at fewer ⊢
      exact kept.shrink (fun _ inside => fewer inside) (fun _ held => held) fun _ held => held) holds.1 holds.2⟩, removed.2⟩
  recordEnd _ _ key terminal holds := ⟨pipeline.recordEnd _ _ key terminal holds.1, by
    rw [Laws.State.recordEnd_eq]; exact holds.2.same rfl rfl rfl⟩

theorem loops_complete : Laws.Step.PipelineKeeps Registry.hooks Held :=
  Laws.Step.complete_keeps loops_contract loops_phases.toBodyPhases (loops_pipeline Proofs.Step.pipelinePhases) Proofs.State.stateFacts

theorem loops_initial (instanceId : String) (variables : List (String × Value)) (businessKey : Option String) :
    OfLoops program (State.initial instanceId variables businessKey) := by
  constructor <;> simp [Queued, allSignals, allQueuedTokens, Laws.State.initial_eq, Laws.State.occurrences_eq,
    Laws.State.occurrenceList_empty]

/-- **A committed start or input leaves it**, from a state that has it. -/
theorem step_loops {before : Option State} {input : Input} {after : State}
    (entry : ∀ state, before = some state → Held program state ∧ Laws.State.Committed state ∧ Laws.Step.Rested Registry.hooks program state)
    (ran : Step.step Registry.hooks program before input = .ok after) :
    Held program after ∧ Laws.State.Committed after ∧ Laws.Step.Rested Registry.hooks program after :=
  Proofs.State.step_keeps loops_contract loops_phases loops_complete Proofs.Step.registered_framing
    Proofs.Step.registered_keysAux (fun _ _ holds => holds.1)
    (fun _ _ holds committed => ⟨Laws.State.reset_wellFormed holds.1 committed, holds.2.same rfl rfl rfl⟩)
    (fun instanceId variables businessKey => ⟨Proofs.Step.initial_wellFormed _ instanceId variables businessKey,
      loops_initial instanceId variables businessKey⟩)
    entry ran

/-- An occurrence of an element that carries no loop, under its own counter, continues into no body. -/
theorem OfLoops.unlooped (kept : OfLoops program s) {o : Occurrence} (stands : o ∈ s.occurrences) (role : o.role = .element)
    (bare : ((program.element? o.element).bind (·.envelope?)).bind (·.multiInstance) = none) (body : OccurrenceId) :
    o.continuation ≠ .multiInstance body := fun on => by
  obtain ⟨loop, looped⟩ := kept.occurrences o stands body on role
  unfold LoopOf at looped; rw [bare] at looped; cases looped

end Kernel.Proofs.Concurrency.Looped
