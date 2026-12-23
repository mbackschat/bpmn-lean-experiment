module
public import Kernel.Proofs.Step
public import Kernel.Proofs.Cancellation.Registered
public import Kernel.Laws.IL.Nested
public import Kernel.Laws.State.Nested

/-! # Proofs: what an occurrence enters, it enters once

`Kernel.Laws.Step.HookContract` gives every entry hook an occurrence that owns no scope occurrence (`Laws.Flow.OwnsNone`),
which `Step` proves of a begin and asks at a release, so an occurrence owns at most one scope occurrence besides a Call's
called root. An Activity's may own two: a Call with inputs owns its frame and its called root. K5b's firing argument
needs an owner that owns one, and has it wherever the scope occurrence holds an Event Sub-Process start (`owner_sole`),
since such an owner is a Scope's, and wherever it is no frame (`EntersOnce.lone`). -/

@[expose] public section
namespace Kernel.Proofs.Concurrency.Sole
open Kernel Kernel.Proofs.Frame
open Kernel.Laws.State (WellFormed scopeIds)

variable {program : Program}

/-- An occurrence owns, besides called roots, at most one scope occurrence, of its own element; only an Activity's owns a
called root. -/
structure EntersOnce (program : Program) (s : State) : Prop where
  element : ∀ entry ∈ s.scopes, ∀ o, entry.occurrence = some o → entry.calledInstance = none → entry.element = some o.element
  once : ∀ a ∈ s.scopes, ∀ b ∈ s.scopes, ∀ o, a.occurrence = some o → b.occurrence = some o → a.calledInstance = none →
    b.calledInstance = none → a.id = b.id
  called : ∀ entry ∈ s.scopes, ∀ o, entry.occurrence = some o → entry.calledInstance.isSome = true →
    ((program.element? o.element).bind (·.activity?)).isSome = true
  lone : ∀ a ∈ s.scopes, ∀ b ∈ s.scopes, ∀ o, a.occurrence = some o → b.occurrence = some o → a.calledInstance = none →
    a.frame = false → b.id = a.id

theorem EntersOnce.fewer {s t : State} (kept : EntersOnce program s) (fewer : ∀ entry ∈ t.scopes, entry ∈ s.scopes) :
    EntersOnce program t :=
  ⟨fun entry inside => kept.element entry (fewer entry inside),
    fun a inA b inB => kept.once a (fewer a inA) b (fewer b inB), fun entry inside => kept.called entry (fewer entry inside),
    fun a inA b inB => kept.lone a (fewer a inA) b (fewer b inB)⟩

theorem once_transfers : Transfers [.scopeMap] (EntersOnce program) := fun _ _ agree kept =>
  kept.fewer fun _ inside => Laws.State.scopes_congr (agree .scopeMap (by decide +kernel)) ▸ inside

/-- One entry more: a called root of an Activity's occurrence that owned at most its frame, or one of the owner's element,
whose owner owned none. -/
theorem EntersOnce.enter {s t : State} (kept : EntersOnce program s) {new : ScopeOccurrence}
    (entries : ∀ entry ∈ t.scopes, entry ∈ s.scopes ∨ entry = new)
    (fresh : ∀ o, new.occurrence = some o → (new.calledInstance.isSome = true ∧ ((program.element? o.element).bind (·.activity?)).isSome = true ∧
      Laws.Flow.OwnsFrame s o) ∨
      (new.calledInstance = none ∧ new.element = some o.element ∧ Laws.Flow.OwnsNone s o)) : EntersOnce program t where
  element entry inside o owns uncalled := by
    rcases entries entry inside with old | rfl
    · exact kept.element entry old o owns uncalled
    · rcases fresh o owns with ⟨called, -⟩ | ⟨-, element, -⟩
      · rw [uncalled] at called; cases called
      · exact element
  once a inA b inB o ownsA ownsB uncalledA uncalledB := by
    have alone : ∀ old ∈ s.scopes, old.occurrence = some o → new.occurrence = some o → new.calledInstance = none → False :=
      fun old inOld ownsOld ownsNew uncalled => by
        rcases fresh o ownsNew with ⟨called, -⟩ | ⟨-, -, none_⟩
        · rw [uncalled] at called; cases called
        · exact none_ old inOld ownsOld
    rcases entries a inA with oldA | rfl <;> rcases entries b inB with oldB | rfl
    · exact kept.once a oldA b oldB o ownsA ownsB uncalledA uncalledB
    · exact (alone a oldA ownsA ownsB uncalledB).elim
    · exact (alone b oldB ownsB ownsA uncalledA).elim
    · rfl
  called entry inside o owns called := by
    rcases entries entry inside with old | rfl
    · exact kept.called entry old o owns called
    · rcases fresh o owns with ⟨-, activity, -⟩ | ⟨uncalled, -⟩
      · exact activity
      · rw [uncalled] at called; cases called
  lone a inA b inB o ownsA ownsB uncalled unframed := by
    rcases entries a inA with oldA | rfl <;> rcases entries b inB with oldB | rfl
    · exact kept.lone a oldA b oldB o ownsA ownsB uncalled unframed
    · rcases fresh o ownsB with ⟨-, -, frames⟩ | ⟨-, -, none_⟩
      · rw [(frames a oldA ownsA).1] at unframed; cases unframed
      · exact (none_ a oldA ownsA).elim
    · rcases fresh o ownsA with ⟨called, -⟩ | ⟨-, -, none_⟩
      · rw [uncalled] at called; cases called
      · exact (none_ b oldB ownsB).elim
    · rfl

theorem once_frame (program : Program) : FrameAlongside program (EntersOnce program) :=
  .derive [.scopeMap] once_transfers
    (enterScope := .given fun s element parent locals owner formed _ _ source _ kept => by
      rw [Laws.State.enterScope_eq]
      refine kept.enter (fun entry inside => Laws.State.mem_scopeList_insert_cases inside) fun o owns => .inr ⟨rfl, ?_⟩
      dsimp only at owns ⊢
      rcases source with ⟨occurrence, member, named, rest⟩ | ⟨unowned, -⟩
      · obtain rfl := Option.some.inj (owns.symm.trans named)
        exact ⟨by rw [formed.owned.occurrenceElements occurrence member, rest.2.1], rest.2.2.2⟩
      · rw [unowned] at owns; cases owns)
    (leaveScope := .given fun le s scope _ _ _ kept =>
      kept.fewer fun _ inside => (Laws.State.clearInside_shrinks s scope []).1.subset ((Laws.State.leaveScope_scopes_sublist s scope).subset inside))
    (clearInside := .given fun le s scope keep _ _ _ kept =>
      kept.fewer fun _ inside => (Laws.State.clearInside_shrinks s scope keep).1.subset inside)

theorem once_alongside (program : Program) : Alongside program (EntersOnce program) :=
  { once_frame program with
    instanceBegin := fun s request _ _ _ kept => by rw [Laws.State.signal_eq]; exact kept.fewer fun _ inside => inside
    defer := fun s requests _ _ _ kept => by rw [Laws.State.deferBegins_eq]; exact kept.fewer fun _ inside => inside
    leaveInstance := fun le s _ scope _ _ _ _ kept =>
      kept.fewer fun _ inside => (Laws.State.clearInside_shrinks s scope []).1.subset ((Laws.State.leaveScope_scopes_sublist s scope).subset inside)
    runs := fun _ _ _ _ _ kept => kept.fewer fun _ inside => inside }

theorem once_stores (program : Program) : StoresAlongside program (EntersOnce program) :=
  { once_frame program with storeRuns := fun _ _ _ _ _ kept _ _ => kept.fewer fun _ inside => inside }

theorem once_occurs (program : Program) : OccursAlongside program (EntersOnce program) where
  reserve s element scope role continuation released _ _ _ _ kept :=
    kept.fewer fun _ inside => (Laws.State.reserve_reserves s element scope role continuation released).scopes ▸ inside
  occur s _ _ _ _ _ _ _ _ _ kept := by rw [Laws.State.signal_eq]; exact kept.fewer fun _ inside => inside
  compensate s _ _ _ _ _ _ _ _ _ _ kept := by rw [Laws.State.signal_eq]; exact kept.fewer fun _ inside => inside
  throwCompensate s _ _ _ _ _ _ _ _ _ kept := by rw [Laws.State.signal_eq]; exact kept.fewer fun _ inside => inside
  errorCompensate s _ _ _ _ _ _ _ kept := by rw [Laws.State.signal_eq]; exact kept.fewer fun _ inside => inside
  raise s _ _ _ _ kept := by rw [Laws.State.signal_eq]; exact kept.fewer fun _ inside => inside
  enterCalled s call variables definition businessKey formed member _ _ binds frames kept := by
    rw [Laws.State.enterCalled_eq _ _ _ _ _]
    refine kept.enter (fun entry inside => Laws.State.mem_scopeList_insert_cases inside) fun o owns => .inl ⟨rfl, ?_⟩
    obtain rfl := Option.some.inj owns
    exact ⟨by rw [formed.owned.occurrenceElements call member]; exact binds.activity, frames⟩

theorem once_step (program : Program) : StepAlongside program (EntersOnce program) where
  toFrameAlongside := once_frame program
  journal _ _ _ _ kept _ _ _ := kept.fewer fun _ inside => inside
  unreport _ kept := kept.fewer fun _ inside => inside
  queueBatch s unit grouped _ _ kept := by rw [Laws.State.queueBatch_grouped_eq]; exact kept.fewer fun _ inside => inside
  dequeue _ _ _ _ kept := kept.fewer fun _ inside => inside
  unqueue _ _ _ kept := kept.fewer fun _ inside => inside
  untoken _ _ _ _ kept := by rw [Laws.State.takeToken_eq]; exact kept.fewer fun _ inside => inside
  begin s request role sourceType formed _ _ _ _ kept :=
    kept.fewer fun _ inside => (Laws.State.beginOccurrence_begins (state := s) request
      (fun _ => formed.distinct.occurrencesKeyed) role sourceType).scopes ▸ inside
  cancel le _ _ formed kept := (once_frame program).cancelOccurrence le
    (fun _ _ _ _ kept => by rw [Laws.State.withoutRecord_eq]; exact kept.fewer fun _ inside => inside)
    (fun _ _ _ kept => kept.fewer fun _ inside => inside) formed kept
  runOrder start s log formed kept counted batches _ after made := by
    have ran := Laws.Step.orderJournal_spec formed counted batches made
    have facts := Laws.Step.ordered_facts log formed counted batches
    -- Owners the commit renames alike were one, since each stands.
    have apart : ∀ {a b : ScopeOccurrence} {x y : OccurrenceId}, a ∈ s.scopes → b ∈ s.scopes → a.occurrence = some x → b.occurrence = some y →
        Kernel.renameId (Laws.Step.commitRenaming program.options.branchSchedule start log (Laws.Step.ordered log s)) x =
          Kernel.renameId (Laws.Step.commitRenaming program.options.branchSchedule start log (Laws.Step.ordered log s)) y → x = y :=
      fun {a b x y} inA inB ownsA ownsB same => by
        obtain ⟨first, firstIn, rfl, -⟩ := facts.owned.scopeOwners a inA x ownsA
        obtain ⟨second, secondIn, rfl, -⟩ := facts.owned.scopeOwners b inB y ownsB
        exact Laws.Step.renamed_apart facts.counted facts.issued facts.owned facts.rooted facts.owned.occurrenceKeys
          (facts.issued.occurrences first firstIn) secondIn same
    have still : ∀ {old new : ScopeOccurrence}, Laws.Step.ScopeRenamed (Laws.Step.commitRenaming program.options.branchSchedule start log
        (Laws.Step.ordered log s)) old new → new.calledInstance.isSome = old.calledInstance.isSome := fun renamed => by
      rw [renamed.calledInstance, Option.isSome_map]
    have uncall : ∀ {old new : ScopeOccurrence}, Laws.Step.ScopeRenamed (Laws.Step.commitRenaming program.options.branchSchedule start log
        (Laws.Step.ordered log s)) old new → new.calledInstance = none → old.calledInstance = none := fun renamed none_ => by
      have same := still renamed
      rw [none_] at same
      exact Option.not_isSome_iff_eq_none.mp (by rw [← same]; simp)
    refine ⟨fun entry inside o owns uncalled => ?_, fun a inA b inB o ownsA ownsB uncalledA uncalledB => ?_, fun entry inside o owns called => ?_,
      fun a inA b inB o ownsA ownsB uncalled unframed => ?_⟩
    · obtain ⟨old, was, renamed⟩ := Laws.Step.compact_scope_of ran inside
      rw [renamed.occurrence] at owns
      obtain ⟨x, named, rfl⟩ := Option.map_eq_some_iff.mp owns
      rw [renamed.element, Laws.State.renameId_element]
      exact kept.element old was x named (uncall renamed uncalled)
    · obtain ⟨oldA, wasA, renamedA⟩ := Laws.Step.compact_scope_of ran inA
      obtain ⟨oldB, wasB, renamedB⟩ := Laws.Step.compact_scope_of ran inB
      rw [renamedA.occurrence] at ownsA
      rw [renamedB.occurrence] at ownsB
      obtain ⟨x, namedA, sameA⟩ := Option.map_eq_some_iff.mp ownsA
      obtain ⟨y, namedB, sameB⟩ := Option.map_eq_some_iff.mp ownsB
      obtain rfl := apart wasA wasB namedA namedB (sameA.trans sameB.symm)
      rw [renamedA.id, renamedB.id, kept.once oldA wasA oldB wasB x namedA namedB (uncall renamedA uncalledA)
        (uncall renamedB uncalledB)]
    · obtain ⟨old, was, renamed⟩ := Laws.Step.compact_scope_of ran inside
      rw [renamed.occurrence] at owns
      obtain ⟨x, named, rfl⟩ := Option.map_eq_some_iff.mp owns
      rw [Laws.State.renameId_element]
      exact kept.called old was x named (still renamed ▸ called)
    · obtain ⟨oldA, wasA, renamedA⟩ := Laws.Step.compact_scope_of ran inA
      obtain ⟨oldB, wasB, renamedB⟩ := Laws.Step.compact_scope_of ran inB
      rw [renamedA.occurrence] at ownsA
      rw [renamedB.occurrence] at ownsB
      obtain ⟨x, namedA, sameA⟩ := Option.map_eq_some_iff.mp ownsA
      obtain ⟨y, namedB, sameB⟩ := Option.map_eq_some_iff.mp ownsB
      obtain rfl := apart wasA wasB namedA namedB (sameA.trans sameB.symm)
      rw [renamedA.id, renamedB.id, kept.lone oldA wasA oldB wasB x namedA namedB (uncall renamedA uncalled)
        (renamedA.frame ▸ unframed)]

/-! ## Of every reached state -/

/-- `WellFormed` with it beside. -/
def Held (program : Program) (s : State) : Prop := WellFormed program s ∧ EntersOnce program s

theorem once_contract : Laws.Step.HookContract Registry.hooks Proofs.Step.registeredWrites Held :=
  Proofs.Step.registered_contract (Proofs.Cancellation.registeredOps_alongside Proofs.Step.registeredOps_wellFormed once_alongside
    once_stores once_occurs) Proofs.State.stateFacts

theorem once_phases : Laws.Step.Phases Held :=
  phases_alongside Proofs.Step.phases once_step fun _ _ _ kept => kept.fewer fun _ inside => inside

theorem once_pipeline (pipeline : Laws.Step.PipelinePhases WellFormed) : Laws.Step.PipelinePhases Held where
  startReserved program s occurrence sourceType holds member unnamed origin := by
    refine ⟨pipeline.startReserved _ _ occurrence sourceType holds.1 member unnamed (origin.mono fun _ held => held.1), ?_⟩
    rw [Laws.State.closeOwnItems_def]
    refine EntersOnce.fewer (s := (s.startReserved occurrence sourceType).1) ?_ fun _ inside => inside
    cases begun : occurrence.begun
    · exact holds.2.fewer fun _ inside => (Laws.State.startReserved_starts s sourceType begun).scopes ▸ inside
    · rw [Laws.State.startReserved_begun s sourceType begun]; exact holds.2
  removeOccurrence _ le s occurrence holds member free :=
    have removed := pipeline.removeOccurrence _ le _ occurrence holds.1 member free
    ⟨⟨removed.1, (once_frame _).removeOccurrence le (fun _ _ _ _ kept => by
      rw [Laws.State.withoutRecord_eq]; exact kept.fewer fun _ inside => inside) holds.1 holds.2⟩, removed.2⟩
  recordEnd _ _ key terminal holds := ⟨pipeline.recordEnd _ _ key terminal holds.1, by
    rw [Laws.State.recordEnd_eq]; exact holds.2.fewer fun _ inside => inside⟩

theorem once_complete : Laws.Step.PipelineKeeps Registry.hooks Held :=
  Laws.Step.complete_keeps once_contract once_phases.toBodyPhases (once_pipeline Proofs.Step.pipelinePhases) Proofs.State.stateFacts

theorem once_initial (instanceId : String) (variables : List (String × Value)) (businessKey : Option String) :
    EntersOnce program (State.initial instanceId variables businessKey) := by
  have unowned : ∀ entry ∈ (State.initial instanceId variables businessKey).scopes, entry.occurrence = none := by
    intro entry inside
    rw [Laws.State.initial_eq] at inside
    rcases Laws.State.mem_scopeList_insert_cases inside with old | rfl
    · obtain ⟨_, at_⟩ := Laws.State.mem_scopeList.mp old
      simp at at_
    · rfl
  constructor
  · intro entry inside o owns; rw [unowned entry inside] at owns; cases owns
  · intro a inA _ _ o owns; rw [unowned a inA] at owns; cases owns
  · intro entry inside o owns; rw [unowned entry inside] at owns; cases owns
  · intro a inA _ _ o owns; rw [unowned a inA] at owns; cases owns

/-- **A committed start or input leaves it**, from a state that has it. -/
theorem step_once {before : Option State} {input : Input} {after : State}
    (entry : ∀ state, before = some state → Held program state ∧ Laws.State.Committed state ∧ Laws.Step.Rested Registry.hooks program state)
    (ran : Step.step Registry.hooks program before input = .ok after) :
    Held program after ∧ Laws.State.Committed after ∧ Laws.Step.Rested Registry.hooks program after :=
  Proofs.State.step_keeps once_contract once_phases once_complete Proofs.Step.registered_framing
    Proofs.Step.registered_keysAux (fun _ _ holds => holds.1)
    (fun _ _ holds committed => ⟨Laws.State.reset_wellFormed holds.1 committed, holds.2.fewer fun _ inside => inside⟩)
    (fun instanceId variables businessKey => ⟨Proofs.Step.initial_wellFormed _ instanceId variables businessKey,
      once_initial instanceId variables businessKey⟩)
    entry ran

/-- **Every state the closure relation reaches has it**, whichever enabled unit runs at each step. -/
theorem reaches_once {ctx : Ctx} {d d' : Option UnitKey} {log log' : Step.RunLog} {state after : State}
    (reach : Proofs.Concurrency.Reaches Registry.hooks ctx d log state d' log' after) (holds : Held ctx.program state)
    (between : Laws.Step.Between state) : Held ctx.program after ∧ Laws.Step.Between after :=
  Proofs.Concurrency.reaches_carries once_contract once_phases.toClosurePhases Proofs.State.stateFacts once_complete
    Proofs.Step.registered_framing (fun _ _ held => held.1) reach holds between

/-- Where a Scope's occurrence owns an uncalled scope occurrence, it owns no other: only an Activity's owns a called root. -/
theorem EntersOnce.sole {s : State} (kept : EntersOnce program s) (nested : Laws.IL.ILNested program) {entry : ScopeOccurrence}
    (stands : entry ∈ s.scopes) (uncalled : entry.calledInstance = none) {o : OccurrenceId} (owns : entry.occurrence = some o)
    (isScope : ((program.element? o.element).bind (·.scope?)).isSome = true) :
    ∀ other ∈ s.scopes, other.occurrence = some o → other.id = entry.id := by
  intro other inOther ownsOther
  cases called : other.calledInstance with
  | none => exact kept.once other inOther entry stands o ownsOther owns called uncalled
  | some instance_ =>
    have activity := kept.called other inOther o ownsOther (by rw [called]; rfl)
    cases found : program.element? o.element with
    | none => rw [found] at isScope; cases isScope
    | some element =>
      rw [found, Option.bind_some] at activity isScope
      rw [nested.activityUnscoped element activity] at isScope; cases isScope

/-- **The owner of a scope occurrence an Event Sub-Process start stands in owns no other**: the start's parent is a Scope. -/
theorem owner_sole {s : State} (formed : WellFormed program s) (kept : EntersOnce program s) (nested : Laws.IL.ILNested program)
    {item : OpenItem} (inside : item ∈ itemList s.openItems) (site : item.site = .start) {entry : ScopeOccurrence}
    (stands : entry ∈ s.scopes) (named : entry.id = item.scope) (uncalled : entry.calledInstance = none) {o : OccurrenceId}
    (owns : entry.occurrence = some o) : ∀ other ∈ s.scopes, other.occurrence = some o → other.id = item.scope := by
  rw [← named]
  refine kept.sole nested stands uncalled owns ?_
  obtain ⟨child, listed, -⟩ := formed.startsPlaced item inside site
  have at_ : s.scopeMap[item.scope]? = some entry := by
    obtain ⟨key, found⟩ := Laws.State.mem_scopeList.mp stands
    rw [← named, formed.distinct.scopesKeyed key entry found]; exact found
  unfold Laws.State.declaredAt at listed
  simp only [at_, Option.filter_some, named, BEq.rfl, ↓reduceIte, Option.bind_some, uncalled] at listed
  rw [kept.element entry stands o owns uncalled] at listed
  obtain ⟨scope, found, isScope⟩ := nested.parentsScoped child (Laws.IL.mem_children listed) o.element
    (Laws.IL.children_parent listed)
  rw [found]; exact isScope

/-- A Scope's IL parent is a Scope. -/
theorem parent_scoped (nested : Laws.IL.ILNested program) {id parent : ElementId}
    (isScope : ((program.element? id).bind (·.scope?)).isSome = true) (named : Laws.State.ilParent program id = some parent) :
    ((program.element? parent).bind (·.scope?)).isSome = true := by
  cases found : program.element? id with
  | none => rw [found] at isScope; cases isScope
  | some element =>
    rw [Laws.State.ilParent_of_element found] at named
    obtain ⟨scope, known, scoped_⟩ := nested.parentsScoped element (Laws.IL.element?_mem found) parent named
    rw [known]; exact scoped_

/-- Work of a Scope lies, in an uncalled scope occurrence entered for an element, in a Scope's. -/
theorem lies_scoped (nested : Laws.IL.ILNested program) {holder : ScopeOccurrence} {id held : ElementId}
    (lies : Laws.State.LiesIn program holder id) (uncalled : holder.calledInstance = none) (holds : holder.element = some held)
    (isScope : ((program.element? id).bind (·.scope?)).isSome = true) : ((program.element? held).bind (·.scope?)).isSome = true := by
  cases lies with
  | root none_ | top none_ => rw [holds] at none_; cases none_
  | inside inside parent =>
    obtain rfl := Option.some.inj (holds.symm.trans inside)
    exact parent_scoped nested isScope parent
  | self same => obtain rfl := Option.some.inj (holds.symm.trans same); exact isScope
  | called called => rw [uncalled] at called; cases called

/-- **Where work of a Scope lies, the owner of that scope occurrence owns no other**: it is a Scope's occurrence, never a Call's. -/
theorem scope_sole {s : State} (kept : EntersOnce program s) (nested : Laws.IL.ILNested program) {holder : ScopeOccurrence}
    (stands : holder ∈ s.scopes) (uncalled : holder.calledInstance = none) {id : ElementId} (placed : Laws.State.PlacedIn program holder id)
    (isScope : ((program.element? id).bind (·.scope?)).isSome = true) {o : OccurrenceId} (owns : holder.occurrence = some o) :
    ∀ other ∈ s.scopes, other.occurrence = some o → other.id = holder.id := by
  refine kept.sole nested stands uncalled owns ?_
  have holds := kept.element holder stands o owns uncalled
  cases placed with
  | lies lies => exact lies_scoped nested lies uncalled holds isScope
  | below parent lies => exact lies_scoped nested lies uncalled holds (parent_scoped nested isScope parent)

end Kernel.Proofs.Concurrency.Sole
