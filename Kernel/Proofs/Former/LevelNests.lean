module

public import Kernel.Proofs.Former.LevelLane

/-! # Proofs: the former lanes, the scope tree follows the IL nesting

What the level lane is for: with the placement lane it gives `Laws.State.Nests`, that every scope occurrence below another
and all work lie where `Laws.State.PlacedIn` puts their element, in the holder's interior or one level below
(`LevelLane.nests`). The placement lane says the process and the level lane the level; what neither says is that a called
root runs a process its Call binds (`CalledBinds`). Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Proofs.Former

open Kernel
open Kernel.Laws.State (WellFormed scopeIds ilParent Queued)
open Kernel.Laws.IL (processAt definitionAt)

variable {program : Program} {s : State}

/-- A called root runs a process its Call binds: `Laws.IL.BindsProcess` of its element and the definition its instance
entry records, spelled out. -/
def CalledBinds (program : Program) (s : State) : Prop :=
  ∀ root ∈ s.scopes, root.calledInstance.isSome = true → ∃ (call : ElementId) (element : Element) (header : Header)
    (payload : ActivityPayload) (work : CallWork) (bound : CalledProcess) (data : InstanceData),
    (root.element = some call ∧ program.element? call = some element ∧ element.activity? = some (header, payload) ∧
      payload.work.call? = some work) ∧
    bound ∈ program.calledProcessFor program.options.calledElementResolution (program.caller element.header) work ∧
    s.slots.instances[root.id]? = some data ∧ data.definition = some bound.definition

/-- An element or boundary lies in the process of the element whose interior it lies in. -/
theorem ilParent_process (refs : Laws.IL.ReferencesPlaced program) {id sub : ElementId}
    (parent : ilParent program id = some sub) : definitionAt program id = definitionAt program sub := by
  have up : ∀ {element : Element}, element ∈ program.elements → element.header.parent = some sub →
      definitionAt program element.header.id = definitionAt program sub :=
    fun member named => refs.children sub _ (Laws.IL.children_mem member named)
  unfold ilParent at parent
  split at parent
  · rename_i element found
    exact Laws.IL.element?_header found ▸ up (Laws.IL.element?_mem found) parent
  · obtain ⟨⟨host, boundary⟩, found, named⟩ := Option.bind_eq_some_iff.mp parent
    exact (refs.boundaries id host boundary found).trans (up (Laws.IL.boundary?_declared found).1 named)

/-- An element of the holder's process and level lies in the holder. -/
theorem OfLevel.liesIn (formed : WellFormed program s) (placed : PlacedLane program s) (binds : CalledBinds program s)
    {holder : ScopeOccurrence} (member : holder ∈ s.scopes) {id : ElementId} (process : PlacedIn program s id holder.id)
    (on : OfLevel program holder id) : Laws.State.LiesIn program holder id := by
  unfold OfLevel scopeLevel at on
  cases called : holder.calledInstance with
  | some name =>
    obtain ⟨call, element, header, ⟨payload, work, bound, ⟨data, ⟨named, found, typed, works⟩, among, ⟨entered, defined⟩⟩⟩⟩ :=
      binds holder member (by rw [called]; rfl)
    have runs := process data (by rw [instanceRoot_called formed member called]; exact entered)
    exact .called (by rw [called]; rfl) named found typed works among (by rw [← Laws.IL.definitionAt_processAt, runs, defined])
  | none =>
    rw [called] at on
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false] at on
    cases element : holder.element with
    | some x => exact .inside element (on.trans element)
    | none =>
      have rooted := (formed.rooted.2.1 holder member).mp ((placed.rootBare holder member).mp element)
      obtain ⟨data, found⟩ := placed.placed.rooted
      have runs := process data (by rw [rooted, instanceRoot_root formed]; exact found)
      rw [(placed.rootDefinition _ data found).mp rfl, Laws.IL.definitionAt_processAt] at runs
      exact .root element (on.trans element) (Option.map_eq_none_iff.mp runs)

/-- **An element of the holder's process near its level is placed in the holder**: one below is `PlacedIn.below`. -/
theorem NearLevel.placedIn (refs : Laws.IL.ReferencesPlaced program) (formed : WellFormed program s)
    (placed : PlacedLane program s) (binds : CalledBinds program s) {holder : ScopeOccurrence} (member : holder ∈ s.scopes)
    {id : ElementId} (process : PlacedIn program s id holder.id) (near : NearLevel program holder id) :
    Laws.State.PlacedIn program holder id := by
  rcases near with on | ⟨sub, parent, on⟩
  · exact .lies (on.liesIn formed placed binds member process)
  · exact .below parent (on.liesIn formed placed binds member (process.alike (ilParent_process refs parent).symm))

/-- **Work the two lanes place is placed in its holder**, an instance's in the scope occurrence of its own element. -/
theorem At.placedIn (refs : Laws.IL.ReferencesPlaced program) (formed : WellFormed program s) (placed : PlacedLane program s)
    (binds : CalledBinds program s) {holder : ScopeOccurrence} (member : holder ∈ s.scopes) {continuation : Continuation}
    {id : ElementId} (process : PlacedIn program s id holder.id) (at_ : At program continuation holder id) :
    Laws.State.PlacedIn program holder id := by
  rcases at_ with ⟨-, near⟩ | ⟨-, -, ⟨own, uncalled⟩, -⟩
  · exact near.placedIn refs formed placed binds member process
  · exact .lies (.self own uncalled)

/-- **The scope tree and the work in it follow the IL nesting.** -/
theorem LevelLane.nests (refs : Laws.IL.ReferencesPlaced program) (formed : WellFormed program s)
    (placed : PlacedLane program s) (lane : LevelLane program s) (binds : CalledBinds program s) :
    Laws.State.Nests program s := by
  have present : ∀ {holder : ScopeOccurrence} {scope}, holder ∈ s.scopes → holder.id = scope → scope ∈ scopeIds s :=
    fun inside named => List.mem_map.mpr ⟨_, inside, named⟩
  refine ⟨fun child inside holder held linked => ?_, ⟨fun holder held named => ?_, fun o inside holder held named => ?_,
    fun flow scope source queued target ends holder held named => ?_, fun request queued => ⟨fun holder held named => ?_,
      fun reserved inside names holder held named => ?_⟩, fun element scope leave writes rule offers queued holder held named => ?_⟩⟩
  · obtain ⟨element, own, at_⟩ := lane.split child inside holder held linked
    refine .intro own ?_
    cases owned : child.occurrence with
    | none =>
      rw [owned] at at_
      exact .lies (.self at_.1 at_.2)
    | some owner =>
      rw [owned] at at_
      obtain ⟨_, -, -, lies⟩ := at_
      exact lies.placedIn refs formed placed binds held (placed.scopes child inside element holder.id own linked (present held rfl))
  · exact (placed.rootBare holder held).mpr ((formed.rooted.2.1 holder held).mpr named)
  · exact (lane.lies o inside holder held named).placedIn refs formed placed binds held
      (named ▸ placed.placed.occurrences o inside)
  · exact (lane.tokens flow scope source queued target ends holder held named).placedIn refs formed placed binds held
      (named ▸ placed.tokens flow scope source target queued ends)
  · exact ((lane.begins request queued).element holder held named).placedIn refs formed placed binds held
      (named ▸ (placed.begins request queued (present held named)).element)
  · refine ((lane.begins request queued).reserved reserved.id names holder held named).placedIn refs formed placed binds held ?_
      |> fun lies => formed.owned.occurrenceElements reserved inside ▸ lies
    exact named ▸ (formed.owned.occurrenceElements reserved inside).symm ▸
      (placed.begins request queued (present held named)).reserved reserved inside names
  · exact (lane.occurs element scope leave writes rule offers queued holder held named).placedIn refs formed placed binds held
      (named ▸ (placed.occurs element scope leave (.inl ⟨writes, rule, offers, queued⟩)).1 (present held named))

/-! ## What the lane refuses -/

/-- No element lies in its own interior, at two levels. -/
def LevelsApart (program : Program) : Prop :=
  ∀ id sub, ilParent program id = some sub → sub ≠ id ∧ ilParent program sub ≠ some id

/-- **Work beside an element is not near its interior**: neither the element itself nor a neighbour, such as the target
of its flow or its boundary, lies in a scope occurrence of it that calls no instance, other than an instance's own. -/
theorem beside_refused (apart : LevelsApart program) {holder : ScopeOccurrence} {id other : ElementId} (own : OfOwn holder id)
    (level : ilParent program other = ilParent program id) : ¬ NearLevel program holder other := by
  have interior : scopeLevel holder = some id := by unfold scopeLevel; rw [own.2]; exact own.1
  rintro (on | ⟨sub, parent, on⟩)
  · exact (apart id id (level.symm.trans (on.trans interior))).1 rfl
  · exact (apart id sub (level.symm.trans parent)).2 (on.trans interior)

/-- **A begin in `G`'s inner scope occurrence that names an occurrence of `G`**, which `Laws.Flow.BeginAnchored` admits, is
refused where that scope occurrence stands, whatever it begins. -/
theorem inner_begin_refused (apart : LevelsApart program) {request : BeginRequest} (flows : request.continuation = .flow)
    {holder : ScopeOccurrence} (inside : holder ∈ s.scopes) (named : holder.id = request.scope) {id : OccurrenceId}
    (own : OfOwn holder id.element) (names : request.reserved = some id) : ¬ BeginLies program s request := fun lies => by
  rcases lies.reserved id names holder inside named with ⟨-, near⟩ | ⟨body, -⟩
  · exact beside_refused apart own rfl near
  · rw [flows] at body; simp at body

end Kernel.Proofs.Former
