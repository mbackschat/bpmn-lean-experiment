module

public import Survive
public import Inner
public import Batches

/-! # Spike (K5b, third step): the nesting, carried by what a unit leaves

`Nests` places every scope occurrence and all queued work by the IL. Its frame lemmas in `Kernel/Proofs/Former/LevelSites.lean` need premises
the features' law records do not take. Here two kinds of unit carry it from the state they leave, so no record is asked: a removal, and a
token that enters a Sub-Process. A calibration of that way, not the whole of it. -/

@[expose] public section
namespace K5bNested
open Kernel
open Kernel.Laws.State
open Kernel.Step Kernel.Proofs.Concurrency Kernel.Proofs.Concurrency.Equal
open K5bSignalled K5bCancels
open K5bAccuracy (Wired)

local instance : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {v : UnitKey} {s t : State}

/-- What no scope occurrence is entered into keeps the nesting. -/
theorem nestedKey_fewer {program : Program} (nested : NestedKey program s) (keyed : ScopesKeyed t.scopeMap)
    (fewer : ∀ (y : ScopeOccurrenceId) entry, t.scopeMap[y]? = some entry → s.scopeMap[y]? = some entry) : NestedKey program t := by
  have old : ∀ entry ∈ t.scopes, entry ∈ s.scopes := fun entry inside =>
    mem_scopeList.mpr ⟨_, fewer _ _ ((mem_scopeList_keyed keyed).mp inside)⟩
  exact fun child inside holder held linked => nested child (old child inside) holder (old holder held) linked

/-- **A removal keeps the nesting.** -/
theorem cancel_nested (wired : Wired ctx) {id : OccurrenceId} {x : ScopeOccurrenceId} {o : Occurrence} (unseeded : v ≠ .ofRoot .seed)
    (ending : Ending ctx id x o s) (site : Site ctx v (.cancel id) s) (ran : act ctx v (.cancel id) s = .ok t) (formed : WellFormed ctx.program t)
    (nested : NestedKey ctx.program s) : NestedKey ctx.program t :=
  nestedKey_fewer nested formed.distinct.scopesKeyed (K5bBatches.removal_shrunk wired unseeded ending site ran).scopes

/-- **A token that enters a Sub-Process keeps the nesting and the place of all work.** `apart`: no queued throw names the scope occurrence it
enters. -/
theorem nest_nests (wired : Wired ctx) {flow : FlowId} {scope : ScopeOccurrenceId} {source : Option FlowSource} {sub : ElementId} {header : Header}
    {payload : ScopePayload} {start : ElementId} {type_ : String} (plain : K5bInner.PlainScope ctx sub header payload start)
    (typed : ctx.program.sourceType? sub = some type_) (target : ctx.program.target? flow = some sub)
    (unmarked : (ctx.program.element? sub).any (·.jobBefore) = false) (unseeded : v ≠ .ofRoot .seed) (start_ : K5bArrived.ArriveStart ctx v flow scope source s)
    (ran : tokenUnit Registry.hooks ctx v (.flow flow scope source) s = .ok t)
    (canonical : ∀ element ∈ ctx.program.elements, ctx.program.element? element.header.id = some element)
    (apart : ∀ element at_ leave writes rule offers, Signal.occur element at_ leave writes rule offers ∈ allSignals s → at_ ≠ scope.child sub (.fresh v 2))
    (nests : Nests ctx.program s) : Nests ctx.program t := by
  obtain ⟨_, _, tokens, signals, records, _, ⟨entry, named, _, element, uncalled, scopes⟩, _, _, running⟩ :=
    K5bInner.nest_leaves wired plain typed target unmarked unseeded start_ ran
  have rest := start_.site.rest
  have formed := rest.formed
  have untabled := start_.untabled unseeded
  have issued : ¬ ScopeIssued s (scope.child sub (.fresh v 2)) := entered_unissued scope sub (untabled 2)
  obtain ⟨key, placed⟩ := nests
  have batches : ∀ {u : State}, runningOf u = (.ofRoot .seed, 0, [], [], [], [], {}) → u.batchTokens = [] ∧ u.batchSignals = [] :=
    fun same => by simp only [runningOf, Prod.mk.injEq] at same; exact ⟨same.2.2.1, same.2.2.2.1⟩
  obtain ⟨noTokens, noSignals⟩ := batches running
  have holders : ∀ holder ∈ t.scopes, holder = entry ∨ holder ∈ s.scopes := fun holder inside => by
    rw [scopes_eq, scopes] at inside; exact mem_scopeList_insert_sub inside
  have absent : ∀ holder ∈ s.scopes, holder.id ≠ scope.child sub (.fresh v 2) := fun holder inside same =>
    issued (same ▸ formed.issued.scopes holder inside)
  have kept : ∀ {at_ id}, PlacedAt ctx.program s at_ id → at_ ≠ scope.child sub (.fresh v 2) → PlacedAt ctx.program t at_ id :=
    fun before other holder held at_ => (holders holder held).elim (fun same => absurd (at_.symm.trans (same ▸ named)) other) (before holder · at_)
  have here : PlacedAt ctx.program s scope sub := placed.flows flow scope source (mem_allQueuedTokens_of start_.site.queued) sub target
  have stands : ∀ {y}, y ∈ scopeIds s → y ≠ scope.child sub (.fresh v 2) := fun inside same => by
    obtain ⟨holder, held, at_⟩ := List.mem_map.mp inside; exact absent holder held (at_.trans same)
  have up : entry.parent = some scope := by simp [named]
  have below : scope ≠ scope.child sub (.fresh v 2) := fun same => by
    have := congrArg (·.segments.length) same; simp at this
  have inner : ilParent ctx.program start = some sub := by
    obtain ⟨child, inside, rfl⟩ := Kernel.Laws.Scopes.innerStart?_child plain.starts
    rw [ilParent_of_element (canonical child (Kernel.Laws.IL.mem_children inside))]; exact Kernel.Laws.IL.children_parent inside
  refine ⟨fun child inside holder held linked => ?_, ⟨fun holder held root => ?_, fun o inside => ?_, fun flow at_ source inside target found => ?_,
    fun request queued => ?_, fun element at_ leave writes rule offers inside => ?_⟩⟩
  · rcases holders child inside with rfl | childOld <;> rcases holders holder held with rfl | holderOld
    · exact absurd ((Option.some.inj (up.symm.trans linked)).trans named) below
    · exact .intro element (here holder holderOld (Option.some.inj (up.symm.trans linked)).symm)
    · exact absurd (named ▸ parent_mem formed.rooted childOld linked) fun inside => stands inside rfl
    · exact key child childOld holder holderOld linked
  · rcases holders holder held with rfl | old
    · exact absurd (named.symm.trans root) (fun same => stands (List.mem_map.mpr ⟨_, formed.rooted.1 |> fun _ => (List.mem_map.mp formed.rooted.1).choose_spec.1, (List.mem_map.mp formed.rooted.1).choose_spec.2⟩) same.symm)
    · exact placed.root holder old root
  · rw [occurrences_eq, records] at inside
    rcases mem_occurrenceList_insert_sub inside with old | rfl
    rotate_left
    · exact kept here below
    · exact kept (placed.occurrences o old) (stands (formed.owned.occurrenceScopes o old))
  · unfold allQueuedTokens at inside
    rw [noTokens, List.append_nil, tokens] at inside
    have old : Token.flow flow at_ source ∈ allQueuedTokens s := List.mem_append_left _ (mem_values_erase inside)
    exact kept (placed.flows flow at_ source old target found) (stands (busyScope_flow flow at_ source ▸ formed.owned.tokenScopes _ old))
  · have cases_ : Queued s request ∨ request = { element := start, scope := scope.child sub (.fresh v 2) } := by
      rcases queued with inside | inside
      · unfold allSignals at inside
        rw [noSignals, List.append_nil, signals] at inside
        rcases mem_values_insert inside with same | old
        · cases same; exact .inr rfl
        · exact .inl (.inl (List.mem_append_left _ old))
      · unfold allQueuedTokens at inside
        rw [noTokens, List.append_nil, tokens] at inside
        exact .inl (.inr (List.mem_append_left _ (mem_values_erase inside)))
    rcases cases_ with old | rfl
    · have other : request.scope ≠ scope.child sub (.fresh v 2) := fun same => issued (same ▸ formed.claimed.scopesIssued request old)
      refine ⟨kept (placed.queued request old).1 other, fun reserved member at_ => ?_⟩
      rw [occurrences_eq, records] at member
      rcases mem_occurrenceList_insert_sub member with before | rfl
      rotate_left
      · have := (formed.claimed.named request old).2 _ (List.mem_append_left _ (Option.mem_toList.mpr at_))
        have tabled := this.1.1.2.2.2 v 0 rfl
        rw [untabled 0] at tabled; cases tabled
      · exact kept ((placed.queued request old).2 reserved before at_) other
    · refine ⟨fun holder held at_ => ?_, fun _ _ none_ => by cases none_⟩
      rcases holders holder held with rfl | old
      · exact .lies (.inside element inner)
      · exact absurd at_ (absent holder old)
  · unfold allSignals at inside
    rw [noSignals, List.append_nil, signals] at inside
    rcases mem_values_insert inside with same | old
    · cases same
    · have before := List.mem_append_left s.batchSignals old
      exact kept (placed.occurs element at_ leave writes rule offers before) (apart _ _ _ _ _ _ before)

end K5bNested
