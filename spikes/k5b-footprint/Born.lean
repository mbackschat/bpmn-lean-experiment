module

public import Kernel.Proofs.Concurrency.Paired
public import Kernel.Proofs.Concurrency.Bridge
public import Kernel.Proofs.Concurrency.Removal
public import Kernel.Laws.State.BusyIndex
public import Kernel.Laws.AdmissionRegistry
public import Bound
public import Solo

/-! # Spike (K5b, checkpoint point 2): one birth of the lineage, carried to the separation the exchange asks

The completion of a fired boundary's occurrence is a unit of the `due` schedule that queues a token on each of the boundary's flows. `pass_birth`
is its birth: the tokens take the lineage of the completion, each extended by its own branch of the boundary's split. `pass_holds` carries the
invariant over that run. `waiting_apart` then gives of any two tokens that wait together what the exchange asks of them, from the invariant and
admission: their accounts are concurrent, each effect stays within its account, and whatever one removes within its account's regions reaches no
place of the other (`ExposedApart`), so the effects lie apart (`Apart'`). -/

@[expose] public section
namespace K5bBorn
open Kernel
open Kernel.Laws.State (WellFormed)
open Kernel.Laws.Flow (WorkUnit Account Shared Walked Targets Entering SplitClosing Forks Leaving Concurrent)
open Kernel.Step Kernel.Proofs.Concurrency
open Kernel.Proofs.Concurrency.Ghost Kernel.Proofs.Concurrency.Paired
open Kernel.Proofs.Concurrency.Bridge (Effect Place ExposedApart Apart')
open Kernel.Proofs.Concurrency.Removal (RunRemoves)
open Kernel.Feature.Flow (queued leaveSource)
open K5bAccuracy (Wired)
open K5bSignalled (act)
open K5bPasses (Passer PassStart passes)
open K5bGeneral (Kind Whole)

local instance : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t : State} {v : UnitKey}

/-- That the walk of `unit` has reached what the queued item does next, outside every called instance the unit started itself. A form not listed
is reached by none, so no lineage is claimed of it. -/
def Reached (program : Program) (s : State) (unit : WorkUnit) : Item → Prop
  | .token key => ∃ flow scope source, s.queuedTokens[key]? = some (.flow flow scope source) ∧ ∀ target, Targets program flow target → Shared program unit (.enters target)
  | .signal key =>
      (∃ id flows writes rule owner boundary, s.queuedSignals[key]? = some (.complete id (.flows flows) writes rule) ∧ program.boundary? id.element = some (owner, boundary) ∧
        boundary.outgoing = flows ∧ Shared program unit (.fires boundary)) ∨
      (∃ item fired owner boundary, s.queuedSignals[key]? = some (.fire item fired) ∧ program.boundary? item.occurrence.element = some (owner, boundary) ∧ Shared program unit (.fires boundary)) ∨
      ∃ (id : OccurrenceId) (owner : Element) (boundary : Boundary), s.queuedSignals[key]? = some (.cancel id) ∧ program.boundary? boundary.id = some (owner, boundary) ∧ owner.header.id = id.element ∧
        boundary.interrupting = true ∧ Shared program unit (.fires boundary)
  | .idle scope => ∃ entry id element, s.scopeMap[scope]? = some entry ∧ entry.element = some id ∧ program.element? id = some element ∧ Shared program unit (.completes element)
  | .parked _ => False

/-- An account covers an item as the account of a unit that has reached it. -/
def Cover (program : Program) (s : State) (account : Account) (x : Item) : Prop := ∃ unit : WorkUnit, account = unit.account program ∧ Reached program s unit x

/-- What admission's laws give of a boundary's flows (`Kernel.Admission.Flow.listReference`, whose body no module but its own laws may read). -/
structure Leaves (program : Program) : Prop where
  once : ∀ id owner boundary, program.boundary? id = some (owner, boundary) → boundary.outgoing.Nodup
  sources : ∀ id owner boundary, program.boundary? id = some (owner, boundary) → ∀ flow ∈ boundary.outgoing, program.source? flow = some id
  /-- What a flow's look-up finds is that flow, by definition. -/
  named : ∀ id flow, program.flow? id = some flow → flow.id = id

theorem boundary_resolved {program : Program} (leaves : Leaves program) {source : ElementId} (alien : program.element? source = none) :
    ∀ id, Leaving program source id → ∃ flow ∈ program.flows, flow.id = id ∧ flow.source = source := by
  rintro id (⟨_, declared, _⟩ | ⟨_, owner, boundary, found, inside⟩)
  · rw [alien] at declared; cases declared
  · have named := leaves.sources _ _ _ found id inside
    rw [Laws.IL.source?_flow?] at named
    obtain ⟨flow, declared, same⟩ := Option.map_eq_some_iff.mp named
    exact ⟨flow, Laws.IL.flow?_mem declared, leaves.named _ _ declared, same⟩

/-- The join that closes the block a split begins, if one does. -/
theorem closing_exists (program : Program) (source : ElementId) : ∃ closing, SplitClosing program source closing := by
  by_cases some_ : ∃ join regions, Laws.Flow.SplitCloses program source join regions
  · obtain ⟨join, closes⟩ := some_; exact ⟨some join, closes⟩
  · exact ⟨none, fun join regions closes => some_ ⟨join, regions, closes⟩⟩

/-- The branch a waiting token of the split runs. -/
noncomputable def branchOf {program : Program} (fan : FanOut program) (v : UnitKey) (t : State) : Item → List (Branch program)
  | .token key => match t.queuedTokens[key]? with
    | some (.flow flow _ _) => open Classical in if tagged : fan.tags (.flow flow) then [⟨fan, v, .flow flow, tagged⟩] else []
    | _ => []
  | _ => []

theorem branchOf_fan {program : Program} {fan : FanOut program} {x : Item} {a : Branch program} (inside : a ∈ branchOf fan v t x) : a.fan = fan := by
  unfold branchOf at inside
  split at inside
  · split at inside
    · split at inside
      · cases List.mem_singleton.mp inside; rfl
      · cases inside
    · cases inside
  · cases inside

/-- **The birth of the tokens a completion queues**: they take its whole lineage, each with its own branch of the split. -/
noncomputable def passBirth {program : Program} (fan : FanOut program) (v : UnitKey) (t : State) (count : Nat) : Birth program Item where
  born y := ∃ i, i < count ∧ y = .token (v.tokenUnit i)
  keep _ l := l.length
  ext := branchOf fan v t
  rerooted _ := False
  roots _ _ := False

/-- What a removal's reach is read off: the scope tree follows the nesting, and each waiting token leads to work that lies where it waits. -/
structure Seats (program : Program) (s : State) : Prop where
  nested : Laws.State.NestedKey program s
  tokens : ∀ (key : UnitKey) flow scope source, s.queuedTokens[key]? = some (.flow flow scope source) → ∀ target, program.target? flow = some target → Laws.State.PlacedAt program s scope target

theorem Seats.of_nests {program : Program} (nests : Laws.State.Nests program s) : Seats program s :=
  ⟨nests.1, fun key flow scope source there => nests.2.flows flow scope source (List.mem_append_left _ (Laws.State.mem_values.mpr ⟨key, there⟩))⟩

section Pass

variable {o : Occurrence} {flows : List FlowId} {type_ : String}

/-- What the run leaves waiting: what waited, less the completion, and a token on each flow. -/
theorem pass_waits (wired : Wired ctx) (whole : Whole ctx s) (known : (Kind.pass o flows type_).Known ctx v s) (ran : act ctx v (passes o flows) s = .ok t) :
    (∀ (key : UnitKey) token, t.queuedTokens[key]? = some token → (∃ i flow, (queued ctx false flows)[i]? = some flow ∧ key = v.tokenUnit i ∧ token = .flow flow o.scope (leaveSource (K5bPasses.entered o))) ∨
      s.queuedTokens[key]? = some token ∧ ∀ i, key ≠ v.tokenUnit i) ∧
    (∀ (key : UnitKey) signal, t.queuedSignals[key]? = some signal → s.queuedSignals[key]? = some signal ∧ key ≠ v) ∧ t.queuedSignals[v]? = none ∧
    ∀ i flow, (queued ctx false flows)[i]? = some flow → ∃ token, t.queuedTokens[v.tokenUnit i]? = some token := by
  have shape := K5bSolo.pass_shape wired known.unseeded known.passer known.start ran
  obtain ⟨tokens, signals, -⟩ := shape
  have fresh : ∀ i, s.queuedTokens[v.tokenUnit i]? = none := fun i => by
    cases found : s.queuedTokens[v.tokenUnit i]? with
    | none => rfl
    | some _ =>
      have hung := whole.mixed.rooted.tokens _ (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl))
      exact ((hung v _ rfl).elim (fun ran => by rw [known.start.site.unrun] at ran; cases ran) known.unseeded).elim
  have either : ∀ (key : UnitKey) token, t.queuedTokens[key]? = some token → (∃ i flow, (queued ctx false flows)[i]? = some flow ∧ key = v.tokenUnit i ∧ token = .flow flow o.scope (leaveSource (K5bPasses.entered o))) ∨
      s.queuedTokens[key]? = some token ∧ ∀ i, key ≠ v.tokenUnit i := fun key token found => by
    rw [tokens] at found
    rcases K5bSolo.inserted_tokens _ found with old | ⟨i, inside, same⟩
    · exact .inr ⟨old, fun i same => by rw [same, fresh i] at old; cases old⟩
    · have at_i := List.mem_zipIdx_iff_getElem?.mp inside
      rw [List.getElem?_map] at at_i
      obtain ⟨flow, taken_, made⟩ := Option.map_eq_some_iff.mp at_i
      exact .inl ⟨i, flow, taken_, same, made.symm⟩
  refine ⟨either, fun key signal found => ?_, by rw [signals]; simp, fun i flow at_i => ?_⟩
  · rw [signals, Std.ExtTreeMap.getElem?_erase] at found
    split at found
    · cases found
    · rename_i other; exact ⟨found, fun eq => other (by simp [eq])⟩
  · have listed : ∀ (l : List (Token × Nat)) {m : TreeMap UnitKey Token compare}, ((∃ token, (token, i) ∈ l) ∨ ∃ token, m[v.tokenUnit i]? = some token) →
        ∃ token, (l.foldl (fun queued (token, index) => queued.insert (v.tokenUnit index) token) m)[v.tokenUnit i]? = some token := by
      intro l
      induction l with
      | nil => exact fun held => held.resolve_left fun ⟨_, no⟩ => nomatch no
      | cons first rest ih =>
        intro m held
        obtain ⟨first, index⟩ := first
        refine ih ?_
        have put : index = i → ∃ token, (m.insert (v.tokenUnit index) first)[v.tokenUnit i]? = some token := fun same => ⟨first, by rw [same, Std.ExtTreeMap.getElem?_insert_self]⟩
        rcases held with ⟨token, inside⟩ | ⟨token, found⟩
        · rcases List.mem_cons.mp inside with same | later
          · cases same; exact .inr (put rfl)
          · exact .inl ⟨token, later⟩
        · by_cases same : index = i
          · exact .inr (put same)
          · exact .inr ⟨token, by rw [Std.ExtTreeMap.getElem?_insert, ite_eq_right (fun eq => same (Laws.State.UnitKey.tokenUnit_inj.mp (Std.LawfulEqCmp.eq_of_compare eq)).2)]; exact found⟩
    rw [tokens]
    exact listed _ (.inl ⟨_, List.mem_zipIdx_iff_getElem?.mpr (by rw [List.getElem?_map, at_i]; rfl)⟩)

/-- A scope occurrence idle after it was idle before: the completion adds work, and the reservation it completes counted for none. -/
theorem pass_idles (wired : Wired ctx) (whole : Whole ctx s) (wholeT : Whole ctx t) (known : (Kind.pass o flows type_).Known ctx v s) (ran : act ctx v (passes o flows) s = .ok t) {x : ScopeOccurrenceId}
    (idle : Live t (.idle x)) : Live s (.idle x) := by
  obtain ⟨items, slots, scopes, -⟩ := K5bPasses.pass_leaves wired known.unseeded known.passer known.start ran
  obtain ⟨tokens, -, records⟩ := K5bSolo.pass_shape wired known.unseeded known.passer known.start ran
  obtain ⟨entry, inside, named⟩ := idle
  have same : t.scopes = s.scopes := Laws.State.scopes_congr scopes
  rw [Laws.Step.idleChecks_eq] at inside
  obtain ⟨member, holds⟩ := List.mem_filter.mp inside
  refine ⟨entry, ?_, named⟩
  rw [Laws.Step.idleChecks_eq]
  refine List.mem_filter.mpr ⟨same ▸ member, ?_⟩
  have gone : ∀ y, t.idle y = true → s.idle y = true := fun y free => by
    rw [Laws.State.idle_busyScopes wholeT.mixed.placed.1.busy, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem] at free
    rw [Laws.State.idle_busyScopes whole.mixed.placed.1.busy, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem]
    refine fun busy => free ?_
    have rested := known.start.site.rest.running
    simp only [Equal.runningOf, Prod.mk.injEq] at rested
    have noTokens : s.batchTokens = [] := rested.2.2.1
    rw [Laws.State.busyScopes_eq] at busy ⊢
    simp only [List.mem_append] at busy ⊢
    rcases busy with (((busy | busy) | busy) | busy) | busy
    · refine .inl (.inl (.inl (.inl ?_)))
      obtain ⟨token, member, rfl⟩ := List.mem_map.mp busy
      refine List.mem_map.mpr ⟨token, ?_, rfl⟩
      unfold Laws.State.allQueuedTokens at member ⊢
      rw [noTokens, List.append_nil] at member
      obtain ⟨key, found⟩ := Laws.State.mem_values.mp member
      refine List.mem_append_left _ (Laws.State.mem_values.mpr ⟨key, ?_⟩)
      rw [tokens]
      refine ((Equal.inserted_getElem? (fun x : Token × Nat => v.tokenUnit x.2) (·.1) _ (m := s.queuedTokens) (m' := s.queuedTokens)).2 fun x _ same => ?_).trans found
      have hung := whole.mixed.rooted.tokens key (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl))
      exact (hung v _ same.symm).elim (fun ran => by rw [known.start.site.unrun] at ran; cases ran) known.unseeded
    · exact .inl (.inl (.inl (.inr (items ▸ busy))))
    · refine .inl (.inl (.inr ?_))
      obtain ⟨other, member, rfl⟩ := List.mem_map.mp busy
      obtain ⟨member, begun⟩ := List.mem_filter.mp member
      refine List.mem_map.mpr ⟨other, List.mem_filter.mpr ⟨?_, begun⟩, rfl⟩
      obtain ⟨id, found⟩ := Laws.State.mem_occurrenceList.mp member
      refine Laws.State.mem_occurrenceList.mpr ⟨id, ?_⟩
      have apart : ¬ compare o.id id = .eq := fun eq => by
        cases Std.LawfulEqCmp.eq_of_compare eq
        rw [known.start.record] at found; cases found
        rw [known.passer.reserved] at begun; cases begun
      rw [records, Std.ExtTreeMap.getElem?_erase, ite_eq_right apart, Std.ExtTreeMap.getElem?_insert, ite_eq_right apart]; exact found
    · exact .inl (.inr (same ▸ busy))
    · exact .inr (slots ▸ busy)
  simp only [Bool.and_eq_true] at holds ⊢
  exact ⟨⟨holds.1.1, gone _ holds.1.2⟩, holds.2⟩

/-- **The run of the completion is that birth.** Asked of the program: `leaves` (admission's reference check). `keeps` is what `queued` is by
definition, its body being private to the feature. `onward`: the boundary leads somewhere. -/
theorem pass_birth (wired : Wired ctx) (whole : Whole ctx s) (wholeT : Whole ctx t) (known : (Kind.pass o flows type_).Known ctx v s) (ran : act ctx v (passes o flows) s = .ok t)
    {owner : Element} {boundary : Boundary} (found : ctx.program.boundary? o.element = some (owner, boundary)) (leads : boundary.outgoing = flows)
    (leaves : Leaves ctx.program) (keeps : (queued ctx false flows).Perm flows) (fan : FanOut ctx.program)
    (split : ∃ closing alien closes resolved, fan = splitFan ctx.program o.element closing (.inl alien) closes resolved) (g : Lineage ctx.program) :
    (passBirth fan v t (queued ctx false flows).length).Valid (Active s) (Active t) (Cover ctx.program s) (Cover ctx.program t) g (.signal v) := by
  obtain ⟨waits, older, gone, stand⟩ := pass_waits wired whole known ran
  obtain ⟨closing, alien, closes, resolved, rfl⟩ := split
  have scopes := (K5bPasses.pass_leaves wired known.unseeded known.passer known.start ran).2.2.1
  have tagged : ∀ {i flow}, (queued ctx false flows)[i]? = some flow → splitTags ctx.program o.element (.flow flow) := fun at_i =>
    .inr ⟨alien, owner, boundary, found, leads ▸ Laws.Flow.mem_queued.mp (List.mem_of_getElem? at_i)⟩
  -- A born token, read off the state it waits in.
  have born : ∀ {y : Item}, (∃ i, i < (queued ctx false flows).length ∧ y = .token (v.tokenUnit i)) → ∃ i flow, y = .token (v.tokenUnit i) ∧ (queued ctx false flows)[i]? = some flow ∧
      t.queuedTokens[v.tokenUnit i]? = some (.flow flow o.scope (leaveSource (K5bPasses.entered o))) := fun ⟨i, short, same⟩ => by
    have at_i := List.getElem?_eq_getElem short
    obtain ⟨token, there⟩ := stand i _ at_i
    rcases waits _ _ there with ⟨j, flow, at_j, keyed, rfl⟩ | ⟨_, no⟩
    · cases (Laws.State.UnitKey.tokenUnit_inj.mp keyed).2
      exact ⟨i, flow, same, at_j, there⟩
    · exact (no i rfl).elim
  have shared : ∀ {unit : WorkUnit}, Reached ctx.program s unit (.signal v) → Shared ctx.program unit (.fires boundary) := by
    intro unit reached
    have queued_ := known.start.site.queued
    have keyed : o.id.element = o.element := whole.mixed.placed.1.owned.occurrenceElements _ (Laws.State.mem_occurrenceList.mpr ⟨_, known.start.record⟩)
    rcases reached with ⟨id, _, _, _, owner', boundary', at_, named, _, walked⟩ | ⟨_, _, _, _, at_, _⟩ | ⟨_, _, _, at_, _⟩
    · rw [queued_] at at_; cases at_
      rw [keyed, found] at named; cases named; exact walked
    · rw [queued_] at at_; cases at_
    · rw [queued_] at at_; cases at_
  refine ⟨⟨⟨_, known.start.site.queued⟩, fun ⟨_, still⟩ => by rw [gone] at still; cases still⟩, fun y live ⟨_, other⟩ => ?_, fun y lu live _ is_ _ a _ b covered => ?_,
    Birth.provenance_whole _ fun _ _ _ => Nat.le_refl _, fun y z lu _ _ _ _ first second apart _ => ?_, fun _ _ no => no.elim, fun _ _ _ _ no => no.elim⟩
  · -- What survives waited before, and is covered as before.
    cases y with
    | parked => exact live.elim
    | signal key =>
      obtain ⟨signal, there⟩ := live
      obtain ⟨before, _⟩ := older _ _ there
      refine ⟨⟨signal, before⟩, fun A ⟨unit, same, reached⟩ => ⟨unit, same, ?_⟩⟩
      simp only [Reached] at reached ⊢
      rw [there]; rw [before] at reached; exact reached
    | token key =>
      obtain ⟨token, there⟩ := live
      rcases waits _ _ there with ⟨i, flow, at_i, rfl, _⟩ | ⟨before, _⟩
      · exact (other ⟨i, (List.getElem?_eq_some_iff.mp at_i).1, rfl⟩).elim
      · refine ⟨⟨token, before⟩, fun A ⟨unit, same, reached⟩ => ⟨unit, same, ?_⟩⟩
        simp only [Reached] at reached ⊢
        rw [there]; rw [before] at reached; exact reached
    | idle x =>
      refine ⟨pass_idles wired whole wholeT known ran live, fun A ⟨unit, same, reached⟩ => ⟨unit, same, ?_⟩⟩
      simp only [Reached] at reached ⊢
      rw [scopes]; exact reached
  · -- A token is reached by whatever reached the completion.
    obtain ⟨unit, same, reached⟩ := covered
    obtain ⟨i, flow, rfl, at_i, there⟩ := born is_
    refine ⟨unit, same, flow, _, _, there, fun target lands => ?_⟩
    exact .fires (shared reached) (leads ▸ Laws.Flow.mem_queued.mp (List.mem_of_getElem? at_i)) lands
  · -- Two tokens part at their branches of the split.
    obtain ⟨i, flow, rfl, at_i, there⟩ := born first
    obtain ⟨j, flow', rfl, at_j, there'⟩ := born second
    have flows_ : flow ≠ flow' := fun same => by
      subst same
      have once : (queued ctx false flows).Nodup := keeps.nodup_iff.mpr (leads ▸ leaves.once _ _ _ found)
      exact apart (by rw [(List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp at_i).1 once).mp (at_i.trans at_j.symm)])
    refine ⟨⟨splitFan ctx.program o.element closing (.inl alien) closes resolved, v, .flow flow, tagged at_i⟩, ⟨splitFan ctx.program o.element closing (.inl alien) closes resolved, v, .flow flow', tagged at_j⟩, ⟨⟨rfl, rfl, fun same => flows_ (Tag.flow.inj same)⟩, lu, ⟨[], ?_⟩, [], ?_⟩, ?_, ?_⟩
    · simp only [passBirth, branchOf, there, List.take_length]
      exact congrArg (lu ++ ·) (dite_eq_left (tagged at_i))
    · simp only [passBirth, branchOf, there', List.take_length]
      exact congrArg (lu ++ ·) (dite_eq_left (tagged at_j))
    · exact ⟨_, rfl, flow, _, _, there, fun target lands => .start ⟨target, lands, rfl⟩⟩
    · exact ⟨_, rfl, flow', _, _, there', fun target lands => .start ⟨target, lands, rfl⟩⟩

/-- **It carries the invariant.** -/
theorem pass_holds (wired : Wired ctx) (whole : Whole ctx s) (wholeT : Whole ctx t) (known : (Kind.pass o flows type_).Known ctx v s) (ran : act ctx v (passes o flows) s = .ok t)
    {owner : Element} {boundary : Boundary} (found : ctx.program.boundary? o.element = some (owner, boundary)) (leads : boundary.outgoing = flows)
    (leaves : Leaves ctx.program) (keeps : (queued ctx false flows).Perm flows) {g : Lineage ctx.program} (holds : Holds ctx.program (Active s) (Cover ctx.program s) g) :
    ∃ g', Holds ctx.program (Active t) (Cover ctx.program t) g' := by
  obtain ⟨closing, closes⟩ := closing_exists ctx.program o.element
  exact ⟨_, (pass_birth wired whole wholeT known ran found leads leaves keeps _ ⟨closing, known.passer.alien, closes, boundary_resolved leaves known.passer.alien, rfl⟩ g).carries holds⟩

end Pass

/-- **It keeps the seats**: the flow ends on the level the boundary's reservation lies on. `holders`: a scope occurrence is of an element. -/
theorem pass_seats (admitted : AdmissionRegistry.admit ctx.program = none) (wired : Wired ctx) (whole : Whole ctx s) {o : Occurrence} {flows : List FlowId} {type_ : String}
    (known : (Kind.pass o flows type_).Known ctx v s) (ran : act ctx v (passes o flows) s = .ok t) {owner : Element} {boundary : Boundary} (found : ctx.program.boundary? o.element = some (owner, boundary))
    (leads : boundary.outgoing = flows) (leaves : Leaves ctx.program) (holders : ∀ entry ∈ s.scopes, ∀ id, entry.element = some id → (ctx.program.element? id).isSome = true) (nests : Laws.State.Nests ctx.program s) : Seats ctx.program t := by
  obtain ⟨-, -, scopes, -⟩ := K5bPasses.pass_leaves wired known.unseeded known.passer known.start ran
  have same : t.scopes = s.scopes := Laws.State.scopes_congr scopes
  have old := Seats.of_nests nests
  refine ⟨fun child inside holder held => nests.1 child (same ▸ inside) holder (same ▸ held), fun key flow scope source there target lands holder inside named => ?_⟩
  rw [same] at inside
  rcases (pass_waits wired whole known ran).1 _ _ there with ⟨i, flow', at_i, -, made⟩ | ⟨before, -⟩
  · cases made
    have alien := known.passer.alien
    have references := Laws.AdmissionRegistry.references_of_admit admitted
    obtain ⟨declared, member, leaving, rfl⟩ := Laws.IL.source?_target? (leaves.sources _ _ _ found _ (leads ▸ Laws.Flow.mem_queued.mp (List.mem_of_getElem? at_i))) lands
    obtain ⟨element, there_⟩ := Option.isSome_iff_exists.mp (Laws.Admission.Flow.references_resolve references declared member)
    have level : Laws.State.ilParent ctx.program declared.target = Laws.State.ilParent ctx.program o.element := by
      rw [Laws.State.ilParent_of_element there_, Laws.Admission.Flow.flowParents_of_references references member (source := owner) (.inr ⟨leaving ▸ alien, boundary, leaving ▸ found⟩) there_]
      simp only [Laws.State.ilParent, alien, found, Option.bind_some]
    have process : Laws.IL.processAt ctx.program declared.target = Laws.IL.processAt ctx.program o.element := leaving ▸ Laws.Admission.Flow.flows_of_references references member
    have moves : ∀ id, id = o.element → Laws.State.LiesIn ctx.program holder id → Laws.State.LiesIn ctx.program holder declared.target := fun id at_ lies => by
      subst at_
      cases lies with
      | root none_ parent none' => exact .root none_ (level.trans parent) (process.trans none')
      | top _ top =>
        obtain ⟨element, inside, keyed⟩ := top
        have := (Laws.AdmissionRegistry.canonical_of_admit admitted).element _ (Laws.IL.mem_children inside)
        rw [keyed, alien] at this; cases this
      | inside held parent => exact .inside held (level.trans parent)
      | self held _ => have := holders holder inside _ held; rw [alien] at this; cases this
      | called is_ held at_ activity work bound definition => exact .called is_ held at_ activity work bound (process ▸ definition)
    cases nests.2.occurrences o (Laws.State.mem_occurrenceList.mpr ⟨_, known.start.record⟩) holder inside named with
    | lies lies => exact .lies (moves _ rfl lies)
    | below parent lies => exact .below (level.trans parent) lies
  · exact old.tokens key flow scope source before target lands holder inside named

/-- Where only one item waits, the invariant holds of the empty lineage. -/
theorem lone_holds (program : Program) (state : State) (x : Item) (lone : ∀ y, Active state y → y = x) : Holds program (Active state) (Cover program state) (fun _ l => l = []) :=
  ⟨fun _ _ => ⟨[], rfl⟩, fun y z live live' apart => (apart ((lone y live).trans (lone z live').symm)).elim⟩

/-! ## From two lineages to the separation -/

/-- What a waiting token's unit does where it begins its target: it works there alone, and does no more than any account says that enters the target. -/
def Begins (ctx : Ctx) (s : State) (key : UnitKey) (e : Effect) : Prop :=
  ∃ flow scope source target, s.queuedTokens[key]? = some (.flow flow scope source) ∧ Targets ctx.program flow target ∧ (∀ place, e.places place → place = ⟨scope, target.header.id⟩) ∧
    ∀ unit : WorkUnit, Shared ctx.program unit (.enters target) → Kernel.Proofs.Concurrency.Bridge.Sound ctx.program (RunRemoves ctx.program s) (unit.account ctx.program) e

/-- A token that begins a User Task does so. -/
theorem enter_begins {flow : FlowId} {scope : ScopeOccurrenceId} {source : Option FlowSource} {task : ElementId} {header : Header} {payload : ActivityPayload} {work : UserWork} {type_ : String}
    (known : (Kind.enter flow scope source task header payload work type_).Known ctx v s) : Begins ctx s v ((Kind.enter flow scope source task header payload work type_).effect ctx s) := by
  refine ⟨flow, scope, source, .activity header payload, known.start.site.queued, ⟨task, known.target, known.plain.declared⟩, fun place at_ => ?_, fun unit reached => ⟨fun _ held => ?_, fun _ no => no.elim, fun thing at_ => ?_, fun _ no => no.elim, fun _ no => no.elim, fun _ no => no.elim⟩⟩
  · rw [show place = ⟨scope, task⟩ from at_, Laws.IL.element?_header known.plain.declared]
  · exact K5bBegins.begins_charged reached held
  · cases (show thing = _ from at_); exact ⟨_, rfl, _, reached⟩

/-- **Whatever another unit removes within a region its account names reaches a token's work only where the token's account exposes it.** -/
theorem token_exposed {program : Program} (il : Laws.IL.ILNested program) (seats : Seats program s) (formed : WellFormed program s) {ctx : Ctx} (same : ctx.program = program) {key : UnitKey} {e e' : Effect} {own other : Account} (begins : Begins ctx s key e') (covered : Cover program s other (.token key)) :
    ExposedApart program (RunRemoves program s) own other e e' := by
  subst same
  obtain ⟨flow, scope, source, target, there, ⟨id, lands, declared⟩, works, -⟩ := begins
  have keyed := Laws.IL.element?_header declared
  refine K5bGeneral.exposedApart_of il seats.nested formed.distinct (fun place at_ => ?_) fun place at_ => ?_
  · cases works place at_
    obtain ⟨holder, at_⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp (Equal.queued_stands formed there))
    have inside : holder ∈ s.scopes := Laws.State.mem_scopeList.mpr ⟨_, at_⟩
    have named : holder.id = scope := formed.distinct.scopesKeyed _ _ at_
    refine ⟨by rw [keyed, declared]; rfl, holder, inside, named, ?_⟩
    rw [keyed]; exact seats.tokens key flow scope source there id lands holder inside named
  · cases works place at_
    obtain ⟨unit, rfl, flow', _, _, there', reached⟩ := covered
    rw [there] at there'; cases there'
    exact .inl ⟨target, rfl, .inl (reached target ⟨id, lands, declared⟩)⟩

/-- **Two tokens that wait together lie apart as the exchange asks**, where their lineages part at branches their fan-out does not order. -/
theorem waiting_apart (admitted : AdmissionRegistry.admit ctx.program = none) (scheduled : ctx.program.options.branchSchedule = .orderInvariant)
    (formed : WellFormed ctx.program s) (seats : Seats ctx.program s) {g : Lineage ctx.program} {a b : UnitKey} {e e' : Effect} (one : Begins ctx s a e) (two : Begins ctx s b e')
    (parting : Parting ctx.program (Cover ctx.program s) g (.token a) (.token b)) (unordered : ¬ parting.a.Ordered parting.b) :
    ExposedApart ctx.program (RunRemoves ctx.program s) (parting.a.against parting.b) (parting.b.against parting.a) e e' ∧
      ExposedApart ctx.program (RunRemoves ctx.program s) (parting.b.against parting.a) (parting.a.against parting.b) e' e ∧ Apart' e e' := by
  have il := Laws.AdmissionRegistry.ilNested_of_admit admitted fun _ typed => Laws.Step.activity?_scope? typed
  have apart := Laws.AdmissionRegistry.apart_of_admit admitted (Laws.AdmissionRegistry.grounded_of_admit admitted fun _ _ _ _ typed => Laws.Step.scope?_header typed) scheduled
  have ahead : ExposedApart ctx.program (RunRemoves ctx.program s) (parting.a.against parting.b) (parting.b.against parting.a) e e' := token_exposed il seats formed rfl two parting.coverRight
  have back : ExposedApart ctx.program (RunRemoves ctx.program s) (parting.b.against parting.a) (parting.a.against parting.b) e' e := token_exposed il seats formed rfl one parting.coverLeft
  have sound : ∀ {key x A}, Begins ctx s key x → Cover ctx.program s A (.token key) → Kernel.Proofs.Concurrency.Bridge.Sound ctx.program (RunRemoves ctx.program s) A x := by
    intro key x A ⟨_, _, _, target, there, lands, _, does⟩ ⟨unit, same, _, _, _, there', reached⟩
    rw [there] at there'; cases there'
    exact same ▸ does unit (reached target lands)
  refine ⟨ahead, back, ?_⟩
  rcases parting.paired unordered with pair | pair
  · exact Bridge.apart'_of_concurrent apart pair (sound one parting.coverLeft) (sound two parting.coverRight) ahead back
  · exact (Bridge.apart'_of_concurrent apart pair (sound two parting.coverRight) (sound one parting.coverLeft) back ahead).symm

/-- **The birth carried through to the separation.** In an admitted program, where the completion of a fired boundary ran and left two tokens of its
own, each beginning a User Task, the two lie apart as the exchange asks: whatever either removes within the regions its branch of the split names reaches
nothing of the other, and their effects race and interfere in nothing. The lineage before the completion is any the invariant holds of. -/
theorem split_apart (wired : Wired ctx) (admitted : AdmissionRegistry.admit ctx.program = none) (asked : K5bDue.Asked ctx.program) (whole : Whole ctx s) (nests : Laws.State.Nests ctx.program s)
    {o : Occurrence} {flows : List FlowId} {type_ : String} (known : (Kind.pass o flows type_).Known ctx v s) (ran : act ctx v (passes o flows) s = .ok t)
    {owner : Element} {boundary : Boundary} (found : ctx.program.boundary? o.element = some (owner, boundary)) (leads : boundary.outgoing = flows)
    (leaves : Leaves ctx.program) (keeps : (queued ctx false flows).Perm flows) (holders : ∀ entry ∈ s.scopes, ∀ id, entry.element = some id → (ctx.program.element? id).isSome = true)
    {i j : Nat} (short : i < flows.length) (short' : j < flows.length) (other : i ≠ j) {e e' : Effect} (one : Begins ctx t (v.tokenUnit i) e) (two : Begins ctx t (v.tokenUnit j) e') :
    ∃ left right, (Concurrent ctx.program .split left right ∨ Concurrent ctx.program .split right left) ∧ Cover ctx.program t left (.token (v.tokenUnit i)) ∧ Cover ctx.program t right (.token (v.tokenUnit j)) ∧
      ExposedApart ctx.program (RunRemoves ctx.program t) left right e e' ∧ ExposedApart ctx.program (RunRemoves ctx.program t) right left e' e ∧ Apart' e e' := by
  have wholeT : Whole ctx t := whole.next wired asked known ran
  obtain ⟨closing, closes⟩ := closing_exists ctx.program o.element
  have resolved := boundary_resolved leaves known.passer.alien
  have valid := pass_birth wired whole wholeT known ran found leads leaves keeps _ ⟨closing, known.passer.alien, closes, resolved, rfl⟩ (fun x l => x = .signal v ∧ l = [])
  have live : ∀ {k e}, Begins ctx t k e → Active t (.token k) := fun ⟨_, _, _, _, there, _⟩ => ⟨_, there⟩
  have few : ∀ {i}, i < flows.length → i < (queued ctx false flows).length := fun short => keeps.length_eq ▸ short
  obtain ⟨a, b, parts, left, right⟩ := valid.siblings _ _ _ (live one) (live two) (fun no => no) (fun no => no) ⟨i, few short, rfl⟩ ⟨j, few short', rfl⟩
    (fun same => other (Laws.State.UnitKey.tokenUnit_inj.mp (Item.token.inj same)).2) ⟨rfl, rfl⟩
  have inside : a ∈ branchOf (splitFan ctx.program o.element closing (.inl known.passer.alien) closes resolved) v t (.token (v.tokenUnit i)) := by
    obtain ⟨common, ⟨rest, same⟩, _⟩ := parts.splits
    have : a ∈ common ++ a :: rest := by simp
    rw [← same] at this
    simpa [passBirth] using this
  have fans := branchOf_fan inside
  have unordered : ¬ a.Ordered b := fun ordered => by
    unfold Branch.Ordered at ordered
    rw [fans] at ordered
    exact ordered.elim id id
  let parting : Parting ctx.program (Cover ctx.program t)
      ((passBirth (splitFan ctx.program o.element closing (.inl known.passer.alien) closes resolved) v t (queued ctx false flows).length).lineage (fun x l => x = .signal v ∧ l = []) (.signal v)) (.token (v.tokenUnit i)) (.token (v.tokenUnit j)) :=
    ⟨_, _, a, b, .inr (.inl ⟨fun no => no, ⟨i, few short, rfl⟩, [], ⟨rfl, rfl⟩, rfl⟩), .inr (.inl ⟨fun no => no, ⟨j, few short', rfl⟩, [], ⟨rfl, rfl⟩, rfl⟩), parts, left, right⟩
  have formed := wholeT.mixed.placed.1
  have seats := pass_seats admitted wired whole known ran found leads leaves holders nests
  obtain ⟨ahead, back, apart⟩ := waiting_apart admitted asked.ordered formed seats one two parting unordered
  have concurrent : Concurrent ctx.program .split (a.against b) (b.against a) ∨ Concurrent ctx.program .split (b.against a) (a.against b) := by
    have := parting.paired unordered
    unfold Parting.Paired at this
    have which : a.fan.mechanism = .split := by rw [fans]; rfl
    exact which ▸ this
  exact ⟨_, _, concurrent, left, right, ahead, back, apart⟩

end K5bBorn
