module

public import Kernel.Proofs.Concurrency.EqualFanned
public import Kernel.Proofs.Concurrency.EqualThrown
import all Kernel.State
import all Kernel.Step.Order

/-! # Spike: the birth at a Signal throw

In every state the signals of a broadcast are the branches of the throw's fan-out: each firing the resumption of its receiver, numbered by its
place, the completion behind them the continuation. -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal

open Kernel Kernel.Step Kernel.Laws.State Kernel.Laws.Step Kernel.Feature.Propagation Kernel.Proofs.Concurrency.Ghost Kernel.Proofs.Concurrency.Paired
open Kernel.Laws.Flow (Visit)

variable {ctx : Ctx} {g : Lineage ctx.program} {G G' : Groups} {cover : State → Laws.Flow.Account → Item → Prop} {fans : Fans ctx.program} {d' : Option UnitKey}
  {u : UnitKey} {f : FlowId} {σ : ScopeOccurrenceId} {d : ElementId} {header : Header} {payload : EventPayload} {record : SignalThrow} {out : FlowId} {s t : State}

/-- The branch a broadcast's signal at a place takes: its receiver's resumption, and behind them the completion's continuation. -/
def thrownTag (visits : List Visit) (i : Nat) : Tag :=
  match visits[i]? with
  | some visit => .resumed visit i
  | none => .continuation

/-- What the throw's unit queues. -/
def Thrown (u : UnitKey) (out : FlowId) (σ : ScopeOccurrenceId) (visits : List Visit) (t : State) (y : Item) : Prop :=
  (visits ≠ [] ∧ ∃ i signal, i ≤ visits.length ∧ y = .signal (u.signalUnit i) ∧ t.queuedSignals[u.signalUnit i]? = some signal) ∨
    (visits = [] ∧ y = .token (u.tokenUnit 0) ∧ t.queuedTokens[u.tokenUnit 0]? = some (.flow out σ))

open Classical in
/-- The place of a broadcast's signal; the token a throw heard by none goes on with has the continuation's. -/
noncomputable def placeOf (u : UnitKey) (visits : List Visit) : Item → Nat
  | .signal key => if named : ∃ i, key = u.signalUnit i then named.choose else visits.length
  | _ => visits.length

theorem signalUnit_inj {i j : Nat} (same : u.signalUnit i = u.signalUnit j) : i = j := by
  have := congrArg UnitKey.path same
  simpa [UnitKey.signalUnit, UnitKey.push] using this

theorem placeOf_signal (u : UnitKey) (visits : List Visit) (i : Nat) : placeOf u visits (.signal (u.signalUnit i)) = i := by
  have named : ∃ j, u.signalUnit i = u.signalUnit j := ⟨i, rfl⟩
  simp only [placeOf, dif_pos named]
  exact (signalUnit_inj named.choose_spec).symm

theorem thrown_place {visits : List Visit} {y : Item} (new : Thrown u out σ visits t y) : placeOf u visits y ≤ visits.length := by
  rcases new with ⟨_, i, _, below, rfl, _⟩ | ⟨_, rfl, _⟩
  · rw [placeOf_signal]; exact below
  · exact Nat.le_refl _

theorem thrown_unique {visits : List Visit} {x y : Item} (new : Thrown u out σ visits t x) (new' : Thrown u out σ visits t y) (same : placeOf u visits x = placeOf u visits y) : x = y := by
  rcases new with ⟨some_, i, _, _, rfl, _⟩ | ⟨none_, rfl, _⟩ <;> rcases new' with ⟨some', j, _, _, rfl, _⟩ | ⟨none', rfl, _⟩
  · rw [placeOf_signal, placeOf_signal] at same; rw [same]
  · exact absurd none' some_
  · exact absurd none_ some'
  · rfl

theorem tag_unique {visits : List Visit} {i j : Nat} (below : i ≤ visits.length) (below' : j ≤ visits.length) (same : thrownTag visits i = thrownTag visits j) : i = j := by
  unfold thrownTag at same
  split at same <;> split at same
  · exact (Tag.resumed.inj same).2
  · cases same
  · cases same
  · next none_ _ none' => rw [List.getElem?_eq_none_iff] at none_ none'; omega

/-- **What the throw's unit leaves live, as its branches have it.** -/
theorem throw_thrown (unmarked : Unmarked ctx.program) (unoffered : Unoffered Registry.hooks ctx) (absorbs : Absorbs ctx u)
    (plain : PlainThrow ctx f d header payload record out) {type_ : String} (typed : ctx.program.sourceType? d = some type_)
    (at_ : Settled ctx.program s) (queued : s.queuedTokens[u]? = some (.flow f σ)) (ran : tokenUnit Registry.hooks ctx u (.flow f σ) s = .ok t)
    (visitOf : OpenItem → Visit) : ∃ heard : Heard, ¬ Active t (.token u) ∧ ∀ y, Active t y → Active s y ∨ Thrown u out σ (heard.receivers.map visitOf) t y := by
  obtain ⟨heard, spent, lives⟩ := throw_lives unmarked unoffered absorbs plain typed at_ queued ran
  refine ⟨heard, spent, fun y active => ?_⟩
  rcases lives y active with was | ⟨many, i, signal, rfl, inside, found⟩ | ⟨none_, rfl, found⟩
  · exact .inl was
  · refine .inr (.inl ⟨fun none_ => ?_, i, signal, ?_, rfl, found⟩)
    · rw [List.map_eq_nil_iff.mp none_] at many; cases many
    · obtain ⟨below, _⟩ := List.getElem?_eq_some_iff.mp inside
      simp only [thrownSignals, List.length_append, List.length_map, List.length_singleton] at below
      simp only [List.length_map]; omega
  · exact .inr (.inr ⟨by rw [List.isEmpty_iff.mp none_]; rfl, rfl, found⟩)

/-- What the accounts and the groups say of a broadcast: what its branches cover, and that a group the thrower ran in, still to end, keeps the
thrower and lets no receiver inside it remove it. -/
structure Broadcast (G G' : Groups) (cover : State → Laws.Flow.Account → Item → Prop) (s t : State) (u : UnitKey) (New : Item → Prop) (fan : FanOut ctx.program) (tag : Item → Tag) : Prop where
  tags : ∀ y, New y → fan.tags (tag y)
  continues : fan.tags .continuation
  opens : ∀ z, G'.Held t z → ¬ G.Held s z → Active t z
  gone : ¬ G'.owed t (.token u)
  stays : ∀ y, Active s y → G'.Held t y → ¬ Ends y ∨ (∃ key, y = .signal key) → Active t y
  kept : ∀ y account, G.Held s y → G'.Held t y → G.Covers cover s account y → G'.Covers cover t account y
  clear : ∀ x y, G.Held s x → G.Held s y → G'.Held t x → G'.Held t y → G'.Clear t x y → G.Clear s x y
  ended : ∀ y, New y → ¬ Ends y
  arms : ∀ x y, New x → New y → x ≠ y → cover t (fan.arm (tag x) (tag y)) x
  lies : ∀ x account, New x → cover s account (.token u) → cover t account x
  remains : ∀ z, G.owed s z → G'.Held t z → G.within s z (.token u) → ∀ x, New x → tag x = .continuation → G'.within t z x
  spares : ∀ x z, New x → G.owed s z → G'.Held t z → G.within s z (.token u) → ¬ G'.within t z x →
    (¬ fan.ordered .continuation (tag x) ∧ ¬ fan.ordered (tag x) .continuation) ∧ G'.Covers cover t (fan.arm .continuation (tag x)) z ∧ cover t (fan.arm (tag x) .continuation) x

open Classical in
/-- **The birth at a Signal throw**, in every state and whatever its Signal reaches. -/
theorem throw_turn (unmarked : Unmarked ctx.program) (unoffered : Unoffered Registry.hooks ctx) (absorbs : Absorbs ctx u)
    (plain : PlainThrow ctx f d header payload record out) {type_ : String} (typed : ctx.program.sourceType? d = some type_)
    (at_ : Settled ctx.program s) (queued : s.queuedTokens[u]? = some (.flow f σ)) (ran : tokenUnit Registry.hooks ctx u (.flow f σ) s = .ok t)
    (visitOf : OpenItem → Visit) (fan : FanOut ctx.program) (grouped : Grouped G s) :
    ∃ heard : Heard, let visits := heard.receivers.map visitOf; ∀ said : Broadcast (ctx := ctx) G G' cover s t u (Thrown u out σ visits t) fan (fun y => thrownTag visits (placeOf u visits y)),
      (∀ y new, fans.ext d' (.token u) s t y = [⟨fan, u, _, said.tags y new⟩]) → fans.own d' (.token u) s t [⟨fan, u, .continuation, said.continues⟩] →
      Turn G G' cover fans d' (.token u) s t (.token u) g := by
  obtain ⟨heard, spent, lives⟩ := throw_thrown unmarked unoffered absorbs plain typed at_ queued ran visitOf
  refine ⟨heard, ?_⟩
  intro visits said ext own
  replace lives : ∀ y, Active t y → Active s y ∨ Thrown u out σ visits t y := lives
  clear_value visits
  let own' : Branch ctx.program := ⟨fan, u, .continuation, said.continues⟩
  let tag := fun y => thrownTag visits (placeOf u visits y)
  let branch : Item → Branch ctx.program := fun y => if new : Thrown u out σ visits t y then ⟨fan, u, tag y, said.tags y new⟩ else own'
  have branched : ∀ {y} (new : Thrown u out σ visits t y), branch y = ⟨fan, u, tag y, said.tags y new⟩ := fun new => dif_pos new
  have live : ∀ {y}, Thrown u out σ visits t y → Active t y := by
    rintro y (⟨_, i, signal, _, rfl, found⟩ | ⟨_, rfl, found⟩)
    · exact ⟨signal, found⟩
    · exact ⟨_, found⟩
  refine Fanned.turn (New := Thrown u out σ visits t) (branch := branch) grouped {
    consumed := ⟨⟨_, queued⟩, fun held => held.elim spent said.gone⟩
    lives := fun y held => Classical.byCases .inl fun new => .inr ((lives y (said.opens y held new)).resolve_left fun was => new (.inl was))
    stays := said.stays
    kept := said.kept
    clear := said.clear
    mates := fun _ z _ _ ⟨_, _, _, ⟨_, same, _⟩, _⟩ => by cases same
    born := fun y new => ⟨.inl (live new), .inl ⟨live new, said.ended y new, by rw [branched new]; exact ext y new⟩⟩
    siblings := fun x y new new' apart => ?_
    arms := fun x y new new' apart => by rw [branched new, branched new']; exact .inl ⟨live new, said.arms x y new new' apart.1⟩
    lies := fun x account new covered => .inl ⟨live new, said.lies x account new covered⟩
    leaves := fun x z new owed held inside outside => ?_ }
  · rw [branched new, branched new']
    refine ⟨⟨rfl, rfl, fun same => apart.1 (thrown_unique new new' (tag_unique (thrown_place new) (thrown_place new') same))⟩, fun _ => ⟨live new, live new', ?_⟩⟩
    rcases new with ⟨some_, i, _, _, rfl, _⟩ | ⟨none_, rfl, _⟩ <;> rcases new' with ⟨some', j, _, _, rfl, _⟩ | ⟨none', rfl, _⟩
    · exact ⟨u, ⟨_, rfl, batchOf_signalUnit u i⟩, ⟨_, rfl, batchOf_signalUnit u j⟩⟩
    · exact absurd none' some_
    · exact absurd none_ some'
    · exact absurd rfl apart.1
  · obtain ⟨unordered, covers⟩ := said.spares x z new owed held inside outside
    rw [branched new]
    exact ⟨own', ⟨own, ⟨rfl, rfl, fun same => outside (said.remains z owed held inside x new same.symm)⟩, fun ordered => ordered.elim unordered.1 unordered.2⟩, covers.1, .inl ⟨live new, covers.2⟩⟩

end Kernel.Proofs.Concurrency.Equal
