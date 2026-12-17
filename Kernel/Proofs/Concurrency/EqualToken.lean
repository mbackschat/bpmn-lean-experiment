module

public import Kernel.Proofs.Concurrency.EqualEffect
public import Kernel.Proofs.Concurrency.Removal

/-! # Spike: two token units whose effects the law keeps apart commute

What one unit owes, once (`Owed`), and the pair, once for every two units (`owed_commute`): no premise names an element
kind, a hook or the other unit. -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal

open Kernel Kernel.Step Kernel.Laws.State Kernel.Laws.Step

/-- What holds wherever a unit of `effect` may run in place of at `s`: the state rests, and each scope occurrence the effect
removes the work of holds what it held. -/
def Keeping (program : Program) (s : State) (effect : Bridge.Effect) (t : State) : Prop :=
  Resting program t ∧ ∀ base, Reaches program s effect base → SameInside base s t

/-- **What one token's unit owes at a state**: it is local at a footprint its effect tells of, and wherever it runs it leaves
what holds between units; where it runs `beside` a removal, its effect says where its work lies, and it leaves alone what
every scope occurrence none of that work lies in holds. -/
structure Owed (ctx : Ctx) (unit : UnitKey) (token : Token) (s : State) (effect : Bridge.Effect) (beside : Prop) : Prop where
  told : ∃ F, LocalAt (Keeping ctx.program s effect) (lift (tokenUnit Registry.hooks ctx unit token)) F s ∧ Told ctx.program unit s effect F ∧
    (beside → Beside ctx.program unit s effect F)
  settles : ∀ {s t}, Settled ctx.program s → firstBreadth s.queuedSignals = none → s.queuedTokens[unit]? = some token →
    tokenUnit Registry.hooks ctx unit token s = .ok t → Settled ctx.program t
  confined : beside → ∀ {t}, tokenUnit Registry.hooks ctx unit token s = .ok t → ∀ base, base ∈ s.scopeMap →
    (∀ place, effect.places place → ¬ Above place.scope base) → SameInside base s t

/-- A unit leaves the token of another queued, unless it removes the place that token lies at. -/
theorem told_queued {program : Program} {unit other : UnitKey} (unrelated : Unrelated unit other) {s t : State} {effect beyond : Bridge.Effect}
    {F G : Footprint} {f : State → Except Failure (State × Unit)} {Holds : State → Prop} (localF : LocalAt Holds f F s) (holds : Holds s)
    (told : Told program unit s effect F) (beside : (∃ base, Reaches program s effect base) → Beside program other s beyond G)
    (withdraws : ∀ removed place, ¬ (effect.removes removed ∧ beyond.places place ∧ removed place))
    (ran : f s = .ok (t, ())) : t.queuedTokens[other]? = s.queuedTokens[other]? := by
  obtain ⟨_, _, kept⟩ := localF s holds (fun c _ => .refl c s) t () ran
  exact ((kept (.token other)).2 fun writes => by
    cases told.writes _ writes with
    | own owns => exact Cell.noConfusion (owns_apart unrelated owns .taken)
    | removed reaches _ _ clears =>
      cases clears with
      | token within found =>
        have lies := beside ⟨_, reaches⟩
        obtain ⟨place, places, same⟩ := lies.seat _ found
        exact beside_clear lies withdraws reaches places (same ▸ above_of within)).1.symm ▸ rfl

/-- **Two queued tokens' units commute where their effects are apart** (`Bridge.Apart'`), whatever the two begin: run in
either order they end in one state, and each stays enabled after the other where the other leaves no signal queued. At most
one of them removes (`one`). -/
theorem owed_commute {ctx : Ctx} {s t t' : State} (at_ : Settled ctx.program s) (quiet : firstBreadth s.queuedSignals = none) {p q : UnitKey}
    {i j : Nat} (distinct : p.tokenUnit i ≠ q.tokenUnit j) {a b : Token} (queued : s.queuedTokens[p.tokenUnit i]? = some a)
    (queued' : s.queuedTokens[q.tokenUnit j]? = some b) {own other : Bridge.Effect} {beside beside' : Prop} (owed : Owed ctx (p.tokenUnit i) a s own beside)
    (owed' : Owed ctx (q.tokenUnit j) b s other beside') (faces : (∃ base, Reaches ctx.program s other base) → beside)
    (faces' : (∃ base, Reaches ctx.program s own base) → beside')
    (one : ∀ base base', Reaches ctx.program s own base → ¬ Reaches ctx.program s other base') (apart : Bridge.Apart' own other)
    (ran : tokenUnit Registry.hooks ctx (p.tokenUnit i) a s = .ok t) (ran' : tokenUnit Registry.hooks ctx (q.tokenUnit j) b s = .ok t')
    (still : firstBreadth t.queuedSignals = none) (still' : firstBreadth t'.queuedSignals = none) :
    (t.queuedTokens[q.tokenUnit j]? = some b ∧ t'.queuedTokens[p.tokenUnit i]? = some a) ∧
      ∃ x, tokenUnit Registry.hooks ctx (q.tokenUnit j) b t = .ok x ∧ tokenUnit Registry.hooks ctx (p.tokenUnit i) a t' = .ok x := by
  obtain ⟨⟨F, localF, told, lies⟩, settles, confined⟩ := owed
  obtain ⟨⟨G, localG, told', lies'⟩, settles', confined'⟩ := owed'
  have ids := ran_fresh ran
  have ids' := ran_fresh ran'
  have unrelated := queued_unrelated at_.formed distinct queued queued' ids ids'
  have back : Unrelated (q.tokenUnit j) (p.tokenUnit i) := queued_unrelated at_.formed (Ne.symm distinct) queued' queued ids' ids
  have issuing : s.issuing = .ofRoot .seed := congrArg Prod.fst at_.running
  have besideU := fun reaches => lies (faces reaches)
  have besideV := fun reaches => lies' (faces' reaches)
  have out := fun removed place => (apart.withdraws removed place).1
  have out' := fun removed place => (apart.withdraws removed place).2
  have stands : ∀ {effect : Bridge.Effect} {base}, Reaches ctx.program s effect base → base ∈ s.scopeMap := fun reaches => by
    obtain ⟨_, _, found, _⟩ := reaches
    exact Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl)
  have here : ∀ effect, Keeping ctx.program s effect s := fun _ => ⟨at_.toResting, fun base _ => .refl base s⟩
  obtain ⟨apart, apart'⟩ := told_apart at_.formed issuing unrelated ids ids' apart told told' besideU besideV one
  have atT := settles at_ quiet queued ran
  have atU := settles' at_ quiet queued' ran'
  have queuedT := (told_queued unrelated localF (here _) told besideV out (lift_ok.mpr ran)).trans queued'
  have queuedU := (told_queued back localG (here _) told' besideU out' (lift_ok.mpr ran')).trans queued
  obtain ⟨x, first, second⟩ := units_commute_beside localF localG (here _) (here _)
    ⟨atT.toResting, fun base reaches => confined (faces ⟨_, reaches⟩) ran base (stands reaches) fun _ places =>
      beside_clear (besideU ⟨_, reaches⟩) out' reaches places⟩
    ⟨atU.toResting, fun base reaches => confined' (faces' ⟨_, reaches⟩) ran' base (stands reaches) fun _ places =>
      beside_clear (besideV ⟨_, reaches⟩) out reaches places⟩
    at_.toRested atT.toRested atU.toRested (fun x _ ran => (settles' atT still queuedT (lift_ok.mp ran)).toRested)
    (fun x _ ran => (settles atU still' queuedU (lift_ok.mp ran)).toRested) (lift_ok (a := ()).mpr ran) (lift_ok (a := ()).mpr ran') apart apart'
  exact ⟨⟨queuedT, queuedU⟩, x, lift_ok.mp first, lift_ok.mp second⟩

/-- **A concurrent pair of an `Apart` program commutes**, whichever mechanism queues it and whatever its two units are: each
owes its own soundness against its own account (`Bridge.Sound`) and its own footprint (`Owed`). What a removal of the one
reaches of the other is the pair's only other premise, and it holds of itself where neither removes. -/
theorem concurrent_commute {ctx : Ctx} (law : Laws.Flow.Apart ctx.program) {mechanism : QueuingMechanism} {left right : Laws.Flow.Account}
    (concurrent : Laws.Flow.Concurrent ctx.program mechanism left right) {bounded : Laws.Flow.Region → (Bridge.Place → Prop) → Prop}
    {s t t' : State} (at_ : Settled ctx.program s) (quiet : firstBreadth s.queuedSignals = none) {p q : UnitKey}
    {i j : Nat} (distinct : p.tokenUnit i ≠ q.tokenUnit j) {a b : Token} (queued : s.queuedTokens[p.tokenUnit i]? = some a)
    (queued' : s.queuedTokens[q.tokenUnit j]? = some b) {own other : Bridge.Effect} {beside beside' : Prop} (owed : Owed ctx (p.tokenUnit i) a s own beside)
    (owed' : Owed ctx (q.tokenUnit j) b s other beside') (faces : (∃ base, Reaches ctx.program s other base) → beside)
    (faces' : (∃ base, Reaches ctx.program s own base) → beside')
    (one : ∀ base base', Reaches ctx.program s own base → ¬ Reaches ctx.program s other base') (sound : Bridge.Sound ctx.program bounded left own)
    (sound' : Bridge.Sound ctx.program bounded right other) (exposed : Bridge.ExposedApart ctx.program bounded left right own other)
    (exposed' : Bridge.ExposedApart ctx.program bounded right left other own)
    (ran : tokenUnit Registry.hooks ctx (p.tokenUnit i) a s = .ok t) (ran' : tokenUnit Registry.hooks ctx (q.tokenUnit j) b s = .ok t')
    (still : firstBreadth t.queuedSignals = none) (still' : firstBreadth t'.queuedSignals = none) :
    (t.queuedTokens[q.tokenUnit j]? = some b ∧ t'.queuedTokens[p.tokenUnit i]? = some a) ∧
      ∃ x, tokenUnit Registry.hooks ctx (q.tokenUnit j) b t = .ok x ∧ tokenUnit Registry.hooks ctx (p.tokenUnit i) a t' = .ok x :=
  owed_commute at_ quiet distinct queued queued' owed owed' faces faces' one (Bridge.apart'_of_concurrent law concurrent sound sound' exposed exposed')
    ran ran' still still'

/-! ## What a removal reaches of another unit -/

/-- What a unit's account exposes: each place of its work is an element's the account exposes, which lies in its scope
occurrence as the IL nests it. -/
def Exposes (program : Program) (s : State) (account : Laws.Flow.Account) (effect : Bridge.Effect) : Prop :=
  ∀ place, effect.places place → account.exposed place.element ∧ (program.element? place.element).isSome = true ∧
    ∃ holder ∈ s.scopes, holder.id = place.scope ∧ PlacedIn program holder place.element

/-- **Whatever removes, and whatever it reaches**: a removal within a region its account withdraws reaches a unit only at an
element that unit's account exposes and the region removes. One fact of each unit, never one of the two. -/
theorem exposed_apart {program : Program} (il : Laws.IL.ILNested program) {s : State} (nested : NestedKey program s) (formed : WellFormed program s)
    {own other : Laws.Flow.Account} {effect effect' : Bridge.Effect} (exposes : Exposes program s other effect') :
    Bridge.ExposedApart program (Removal.RunRemoves program s) own other effect effect' :=
  fun _ _ place _ _ bounded places reached =>
    let ⟨exposed, known, _, held, at_, placed⟩ := exposes place places
    ⟨place.element, exposed, Removal.removes_of_run il nested formed.distinct bounded held at_ placed known reached⟩

end Kernel.Proofs.Concurrency.Equal
