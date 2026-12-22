module

public import Kernel.Proofs.Concurrency.EqualEffect
public import Kernel.Proofs.Concurrency.Removal
import all Kernel.Step

/-! # Spike: two units whose effects the law keeps apart commute

What one unit owes, once (`Owed`), and the pair, once for every two units (`owed_commute`), each a queued signal, a queued
token or an idle check: no premise names an element kind, a hook or the other unit. -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal

open Kernel Kernel.Step Kernel.Laws.State Kernel.Laws.Step

/-- What holds wherever a unit of `effect` may run in place of at `s`: the state rests, and each scope occurrence the effect
removes the work of holds what it held. -/
def Keeping (program : Program) (s : State) (effect : Bridge.Effect) (t : State) : Prop :=
  Resting program t ∧ ∀ base, Reaches program s effect base → SameInside base s t

/-! ## A unit of the closure, whichever queue it stands in -/

/-- The unit the closure relation runs for `work`, its reach reports emptied (`Concurrency.fire`). -/
def unitRun (hooks : Hooks) (ctx : Ctx) (work : Enabled) (s : State) : Outcome :=
  (runEnabled hooks ctx work s).map fun ran => { ran.2 with reporting := [] }

theorem unitRun_token {hooks : Hooks} {ctx : Ctx} {unit : UnitKey} {token : Token} :
    unitRun hooks ctx (.token unit token) = tokenUnit hooks ctx unit token := by
  funext s
  unfold unitRun runEnabled tokenUnit
  cases moved : moveToken hooks ctx unit token (s.takeToken unit) <;> simp only [moved, bind, Except.bind, pure, Except.pure, Except.map]

/-- The key `work` runs under. -/
def Keyed : Enabled → UnitKey → Prop
  | .signal unit _ _, key => unit = key
  | .token unit _, key => unit = key
  | .idle scope, key => UnitKey.idleUnit? scope.id = some key

/-- The cell `work` stands in. -/
def seatOf : Enabled → Cell
  | .signal unit _ _ => .signal unit
  | .token unit _ => .token unit
  | .idle scope => .scope scope.id

/-- `work` stands in `s`: queued under its key, or the scope occurrence an idle check names. -/
def Stands : Enabled → State → Prop
  | .signal unit next _, s => s.queuedSignals[unit]? = some next
  | .token unit token, s => s.queuedTokens[unit]? = some token
  | .idle scope, s => s.scopeMap[scope.id]? = some scope

/-- A key says which queue its work stands in. -/
def Shaped (work : Enabled) : Prop := ∀ key, Keyed work key →
  ((∀ unit token, work ≠ .token unit token) → ∀ parent index, key ≠ UnitKey.tokenUnit parent index) ∧
    ((∀ unit next batch, work ≠ .signal unit next batch) → ∀ parent index, key ≠ UnitKey.signalUnit parent index)

theorem shaped_token (parent : UnitKey) (index : Nat) (token : Token) : Shaped (.token (parent.tokenUnit index) token) := by
  rintro _ rfl
  exact ⟨fun none_ => absurd rfl (none_ _ _), fun _ _ _ same => UnitKey.signalUnit_ne_tokenUnit _ _ _ _ same.symm⟩

theorem shaped_signal (parent : UnitKey) (index : Nat) (next : Signal) (batch : UnitKey) : Shaped (.signal (parent.signalUnit index) next batch) := by
  rintro _ rfl
  exact ⟨fun _ _ _ => UnitKey.signalUnit_ne_tokenUnit _ _ _ _, fun none_ => absurd rfl (none_ _ _ _)⟩

theorem Stands.kept {work : Enabled} {s t : State} (stands : Stands work s) (same : (seatOf work).Agree s t) : Stands work t := by
  cases work <;> exact Eq.trans same stands

/-- Neither of two units that stand in one state, neither run, queued the other. -/
theorem stands_unrelated {program : Program} {s : State} (formed : WellFormed program s) {a b : Enabled} {u v : UnitKey} (distinct : u ≠ v)
    (keyed : Keyed a u) (keyed' : Keyed b v) (stands : Stands a s) (stands' : Stands b s) (shaped : Shaped a) (shaped' : Shaped b)
    (fresh : s.transitions.contains u = false ∧ u ≠ .ofRoot .seed) (fresh' : s.transitions.contains v = false ∧ v ≠ .ofRoot .seed) :
    Unrelated u v := by
  have one : ∀ {a : Enabled} {u v : UnitKey}, Keyed a u → Stands a s → Shaped a → (s.transitions.contains v = false ∧ v ≠ .ofRoot .seed) →
      ∀ index, u ≠ v.tokenUnit index ∧ u ≠ v.signalUnit index := by
    intro a u v keyed stands shaped fresh index
    have absent := formed.queues.absent fresh.1 fresh.2
    have inside : ∀ {ν : Type} {m : TreeMap UnitKey ν compare} {k : UnitKey} {x : ν}, m[k]? = some x → k ∈ m := fun found =>
      Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl)
    obtain ⟨untoken, unsignal⟩ := shaped u keyed
    cases a with
    | signal unit next batch =>
      cases keyed
      exact ⟨untoken (fun _ _ h => nomatch h) _ _, fun same => absent.2.1 index (same ▸ inside stands)⟩
    | token unit token =>
      cases keyed
      exact ⟨fun same => absent.1 index (same ▸ inside stands), unsignal (fun _ _ _ h => nomatch h) _ _⟩
    | idle scope => exact ⟨untoken (fun _ _ h => nomatch h) _ _, unsignal (fun _ _ _ h => nomatch h) _ _⟩
  exact ⟨distinct, fun index => ⟨(one keyed stands shaped fresh' index).1, (one keyed stands shaped fresh' index).2,
    (one keyed' stands' shaped' fresh index).1, (one keyed' stands' shaped' fresh index).2⟩⟩

/-! ## What one unit owes -/

/-- **What one unit owes at a state**: it is local at a footprint its effect tells of and that reads where it stands, and
wherever it stands and reads the same it leaves what holds between units; where it runs `beside` a removal, its effect says where its work
lies, and it leaves alone what every scope occurrence holds that none of that work lies in and no removal of its own lies around. -/
structure Owed (hooks : Hooks) (ctx : Ctx) (work : Enabled) (unit : UnitKey) (s : State) (effect : Bridge.Effect) (beside : Prop) : Prop where
  told : ∃ F, LocalAt (Keeping ctx.program s effect) (lift (unitRun hooks ctx work)) F s ∧ Told ctx.program unit s effect F ∧
    F.reads (seatOf work) ∧ (beside → Beside ctx.program unit s effect F) ∧
    ∀ {s' t}, Settled ctx.program s' → Stands work s' → (∀ c, F.reads c → c.Agree s s') →
      unitRun hooks ctx work s' = .ok t → Settled ctx.program t
  fresh : ∀ {t}, unitRun hooks ctx work s = .ok t → s.transitions.contains unit = false ∧ unit ≠ .ofRoot .seed
  confined : beside → ∀ {t}, unitRun hooks ctx work s = .ok t → ∀ base, base ∈ s.scopeMap →
    (∀ place, effect.places place → ¬ Above place.scope base) → (∀ gone, Reaches ctx.program s effect gone → ¬ Above base gone) → SameInside base s t

/-- What a token's unit owes, of the move of its token. -/
theorem token_owed {hooks : Hooks} {ctx : Ctx} {unit : UnitKey} {token : Token} {s : State} {effect : Bridge.Effect} {beside : Prop}
    (told : ∃ F, LocalAt (Keeping ctx.program s effect) (lift (tokenUnit hooks ctx unit token)) F s ∧ Told ctx.program unit s effect F ∧
      F.reads (.token unit) ∧ (beside → Beside ctx.program unit s effect F))
    (settles : ∀ {s t}, Settled ctx.program s → s.queuedTokens[unit]? = some token →
      tokenUnit hooks ctx unit token s = .ok t → Settled ctx.program t)
    (confined : beside → ∀ {t}, tokenUnit hooks ctx unit token s = .ok t → ∀ base, base ∈ s.scopeMap →
      (∀ place, effect.places place → ¬ Above place.scope base) → (∀ gone, Reaches ctx.program s effect gone → ¬ Above base gone) → SameInside base s t) : Owed hooks ctx (.token unit token) unit s effect beside where
  told := by
    obtain ⟨F, local_, tells, seat, lies⟩ := told
    exact ⟨F, by rw [unitRun_token]; exact local_, tells, seat, lies, fun at_ stands _ ran =>
      settles at_ stands (by rw [unitRun_token] at ran; exact ran)⟩
  fresh ran := ran_fresh (by rw [unitRun_token] at ran; exact ran)
  confined holds := fun ran => confined holds (by rw [unitRun_token] at ran; exact ran)

/-- **Two standing units commute where their effects are apart** (`Bridge.Apart'`), in whichever queues they stand and
whatever the two run: in either order they end in one state, and each stands after the other. Both may remove: what the two
remove then lies apart (`removals_apart`). -/
theorem owed_commute {hooks : Hooks} {ctx : Ctx} {s t t' : State} (at_ : Settled ctx.program s) {a b : Enabled} {u v : UnitKey} (distinct : u ≠ v)
    (keyed : Keyed a u) (keyed' : Keyed b v) (shaped : Shaped a) (shaped' : Shaped b) (stands : Stands a s) (stands' : Stands b s)
    {own other : Bridge.Effect} {beside beside' : Prop} (owed : Owed hooks ctx a u s own beside)
    (owed' : Owed hooks ctx b v s other beside') (faces : (∃ base, Reaches ctx.program s other base) → beside)
    (faces' : (∃ base, Reaches ctx.program s own base) → beside')
    (called : (∃ base, Reaches ctx.program s own base) → (∃ base, Reaches ctx.program s other base) → CalledOnce s) (apart : Bridge.Apart' own other)
    (ran : unitRun hooks ctx a s = .ok t) (ran' : unitRun hooks ctx b s = .ok t') :
    (Stands b t ∧ Stands a t') ∧ ∃ x, unitRun hooks ctx b t = .ok x ∧ unitRun hooks ctx a t' = .ok x := by
  obtain ⟨⟨F, localF, told, seat, lies, settles⟩, fresh, confined⟩ := owed
  obtain ⟨⟨G, localG, told', seat', lies', settles'⟩, fresh', confined'⟩ := owed'
  have ids := fresh ran
  have ids' := fresh' ran'
  have unrelated := stands_unrelated at_.formed distinct keyed keyed' stands stands' shaped shaped' ids ids'
  have issuing : s.issuing = .ofRoot .seed := congrArg Prod.fst at_.running
  have besideU := fun reaches => lies (faces reaches)
  have besideV := fun reaches => lies' (faces' reaches)
  have out := fun removed place => (apart.withdraws removed place).1
  have out' := fun removed place => (apart.withdraws removed place).2
  have within : ∀ {effect : Bridge.Effect} {base}, Reaches ctx.program s effect base → base ∈ s.scopeMap := fun reaches => by
    obtain ⟨_, _, found, _⟩ := reaches
    exact Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl)
  have here : ∀ effect, Keeping ctx.program s effect s := fun _ => ⟨at_.toResting, fun base _ => .refl base s⟩
  obtain ⟨apart, apart'⟩ := told_apart at_.formed issuing unrelated ids ids' apart told told' besideU besideV called
  have left : ∀ {f : State → Outcome} {H : Footprint} {effect t}, LocalAt (Keeping ctx.program s effect) (lift f) H s → f s = .ok t →
      ∀ c, ¬ H.writes c → c.Agree s t := fun local_ ran c unwritten => by
    obtain ⟨_, _, kept⟩ := local_ s (here _) (fun c _ => .refl c s) _ () (lift_ok.mpr ran)
    exact ((kept c).2 unwritten).1
  have atT := settles at_ stands (fun c _ => .refl c s) ran
  have atU := settles' at_ stands' (fun c _ => .refl c s) ran'
  have sameT : ∀ c, G.reads c → c.Agree s t := fun c reads => by
    by_cases own : c = .running
    · subst own; exact atT.running.trans at_.running.symm
    · exact left localF ran _ fun writes => (apart _ writes own).1 reads
  have sameU : ∀ c, F.reads c → c.Agree s t' := fun c reads => by
    by_cases own : c = .running
    · subst own; exact atU.running.trans at_.running.symm
    · exact left localG ran' _ fun writes => apart' _ writes own reads
  have standsT := stands'.kept (sameT _ seat')
  have standsU := stands.kept (sameU _ seat)
  obtain ⟨x, first, second⟩ := units_commute_beside localF localG (here _) (here _)
    ⟨atT.toResting, fun base reaches => confined (faces ⟨_, reaches⟩) ran base (within reaches)
      (fun _ places => beside_clear (besideU ⟨_, reaches⟩) out' reaches places)
      fun gone removes above => removals_apart (besideU ⟨_, reaches⟩) (besideV ⟨_, removes⟩) out out' removes reaches above (List.suffix_refl _)⟩
    ⟨atU.toResting, fun base reaches => confined' (faces' ⟨_, reaches⟩) ran' base (within reaches)
      (fun _ places => beside_clear (besideV ⟨_, reaches⟩) out reaches places)
      fun gone removes above => removals_apart (besideV ⟨_, reaches⟩) (besideU ⟨_, removes⟩) out' out removes reaches above (List.suffix_refl _)⟩
    at_.toRested atT.toRested atU.toRested (fun x _ ran => (settles' atT standsT sameT (lift_ok.mp ran)).toRested)
    (fun x _ ran => (settles atU standsU sameU (lift_ok.mp ran)).toRested) (lift_ok (a := ()).mpr ran) (lift_ok (a := ()).mpr ran') apart apart'
  exact ⟨⟨standsT, standsU⟩, x, lift_ok.mp first, lift_ok.mp second⟩

/-- **A concurrent pair of an `Apart` program commutes**, whichever mechanism queues it, in whichever queues it stands and
whatever its two units are: each owes its own soundness against its own account (`Bridge.Sound`) and its own footprint
(`Owed`). What a removal of the one reaches of the other is the pair's only other premise, and it holds of itself where
neither removes. -/
theorem concurrent_commute {hooks : Hooks} {ctx : Ctx} (law : Laws.Flow.Apart ctx.program) {mechanism : QueuingMechanism} {left right : Laws.Flow.Account}
    (concurrent : Laws.Flow.Concurrent ctx.program mechanism left right) {bounded : Laws.Flow.Region → (Bridge.Place → Prop) → Prop}
    {s t t' : State} (at_ : Settled ctx.program s) {a b : Enabled} {u v : UnitKey} (distinct : u ≠ v)
    (keyed : Keyed a u) (keyed' : Keyed b v) (shaped : Shaped a) (shaped' : Shaped b) (stands : Stands a s) (stands' : Stands b s)
    {own other : Bridge.Effect} {beside beside' : Prop} (owed : Owed hooks ctx a u s own beside)
    (owed' : Owed hooks ctx b v s other beside') (faces : (∃ base, Reaches ctx.program s other base) → beside)
    (faces' : (∃ base, Reaches ctx.program s own base) → beside')
    (called : (∃ base, Reaches ctx.program s own base) → (∃ base, Reaches ctx.program s other base) → CalledOnce s) (sound : Bridge.Sound ctx.program bounded left own)
    (sound' : Bridge.Sound ctx.program bounded right other) (exposed : Bridge.ExposedApart ctx.program bounded left right own other)
    (exposed' : Bridge.ExposedApart ctx.program bounded right left other own)
    (ran : unitRun hooks ctx a s = .ok t) (ran' : unitRun hooks ctx b s = .ok t') :
    (Stands b t ∧ Stands a t') ∧ ∃ x, unitRun hooks ctx b t = .ok x ∧ unitRun hooks ctx a t' = .ok x :=
  owed_commute at_ distinct keyed keyed' shaped shaped' stands stands' owed owed' faces faces' called
    (Bridge.apart'_of_concurrent law concurrent sound sound' exposed exposed') ran ran'

/-! ## What a removal reaches of another unit -/

/-- What a unit's account exposes: each place of its work is an element's the account exposes, which lies in its scope
occurrence as the IL nests it. -/
def Exposes (program : Program) (s : State) (account : Laws.Flow.Account) (effect : Bridge.Effect) : Prop :=
  ∀ place, effect.places place → account.exposed place.element ∧ (program.element? place.element).isSome = true ∧
    ∃ holder ∈ s.scopes, holder.id = place.scope ∧ ∃ work, PlacedIn program holder work place.element

/-- **Whatever removes, and whatever it reaches**: a removal within a region its account withdraws reaches a unit only at an
element that unit's account exposes and the region removes. One fact of each unit, never one of the two. -/
theorem exposed_apart {program : Program} (il : Laws.IL.ILNested program) {s : State} (nested : NestedKey program s) (formed : WellFormed program s)
    {own other : Laws.Flow.Account} {effect effect' : Bridge.Effect} (exposes : Exposes program s other effect') :
    Bridge.ExposedApart program (Removal.RunRemoves program s) own other effect effect' :=
  fun _ _ place _ _ bounded places reached =>
    let ⟨exposed, known, _, held, at_, _, placed⟩ := exposes place places
    ⟨place.element, exposed, .removes (Removal.removes_of_run il nested formed.distinct bounded held at_ placed known reached)⟩

/-- Where a unit's failure is located (`Step.microStep`): its element, else the element of the unit that queued it. -/
def located (element : Option ElementId) (u : UnitKey) (s : State) : Failure → Failure :=
  locate (element <|> u.parent?.bind fun (parent, _) => s.transitions[parent]?.bind (·.element))

end Kernel.Proofs.Concurrency.Equal
