module

public import Kernel.Proofs.Concurrency.EqualDrains
import all Kernel.State
import all Kernel.Step.Order

/-! # Spike: two bursts share no key and no batch

`Strangers` from the homes: a signal's key lies at or below its home's, so two bursts whose homes hold neither each other nor one batch meet in
no key. It asks the keys of a state two things, neither naming a feature. -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal

open Kernel Kernel.Step Kernel.Laws.State Kernel.Laws.Step Kernel.Proofs.Concurrency.Ghost Kernel.Proofs.Concurrency.Paired

variable {ctx : Ctx} {G : Option UnitKey → Groups} {rule : Rule ctx.program} {cover : State → Laws.Flow.Account → Item → Prop} {first : RunLog} {start s a : State} {d : Option UnitKey} {log : RunLog}
  {g : Lineage ctx.program} {x y x0 y0 : Item} {own own' : Item → Prop} {spot : Item → Item → Spot ctx.program}

/-- The key lies at or below another. -/
def Below (above key : UnitKey) : Prop := above.root = key.root ∧ above.path <:+ key.path

theorem Below.refl (key : UnitKey) : Below key key := ⟨rfl, List.suffix_refl _⟩

theorem Below.trans {a b c : UnitKey} (one : Below a b) (two : Below b c) : Below a c := ⟨one.1.trans two.1, one.2.trans two.2⟩

theorem below_push (key : UnitKey) (step : UnitStep) : Below key (key.push step) := ⟨rfl, List.suffix_cons _ _⟩

/-- Two keys above one key lie one below the other. -/
theorem Below.comparable {a b c : UnitKey} (one : Below a c) (two : Below b c) : Below a b ∨ Below b a := by
  rcases List.suffix_or_suffix_of_suffix one.2 two.2 with up | up
  · exact .inl ⟨one.1.trans two.1.symm, up⟩
  · exact .inr ⟨two.1.trans one.1.symm, up⟩

/-- A key's batch is its parent, or the key itself at a root. -/
theorem batch_below (key : UnitKey) : Below (batchOf key) key := by
  unfold batchOf UnitKey.parent?
  split
  · next parent step found =>
    split at found
    · cases found
    · next path => cases found; exact ⟨rfl, [_], path.symm⟩
  · exact .refl _

/-- **What two items held clear of each other say of their keys**: neither key lies below the other; and a signal that ends a group comes live
only when nothing its opener queued beside it is held. -/
structure Sown (ctx : Ctx) (G : Option UnitKey → Groups) (rule : Rule ctx.program) (first : RunLog) (start : State) : Prop where
  sprung : ∀ {d log s g unit keys after p key}, Derived Registry.hooks ctx rule none first start (rule.start start) d log s g → fire Registry.hooks ctx d unit s = some (.ok (keys, after)) →
    itemOf unit = some p → ¬ (G d).Held s (.signal key) → (G unit.draining).Held after (.signal key) → ∃ own step, KeyOf p own ∧ key = own.push step
  antichain : ∀ {d log s g x y key key'}, Derived Registry.hooks ctx rule none first start (rule.start start) d log s g → (G d).Held s x → (G d).Held s y → (G d).Clear s x y →
    KeyOf x key → KeyOf y key' → ¬ Below key key'
  last : ∀ {d log s g x0 own y key key'}, Derived Registry.hooks ctx rule none first start (rule.start start) d log s g → Bursts s x0 own → Comes ctx rule own d log s g (.signal key) → ¬ Active s (.signal key) →
    (G d).Held s (.signal key) → (G d).Held s y → (G d).Clear s (.signal key) y → KeyOf y key' → batchOf key ≠ batchOf key'

/-- Every item of a burst has a key at or below its home's: it is its home, held where the burst starts, or lies in a batch at or below it. -/
theorem Sown.below {fans : Fans ctx.program} {begin_ : State → Lineage ctx.program} {rest : ClosureUnit → State → State → Lineage ctx.program → Lineage ctx.program}
    (turns : Turns ctx G cover fans begin_ rest first start) (sown : Sown ctx G (gathered fans begin_ rest) first start) (keyed : Keys ctx G (gathered fans begin_ rest) first start)
    (pre : Derived Registry.hooks ctx (gathered fans begin_ rest) none first start (begin_ start) d log s g) (bursts : Bursts s x0 own)
    (active0 : Active s x0) {d' log' ga} (trail : Trail ctx (gathered fans begin_ rest) own d log s g d' log' a ga) :
    ∀ x, own x → (G d').Held a x → ∀ key, KeyOf x key → ∃ above, (KeyOf (home (G d) s x0 x) above ∧ Below above key) ∧
      ((home (G d) s x0 x = x ∧ (G d).Held s x) ∨ Below above (batchOf key)) := by
  induction trail with
  | refl => exact fun x inside held key is => ⟨key, ⟨(home_self bursts held inside).symm ▸ is, .refl _⟩, .inl ⟨home_self bursts held inside, held⟩⟩
  | @snoc d' log' a ga unit keys after p trail running fired named mine ih =>
    intro x inside held key is
    by_cases was : (G d').Held a x
    · exact ih x inside was key is
    · have notHeld : ¬ (G d).Held s x := fun before => keyed.once pre trail fired named before was held
      rcases bursts.inside inside with rfl | ⟨k, rfl⟩
      · exact absurd (.inl active0) notHeld
      · cases (show k = key from is)
        have derived := trail.derived pre
        obtain ⟨above, step, keyedP, same⟩ := sown.sprung derived fired named was held
        obtain ⟨top, ⟨isTop, below⟩, _⟩ := ih p mine (.inl (turns.turn derived running fired named).consumed.1) above keyedP
        have batch : batchOf key = above := by rw [same]; unfold batchOf; rw [Laws.State.UnitKey.parent?_push]
        rw [home_child keyed pre bursts active0 trail fired named mine was held inside]
        exact ⟨top, ⟨isTop, below.trans (batch ▸ batch_below key)⟩, .inr (batch ▸ below)⟩

/-- **Two bursts whose homes are clear of each other are strangers.** -/
theorem Sown.strangers {fans : Fans ctx.program} {begin_ : State → Lineage ctx.program} {rest : ClosureUnit → State → State → Lineage ctx.program → Lineage ctx.program}
    (turns : Turns ctx G cover fans begin_ rest first start) (sown : Sown ctx G (gathered fans begin_ rest) first start) (keyed : Keys ctx G (gathered fans begin_ rest) first start)
    (pre : Derived Registry.hooks ctx (gathered fans begin_ rest) none first start (begin_ start) d log s g) (bursts : Bursts s x0 own) (bursts' : Bursts s y0 own')
    (active0 : Active s x0) (active0' : Active s y0) (foes : ∀ x y, own x → own' y → Active s x → Active s y → x ≠ y ∧ ¬ Mates s x y)
    (clear : ∀ x y, Comes ctx (gathered fans begin_ rest) own d log s g x → Comes ctx (gathered fans begin_ rest) own' d log s g y → (G d).Clear s (home (G d) s x0 x) (home (G d) s y0 y)) :
    Strangers (sideOf ctx (gathered fans begin_ rest) own d log s g spot) (sideOf ctx (gathered fans begin_ rest) own' d log s g fun y x => (spot x y).swap) := by
  let One := Comes ctx (gathered fans begin_ rest) own d log s g
  let Other := Comes ctx (gathered fans begin_ rest) own' d log s g
  have placed := fun {x key} (comes : One x) (is : KeyOf x key) => let ⟨inside, _, _, _, _, trail, active⟩ := comes; sown.below turns keyed pre bursts active0 trail x inside (.inl active) key is
  have placed' := fun {y key} (comes : Other y) (is : KeyOf y key) => let ⟨inside, _, _, _, _, trail, active⟩ := comes; sown.below turns keyed pre bursts' active0' trail y inside (.inl active) key is
  -- Neither home lies below the other, so no key lies below both.
  have never : ∀ {x y kx ky}, One x → Other y → KeyOf (home (G d) s x0 x) kx → KeyOf (home (G d) s y0 y) ky → ¬ Below kx ky ∧ ¬ Below ky kx :=
    fun comes comes' is is' => ⟨sown.antichain pre (home_held active0 _) (home_held active0' _) (clear _ _ comes comes') is is',
      sown.antichain pre (home_held active0' _) (home_held active0 _) (clear _ _ comes comes').symm is' is⟩
  have meet : ∀ {x y kx ky k}, One x → Other y → KeyOf (home (G d) s x0 x) kx → KeyOf (home (G d) s y0 y) ky → Below kx k → Below ky k → False :=
    fun comes comes' is is' below below' => (below.comparable below').elim (never comes comes' is is').1 (never comes comes' is is').2
  -- Two items each its own home share no batch where one of them is a signal.
  have loose : ∀ {x y k k'}, One x → Other y → KeyOf x k → KeyOf y k' → (∃ key, y = .signal key) ∨ (∃ key, x = .signal key) → home (G d) s x0 x = x ∧ (G d).Held s x → home (G d) s y0 y = y ∧ (G d).Held s y →
      batchOf k ≠ batchOf k' := by
    rintro x y k k' comes comes' is is' signal ⟨self, held⟩ ⟨self', held'⟩ same
    have apart : (G d).Clear s x y := by have := clear _ _ comes comes'; rwa [self, self'] at this
    by_cases activeX : Active s x
    · by_cases activeY : Active s y
      · have dead : ∀ {z0 z own key}, Bursts s z0 own → own z → Active s (.signal key) → ∃ k, z = .signal k := fun bursts inside queued => by
          cases bursts with
          | drain quiet => obtain ⟨_, queued⟩ := queued; rw [quiet] at queued; cases queued
          | batch => exact inside.imp fun _ both => both.1
        obtain ⟨⟨kx, rfl⟩, ⟨ky, rfl⟩⟩ : (∃ key, x = .signal key) ∧ ∃ key, y = .signal key := by
          rcases signal with ⟨key, rfl⟩ | ⟨key, rfl⟩
          · exact ⟨dead bursts comes.1 activeY, ⟨_, rfl⟩⟩
          · exact ⟨⟨_, rfl⟩, dead bursts' comes'.1 activeX⟩
        cases (show kx = k from is)
        cases (show ky = k' from is')
        exact (foes _ _ comes.1 comes'.1 activeX activeY).2 ⟨activeX, activeY, _, ⟨_, rfl, same⟩, ⟨_, rfl, rfl⟩⟩
      · rcases bursts'.inside comes'.1 with rfl | ⟨key, rfl⟩
        · exact activeY active0'
        · cases (show key = k' from is')
          exact sown.last pre bursts' comes' activeY held' held apart.symm is same.symm
    · rcases bursts.inside comes.1 with rfl | ⟨key, rfl⟩
      · exact activeX active0
      · cases (show key = k from is)
        exact sown.last pre bursts comes activeX held held' apart is' same
  -- So no two items share a batch, one of them a signal.
  have batches : ∀ {x y k k'}, One x → Other y → KeyOf x k → KeyOf y k' → (∃ key, y = .signal key) ∨ (∃ key, x = .signal key) → batchOf k ≠ batchOf k' := by
    intro x y k k' comes comes' is is' signal same
    obtain ⟨kx, ⟨top, _⟩, either⟩ := placed comes is
    obtain ⟨ky, ⟨top', _⟩, either'⟩ := placed' comes' is'
    rcases either with self | strict <;> rcases either' with self' | strict'
    · exact loose comes comes' is is' signal self self' same
    · have : kx = k := keyOf_unique top (self.1.symm ▸ is)
      exact (never comes comes' top top').2 (this ▸ (same ▸ strict').trans (batch_below k))
    · have : ky = k' := keyOf_unique top' (self'.1.symm ▸ is')
      exact (never comes comes' top top').1 (this ▸ (same ▸ strict).trans (batch_below k'))
    · exact meet comes comes' top top' strict (same ▸ strict')
  -- Nor does one's key name the other's batch.
  have first_ : ∀ {x k k'}, One x → Other (.signal k') → KeyOf x k → k ≠ batchOf k' := by
    intro x k k' comes comes' is same
    obtain ⟨kx, ⟨top, below⟩, _⟩ := placed comes is
    obtain ⟨ky, ⟨top', _⟩, either'⟩ := placed' comes' (key := k') rfl
    rcases either' with self' | strict'
    · have : ky = k' := keyOf_unique top' (self'.1.symm ▸ rfl)
      exact (never comes comes' top top').1 (this ▸ (same ▸ below).trans (batch_below k'))
    · exact meet comes comes' top top' below (same ▸ strict')
  have second_ : ∀ {y k k'}, One (.signal k) → Other y → KeyOf y k' → k' ≠ batchOf k := by
    intro y k k' comes comes' is same
    obtain ⟨ky, ⟨top', below'⟩, _⟩ := placed' comes' is
    obtain ⟨kx, ⟨top, _⟩, either⟩ := placed comes (key := k) rfl
    rcases either with self | strict
    · have : kx = k := keyOf_unique top (self.1.symm ▸ rfl)
      exact (never comes comes' top top').2 (this ▸ (same ▸ below').trans (batch_below k))
    · exact meet comes comes' top top' strict (same ▸ below')
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro k ⟨work, comes, is⟩ ⟨work', comes', is'⟩
    obtain ⟨_, ⟨top, below⟩, _⟩ := placed comes (keyOf_keyed is)
    obtain ⟨_, ⟨top', below'⟩, _⟩ := placed' comes' (keyOf_keyed is')
    exact meet comes comes' top top' below below'
  · rintro b ⟨k, comes, same⟩ ⟨k', comes', same'⟩
    exact batches comes comes' rfl rfl (.inl ⟨_, rfl⟩) (same.trans same'.symm)
  · rintro k ⟨work, comes, is⟩
    exact ⟨fun ⟨k', comes', same⟩ => first_ comes comes' (keyOf_keyed is) same.symm, fun ⟨k', comes', same⟩ => batches comes comes' (keyOf_keyed is) rfl (.inl ⟨_, rfl⟩) same.symm⟩
  · rintro k ⟨work, comes', is⟩
    exact ⟨fun ⟨k', comes, same⟩ => second_ comes comes' (keyOf_keyed is) same.symm, fun ⟨k', comes, same⟩ => batches comes comes' rfl (keyOf_keyed is) (.inr ⟨_, rfl⟩) same⟩

theorem Bursts.unique (one : Bursts s x own) (other : Bursts s x own') : own = own' := by
  cases one with
  | drain quiet =>
    cases other with
    | drain => rfl
    | batch queued => rw [quiet] at queued; cases queued
  | batch queued =>
    cases other with
    | drain quiet => rw [quiet] at queued; cases queued
    | batch => rfl

/-- **What one closure owes, its keys' part said of keys alone** (`schedulesAgree_of`): no pair of bursts is asked for. -/
theorem supplied_of_sown {inv : State → Prop} {ι : Type} {K : ι → Cover} {fans : Fans ctx.program} {begin_ : State → Lineage ctx.program} {rest : ClosureUnit → State → State → Lineage ctx.program → Lineage ctx.program}
    (lawful : Lawful ctx.program) (fit : ∀ s, inv s → Fit ctx.program s) (kinds : ∀ i, UnitKind ctx inv (K i)) (sorted : Sorted K)
    {log : RunLog} {start : State} (holds : ∀ d s, Reached ctx log start d s → inv s)
    (turns : Turns ctx G (Covering K) fans begin_ rest log { start with reporting := [] }) (keyed : Keys ctx G (gathered fans begin_ rest) log { start with reporting := [] })
    (rivals : Rivals ctx G (gathered fans begin_ rest) log { start with reporting := [] }) (sown : Sown ctx G (gathered fans begin_ rest) log { start with reporting := [] }) :
    Supplied ctx log start := by
  have held : ∀ {d' log' a ga}, Derived Registry.hooks ctx (gathered fans begin_ rest) none log { start with reporting := [] } (begin_ { start with reporting := [] }) d' log' a ga → inv a :=
    fun derived => holds _ _ ⟨_, derived.reaches⟩
  refine supplied_of_turns lawful fit kinds sorted holds turns keyed rivals ?_
  intro d log' s g own own' spot work work' pre apart enabled enabled' bursts bursts'
  obtain ⟨one, other, oneBurst, otherBurst, foes⟩ := bursts_of_enabled enabled enabled' apart (fit _ (held pre)).settled.formed.distinct
  cases oneBurst.unique bursts
  cases otherBurst.unique bursts'
  exact sown.strangers turns keyed pre bursts bursts' (active_of_enabled enabled) (active_of_enabled enabled') foes
    (turns.clears lawful fit kinds sorted keyed rivals held pre bursts bursts' (active_of_enabled enabled) (active_of_enabled enabled') foes)

end Kernel.Proofs.Concurrency.Equal
