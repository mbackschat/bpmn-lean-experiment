module

public import Kernel.Proofs.Concurrency.EqualGroups
public import Kernel.Proofs.Concurrency.Fans

/-! # Spike: what a fan-out and a group owe the ghost

`Fanned` is what a unit that queues several items owes, whichever mechanism queued them, and `Turn` follows. A group is held while some
schedule still ends it (`standing`), and an account covers it when it reaches its end. An account that touches a group, covering something
live in it or the end of a group in it, reaches that end (`reaches_end`): a unit answers for its own step, and no proof names the finish. -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal

open Kernel Kernel.Step Kernel.Laws.State Kernel.Laws.Step Kernel.Proofs.Concurrency.Ghost Kernel.Proofs.Concurrency.Paired

variable {ctx : Ctx} {g : Lineage ctx.program} {G G' : Groups} {cover : State → Laws.Flow.Account → Item → Prop} {s after : State} {x y z p : Item} {fans : Fans ctx.program}
  {d : Option UnitKey} {unit : ClosureUnit}

/-! ## A fan-out -/

/-- **What a unit that leaves the items `New` owes**, a group it opens among them: each its branch, two of them, neither in the other, siblings whose
accounts against each other cover them; and where one leaves a group the unit ran in, a place that stays in the group parts from it. -/
structure Fanned (G G' : Groups) (cover : State → Laws.Flow.Account → Item → Prop) (fans : Fans ctx.program) (d : Option UnitKey) (unit : ClosureUnit)
    (s after : State) (p : Item) (g : Lineage ctx.program) (New : Item → Prop) (branch : Item → Branch ctx.program) : Prop where
  consumed : Active s p ∧ ¬ G'.Held after p
  lives : ∀ y, G'.Held after y → G.Held s y ∨ New y
  stays : ∀ y, Active s y → G'.Held after y → ¬ Ends y ∨ (∃ key, y = .signal key) → Active after y
  kept : ∀ y account, G.Held s y → G'.Held after y → G.Covers cover s account y → G'.Covers cover after account y
  clear : ∀ x y, G.Held s x → G.Held s y → G'.Held after x → G'.Held after y → G'.Clear after x y → G.Clear s x y
  mates : ∀ x z (spot : Spot ctx.program), (¬ G.Held s x ∧ G'.Held after x) → Mates s p z → spot.a.Sibling spot.b → spot.a.Ordered spot.b → At (cover s) g p spot → At (cover s) g z spot.swap → ¬ G'.Held after z
  born : ∀ y, New y → G'.Held after y ∧ ((Active after y ∧ ¬ Ends y ∧ fans.ext d unit s after y = [branch y]) ∨ (Ends y ∧ fans.own d unit s after [branch y]))
  siblings : ∀ x y, New x → New y → G'.Clear after x y → (branch x).Sibling (branch y) ∧ ((branch x).Ordered (branch y) → Mates after x y)
  arms : ∀ x y, New x → New y → G'.Clear after x y → G'.Covers cover after ((branch x).against (branch y)) x
  lies : ∀ x account, New x → cover s account p → G'.Covers cover after account x
  leaves : ∀ x z, New x → G.owed s z → G'.Held after z → G.within s z p → ¬ G'.within after z x → ∃ stays, (fans.own d unit s after [stays] ∧ stays.Sibling (branch x) ∧ ¬ stays.Ordered (branch x)) ∧
    G'.Covers cover after (stays.against (branch x)) z ∧ G'.Covers cover after ((branch x).against stays) x

theorem Fanned.tail {New : Item → Prop} {branch : Item → Branch ctx.program} (fanned : Fanned G G' cover fans d unit s after p g New branch)
    (born : New x) (new : ¬ G.Held s x) : Tail fans d unit s after x [branch x] := by
  rcases (fanned.born x born).2 with ⟨active, unended, ext⟩ | ⟨ends, goes⟩
  · rw [← ext]; exact .queued active (fun was => new (.inl was)) unended
  · exact .ended (fun both => both.2.elim (fun was => new (.inl was)) fun not => not ends) goes

/-- **A fan-out's unit owes the ghost no more.** -/
theorem Fanned.turn {New : Item → Prop} {branch : Item → Branch ctx.program} (grouped : Grouped G s)
    (fanned : Fanned G G' cover fans d unit s after p g New branch) : Turn G G' cover fans d unit s after p g where
  consumed := fanned.consumed
  stays := fanned.stays
  kept := fanned.kept
  clear := fanned.clear
  mates := fanned.mates
  lies x account new held covered := by
    have born := (fanned.lives x held).resolve_left new
    exact fanned.lies x account born covered
  outside x z new held was stays clear := by
    have born := (fanned.lives x held).resolve_left new
    have holds : ¬ G.within s p z := grouped.done p z fanned.consumed.1 was
    by_cases inside : G.within s z p
    · have rests : ¬ Active s z := fun active => grouped.done z p active (.inl fanned.consumed.1) inside
      have owed := was.resolve_left rests
      obtain ⟨stays', ⟨goes, sibling, unordered⟩, coverZ, coverX⟩ := fanned.leaves x z born owed stays inside clear.2.2
      have ends := grouped.ends z owed
      refine .inr ⟨ends, rests, branch x, stays', [], [], ?_, ?_, sibling.symm, fun ordered => absurd ordered (sibling.unordered unordered), coverX, coverZ⟩
      · exact fanned.tail born new
      · exact .ended (fun both => both.2.elim rests fun not => not ends) goes
    · exact .inl ⟨fun same => fanned.consumed.2 (same ▸ stays), holds, inside⟩
  forks x y new held new' held' clear := by
    have born := (fanned.lives x held).resolve_left new
    have born' := (fanned.lives y held').resolve_left new'
    obtain ⟨sibling, mates⟩ := fanned.siblings x y born born' clear
    refine ⟨branch x, branch y, [], [], fanned.tail born new, fanned.tail born' new', sibling, mates, fanned.arms x y born born' clear, fanned.arms y x born' born clear.symm⟩

/-! ## A group and its members -/

/-- The closure relation without its log. -/
inductive Leads (ctx : Ctx) : Option UnitKey → State → Option UnitKey → State → Prop where
  | refl (d : Option UnitKey) (s : State) : Leads ctx d s d s
  | step {d d' : Option UnitKey} {s middle after : State} {unit : ClosureUnit} {keys : List UnitKey} : s.status = .running →
      fire Registry.hooks ctx d unit s = some (.ok (keys, middle)) → Leads ctx unit.draining middle d' after → Leads ctx d s d' after

/-- What the groups of a program are read from: which stand open, what lies in one, and which accounts reach the end of one. -/
structure GroupSites where
  open_ : State → Item → Prop
  within : State → Item → Item → Prop
  reaches : Laws.Flow.Account → Item → Prop

variable {S : GroupSites} {d' : Option UnitKey} {b : State} {A : Laws.Flow.Account} {keys : List UnitKey}

/-- An open group some schedule still ends. -/
def Coming (S : GroupSites) (ctx : Ctx) (d : Option UnitKey) (s : State) (z : Item) : Prop :=
  (Ends z ∧ S.open_ s z ∧ ¬ Active s z) ∧ ∃ d' b, Leads ctx d s d' b ∧ Active b z

/-- The groups held: those that some schedule still ends, covered by the accounts that reach their end. -/
def standing (S : GroupSites) (ctx : Ctx) (d : Option UnitKey) : Groups := { owed := Coming S ctx d, within := S.within, covers := fun _ => S.reaches }

/-- **A group that ends was coming**: no step brings one back. -/
theorem Coming.before (running : s.status = .running) (fired : fire Registry.hooks ctx d unit s = some (.ok (keys, after))) (ends : Ends z) (open_ : S.open_ s z) (rests : ¬ Active s z)
    (held : (standing S ctx unit.draining).Held after z) : Coming S ctx d s z := by
  refine ⟨⟨ends, open_, rests⟩, ?_⟩
  rcases held with active | ⟨_, d', b, leads, active⟩
  · exact ⟨_, _, .step running fired (.refl _ _), active⟩
  · exact ⟨_, _, .step running fired leads, active⟩

/-- The account touches the group `z`: it reaches its end, or covers something live in it or the end of a group in it that is coming. -/
def Touches (S : GroupSites) (ctx : Ctx) (cover : State → Laws.Flow.Account → Item → Prop) (d : Option UnitKey) (s : State) (A : Laws.Flow.Account) (z : Item) : Prop :=
  S.reaches A z ∨ ∃ y, S.within s z y ∧ ((Active s y ∧ cover s A y) ∨ (Coming S ctx d s y ∧ S.reaches A y))

/-- **What one unit's step says of an account that touches a group it does not end**: where the unit runs in the account, the account touches the
group after it; and what else the account covers in the group stays there and covered. -/
structure Carries (S : GroupSites) (ctx : Ctx) (cover : State → Laws.Flow.Account → Item → Prop) (d : Option UnitKey) (unit : ClosureUnit) (s after : State) (p : Item) (A : Laws.Flow.Account) (z : Item) : Prop where
  heirs : S.within s z p → cover s A p → Touches S ctx cover unit.draining after A z
  others : ∀ y, y ≠ p → S.within s z y → Active s y → cover s A y → S.within after z y ∧ Active after y ∧ cover after A y
  inner : ∀ w, S.within s z w → Coming S ctx d s w → S.reaches A w → S.within after z w ∧ (Coming S ctx unit.draining after w ∨ (Active after w ∧ cover after A w))

theorem Carries.touches (carries : Carries S ctx cover d unit s after p A z) (touches : Touches S ctx cover d s A z) : Touches S ctx cover unit.draining after A z := by
  rcases touches with reached | ⟨y, inside, ⟨active, covered⟩ | ⟨coming, reached⟩⟩
  · exact .inl reached
  · by_cases same : y = p
    · exact carries.heirs (same ▸ inside) (same ▸ covered)
    · obtain ⟨inside', active', covered'⟩ := carries.others y same inside active covered
      exact .inr ⟨y, inside', .inl ⟨active', covered'⟩⟩
  · obtain ⟨inside', coming' | live⟩ := carries.inner y inside coming reached
    · exact .inr ⟨y, inside', .inr ⟨coming', reached⟩⟩
    · exact .inr ⟨y, inside', .inl live⟩

/-- **An account that touches a group that ends reaches its end**: a Multi-Instance body's finish beside each member, a Scope's and a called
process's completion and a compensation's readiness alike. -/
theorem reaches_end (leads : Leads ctx d s d' b) (active : Active b z) (grouped : ∀ d1 s1, Leads ctx d s d1 s1 → Grouped (standing S ctx d1) s1)
    (carries : ∀ {d1 s1 unit keys after}, Leads ctx d s d1 s1 → s1.status = .running → fire Registry.hooks ctx d1 unit s1 = some (.ok (keys, after)) → ¬ Active s1 z →
      Touches S ctx cover d1 s1 A z → Touches S ctx cover unit.draining after A z)
    (touches : Touches S ctx cover d s A z) : S.reaches A z := by
  have ended : ∀ {d1 s1}, Grouped (standing S ctx d1) s1 → Active s1 z → Touches S ctx cover d1 s1 A z → S.reaches A z := by
    rintro d1 s1 grouped active (reached | ⟨y, inside, held⟩)
    · exact reached
    · exact absurd inside (grouped.done z y active (held.imp And.left And.left))
  induction leads with
  | refl => exact ended (grouped _ _ (.refl _ _)) active touches
  | @step d _ s middle _ unit keys running fired _ ih =>
    by_cases now : Active s z
    · exact ended (grouped _ _ (.refl _ _)) now touches
    · exact ih active (fun _ _ leads => grouped _ _ (.step running fired leads)) (fun leads => carries (.step running fired leads))
        (carries (.refl _ _) running fired now touches)

/-- **What a unit owes a group it leaves is said of its own step**: the place that stays touches the group after it. -/
theorem leaves_of_touch (held : (standing S ctx d).Held s z) (arrives : Active s z → S.reaches A z → cover s A z)
    (grouped : ∀ d1 s1, Leads ctx d s d1 s1 → Grouped (standing S ctx d1) s1)
    (carries : ∀ {d1 s1 unit keys after}, Leads ctx d s d1 s1 → s1.status = .running → fire Registry.hooks ctx d1 unit s1 = some (.ok (keys, after)) → ¬ Active s1 z →
      Touches S ctx cover d1 s1 A z → Touches S ctx cover unit.draining after A z)
    (touches : Touches S ctx cover d s A z) : (standing S ctx d).Covers cover s A z := by
  by_cases active : Active s z
  · exact .inl ⟨active, arrives active (reaches_end (.refl _ _) active grouped carries touches)⟩
  · obtain ⟨_, _, _, leads, ends⟩ := held.resolve_left active
    exact .inr ⟨active, reaches_end leads ends grouped carries touches⟩

/-- What a group's accounts cover they cover until it ends, and its end. -/
theorem standing_kept (arrives : Active after z → S.reaches A z → cover after A z) (stands : Active s z → cover s A z → Active after z ∧ cover after A z)
    (covered : (standing S ctx d).Covers cover s A z) : (standing S ctx d').Covers cover after A z := by
  rcases covered with ⟨active, covered⟩ | ⟨_, reached⟩
  · exact .inl (stands active covered)
  · by_cases active : Active after z
    · exact .inl ⟨active, arrives active reached⟩
    · exact .inr ⟨active, reached⟩

end Kernel.Proofs.Concurrency.Equal
