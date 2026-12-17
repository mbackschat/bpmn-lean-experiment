module

public import Kernel.Proofs.Concurrency.EqualGroups
public import Kernel.Proofs.Concurrency.Fans

/-! # Spike: what a fan-out and a group owe the ghost

`Fanned` is what a unit that queues several items owes, whichever mechanism queued them, and `Turn` follows. An open group is covered by the
accounts that touch it: that cover something live in it, or reach the end of a group open in it. So what a unit owes a group it runs in is
said of the unit's own step, and no walk is followed to the group's end. -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal

open Kernel Kernel.Step Kernel.Laws.State Kernel.Laws.Step Kernel.Proofs.Concurrency.Ghost Kernel.Proofs.Concurrency.Paired

variable {ctx : Ctx} {G G' : Groups} {cover : State → Laws.Flow.Account → Item → Prop} {s after : State} {x y z p : Item} {fans : Fans ctx.program}
  {d : Option UnitKey} {unit : ClosureUnit}

/-! ## A fan-out -/

/-- **What a unit that leaves the items `New` owes**, a group it opens among them: each its branch, two of them, neither in the other, siblings whose
accounts against each other cover them; and where one leaves a group the unit ran in, the unit's own place, which stays, parts from it. -/
structure Fanned (G G' : Groups) (cover : State → Laws.Flow.Account → Item → Prop) (fans : Fans ctx.program) (d : Option UnitKey) (unit : ClosureUnit)
    (s after : State) (p : Item) (New : Item → Prop) (branch : Item → Branch ctx.program) (own : Branch ctx.program) : Prop where
  consumed : Active s p ∧ ¬ G'.Held after p
  lives : ∀ y, G'.Held after y → G.Held s y ∨ New y
  stays : ∀ y, Active s y → G'.Held after y → ¬ Ends y ∨ (∃ key, y = .signal key) → Active after y
  kept : ∀ y account, G.Held s y → G'.Held after y → G.Covers cover s account y → G'.Covers cover after account y
  clear : ∀ x y, G.Held s x → G.Held s y → G'.Held after x → G'.Held after y → G'.Clear after x y → G.Clear s x y
  mates : ∀ z (a b : Branch ctx.program), Mates s p z → a.Sibling b → a.Ordered b → cover s (a.against b) p → cover s (b.against a) z → ¬ G'.Held after z
  born : ∀ y, New y → G'.Held after y ∧ ((Active after y ∧ ¬ Ends y ∧ fans.ext d unit s after y = [branch y]) ∨ (Ends y ∧ fans.own d unit s after [branch y]))
  silent : fans.own d unit s after [own]
  siblings : ∀ x y, New x → New y → G'.Clear after x y → (branch x).Sibling (branch y) ∧ ((branch x).Ordered (branch y) → Mates after x y)
  arms : ∀ x y, New x → New y → G'.Clear after x y → G'.Covers cover after ((branch x).against (branch y)) x
  lies : ∀ x account, New x → cover s account p → G'.Covers cover after account x
  leaves : ∀ x z, New x → G.owed s z → G'.Held after z → G.within s z p → ¬ G'.within after z x →
    (own.Sibling (branch x) ∧ ¬ own.Ordered (branch x)) ∧ G'.Covers cover after (own.against (branch x)) z ∧ G'.Covers cover after ((branch x).against own) x

theorem Fanned.tail {New : Item → Prop} {branch : Item → Branch ctx.program} {own : Branch ctx.program} (fanned : Fanned G G' cover fans d unit s after p New branch own)
    (born : New x) (new : ¬ G.Held s x) : Tail fans d unit s after x [branch x] := by
  rcases (fanned.born x born).2 with ⟨active, unended, ext⟩ | ⟨ends, goes⟩
  · rw [← ext]; exact .queued active (fun was => new (.inl was)) unended
  · exact .ended (fun both => both.2.elim (fun was => new (.inl was)) fun not => not ends) goes

/-- **A fan-out's unit owes the ghost no more.** -/
theorem Fanned.turn {New : Item → Prop} {branch : Item → Branch ctx.program} {own : Branch ctx.program} (grouped : Grouped G s)
    (fanned : Fanned G G' cover fans d unit s after p New branch own) : Turn G G' cover fans d unit s after p where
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
      obtain ⟨⟨sibling, unordered⟩, coverZ, coverX⟩ := fanned.leaves x z born owed stays inside clear.2.2
      have ends := grouped.ends z owed
      refine .inr ⟨ends, rests, branch x, own, [], [], ?_, ?_, sibling.symm, fun ordered => absurd ordered (sibling.unordered unordered), coverX, coverZ⟩
      · exact fanned.tail born new
      · exact .ended (fun both => both.2.elim rests fun not => not ends) fanned.silent
    · exact .inl ⟨fun same => fanned.consumed.2 (same ▸ stays), holds, inside⟩
  forks x y new held new' held' clear := by
    have born := (fanned.lives x held).resolve_left new
    have born' := (fanned.lives y held').resolve_left new'
    obtain ⟨sibling, mates⟩ := fanned.siblings x y born born' clear
    refine ⟨branch x, branch y, [], [], fanned.tail born new, fanned.tail born' new', sibling, mates, fanned.arms x y born born' clear, fanned.arms y x born' born clear.symm⟩

/-! ## A group and its members -/

/-- An account touches the group `z`: it covers something live in it, or reaches the end of a group open in it or of `z` itself. -/
def Touches (owed : State → Item → Prop) (within : State → Item → Item → Prop) (cover : State → Laws.Flow.Account → Item → Prop) (reaches : Laws.Flow.Account → Item → Prop)
    (s : State) (account : Laws.Flow.Account) (z : Item) : Prop :=
  (owed s z ∧ reaches account z) ∨ ∃ y, within s z y ∧ ((Active s y ∧ cover s account y) ∨ (owed s y ∧ reaches account y))

/-- The groups whose accounts are those that touch them. -/
def touching (owed : State → Item → Prop) (within : State → Item → Item → Prop) (cover : State → Laws.Flow.Account → Item → Prop)
    (reaches : Laws.Flow.Account → Item → Prop) : Groups := { owed, within, covers := Touches owed within cover reaches }

section Member

variable {owed : State → Item → Prop} {within : State → Item → Item → Prop} {reaches : Laws.Flow.Account → Item → Prop}

/-- **What the step of a unit owes the groups it runs in**, each said of the step alone: the unit's account reaches what the unit leaves in the
innermost group, or that group's end; nothing else in a group goes; a group's end is covered where it is reached; and the last to end in a group
ends it. -/
structure Member (owed : State → Item → Prop) (within : State → Item → Item → Prop) (cover : State → Laws.Flow.Account → Item → Prop)
    (reaches : Laws.Flow.Account → Item → Prop) (s after : State) (p : Item) : Prop where
  running : ¬ owed s p
  heirs : ∀ z account, owed after z → within s z p → cover s account p → Touches owed within cover reaches after account z
  spares : ∀ z y, owed after z → within s z y → y ≠ p → (Active s y ∨ owed s y) → within after z y ∧ (Active after y ∨ owed after y)
  stands : ∀ y account, y ≠ p → Active s y → Active after y → cover s account y → cover after account y
  ends : ∀ y account, owed s y → Active after y → reaches account y → cover after account y
  last : ∀ z y account, owed s z → Active after z → within s z y → (Active s y ∧ cover s account y) ∨ (owed s y ∧ reaches account y) → cover after account z
  once : ∀ y, Active s y → ¬ Active after y → ¬ owed after y

/-- **The accounts that touch a group touch it until it ends, and cover its end**: the finish of a Multi-Instance body beside each member, the
completion of a Scope and of a called process, and a compensation's readiness alike. -/
theorem Member.kept (member : Member owed within cover reaches s after p) (consumed : ¬ Active after p ∧ ¬ owed after p) {y : Item} {account : Laws.Flow.Account}
    (held : (touching owed within cover reaches).Held s y) (held' : (touching owed within cover reaches).Held after y)
    (covered : (touching owed within cover reaches).Covers cover s account y) : (touching owed within cover reaches).Covers cover after account y := by
  have apart : y ≠ p := fun same => held'.elim (fun active => consumed.1 (same ▸ active)) fun owed => consumed.2 (same ▸ owed)
  have moves : ∀ w, w ≠ p → (Active after w ∨ owed after w) → (Active s w ∧ cover s account w) ∨ (owed s w ∧ reaches account w) → (Active after w ∧ cover after account w) ∨ (owed after w ∧ reaches account w) := by
    rintro w apart (active | open_) (⟨was, covered⟩ | ⟨was, reached⟩)
    · exact .inl ⟨active, member.stands w account apart was active covered⟩
    · exact .inl ⟨active, member.ends w account was active reached⟩
    · by_cases active : Active after w
      · exact .inl ⟨active, member.stands w account apart was active covered⟩
      · exact absurd open_ (member.once w was active)
    · exact .inr ⟨open_, reached⟩
  rcases covered with ⟨active, covered⟩ | ⟨rests, touches⟩
  · rcases moves y apart held' (.inl ⟨active, covered⟩) with now | ⟨open_, _⟩
    · exact .inl now
    · by_cases still : Active after y
      · exact .inl ⟨still, member.stands y account apart active still covered⟩
      · exact absurd open_ (member.once y active still)
  · by_cases active : Active after y
    · refine .inl ⟨active, ?_⟩
      rcases touches with ⟨open_, reached⟩ | ⟨w, inside, holds⟩
      · exact member.ends y account open_ active reached
      · exact member.last y w account (held.resolve_left rests) active inside holds
    · refine .inr ⟨active, ?_⟩
      have open_ := held'.resolve_left active
      rcases touches with ⟨_, reached⟩ | ⟨w, inside, holds⟩
      · exact .inl ⟨open_, reached⟩
      · by_cases same : w = p
        · subst same
          rcases holds with ⟨_, covered⟩ | ⟨open', reached⟩
          · exact member.heirs y account open_ inside covered
          · exact absurd open' member.running
        · obtain ⟨inside', held⟩ := member.spares y w open_ inside same (holds.imp And.left And.left)
          exact .inr ⟨w, inside', moves w same held holds⟩

end Member

end Kernel.Proofs.Concurrency.Equal
