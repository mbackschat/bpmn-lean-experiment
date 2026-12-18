module

public import Kernel.Proofs.Concurrency.EqualFanned
import all Kernel.State
import all Kernel.Step.Order

/-! # Spike: one unit beside the groups some schedule still ends

`Step` is what one unit owes, said of its two states alone, and `Step.turn` gives the ghost's obligation for the groups that are coming. A
Multi-Instance finish beside a member that raises is its case `raise_step`: the raise queues the catcher outside the body and the thrower's
completion inside it, so the place that stays in the body is the completion's, and nothing is said of how the body ends. -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal

open Kernel Kernel.Step Kernel.Laws.State Kernel.Laws.Step Kernel.Proofs.Concurrency.Ghost Kernel.Proofs.Concurrency.Paired

variable {ctx : Ctx} {g : Lineage ctx.program} {S : GroupSites} {cover : State → Laws.Flow.Account → Item → Prop} {s after : State} {x y z p : Item} {fans : Fans ctx.program}
  {d : Option UnitKey} {unit : ClosureUnit} {keys : List UnitKey} {A : Laws.Flow.Account}

/-- An account that touches the group `z` touches it after every unit that does not end it. -/
def Carried (S : GroupSites) (ctx : Ctx) (cover : State → Laws.Flow.Account → Item → Prop) (d : Option UnitKey) (s : State) (A : Laws.Flow.Account) (z : Item) : Prop :=
  ∀ {d1 s1 unit keys after}, Leads ctx d s d1 s1 → s1.status = .running → fire Registry.hooks ctx d1 unit s1 = some (.ok (keys, after)) → ¬ Active s1 z →
    Touches S ctx cover d1 s1 A z → Touches S ctx cover unit.draining after A z

/-- The account covers the item, or touches the open group and keeps touching it. -/
def Nears (S : GroupSites) (ctx : Ctx) (cover : State → Laws.Flow.Account → Item → Prop) (d : Option UnitKey) (s : State) (A : Laws.Flow.Account) (x : Item) : Prop :=
  (Active s x ∧ cover s A x) ∨ (¬ Active s x ∧ Touches S ctx cover d s A x ∧ Carried S ctx cover d s A x)

theorem Nears.covers (nears : Nears S ctx cover d s A x) (held : (standing S ctx d).Held s x) (grouped : ∀ d1 s1, Leads ctx d s d1 s1 → Grouped (standing S ctx d1) s1) :
    (standing S ctx d).Covers cover s A x := by
  rcases nears with live | ⟨rests, touches, carried⟩
  · exact .inl live
  · exact leaves_of_touch held (fun active => absurd active rests) grouped carried touches

/-- **What every unit leaves as it was, whatever its shape** (the derived fields, one record for every unit kind): the consumed item is spent;
what is live or open after was, ends a group that was open, or is new; only an idle check made busy again stops being live while its group stays
open; what stays keeps its cover; a group's end that becomes live is covered by the accounts that reach it; what lies in a group, both held
after, still does; and an idle check's cover is the accounts that reach its end. -/
structure Kept (S : GroupSites) (cover : State → Laws.Flow.Account → Item → Prop) (unit : ClosureUnit) (s after : State) (p : Item) (New : Item → Prop) : Prop where
  spent : Active s p ∧ ¬ Active after p ∧ ¬ S.open_ after p
  lives : ∀ y, Active after y → Active s y ∨ (Ends y ∧ S.open_ s y) ∨ New y
  opens : ∀ z, S.open_ after z → S.open_ s z ∨ New z
  over : ∀ z, Active s z → ¬ Active after z → (¬ Ends z ∨ ∃ key, z = .signal key) → ¬ S.open_ after z
  covered : ∀ y account, Active s y → Active after y → cover s account y → cover after account y
  arrives : ∀ z account, S.open_ s z → Active after z → S.reaches account z → cover after account z
  inside : ∀ x z, (standing S ctx unit.draining).Held after x → (standing S ctx unit.draining).Held after z → S.within s x z → S.within after x z
  idles : ∀ scope account, cover s account (.idle scope) → S.reaches account (.idle scope)

theorem signal_ends (key : UnitKey) : ¬ Ends (.signal key) ∨ ∃ other, Item.signal key = .signal other := .inr ⟨key, rfl⟩

theorem token_ends (key : UnitKey) : ¬ Ends (.token key) ∨ ∃ other, Item.token key = .signal other := .inl id

/-- **What one unit owes the ghost, said of its step**: what it leaves, `New`, each with its branch; what stays, covered as it was; and, where
something leaves a group the unit ran in, the branch of a place that still touches the group. -/
structure Step (S : GroupSites) (cover : State → Laws.Flow.Account → Item → Prop) (fans : Fans ctx.program) (d : Option UnitKey) (unit : ClosureUnit)
    (s after : State) (p : Item) (g : Lineage ctx.program) (New : Item → Prop) (branch : Item → Branch ctx.program) : Prop where
  kept : Kept (ctx := ctx) S cover unit s after p New
  fresh : ∀ y, New y → (standing S ctx unit.draining).Held after y → (Active after y ∧ ¬ Ends y ∧ fans.ext d unit s after y = [branch y]) ∨ (Ends y ∧ fans.own d unit s after [branch y])
  mates : ∀ x z (spot : Spot ctx.program), New x → Mates s p z → spot.a.Sibling spot.b → spot.a.Ordered spot.b → At (cover s) g p spot → At (cover s) g z spot.swap → ¬ (standing S ctx unit.draining).Held after z
  -- What is new.
  siblings : ∀ x y, New x → New y → (standing S ctx unit.draining).Clear after x y → (branch x).Sibling (branch y) ∧ ((branch x).Ordered (branch y) → Mates after x y)
  arms : ∀ x y, New x → New y → (standing S ctx unit.draining).Clear after x y → Nears S ctx cover unit.draining after ((branch x).against (branch y)) x
  lies : ∀ x account, New x → cover s account p → Nears S ctx cover unit.draining after account x
  leaves : ∀ x z, New x → Coming S ctx d s z → (standing S ctx unit.draining).Held after z → S.within s z p → ¬ S.within after z x → ∃ stays,
    (fans.own d unit s after [stays] ∧ stays.Sibling (branch x) ∧ ¬ stays.Ordered (branch x)) ∧
      Nears S ctx cover unit.draining after (stays.against (branch x)) z ∧ Nears S ctx cover unit.draining after ((branch x).against stays) x

/-- **A unit's step is the ghost's obligation**, whichever groups are open. -/
theorem Step.turn {New : Item → Prop} {branch : Item → Branch ctx.program} (step : Step S cover fans d unit s after p g New branch) (running : s.status = .running)
    (fired : fire Registry.hooks ctx d unit s = some (.ok (keys, after))) (grouped : ∀ d1 s1, Leads ctx d s d1 s1 → Grouped (standing S ctx d1) s1) :
    Turn (standing S ctx d) (standing S ctx unit.draining) cover fans d unit s after p g := by
  have later : ∀ d1 s1, Leads ctx unit.draining after d1 s1 → Grouped (standing S ctx d1) s1 := fun _ _ leads => grouped _ _ (.step running fired leads)
  have before : ∀ {z}, Ends z → S.open_ s z → (standing S ctx unit.draining).Held after z → (standing S ctx d).Held s z := fun {z} ends open_ held =>
    Classical.byCases .inl fun rests => .inr (.before running fired ends open_ rests held)
  have lives : ∀ y, (standing S ctx unit.draining).Held after y → (standing S ctx d).Held s y ∨ New y := by
    rintro y (active | coming)
    · rcases step.kept.lives y active with was | ⟨ends, open_⟩ | new
      · exact .inl (.inl was)
      · exact .inl (before ends open_ (.inl active))
      · exact .inr new
    · rcases step.kept.opens y coming.1.2.1 with open_ | new
      · exact .inl (before coming.1.1 open_ (.inr coming))
      · exact .inr new
  have stays : ∀ y, Active s y → (standing S ctx unit.draining).Held after y → (¬ Ends y ∨ ∃ key, y = .signal key) → Active after y :=
    fun y was held plain => Classical.byContradiction fun gone => step.kept.over y was gone plain (held.resolve_left gone).1.2.1
  have kept : ∀ y account, (standing S ctx d).Held s y → (standing S ctx unit.draining).Held after y → (standing S ctx d).Covers cover s account y →
      (standing S ctx unit.draining).Covers cover after account y := by
    rintro y account was held (⟨active, covered⟩ | ⟨rests, reached⟩)
    · by_cases active' : Active after y
      · exact .inl ⟨active', step.kept.covered y account active active' covered⟩
      · cases y with
        | idle scope => exact .inr ⟨active', step.kept.idles scope account covered⟩
        | signal key => exact absurd (stays _ active held (signal_ends key)) active'
        | token key => exact absurd (stays _ active held (token_ends key)) active'
        | parked occurrence => exact (active : False).elim
    · by_cases active : Active after y
      · exact .inl ⟨active, step.kept.arrives y account (was.resolve_left rests).1.2.1 active reached⟩
      · exact .inr ⟨active, reached⟩
  exact Fanned.turn (New := fun y => New y ∧ ¬ (standing S ctx d).Held s y ∧ (standing S ctx unit.draining).Held after y) (branch := branch) (grouped _ _ (.refl _ _)) {
    consumed := ⟨step.kept.spent.1, fun held => held.elim step.kept.spent.2.1 fun coming => step.kept.spent.2.2 coming.1.2.1⟩
    lives := fun y held => Classical.byCases .inl fun was => .inr ⟨(lives y held).resolve_left was, was, held⟩
    stays := fun y was held plain => stays y was held plain
    kept := kept
    clear := fun x y _ _ heldX heldY clear => ⟨clear.1, fun within => clear.2.1 (step.kept.inside x y heldX heldY within),
      fun within => clear.2.2 (step.kept.inside y x heldY heldX within)⟩
    mates := fun x z spot new => step.mates x z spot ((lives x new.2).resolve_left new.1)
    born := fun y new => ⟨new.2.2, step.fresh y new.1 new.2.2⟩
    siblings := fun x y new new' clear => step.siblings x y new.1 new'.1 clear
    arms := fun x y new new' clear => (step.arms x y new.1 new'.1 clear).covers new.2.2 later
    lies := fun x account new covered => (step.lies x account new.1 covered).covers new.2.2 later
    leaves := fun x z new owed held inside outside => by
      obtain ⟨stays, place, nears, nears'⟩ := step.leaves x z new.1 owed held inside outside
      exact ⟨stays, place, nears.covers held later, nears'.covers new.2.2 later⟩ }

/-! ## The two shapes of a unit that leaves no group -/

/-- **What a unit that stays in every group it runs in owes.** -/
structure Stays (S : GroupSites) (cover : State → Laws.Flow.Account → Item → Prop) (d : Option UnitKey) (unit : ClosureUnit) (s after : State) (p : Item) (New : Item → Prop) : Prop where
  kept : Kept (ctx := ctx) S cover unit s after p New
  alone : ∀ x z, New x → ¬ Mates s p z
  lies : ∀ x account, New x → cover s account p → Nears S ctx cover unit.draining after account x
  place : ∀ x z, New x → Coming S ctx d s z → S.within s z p → S.within after z x

/-- The branch of a unit that does not fan out: it has no sibling that is not ordered, so it claims nothing. -/
def serial (program : Program) (origin : UnitKey) : Branch program where
  fan := { mechanism := .split, tags := fun _ => True, arm := fun _ _ => Ghost.Account.none, ordered := fun _ _ => True, pairs := fun _ _ _ _ _ unordered _ => absurd trivial unordered }
  origin := origin
  tag := .continuation
  queued := trivial

/-- **A unit that goes on in one place, or ends the group it was the last in, adds no branch**: a token's unit, a completion, an idle check, the
finish itself. What it leaves lies one in the other, a Scope it enters and the token in it. -/
theorem Stays.lone {New : Item → Prop} {own : Branch ctx.program} (stays : Stays (ctx := ctx) S cover d unit s after p New)
    (one : ∀ x y, New x → New y → ¬ (standing S ctx unit.draining).Clear after x y)
    (ext : ∀ y, New y → (standing S ctx unit.draining).Held after y → (Active after y ∧ ¬ Ends y ∧ fans.ext d unit s after y = [own]) ∨ (Ends y ∧ fans.own d unit s after [own])) :
    Step S cover fans d unit s after p g New fun _ => own where
  kept := stays.kept
  fresh := ext
  mates := fun x z _ new mates => absurd mates (stays.alone x z new)
  siblings := fun x y new new' clear => absurd clear (one x y new new')
  arms := fun x y new new' clear => absurd clear (one x y new new')
  lies := stays.lies
  leaves := fun x z new coming _ inside outside => absurd (stays.place x z new coming inside) outside

/-- **A unit that fans out within its place**: a split, an instance begun beside another, two handlers, each with the groups it opens. -/
theorem Stays.fan {New : Item → Prop} {fan : FanOut ctx.program} {origin : UnitKey} {tag : Item → Tag} (stays : Stays (ctx := ctx) S cover d unit s after p New)
    (tags : ∀ y, fan.tags (tag y)) (ext : ∀ y, New y → (standing S ctx unit.draining).Held after y → (Active after y ∧ ¬ Ends y ∧ fans.ext d unit s after y = [⟨fan, origin, tag y, tags y⟩]) ∨
      (Ends y ∧ fans.own d unit s after [⟨fan, origin, tag y, tags y⟩]))
    (apart : ∀ x y, New x → New y → (standing S ctx unit.draining).Clear after x y → tag x ≠ tag y ∧ ¬ fan.ordered (tag x) (tag y))
    (arms : ∀ x y, New x → New y → (standing S ctx unit.draining).Clear after x y → Nears S ctx cover unit.draining after (fan.arm (tag x) (tag y)) x) :
    Step S cover fans d unit s after p g New fun y => ⟨fan, origin, tag y, tags y⟩ where
  kept := stays.kept
  fresh := ext
  mates := fun x z _ new mates => absurd mates (stays.alone x z new)
  siblings := fun x y new new' clear => ⟨⟨rfl, rfl, (apart x y new new' clear).1⟩, fun ordered => absurd ordered fun ordered => ordered.elim (apart x y new new' clear).2 (apart y x new' new clear.symm).2⟩
  arms := arms
  lies := stays.lies
  leaves := fun x z new coming _ inside outside => absurd (stays.place x z new coming inside) outside

/-! ## A closure whose units each owe their step -/

section Closure

variable {first : RunLog} {start : State} {base : Rule ctx.program}

theorem Leads.trans {d d' d'' : Option UnitKey} {a b c : State} (one : Leads ctx d a d' b) (two : Leads ctx d' b d'' c) : Leads ctx d a d'' c := by
  induction one with
  | refl => exact two
  | step running fired _ ih => exact .step running fired (ih two)

theorem leads_of_reaches {d d' : Option UnitKey} {log log' : RunLog} {a b : State} (reaches : Kernel.Proofs.Concurrency.Reaches Registry.hooks ctx d log a d' log' b) : Leads ctx d a d' b := by
  induction reaches with
  | refl => exact .refl _ _
  | step running fired _ ih => exact .step running fired ih

/-- What lies in an open or live group is over once the group's end is live. -/
def Lapsed (S : GroupSites) (ctx : Ctx) (start : State) : Prop :=
  ∀ d s, Leads ctx none start d s → ∀ x y, Active s x → Active s y ∨ S.open_ s y → ¬ S.within s x y

theorem Lapsed.grouped (lapsed : Lapsed S ctx start) (leads : Leads ctx none start d s) : Grouped (standing S ctx d) s :=
  ⟨fun _ coming => coming.1.1, fun x y active held => lapsed d s leads x y active (held.imp id fun coming => coming.1.2.1)⟩

/-- **The ghost's obligations of a whole closure from each unit's step**, so `drains`, `free` and `started` with it (`supplied_of_turns`,
`Turns.free`, `Turns.started`): a closure that splits, raises out of a Multi-Instance body and finishes it, and one that does neither, alike. -/
theorem turns_of_steps (lapsed : Lapsed S ctx start) (begins : Partings (standing S ctx none) cover start ((gathered fans base).start start))
    (steps : ∀ {d log s g unit keys after p}, Derived Registry.hooks ctx (gathered fans base) none first start ((gathered fans base).start start) d log s g → s.status = .running → fire Registry.hooks ctx d unit s = some (.ok (keys, after)) →
      itemOf unit = some p → ∃ New branch, Step S cover fans d unit s after p g New branch)
    (rests : ∀ {d log s g unit keys after}, Derived Registry.hooks ctx (gathered fans base) none first start ((gathered fans base).start start) d log s g → s.status = .running → fire Registry.hooks ctx d unit s = some (.ok (keys, after)) → itemOf unit = none →
      Partings (standing S ctx d) cover s g → Partings (standing S ctx unit.draining) cover after (base.rest unit s after g)) :
    Turns ctx (standing S ctx) cover fans base first start where
  grouped := fun derived => lapsed.grouped (leads_of_reaches derived.reaches)
  begins := begins
  turn := fun derived running fired named => by
    have leads := leads_of_reaches derived.reaches
    obtain ⟨_, _, step⟩ := steps derived running fired named
    exact step.turn running fired fun _ _ more => lapsed.grouped (leads.trans more)
  rests := fun derived running fired named => rests derived running fired named

end Closure

/-! ## A member that raises, beside the finish of its body -/

/-- **What a raise leaves**: the catcher's signal outside the body, and behind it the thrower's completion where the thrower stood. -/
structure Raised (S : GroupSites) (cover : State → Laws.Flow.Account → Item → Prop) (fans : Fans ctx.program) (d : Option UnitKey) (s after : State) (u : UnitKey)
    (fan : FanOut ctx.program) (catcher : Tag) : Prop where
  spent : Active s (.signal u) ∧ ¬ Active after (.signal u) ∧ ¬ S.open_ after (.signal u)
  caught : Active after (.signal (u.signalUnit 0))
  completes : Active after (.signal (u.signalUnit 1))
  plain : ¬ Ends (.signal (u.signalUnit 0)) ∧ ¬ Ends (.signal (u.signalUnit 1))
  lives : ∀ y, Active after y → Active s y ∨ y = .signal (u.signalUnit 0) ∨ y = .signal (u.signalUnit 1)
  opens : ∀ z, S.open_ after z → S.open_ s z
  over : ∀ z, Active s z → ¬ Active after z → (¬ Ends z ∨ ∃ key, z = .signal key) → ¬ S.open_ after z
  covered : ∀ y account, Active s y → Active after y → cover s account y → cover after account y
  arrives : ∀ z account, S.open_ s z → Active after z → S.reaches account z → cover after account z
  inside : ∀ x z, (standing S ctx (some (batchOf u))).Held after x → (standing S ctx (some (batchOf u))).Held after z → S.within s x z → S.within after x z
  idles : ∀ scope account, cover s account (.idle scope) → S.reaches account (.idle scope)
  alone : ∀ z, ¬ Mates s (.signal u) z
  tags : fan.tags .continuation ∧ fan.tags catcher ∧ catcher ≠ .continuation
  unordered : ¬ fan.ordered .continuation catcher ∧ ¬ fan.ordered catcher .continuation
  catches : cover after (fan.arm catcher .continuation) (.signal (u.signalUnit 0))
  continues : cover after (fan.arm .continuation catcher) (.signal (u.signalUnit 1))
  lies : ∀ account, cover s account (.signal u) → cover after account (.signal (u.signalUnit 0)) ∧ cover after account (.signal (u.signalUnit 1))
  stands : ∀ z, S.within s z (.signal u) → S.within after z (.signal (u.signalUnit 1))
  -- The thrower's continuation runs on to the end of each group it stands in.
  runs : ∀ z, Coming S ctx d s z → S.within s z (.signal u) → Carried S ctx cover (some (batchOf u)) after (fan.arm .continuation catcher) z

theorem raised_apart (u : UnitKey) : Item.signal (u.signalUnit 0) ≠ .signal (u.signalUnit 1) := fun same => by
  have := congrArg UnitKey.path (Item.signal.inj same)
  simp [UnitKey.signalUnit, UnitKey.push] at this

open Classical in
/-- **The birth at a raise beside the finish of every group the thrower stands in**, whichever of them still ends and whenever: the body's finish
parts from the catcher at the raise, since the thrower's completion lies in the body and covers it until its end. -/
theorem raise_step {u : UnitKey} {fan : FanOut ctx.program} {catcher : Tag} (raised : Raised S cover fans d s after u fan catcher)
    (ext : fans.ext d (.signal u) s after (.signal (u.signalUnit 0)) = [⟨fan, u, catcher, raised.tags.2.1⟩] ∧
      fans.ext d (.signal u) s after (.signal (u.signalUnit 1)) = [⟨fan, u, .continuation, raised.tags.1⟩])
    (own : fans.own d (.signal u) s after [⟨fan, u, .continuation, raised.tags.1⟩]) :
    Step S cover fans d (.signal u) s after (.signal u) g (fun y => y = .signal (u.signalUnit 0) ∨ y = .signal (u.signalUnit 1))
      (fun y => if y = .signal (u.signalUnit 0) then ⟨fan, u, catcher, raised.tags.2.1⟩ else ⟨fan, u, .continuation, raised.tags.1⟩) := by
  have apart := raised_apart u
  have sibling : Branch.Sibling (program := ctx.program) ⟨fan, u, .continuation, raised.tags.1⟩ ⟨fan, u, catcher, raised.tags.2.1⟩ := ⟨rfl, rfl, Ne.symm raised.tags.2.2⟩
  have unordered : ¬ Branch.Ordered (program := ctx.program) ⟨fan, u, .continuation, raised.tags.1⟩ ⟨fan, u, catcher, raised.tags.2.1⟩ :=
    fun ordered => ordered.elim raised.unordered.1 raised.unordered.2
  exact {
    kept :=
      { spent := raised.spent, lives := fun y active => (raised.lives y active).imp id .inr, opens := fun z open_ => .inl (raised.opens z open_),
        over := raised.over, covered := raised.covered, arrives := raised.arrives, inside := raised.inside, idles := raised.idles }
    fresh := by
      rintro y (rfl | rfl) _
      · exact .inl ⟨raised.caught, raised.plain.1, by rw [if_pos rfl]; exact ext.1⟩
      · exact .inl ⟨raised.completes, raised.plain.2, by rw [if_neg (Ne.symm apart)]; exact ext.2⟩
    mates := fun _ z _ _ mates => absurd mates (raised.alone z)
    siblings := by
      rintro x y (rfl | rfl) (rfl | rfl) clear
      · exact absurd rfl clear.1
      · rw [if_pos rfl, if_neg (Ne.symm apart)]; exact ⟨sibling.symm, fun ordered => absurd ordered (sibling.unordered unordered)⟩
      · rw [if_pos rfl, if_neg (Ne.symm apart)]; exact ⟨sibling, fun ordered => absurd ordered unordered⟩
      · exact absurd rfl clear.1
    arms := by
      rintro x y (rfl | rfl) (rfl | rfl) clear
      · exact absurd rfl clear.1
      · rw [if_pos rfl, if_neg (Ne.symm apart)]; exact .inl ⟨raised.caught, raised.catches⟩
      · rw [if_pos rfl, if_neg (Ne.symm apart)]; exact .inl ⟨raised.completes, raised.continues⟩
      · exact absurd rfl clear.1
    lies := by
      rintro x account (rfl | rfl) covered
      · exact .inl ⟨raised.caught, (raised.lies account covered).1⟩
      · exact .inl ⟨raised.completes, (raised.lies account covered).2⟩
    leaves := by
      rintro x z (rfl | rfl) coming held inside outside
      · rw [if_pos rfl]
        refine ⟨_, ⟨own, sibling, unordered⟩, ?_, .inl ⟨raised.caught, raised.catches⟩⟩
        by_cases active : Active after z
        · rcases raised.lives z active with was | rfl | rfl
          · exact absurd was coming.1.2.2
          · exact absurd coming.1.1 raised.plain.1
          · exact absurd coming.1.1 raised.plain.2
        · exact .inr ⟨active, .inr ⟨_, raised.stands z inside, .inl ⟨raised.completes, raised.continues⟩⟩, raised.runs z coming inside⟩
      · exact absurd (raised.stands z inside) outside }

end Kernel.Proofs.Concurrency.Equal
