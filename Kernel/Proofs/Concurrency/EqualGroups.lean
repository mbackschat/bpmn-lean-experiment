module

public import Kernel.Proofs.Concurrency.EqualPaired
import all Kernel.State
import all Kernel.Step.Order

/-! # Spike: the ghost rule of groups

A signal or an idle check that ends a group (a Scope's occurrence, a body's instances, a compensation run) descends from every unit that
ended inside it, so no one parent places it. The ghost therefore holds an open group as it holds a live item, from the moment the group
opens: the group has the lineages the closure has recorded so far, and parts from every item outside it. What is live at the end inherits
that parting. The branch a unit itself goes on with is recorded too where nothing is queued on it, as by a completion that writes and ends:
the group it ends in parts there from what the write wakes. -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal

open Kernel Kernel.Step Kernel.Laws.State Kernel.Laws.Step Kernel.Proofs.Concurrency.Ghost Kernel.Proofs.Concurrency.Paired

/-! ## The rule -/

/-- The items a group ends in. -/
def Ends : Item → Prop
  | .idle _ => True
  | .signal key => GroupKey key
  | .token _ | .parked _ => False

/-- What the mechanisms say of one unit: the branch each item it queues is, and the branch the unit's own place goes on with, queued or not. -/
structure Fans (program : Program) where
  ext : Option UnitKey → ClosureUnit → State → State → Item → List (Branch program)
  own : Option UnitKey → ClosureUnit → State → State → List (Branch program) → Prop
  goes : ∀ d unit s after, ∃ tail, own d unit s after tail

/-- **The rule**: an item a unit queues takes its parent's lineages and its branch; whatever is not live, and what ends a group when it
becomes live, takes every lineage recorded. -/
def gathered {program : Program} (fans : Fans program) (start : State → Lineage program) (rest : ClosureUnit → State → State → Lineage program → Lineage program) : Rule program where
  start := start
  birth d unit s after g := {
    born := fun y => Active after y ∧ ¬ Active s y ∧ ¬ Ends y
    keep := fun _ l => l.length
    ext := fans.ext d unit s after
    rerooted := fun y => ¬ (Active after y ∧ (Active s y ∨ ¬ Ends y))
    roots := fun _ l => (∃ y, g y l) ∨ ∃ p lp tail, (itemOf unit = some p ∧ g p lp) ∧ fans.own d unit s after tail ∧ l = lp ++ tail }
  rest := rest

/-! ## Groups -/

/-- The groups of a state, each named by the item it ends in: which stand, what lies in one, and the accounts that cover its end. -/
structure Groups where
  owed : State → Item → Prop
  within : State → Item → Item → Prop
  covers : State → Laws.Flow.Account → Item → Prop

variable {ctx : Ctx} {G : Groups} {cover : State → Laws.Flow.Account → Item → Prop} {s after : State} {g : Lineage ctx.program} {x y z p : Item}

def Groups.Held (G : Groups) (s : State) (x : Item) : Prop := Active s x ∨ G.owed s x

/-- Neither holds the other. -/
def Groups.Clear (G : Groups) (s : State) (x y : Item) : Prop := x ≠ y ∧ ¬ G.within s x y ∧ ¬ G.within s y x

theorem Groups.Clear.symm (clear : G.Clear s x y) : G.Clear s y x := ⟨Ne.symm clear.1, clear.2.2, clear.2.1⟩

def Groups.Covers (G : Groups) (cover : State → Laws.Flow.Account → Item → Prop) (s : State) (account : Laws.Flow.Account) (x : Item) : Prop :=
  (Active s x ∧ cover s account x) ∨ (¬ Active s x ∧ G.covers s account x)

theorem Groups.Covers.live {account : Laws.Flow.Account} (covered : G.Covers cover s account x) (active : Active s x) : cover s account x := by
  rcases covered with ⟨_, covered⟩ | ⟨not, _⟩
  · exact covered
  · exact absurd active not

/-- A group is named by an item that ends one, and is over once that item is live. -/
structure Grouped (G : Groups) (s : State) : Prop where
  ends : ∀ x, G.owed s x → Ends x
  done : ∀ x y, Active s x → G.Held s y → ¬ G.within s x y

/-- Two signals of one batch, which run in its order. -/
def Mates (s : State) (x y : Item) : Prop := Active s x ∧ Active s y ∧ ∃ batch, InBatch batch x ∧ InBatch batch y

theorem Mates.symm (mates : Mates s x y) : Mates s y x := ⟨mates.2.1, mates.1, mates.2.2.imp fun _ both => ⟨both.2, both.1⟩⟩

/-- Two items part at the spot, whose siblings only two signals of one batch may have ordered. -/
structure Met (G : Groups) (cover : State → Laws.Flow.Account → Item → Prop) (s : State) (g : Lineage ctx.program) (x y : Item) (spot : Spot ctx.program) : Prop where
  left : At (G.Covers cover s) g x spot
  right : At (G.Covers cover s) g y spot.swap
  sibling : spot.a.Sibling spot.b
  mates : spot.a.Ordered spot.b → Mates s x y

theorem Branch.Ordered.symm {program : Program} {a b : Branch program} (sibling : a.Sibling b) (ordered : a.Ordered b) : b.Ordered a := by
  obtain ⟨_, fan, _⟩ := sibling
  simp only [Branch.Ordered, ← fan] at ordered ⊢
  exact ordered.symm

theorem Met.symm {spot : Spot ctx.program} (met : Met G cover s g x y spot) : Met G cover s g y x spot.swap :=
  ⟨met.right, met.left, met.sibling.symm, fun ordered => (met.mates (Branch.Ordered.symm met.sibling.symm ordered)).symm⟩

/-- **The invariant**: any two items the ghost holds, live or open, part unless one lies in the other. -/
structure Partings (G : Groups) (cover : State → Laws.Flow.Account → Item → Prop) (s : State) (g : Lineage ctx.program) : Prop where
  rooted : ∀ x, Active s x → ∃ l, g x l
  met : ∀ x y, G.Held s x → G.Held s y → G.Clear s x y → ∃ spot, Met G cover s g x y spot

/-- What a unit's step adds to its own lineages for an item it leaves behind. -/
inductive Tail (fans : Fans ctx.program) (d : Option UnitKey) (unit : ClosureUnit) (s after : State) (x : Item) : List (Branch ctx.program) → Prop where
  | queued : Active after x → ¬ Active s x → ¬ Ends x → Tail fans d unit s after x (fans.ext d unit s after x)
  | ended {tail : List (Branch ctx.program)} : ¬ (Active after x ∧ (Active s x ∨ ¬ Ends x)) → fans.own d unit s after tail → Tail fans d unit s after x tail

/-- Two items part at the fan-out of the step that left them. -/
def Forked (G : Groups) (cover : State → Laws.Flow.Account → Item → Prop) (fans : Fans ctx.program) (d : Option UnitKey) (unit : ClosureUnit) (s after : State) (x y : Item) : Prop :=
  ∃ a b rest rest', Tail fans d unit s after x (a :: rest) ∧ Tail fans d unit s after y (b :: rest') ∧ a.Sibling b ∧ (a.Ordered b → Mates after x y) ∧
    G.Covers cover after (a.against b) x ∧ G.Covers cover after (b.against a) y

/-- **What one unit owes the ghost.** What stays keeps its accounts, what is new lies where the unit lay, and what leaves a group the unit
stood in parts from it at the unit's own fan-out. A unit that queues into its own group alone meets `outside` by the first case. -/
structure Turn (G G' : Groups) (cover : State → Laws.Flow.Account → Item → Prop) (fans : Fans ctx.program) (d : Option UnitKey) (unit : ClosureUnit) (s after : State) (p : Item) : Prop where
  consumed : Active s p ∧ ¬ G'.Held after p
  stays : ∀ x, Active s x → G'.Held after x → ¬ Ends x ∨ (∃ key, x = .signal key) → Active after x
  kept : ∀ x account, G.Held s x → G'.Held after x → G.Covers cover s account x → G'.Covers cover after account x
  lies : ∀ x account, ¬ G.Held s x → G'.Held after x → cover s account p → G'.Covers cover after account x
  clear : ∀ x y, G.Held s x → G.Held s y → G'.Held after x → G'.Held after y → G'.Clear after x y → G.Clear s x y
  outside : ∀ x z, ¬ G.Held s x → G'.Held after x → G.Held s z → G'.Held after z → G'.Clear after x z →
    G.Clear s p z ∨ (Ends z ∧ ¬ Active s z ∧ Forked G' cover fans d unit s after x z)
  mates : ∀ x z (a b : Branch ctx.program), (¬ G.Held s x ∧ G'.Held after x) → Mates s p z → a.Sibling b → a.Ordered b → cover s (a.against b) p → cover s (b.against a) z → ¬ G'.Held after z
  forks : ∀ x y, ¬ G.Held s x → G'.Held after x → ¬ G.Held s y → G'.Held after y → G'.Clear after x y → Forked G' cover fans d unit s after x y

section Step

variable {G' : Groups} {fans : Fans ctx.program} {begin_ : State → Lineage ctx.program} {rest : ClosureUnit → State → State → Lineage ctx.program → Lineage ctx.program}
  {d : Option UnitKey} {unit : ClosureUnit}

theorem next_gathered (named : itemOf unit = some p) :
    (gathered fans begin_ rest).next d unit s after g = ((gathered fans begin_ rest).birth d unit s after g).lineage g p := by simp [Rule.next, named]

/-- What the unit leaves behind has its lineages, each with the step's tail. -/
theorem tail_next (named : itemOf unit = some p) {t lp : List (Branch ctx.program)} (tail : Tail fans d unit s after x t) (inParent : g p lp) :
    (gathered fans begin_ rest).next d unit s after g x (lp ++ t) := by
  rw [next_gathered named]
  cases tail with
  | queued active fresh not => exact .inr (.inl ⟨fun re => re ⟨active, .inr not⟩, ⟨active, fresh, not⟩, lp, inParent, by simp [gathered]⟩)
  | ended re goes => exact .inl ⟨re, .inr ⟨p, lp, _, ⟨named, inParent⟩, goes, rfl⟩⟩

/-- What the ghost held and holds keeps its lineages. -/
theorem kept_next (named : itemOf unit = some p) (grouped : Grouped G s) (held : G.Held s x) {l : List (Branch ctx.program)} (inX : g x l) :
    (gathered fans begin_ rest).next d unit s after g x l := by
  rw [next_gathered named]
  by_cases stays : Active after x ∧ (Active s x ∨ ¬ Ends x)
  · have was : Active s x := held.elim id fun owed => stays.2.elim id fun not => absurd (grouped.ends x owed) not
    exact .inr (.inr ⟨fun re => re stays, fun born => born.2.1 was, inX⟩)
  · exact .inl ⟨stays, .inl ⟨x, inX⟩⟩

theorem new_tail (grouped : Grouped G' after) (new : ¬ G.Held s x) (held : G'.Held after x) : ∃ t, Tail fans d unit s after x t := by
  by_cases ends : Ends x
  · exact (fans.goes d unit s after).imp fun _ goes => .ended (fun ⟨_, either⟩ => either.elim (fun was => new (.inl was)) fun not => not ends) goes
  · exact ⟨_, .queued (held.resolve_right fun owed => ends (grouped.ends x owed)) (fun was => new (.inl was)) ends⟩

/-- A new item stands wherever the unit stood. -/
theorem new_at (turn : Turn G G' cover fans d unit s after p) (named : itemOf unit = some p) (grouped : Grouped G' after) (new : ¬ G.Held s x) (held : G'.Held after x)
    {spot : Spot ctx.program} (there : At (cover s) g p spot) : At (G'.Covers cover after) ((gathered fans begin_ rest).next d unit s after g) x spot := by
  obtain ⟨beyond, inParent, covered⟩ := there
  obtain ⟨t, tail⟩ := new_tail (fans := fans) (d := d) (unit := unit) grouped new held
  exact ⟨beyond ++ t, by simpa [List.append_assoc] using tail_next (begin_ := begin_) (rest := rest) named tail inParent, turn.lies x _ new held covered⟩

theorem kept_at (turn : Turn G G' cover fans d unit s after p) (named : itemOf unit = some p) (grouped : Grouped G s) (was : G.Held s x) (held : G'.Held after x)
    {spot : Spot ctx.program} (there : At (G.Covers cover s) g x spot) : At (G'.Covers cover after) ((gathered fans begin_ rest).next d unit s after g) x spot := by
  obtain ⟨beyond, inX, covered⟩ := there
  exact ⟨beyond, kept_next named grouped was inX, turn.kept x _ was held covered⟩

theorem At.live {spot : Spot ctx.program} (there : At (G.Covers cover s) g x spot) (active : Active s x) : At (cover s) g x spot :=
  there.imp fun _ both => ⟨both.1, both.2.live active⟩

theorem forked_met (named : itemOf unit = some p) {lp : List (Branch ctx.program)} (inParent : g p lp) (forked : Forked G' cover fans d unit s after x y) :
    ∃ spot, Met G' cover after ((gathered fans begin_ rest).next d unit s after g) x y spot := by
  obtain ⟨a, b, beyond, beyond', tail, tail', sibling, mates, covered, covered'⟩ := forked
  exact ⟨⟨lp, a, b⟩, ⟨beyond, tail_next named tail inParent, covered⟩, ⟨beyond', tail_next named tail' inParent, covered'⟩, sibling, mates⟩

/-- **One unit carries the invariant.** -/
theorem Partings.carried (partings : Partings G cover s g) (grouped : Grouped G s) (grouped' : Grouped G' after) (named : itemOf unit = some p)
    (turn : Turn G G' cover fans d unit s after p) : Partings G' cover after ((gathered fans begin_ rest).next d unit s after g) := by
  obtain ⟨lp, inParent⟩ := partings.rooted p turn.consumed.1
  have beside : ∀ x z, ¬ G.Held s x → G'.Held after x → G.Held s z → G'.Held after z → G'.Clear after x z →
      ∃ spot, Met G' cover after ((gathered fans begin_ rest).next d unit s after g) x z spot := by
    intro x z new heldX was heldZ clear
    rcases turn.outside x z new heldX was heldZ clear with apart | ⟨_, _, forked⟩
    · obtain ⟨spot, met⟩ := partings.met p z (.inl turn.consumed.1) was apart
      have there := met.left.live turn.consumed.1
      refine ⟨spot, new_at turn named grouped' new heldX there, kept_at turn named grouped was heldZ met.right, met.sibling, fun ordered => ?_⟩
      have mates := met.mates ordered
      obtain ⟨_, _, covered⟩ := there
      obtain ⟨_, _, covered'⟩ := met.right.live mates.2.1
      exact absurd heldZ (turn.mates x z _ _ ⟨new, heldX⟩ mates met.sibling ordered covered covered')
    · exact forked_met named inParent forked
  refine ⟨fun x active => ?_, fun x y heldX heldY clear => ?_⟩
  · by_cases was : G.Held s x
    · by_cases live : Active s x
      · obtain ⟨l, inX⟩ := partings.rooted x live
        exact ⟨l, kept_next named grouped was inX⟩
      · obtain ⟨_, goes⟩ := fans.goes d unit s after
        exact ⟨_, tail_next named (.ended (fun both => both.2.elim live fun not => not (grouped.ends x (was.resolve_left live))) goes) inParent⟩
    · obtain ⟨t, tail⟩ := new_tail (fans := fans) (d := d) (unit := unit) grouped' was (.inl active)
      exact ⟨_, tail_next named tail inParent⟩
  · by_cases wasX : G.Held s x <;> by_cases wasY : G.Held s y
    · obtain ⟨spot, met⟩ := partings.met x y wasX wasY (turn.clear x y wasX wasY heldX heldY clear)
      refine ⟨spot, kept_at turn named grouped wasX heldX met.left, kept_at turn named grouped wasY heldY met.right, met.sibling, fun ordered => ?_⟩
      obtain ⟨activeX, activeY, batch, inX, inY⟩ := met.mates ordered
      exact ⟨turn.stays x activeX heldX (.inr (inX.imp fun _ both => both.1)), turn.stays y activeY heldY (.inr (inY.imp fun _ both => both.1)), batch, inX, inY⟩
    · obtain ⟨spot, met⟩ := beside y x wasY heldY wasX heldX clear.symm
      exact ⟨_, met.symm⟩
    · exact beside x y wasX heldX wasY heldY clear
    · exact forked_met named inParent (turn.forks x y wasX heldX wasY heldY clear)

end Step

/-! ## Along the closure -/

section Closure

variable {G : Option UnitKey → Groups} {inv : State → Prop} {fans : Fans ctx.program} {begin_ : State → Lineage ctx.program} {rest : ClosureUnit → State → State → Lineage ctx.program → Lineage ctx.program}
  {first : RunLog} {start : State} {d : Option UnitKey} {log : RunLog}

/-- **What one closure owes the ghost rule**: its groups at every state, the invariant where it starts, and what each unit owes. -/
structure Turns (ctx : Ctx) (G : Option UnitKey → Groups) (cover : State → Laws.Flow.Account → Item → Prop) (fans : Fans ctx.program) (begin_ : State → Lineage ctx.program)
    (rest : ClosureUnit → State → State → Lineage ctx.program → Lineage ctx.program) (first : RunLog) (start : State) : Prop where
  grouped : ∀ {d log s g}, Derived Registry.hooks ctx (gathered fans begin_ rest) none first start (begin_ start) d log s g → Grouped (G d) s
  begins : Partings (G none) cover start (begin_ start)
  turn : ∀ {d log s g unit keys after p}, Derived Registry.hooks ctx (gathered fans begin_ rest) none first start (begin_ start) d log s g → s.status = .running →
    fire Registry.hooks ctx d unit s = some (.ok (keys, after)) → itemOf unit = some p → Turn (G d) (G unit.draining) cover fans d unit s after p
  rests : ∀ {d log s g unit keys after}, Derived Registry.hooks ctx (gathered fans begin_ rest) none first start (begin_ start) d log s g → s.status = .running →
    fire Registry.hooks ctx d unit s = some (.ok (keys, after)) → itemOf unit = none → Partings (G d) cover s g → Partings (G unit.draining) cover after (rest unit s after g)

/-- The invariant at every state the closure reaches. -/
theorem Turns.partings (turns : Turns ctx G cover fans begin_ rest first start)
    (derived : Derived Registry.hooks ctx (gathered fans begin_ rest) none first start (begin_ start) d log s g) : Partings (G d) cover s g := by
  suffices ∀ {d1 log1 s1 g1}, Derived Registry.hooks ctx (gathered fans begin_ rest) none first start (begin_ start) d1 log1 s1 g1 → Partings (G d1) cover s1 g1 →
      ∀ {d2 log2 s2 g2}, Derived Registry.hooks ctx (gathered fans begin_ rest) d1 log1 s1 g1 d2 log2 s2 g2 → Partings (G d2) cover s2 g2 from this (.refl _ _ _ _) turns.begins derived
  intro d1 log1 s1 g1 pre held d2 log2 s2 g2 suffix
  induction suffix with
  | refl => exact held
  | @step _ _ _ _ unit _ state _ _ _ _ running fired _ ih =>
    apply ih (pre.snoc running fired)
    cases named : itemOf unit with
    | none => simpa [Rule.next, named, gathered] using turns.rests pre running fired named held
    | some p => exact held.carried (turns.grouped pre) (turns.grouped (pre.snoc running fired)) named (turns.turn pre running fired named)

/-- Two live items are clear of each other. -/
theorem Grouped.clear {G : Groups} (grouped : Grouped G s) (activeX : Active s x) (activeY : Active s y) (apart : x ≠ y) : G.Clear s x y :=
  ⟨apart, grouped.done x y activeX (.inl activeY), grouped.done y x activeY (.inl activeX)⟩

theorem Met.parting {G : Groups} {spot : Spot ctx.program} (met : Met G cover s g x y spot) (activeX : Active s x) (activeY : Active s y) : Nonempty (Parting ctx.program (cover s) g x y) := by
  obtain ⟨beyond, inX, coverX⟩ := met.left.live activeX
  obtain ⟨beyond', inY, coverY⟩ := met.right.live activeY
  exact ⟨⟨_, _, spot.a, spot.b, inX, inY, ⟨met.sibling, spot.common, ⟨_, rfl⟩, _, rfl⟩, coverX, coverY⟩⟩

theorem Partings.holds {G : Groups} (partings : Partings G cover s g) (grouped : Grouped G s) : Holds ctx.program (Active s) (cover s) g where
  rooted := partings.rooted
  parted x y activeX activeY apart := by
    obtain ⟨_, met⟩ := partings.met x y (.inl activeX) (.inl activeY) (grouped.clear activeX activeY apart)
    exact met.parting activeX activeY

/-- **`started`**: the invariant at the start is the ghost's. -/
theorem Turns.started (turns : Turns ctx G cover fans begin_ rest first start) : StartHolds ctx cover (gathered fans begin_ rest) start :=
  ⟨turns.begins.holds (turns.grouped (.refl _ _ _ _))⟩

/-- **The rule's births are valid**, the items that end a group included. -/
theorem Turns.steps (turns : Turns ctx G cover fans begin_ rest first start) : Steps Registry.hooks ctx cover (gathered fans begin_ rest) first start where
  births d log s g unit keys after p derived running fired named _ := by
    have derived' := derived.snoc running fired
    have turn := turns.turn derived running fired named
    have partings := turns.partings derived
    have partings' := turns.partings derived'
    have grouped := turns.grouped derived
    have grouped' := turns.grouped derived'
    rw [next_gathered named] at partings'
    have fresh : ∀ {y}, ((gathered fans begin_ rest).birth d unit s after g).born y → ¬ (G d).Held s y := fun born held =>
      held.elim born.2.1 fun owed => born.2.2 (grouped.ends _ owed)
    exact {
      consumed := ⟨turn.consumed.1, fun active => turn.consumed.2 (.inl active)⟩
      survives := fun y active survives => by
        have was : Active s y := Classical.byContradiction fun not => (Classical.not_not.mp survives.1).2.elim not fun ends => survives.2 ⟨active, not, ends⟩
        exact ⟨was, fun A covered => (turn.kept y A (.inl was) (.inl active) (.inl ⟨was, covered⟩)).live active⟩
      descends := fun y _ active _ born _ a _ b covered => (turn.lies y _ (fresh born) (.inl active) covered).live active
      kept := Birth.provenance_whole _ fun _ _ _ => Nat.le_refl _
      siblings := fun y z lu activeY activeZ _ _ bornY bornZ apart _ => by
        obtain ⟨a, b, beyond, beyond', tail, tail', sibling, _, covered, covered'⟩ := turn.forks y z (fresh bornY) (.inl activeY) (fresh bornZ) (.inl activeZ) (grouped'.clear activeY activeZ apart)
        have tail_ : ∀ {x t}, ((gathered fans begin_ rest).birth d unit s after g).born x → Tail fans d unit s after x t → t = fans.ext d unit s after x := fun born tail => by
          cases tail with
          | queued => rfl
          | ended not => exact absurd ⟨born.1, .inr born.2.2⟩ not
        refine ⟨a, b, ⟨sibling, lu, ⟨beyond, ?_⟩, beyond', ?_⟩, covered.live activeY, covered'.live activeZ⟩
        · rw [tail_ bornY tail]; simp [gathered]
        · rw [tail_ bornZ tail']; simp [gathered]
      rerootRooted := fun y _ _ => (partings.rooted p turn.consumed.1).imp fun l inParent => .inl ⟨p, inParent⟩
      rerootParted := fun y z activeY activeZ _ apart => (partings'.holds grouped').parted y z activeY activeZ apart }
  rests d log s g unit keys after derived running fired named _ := by
    have partings := turns.rests derived running fired named (turns.partings derived)
    exact partings.holds (turns.grouped (derived.snoc running fired))

/-- **`free`**: two signals of two batches part at unordered siblings. -/
theorem Turns.free (turns : Turns ctx G cover fans begin_ rest first start)
    (derived : Derived Registry.hooks ctx (gathered fans begin_ rest) none first start (begin_ start) d log s g) {one other : UnitKey} (apart : one ≠ other) (inX : InBatch one x)
    (inY : InBatch other y) (activeX : Active s x) (activeY : Active s y) :
    ∃ spot : Spot ctx.program, At (cover s) g x spot ∧ At (cover s) g y spot.swap ∧ spot.a.Sibling spot.b ∧ ¬ spot.a.Ordered spot.b := by
  obtain ⟨k, rfl, same⟩ := inX
  obtain ⟨k', rfl, same'⟩ := inY
  obtain ⟨spot, met⟩ := (turns.partings derived).met _ _ (.inl activeX) (.inl activeY) ((turns.grouped derived).clear activeX activeY fun equal => by cases equal; exact apart (same.symm.trans same'))
  refine ⟨spot, met.left.live activeX, met.right.live activeY, met.sibling, fun ordered => ?_⟩
  obtain ⟨_, _, batch, ⟨_, named, one_⟩, _, named', other_⟩ := met.mates ordered
  cases named
  cases named'
  exact apart (same.symm.trans (one_.trans (other_.symm.trans same')))

end Closure

end Kernel.Proofs.Concurrency.Equal
