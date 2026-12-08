module

public import Kernel.Laws.Flow.Concurrent
public import Kernel.State

/-! # Proofs: the ghost provenance pairing's core (KD8)

P6's provenance-pairing lemma, that two units of work one closure holds together lie in distinct units of one
`Laws.Flow.Concurrent` case, by a proof-only provenance ghost (KD8 finding 3, spike T4d; derivation-derived by spike
T4e): every live item of a closure carries lineages, lists of the fan-out branches it descends from, outermost first, and
the longest common prefix of two items' lineages names their nearest common fan-out, where they part at two branches of
one fan-out (`Parts`). A fan-out (`FanOut`) is one mechanism's: the branches it may queue, each branch's account against
each other branch, and the pairs it orders (a resumption whose first visit removes its thrower's continuation, a
contest the input ranks), every other pair a `Concurrent` pair of that mechanism. The invariant (`Holds`) is that any two
live items part at two branches whose accounts cover them; the pairing (`Holds.paired`) reads the `Concurrent` pair off
the parting branches, naming no mechanism.

The ghost is never state: it is carried along the closure relation's derivation, one step at a time (`Birth`): the step
consumes one item, may withdraw others, keeps the rest with their covers, and the items born to it take the consumed
item's lineages, cut back to `keep` branches (a join's continuation leaves the block it closes, its idle-scope
completion the regions inside the Scope) and extended by `ext` (the branch of the fan-out it was queued as), or, for a
re-rooted item, the partings it is given directly. `Birth.carries` carries the invariant across such a step, so no
second step function exists and nothing here reads a hook body. Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Ghost

open Kernel Kernel.Laws.Flow

/-! ## Fan-outs -/

/-- What tells two branches of one fan-out apart: a Sequence Flow, an entered child or handler, a resumed subscription
and which of its open occurrences, an instance or run, or the thrower's own continuation. -/
inductive Tag where
  | flow (flow : FlowId)
  | child (id : ElementId)
  | resumed (visit : Visit) (occurrence : Nat)
  | index (n : Nat)
  | continuation

/-- The account that names nothing: no footprint, no work, no removal. -/
def Account.none : Account :=
  { footprint := fun _ => False, begins := fun _ => False, completes := fun _ => False, withdraws := fun _ => False,
    resumes := fun _ => False, compensates := fun _ => False, exposed := fun _ => False }

/-- One mechanism's fan-out (`QueuingMechanism`): the branches it may queue (`tags`), the account of each branch against
another (`arm`, since a resumption's account depends on the unit it is held against), and the ordered pairs, which never
run together: every other pair of distinct branches is a `Concurrent` pair of the mechanism, in either orientation, the
constructors stating it one way. -/
structure FanOut (program : Program) where
  mechanism : QueuingMechanism
  tags : Tag → Prop
  arm : Tag → Tag → Account
  ordered : Tag → Tag → Prop
  pairs : ∀ s t, s ≠ t → tags s → tags t → ¬ ordered s t → ¬ ordered t s →
    Concurrent program mechanism (arm s t) (arm t s) ∨ Concurrent program mechanism (arm t s) (arm s t)

/-- A branch of one fan-out instance, the instance named by the unit whose micro-step queued it. -/
structure Branch (program : Program) where
  fan : FanOut program
  origin : UnitKey
  tag : Tag
  queued : fan.tags tag

/-- Two branches of one fan-out instance. -/
def Branch.Sibling {program : Program} (a b : Branch program) : Prop :=
  a.origin = b.origin ∧ a.fan = b.fan ∧ a.tag ≠ b.tag

theorem Branch.Sibling.symm {program : Program} {a b : Branch program} (sibling : a.Sibling b) : b.Sibling a :=
  ⟨sibling.1.symm, sibling.2.1.symm, fun same => sibling.2.2 same.symm⟩

/-- The account of `a` against its sibling `b`. -/
def Branch.against {program : Program} (a b : Branch program) : Account := a.fan.arm a.tag b.tag

/-- The fan-out orders the two branches: one's first visit removes the other first, or the input ranks them. -/
def Branch.Ordered {program : Program} (a b : Branch program) : Prop :=
  a.fan.ordered a.tag b.tag ∨ a.fan.ordered b.tag a.tag

/-- **Two unordered siblings are a `Concurrent` pair of their fan-out's mechanism**, their accounts each against the
other, in one orientation or the other. -/
theorem Branch.concurrent {program : Program} {a b : Branch program} (sibling : a.Sibling b) (unordered : ¬ a.Ordered b) :
    Concurrent program a.fan.mechanism (a.against b) (b.against a) ∨
      Concurrent program a.fan.mechanism (b.against a) (a.against b) := by
  obtain ⟨-, fan, distinct⟩ := sibling
  have queued : a.fan.tags b.tag := fan ▸ b.queued
  have pairs := a.fan.pairs a.tag b.tag distinct a.queued queued (fun o => unordered (.inl o)) (fun o => unordered (.inr o))
  simp only [Branch.against, ← fan] at pairs ⊢
  exact pairs

/-! ## Lineages -/

/-- Two lineages part at the siblings `a` and `b` after a common prefix. -/
structure Parts {program : Program} (left right : List (Branch program)) (a b : Branch program) : Prop where
  sibling : a.Sibling b
  splits : ∃ common, (∃ rest, left = common ++ a :: rest) ∧ ∃ rest', right = common ++ b :: rest'

theorem Parts.symm {program : Program} {left right : List (Branch program)} {a b : Branch program}
    (parts : Parts left right a b) : Parts right left b a := by
  obtain ⟨common, ⟨rest, l⟩, rest', r⟩ := parts.splits
  exact ⟨parts.sibling.symm, common, ⟨rest', r⟩, rest, l⟩

/-- A lineage cut back below its parting branch and extended still parts there. -/
theorem Parts.cut {program : Program} {left right : List (Branch program)} {a b : Branch program} {keep : Nat}
    (ext : List (Branch program)) {common rest rest' : List (Branch program)} (l : left = common ++ a :: rest)
    (r : right = common ++ b :: rest') (sibling : a.Sibling b) (below : common.length < keep) :
    Parts (left.take keep ++ ext) right a b := by
  refine ⟨sibling, common, ⟨rest.take (keep - common.length - 1) ++ ext, ?_⟩, rest', r⟩
  subst l
  obtain ⟨n, rfl⟩ : ∃ n, keep = common.length + (n + 1) := ⟨keep - common.length - 1, by omega⟩
  simp [List.take_append, List.take_succ_cons, Nat.add_sub_cancel_left, List.take_of_length_le (Nat.le_add_right _ _)]

/-- The parting branch lies in every cut that keeps it. -/
theorem mem_cut {program : Program} {left : List (Branch program)} {a : Branch program} {keep : Nat}
    {common rest : List (Branch program)} (l : left = common ++ a :: rest) (below : common.length < keep) :
    a ∈ left.take keep := by
  subst l
  obtain ⟨n, rfl⟩ : ∃ n, keep = common.length + (n + 1) := ⟨keep - common.length - 1, by omega⟩
  simp [List.take_append, List.take_succ_cons, Nat.add_sub_cancel_left, List.take_of_length_le (Nat.le_add_right _ _)]

/-! ## The invariant -/

variable {program : Program} {Item : Type}

/-- How two items part, `cover A x` reading that the account `A` covers what the item `x` does: a lineage of each,
parting at two siblings whose accounts against each other cover the items. -/
structure Parting (program : Program) (cover : Account → Item → Prop) (lineage : Item → List (Branch program) → Prop)
    (x y : Item) where
  left : List (Branch program)
  right : List (Branch program)
  a : Branch program
  b : Branch program
  inLeft : lineage x left
  inRight : lineage y right
  parts : Parts left right a b
  coverLeft : cover (a.against b) x
  coverRight : cover (b.against a) y

/-- The same parting, read from the other item. -/
def Parting.symm {cover : Account → Item → Prop} {lineage : Item → List (Branch program) → Prop} {x y : Item}
    (parting : Parting program cover lineage x y) : Parting program cover lineage y x where
  left := parting.right
  right := parting.left
  a := parting.b
  b := parting.a
  inLeft := parting.inRight
  inRight := parting.inLeft
  parts := parting.parts.symm
  coverLeft := parting.coverRight
  coverRight := parting.coverLeft

/-- The parting branches are a `Concurrent` pair of their fan-out's mechanism, their accounts each against the other,
in one orientation or the other. -/
def Parting.Paired {cover : Account → Item → Prop} {lineage : Item → List (Branch program) → Prop} {x y : Item}
    (parting : Parting program cover lineage x y) : Prop :=
  Concurrent program parting.a.fan.mechanism (parting.a.against parting.b) (parting.b.against parting.a) ∨
    Concurrent program parting.a.fan.mechanism (parting.b.against parting.a) (parting.a.against parting.b)

/-- **The pairing core** (KD8, naming no mechanism): unless their fan-out orders them, the branches two items part at
are a `Concurrent` pair of its mechanism. -/
theorem Parting.paired {cover : Account → Item → Prop} {lineage : Item → List (Branch program) → Prop} {x y : Item}
    (parting : Parting program cover lineage x y) (unordered : ¬ parting.a.Ordered parting.b) : parting.Paired :=
  Branch.concurrent parting.parts.sibling unordered

/-- **The ghost invariant** over a state's live items: every live item has a lineage, and any two live items part. -/
structure Holds (program : Program) (live : Item → Prop) (cover : Account → Item → Prop)
    (lineage : Item → List (Branch program) → Prop) : Prop where
  rooted : ∀ x, live x → ∃ l, lineage x l
  parted : ∀ x y, live x → live y → x ≠ y → Nonempty (Parting program cover lineage x y)

/-- **Two distinct live items part at two siblings of one fan-out** whose accounts against each other cover them, a
`Concurrent` pair of its mechanism unless the fan-out orders the two (`Parting.paired`). -/
theorem Holds.paired {live : Item → Prop} {cover : Account → Item → Prop} {lineage : Item → List (Branch program) → Prop}
    (holds : Holds program live cover lineage) {x y : Item} (liveX : live x) (liveY : live y) (distinct : x ≠ y) :
    ∃ parting : Parting program cover lineage x y, ¬ parting.a.Ordered parting.b → parting.Paired := by
  obtain ⟨parting⟩ := holds.parted x y liveX liveY distinct
  exact ⟨parting, parting.paired⟩

/-! ## One step of the closure, as the ghost sees it -/

/-- What one step does to the live items, as the ghost reads it: the items born to it, each the consumed item's
lineages cut back to `keep` branches and extended by `ext`, and the re-rooted items with their own lineages `roots`. -/
structure Birth (program : Program) (Item : Type) where
  born : Item → Prop
  keep : Item → List (Branch program) → Nat
  ext : Item → List (Branch program)
  rerooted : Item → Prop
  roots : Item → List (Branch program) → Prop

/-- The lineages after the step: a re-rooted item's own, a born item's from the consumed item `parent`, every other
item's unchanged. -/
def Birth.lineage (birth : Birth program Item) (lineage : Item → List (Branch program) → Prop) (parent : Item) :
    Item → List (Branch program) → Prop := fun y l =>
  (birth.rerooted y ∧ birth.roots y l) ∨
    (¬ birth.rerooted y ∧ birth.born y ∧ ∃ lu, lineage parent lu ∧ l = lu.take (birth.keep y lu) ++ birth.ext y) ∨
    (¬ birth.rerooted y ∧ ¬ birth.born y ∧ lineage y l)

/-- An item the step neither bore nor re-rooted. -/
def Birth.Survives (birth : Birth program Item) (y : Item) : Prop := ¬ birth.rerooted y ∧ ¬ birth.born y

/-- **#163's provenance obligation, in the ghost's terms** (K5b's, never a premise of P6's statements): no item
surviving the step parts from the consumed item `parent` inside the part of its lineage a born item's `keep` cuts away.
For a closing join's firing, whose continuation keeps only the lineage outside the block, it is the review's clause: the
firing consumes exactly one activation's tokens, one per region, none foreign, and leaves no descendant of that
activation live. A step that cuts nothing away meets it (`Birth.provenance_whole`). -/
def Birth.Provenance (birth : Birth program Item) (live' : Item → Prop) (lineage : Item → List (Branch program) → Prop)
    (parent : Item) : Prop :=
  ∀ y lu z lz common rest rest' (a b : Branch program), live' y → ¬ birth.rerooted y → birth.born y →
    lineage parent lu → live' z → birth.Survives z → lineage z lz → lu = common ++ a :: rest → lz = common ++ b :: rest' →
    a.Sibling b → common.length < birth.keep y lu

/-- **The step's obligations**, from `live`, `cover` and `lineage` before it to `live'` and `cover'` after it, consuming
`parent`:
- `consumed`: the consumed item was live and is gone;
- `survives`: an item neither born nor re-rooted was live, and keeps every cover;
- `descends`: a born item is covered by every account that covered `parent` in the kept part of its lineage;
- `kept`: the provenance obligation (`Birth.Provenance`);
- `siblings`: two born items part at siblings covering them (the branches of the fan-out the step queued);
- `rerootRooted` and `rerootParted`: a re-rooted item has a lineage, and parts from every other live item. -/
structure Birth.Valid (birth : Birth program Item) (live live' : Item → Prop) (cover cover' : Account → Item → Prop)
    (lineage : Item → List (Branch program) → Prop) (parent : Item) : Prop where
  consumed : live parent ∧ ¬ live' parent
  survives : ∀ y, live' y → birth.Survives y → live y ∧ ∀ A, cover A y → cover' A y
  descends : ∀ y lu, live' y → ¬ birth.rerooted y → birth.born y → lineage parent lu →
    ∀ a ∈ lu.take (birth.keep y lu), ∀ b, cover (a.against b) parent → cover' (a.against b) y
  kept : birth.Provenance live' lineage parent
  siblings : ∀ y z lu, live' y → live' z → ¬ birth.rerooted y → ¬ birth.rerooted z → birth.born y → birth.born z →
    y ≠ z → lineage parent lu → ∃ a b, Parts (lu.take (birth.keep y lu) ++ birth.ext y)
      (lu.take (birth.keep z lu) ++ birth.ext z) a b ∧ (cover' (a.against b) y ∧ cover' (b.against a) z)
  rerootRooted : ∀ y, live' y → birth.rerooted y → ∃ l, birth.roots y l
  rerootParted : ∀ y z, live' y → live' z → birth.rerooted y → y ≠ z →
    Nonempty (Parting program cover' (birth.lineage lineage parent) y z)

/-- A step that cuts nothing away meets the provenance obligation: every parting lies inside the whole lineage. -/
theorem Birth.provenance_whole (birth : Birth program Item) {live' : Item → Prop}
    {lineage : Item → List (Branch program) → Prop} {parent : Item} (whole : ∀ y lu, lu.length ≤ birth.keep y lu) :
    birth.Provenance live' lineage parent := by
  intro y lu _ _ common rest _ a _ _ _ _ _ _ _ _ l _ _
  have := whole y lu
  subst l
  simp at this
  omega

/-- A born item, not re-rooted, against a survivor: the consumed item's parting from the survivor, cut and extended. -/
theorem Birth.Valid.bornParts {birth : Birth program Item} {live live' : Item → Prop} {cover cover' : Account → Item → Prop}
    {lineage : Item → List (Branch program) → Prop} {parent : Item}
    (valid : birth.Valid live live' cover cover' lineage parent) (holds : Holds program live cover lineage) {y z : Item}
    (liveY : live' y) (liveZ : live' z) (fresh : ¬ birth.rerooted y) (born : birth.born y) (survivor : birth.Survives z) :
    Nonempty (Parting program cover' (birth.lineage lineage parent) y z) := by
  obtain ⟨was, keeps⟩ := valid.survives z liveZ survivor
  have other : parent ≠ z := fun same => valid.consumed.2 (same ▸ liveZ)
  obtain ⟨parting⟩ := holds.parted parent z valid.consumed.1 was other
  obtain ⟨common, ⟨rest, l⟩, rest', r⟩ := parting.parts.splits
  have below := valid.kept y parting.left z parting.right common rest rest' parting.a parting.b liveY fresh born
    parting.inLeft liveZ survivor parting.inRight l r parting.parts.sibling
  exact ⟨{
    left := parting.left.take (birth.keep y parting.left) ++ birth.ext y
    right := parting.right
    a := parting.a
    b := parting.b
    inLeft := .inr (.inl ⟨fresh, born, parting.left, parting.inLeft, rfl⟩)
    inRight := .inr (.inr ⟨survivor.1, survivor.2, parting.inRight⟩)
    parts := Parts.cut (birth.ext y) l r parting.parts.sibling below
    coverLeft := valid.descends y parting.left liveY fresh born parting.inLeft parting.a (mem_cut l below) parting.b
      parting.coverLeft
    coverRight := keeps _ parting.coverRight }⟩

/-- **One step carries the ghost invariant** (KD8's derivation-derived ghost, T4e): from the invariant before a step
whose obligations hold, the invariant after it, over the lineages `Birth.lineage` derives. -/
theorem Birth.Valid.carries {birth : Birth program Item} {live live' : Item → Prop} {cover cover' : Account → Item → Prop}
    {lineage : Item → List (Branch program) → Prop} {parent : Item}
    (valid : birth.Valid live live' cover cover' lineage parent) (holds : Holds program live cover lineage) :
    Holds program live' cover' (birth.lineage lineage parent) where
  rooted y liveY := by
    by_cases re : birth.rerooted y
    · obtain ⟨l, roots⟩ := valid.rerootRooted y liveY re
      exact ⟨l, .inl ⟨re, roots⟩⟩
    by_cases born : birth.born y
    · obtain ⟨lu, inU⟩ := holds.rooted parent valid.consumed.1
      exact ⟨_, .inr (.inl ⟨re, born, lu, inU, rfl⟩)⟩
    · obtain ⟨l, inY⟩ := holds.rooted y (valid.survives y liveY ⟨re, born⟩).1
      exact ⟨l, .inr (.inr ⟨re, born, inY⟩)⟩
  parted y z liveY liveZ distinct := by
    by_cases reY : birth.rerooted y
    · exact valid.rerootParted y z liveY liveZ reY distinct
    by_cases reZ : birth.rerooted z
    · obtain ⟨parting⟩ := valid.rerootParted z y liveZ liveY reZ (Ne.symm distinct)
      exact ⟨parting.symm⟩
    by_cases bornY : birth.born y
    · by_cases bornZ : birth.born z
      · obtain ⟨lu, inU⟩ := holds.rooted parent valid.consumed.1
        obtain ⟨a, b, parts, covers⟩ := valid.siblings y z lu liveY liveZ reY reZ bornY bornZ distinct inU
        exact ⟨{
          left := lu.take (birth.keep y lu) ++ birth.ext y
          right := lu.take (birth.keep z lu) ++ birth.ext z
          a := a
          b := b
          inLeft := .inr (.inl ⟨reY, bornY, lu, inU, rfl⟩)
          inRight := .inr (.inl ⟨reZ, bornZ, lu, inU, rfl⟩)
          parts := parts
          coverLeft := covers.1
          coverRight := covers.2 }⟩
      · exact valid.bornParts holds liveY liveZ reY bornY ⟨reZ, bornZ⟩
    · by_cases bornZ : birth.born z
      · obtain ⟨parting⟩ := valid.bornParts holds liveZ liveY reZ bornZ ⟨reY, bornY⟩
        exact ⟨parting.symm⟩
      · obtain ⟨wasY, keepsY⟩ := valid.survives y liveY ⟨reY, bornY⟩
        obtain ⟨wasZ, keepsZ⟩ := valid.survives z liveZ ⟨reZ, bornZ⟩
        obtain ⟨parting⟩ := holds.parted y z wasY wasZ distinct
        exact ⟨{
          left := parting.left
          right := parting.right
          a := parting.a
          b := parting.b
          inLeft := .inr (.inr ⟨reY, bornY, parting.inLeft⟩)
          inRight := .inr (.inr ⟨reZ, bornZ, parting.inRight⟩)
          parts := parting.parts
          coverLeft := keepsY _ parting.coverLeft
          coverRight := keepsZ _ parting.coverRight }⟩

/-! ## Steps that keep whole lineages -/

/-- A lineage extended below its parting branch still parts there. -/
theorem Parts.append {left right : List (Branch program)} {a b : Branch program} (parts : Parts left right a b)
    (ext : List (Branch program)) : Parts (left ++ ext) right a b := by
  obtain ⟨common, ⟨rest, l⟩, rest', r⟩ := parts.splits
  exact ⟨parts.sibling, common, ⟨rest ++ ext, by simp [l]⟩, rest', r⟩

/-- The left parting branch lies in the left lineage. -/
theorem Parts.mem_left {left right : List (Branch program)} {a b : Branch program} (parts : Parts left right a b) :
    a ∈ left := by
  obtain ⟨common, ⟨rest, l⟩, -⟩ := parts.splits
  simp [l]

/-- **A step that keeps every lineage whole** before `live`: each born item keeps the consumed item's whole lineage
(`keep`), nothing is re-rooted (`rerooted`), and only an item not live before is born (`born`), so every item live
before and after keeps its lineages. -/
structure Birth.Whole (birth : Birth program Item) (live : Item → Prop) : Prop where
  keeps : ∀ y lu, lu.length ≤ birth.keep y lu
  unrooted : ∀ y, ¬ birth.rerooted y
  fresh : ∀ y, birth.born y → ¬ live y

/-- An item live before a step that keeps lineages whole survives it. -/
theorem Birth.Whole.survives {birth : Birth program Item} {live : Item → Prop} (whole : birth.Whole live) {y : Item}
    (was : live y) : birth.Survives y :=
  ⟨whole.unrooted y, fun born => whole.fresh y born was⟩

/-- A surviving item keeps its lineages. -/
theorem Birth.lineage_survives {birth : Birth program Item} {lineage : Item → List (Branch program) → Prop}
    {parent y : Item} {l : List (Branch program)} (survives : birth.Survives y) (inY : lineage y l) :
    birth.lineage lineage parent y l :=
  .inr (.inr ⟨survives.1, survives.2, inY⟩)

/-- **An item born to a step that keeps lineages whole extends the consumed item's lineage** and is covered by every
account against a branch of it that covered the consumed item. -/
theorem Birth.Valid.wholeBorn {birth : Birth program Item} {live live' : Item → Prop}
    {cover cover' : Account → Item → Prop} {lineage : Item → List (Branch program) → Prop} {parent : Item}
    (valid : birth.Valid live live' cover cover' lineage parent) (whole : birth.Whole live) {y : Item}
    {lu : List (Branch program)} (liveY : live' y) (born : birth.born y) (inU : lineage parent lu) {a b : Branch program}
    (inA : a ∈ lu) (covered : cover (a.against b) parent) :
    birth.lineage lineage parent y (lu ++ birth.ext y) ∧ cover' (a.against b) y := by
  have whole' : lu.take (birth.keep y lu) = lu := List.take_of_length_le (whole.keeps y lu)
  refine ⟨.inr (.inl ⟨whole.unrooted y, born, lu, inU, by rw [whole']⟩), ?_⟩
  have inCut : a ∈ lu.take (birth.keep y lu) := by rw [whole']; exact inA
  exact valid.descends y lu liveY (whole.unrooted y) born inU a inCut b covered

end Kernel.Proofs.Concurrency.Ghost
