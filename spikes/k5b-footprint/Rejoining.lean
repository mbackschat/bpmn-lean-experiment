module

public import Kernel.Proofs.Concurrency.Ghost

/-! # Spike (K5b, pilot 12): the lineage at a join's firing

`Kernel.Proofs.Concurrency.Ghost.Birth` lets a step consume one item and cuts the lineage of what it leaves back outside the closed block, so its
`Provenance` asks that a firing leave no descendant of the split live. An admitted program breaks that: where `P` splits to `V` and to `Q`, `Q` splits
to the join `J` and to a Sub-Process `X` that ends beside it, admission takes `J` as closing `P` and `X` may wait on a User Task after `J` fired.

Here the firing consumes every arrival and what it leaves keeps the lineage of each. Against an item that still waits it takes the arrival of that
item's own region, and those two part inside the region, never at the split the join closes. -/

@[expose] public section

namespace K5bRejoining

open Kernel.Proofs.Concurrency.Ghost
open Kernel.Laws.Flow (Account)

variable {program : Kernel.Program} {Item : Type} {live live' : Item → Prop} {cover cover' : Account → Item → Prop} {lineage : Item → List (Branch program) → Prop}
  {arrivals : Item → Prop} {next : Item} {closed : Branch program → Prop}

/-- After the firing: what it leaves has the lineage of every arrival, every other item its own. -/
def rejoined (lineage : Item → List (Branch program) → Prop) (live arrivals : Item → Prop) (next : Item) : Item → List (Branch program) → Prop := fun x l =>
  (x = next ∧ ∃ p, arrivals p ∧ live p ∧ lineage p l) ∨ (x ≠ next ∧ lineage x l)

/-- What a firing does to the live items: the arrivals go, one item comes, the others stay as they are. -/
structure Fires (live live' : Item → Prop) (cover cover' : Account → Item → Prop) (arrivals : Item → Prop) (next : Item) : Prop where
  stays : ∀ z, live' z → z ≠ next → live z ∧ ¬ arrivals z ∧ ∀ A, cover A z → cover' A z
  fed : ∃ p, arrivals p ∧ live p

/-- **A firing carries the lineage** where each item that stays parts from one arrival at a branch that covers what follows the join. -/
theorem Fires.carries (fires : Fires live live' cover cover' arrivals next) (holds : Holds program live cover lineage)
    (own : ∀ z, live' z → z ≠ next → ∃ p, arrivals p ∧ live p ∧ ∃ parting : Parting program cover lineage p z, cover' (parting.a.against parting.b) next) :
    Holds program live' cover' (rejoined lineage live arrivals next) := by
  have against : ∀ z, live' z → z ≠ next → Nonempty (Parting program cover' (rejoined lineage live arrivals next) next z) := fun z there other => by
    obtain ⟨p, arrived, was, parting, covers⟩ := own z there other
    exact ⟨{ left := parting.left, right := parting.right, a := parting.a, b := parting.b, inLeft := .inl ⟨rfl, p, arrived, was, parting.inLeft⟩, inRight := .inr ⟨other, parting.inRight⟩, parts := parting.parts, coverLeft := covers, coverRight := (fires.stays z there other).2.2 _ parting.coverRight }⟩
  refine ⟨fun x there => ?_, fun x y thereX thereY distinct => ?_⟩
  · by_cases same : x = next
    · obtain ⟨p, arrived, was⟩ := fires.fed
      obtain ⟨l, is_⟩ := holds.rooted p was
      exact ⟨l, .inl ⟨same, p, arrived, was, is_⟩⟩
    · obtain ⟨l, is_⟩ := holds.rooted x (fires.stays x there same).1
      exact ⟨l, .inr ⟨same, is_⟩⟩
  · by_cases sameX : x = next
    · subst sameX; exact against y thereY (Ne.symm distinct)
    by_cases sameY : y = next
    · subst sameY; obtain ⟨parting⟩ := against x thereX distinct; exact ⟨parting.symm⟩
    obtain ⟨parting⟩ := holds.parted x y (fires.stays x thereX sameX).1 (fires.stays y thereY sameY).1 distinct
    exact ⟨{ left := parting.left, right := parting.right, a := parting.a, b := parting.b, inLeft := .inr ⟨sameX, parting.inLeft⟩, inRight := .inr ⟨sameY, parting.inRight⟩, parts := parting.parts, coverLeft := (fires.stays x thereX sameX).2.2 _ parting.coverLeft, coverRight := (fires.stays y thereY sameY).2.2 _ parting.coverRight }⟩

/-! ## Where an item stands -/

/-- Every branch of an item's lineage covers it, but for those of a split whose join has fired. -/
def Placed (program : Kernel.Program) (live : Item → Prop) (cover : Account → Item → Prop) (lineage : Item → List (Branch program) → Prop) (closed : Branch program → Prop) : Prop :=
  ∀ x l, live x → lineage x l → ∀ a ∈ l, ¬ closed a → ∀ b, a.Sibling b → cover (a.against b) x

/-- **Any other step carries it by what it already owes the lineage** (`Birth.Valid.descends`); only a step that splits adds that its new branches cover what they were queued for. -/
theorem Placed.carried {birth : Birth program Item} {parent : Item} (placed : Placed program live cover lineage closed)
    (valid : birth.Valid live live' cover cover' lineage parent) (none : ∀ y, ¬ birth.rerooted y)
    (split : ∀ y, live' y → birth.born y → ∀ a ∈ birth.ext y, ∀ b, a.Sibling b → cover' (a.against b) y) : Placed program live' cover' (birth.lineage lineage parent) closed := by
  intro y l there is_ a mem open_ b sibling
  rcases is_ with ⟨rerooted, -⟩ | ⟨fresh, born, lu, inU, rfl⟩ | ⟨fresh, old, was⟩
  · exact absurd rerooted (none y)
  · rcases List.mem_append.1 mem with kept | new
    · exact valid.descends y lu there fresh born inU a kept b (placed parent lu valid.consumed.1 inU a (List.mem_of_mem_take kept) open_ b sibling)
    · exact split y there born a new b sibling
  · obtain ⟨lived, keeps⟩ := valid.survives y there ⟨fresh, old⟩
    exact keeps _ (placed y l lived was a mem open_ b sibling)

/-- What the join's own rows say of a split it closes, `shut` naming the branches of the one activation it consumes. -/
structure Closing (program : Kernel.Program) (live live' : Item → Prop) (cover cover' : Account → Item → Prop) (lineage : Item → List (Branch program) → Prop) (arrivals : Item → Prop) (next : Item) (closed shut : Branch program → Prop) : Prop where
  /-- The branches are those of one activation: any two of them with distinct tags are siblings, and a sibling of one is one. -/
  whole : ∀ a b, a.Sibling b → shut a → shut b
  one : ∀ a b, shut a → shut b → a.tag ≠ b.tag → a.Sibling b
  opened : ∀ a, shut a → ¬ closed a
  /-- Each region has its arrival, which no other region's arm covers. -/
  each : ∀ b, shut b → ∃ p, arrivals p ∧ live p ∧ ∀ a c, shut a → a.Sibling c → cover (a.against c) p → a.tag = b.tag
  /-- Two regions share no item below the split that waits while the arrivals do: two sibling arms do not both cover it. Both arms may cover an item of another
  branch around the split's Scope, so the item's own lineage has to name them. -/
  apart : ∀ z l l' a b, live' z → z ≠ next → lineage z l → a ∈ l → lineage z l' → b ∈ l' → shut a → a.Sibling b → cover (a.against b) z → ¬ cover (b.against a) z
  /-- Any other branch that covers an arrival covers what follows the join: no walk but the closed split's stops there. -/
  through : ∀ p a b, arrivals p → live p → ¬ shut a → a.Sibling b → cover (a.against b) p → cover' (a.against b) next

/-- **Each item that stays has an arrival it parts from inside its own region.** -/
theorem Closing.own {shut : Branch program → Prop} (closing : Closing program live live' cover cover' lineage arrivals next closed shut) (fires : Fires live live' cover cover' arrivals next)
    (holds : Holds program live cover lineage) (placed : Placed program live cover lineage closed) :
    ∀ z, live' z → z ≠ next → ∃ p, arrivals p ∧ live p ∧ ∃ parting : Parting program cover lineage p z, cover' (parting.a.against parting.b) next := by
  classical
  intro z there other
  obtain ⟨lives, stays, -⟩ := fires.stays z there other
  have differs : ∀ p, arrivals p → p ≠ z := fun p arrived same => stays (same ▸ arrived)
  obtain ⟨p, arrived, was⟩ := fires.fed
  obtain ⟨parting⟩ := holds.parted p z was lives (differs p arrived)
  by_cases at_ : shut parting.a
  case neg => exact ⟨p, arrived, was, parting, closing.through p _ _ arrived was at_ parting.parts.sibling parting.coverLeft⟩
  have shutB := closing.whole _ _ parting.parts.sibling at_
  obtain ⟨common, -, rest, r⟩ := parting.parts.splits
  obtain ⟨q, arrivedQ, wasQ, only⟩ := closing.each _ shutB
  obtain ⟨parting'⟩ := holds.parted q z wasQ lives (differs q arrivedQ)
  by_cases at' : shut parting'.a
  case neg => exact ⟨q, arrivedQ, wasQ, parting', closing.through q _ _ arrivedQ wasQ at' parting'.parts.sibling parting'.coverLeft⟩
  exfalso
  obtain ⟨common', -, rest', r'⟩ := parting'.parts.splits
  have shutB' := closing.whole _ _ parting'.parts.sibling at'
  have tag := only _ _ at' parting'.parts.sibling parting'.coverLeft
  have distinct : parting.b.tag ≠ parting'.b.tag := fun same => parting'.parts.sibling.2.2 (tag.trans same)
  have sibling := closing.one _ _ shutB shutB' distinct
  have mine : parting.b ∈ parting.right := r ▸ List.mem_append_right _ (.head _)
  have mine' : parting'.b ∈ parting'.right := r' ▸ List.mem_append_right _ (.head _)
  exact closing.apart z _ _ _ _ there other parting.inRight mine parting'.inRight mine' shutB sibling (placed z _ lives parting.inRight _ mine (closing.opened _ shutB) _ sibling)
    (placed z _ lives parting'.inRight _ mine' (closing.opened _ shutB') _ sibling.symm)

/-- **What a firing leaves stays placed**, the split it closed being closed from then on. -/
theorem Closing.placed {shut : Branch program → Prop} (closing : Closing program live live' cover cover' lineage arrivals next closed shut) (fires : Fires live live' cover cover' arrivals next)
    (placed : Placed program live cover lineage closed) : Placed program live' cover' (rejoined lineage live arrivals next) (fun a => closed a ∨ shut a) := by
  intro x l there is_ a mem open_ b sibling
  rcases is_ with ⟨rfl, p, arrived, was, inP⟩ | ⟨other, was⟩
  · exact closing.through p a b arrived was (fun s => open_ (.inr s)) sibling (placed p l was inP a mem (fun c => open_ (.inl c)) b sibling)
  · obtain ⟨lived, -, keeps⟩ := fires.stays x there other
    exact keeps _ (placed x l lived was a mem (fun c => open_ (.inl c)) b sibling)

/-- **The lineage crosses a firing**, from what holds before it and the join's own rows. -/
theorem crosses {shut : Branch program → Prop} (closing : Closing program live live' cover cover' lineage arrivals next closed shut) (fires : Fires live live' cover cover' arrivals next)
    (holds : Holds program live cover lineage) (placed : Placed program live cover lineage closed) :
    Holds program live' cover' (rejoined lineage live arrivals next) ∧ Placed program live' cover' (rejoined lineage live arrivals next) (fun a => closed a ∨ shut a) :=
  ⟨fires.carries holds (closing.own fires holds placed), closing.placed fires placed⟩

/-- A cut at or before the branch where a survivor parts breaks `Birth.Provenance`: the kernel's present statement cannot be met where a region still works. -/
theorem cut_breaks {birth : Birth program Item} {parent y z : Item} {common rest rest' : List (Branch program)} {a b : Branch program} (there : live' y) (fresh : ¬ birth.rerooted y) (born : birth.born y)
    (inU : lineage parent (common ++ a :: rest)) (there' : live' z) (survives : birth.Survives z) (inZ : lineage z (common ++ b :: rest')) (sibling : a.Sibling b)
    (cut : birth.keep y (common ++ a :: rest) ≤ common.length) : ¬ birth.Provenance live' lineage parent := fun provenance =>
  absurd (provenance y _ z _ common rest rest' a b there fresh born inU there' survives inZ rfl rfl sibling) (by omega)

end K5bRejoining

#print axioms K5bRejoining.crosses
#print axioms K5bRejoining.Placed.carried
#print axioms K5bRejoining.cut_breaks
