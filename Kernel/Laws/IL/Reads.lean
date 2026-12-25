module

public import Kernel.IL.Reads
public import Kernel.Laws.IL.Types
public import Kernel.Laws.IL.Types.Expression
import Kernel.Laws.IL.Types.Work
import all Kernel.IL.Reads

/-! # Laws of the IL's reads: name sets, and two states alike at the names a text declares

This is the one module that sees `Kernel.IL.Reads`' bodies (guard 5); `Kernel.Laws.IL` re-exports it.

`SameAt` says when two lists of bindings are alike at a set of names. The laws of each feature bind what its sites
evaluate to the account `Kernel.IL.Reads` gives of it, stated over `SameAt`: a site that evaluates an expression the
account leaves out has no such law, and admission would admit a race on it. The last section gives each site's names from
what the element reads as it begins (`beginReads`). Nothing executable imports this module. -/

public section

namespace Kernel.Laws.IL

/-! ## Name sets

A footprint's name set read as a list of names, for laws that compare name lists and have no "every name": `every`
lists the names a set may name, and a set of every name lists all of them (`listed`). -/

/-- The names `names` lists: all of `every` for a set of every name, else its own. -/
def listed (every : List String) (names : NameSet) : List String := if names.all then every else names.names

/-- Two name sets that each hold `name`, by naming it or naming every name, meet. -/
theorem NameSet.meets_of_holds {left right : NameSet} {name : String} (held : left.all = true ∨ name ∈ left.names)
    (held' : right.all = true ∨ name ∈ right.names) : left.meets right = true := by
  unfold NameSet.meets
  rcases held with all | named <;> rcases held' with all' | named'
  · simp [all, all']
  · simp [all, List.ne_nil_of_mem named']
  · simp [all', List.ne_nil_of_mem named]
  · simp only [Bool.or_eq_true, List.any_eq_true, List.contains_iff_mem]
    exact .inr ⟨name, named, named'⟩

/-- A name set that another meets names a name or every one. -/
theorem NameSet.holds_of_meets {left right : NameSet} (meets : left.meets right = true) :
    right.names ≠ [] ∨ right.all = true := by
  cases names : right.names with
  | cons _ _ => exact .inl (List.cons_ne_nil _ _)
  | nil =>
    cases every : right.all with
    | true => exact .inr rfl
    | false => simp [NameSet.meets, names, every] at meets

/-- A union holds a name either side holds. -/
theorem NameSet.union_holds {left right : NameSet} {name : String}
    (held : (left.all = true ∨ name ∈ left.names) ∨ (right.all = true ∨ name ∈ right.names)) :
    (left.union right).all = true ∨ name ∈ (left.union right).names := by
  simp only [NameSet.union, Bool.or_eq_true, List.mem_append]
  rcases held with (all | named) | (all | named)
  · exact .inl (.inl all)
  · exact .inr (.inl named)
  · exact .inl (.inr all)
  · exact .inr (.inr named)

/-- A union holds exactly the names either side holds. -/
theorem NameSet.union_holds_iff {left right : NameSet} {name : String} :
    ((left.union right).all = true ∨ name ∈ (left.union right).names) ↔
      ((left.all = true ∨ name ∈ left.names) ∨ (right.all = true ∨ name ∈ right.names)) := by
  simp only [NameSet.union, Bool.or_eq_true, List.mem_append]
  constructor
  · rintro ((all | all) | (named | named))
    · exact .inl (.inl all)
    · exact .inr (.inl all)
    · exact .inl (.inr named)
    · exact .inr (.inr named)
  · rintro ((all | named) | (all | named))
    · exact .inl (.inl all)
    · exact .inr (.inl named)
    · exact .inl (.inr all)
    · exact .inr (.inr named)

/-- A set meets the one-name set of `name` exactly when it holds `name`. -/
theorem NameSet.meets_single_iff {names : NameSet} {name : String} :
    names.meets { names := [name] } = true ↔ names.all = true ∨ name ∈ names.names := by
  unfold NameSet.meets
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.isEmpty_cons, Bool.not_false, Bool.or_true, Bool.false_and,
    List.any_eq_true, List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq, and_true]
  constructor
  · rintro (all | ⟨other, named, same⟩)
    · exact .inl all
    · exact .inr (same ▸ named)
  · rintro (all | named)
    · exact .inl all
    · exact .inr ⟨name, named, rfl⟩

/-- What a set meets, a wider one meets. -/
theorem NameSet.meets_mono {reads written more : NameSet} (every : written.all = true → more.all = true)
    (wider : ∀ name, (written.all = true ∨ name ∈ written.names) → more.all = true ∨ name ∈ more.names)
    (meets : reads.meets written = true) : reads.meets more = true := by
  unfold NameSet.meets at meets
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, List.contains_iff_mem] at meets
  have nonempty {names : List String} (some_ : (!names.isEmpty) = true) : ∃ name, name ∈ names := by
    cases names with
    | nil => cases some_
    | cons name _ => exact ⟨name, List.mem_cons_self⟩
  rcases meets with (⟨all, some_⟩ | ⟨all, some_⟩) | ⟨name, read, named⟩
  · rcases some_ with all' | some_
    · unfold NameSet.meets; simp [all, every all']
    · obtain ⟨name, named⟩ := nonempty some_
      exact NameSet.meets_of_holds (name := name) (.inl all) (wider name (.inr named))
  · obtain ⟨name, read⟩ := nonempty some_
    exact NameSet.meets_of_holds (name := name) (.inr read) (.inl (every all))
  · exact NameSet.meets_of_holds (.inr read) (wider name (.inr named))

/-- A union with a set of every name is one. -/
theorem NameSet.union_every {left right : NameSet} (every : left.all = true) : (left.union right).all = true := by
  simp only [NameSet.union, every, Bool.true_or]

/-- Whether two sets meet does not depend on their order. -/
theorem NameSet.meets_comm {left right : NameSet} : left.meets right = right.meets left := by
  refine Bool.eq_iff_iff.mpr ⟨fun meets => ?_, fun meets => ?_⟩ <;>
  · unfold NameSet.meets at meets ⊢
    simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, List.contains_iff_mem] at meets ⊢
    rcases meets with (⟨one, two | two⟩ | ⟨one, two⟩) | ⟨name, one, two⟩
    · exact .inl (.inl ⟨two, .inl one⟩)
    · exact .inl (.inr ⟨one, two⟩)
    · exact .inl (.inl ⟨one, .inr two⟩)
    · exact .inr ⟨name, two, one⟩

/-- `part` holds no name `whole` does not, and is a set of every name only where `whole` is one. -/
@[expose] def NamesWithin (part whole : NameSet) : Prop :=
  (part.all = true → whole.all = true) ∧
    ∀ name, (part.all = true ∨ name ∈ part.names) → whole.all = true ∨ name ∈ whole.names

theorem NamesWithin.refl (names : NameSet) : NamesWithin names names := ⟨id, fun _ => id⟩

theorem NamesWithin.trans {first second third : NameSet} (one : NamesWithin first second) (two : NamesWithin second third) :
    NamesWithin first third := ⟨two.1 ∘ one.1, fun name held => two.2 name (one.2 name held)⟩

theorem NamesWithin.left {part left right : NameSet} (within : NamesWithin part left) : NamesWithin part (left.union right) :=
  within.trans ⟨NameSet.union_every, fun _ held => NameSet.union_holds (.inl held)⟩

theorem NamesWithin.right {part left right : NameSet} (within : NamesWithin part right) : NamesWithin part (left.union right) :=
  within.trans ⟨fun all => by simp only [NameSet.union, all, Bool.or_true], fun _ held => NameSet.union_holds (.inr held)⟩

theorem NamesWithin.empty (whole : NameSet) : NamesWithin {} whole :=
  ⟨fun every => (nomatch every), fun _ held => held.elim (fun every => (nomatch every)) fun named => (nomatch named)⟩

theorem NamesWithin.union {left right whole : NameSet} (one : NamesWithin left whole) (two : NamesWithin right whole) :
    NamesWithin (left.union right) whole :=
  ⟨fun every => by simp only [NameSet.union, Bool.or_eq_true] at every; exact every.elim one.1 two.1,
    fun name held => (NameSet.union_holds_iff.mp held).elim (one.2 name) (two.2 name)⟩

theorem NamesWithin.member {α : Type} {reads : α → NameSet} {members : List α} {member : α} (inside : member ∈ members) :
    NamesWithin (reads member) (members.foldl (fun found member => found.union (reads member)) {}) := by
  suffices general : ∀ (rest : List α) (init : NameSet),
      NamesWithin init (rest.foldl (fun found member => found.union (reads member)) init) ∧
        ∀ member ∈ rest, NamesWithin (reads member) (rest.foldl (fun found member => found.union (reads member)) init) from
    (general members {}).2 member inside
  intro rest
  induction rest with
  | nil => exact fun init => ⟨.refl _, fun _ none => (nomatch none)⟩
  | cons first rest ih =>
    intro init
    obtain ⟨grows, later⟩ := ih (init.union (reads first))
    refine ⟨(NamesWithin.refl _).left.trans grows, fun member held => ?_⟩
    rcases List.mem_cons.mp held with rfl | held
    · exact (NamesWithin.refl _).right.trans grows
    · exact later member held

/-- A union of footprints holds each part. -/
theorem footprint_left (left right : Footprint) :
    NamesWithin left.reads (left.union right).reads ∧ NamesWithin left.writes (left.union right).writes :=
  ⟨(NamesWithin.refl _).left, (NamesWithin.refl _).left⟩

theorem footprint_right (left right : Footprint) :
    NamesWithin right.reads (left.union right).reads ∧ NamesWithin right.writes (left.union right).writes :=
  ⟨(NamesWithin.refl _).right, (NamesWithin.refl _).right⟩

/-- More reads add no write. -/
theorem footprint_reads (found : Footprint) (reads : NameSet) : (found.union { reads }).writes = found.writes := by
  simp only [Footprint.union, NameSet.union, List.append_nil, Bool.or_false]

/-- What races with a unit races with one that reads and writes more. -/
theorem NamesWithin.races {own other more wider : Footprint} (reads : NamesWithin own.reads more.reads)
    (writes : NamesWithin own.writes more.writes) (otherReads : NamesWithin other.reads wider.reads)
    (otherWrites : NamesWithin other.writes wider.writes) (races : own.races other = true) : more.races wider = true := by
  have met : ∀ {left right left' right' : NameSet}, NamesWithin left left' → NamesWithin right right' →
      left.meets right = true → left'.meets right' = true := fun one two meets => by
    have flipped := NameSet.meets_mono two.1 two.2 meets
    rw [NameSet.meets_comm] at flipped ⊢
    exact NameSet.meets_mono one.1 one.2 flipped
  unfold Footprint.races at races ⊢
  exact Bool.or_eq_true_iff.mpr ((Bool.or_eq_true_iff.mp races).imp
    (met writes (.union otherReads.left otherWrites.right)) (met otherWrites reads))

/-- What reads and writes nothing races with nothing. -/
theorem empty_races {other : Footprint} : Footprint.races {} other = false := by
  simp [Footprint.races, NameSet.meets]

/-- Two footprints that race do in either order. -/
theorem races_symm {own other : Footprint} (races : own.races other = true) : other.races own = true := by
  have parts : ∀ {left one two : NameSet}, left.meets (one.union two) = true → left.meets one = true ∨ left.meets two = true := by
    intro left one two meets
    have empty : ∀ first second : List String, (first ++ second).isEmpty = (first.isEmpty && second.isEmpty) :=
      fun first _ => by cases first <;> rfl
    unfold NameSet.meets NameSet.union at *
    simp only [empty, Bool.not_and, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true,
      List.contains_iff_mem, List.mem_append] at meets ⊢
    rcases meets with (⟨every, (one | two) | (one | two)⟩ | ⟨one | two, some⟩) | ⟨name, held, one | two⟩
    · exact .inl (.inl (.inl ⟨every, .inl one⟩))
    · exact .inr (.inl (.inl ⟨every, .inl two⟩))
    · exact .inl (.inl (.inl ⟨every, .inr one⟩))
    · exact .inr (.inl (.inl ⟨every, .inr two⟩))
    · exact .inl (.inl (.inr ⟨one, some⟩))
    · exact .inr (.inl (.inr ⟨two, some⟩))
    · exact .inl (.inr ⟨name, held, one⟩)
    · exact .inr (.inr ⟨name, held, two⟩)
  have wider : ∀ {left part whole : NameSet}, NamesWithin part whole → left.meets part = true → left.meets whole = true :=
    fun within meets => NameSet.meets_mono within.1 within.2 meets
  unfold Footprint.races at races ⊢
  refine Bool.or_eq_true_iff.mpr ?_
  rcases Bool.or_eq_true_iff.mp races with writes | reads
  · rcases parts writes with read | written
    · exact .inr read
    · exact .inl (wider (NamesWithin.refl _).right (NameSet.meets_comm ▸ written))
  · exact .inl (wider (NamesWithin.refl _).left reads)

/-- What a mapping list reads holds exactly the names some mapping's source reads (`mappingReads`). -/
theorem mappingReads_holds_iff {mappings : List Mapping} {name : String} :
    ((mappingReads mappings).all = true ∨ name ∈ (mappingReads mappings).names) ↔
      ∃ mapping ∈ mappings, (sourceReads mapping.source).all = true ∨ name ∈ (sourceReads mapping.source).names := by
  have general : ∀ (rest : List Mapping) (init : NameSet),
      ((rest.foldl (fun found mapping => found.union (sourceReads mapping.source)) init).all = true ∨
        name ∈ (rest.foldl (fun found mapping => found.union (sourceReads mapping.source)) init).names) ↔
      ((init.all = true ∨ name ∈ init.names) ∨
        ∃ mapping ∈ rest, (sourceReads mapping.source).all = true ∨ name ∈ (sourceReads mapping.source).names) := by
    intro rest
    induction rest with
    | nil => intro init; simp
    | cons head tail ih =>
      intro init
      rw [List.foldl_cons, ih, NameSet.union_holds_iff]
      simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left, or_assoc]
  unfold mappingReads
  rw [general]
  simp

/-- **What a release reads is exactly what the InputSet's availability reads** (`releaseReads`): a name the source of a
Data Association among an element's input mappings and a Call's copies (`callInputs`) reads, or a held Multi-Instance
body's count or collection (`heldLoopReads`); no input parameter, no work's own read and no completion condition. -/
theorem releaseReads_holds_iff {program : Program} {element : Element} {name : String} :
    ((releaseReads program element).all = true ∨ name ∈ (releaseReads program element).names) ↔
      (∃ mapping ∈ ((element.envelope?.map (·.inputs)).getD []) ++ callInputs element,
          mapping.dialect = .dataAssociation ∧
            ((sourceReads mapping.source).all = true ∨ name ∈ (sourceReads mapping.source).names)) ∨
        ((heldLoopReads program element).all = true ∨ name ∈ (heldLoopReads program element).names) := by
  unfold releaseReads associationReads
  rw [NameSet.union_holds_iff, mappingReads_holds_iff]
  simp only [List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro (⟨mapping, ⟨member, association⟩, reads⟩ | loop)
    · exact .inl ⟨mapping, member, association, reads⟩
    · exact .inr loop
  · rintro (⟨mapping, member, association, reads⟩ | loop)
    · exact .inl ⟨mapping, ⟨member, association⟩, reads⟩
    · exact .inr loop

/-- `releaseReads` as the law reads it (`Kernel.Laws.Flow.ReleaseReads`): the Data Associations' sources and the held
loop's names. -/
theorem releaseReads_eq {program : Program} {element : Element} :
    releaseReads program element =
      (mappingReads ((((element.envelope?.map (·.inputs)).getD []) ++ callInputs element).filter
        fun mapping => decide (mapping.dialect = .dataAssociation))).union (heldLoopReads program element) := by
  unfold releaseReads associationReads
  rfl

/-- A name none of a loop's item locals carries is not its item local under either binding (`MultiInstance.itemUnder`). -/
theorem itemUnder_ne {loop : MultiInstance} {binding : MultiInstanceBinding} {name : String}
    (data : loop.inputDataItem ≠ some name) (named : loop.inputDataItemName ≠ some name)
    (element : loop.elementVariable ≠ some name) : loop.itemUnder binding ≠ some name := by
  unfold MultiInstance.itemUnder
  split
  · exact data
  · intro same
    cases found : loop.inputDataItemName with
    | none => rw [found] at same; exact element same
    | some other => rw [found] at same; exact named (found.trans same)

/-- One footprint writing a name the other reads or writes races it (`Footprint.races`, read by names). -/
theorem races_of_writes (own other : Footprint) (name : String) (writes : own.writes.all = true ∨ name ∈ own.writes.names)
    (touched : (other.reads.all = true ∨ name ∈ other.reads.names) ∨
      (other.writes.all = true ∨ name ∈ other.writes.names)) :
    own.races other = true := by
  unfold Footprint.races
  rw [NameSet.meets_of_holds writes (NameSet.union_holds touched), Bool.true_or]

/-- A footprint reading a name the other writes races it. -/
theorem races_of_reads (own other : Footprint) (name : String) (writes : other.writes.all = true ∨ name ∈ other.writes.names)
    (reads : own.reads.all = true ∨ name ∈ own.reads.names) : own.races other = true := by
  unfold Footprint.races
  rw [NameSet.meets_of_holds writes reads, Bool.or_true]

/-- Two name sets meet (`NameSet.meets`) exactly when their lists (`listed`) share a name, once `every` holds both
sets' names and at least one more, `sentinel`. By the six cases: two sets of every name share `sentinel`; a set of every
name meets another set exactly when that set names one name, from either side; and two lists meet exactly when they
share one. Without `sentinel`, two sets of every name over an empty `every` would meet with no name shared. -/
theorem NameSet.meets_iff_listed {every : List String} {sentinel : String} (inhabited : sentinel ∈ every)
    {reads writes : NameSet} (readsListed : ∀ name ∈ reads.names, name ∈ every)
    (writesListed : ∀ name ∈ writes.names, name ∈ every) :
    reads.meets writes = true ↔ ∃ name ∈ listed every reads, name ∈ listed every writes := by
  unfold NameSet.meets listed
  cases readsAll : reads.all <;> cases writesAll : writes.all
  · simp only [Bool.false_and, Bool.false_or, List.any_eq_true, List.contains_iff_mem, Bool.false_eq_true, ite_false]
  · simp only [Bool.false_and, Bool.true_and, Bool.false_or, Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      List.any_eq_true, List.contains_iff_mem, Bool.false_eq_true, ite_false, ite_true]
    constructor
    · rintro (named | ⟨name, inside, _⟩)
      · obtain ⟨name, inside⟩ := List.exists_mem_of_ne_nil _ named
        exact ⟨name, inside, readsListed name inside⟩
      · exact ⟨name, inside, readsListed name inside⟩
    · exact fun ⟨name, inside, _⟩ => .inl (List.ne_nil_of_mem inside)
  · simp only [Bool.true_and, Bool.false_and, Bool.false_or, Bool.or_false, Bool.or_eq_true, Bool.not_eq_true',
      List.isEmpty_eq_false_iff, List.any_eq_true, List.contains_iff_mem, Bool.false_eq_true, ite_false, ite_true]
    constructor
    · rintro (named | ⟨_, _, inside⟩)
      · obtain ⟨name, inside⟩ := List.exists_mem_of_ne_nil _ named
        exact ⟨name, writesListed name inside, inside⟩
      · exact ⟨_, writesListed _ inside, inside⟩
    · exact fun ⟨_, _, inside⟩ => .inl (List.ne_nil_of_mem inside)
  · simp only [Bool.true_and, Bool.true_or, ite_true, true_iff]
    exact ⟨sentinel, inhabited, inhabited⟩

/-! ## Reading alike -/

/-- `names` holds `name`: it names it, or it names every name. -/
def Holds (names : NameSet) (name : String) : Prop := names.all = true ∨ name ∈ names.names

/-- Two lists of bindings read alike at `names`: each name the set holds reads one value in both, and a set of every name
finds one list, since a Script or a JUEL text may read the bindings themselves. -/
structure SameAt (names : NameSet) (left right : List (String × Value)) : Prop where
  every : names.all = true → right = left
  named : ∀ name, Holds names name → right.find? (·.1 == name) = left.find? (·.1 == name)

theorem SameAt.refl (names : NameSet) (found : List (String × Value)) : SameAt names found found :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

/-- Reading alike at a set is reading alike at any set it covers. -/
theorem SameAt.of {names fewer : NameSet} {left right : List (String × Value)} (same : SameAt names left right)
    (all : fewer.all = true → names.all = true) (covers : ∀ name, Holds fewer name → Holds names name) :
    SameAt fewer left right := ⟨fun every => same.every (all every), fun name held => same.named name (covers name held)⟩

theorem SameAt.left {one two : NameSet} {a b : List (String × Value)} (same : SameAt (one.union two) a b) : SameAt one a b :=
  same.of (fun all => by simp [NameSet.union, all]) fun _ held => NameSet.union_holds (.inl held)

theorem SameAt.right {one two : NameSet} {a b : List (String × Value)} (same : SameAt (one.union two) a b) : SameAt two a b :=
  same.of (fun all => by simp [NameSet.union, all]) fun _ held => NameSet.union_holds (.inr held)

/-- Bindings added in front of both keep them alike: a frame's own values, or the outputs written before. -/
theorem SameAt.behind {names : NameSet} {a b : List (String × Value)} (front : List (String × Value)) (same : SameAt names a b) :
    SameAt names (front ++ a) (front ++ b) := by
  refine ⟨fun every => by rw [same.every every], fun name held => ?_⟩
  have at_ := same.named name held
  simp only [List.find?_append] at at_ ⊢
  cases List.find? (fun x => x.1 == name) front with
  | some _ => rfl
  | none => simpa using at_

/-- A fold that gathers names holds what any of its members reads. -/
theorem gathered {α : Type} (reads : α → NameSet) (members : List α) (init : NameSet) :
    ∀ member ∈ members, let found := members.foldl (fun found member => found.union (reads member)) init
      ((reads member).all = true → found.all = true) ∧ ∀ name, Holds (reads member) name → Holds found name := by
  have grows : ∀ (rest : List α) (init : NameSet), let found := rest.foldl (fun found member => found.union (reads member)) init
      (init.all = true → found.all = true) ∧ ∀ name, Holds init name → Holds found name := by
    intro rest
    induction rest with
    | nil => intro init; exact ⟨id, fun _ => id⟩
    | cons head tail ih =>
      intro init
      obtain ⟨all, named⟩ := ih (init.union (reads head))
      exact ⟨fun every => all (by simp [NameSet.union, every]), fun name held => named name (NameSet.union_holds (.inl held))⟩
  induction members generalizing init with
  | nil => intro _ inside; cases inside
  | cons head tail ih =>
    intro member inside
    rcases List.mem_cons.mp inside with rfl | inside
    · obtain ⟨all, named⟩ := grows tail (init.union (reads member))
      exact ⟨fun every => all (by simp [NameSet.union, every]), fun name held => named name (NameSet.union_holds (.inr held))⟩
    · exact ih _ member inside

theorem SameAt.member {α : Type} {reads : α → NameSet} {members : List α} {init : NameSet} {a b : List (String × Value)}
    (same : SameAt (members.foldl (fun found member => found.union (reads member)) init) a b) {member : α}
    (inside : member ∈ members) : SameAt (reads member) a b :=
  let held := gathered reads members init member inside
  same.of held.1 held.2

/-- Reading alike at two sets is reading alike at their union. -/
theorem SameAt.union {one two : NameSet} {a b : List (String × Value)} (first : SameAt one a b) (second : SameAt two a b) :
    SameAt (one.union two) a b := by
  refine ⟨fun every => ?_, fun name held => ?_⟩
  · simp only [NameSet.union, Bool.or_eq_true] at every
    exact every.elim first.every second.every
  · simp only [Holds, NameSet.union, Bool.or_eq_true, List.mem_append] at held
    rcases held with (all | all) | (named | named)
    · exact first.named name (.inl all)
    · exact second.named name (.inl all)
    · exact first.named name (.inr named)
    · exact second.named name (.inr named)

/-- Reading alike at what each member of a list reads is reading alike at what the list reads. -/
theorem SameAt.list {α : Type} {reads : α → NameSet} {members : List α} {init : NameSet} {a b : List (String × Value)}
    (start : SameAt init a b) (each : ∀ member ∈ members, SameAt (reads member) a b) :
    SameAt (members.foldl (fun found member => found.union (reads member)) init) a b := by
  induction members generalizing init with
  | nil => exact start
  | cons head tail ih =>
    exact ih (start.union (each head (List.mem_cons_self ..))) fun member inside => each member (List.mem_cons_of_mem _ inside)

/-! ## What each text declares -/

theorem reads_variable (name : String) : expressionReads (.variable name) = { names := [name] } := by simp only [expressionReads]

/-- A Simple Boolean over a variable declares it. -/
theorem reads_simpleBoolean (name : String) :
    expressionReads (.simpleBoolean (.isPresent name)) = { names := [name] } ∧
      expressionReads (.simpleBoolean (.isNull name)) = { names := [name] } ∧
        ∀ value, expressionReads (.simpleBoolean (.stringEquals name value)) = { names := [name] } := by
  simp only [expressionReads, implies_true, and_self]

/-- A JUEL text and a script declare every name. -/
theorem reads_every : (∀ nodes, (expressionReads (.juel nodes)).all = true) ∧
    (∀ format source, (expressionReads (.script format source)).all = true) ∧
      ∀ payload, (parameterNodeReads (.script payload)).all = true := by
  simp only [expressionReads, parameterNodeReads, implies_true, and_self]

variable {left right : List (String × Value)}

/-- A name the set holds is bound alike. -/
theorem SameAt.name {reads : NameSet} {name : String} (same : SameAt reads left right) (inside : name ∈ reads.names) :
    right.find? (·.1 == name) = left.find? (·.1 == name) := same.named name (.inr inside)

theorem SameAt.node {nodes : List ParameterNode} {node : ParameterNode} (same : SameAt (sourceReads (.structured nodes)) left right)
    (inside : node ∈ nodes) : SameAt (parameterNodeReads node) left right :=
  SameAt.member (reads := parameterNodeReads) same inside

theorem SameAt.leaf {body : Expression} (same : SameAt (parameterNodeReads (.value body)) left right) :
    SameAt (expressionReads body) left right := same

theorem SameAt.key {entries : List ParameterEntry} {entry : ParameterEntry} (same : SameAt (parameterNodeReads (.map entries)) left right)
    (inside : entry ∈ entries) : SameAt (expressionReads entry.keyValue) left right :=
  SameAt.member (reads := fun entry : ParameterEntry => expressionReads entry.keyValue) same inside

theorem SameAt.source {body : Expression} (same : SameAt (sourceReads (.expression body)) left right) :
    SameAt (expressionReads body) left right := same

/-- A variable source reads its name. -/
theorem variableSource_names {name : String} : (sourceReads (.expression (.variable name))).names = [name] := by
  simp only [sourceReads, expressionReads]

theorem SameAt.mapping {mappings : List Mapping} {mapping : Mapping} (same : SameAt (mappingReads mappings) left right)
    (inside : mapping ∈ mappings) : SameAt (sourceReads mapping.source) left right :=
  SameAt.member (reads := fun mapping : Mapping => sourceReads mapping.source) same inside

theorem SameAt.computed {body : Expression} (same : SameAt (valueReads (.expression body)) left right) :
    SameAt (expressionReads body) left right := same

/-- A list of values covers each of its members' reads. -/
theorem valuesRead_nil (left right : List (String × Value)) : SameAt (valuesRead []) left right := by
  refine ⟨fun every => ?_, fun name held => ?_⟩
  · simp [valuesRead] at every
  · simp [valuesRead, Holds] at held

theorem valuesRead_member {values : List ValueSource} {value : ValueSource}
    (same : SameAt (valuesRead values) left right) (inside : value ∈ values) :
    SameAt (valueReads value) left right :=
  SameAt.member (reads := valueReads) same inside

/-- A part of a copy list reads what the whole does. -/
theorem copied_part {copies part : List VariableCopy} (same : SameAt (copyReads copies) left right)
    (within : ∀ copy ∈ part, copy ∈ copies) : SameAt (mappingReads (copiedMappings part)) left right := by
  have nothing : SameAt {} left right := ⟨(fun every => nomatch every), fun _ held => held.elim nofun nofun⟩
  exact SameAt.list (reads := fun mapping : Mapping => sourceReads mapping.source) nothing fun mapping inside =>
    SameAt.member (reads := fun mapping : Mapping => sourceReads mapping.source) (SameAt.left same)
      (mem_copiedMappings.mpr (within _ (mem_copiedMappings.mp inside)))

/-- A copy list with a `variables="all"` entry reads every name. -/
theorem copied_whole {copies : List VariableCopy} {scopeLocal : Bool} (same : SameAt (copyReads copies) left right)
    (held : VariableCopy.allVariables scopeLocal ∈ copies) : right = left :=
  (SameAt.right same).every (by simp [List.ne_nil_of_mem (mem_allVariables.mpr held)])

/-! ## What a User Task and a subscription evaluate -/

/-- `userReads` covers every field a User Task publishes, its description where the profile publishes one, and each
task listener's Timer schedule. -/
theorem userReads_field {options : ProfileOptions} {task : UserWork} (same : SameAt (userReads options task) left right)
    {source : ValueSource} (field : task.name = some source ∨ task.assignee = some source ∨ task.dueDate = some source ∨
      task.followUpDate = some source ∨ task.priority = some source ∨ source ∈ task.candidateUsers ∨ source ∈ task.candidateGroups ∨
        (options.taskDescription = .published ∧ task.description = some source) ∨
        ∃ listener ∈ task.taskListeners, listener.timer.map (·.schedule.value) = some source) :
    SameAt (valueReads source) left right := by
  refine valuesRead_member (SameAt.left same) ?_
  rcases field with field | field | field | field | field | field | field | ⟨published, field⟩ | ⟨listener, inside, held⟩
  all_goals simp [*]
  obtain ⟨timer, carried, rfl⟩ := Option.map_eq_some_iff.mp held
  exact .inr (.inr (.inr ⟨listener, inside, ⟨timer, carried, rfl⟩⟩))

theorem armingReads_timer {payload : TimerTrigger} (same : SameAt (armingReads (.timer payload)) left right) :
    SameAt (valueReads payload.schedule.value) left right := valuesRead_member same (by simp [triggerView_timer])

theorem armingReads_message {payload : MessageTrigger} {name : ValueSource} (same : SameAt (armingReads (.message payload)) left right)
    (named : payload.name = some name) : SameAt (valueReads name) left right :=
  valuesRead_member same (by simp [triggerView_message, named])

theorem armingReads_signal {payload : SignalTrigger} {name : ValueSource} (same : SameAt (armingReads (.signal payload)) left right)
    (named : payload.name = some name) : SameAt (valueReads name) left right :=
  valuesRead_member same (by simp [triggerView_signal, named])

/-! ## What a Script Task and a Business Rule Task read as they begin -/

/-- A Script Task reads every name. -/
theorem beginReads_script (program : Program) (header : Header) (work : ScriptWork) (envelope : Envelope) :
    (beginReads program (.activity header { work := .script work, envelope })).all = true := by
  simp only [NameSet.union, beginReads, envelope?_activity, Option.map_some, Option.getD_some, workReads, activity?_activity,
    reader?_script, Option.bind_some, Bool.or_true, Bool.true_or]

/-- Each element an `Option` traversal visits has its image among the results. -/
theorem mapM_option_mem {α β : Type} {f : α → Option β} :
    ∀ {items : List α} {results : List β}, items.mapM f = some results → ∀ {item}, item ∈ items →
      ∃ result, f item = some result ∧ result ∈ results
  | [], _, _, _, member => nomatch member
  | head :: rest, results, ran, item, member => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at ran
    obtain ⟨first, firstRan, rest⟩ := ran
    obtain ⟨others, othersRan, rfl⟩ := rest
    rcases List.mem_cons.mp member with same | inRest
    · exact ⟨first, same ▸ firstRan, List.mem_cons_self⟩
    · obtain ⟨result, ran, mem⟩ := mapM_option_mem othersRan inRest
      exact ⟨result, ran, List.mem_cons_of_mem _ mem⟩

/-- A decision's read set holds its own table's inputs. -/
theorem requiredInputs_own {decisions : List Decision} {fuel : Nat} {decision : Decision} {names own : List String}
    (ran : requiredInputs decisions (fuel + 1) decision = some names) (table : tableInputs? decision = some own) :
    ∀ name ∈ own, name ∈ names := by
  intro name named
  simp only [requiredInputs, Option.bind_eq_bind, table, Option.bind_some, Option.pure_def, Option.bind_eq_some_iff,
    Option.some.injEq] at ran
  obtain ⟨_, _, rfl⟩ := ran
  exact List.mem_append_left _ named

/-- A decision's read set holds the read set of each decision it requires (R-47). -/
theorem requiredInputs_required {decisions : List Decision} {fuel : Nat} {decision next : Decision} {names : List String}
    {href : String} (ran : requiredInputs decisions (fuel + 1) decision = some names) (required : href ∈ decision.requires)
    (found : decisions.find? (fun each => "#" ++ each.id == href) = some next) :
    ∃ inner, requiredInputs decisions fuel next = some inner ∧ ∀ name ∈ inner, name ∈ names := by
  simp only [requiredInputs, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at ran
  obtain ⟨_, _, rest⟩ := ran
  obtain ⟨results, mapped, rfl⟩ := rest
  obtain ⟨inner, innerRan, member⟩ := mapM_option_mem mapped required
  simp only [found, Option.bind_some] at innerRan
  exact ⟨inner, innerRan, fun name named => List.mem_append_right _ (List.mem_flatten.mpr ⟨inner, member, named⟩)⟩

/-- A Business Rule Task reads each name its decision's read set holds (`decisionInputs`). -/
theorem beginReads_rule_names (program : Program) (header : Header) (work : RuleWork) (envelope : Envelope)
    {names : List String} (inputs : decisionInputs program (program.caller header) work = some names)
    {name : String} (member : name ∈ names) :
    name ∈ (beginReads program (.activity header { work := .rule work, envelope })).names := by
  simp only [NameSet.union, beginReads, envelope?_activity, Option.map_some, Option.getD_some, workReads, activity?_activity,
    reader?_rule, Option.bind_some, header_activity, inputs, List.mem_append, member, true_or, or_true]

/-- A Business Rule Task whose literal key names a decision table reads each variable input of that table. -/
theorem beginReads_rule (program : Program) (header : Header) (work : RuleWork) (envelope : Envelope)
    {resource : DecisionResource} {decision : Decision} {table : DecisionTable}
    (found : program.decisionSelected? (program.caller header) work = some (resource, decision))
    (logic : decision.logic = .table table) {input : DecisionInput}
    {name : String} (listed : input ∈ table.inputs) (reads : input.expression = .variable name) :
    (beginReads program (.activity header { work := .rule work, envelope })).all = true ∨
      name ∈ (beginReads program (.activity header { work := .rule work, envelope })).names := by
  have named : name ∈ table.inputs.filterMap fun input => match input.expression with
      | .variable name => some name
      | .foreign _ => none :=
    List.mem_filterMap.mpr ⟨input, listed, by simp only [reads]⟩
  rcases inputs : decisionInputs program (program.caller header) work with _ | names
  · left
    simp only [NameSet.union, beginReads, envelope?_activity, Option.map_some, Option.getD_some, workReads, activity?_activity,
      reader?_rule, Option.bind_some, header_activity, inputs, Option.map_none, Option.getD_none, Bool.or_true, Bool.true_or]
  · right
    refine beginReads_rule_names program header work envelope inputs ?_
    simp only [decisionInputs, found, Option.bind_eq_bind, Option.bind_some] at inputs
    rcases own : tableInputs? decision with _ | listedNames
    · simp only [requiredInputs, Option.bind_eq_bind, own, Option.bind_none, reduceCtorEq] at inputs
    · refine requiredInputs_own inputs own name ?_
      simp only [tableInputs?, logic] at own
      split at own
      · cases own; exact named
      · cases own

/-- A Business Rule Task reads each variable input of every decision its decision requires, transitively (R-47): the read
set covers required decisions before admission admits them (`decision.requirements`). -/
theorem beginReads_required (program : Program) (header : Header) (work : RuleWork) (envelope : Envelope)
    {resource : DecisionResource} {decision : Decision} {names : List String}
    (found : program.decisionSelected? (program.caller header) work = some (resource, decision))
    (inputs : decisionInputs program (program.caller header) work = some names)
    {href : String} {next : Decision} (required : href ∈ decision.requires)
    (located : resource.decisions.find? (fun each => "#" ++ each.id == href) = some next) {own : List String}
    (table : tableInputs? next = some own) {name : String} (member : name ∈ own) :
    name ∈ (beginReads program (.activity header { work := .rule work, envelope })).names := by
  refine beginReads_rule_names program header work envelope inputs ?_
  have ran := inputs
  simp only [decisionInputs, found, Option.bind_eq_bind, Option.bind_some] at ran
  obtain ⟨inner, innerRan, within⟩ := requiredInputs_required ran required located
  apply within
  have positive : 0 < resource.decisions.length := List.length_pos_of_mem (List.mem_of_find?_eq_some located)
  obtain ⟨fuel, same⟩ : ∃ fuel, resource.decisions.length = fuel + 1 := ⟨_, (Nat.succ_pred_eq_of_pos positive).symm⟩
  rw [same] at innerRan
  exact requiredInputs_own innerRan table name member

/-! ## The account holds each site's names -/

variable {program : Program} {element : Element}

theorem workReads_begins (same : SameAt (beginReads program element) left right) : SameAt (workReads program element) left right :=
  SameAt.left (SameAt.right same)

/-- What a User Task publishes is read as its element begins. -/
theorem userReads_begins {header : Header} {payload : ActivityPayload} {task : UserWork}
    (activity : element.activity? = some (header, payload)) (user : payload.work.user? = some task)
    (same : SameAt (beginReads program element) left right) : SameAt (userReads program.options task) left right := by
  have read := SameAt.left (SameAt.right (workReads_begins same))
  simpa only [activity, user, Option.map_some, Option.bind_some, Option.getD_some] using read

/-- What a Call maps in is read as its element begins. -/
theorem callInputs_begins {header : Header} {payload : ActivityPayload} {work : CallWork}
    (activity : element.activity? = some (header, payload)) (call : payload.work.call? = some work)
    (same : SameAt (beginReads program element) left right) :
    SameAt (callReads work) left right := by
  have read := SameAt.right (SameAt.right (workReads_begins same))
  simpa only [activity, call, Option.map_some, Option.bind_some, Option.getD_some] using read

/-- The business key a Call gives is read with its inputs. -/
theorem businessKey_call {work : CallWork} (same : SameAt (callReads work) left right) :
    ∀ expression, work.businessKeys.getLast? = some expression → SameAt (expressionReads expression) left right :=
  fun _ last => SameAt.member same (List.mem_of_getLast? last)

/-- An Event's input mappings are read as it begins. -/
theorem eventInputReads_begins {header : Header} {payload : EventPayload} (event : element.event? = some (header, payload))
    (same : SameAt (beginReads program element) left right) : SameAt (mappingReads payload.envelope.inputs) left right := by
  have read := SameAt.right (SameAt.right (SameAt.right same))
  simpa only [eventInputReads, event, Option.map_some, Option.getD_some] using read

/-- A Signal throw's name, payload and business key are read as its element begins. -/
theorem throwReads_begins {header : Header} {payload : EventPayload} {record : SignalThrow}
    (event : element.event? = some (header, payload)) (throws : payload.throw? = some (.signal record))
    (same : SameAt (beginReads program element) left right) :
    SameAt (valuesRead record.name.toList) left right ∧ SameAt (copyReads record.payload) left right ∧
      ∀ expression, record.businessKey = some expression → SameAt (expressionReads expression) left right := by
  have read := SameAt.left (SameAt.right (SameAt.right same))
  simp only [throwReads, event, throws, broadcast_signal, Option.map_some, Option.bind_some, Option.getD_some] at read
  refine ⟨read.left, read.right.left, fun expression key => ?_⟩
  simpa only [key, Option.map_some, Option.getD_some] using read.right.right

end Kernel.Laws.IL
