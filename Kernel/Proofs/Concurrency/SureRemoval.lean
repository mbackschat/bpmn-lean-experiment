module

public import Kernel.Proofs.Concurrency.Removal

/-! # Proofs: what the order checks call sure, over a state (P6)

Two excuses of the order checks speak of every run of an element, whichever Call or throw it came by. A removal that
reaches every occurrence (`Laws.Flow.RemovesEvery`) leaves none standing (`cleared_every`, `left_every`), and a holder that
lasts (`Laws.Flow.Lasts`) is not idle while what it holds stands, so under no schedule does it complete before
(`holder_waits`). Both rest on one lemma, `within_alone`: what always lies in an element stands in its scope occurrence.

**Both are conditional.** Their premise `StandsOnItsWay` says where a begun occurrence of a state stands: outward from it, step
by step, stand the Scopes, Calls and throws the IL names (`Way`), and one that cannot stand twice is the one it stands in. No
proof gives it of a reached state. That is K5b's to do, and for the handlers it is K5b's open question C1
([K5b opening record](../../../docs/kernel/k5b/README.md#open-premise-of-the-sure-removal-theorems)). It is a premise on the
state alone, never on a feature's hook. `cleared_whole`, the removal of a whole instance, needs no such premise.

Not covered: the host of an interruption itself, whose own record the run removes (`State.cancelOccurrence`); a region that is
the process level of a called instance; a boundary's own occurrence, which is no element's; a queued token or begin, which is
no occurrence yet. Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Proofs.Concurrency.SureRemoval

open Kernel Kernel.Laws.Flow

variable {program : Program} {s : State}

/-! ## The way outward -/

/-- A run of `inner`, no compensation handler, lies in one of `outer`: the Scope that declares it, or a Call of the process it
is at the top of (the steps of `Laws.Flow.RunsOutside`). -/
inductive LiesUnder (program : Program) (inner outer : Element) : Prop where
  | scope : ¬ Handler inner → inner.header.parent = some outer.header.id →
      program.element? outer.header.id = some outer → LiesUnder program inner outer
  | call {process : CalledProcess} : ¬ Handler inner → inner.header.parent = none →
      program.processOf inner.header = some process → program.element? outer.header.id = some outer →
      Calls program outer process → LiesUnder program inner outer

theorem LiesUnder.known {inner outer : Element} (lies : LiesUnder program inner outer) :
    program.element? outer.header.id = some outer := by
  cases lies with
  | scope _ _ found => exact found
  | call _ _ _ found _ => exact found

/-- One step further in, a run stands outside what the step before it does. -/
theorem LiesUnder.outside {inner outer : Element} (lies : LiesUnder program inner outer) {id : ElementId}
    (other : inner.header.id ≠ id) (outside : RunsOutside program id outer) : RunsOutside program id inner := by
  cases lies with
  | scope free parent found => exact .scope other free parent found outside
  | call free parent process found calls =>
    exact .call other free parent process (Laws.IL.element?_mem found) calls outside

/-- What lies in an element that may stand twice may stand twice. -/
theorem LiesUnder.twice {inner outer : Element} (lies : LiesUnder program inner outer) (twice : RunsTwice program outer) :
    RunsTwice program inner := by
  cases lies with
  | scope _ parent found => exact .within parent found twice
  | call _ parent process found calls => exact .caller parent process (Laws.IL.element?_mem found) calls twice

/-- `Way program s element scope around gone`: work of `element` standing in the scope occurrence `scope` of `s` is accounted
for outward to the root process's level. `around` are the elements the way passes, each with the scope occurrence that stands
for it; `gone` are those it passes without one: a throw or raise that began a handler, and the Scopes such a raise or a Cancel
End left before its handlers ran.

A scope occurrence nests an element in itself (`self`): a loop's instance in its body, an Activity in its own variables, a
handler in its context. A handler stands beside its throw (`begun`), or below it where the throw runs a loop's records as one
group. -/
inductive Way (program : Program) (s : State) :
    Element → ScopeOccurrenceId → List (ElementId × ScopeOccurrenceId) → List ElementId → Prop where
  | root {element : Element} {holder : ScopeOccurrence} : holder ∈ s.scopes → holder.element = none → ¬ Handler element →
      element.header.parent = none → program.processOf element.header = none → Way program s element holder.id [] []
  | self {element : Element} {holder : ScopeOccurrence} {up : ScopeOccurrenceId}
      {around : List (ElementId × ScopeOccurrenceId)} {gone : List ElementId} : holder ∈ s.scopes →
      holder.element = some element.header.id → holder.parent = some up → Way program s element up around gone →
      Way program s element holder.id around gone
  | inside {element outer : Element} {holder : ScopeOccurrence} {up : ScopeOccurrenceId}
      {around : List (ElementId × ScopeOccurrenceId)} {gone : List ElementId} : LiesUnder program element outer →
      holder ∈ s.scopes → holder.element = some outer.header.id → holder.parent = some up →
      Way program s outer up around gone → Way program s element holder.id ((outer.header.id, holder.id) :: around) gone
  | left {element outer : Element} {scope : ScopeOccurrenceId} {around : List (ElementId × ScopeOccurrenceId)}
      {gone : List ElementId} : LiesUnder program element outer → Way program s outer scope around gone →
      Way program s element scope around (outer.header.id :: gone)
  | begun {element thrower : Element} {scope up : ScopeOccurrenceId} {around : List (ElementId × ScopeOccurrenceId)}
      {gone : List ElementId} : Handler element → program.element? thrower.header.id = some thrower →
      Compensates program thrower → HandlersOf program thrower element → Laws.State.Within s scope up →
      Way program s thrower up around gone → Way program s element scope around (thrower.header.id :: gone)

/-- **The way outward meets what no run stands outside of**: `id`, unless a run of `element` may stand outside it. -/
theorem Way.meets {id : ElementId} {element : Element} {scope : ScopeOccurrenceId}
    {around : List (ElementId × ScopeOccurrenceId)} {gone : List ElementId} (way : Way program s element scope around gone) :
    element.header.id ≠ id → RunsOutside program id element ∨ id ∈ gone ∨ ∃ holder, (id, holder) ∈ around := by
  induction way with
  | root _ _ free top process => exact fun other => .inl (.root other free top process)
  | self _ _ _ _ ih => exact ih
  | @inside element outer holder up around gone lies _ _ _ _ ih =>
    intro other
    by_cases same : outer.header.id = id
    · refine .inr (.inr ⟨holder.id, ?_⟩)
      rw [same]
      exact List.mem_cons_self ..
    · rcases ih same with outside | passed | ⟨found, inside⟩
      · exact .inl (lies.outside other outside)
      · exact .inr (.inl passed)
      · exact .inr (.inr ⟨found, List.mem_cons_of_mem _ inside⟩)
  | @left element outer scope around gone lies _ ih =>
    intro other
    by_cases same : outer.header.id = id
    · refine .inr (.inl ?_)
      rw [same]
      exact List.mem_cons_self ..
    · rcases ih same with outside | passed | found
      · exact .inl (lies.outside other outside)
      · exact .inr (.inl (List.mem_cons_of_mem _ passed))
      · exact .inr (.inr found)
  | @begun element thrower scope up around gone handles found compensates begins _ _ ih =>
    intro other
    by_cases same : thrower.header.id = id
    · refine .inr (.inl ?_)
      rw [same]
      exact List.mem_cons_self ..
    · rcases ih same with outside | passed | standing
      · exact .inl (.thrown other handles (Laws.IL.element?_mem found) compensates begins outside)
      · exact .inr (.inl (List.mem_cons_of_mem _ passed))
      · exact .inr (.inr standing)

/-- Every scope occurrence the way passes holds where it starts. -/
theorem Way.within {element : Element} {scope : ScopeOccurrenceId} {around : List (ElementId × ScopeOccurrenceId)}
    {gone : List ElementId} (way : Way program s element scope around gone) :
    ∀ id holder, (id, holder) ∈ around → Laws.State.Within s scope holder := by
  induction way with
  | root _ _ _ _ _ => intro id holder inside; cases inside
  | self member _ link _ ih => exact fun id found inside => .parent _ _ _ member link (ih id found inside)
  | inside _ member _ link _ ih =>
    intro id found inside
    rcases List.mem_cons.mp inside with same | inside
    · cases same
      exact .refl _
    · exact .parent _ _ _ member link (ih id found inside)
  | left _ _ ih => exact ih
  | begun _ _ _ _ below _ ih => exact fun id found inside => below.trans (ih id found inside)

/-- What the way passes is an element of the program, and where it may stand twice, so may what stands there. -/
theorem Way.passes {element : Element} {scope : ScopeOccurrenceId} {around : List (ElementId × ScopeOccurrenceId)}
    {gone : List ElementId} (way : Way program s element scope around gone) :
    ∀ id, (id ∈ gone ∨ ∃ holder, (id, holder) ∈ around) →
      ∃ passed, program.element? id = some passed ∧ (RunsTwice program passed → RunsTwice program element) := by
  induction way with
  | root _ _ _ _ _ =>
    rintro id (inside | ⟨_, inside⟩)
    · cases inside
    · cases inside
  | self _ _ _ _ ih => exact ih
  | inside lies _ _ _ _ ih =>
    rintro id (inside | ⟨holder, inside⟩)
    · obtain ⟨passed, found, twice⟩ := ih id (.inl inside)
      exact ⟨passed, found, fun again => lies.twice (twice again)⟩
    · rcases List.mem_cons.mp inside with same | inside
      · cases same
        exact ⟨_, lies.known, lies.twice⟩
      · obtain ⟨passed, found, twice⟩ := ih id (.inr ⟨holder, inside⟩)
        exact ⟨passed, found, fun again => lies.twice (twice again)⟩
  | left lies _ ih =>
    rintro id (inside | standing)
    · rcases List.mem_cons.mp inside with same | inside
      · rw [same]
        exact ⟨_, lies.known, lies.twice⟩
      · obtain ⟨passed, found, twice⟩ := ih id (.inl inside)
        exact ⟨passed, found, fun again => lies.twice (twice again)⟩
    · obtain ⟨passed, found, twice⟩ := ih id (.inr standing)
      exact ⟨passed, found, fun again => lies.twice (twice again)⟩
  | begun handles known _ _ _ _ ih =>
    rintro id (inside | standing)
    · rcases List.mem_cons.mp inside with same | inside
      · rw [same]
        exact ⟨_, known, fun _ => .handler handles⟩
      · obtain ⟨passed, found, _⟩ := ih id (.inl inside)
        exact ⟨passed, found, fun _ => .handler handles⟩
    · obtain ⟨passed, found, _⟩ := ih id (.inr standing)
      exact ⟨passed, found, fun _ => .handler handles⟩

/-! ## The open premise -/

/-- `entry` was entered for a run of its element: an occurrence owns it, or it is an instance of a loop, in the body an
occurrence owns. The context a compensation handler runs in is neither, and one of a loop, for the records its instances left,
may stand beside a later run of that loop. -/
def Entered (s : State) (entry : ScopeOccurrence) : Prop :=
  entry.occurrence.isSome = true ∨
    ∃ up ∈ s.scopes, entry.parent = some up.id ∧ up.element = entry.element ∧ up.occurrence.isSome = true

/-- `entry`, a scope occurrence of `id`, is the only run of `id` the rules let stand: `id` never runs twice (`RunsTwice`), or
only as the instances of one loop (`BeginsTwice`), whose body `entry` is. -/
def StandsAlone (program : Program) (s : State) (id : ElementId) (entry : ScopeOccurrence) : Prop :=
  ∃ holder, program.element? id = some holder ∧ (¬ RunsTwice program holder ∨
    (¬ BeginsTwice program holder ∧ ∀ up ∈ s.scopes, entry.parent = some up.id → up.element ≠ some id))

/-- Work of `element` in `scope` has a way outward on which each element that stands alone is the run it stands in, and of none
the way passes without a scope occurrence does one stand alone. -/
def Accounted (program : Program) (s : State) (element : Element) (scope : ScopeOccurrenceId) : Prop :=
  ∃ around gone, Way program s element scope around gone ∧
    (∀ id holder, (id, holder) ∈ around → ∀ entry ∈ s.scopes, entry.element = some id → Entered s entry →
      StandsAlone program s id entry → Laws.State.Within s holder entry.id) ∧
    ∀ id ∈ gone, ∀ entry ∈ s.scopes, entry.element = some id → Entered s entry → ¬ StandsAlone program s id entry

/-- **Open premise (K5b)**: every begun occurrence of an element stands where the rules put it (`Accounted`). No proof gives it
of a reached state. The place check and the together check of the schedule search hold sampled states to these rules
(`packages/differential/test/schedule-oracle-places.ts`, `schedule-oracle-together.ts`). -/
def StandsOnItsWay (program : Program) (s : State) : Prop :=
  ∀ occurrence ∈ s.occurrences, occurrence.begun = true → ∀ element, program.element? occurrence.element = some element →
    Accounted program s element occurrence.scope

/-! ## The lemma -/

/-- **What always lies in `id` stands in its scope occurrence `entry`**, where that is the only run of `id`. -/
theorem within_alone (stands : StandsOnItsWay program s) {occurrence : Occurrence} (standing : occurrence ∈ s.occurrences)
    (begun : occurrence.begun = true) {element : Element} (found : program.element? occurrence.element = some element)
    {id : ElementId} (encloses : AlwaysEncloses program id element.header.id) {entry : ScopeOccurrence}
    (member : entry ∈ s.scopes) (named : entry.element = some id) (entered : Entered s entry)
    (alone : ∀ holder, program.element? id = some holder → (RunsTwice program holder → RunsTwice program element) →
      StandsAlone program s id entry) : Laws.State.Within s occurrence.scope entry.id := by
  obtain ⟨around, gone, accounted⟩ := stands occurrence standing begun element found
  obtain ⟨way, once, past⟩ := accounted
  obtain ⟨other, inner, known, inside⟩ := encloses
  rw [Laws.IL.element?_header found, found] at known
  have same : element = inner := Option.some.inj known
  rw [← same] at inside
  rcases way.meets other with outside | passed | ⟨holder, held⟩
  · exact absurd outside inside
  · obtain ⟨holder, located, twice⟩ := way.passes id (.inl passed)
    exact absurd (alone holder located twice) (past id passed entry member named entered)
  · obtain ⟨passed, located, twice⟩ := way.passes id (.inr ⟨holder, held⟩)
    exact (way.within id holder held).trans (once id holder held entry member named entered (alone passed located twice))

/-! ## A sure removal ends every standing occurrence -/

/-- What a region removes in every occurrence stands in the scope occurrence the run removes: an occurrence of the region's
root, and the body of a loop where the region holds the root itself. -/
theorem within_anchor (stands : StandsOnItsWay program s) {occurrence : Occurrence} (standing : occurrence ∈ s.occurrences)
    (begun : occurrence.begun = true) {element : Element} (found : program.element? occurrence.element = some element)
    {region : Region} {root : ElementId} (rooted : region.root = some root) (every : RemovesEvery program region element)
    (other : occurrence.element ≠ root) {anchor : ScopeOccurrence} (member : anchor ∈ s.scopes)
    (named : anchor.element = some root) (entered : Entered s anchor)
    (outermost : region.inclusive = true → ∀ up ∈ s.scopes, anchor.parent = some up.id → up.element ≠ some root) :
    Laws.State.Within s occurrence.scope anchor.id := by
  obtain ⟨_, around, once⟩ := every
  have header := Laws.IL.element?_header found
  have encloses : AlwaysEncloses program root element.header.id :=
    (around root rooted).resolve_left fun same => other (same.trans header).symm
  refine within_alone stands standing begun found encloses member named entered fun holder located twice =>
    ⟨holder, located, ?_⟩
  rcases once with single | ⟨kept, held, _, once⟩
  · exact .inl fun again => single (twice again)
  · rw [rooted, Option.getD_some, located] at held
    have same : holder = kept := Option.some.inj held
    rw [← same] at once
    cases inclusive : region.inclusive with
    | true =>
      simp only [RegionOnce, rooted, inclusive] at once
      exact .inr ⟨once, outermost inclusive⟩
    | false =>
      simp only [RegionOnce, rooted, inclusive] at once
      exact .inl once

/-- **A sure removal by an interrupting Event Sub-Process or a Terminate End ends every standing occurrence** of `element`, but
for what the clearing keeps by name: the interrupting occurrence itself. Under the open premise `StandsOnItsWay`. -/
theorem cleared_every (formed : Laws.State.WellFormed program s) (stands : StandsOnItsWay program s) {element : Element}
    (found : program.element? element.header.id = some element) {region : Region} {root : ElementId}
    (rooted : region.root = some root) (every : RemovesEvery program region element) (other : element.header.id ≠ root)
    {anchor : ScopeOccurrence} (member : anchor ∈ s.scopes) (named : anchor.element = some root) (entered : Entered s anchor)
    (outermost : region.inclusive = true → ∀ up ∈ s.scopes, anchor.parent = some up.id → up.element ≠ some root)
    (le : Issue → Issue → Bool) (keep : List OccurrenceId) :
    ∀ occurrence ∈ (s.clearInside le anchor.id keep).occurrences, occurrence.begun = true →
      occurrence.element = element.header.id → occurrence.id ∈ keep := by
  intro occurrence after begun same
  have present : anchor.id ∈ Laws.State.scopeIds s := List.mem_map.mpr ⟨anchor, member, rfl⟩
  obtain ⟨standing, outside | kept⟩ :=
    ((Laws.State.clearInside_cleared (le := le) formed present keep).occurrences occurrence).mp after
  · exact absurd (within_anchor stands standing begun (by rw [same]; exact found) rooted every (by rw [same]; exact other)
      member named entered outermost) outside
  · exact kept

/-- **A sure removal by an interrupting boundary ends every standing occurrence** of `element`: the run leaves the scope
occurrence `anchor` its host owns (`State.removeOccurrence`). Under the open premise `StandsOnItsWay`. -/
theorem left_every (formed : Laws.State.WellFormed program s) (stands : StandsOnItsWay program s) {element : Element}
    (found : program.element? element.header.id = some element) {region : Region} {root : ElementId}
    (rooted : region.root = some root) (every : RemovesEvery program region element) (other : element.header.id ≠ root)
    {anchor : ScopeOccurrence} (member : anchor ∈ s.scopes) (named : anchor.element = some root) (entered : Entered s anchor)
    (outermost : region.inclusive = true → ∀ up ∈ s.scopes, anchor.parent = some up.id → up.element ≠ some root)
    (le : Issue → Issue → Bool) :
    ∀ occurrence ∈ (s.leaveScope le anchor.id).occurrences, occurrence.begun = true →
      occurrence.element ≠ element.header.id := by
  intro occurrence after begun same
  have present : anchor.id ∈ Laws.State.scopeIds s := List.mem_map.mpr ⟨anchor, member, rfl⟩
  obtain ⟨standing, outside⟩ := ((Laws.State.leaveScope_left (le := le) formed present).occurrences occurrence).mp after
  exact outside (within_anchor stands standing begun (by rw [same]; exact found) rooted every (by rw [same]; exact other)
    member named entered outermost)

/-- The removal of a whole instance (`Region.everything`, `Step.endInstance`) ends every occurrence, reservations too, in every
well-formed state: this one needs no open premise. -/
theorem cleared_whole (formed : Laws.State.WellFormed program s) (le : Issue → Issue → Bool) (keep : List OccurrenceId) :
    ∀ occurrence ∈ (s.clearInside le State.root keep).occurrences, occurrence.id ∈ keep := by
  intro occurrence after
  obtain ⟨standing, outside | kept⟩ :=
    ((Laws.State.clearInside_cleared (le := le) formed formed.rooted.1 keep).occurrences occurrence).mp after
  · obtain ⟨entry, inside, same⟩ := List.mem_map.mp (formed.owned.occurrenceScopes occurrence standing)
    have at_ : entry.id = occurrence.scope := same
    exact (outside (at_ ▸ formed.rooted.2.2 entry inside)).elim
  · exact kept

/-! ## A sure holder completes after what it holds -/

/-- What holds a busy scope occurrence is busy. -/
theorem busy_outward {inner outer : ScopeOccurrenceId} (within : Laws.State.Within s inner outer) :
    inner ∈ s.busyScopes → outer ∈ s.busyScopes := by
  induction within with
  | refl _ => exact id
  | parent child parent _ member link _ ih => exact fun _ => ih (Laws.State.busyScopes_parent s child member parent link)

/-- **A sure holder completes after what it holds**: while a begun occurrence of `element` stands, no scope occurrence of an
element that lasts around it (`Laws.Flow.Lasts`) is idle, and only an idle one completes (`Step.idleChecks`), so no schedule
completes it. Under the open premise `StandsOnItsWay`. -/
theorem holder_waits (formed : Laws.State.WellFormed program s) (stands : StandsOnItsWay program s) {occurrence : Occurrence}
    (standing : occurrence ∈ s.occurrences) (begun : occurrence.begun = true) {element : Element}
    (found : program.element? occurrence.element = some element) {outer : ElementId}
    (lasts : Lasts program element.header.id outer) (other : occurrence.element ≠ outer) {entry : ScopeOccurrence}
    (member : entry ∈ s.scopes) (named : entry.element = some outer) (entered : Entered s entry) :
    s.idle entry.id = false := by
  have encloses : AlwaysEncloses program outer element.header.id :=
    lasts.1.resolve_left fun same => other (same.trans (Laws.IL.element?_header found)).symm
  have within := within_alone stands standing begun found encloses member named entered fun holder located _ =>
    ⟨holder, located, .inl fun twice => lasts.2 ⟨holder, located, .inl twice⟩⟩
  have here : occurrence.scope ∈ s.busyScopes := by
    rw [Laws.State.busyScopes_eq]
    simp only [List.mem_append]
    exact .inl (.inl (.inr (List.mem_map.mpr ⟨occurrence, List.mem_filter.mpr ⟨standing, begun⟩, rfl⟩)))
  have held : s.busyScopes.contains entry.id = true := List.contains_iff_mem.mpr (busy_outward within here)
  rw [Laws.State.idle_busyScopes formed.busy entry.id]
  simp only [held, Bool.not_true]

end Kernel.Proofs.Concurrency.SureRemoval
