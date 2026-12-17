module

public import Kernel.Admission.Flow.Concurrency
public import Kernel.Laws.Admission.Flow.Level
import all Kernel.Admission.Flow.Concurrency

/-! # Laws of the concurrency checks: what a branch of a split may release, and the table over standing things

`heldBeside_sound`: an element `Kernel.Admission.Flow.Concurrency.heldBeside` says no occurrence of which is held when a
split fires, the law says so too (`Kernel.Laws.Flow.HeldBeside`), which is the walk checker's premise `waits`
(`checkedWalk_sound`) for a split's branches. Its premise `twice`, that `levelOnce` finds every level the law says may be
open twice, is the bridge from `runsTwice` to the law's `RunsTwice` at that level, which this module leaves open.

`interferes_sound`: where a checked closure covers a unit's account (`Covers`), two units the law says interfere
(`Kernel.Laws.Flow.Interferes`) are two the check refuses, so the law's table over standing things is no stronger than
admission's. -/

public section

namespace Kernel.Laws.Admission.Flow

open Kernel Kernel.Laws.IL
open Kernel.Admission.Flow (Reading ancestors)
open Kernel.Admission.Flow.Concurrency (heldBeside levelOnce)

/-- A member of the list from the outermost enclosing Scope down to `element` is `element` or encloses it. -/
theorem around_encloses {program : Program} (canonical : Canonical program) {element member : Element}
    (seated : element ∈ program.elements)
    (inside : member ∈ element :: ancestors program program.elements.length element.header.parent) :
    member = element ∨ Laws.Flow.Ancestor program element member := by
  rcases List.mem_cons.mp inside with same | above
  · exact .inl same
  · refine .inr ⟨?_, ancestors_found above⟩
    cases parent : element.header.parent with
    | none => rw [parent, ancestors_none] at above; cases above
    | some id => exact ancestors_within (canonical.element element seated) parent (parent ▸ above)

/-- **What a split's walk is told is not held, the law says is not.** -/
theorem heldBeside_sound {reading : Reading} {program : Program} (canonical : Canonical program)
    (twice : ∀ element ∈ program.elements, Laws.Flow.LevelTwice program element → levelOnce reading program element = false)
    {source : ElementId} {element : Element} (seated : element ∈ program.elements)
    (held : Laws.Flow.HeldBeside program source element) : heldBeside reading program source element = true := by
  refine Decidable.byContradiction fun denied => held ?_
  simp only [Bool.not_eq_true] at denied
  unfold Kernel.Admission.Flow.Concurrency.heldBeside at denied
  dsimp only at denied
  split at denied
  · rename_i origin located
    have fires : Laws.Flow.OriginOf program source origin ∧ origin ∈ program.elements := by
      cases found : program.element? source with
      | some first =>
        rw [found] at located
        cases Option.some.inj located
        exact ⟨.inl found, element?_mem found⟩
      | none =>
        rw [found] at located
        obtain ⟨⟨host, boundary⟩, attached, same⟩ := Option.map_eq_some_iff.mp located
        cases same
        exact ⟨.inr ⟨found, boundary, attached⟩, (boundary?_declared attached).1⟩
    suffices go : ∀ {inner outer : List Element},
        (∀ member ∈ inner, member = element ∨ Laws.Flow.Ancestor program element member) →
          (∀ member ∈ outer, member = origin ∨ Laws.Flow.Ancestor program origin member) →
            inner.getLast? = some element →
              Kernel.Admission.Flow.Concurrency.heldBeside.innermost reading program inner outer = false →
                ∃ origin held fired, Laws.Flow.OriginOf program source origin ∧
                  (held = element ∨ Laws.Flow.Ancestor program element held) ∧
                  (fired = origin ∨ Laws.Flow.Ancestor program origin fired) ∧ held ∈ program.siblings fired.header ∧
                  (held.header.id = fired.header.id → held = element ∧
                    ¬ ((element.envelope?).bind (·.multiInstance) ≠ none ∧ Laws.Flow.Associated program element)) ∧
                  ¬ Laws.Flow.LevelTwice program fired ∧
                  ¬ Laws.Flow.Beside program (program.siblings fired.header) (.inl held.header.id) (.inl fired.header.id) by
      refine go (fun member inside => around_encloses canonical seated (List.mem_reverse.mp inside))
        (fun member inside => around_encloses canonical fires.2 (List.mem_reverse.mp inside)) ?_ denied
      rw [List.getLast?_reverse, List.head?_cons]
    intro inner
    induction inner with
    | nil => intro _ _ _ last _; cases last
    | cons held inner ih =>
      intro outer encloses around last denied
      cases outer with
      | nil => cases denied
      | cons fired outer =>
        unfold Kernel.Admission.Flow.Concurrency.heldBeside.innermost at denied
        split at denied
        · rename_i both
          simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, List.isEmpty_eq_false_iff] at both
          refine ih (fun member inside => encloses member (List.mem_cons_of_mem _ inside))
            (fun member inside => around member (List.mem_cons_of_mem _ inside)) ?_ denied
          obtain ⟨next, rest, rfl⟩ := List.exists_cons_of_ne_nil both.1.2
          rwa [List.getLast?_cons_cons] at last
        · simp only [Bool.or_eq_false_iff, Bool.not_eq_eq_eq_not, Bool.not_false] at denied
          obtain ⟨⟨⟨level, own⟩, once⟩, apart⟩ := denied
          have foundAt : ∀ {base member : Element}, base ∈ program.elements →
              member = base ∨ Laws.Flow.Ancestor program base member → member ∈ program.elements := by
            intro base member inBase either
            rcases either with rfl | ⟨_, located⟩
            · exact inBase
            · exact element?_mem located
          have heldIn := foundAt seated (encloses held List.mem_cons_self)
          have firedIn := foundAt fires.2 (around fired List.mem_cons_self)
          obtain ⟨other, inLevel, same⟩ := List.any_eq_true.mp level
          have sibling := unique canonical (mem_siblings inLevel) heldIn (by simpa only [beq_iff_eq] using same)
          refine ⟨origin, held, fired, fires.1, encloses held List.mem_cons_self, around fired List.mem_cons_self,
            sibling ▸ inLevel, fun alike => ?_, fun open_ => ?_, besideIn_sound (fun other inside => canonical.element other (mem_siblings inside)) apart⟩
          · simp only [alike, BEq.rfl, Bool.true_and, Bool.or_eq_false_iff, Bool.not_eq_eq_eq_not, Bool.not_false,
              List.isEmpty_iff] at own
            obtain ⟨rfl, whole⟩ := own
            rw [List.getLast?_singleton] at last
            obtain rfl := Option.some.inj last
            refine ⟨rfl, fun ⟨loops, associated⟩ => ?_⟩
            rw [holdsInput_of canonical seated associated, Bool.and_true, Option.isSome_eq_false_iff,
              Option.isNone_iff_eq_none] at whole
            exact loops whole
          · rw [twice fired firedIn open_] at once
            cases once
  · cases denied

/-! ## The table over standing things -/

/-- `closure` holds all `account` says of a unit: every name it reads and writes, every region it may remove, every element
it begins outside its own called instances or a use of the thing standing there, every use, and the elements whose beginning
and completion open and end things. -/
structure Covers (program : Program) (account : Laws.Flow.Account) (closure : Kernel.Admission.Flow.Closure) : Prop where
  footprint : ∀ found, account.footprint found →
    NamesWithin found.reads closure.footprint.reads ∧ NamesWithin found.writes closure.footprint.writes
  withdraws : ∀ region, account.withdraws region → ∃ withdrawal ∈ closure.withdraws, regionOf withdrawal = region
  exposed : ∀ id, account.exposed id → id ∈ closure.exposed ∨ ∃ use ∈ closure.uses, use.id = id
  uses : ∀ used, account.uses used → ∃ use ∈ closure.uses,
    (useOf use).thing = used.thing ∧ (useOf use).named = used.named ∧ (used.takes = true → use.takes = true)
  opened : ∀ id, account.opens (.subscriptions id) → id ∈ closure.begun
  recorded : ∀ id, account.opens (.records id) → ∃ done ∈ closure.completed, done = id ∨ Laws.Flow.Encompasses program done id
  ended : ∀ id, account.ends (.subscriptions id) →
    id ∈ closure.completed ∧ (program.element? id).any (·.envelope?.isSome) = true
  kept : ∀ id, ¬ account.ends (.records id)

/-- **Two units the law says race, the check refuses.** -/
theorem races_sound {program : Program} {own other : Laws.Flow.Account} {ours theirs : Kernel.Admission.Flow.Closure}
    (covered : Covers program own ours) (covers : Covers program other theirs) (races : Laws.Flow.Races own other) :
    ours.footprint.races theirs.footprint = true := by
  obtain ⟨one, two, mine, ⟨yours, races⟩⟩ := races
  obtain ⟨reads, writes⟩ := covered.footprint one mine
  obtain ⟨otherReads, otherWrites⟩ := covers.footprint two yours
  exact NamesWithin.races reads writes otherReads otherWrites races

theorem encompasses_of {program : Program} (canonical : Canonical program) {root id : ElementId}
    (inside : Laws.Flow.Encompasses program root id) : Kernel.Admission.Flow.Concurrency.encompasses program root id = true := by
  unfold Kernel.Admission.Flow.Concurrency.encompasses
  exact mayRemove_of_removes canonical inside

/-- A use the law says conflicts with the other unit's acts on the thing, admission's table refuses. -/
theorem contends_sound {program : Program} (canonical : Canonical program) {other : Laws.Flow.Account}
    {closure : Kernel.Admission.Flow.Closure} (covers : Covers program other closure) {used : Laws.Flow.Use}
    {use : Kernel.Admission.Flow.Use} (thing : (useOf use).thing = used.thing) (named : (useOf use).named = used.named)
    (takes : used.takes = true → use.takes = true) (holds : Laws.Flow.Contends used other.toHandling) :
    Kernel.Admission.Flow.Concurrency.contends program use closure = true := by
  obtain ⟨tag, id, taking⟩ := use
  unfold Kernel.Admission.Flow.Concurrency.contends
  refine Bool.or_eq_true_iff.mpr ?_
  rcases holds with ⟨found, uses, same, either⟩ | ⟨unnamed, acted⟩
  · refine .inl ?_
    obtain ⟨⟨tag', id', taking'⟩, inside, thing', ⟨_, takes'⟩⟩ := covers.uses found uses
    refine List.any_eq_true.mpr ⟨_, inside, ?_⟩
    have alike := (thing'.trans same).trans thing.symm
    have taken : (taking' || taking) = true := Bool.or_eq_true_iff.mpr (either.imp takes' takes)
    clear thing thing'
    cases tag <;> cases tag' <;> simp_all [useOf] <;> decide +kernel
  · refine .inr ?_
    rw [← thing] at acted
    rw [← named] at unnamed
    cases tag with
    | writes => cases unnamed
    | signals =>
      rcases acted with opens | ends
      · simp only [List.contains_iff_mem.mpr (covers.opened id opens), Bool.true_or]
      · obtain ⟨inside, host⟩ := covers.ended id ends
        simp only [host, List.contains_iff_mem.mpr inside, Bool.and_self, Bool.or_true]
    | compensates =>
      rcases acted with opens | ends
      · obtain ⟨done, inside, same | around⟩ := covers.recorded id opens
        · exact List.any_eq_true.mpr ⟨done, inside, by simp only [same, BEq.rfl, Bool.true_or]⟩
        · exact List.any_eq_true.mpr ⟨done, inside, by simp only [encompasses_of canonical around, Bool.or_true]⟩
      · exact absurd ends (covers.kept id)

/-- **Two units the law says interfere, the check refuses.** -/
theorem interferes_sound {program : Program} (canonical : Canonical program) {own other : Laws.Flow.Account}
    {ours theirs : Kernel.Admission.Flow.Closure} (covered : Covers program own ours) (covers : Covers program other theirs)
    (holds : Laws.Flow.Interferes program own other) :
    Kernel.Admission.Flow.Concurrency.interferes program ours theirs = true := by
  unfold Kernel.Admission.Flow.Concurrency.interferes
  refine Bool.or_eq_true_iff.mpr ?_
  rcases holds with ⟨region, id, withdraws, ⟨exposed, removes⟩⟩ | ⟨used, uses, contends⟩
  · refine .inl ?_
    obtain ⟨withdrawal, inside, rfl⟩ := covered.withdraws region withdraws
    have may := mayRemove_of_removes canonical removes
    refine List.any_eq_true.mpr ⟨withdrawal, inside, Bool.or_eq_true_iff.mpr ?_⟩
    rcases covers.exposed id exposed with reached | ⟨use, held, rfl⟩
    · exact .inl (List.any_eq_true.mpr ⟨id, reached, may⟩)
    · exact .inr (List.any_eq_true.mpr ⟨use, held, may⟩)
  · obtain ⟨use, inside, thing, ⟨named, takes⟩⟩ := covered.uses used uses
    exact .inr (List.any_eq_true.mpr ⟨use, inside, contends_sound canonical covers thing named takes contends⟩)

/-! ## What each check searches under the order-invariant schedule -/

theorem concurrentBranches_scheduled {reading : Reading} {program : Program} {flow : Flow}
    (scheduled : program.options.branchSchedule = .orderInvariant) :
    Kernel.Admission.Flow.Concurrency.concurrentBranches reading program flow =
      if !((program.element? flow.source).bind (·.gateway?)).all fun (_, payload) =>
        (Kernel.Admission.Flow.routing payload).concurrent then none
      else
        let origin := program.element? flow.source <|> (program.boundary? flow.source).map (·.1)
        let walk := Kernel.Admission.Flow.Concurrency.stoppingAt ((Kernel.Admission.Flow.Level.sourceBlock program flow.source).map (·.1))
          (Kernel.Admission.Flow.Concurrency.sharedBy program origin origin)
        let branch (start : FlowId) : Kernel.Admission.Flow.Closure := Kernel.Admission.Flow.checkedWalk reading program
          { walk with mayWait := Kernel.Admission.Flow.Concurrency.heldBeside reading program flow.source }
          ((Kernel.Admission.Flow.flowTargets program [start]).map Kernel.Admission.Flow.Visit.enters)
        Kernel.Admission.Flow.Concurrency.branchesAgainst reading program walk (branch flow.id)
          (((Kernel.Admission.Flow.leaving program flow.source).filter (· != flow.id)).map branch) := by
  unfold Kernel.Admission.Flow.Concurrency.concurrentBranches
  simp only [scheduled]

/-- The check that finds nothing at an element found nothing for any mechanism that queues there. -/
theorem fanOutConflict_scheduled {reading : Reading} {program : Program} {element : Element}
    (scheduled : program.options.branchSchedule = .orderInvariant)
    (free : Kernel.Admission.Flow.Concurrency.fanOutConflict reading program element = none) :
    ∀ mechanism ∈ QueuingMechanism.all.filter (·.queuedAt == .element),
      Kernel.Admission.Flow.Concurrency.mechanismConflict mechanism reading program element = none := by
  unfold Kernel.Admission.Flow.Concurrency.fanOutConflict at free
  rw [scheduled] at free
  exact List.findSome?_eq_none_iff.mp free

end Kernel.Laws.Admission.Flow
