module

public import Kernel.Admission.Flow.Concurrency
public import Kernel.Laws.Admission.Flow.Level
import all Kernel.Admission.Flow.Concurrency

/-! # Laws of the split check: what a branch of a split may release

`heldBeside_sound`: an element `Kernel.Admission.Flow.Concurrency.heldBeside` says no occurrence of which is held when a
split fires, the law says so too (`Kernel.Laws.Flow.HeldBeside`), which is the walk checker's premise `waits`
(`checkedWalk_sound`) for a split's branches. Its premise `twice`, that `levelOnce` finds every level the law says may be
open twice, is the bridge from `runsTwice` to the law's `RunsTwice` at that level, which this module leaves open. -/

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

end Kernel.Laws.Admission.Flow
