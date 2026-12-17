module

public import Kernel.Proofs.Concurrency.EqualTerminate
public import Kernel.Laws.State.Nested

/-! # Spike: where a Terminate End's removal is anchored

`Removal.Anchors` is a fact of the one unit, read off where its token lies (`anchors_of_lies`). It needs the token placed as
`LiesIn` says and not only as `PlacedIn` does: a token placed one IL level below its scope occurrence would clear the
enclosing Scope. -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal

open Kernel Kernel.Laws.State
open Kernel.Laws.IL (ILNested)

/-- **The removal of a Terminate End is anchored where its token lies**: in an occurrence of the Scope that holds it, or at
the level of the process it belongs to, the instance's or one a Call binds. `level` is what `LiesIn.called` leaves open: it
places every element of a called process in the called root, one inside a Sub-Process of it included. `binds` is admission's
(`work.call.ambiguous`). -/
theorem anchors_of_lies {program : Program} (il : ILNested program) (unique : (program.elements.map (·.header.id)).Nodup)
    {entry : ScopeOccurrence} {d : ElementId} {header : Header} {element : Element} (found : program.element? d = some element)
    (heads : element.header = header) (lies : LiesIn program entry d) (proper : entry.element ≠ some d)
    (binds : ∀ callElement ∈ program.elements, ∀ call payload work, callElement.activity? = some (call, payload) →
      payload.work.call? = some work →
      ∀ one ∈ program.calledProcessFor program.options.calledElementResolution (program.callerDeployment callElement.header) work,
        ∀ two ∈ program.calledProcessFor program.options.calledElementResolution (program.callerDeployment callElement.header) work,
          one = two)
    (level : entry.calledInstance.isSome = true → entry.element ≠ header.parent → header.parent = none) :
    Removal.Anchors program (terminated header) entry := by
  have parent : ilParent program d = header.parent := by rw [ilParent_of_element found, heads]
  have named : program.element? header.id = some element := by rw [← heads]; exact Laws.IL.element?_self found
  cases lies with
  | root none_ top process =>
    exact .level (show header.parent = none from parent ▸ top) rfl named (fun _ => process element found) fun call held => by rw [none_] at held; cases held
  | top none_ member =>
    obtain ⟨other, inside, same⟩ := member
    have one : other = element := by
      have again := Laws.IL.element?_header found
      exact Laws.Compensation.same_of_nodup_map unique (Laws.IL.mem_children inside) (Laws.IL.element?_mem found) (same.trans again.symm)
    refine .level ?_ rfl named (fun _ => il.tops other inside element (same.symm ▸ found)) fun call held => by rw [none_] at held; cases held
    rw [← heads, ← one]
    exact Laws.IL.children_parent inside
  | inside held under =>
    have up := parent ▸ under
    obtain ⟨scope, known, within⟩ := il.parentsScoped d element _ found (heads ▸ up)
    exact .root up held known fun _ => within
  | self held => exact absurd held proper
  | called instance_ held callFound activity work known process member definition =>
    rw [found] at known
    cases known
    by_cases same : entry.element = header.parent
    · have up := same.symm.trans held
      obtain ⟨scope, known, within⟩ := il.parentsScoped d element _ found (heads ▸ up)
      exact .root up held known fun _ => within
    · refine .level (level instance_ same) rfl named (fun none_ => by rw [none_] at held; cases held) fun call at_ => ?_
      rw [held] at at_
      cases at_
      refine .intro callFound activity work fun other bound => ?_
      rw [binds _ (Laws.IL.element?_mem callFound) _ _ _ activity work other bound _ member, process, Option.map_some, definition]

end Kernel.Proofs.Concurrency.Equal
