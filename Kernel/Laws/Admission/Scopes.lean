module

public import Kernel.Admission.Scopes
public import Kernel.Laws.Flow.Walk
import all Kernel.Admission.Scopes
import Kernel.Laws.IL.Types

/-! # Laws of Scope admission: every admitted parent chain ends

`Kernel.Admission.Scopes.membership` refuses a program one of whose parent chains does not reach the process level within
fewer elements than the program holds (`rooted`), a parent cycle among them. `rooted` decides the law's `ChainEnds`
(`rooted_iff`), so an admitted program's chains all end (`membership_chainEnds`), which bounds the admission readers that
climb or descend a parent chain on a fuel bound of the element count (`Kernel.Laws.Admission.Flow.ancestors_settled`,
`declaredIn_admitted`). A Scope `isTransaction` reads as one is a Transaction (`transaction_of_isTransaction`).
-/

public section

namespace Kernel.Laws.Admission.Scopes

open Kernel Kernel.Admission.Scopes

/-- `rooted` decides whether a parent chain ends within its fuel. -/
theorem rooted_iff {program : Program} :
    ∀ {fuel : Nat} {parent : Option ElementId}, rooted program fuel parent = true ↔ Laws.Flow.ChainEnds program fuel parent := by
  intro fuel
  induction fuel with
  | zero =>
    intro parent
    cases parent with
    | none => simp only [rooted, true_iff]; exact .top
    | some id => simp only [rooted, Bool.false_eq_true, false_iff]; intro ends; cases ends
  | succ smaller ih =>
    intro parent
    cases parent with
    | none => simp only [rooted, true_iff]; exact .top
    | some id =>
      simp only [rooted, Option.any_eq_true]
      constructor
      · rintro ⟨element, found, ended⟩
        exact .up found (ih.mp ended)
      · intro ends
        cases ends with
        | up found ended => exact ⟨_, found, ih.mpr ended⟩

/-- On an admitted program every element's parent chain reaches the process level within fewer elements than the
program holds. -/
theorem membership_chainEnds {program : Program} (admitted : membership program = none) :
    ∀ element ∈ program.elements, Laws.Flow.ChainEnds program (program.elements.length - 1) element.header.parent := by
  unfold membership at admitted
  dsimp only at admitted
  split at admitted
  · rename_i holds
    simp only [Bool.and_eq_true, List.all_eq_true] at holds
    exact fun element seated => rooted_iff.mp (holds.2 element seated)
  · cases admitted

/-- On an admitted program every element's parent is a Scope. -/
theorem membership_parent {program : Program} (admitted : membership program = none) {element : Element}
    (seated : element ∈ program.elements) {parent : ElementId} (named : element.header.parent = some parent) :
    ∃ scope, program.element? parent = some scope ∧ scope.scope?.isSome = true := by
  unfold membership at admitted
  dsimp only at admitted
  split at admitted
  · rename_i holds
    simp only [Bool.and_eq_true, List.all_eq_true] at holds
    have member := holds.1.1.1.1 element seated
    rw [named, Option.all_some] at member
    cases found : program.element? parent with
    | none => simp [found] at member
    | some scope =>
      simp only [found, Option.bind_some, Option.any_eq_true] at member
      obtain ⟨view, viewed, _⟩ := member
      exact ⟨scope, rfl, by rw [viewed]; rfl⟩
  · cases admitted

/-- On an admitted program every element a called process lists names no parent. -/
theorem membership_called {program : Program} (admitted : membership program = none) {process : CalledProcess}
    (listed : process ∈ program.processes) {child : ElementId} (inside : child ∈ process.children) {element : Element}
    (found : program.element? child = some element) : element.header.parent = none := by
  unfold membership at admitted
  dsimp only at admitted
  split at admitted
  · rename_i holds
    simp only [Bool.and_eq_true, List.all_eq_true] at holds
    have called := (holds.1.1.2 process listed).2 child inside
    simpa only [found, beq_iff_eq, Option.some.injEq] using called
  · cases admitted

/-- No called process of an admitted program lists a child twice. -/
theorem membership_nodup {program : Program} (admitted : membership program = none) {process : CalledProcess}
    (listed : process ∈ program.processes) : process.children.Nodup := by
  unfold membership at admitted
  dsimp only at admitted
  split at admitted
  · rename_i holds
    simp only [Bool.and_eq_true, List.all_eq_true] at holds
    exact (Laws.IL.eraseDups_sublist process.children).eq_of_length (beq_iff_eq.mp (holds.1.1.2 process listed).1) ▸
      Laws.IL.eraseDups_nodup process.children
  · cases admitted

/-- On an admitted program the first called process listing an identifier one of them lists is that one: no two list
it. -/
theorem membership_unshared {program : Program} (admitted : membership program = none) {process : CalledProcess}
    (listed : process ∈ program.processes) {child : ElementId} (inside : child ∈ process.children) :
    program.processes.find? (·.children.contains child) = some process := by
  unfold membership at admitted
  dsimp only at admitted
  split at admitted
  · rename_i holds
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at holds
    have unshared := holds.1.2
    have lists : process.children.contains child = true := List.contains_iff_mem.mpr inside
    obtain ⟨first, found⟩ := Option.isSome_iff_exists.mp (List.find?_isSome (p := fun other : CalledProcess => other.children.contains child) |>.mpr ⟨process, listed, lists⟩)
    rw [found]
    by_cases same : first = process
    · rw [same]
    exfalso
    obtain ⟨index, atIndex⟩ := List.mem_iff_getElem?.mp listed
    obtain ⟨firstIndex, atFirst⟩ := List.mem_iff_getElem?.mp (List.mem_of_find?_eq_some found)
    have apart : firstIndex ≠ index := fun named => same (Option.some.inj (by rw [← atFirst, named, atIndex]))
    have shares : first.children.contains child = true := List.find?_some (p := fun other : CalledProcess => other.children.contains child) found
    rw [List.any_eq_false] at unshared
    refine unshared (first, firstIndex) (List.mem_zipIdx_iff_getElem?.mpr atFirst) ?_
    refine List.any_eq_true.mpr ⟨(process, index), List.mem_zipIdx_iff_getElem?.mpr atIndex, ?_⟩
    show (firstIndex != index && first.children.any process.children.contains) = true
    rw [Bool.and_eq_true, bne_iff_ne]
    exact ⟨apart, List.any_eq_true.mpr ⟨child, List.contains_iff_mem.mp shares, lists⟩⟩
  · cases admitted

/-- A Scope `isTransaction` reads as one is a Transaction. -/
theorem transaction_of_isTransaction {payload : ScopePayload} (transaction : isTransaction payload = true) :
    ∃ record, payload.kind = .transaction record := by
  unfold Kernel.Admission.Scopes.isTransaction Kernel.Admission.Scopes.transaction? at transaction
  cases kind : payload.kind with
  | transaction record => exact ⟨record, rfl⟩
  | embedded => simp [kind] at transaction
  | eventSubProcess start interrupting => simp [kind] at transaction

/-- An Event Sub-Process Scope is one `eventSubProcess?` reads, with its kind's start. -/
theorem eventSubProcess?_of_kind {payload : ScopePayload} {start : Subscription} {declared : Bool}
    (kind : payload.kind = .eventSubProcess start declared) : eventSubProcess? payload = some (start, declared) := by
  simp only [Kernel.Admission.Scopes.eventSubProcess?, kind]

/-- `eventSubProcess?` reads a start and flag off exactly the Event Sub-Process kinds declaring them. -/
theorem eventSubProcess?_eq_some {payload : ScopePayload} {start : Subscription} {declared : Bool} :
    eventSubProcess? payload = some (start, declared) ↔ payload.kind = .eventSubProcess start declared := by
  unfold Kernel.Admission.Scopes.eventSubProcess?
  cases payload.kind <;> simp

end Kernel.Laws.Admission.Scopes
