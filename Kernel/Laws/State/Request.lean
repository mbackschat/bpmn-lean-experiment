module

public import Kernel.State.Request
import all Kernel.State.Request

/-! # Laws of host evaluation requests

`Value.identical`, the key equality of a script request's bindings, is equality, so an answer keyed by a request's
content is the answer to exactly the requests with that content
([script semantics](../../../docs/kernel/semantics/SCRIPT-SEMANTICS-SPEC.md#host-evaluated-values-inside-a-transition),
item 8). Nothing executable imports this module.
-/

public section

namespace Kernel.Laws.State

open Kernel

mutual
theorem identical_iff_eq : ∀ (left right : Value), Value.identical left right = true ↔ left = right
  | .null _, right => by cases right <;> simp [Value.identical]
  | .bool _, right => by cases right <;> simp [Value.identical]
  | .int _ _, right => by cases right <;> simp [Value.identical]
  | .decimal _ _, right => by cases right <;> simp [Value.identical]
  | .double _, right => by cases right <;> simp [Value.identical]
  | .date _, right => by cases right <;> simp [Value.identical]
  | .string _, right => by cases right <;> simp [Value.identical]
  | .stringList _, right => by cases right <;> simp [Value.identical]
  | .list items, right => by
    cases right <;> simp [Value.identical, identicalItems_iff_eq items]
  | .map entries, right => by
    cases right <;> simp [Value.identical, identicalBindings_iff_eq entries]
  | .opaque _, right => by cases right <;> simp [Value.identical]

theorem identicalItems_iff_eq : ∀ (left right : List Value), Value.identicalItems left right = true ↔ left = right
  | [], right => by cases right <;> simp [Value.identicalItems]
  | item :: items, right => by
    cases right <;> simp [Value.identicalItems, identical_iff_eq item, identicalItems_iff_eq items]

theorem identicalBindings_iff_eq :
    ∀ (left right : List (String × Value)), Value.identicalBindings left right = true ↔ left = right
  | [], right => by cases right <;> simp [Value.identicalBindings]
  | (name, value) :: entries, right => by
    cases right with
    | nil => simp [Value.identicalBindings]
    | cons entry rest =>
      obtain ⟨other, found⟩ := entry
      simp [Value.identicalBindings, identical_iff_eq value, identicalBindings_iff_eq entries, and_assoc]
end

/-- Two requests ask the same exactly when they are equal. -/
theorem sameKey_iff_eq (left right : ScriptRequest) : left.sameKey right = true ↔ left = right := by
  obtain ⟨format, source, bindings⟩ := left
  obtain ⟨format', source', bindings'⟩ := right
  simp [ScriptRequest.sameKey, identicalBindings_iff_eq, and_assoc]

end Kernel.Laws.State
