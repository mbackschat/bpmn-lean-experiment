module

public import Kernel.IL.Types.Expression
import all Kernel.IL.Types.Expression

/-! # Laws of the IL's expressions and copy lists

What a copy list's two readings hold, for the proofs that need them outside `Kernel.IL.Types.Expression`, whose bodies
only this module sees (guard 5). Nothing executable imports this module. -/

public section

namespace Kernel.Laws.IL

/-- `copiedMappings` holds exactly the mappings the list copies. -/
theorem mem_copiedMappings {copies : List VariableCopy} {mapping : Mapping} :
    mapping ∈ copiedMappings copies ↔ VariableCopy.copy mapping ∈ copies := by
  simp only [copiedMappings, List.mem_filterMap]
  constructor
  · rintro ⟨copy, held, gives⟩
    cases copy with
    | copy => cases gives; exact held
    | allVariables => cases gives
  · exact fun held => ⟨_, held, rfl⟩

/-- A single value copy copies its mapping. -/
theorem copiedMappings_copy {mapping : Mapping} : copiedMappings [.copy mapping] = [mapping] := by
  simp only [copiedMappings, List.filterMap_cons, List.filterMap_nil]

/-- An empty list copies no mapping. -/
theorem copiedMappings_nil : copiedMappings [] = [] := by simp only [copiedMappings, List.filterMap_nil]

/-- A value copy at the head of a list is its first copied mapping. -/
theorem copiedMappings_cons_copy {mapping : Mapping} {copies : List VariableCopy} :
    copiedMappings (.copy mapping :: copies) = mapping :: copiedMappings copies := by
  simp only [copiedMappings, List.filterMap_cons]

/-- A `variables="all"` entry copies no mapping. -/
theorem copiedMappings_cons_all {scopeLocal : Bool} {copies : List VariableCopy} :
    copiedMappings (.allVariables scopeLocal :: copies) = copiedMappings copies := by
  simp only [copiedMappings, List.filterMap_cons]

/-- `allVariables` holds exactly the `variables="all"` entries. -/
theorem mem_allVariables {copies : List VariableCopy} {scopeLocal : Bool} :
    scopeLocal ∈ allVariables copies ↔ VariableCopy.allVariables scopeLocal ∈ copies := by
  simp only [allVariables, List.mem_filterMap]
  constructor
  · rintro ⟨copy, held, gives⟩
    cases copy with
    | copy => cases gives
    | allVariables => cases gives; exact held
  · exact fun held => ⟨_, held, rfl⟩

end Kernel.Laws.IL
