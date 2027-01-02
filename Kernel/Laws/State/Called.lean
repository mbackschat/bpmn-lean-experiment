module

public import Kernel.Laws.State
import all Kernel.State.Called

/-! # Laws of the kernel state: entering a called process instance

What `Kernel.State.Called` computes: a Call's called root is the running unit's next scope occurrence, recording the
instance it names and the definition it bound (`enterCalled_eq`, `enterCalled_root`); the name's laws are
`Kernel.Laws.State.Key`'s. The one module that sees `Kernel.State.Called`'s bodies; it re-exports
`Kernel.Laws.State`. Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.State

open Kernel

/-- A Call enters its called root as the running unit's next issue, below its own scope occurrence, with the following
issue as its order position, recording the instance it names and the definition it bound; the other scope occurrences,
issued before, stay as they were. -/
theorem enterCalled_eq (state : State) (program : Program) (call : Occurrence) (variables : List (String × Value))
    (definition : DefinitionRef) (businessKey : Option String) :
    state.enterCalled program call variables definition businessKey =
      ({ state with
          issueNext := state.issueNext + 1 + 1
          issued := (state.issued.insert (.fresh state.issuing state.issueNext)
            (.scope { parent := call.scope, element := call.element })).insert (.fresh state.issuing (state.issueNext + 1)) .position
          scopeMap := state.scopeMap.insert (call.scope.child call.element (.fresh state.issuing state.issueNext))
                                     { id := call.scope.child call.element (.fresh state.issuing state.issueNext)
                                       element := some call.element, position := .fresh state.issuing (state.issueNext + 1)
                                       occurrence := some call.id
                                       calledInstance := some ((state.instanceOf call.scope).calledBy
                                         (program.publicId call.element) call.activation) }
          owners := ownersPut (ownersDrop state.owners (call.scope.child call.element (.fresh state.issuing state.issueNext))
            (ownerIn state.scopeMap (call.scope.child call.element (.fresh state.issuing state.issueNext))))
            (call.scope.child call.element (.fresh state.issuing state.issueNext)) (some call.id)
          variables := state.variables.insert (call.scope.child call.element (.fresh state.issuing state.issueNext))
            (Variables.ofBindings variables)
          draft := { state.draft with
            instances := state.draft.instances ++ [{
               processInstanceId := (state.instanceOf call.scope).calledBy (program.publicId call.element) call.activation
               definition, businessKey, caller := state.keyOf call }]
            writes := state.draft.writes ++ State.entryFacts
              (.instance ((state.instanceOf call.scope).calledBy (program.publicId call.element) call.activation))
              (.instance ((state.instanceOf call.scope).calledBy (program.publicId call.element) call.activation)) ∅
              (Variables.ofBindings variables).toList }
          slots := { state.slots with
            instances := state.slots.instances.insert (call.scope.child call.element (.fresh state.issuing state.issueNext))
              { businessKey, definition := some definition } }
          busyCount := busyUnmark (busyMark state.busyCount (call.scope.child call.element (.fresh state.issuing state.issueNext)).parent?.toList)
            ((state.scopeMap[call.scope.child call.element (.fresh state.issuing state.issueNext)]?).toList.filterMap (·.parent))
          idled := idleReport state.idled state.issuing (call.scope.child call.element (.fresh state.issuing state.issueNext) ::
            (state.scopeMap[call.scope.child call.element (.fresh state.issuing state.issueNext)]?).toList.filterMap (·.parent))
          reachIn := reachUnmark (reachMark state.reachIn
              ({ id := call.scope.child call.element (.fresh state.issuing state.issueNext), element := some call.element,
                 position := .fresh state.issuing (state.issueNext + 1), occurrence := some call.id } : ScopeOccurrence).elementReach)
            ((state.scopeMap[call.scope.child call.element (.fresh state.issuing state.issueNext)]?).toList.flatMap ScopeOccurrence.elementReach), reporting := state.reachReported ((({ id := call.scope.child call.element (.fresh state.issuing state.issueNext), element := some call.element, position := .fresh state.issuing (state.issueNext + 1), occurrence := some call.id } : ScopeOccurrence).elementReach ++ (state.scopeMap[call.scope.child call.element (.fresh state.issuing state.issueNext)]?).toList.flatMap ScopeOccurrence.elementReach).map (·.1))
          calledIn := countMark (countUnmark state.calledIn
            ((state.scopeMap[call.scope.child call.element (.fresh state.issuing state.issueNext)]?).toList.filterMap (·.calledInstance)))
            [(state.instanceOf call.scope).calledBy (program.publicId call.element) call.activation]
          leftInstances := leftRecord state.leftInstances
            ((state.scopeMap[call.scope.child call.element (.fresh state.issuing state.issueNext)]?).toList.filterMap (·.calledInstance)) },
        call.scope.child call.element (.fresh state.issuing state.issueNext)) := by
  simp only [State.enterCalled, enterScope_eq, Keyed.modify_insert_self, calledAt_def]

/-- A Call's called root calls an instance and has the instance entry recording the definition the Call bound, whatever
identifiers stood before. -/
theorem enterCalled_root (state : State) (program : Program) (call : Occurrence) (variables : List (String × Value))
    (definition : DefinitionRef) (businessKey : Option String) :
    (∃ root ∈ (state.enterCalled program call variables definition businessKey).1.scopes,
      root.id = (state.enterCalled program call variables definition businessKey).2 ∧ root.calledInstance.isSome) ∧
    (state.enterCalled program call variables definition businessKey).1.slots.instances[
      (state.enterCalled program call variables definition businessKey).2]? = some { businessKey, definition := some definition } := by
  simp only [State.enterCalled, enterScope_eq, Keyed.modify_insert_self, scopes_eq]
  refine ⟨⟨_, mem_scopeList.mpr ⟨_, Std.ExtTreeMap.getElem?_insert_self⟩, ?_, ?_⟩, by simp⟩ <;>
    simp

end Kernel.Laws.State
