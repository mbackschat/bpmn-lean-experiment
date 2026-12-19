module

public import Kernel.State

/-! # Entering a called process instance

The scope occurrence a Call Activity's called process instance roots in, and the name it takes (`InstanceName.calledBy`).
Part of the State layer, above `Kernel.State`; its one caller, `Kernel.Feature.Work.Call`, imports it directly.
-/

public section

namespace Kernel

namespace State

/-- Enter the called process instance of the Call occurrence `call`, with the given variables: a scope occurrence
that is the called instance's root, recording the definition the Call bound for this instance and the business key
its `camunda:in businessKey` gave it, if any. The instance is named by
the Call's authored identifier (`Program.publicId`), so a Call in another deployment's process that a program carries
as a renamed copy names its instance as that process's own deployment does (PC-SCOPE-03). -/
def enterCalled (state : State) (program : Program) (call : Occurrence) (variables : List (String × Value))
    (definition : DefinitionRef) (businessKey : Option String := none) : State × ScopeOccurrenceId :=
  let caller := state.instanceOf call.scope
  let callerKey := state.keyOf call
  let (state, id) := state.enterScope call.element call.scope variables (some call.id)
  let name := caller.calledBy (program.publicId call.element) call.activation
  ({ state with
      scopeMap := state.scopeMap.modify id fun occurrence => { occurrence with calledInstance := some name }
      calledIn := countMark state.calledIn [name]
      slots := { state.slots with instances := state.slots.instances.insert id { businessKey, definition := some definition } }
      draft := { state.draft with
        writes := state.draft.writes ++ entryFacts (.instance name) (.instance name) ∅
          (Variables.ofBindings variables).toList
        instances := state.draft.instances ++
        [{ processInstanceId := name, definition := some definition, businessKey, caller := some callerKey }] } }, id)

end State

end Kernel
