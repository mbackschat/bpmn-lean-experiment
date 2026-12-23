module

public import Kernel.Laws.IL.Types

/-! # Laws of the step function: an element is of one kind

`Element` is guarded, so splitting one on its constructors belongs to `Kernel.Step`'s laws: an element with one typed view
(`Element.activity?`, `Element.event?`, `Element.gateway?`, `Element.start?`) has no other. The laws of flow admission read
these facts and the feature laws read them through `Kernel.Laws.Step.Elements`, so the module stands on the IL's laws alone.
It reads no body. Nothing executable imports it.
-/

@[expose] public section

namespace Kernel.Laws.Step

open Kernel

/-- An Activity is no Scope. -/
theorem activity?_scope? {element : Element} (typed : element.activity?.isSome) : element.scope? = none := by
  cases element <;> simp_all [Laws.IL.activity?_activity, Laws.IL.scope?_activity, Laws.IL.activity?_event,
    Laws.IL.activity?_scope, Laws.IL.activity?_gateway, Laws.IL.activity?_start]

/-- A start Event is no Activity, no Scope, and holds no boundary. -/
theorem start?_alone {element : Element} (typed : element.start?.isSome) :
    element.activity? = none ∧ element.scope? = none ∧ element.envelope? = none := by
  cases element <;> simp_all [Laws.IL.start?_activity, Laws.IL.start?_event, Laws.IL.start?_scope, Laws.IL.start?_gateway,
    Laws.IL.activity?_start, Laws.IL.scope?_start, Laws.IL.envelope?_start]

/-- An Event is no Activity. -/
theorem event?_activity? {element : Element} (typed : element.event?.isSome) : element.activity? = none := by
  cases element <;> simp_all [Laws.IL.event?_activity, Laws.IL.event?_scope, Laws.IL.event?_gateway, Laws.IL.event?_start,
    Laws.IL.activity?_event]

/-- An Event is no Scope. -/
theorem event?_scope? {element : Element} (typed : element.event?.isSome) : element.scope? = none := by
  cases element <;> simp_all [Laws.IL.event?_activity, Laws.IL.event?_scope, Laws.IL.event?_gateway, Laws.IL.event?_start,
    Laws.IL.scope?_event]

/-- An element of a kind that is no Scope is none where the program finds it. -/
theorem unscoped_of {α : Type} {view : Element → Option α} (none_ : ∀ {element : Element}, (view element).isSome → element.scope? = none)
    {program : Program} {id : ElementId} (typed : ((program.element? id).bind view).isSome = true) :
    (program.element? id).bind (·.scope?) = none := by
  cases found : program.element? id with
  | none => rfl
  | some element => rw [found] at typed; exact none_ typed

/-- An Event's header is its element's. -/
theorem event?_header {element : Element} {header : Header} {payload : EventPayload}
    (typed : element.event? = some (header, payload)) : header = element.header := by
  cases element <;> simp_all [Laws.IL.event?_event, Laws.IL.event?_activity, Laws.IL.event?_scope, Laws.IL.event?_gateway,
    Laws.IL.event?_start, Laws.IL.header_event]

/-- A Gateway is no Event and holds no boundary. -/
theorem gateway?_alone {element : Element} (typed : element.gateway?.isSome) :
    element.event? = none ∧ element.envelope? = none := by
  cases element <;> simp_all [Laws.IL.gateway?_activity, Laws.IL.gateway?_scope, Laws.IL.gateway?_event,
    Laws.IL.gateway?_start, Laws.IL.event?_gateway, Laws.IL.envelope?_gateway]

/-- A Gateway's incoming flows are its payload's. -/
theorem gateway?_incoming {element : Element} {header : Header} {payload : GatewayPayload}
    (typed : element.gateway? = some (header, payload)) : element.incoming = payload.incoming := by
  cases element <;> simp_all [Laws.IL.gateway?_gateway, Laws.IL.gateway?_activity, Laws.IL.gateway?_scope,
    Laws.IL.gateway?_event, Laws.IL.gateway?_start, Laws.IL.incoming_gateway]

end Kernel.Laws.Step
