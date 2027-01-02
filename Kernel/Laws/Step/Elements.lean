module

public import Kernel.Laws.Step.Kinds

/-! # Laws of the step function: what an element's typed views carry

`Element` is guarded, so splitting one on its constructors belongs to `Kernel.Step`'s laws: a typed view an element
gives (`Element.start?`, `Element.scope?`) carries the element's own header. The feature laws that read a start Event
or a Scope found among an occurrence's children read its identifier through these. The module reads no body. Nothing
executable imports it.
-/

@[expose] public section

namespace Kernel.Laws.Step

open Kernel

/-- A start Event's header is its element's. -/
theorem start?_header {element : Element} {header : Header} {payload : StartPayload}
    (typed : element.start? = some (header, payload)) : element.header = header := by
  cases element <;> simp_all [Laws.IL.start?_start, Laws.IL.header_start, Laws.IL.start?_activity,
    Laws.IL.start?_event, Laws.IL.start?_scope, Laws.IL.start?_gateway]

/-- A Scope's start that stands its `asyncBefore` as a job is one of its children, read under its identifier
as `Feature.Flow.openJob` reads a child. -/
theorem standingScopeStart?_declared {program : Program} {scope start : ElementId}
    (stands : program.standingScopeStart? scope = some start) :
    ((program.children (some scope)).any fun child => (program.element? child.header.id).any (·.declares start)) = true := by
  obtain ⟨child, member, _, started⟩ := Laws.IL.standingScopeStart?_child stands
  obtain ⟨_, typed, named⟩ := started
  refine List.any_eq_true.mpr ⟨child, member, ?_⟩
  rw [← named, ← start?_header typed]
  exact Laws.IL.element?_declares (Laws.IL.mem_children member)

/-- An element whose Event view is `(header, payload)` carries no envelope, stands each of its marks as a job, and is
begun without a flow exactly where none arrives (`Laws.IL.marks_event`). -/
theorem marks_of_event {element : Element} {header : Header} {payload : EventPayload}
    (evented : element.event? = some (header, payload)) :
    element.envelope? = none ∧ element.jobBefore = payload.envelope.asyncBefore ∧
      element.jobAfter = payload.envelope.asyncAfter ∧ element.beginsImplicitly = element.incoming.isEmpty := by
  cases element <;> simp only [Laws.IL.event?_event, Laws.IL.event?_activity, Laws.IL.event?_scope,
    Laws.IL.event?_gateway, Laws.IL.event?_start, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at evented
  obtain ⟨rfl, rfl⟩ := evented
  exact Laws.IL.marks_event _ _

/-- A Scope's header is its element's. -/
theorem scope?_header {element : Element} {header : Header} {payload : ScopePayload}
    (typed : element.scope? = some (header, payload)) : element.header = header := by
  cases element <;> simp_all [Laws.IL.scope?_scope, Laws.IL.header_scope, Laws.IL.scope?_activity,
    Laws.IL.scope?_event, Laws.IL.scope?_gateway, Laws.IL.scope?_start]

/-- An element that reads as a Scope is that Scope. -/
theorem scope?_some {element : Element} {header : Header} {payload : ScopePayload}
    (typed : element.scope? = some (header, payload)) : element = .scope header payload := by
  cases element <;> simp_all [Laws.IL.scope?_scope, Laws.IL.scope?_activity, Laws.IL.scope?_event,
    Laws.IL.scope?_gateway, Laws.IL.scope?_start]

/-- An element that reads as an Activity is that Activity. -/
theorem activity?_some {element : Element} {header : Header} {payload : ActivityPayload}
    (typed : element.activity? = some (header, payload)) : element = .activity header payload := by
  cases element <;> simp_all [Laws.IL.activity?_activity, Laws.IL.activity?_scope, Laws.IL.activity?_event,
    Laws.IL.activity?_gateway, Laws.IL.activity?_start]

/-- An element that reads as a start Event is that start Event. -/
theorem start?_some {element : Element} {header : Header} {payload : StartPayload}
    (typed : element.start? = some (header, payload)) : element = .start header payload := by
  cases element <;> simp_all [Laws.IL.start?_start, Laws.IL.start?_activity, Laws.IL.start?_event,
    Laws.IL.start?_scope, Laws.IL.start?_gateway]

/-- A gateway's outgoing flows are its payload's. -/
theorem gateway?_outgoing {element : Element} {header : Header} {payload : GatewayPayload}
    (typed : element.gateway? = some (header, payload)) : element.outgoing = payload.outgoing := by
  cases element <;> simp_all [Laws.IL.gateway?_gateway, Laws.IL.outgoing_gateway, Laws.IL.gateway?_activity,
    Laws.IL.gateway?_scope, Laws.IL.gateway?_event, Laws.IL.gateway?_start]

/-- A gateway's header is its element's. -/
theorem gateway?_header {element : Element} {header : Header} {payload : GatewayPayload}
    (typed : element.gateway? = some (header, payload)) : element.header = header := by
  cases element <;> simp_all [Laws.IL.gateway?_gateway, Laws.IL.header_gateway, Laws.IL.gateway?_activity,
    Laws.IL.gateway?_scope, Laws.IL.gateway?_event, Laws.IL.gateway?_start]

/-- An Event's outgoing flows are its payload's. -/
theorem event?_outgoing {element : Element} {header : Header} {payload : EventPayload}
    (typed : element.event? = some (header, payload)) : element.outgoing = payload.outgoing := by
  cases element <;> simp_all [Laws.IL.event?_event, Laws.IL.outgoing_event, Laws.IL.event?_activity,
    Laws.IL.event?_scope, Laws.IL.event?_gateway, Laws.IL.event?_start]

/-- An element with an envelope is an Activity or a Scope carrying it. -/
theorem envelope?_some {element : Element} {envelope : Envelope} (typed : element.envelope? = some envelope) :
    (∃ header payload, element = .activity header payload ∧ payload.envelope = envelope) ∨
      ∃ header payload, element = .scope header payload ∧ payload.envelope = envelope := by
  cases element <;> simp_all [Laws.IL.envelope?_activity, Laws.IL.envelope?_scope, Laws.IL.envelope?_event,
    Laws.IL.envelope?_gateway, Laws.IL.envelope?_start] <;> exact ⟨_, _, ⟨rfl, rfl⟩, typed⟩

end Kernel.Laws.Step
