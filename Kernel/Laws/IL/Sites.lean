module

public import Kernel.IL.Types

/-! # Laws of the IL: where a reservation or a job may stand

The predicates naming the elements a reservation (`State.reserve`) or a job's anchor may stand at, which the state
invariant reads (`Kernel.Laws.State.Sited`). They read `Kernel.IL.Types`' queries by name and open no body, so the
state invariant does not rebuild when `Kernel.Laws.IL.Types`, which re-exports them, gains a lemma. Nothing executable
imports this module.
-/

public section

namespace Kernel.Laws.IL

open Kernel

/-- `element` is the identifier of a boundary of one of `program`'s elements. -/
@[expose] def BoundaryOf (program : Program) (element : ElementId) : Prop :=
  ∃ host ∈ program.elements, ∃ envelope, host.envelope? = some envelope ∧
    ∃ boundary ∈ envelope.boundaries, boundary.id = element

/-- `element` catches: an Event whose role is a catch's (`EventPayload.catch?`), or a start. -/
@[expose] def Catches (element : Element) : Prop :=
  (element.event?.bind (·.2.catch?)).isSome = true ∨ element.start?.isSome = true

/-- What a subscription may reserve: a boundary, or a catching element of the program without an envelope, a catch
Event or a start. -/
@[expose] def Reservable (program : Program) (element : ElementId) : Prop :=
  BoundaryOf program element ∨
    ∃ found ∈ program.elements, found.header.id = element ∧ found.envelope? = none ∧ Catches found

/-- The timeout listeners of the User Task `element` (R-N4), none for any other element. -/
@[expose] def timeoutsOf (program : Program) (element : ElementId) : List TaskTimeout :=
  (((program.element? element).bind (·.activity?)).bind (·.2.work.user?)).elim [] (·.timeouts)

/-- `element` is a User Task with a timeout listener. -/
@[expose] def TimesOut (program : Program) (element : ElementId) : Prop := (timeoutsOf program element).isEmpty = false

end Kernel.Laws.IL
