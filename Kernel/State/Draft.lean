module

public import Kernel.State.Occurrence
public import Kernel.State.Slots

/-! # The running micro-step's draft

The facts a micro-step records while it runs and the one builder that turns them into its journal entry
(`Draft.transition`), so a fact the journal gains is copied in one place. Part of `Kernel.State`, which re-exports it.
-/

public section

namespace Kernel

/-- A scope occurrence a removal took, with the variables it held then: the frame a cancelled occurrence's end
listeners still read and write in, as CIB runs them before it removes the execution (`PvmExecutionImpl.java:362-368`). -/
structure RemovedFrame where
  entry : ScopeOccurrence
  variables : Variables

/-- The facts of the micro-step in progress, which `Kernel.Step` turns into one `Transition`. `cancelled` holds the
occurrences cancelled whose end listeners had not raised (`State.endRaised`), for `Hooks.cancelled` after the
micro-step, and `frames` the scope occurrences removed with them, in removal order. -/
structure Draft where
  started : List StartedFact := []
  ended : List (OccurrenceKey × Terminal) := []
  cancelled : List Occurrence := []
  ready : List OccurrenceKey := []
  activated : List OccurrenceKey := []
  instances : List InstanceFact := []
  writes : List WriteFact := []
  dropped : List DroppedFact := []
  opened : List OpenedFact := []
  decisions : List DecisionFact := []
  frames : List RemovedFrame := []
  /-- How many of the micro-step's writes (`State.writes`, the first ones) a stage already offered to the open
  Conditional items (`Step.offerEntry`, `Step.offerBegun`) or a raise or a catch carries to its catcher (`State.carryUnoffered`), so
  `Step.conclude` offers only the rest: a write is offered only to the items open when it was made, but for an
  instance's delayed writes, which its root start Event's begin offers to the root's Event Sub-Process starts opened
  after them (`Step.offerDelayed`, CIB-INT-0100). -/
  offered : Nat := 0

/-- The journal entry of the micro-step that drafted `draft`: `cause` ran it, at `element` where it has one, in the scope
occurrence `owner`. `cancelled`, `frames` and `offered` serve the running micro-step alone and are not journalled. -/
def Draft.transition (draft : Draft) (cause : Cause) (element : Option ElementId) (owner : ScopeOccurrenceId) : Transition :=
  { cause, element, owner, started := draft.started, ended := draft.ended, ready := draft.ready, activated := draft.activated
    instances := draft.instances, writes := draft.writes, dropped := draft.dropped
    opened := draft.opened, decisions := draft.decisions }

end Kernel
