module

public import Kernel.State.Occurrence

/-! # The running micro-step's draft

The facts a micro-step records while it runs and the one builder that turns them into its journal entry
(`Draft.transition`), so a fact the journal gains is copied in one place. Part of `Kernel.State`, which re-exports it.
-/

public section

namespace Kernel

/-- The facts of the micro-step in progress, which `Kernel.Step` turns into one `Transition`. `cancelled` holds the
occurrences cancelled, for `Hooks.cancelled` after the micro-step. -/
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
  /-- How many of the micro-step's writes (`State.writes`, the first ones) a begin already offered to the open
  Conditional items before it opened its own (`Step.offerBegun`), so `Step.conclude` offers only the rest: a write is
  offered only to the items open when it was made. -/
  offered : Nat := 0

/-- The journal entry of the micro-step that drafted `draft`: `cause` ran it, at `element` where it has one, in the scope
occurrence `owner`. `cancelled` and `offered` serve the running micro-step alone and are not journalled. -/
def Draft.transition (draft : Draft) (cause : Cause) (element : Option ElementId) (owner : ScopeOccurrenceId) : Transition :=
  { cause, element, owner, started := draft.started, ended := draft.ended, ready := draft.ready, activated := draft.activated
    instances := draft.instances, writes := draft.writes, dropped := draft.dropped
    opened := draft.opened, decisions := draft.decisions }

end Kernel
