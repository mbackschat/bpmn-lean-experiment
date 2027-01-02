module

public import Kernel.State
import Kernel.Laws.State

/-! # Laws of the kernel state: a committed state

What every committed state has and a state inside a closure need not: no unit key outlives its closure, so no unit has
a transition and no token or signal is queued (DC4), and every identity the closure issued was compacted to its committed form, so the issue table is
empty (DC12). An input step starts from a committed state (`State.initial` or a commit's result), so the laws of one
step take `Committed` of its before-state where a clause names the before-state's identities or its unit keys. A
committed state also reports every idle scope occurrence other than the root and the frames (`IdleTracked`), which the next closure's
idle index starts from (`Step.IdleRanked.seeded`). -/

public section

namespace Kernel.Laws.State

/-- Every scope occurrence other than the root that `s` holds idle and that is no frame, which no idle check completes, is reported under some unit (`State.idled`): what a
commit leaves (`Step.idleSeed`) and a closure keeps, since a micro-step keeps every report and reports what it leaves
idle (`Laws.Step.QueuedBy`). -/
@[expose] def IdleTracked (s : State) : Prop :=
  ∀ entry ∈ s.scopes, entry.frame = false → entry.id ≠ State.root → s.idle entry.id = true → ∃ unit, entry.id ∈ s.idled.getD unit ∅

/-- `IdleTracked` reads only the scope occurrences, the busy index and the reports. -/
theorem IdleTracked.of_same {s t : State} (held : IdleTracked s) (scopes : t.scopeMap = s.scopeMap)
    (count : t.busyCount = s.busyCount) (idled : t.idled = s.idled) : IdleTracked t := fun entry member framed root idle => by
  rw [idled]
  exact held entry (by simpa only [State.scopes, scopes] using member) framed root (by rwa [idle_congr count] at idle)

/-- A committed state: no unit has a transition and no token is queued (DC4), the issue table is empty (DC12), so in a
well-formed state every process instance name is its identifier (`NameTabled.resolved_of_empty`,
`NameTabled.named_of_resolved`), and every occurrence's key leads
with the scope occurrence it stands in (DC26's `KeysAgree` occurrence clause, which the input's closure starts from),
every idle scope occurrence other than the root and the frames is reported (`IdleTracked`), and no signal is queued, so the input's closure
starts from its own micro-step's batch alone: what DC18's (C) needs to place a waiting Task's completion
(`Laws.Step.Shape`), and the issuer is the seed's, as between micro-steps. -/
structure Committed (s : State) : Prop where
  closed : s.transitions = ∅
  issued : s.issued = ∅
  keyed : ∀ occurrence ∈ s.occurrences, occurrence.id.scope = occurrence.scope
  unqueued : s.queuedTokens = ∅
  tracked : IdleTracked s
  unsignalled : s.queuedSignals = ∅
  seeded : s.issuing = .ofRoot .seed
  /-- No transient variable survives a commit (`State.dropTransients`). -/
  untransient : s.transients = []

end Kernel.Laws.State
