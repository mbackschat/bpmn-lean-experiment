module

public import Kernel.Hooks
public import Kernel.Laws.Except
public import Kernel.Feature.Listeners
import all Kernel.Feature.Listeners

/-! # Laws: listeners

What an invariant needs to survive an occurrence's start or end listeners, stated in `Kernel.State`'s vocabulary: their
writes, which are Data's, each keeping it and a frame relation the caller chooses (`Writes`, `Frames`), and one queued
raise of a begun occurrence as its own host (`ListenersOps`). A request for a host's answer is no outcome, so it keeps
everything. A program that declares no listener runs none (`listen_silent`), which is what K5b states (listener design
D9).
-/

@[expose] public section

namespace Kernel.Laws.Listeners

open Kernel

/-- What Listeners needs of the state operations it applies, for an invariant `inv`. -/
structure ListenersOps (inv : State → Prop) : Prop where
  /-- A BPMN error raised from a begun occurrence that stands, its own host. -/
  raise : ∀ state occurrence code message, inv state → occurrence ∈ state.occurrences → occurrence.begun = true →
    inv (state.signal (.raise (.error code message)
      { element := occurrence.element, scope := occurrence.scope, activation := occurrence.activation,
        thrower := occurrence.id, host := some occurrence.id }))
  /-- An occurrence's scope occurrence stands, so its listeners' writes have a frame to land in. -/
  housed : ∀ state occurrence, inv state → occurrence ∈ state.occurrences → ∃ entry ∈ state.scopes, entry.id = occurrence.scope

/-- A frame relation the listeners' writes compose: reflexive, transitive, keeping every occurrence. -/
structure Frames (frame : State → State → Prop) : Prop where
  refl : ∀ state, frame state state
  trans : ∀ {a b c}, frame a b → frame b c → frame a c
  occurrences : ∀ {before after}, frame before after → ∀ occurrence ∈ before.occurrences, occurrence ∈ after.occurrences

/-- A listener's write, which Data makes from the occurrence's own scope occurrence, else its scope occurrence: it keeps
`inv` and `frame`. -/
def Writes (inv : State → Prop) (frame : State → State → Prop) (ctx : Ctx) (hooks : Feature.Listeners.ListenersHooks)
    (occurrence : Occurrence) : Prop :=
  ∀ writes writer state after, inv state → occurrence ∈ state.occurrences →
    hooks.write ctx ((state.localScope? occurrence.id).getD occurrence.scope) writes writer state = .ok after →
    inv after ∧ frame state after

theorem runListeners_keeps {inv : State → Prop} {frame : State → State → Prop} {ctx : Ctx}
    {hooks : Feature.Listeners.ListenersHooks} {occurrence : Occurrence} (frames : Frames frame)
    (writes : Writes inv frame ctx hooks occurrence) {event : ListenerEvent} :
    ∀ (position : Nat) (listeners : List ExecutionListener) (state after : State) raised, inv state →
      occurrence ∈ state.occurrences →
      Feature.Listeners.runListeners hooks ctx occurrence event position listeners state = .ok (after, raised) →
      inv after ∧ frame state after
  | _, [], _, _, _, holds, _, ran => by
    cases ran
    exact ⟨holds, frames.refl _⟩
  | position, _ :: rest, state, after, raised, holds, member, ran => by
    unfold Feature.Listeners.runListeners at ran
    obtain ⟨⟨written, error⟩, _, ran⟩ := Laws.ok_bind ran
    obtain ⟨next, wrote, ran⟩ := Laws.ok_bind ran
    obtain ⟨kept, moved⟩ := writes _ _ _ _ holds member wrote
    split at ran
    · cases ran
      exact ⟨kept, moved⟩
    · obtain ⟨more, onward⟩ :=
        runListeners_keeps frames writes (position + 1) rest _ _ _ kept (frames.occurrences moved _ member) ran
      exact ⟨more, frames.trans moved onward⟩

theorem listen_keeps {inv : State → Prop} {frame : State → State → Prop} {ctx : Ctx}
    {hooks : Feature.Listeners.ListenersHooks} {occurrence : Occurrence} (ops : ListenersOps inv) (frames : Frames frame)
    (writes : Writes inv frame ctx hooks occurrence) {leave : Option Leave} {state after : State} {outcome : Listened}
    (holds : inv state) (member : occurrence ∈ state.occurrences) (begun : occurrence.begun = true)
    (ran : Feature.Listeners.listen hooks ctx occurrence leave state = .ok (after, outcome)) :
    inv after ∧ (outcome ≠ .raised → frame state after) := by
  unfold Feature.Listeners.listen at ran
  split at ran
  · cases ran
    exact ⟨holds, fun _ => frames.refl _⟩
  obtain ⟨⟨next, raised⟩, went, ran⟩ := Laws.ok_bind ran
  obtain ⟨kept, moved⟩ := runListeners_keeps frames writes _ _ _ _ _ holds member went
  cases raised with
  | none => cases ran; exact ⟨kept, fun _ => moved⟩
  | some error =>
    cases ran
    exact ⟨ops.raise _ _ _ _ kept (frames.occurrences moved _ member) begun, fun not => (not rfl).elim⟩

/-- Listeners is silent for a program that declares no listener: the premise K5b states its units under (D9), which
each begin and completion discharges here. -/
theorem listen_silent {ctx : Ctx} {hooks : Feature.Listeners.ListenersHooks} {occurrence : Occurrence}
    {leave : Option Leave} {state : State} (none : ∀ id, ctx.program.executionListeners id = []) :
    Feature.Listeners.listen hooks ctx occurrence leave state = .ok (state, .silent) := by
  unfold Feature.Listeners.listen Feature.Listeners.listenersAt
  split
  · rfl
  · rename_i heard
    exfalso
    split at heard <;> (try split at heard) <;> simp_all

end Kernel.Laws.Listeners
