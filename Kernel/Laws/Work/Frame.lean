module

public import Kernel.Laws.Work
import all Kernel.Feature.Work
import all Kernel.State
import all Kernel.IL.Types

/-! # Laws of Work: the frame an Activity's entry enters (R-49)

Under `LocalValues.activityLocals` an Activity CIB parses as a scope enters a frame of its own at its entry
(`Program.framesElement`, `Feature.Work.enterInputs`): an entry that proceeds leaves the occurrence a scope occurrence it
owns that is no called root (`enterActivity_framed`), which `localScope?` finds under an owners index. A held entry
enters none; the B5 deletion witnesses hold exactly such occurrences, which admission refuses (`flow.heldFrame`).
-/

@[expose] public section

namespace Kernel.Laws.Work

open Kernel Kernel.Laws.State

/-- `occurrence` owns a frame: a scope occurrence it owns that is no called root. -/
def FrameIn (s : State) (occurrence : OccurrenceId) : Prop :=
  ∃ entry ∈ s.scopes, entry.occurrence = some occurrence ∧ entry.calledInstance = none

theorem FrameIn.congr {s t : State} {occurrence : OccurrenceId} (same : t.scopes = s.scopes) (framed : FrameIn s occurrence) :
    FrameIn t occurrence := by
  unfold FrameIn; rw [same]; exact framed

/-- Under an owners index, a frame is what `localScope?` finds. -/
theorem FrameIn.localScope {s : State} {occurrence : OccurrenceId} (indexed : OwnersIndexedBy s.owners s.scopeMap)
    (framed : FrameIn s occurrence) : (s.localScope? occurrence).isSome := by
  obtain ⟨entry, inside, owned, unrooted⟩ := framed
  unfold State.localScope?
  rw [ownedBy_eq indexed]
  have found : (s.scopes.filter (·.occurrence == some occurrence)).find? (·.calledInstance.isNone) ≠ none := by
    intro none_
    have := List.find?_eq_none.mp none_ entry (List.mem_filter.mpr ⟨inside, by simp [owned]⟩)
    simp [unrooted] at this
  cases h : (s.scopes.filter (·.occurrence == some occurrence)).find? (·.calledInstance.isNone) with
  | none => exact absurd h found
  | some _ => simp

/-- A framed Activity is no instance of a loop that is its own frame. -/
theorem framed_unlooped {program : Program} {header : Header} {payload : ActivityPayload}
    (framed : program.framesElement (.activity header payload) = true) : Feature.Work.instanceFrames payload = false := by
  unfold Program.framesElement at framed
  split at framed
  · cases framed
  · unfold Program.standsAsScope Element.standsAsScope at framed
    unfold Feature.Work.instanceFrames
    cases inLoop : payload.work.scopeInLoop <;> cases looped : payload.envelope.multiInstance <;>
      simp_all [Element.scope?, Element.activity?, Element.event?, Element.gateway?]

/-- The frame a framed Activity's inputs enter. -/
theorem enterLocal_framed {program : Program} {header : Header} {payload : ActivityPayload} {inputs : List (String × Value)}
    {occurrence : Occurrence} {state : State} (framed : program.framesElement (.activity header payload) = true) :
    FrameIn (Feature.Work.enterLocal program header payload inputs occurrence state) occurrence.id := by
  unfold Feature.Work.enterLocal
  rw [framed_unlooped framed, Laws.Work.enterInputs_eq, framed]
  simp only [Bool.false_eq_true, ite_false, Bool.not_true, Bool.and_false]
  rw [enterScope_eq]
  unfold FrameIn
  rw [scopes_eq]
  exact ⟨_, mem_scopeList.mpr ⟨_, Std.ExtTreeMap.getElem?_insert_self⟩, rfl, rfl⟩

/-- **An Activity's entry that proceeds leaves a framed Activity its frame** (Work alone). -/
theorem enterActivity_framed {write : Ctx → ScopeOccurrenceId → List (String × Value) → Writer → State → Outcome} {ctx : Ctx}
    {header : Header} {payload : ActivityPayload} {occurrence : Occurrence} {s t : State} {inputs : List (String × Value)}
    (framed : ctx.program.framesElement (.activity header payload) = true)
    (ran : Feature.Work.enterActivity write ctx header payload occurrence s = .ok (t, some inputs)) : FrameIn t occurrence.id := by
  unfold Feature.Work.enterActivity at ran
  dsimp only at ran
  split at ran <;> simp only [bind, Except.bind] at ran <;> repeat' split at ran
  all_goals first | (cases ran; done) | (cases ran; exact enterLocal_framed framed)

end Kernel.Laws.Work
