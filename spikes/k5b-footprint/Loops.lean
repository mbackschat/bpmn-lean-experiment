module

public import Returns
import all Kernel.State
import all Kernel.State.Items
import all Kernel.State.Busy
import all Kernel.Hooks
import all Kernel.Registry
import all Kernel.IL.Types
import all Kernel.IL.Types.Options
import all Kernel.IL.Footprint
import all Kernel.Laws.IL.Reads
import all Kernel.Laws.Flow.Walk
import all Kernel.Feature.MultiInstance
import all Kernel.Feature.MultiInstance.Opening

/-! Scratch (K5b Q3, second half): the hooks of a loop's body. -/

@[expose] public section

namespace K5bLoops

open Kernel Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bOffered K5bWaking K5bQueues K5bLeaves K5bHosted K5bJobs K5bWrites K5bRaised K5bThrown K5bContests K5bCompleted
open Kernel.Laws.State hiding ordered HangsOn
open K5bAccuracy (Wired)
open Kernel.Laws.Flow (WorkUnit Walked Visit Region)
open Kernel.Feature.MultiInstance

local instance : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s : State} {v : UnitKey}

/-! ## An idle body completes -/

/-- What completing an idle body touches: it reads the loop's record and queues the body's own completion. -/
def bodyCells (id : OccurrenceId) : Kernel.Proofs.Concurrency.Equal.Footprint where
  reads c := c = .running ∨ c = .body id
  writes c := c = .running

theorem completeBody_runs (header : Header) (envelope : Envelope) (loop : MultiInstance) (occurrence : Occurrence) :
    Runs Any (lift (Registry.hooks.completeBody ctx header envelope loop occurrence)) (bodyCells occurrence.id) s := by
  rw [Laws.Registry.hooks_completeBody]
  have covers : ∀ c, (bodyCells occurrence.id).writes c → ¬ c.Scan → (bodyCells occurrence.id).reads c := fun _ written _ => .inl written
  have picked := runs_picked (Holds := Any) (R := fun c => c = .body occurrence.id)
    (f := completeBody ctx header envelope loop occurrence)
    (pick := fun u => match runOf? u occurrence.id with | none => .error (.semanticFailure .invariant "body-without-multi-instance") | some run => .ok run)
    (g := fun run u => .ok (finish ctx loop run u)) (F := fun _ => ⟨(· = .running), (· = .running)⟩) (s := s) trivial
    (fun u _ => by unfold completeBody; cases runOf? u occurrence.id <;> rfl)
    (fun s' _ agree => by
      have same := agree _ rfl
      simp only [Cell.Agree] at same
      simp only [runOf?, same])
    (fun run _ => (batched_run (batched_queue [_])).widen (fun _ => id) (fun _ => id) fun _ written _ => written)
  exact picked.widen (fun _ read => read.elim .inr fun ⟨_, _, read⟩ => .inl read) (fun _ ⟨_, _, written⟩ => written) covers

theorem body_told {effect : Effect} {id : OccurrenceId} {x : ScopeOccurrenceId} (idle : ByIdle v) (ends : Ending s effect id x)
    (within : ∀ run : MultiInstanceRecord, s.slots.multiInstanceMap[id]? = some run → run.scope = x) : Told (conditionReads ctx) ctx.program v s effect (bodyCells id) where
  writes c written := by cases written; exact .own .running
  reads c read := by
    rcases read with rfl | rfl
    · exact .own .running
    · exact .leaving ends idle (.body within)

/-- **The second half of Q3 for `completeBody`**, run by the idle check of the body's scope occurrence. The account owes nothing: it only
queues the body's completion. -/
theorem completeBody_held (header : Header) (envelope : Envelope) (loop : MultiInstance) (occurrence : Occurrence) :
    Runs Any (lift (Registry.hooks.completeBody ctx header envelope loop occurrence)) (bodyCells occurrence.id) s ∧
      ∀ effect x, ByIdle v → Ending s effect occurrence.id x → (∀ run : MultiInstanceRecord, s.slots.multiInstanceMap[occurrence.id]? = some run → run.scope = x) →
        Told (conditionReads ctx) ctx.program v s effect (bodyCells occurrence.id) :=
  ⟨completeBody_runs header envelope loop occurrence, fun _ _ idle ends within => body_told idle ends within⟩

end K5bLoops

#print axioms K5bLoops.completeBody_held
