import Tasker

/-!
# Spike (K5b, eleventh pilot): `Tasker`'s states are reached

A control, by running the kernel: the start commits, `A` completes there, and `U` completes in what that commits, which ends the instance. So
`tasker_agrees` speaks of two resting states that are reached, and of closures that commit. The kernel's `step` does not reduce in a proof, so
`waits_` is evaluated and not proved, and `agrees_at_both` takes the three commits as they come.
-/

namespace K5bTasker

open Kernel Kernel.Step Kernel.Laws.Step Kernel.Proofs.Concurrency Kernel.Proofs.Concurrency.Agreement Kernel.Proofs.Concurrency.Metered Kernel.Proofs.Concurrency.Schedules

def completes (task : String) : CommandInput := { subject := .occurrence { processInstanceId := "I", element := ⟨task⟩, activation := 1, role := .element }, action := .completeUserTask [] }

def isRunning (s : State) : Bool := match s.status with | .running => true | _ => false

/-- What the three inputs commit: whether it runs, its scope occurrences, and what waits. -/
def path : Except Failure (List (Bool × Nat × List String)) := do
  let show_ := fun (s : State) => (isRunning s, s.scopes.length, s.occurrences.map (·.element.value))
  let first ← step Registry.hooks program none (.start { instanceId := "I" })
  let second ← step Registry.hooks program (some first) (.command (completes "A"))
  let third ← step Registry.hooks program (some second) (.command (completes "U"))
  return [show_ first, show_ second, show_ third]

/-- `ClosuresAgree`'s conclusion at both resting states, from the commits that reach them alone. -/
theorem agrees_at_both {afterStart afterA : State} (first : step Registry.hooks program none (.start { instanceId := "I" }) = .ok afterStart) (second : step Registry.hooks program (some afterStart) (.command (completes "A")) = .ok afterA)
    (b : State) (which : b = afterStart ∨ b = afterA) (task : String) {clocked start : State} (opened : inputOpening Registry.hooks program (some b) (.command (completes task)) = .ok (clocked, start)) :
    ∀ (schedule schedule' : Sched), Claimed (closureCtx Registry.hooks program (.command (completes task))) schedule → Claimed (closureCtx Registry.hooks program (.command (completes task))) schedule' →
      ∀ (trace : List Action) (settled : State × Step.RunLog) (left : State),
      MRuns Registry.hooks schedule (Metered.initial (closureCtx Registry.hooks program (.command (completes task))) start) trace (.ok settled) → Laws.Step.closing program clocked (.ok settled) = .ok left →
      Agrees Registry.hooks program (closureCtx Registry.hooks program (.command (completes task))) clocked start left schedule' :=
  have started : K5bEnduring.Served program Begins afterStart := .start rfl first
  tasker_agrees (which.elim (fun is_ => is_ ▸ started) (fun is_ => is_ ▸ .next started ⟨rfl, rfl, rfl, rfl⟩ second)) ⟨rfl, rfl, rfl, rfl⟩ opened

end K5bTasker

#eval match K5bTasker.path with
  | .ok states => toString states
  | .error _ => "refused"
#print axioms K5bTasker.agrees_at_both
