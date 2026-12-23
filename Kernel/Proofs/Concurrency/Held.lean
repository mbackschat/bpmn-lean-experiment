module

public import Kernel.Proofs.Step
public import Kernel.Proofs.Cancellation.Registered

/-! # Proofs: the registered hooks hold only begun occurrences

The held-record form (`Laws.State.HeldBegun`) of every registered hook: the arrival hooks hold the occurrence the begin has
just begun (`Laws.Work.WorkOps.hold`, `Laws.MultiInstance.MultiInstanceOps.hold`), and no other hook holds one.
`Laws.Step.Held` has the phases of `Step` itself. -/

@[expose] public section
namespace Kernel.Proofs.Concurrency.Held
open Kernel Kernel.Proofs.Frame
open Kernel.Laws.State (WellFormed HeldBegun scopeIds)

variable {s t : State}

theorem held_transfers : Transfers [.occurrences, .held] HeldBegun := fun _ _ agree kept entry inside occurrence present named => by
  rw [show _ = _ from agree .occurrences (by decide +kernel)] at present
  rcases agree .held (by decide +kernel) entry inside with old | begun
  · exact kept entry old occurrence present named
  · exact begun occurrence present named

theorem held_frame (program : Program) : FrameAlongside program HeldBegun :=
  .derive [.occurrences, .held] held_transfers
    (reserve := .given fun _ element _ formed stands _ _ kept =>
      Laws.State.reserve_heldBegun formed kept element (List.mem_map.mpr stands))
    (leaveScope := .given fun _ _ _ formed present _ kept => Laws.State.leaveScope_heldBegun formed present kept)
    (clearInside := .given fun _ _ _ keep formed present _ kept => Laws.State.clearInside_heldBegun formed present keep kept)
    (disarm := .given fun s host _ kept => by
      have fewer := (Laws.State.disarm_occurrences s host).subset
      rw [Laws.State.disarm_def] at fewer ⊢
      exact kept.sub (fun _ inside => inside) fun _ inside => fewer inside)

theorem held_alongside (program : Program) : Alongside program HeldBegun :=
  { held_frame program with
    instanceBegin := fun s request _ _ _ kept => by rw [Laws.State.signal_eq]; exact kept.same rfl rfl
    defer := fun s requests _ _ _ kept => by rw [Laws.State.deferBegins_eq]; exact kept.same rfl rfl
    leaveInstance := fun _ _ _ _ formed _ _ present kept => Laws.State.leaveScope_heldBegun formed present kept
    runs := fun _ _ _ _ _ kept => kept.sub (fun _ inside => inside) fun _ inside => inside }

theorem held_stores (program : Program) : StoresAlongside program HeldBegun :=
  { held_frame program with
    storeRuns := fun _ _ _ _ _ kept _ _ => kept.sub (fun _ inside => inside) fun _ inside => inside }

theorem held_occurs (program : Program) : OccursAlongside program HeldBegun where
  reserve _ element _ role continuation released formed stands _ _ kept :=
    Laws.State.reserve_heldBegun formed kept element (List.mem_map.mpr stands) role continuation released
  occur s _ _ _ _ _ _ _ _ _ kept := by rw [Laws.State.signal_eq]; exact kept.same rfl rfl
  compensate s _ _ _ _ _ _ _ _ _ _ kept := by rw [Laws.State.signal_eq]; exact kept.same rfl rfl
  throwCompensate s _ _ _ _ _ _ _ _ _ kept := by rw [Laws.State.signal_eq]; exact kept.same rfl rfl
  errorCompensate s _ _ _ _ _ _ _ kept := by rw [Laws.State.signal_eq]; exact kept.same rfl rfl
  raise s _ _ _ _ kept := by rw [Laws.State.signal_eq]; exact kept.same rfl rfl
  enterCalled s call variables definition businessKey _ _ _ _ _ _ kept := by
    rw [Laws.State.enterCalled_eq _ _ _ _ _]; exact kept.sub (fun _ inside => inside) fun _ inside => inside

/-- **The registered hooks keep the held-record form** beside `WellFormed`. -/
theorem held_contract : Laws.Step.HookContract Registry.hooks Proofs.Step.registeredWrites Laws.Step.HeldInv :=
  Proofs.Step.registered_contract (Proofs.Cancellation.registeredOps_alongside (rel := fun _ => HeldBegun)
    Proofs.Step.registeredOps_wellFormed held_alongside held_stores held_occurs) Proofs.State.stateFacts

end Kernel.Proofs.Concurrency.Held
