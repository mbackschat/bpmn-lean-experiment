module

public import Queues
public import Waking
import all Kernel.State
import all Kernel.Laws.IL.Reads

/-! Scratch (K5b Q3, second half): the registered output write.

`writeOutputs_local` (the draft's) gives the footprint, in success and in failure; here an effect that writes the names around the
scope occurrence the write starts from tells of it, and admission's account covers the effect wherever the unit's visits write those
names. What the write reads of its own targets, to find where it lands, no other unit may write, since two writes of one name conflict. -/

@[expose] public section

namespace K5bWrites

open Kernel Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bOffered K5bWaking
open Kernel.Laws.State hiding ordered HangsOn
open Kernel.Laws.Flow (WorkUnit)

variable {ctx : Ctx} {s : State}

/-- A step local at its footprint runs there, and fails there. -/
theorem runs_of_local {α : Type} {Holds : State → Prop} {f : State → Except Failure (State × α)} {F : State → Kernel.Proofs.Concurrency.Equal.Footprint}
    (localF : Local Holds f F) {s : State} (holds : Holds s) : Runs Holds f (F s) s :=
  ⟨localF.at holds, fun s' holds' agree => (localF s s' holds holds' agree).1⟩

/-- The names an output write's targets are. -/
def targets (writes : List (String × Value)) : NameSet := { names := writes.map (·.1) }

/-- What an output write from `base` does: it writes its targets around `base`, where the unit's work stands. -/
def outputEffect (base : ScopeOccurrenceId) (element : ElementId) (writes : List (String × Value)) : Effect where
  opens _ := False
  uses _ := False
  ends _ := False
  reads _ := False
  writes cell := Above base cell.1 ∧ cell.2 ∈ writes.map (·.1)
  removes _ := False
  places := (· = ⟨base, element⟩)

theorem held_targets {writes : List (String × Value)} {name : String} : Laws.IL.Holds (targets writes) name ↔ name ∈ writes.map (·.1) := by
  simp [Laws.IL.Holds, targets]

/-- **What Q3 asks of the registered output write**: its footprint, in success and in failure; that its effect tells of it, where no
compensation run holds a scope occurrence; and that the account of any unit whose visits write the targets covers it. -/
theorem writeOutputs_held {base : ScopeOccurrenceId} {writer : Writer} (plain : Plain writer) (writes : List (String × Value))
    (formed : WellFormed ctx.program s) (bound : VarsBound s) (stands : base ∈ s.scopeMap) (element : ElementId)
    (free : ∀ x, s.slots.compensation.holders.getD x ∅ = ∅) {names : ElementId → String → Prop} :
    Runs Proofs.Concurrency.Equal.Sound (lift (Registry.hooks.writeOutputs ctx base writes writer)) (writeCells base (targets writes) s) s ∧
      (∀ unit, Told names ctx.program unit s (outputEffect base element writes) (writeCells base (targets writes) s)) ∧
      ∀ bounded unit, (∀ entry ∈ writes, Charged ctx.program unit entry.1) →
        Proofs.Concurrency.Bridge.Sound ctx.program bounded (unit.account ctx.program) (outputEffect base element writes) := by
  refine ⟨runs_of_local (writeOutputs_local ctx base plain fun entry inside => held_targets.mpr (List.mem_map_of_mem inside)) (.of formed bound),
    fun unit => ⟨fun c written => ?_, fun c read => ?_⟩, fun bounded unit charged => ?_⟩
  · cases written with
    | running => exact .own .running
    | binding above held => exact .binding (place := ⟨base, element⟩) rfl stands above ⟨above, held_targets.mp held⟩
  · cases read with
    | running => exact .own .running
    | transients => exact .transients
    | named above named => exact .named (place := ⟨base, element⟩) rfl stands above (free _) named
    | landing landing =>
      cases landing with
      | calls above => exact .placed (place := ⟨base, element⟩) rfl stands (.calls above)
      | chain reads =>
        cases reads with
        | scope above => exact .placed (place := ⟨base, element⟩) rfl stands (.scope above)
        | binding above held => exact .rewritten (place := ⟨base, element⟩) rfl stands above ⟨above, held_targets.mp held⟩
  · refine ⟨fun _ read => read.elim, ?_, fun _ opened => opened.elim, fun _ used => used.elim, fun _ ended => ended.elim, fun _ removed => removed.elim⟩
    rintro ⟨scope, name⟩ ⟨_, inside⟩
    obtain ⟨entry, among, rfl⟩ := List.mem_map.mp inside
    obtain ⟨visit, chain, run, walked, ran, written⟩ := charged entry among
    exact ⟨run, ⟨visit, chain, walked, .inl ran⟩, written⟩

end K5bWrites

#print axioms K5bWrites.writeOutputs_held
