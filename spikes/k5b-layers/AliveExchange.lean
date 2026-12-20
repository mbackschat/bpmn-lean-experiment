import Kernel.Proofs.Concurrency.EqualComposed

/-! Scratch (K5b layers, task 2): the instance-ending case of round 3's exchange. `shift_replays` and `shift_start`
(`spikes/k5b-relation/Exchange.lean`) ask that the other side's run keep the instance running (`alive`). The
composition's unit kinds already answer it: an item whose run changes the status owes an effect that removes everything
(`Owing.ends`), which the admission law (`Lawful.apart`, through `effects_apart`) forbids beside any concurrent item, so
`kinds_commute` keeps the status. A run that ends the instance, a root Terminate End's `endInstance` above all, is
therefore never co-enabled with a concurrent unit, and the exchange's `alive` holds of every run whose units each lie
beside a standing other unit. `Run` and `Ran` restate `Exchange.lean`'s, which a spike file cannot import. -/

namespace K5bLayers.Alive

open Kernel Kernel.Step Kernel.Proofs.Concurrency Kernel.Proofs.Concurrency.Equal

variable {σ α : Type}

inductive Run (step : α → σ → σ → Prop) (mine : σ → α → Prop) : σ → List α → σ → Prop where
  | nil {s} : Run step mine s [] s
  | cons {s m t a as} : mine s a → step a s m → Run step mine m as t → Run step mine s (a :: as) t

/-- `Exchange.Ran`: the draft's unit step on bare states. -/
def Ran (hooks : Hooks) (ctx : Ctx) (e : Enabled) (s t : State) : Prop :=
  (runEnabled hooks ctx e s).map (fun ran => { ran.2 with reporting := [] }) = .ok t

theorem ran_unitRun {hooks : Hooks} {ctx : Ctx} {e : Enabled} {s t : State} (ran : Ran hooks ctx e s t) :
    unitRun hooks ctx e s = .ok t := ran

variable {ctx : Ctx} {inv : State → Prop} {ι : Type} {K : ι → Cover}

/-- **A run that changes the status stands beside no concurrent unit**: whatever lies beside it in a kind keeps the
status (`kinds_commute`), so a unit that ends the instance is alone. -/
theorem ends_alone (lawful : Lawful ctx.program) (fit : ∀ s, inv s → Fit ctx.program s) (kinds : ∀ i, UnitKind ctx inv (K i))
    {i j : ι} {left right : Laws.Flow.Account} (beside : Beside' ctx.program left right) {s t : State} (at_ : inv s)
    {a b : Enabled} {u v : UnitKey} (lies : K i left s a u) (lies' : K j right s b v) (distinct : u ≠ v)
    (ran : unitRun Registry.hooks ctx a s = .ok t) : t.status = s.status :=
  (kinds_commute lawful fit (kinds i) (kinds j) beside at_ lies lies' distinct ran).2.2.1

/-- A unit of one side, at a state of the invariant, lying in a kind beside the other side's standing unit `b`. -/
def Beside (ctx : Ctx) (inv : State → Prop) (K : ι → Cover) (j : ι) (right : Laws.Flow.Account) (b : Enabled) (v : UnitKey)
    (s : State) (a : Enabled) : Prop :=
  inv s ∧ ∃ i left u, K i left s a u ∧ Beside' ctx.program left right ∧ u ≠ v ∧ K j right s b v

/-- **The exchange's `alive`, from the kinds**: a run of one side's units, each beside the other side's standing unit,
keeps the status, so a running instance stays running. -/
theorem alive_of_kinds (lawful : Lawful ctx.program) (fit : ∀ s, inv s → Fit ctx.program s) (kinds : ∀ i, UnitKind ctx inv (K i))
    {j : ι} {right : Laws.Flow.Account} {b : Enabled} {v : UnitKey} {s t : State} {es : List Enabled}
    (run : Run (Ran Registry.hooks ctx) (Beside ctx inv K j right b v) s es t) : t.status = s.status := by
  induction run with
  | nil => rfl
  | cons mine step _ ih =>
    obtain ⟨at_, i, left, u, lies, beside, distinct, lies'⟩ := mine
    exact ih.trans (ends_alone lawful fit kinds beside at_ lies lies' distinct (ran_unitRun step))

/-- `Exchange.shift_replays`' and `shift_start`'s premise, as they state it. -/
theorem alive (lawful : Lawful ctx.program) (fit : ∀ s, inv s → Fit ctx.program s) (kinds : ∀ i, UnitKind ctx inv (K i))
    {j : ι} {right : Laws.Flow.Account} {b : Enabled} {v : UnitKey} :
    ∀ s es t, s.status = .running → Run (Ran Registry.hooks ctx) (Beside ctx inv K j right b v) s es t → t.status = .running :=
  fun _ _ _ running run => (alive_of_kinds lawful fit kinds run).trans running

end K5bLayers.Alive

#print axioms K5bLayers.Alive.ends_alone
#print axioms K5bLayers.Alive.alive_of_kinds
#print axioms K5bLayers.Alive.alive
