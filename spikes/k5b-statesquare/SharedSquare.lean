module

public import Kernel.Proofs.Concurrency.EqualWrite

/-! # Spike (K5b StateSquare calibration): the frame law with one shared compensation run

`Proofs.Concurrency.Equal.units_commute_beside` closes a square of two units whose footprints lie apart. Gate 3's B8
pair is not apart: both units write the one compensation run `K` they advance (the cells `.run K`, `.touchedRun K` and
the holder index cells `.holder _ K`). `LocalShared` is `LocalAt` with those cells taken out of the agreement and
replaced by what the unit does to the run's record: a transformer `φ`, defined where the record satisfies `Q`, and the
touched mark set. `units_commute_shared` is `units_commute_beside` for two such units whose transformers commute on the
record found and keep each other's `Q`; the holder cells come back from `WellFormed`'s `HoldersIndexed`, so neither unit
states them. No premise names a feature. -/

@[expose] public section

namespace K5bStateSquare.Shared

open Kernel Kernel.Proofs.Concurrency.Equal

/-- The cells the run `K`'s two writers share: its record, its touched mark and its holder index entries. -/
def Shared (K : RunKey) (c : Cell) : Prop := c = .run K ∨ c = .touchedRun K ∨ ∃ context, c = .holder context K

/-- The run `K`'s record in `s`. -/
abbrev runOf (K : RunKey) (s : State) : Option RunRecord := s.slots.compensation.runMap[K]?

/-- **A step local but for one shared run**: from any state `s'` that holds, agrees with `s` on every cell it reads but
the run `K`'s shared ones, and holds `K` with a record satisfying `Q`, it runs as it ran from `s`, agrees on every
unshared cell it writes, leaves the unshared rest alone, maps `K`'s record by `φ` and marks `K` touched. -/
def LocalShared {α : Type} (K : RunKey) (Holds : State → Prop) (step : State → Except Failure (State × α)) (F : Kernel.Proofs.Concurrency.Equal.Footprint)
    (Q : RunRecord → Prop) (φ : RunRecord → RunRecord) (s : State) : Prop :=
  ∀ s', Holds s' → (∀ c, F.reads c → ¬ Shared K c → c.Agree s s') → (∃ r, runOf K s' = some r ∧ Q r) →
    ∀ t a, step s = .ok (t, a) → ∃ t', step s' = .ok (t', a) ∧
      (∀ c, ¬ Shared K c → (F.writes c → (c.Scan → c.Agree s s') → c.Agree t t') ∧ (¬ F.writes c → c.Agree s t ∧ c.Agree s' t')) ∧
      runOf K t' = (runOf K s').map φ ∧ t'.slots.compensation.touchedRuns[K]? = some ()

/-- In a well-formed state the holder index of `K` is `K`'s record's running contexts. -/
theorem holder_of_run {program program' : Program} {x y : State} (formedX : Laws.State.WellFormed program x)
    (formedY : Laws.State.WellFormed program' y) {K : RunKey} (same : runOf K x = runOf K y) (context : ScopeOccurrenceId) :
    (Cell.holder context K).Agree x y := by
  simp only [Cell.Agree]
  have a := formedX.holders context K
  have b := formedY.holders context K
  rw [runOf] at same
  rw [same] at a
  have iff : K ∈ x.slots.compensation.holders.getD context ∅ ↔ K ∈ y.slots.compensation.holders.getD context ∅ :=
    a.trans b.symm
  rw [Bool.eq_iff_iff, Std.ExtTreeMap.contains_iff_mem, Std.ExtTreeMap.contains_iff_mem]
  exact iff.symm

/-- **The frame law with one shared run**: two units local but for the run `K`, apart on every other cell, whose
transformers commute on the record found and keep each other's premise, run in either order to one state. -/
theorem units_commute_shared {α β : Type} {program : Program} {HoldsF HoldsG : State → Prop} {K : RunKey}
    {f : State → Except Failure (State × α)} {g : State → Except Failure (State × β)} {F G : Kernel.Proofs.Concurrency.Equal.Footprint} {s : State}
    {QF QG : RunRecord → Prop} {φF φG : RunRecord → RunRecord}
    (localF : LocalShared K HoldsF f F QF φF s) (localG : LocalShared K HoldsG g G QG φG s)
    {t u : State} {a : α} {b : β} (holdsF : HoldsF s) (holdsG : HoldsG s) (atT : HoldsG t) (atU : HoldsF u)
    (rest : Kernel.Proofs.Concurrency.Equal.Rested program s) (restT : Kernel.Proofs.Concurrency.Equal.Rested program t) (restU : Kernel.Proofs.Concurrency.Equal.Rested program u)
    (endsG : ∀ x b, g t = .ok (x, b) → Kernel.Proofs.Concurrency.Equal.Rested program x) (endsF : ∀ x a, f u = .ok (x, a) → Kernel.Proofs.Concurrency.Equal.Rested program x)
    (ranF : f s = .ok (t, a)) (ranG : g s = .ok (u, b))
    (apart : ∀ c, F.writes c → c ≠ .running → ¬ Shared K c → ¬ G.reads c ∧ (¬ c.Scan → ¬ G.writes c))
    (apart' : ∀ c, G.writes c → c ≠ .running → ¬ Shared K c → ¬ F.reads c)
    {r : RunRecord} (found : runOf K s = some r) (qF : QF r) (qG : QG r) (qF' : QF (φG r)) (qG' : QG (φF r))
    (comm : φG (φF r) = φF (φG r)) :
    ∃ x, g t = .ok (x, b) ∧ f u = .ok (x, a) := by
  have still : ∀ {s t : State}, Kernel.Proofs.Concurrency.Equal.Rested program s → Kernel.Proofs.Concurrency.Equal.Rested program t → Cell.running.Agree s t :=
    fun a b => b.running.trans a.running.symm
  obtain ⟨_, ranF', keptF, runT, _⟩ := localF s holdsF (fun c _ _ => .refl c s) ⟨r, found, qF⟩ t a ranF
  rw [ranF] at ranF'
  cases ranF'
  obtain ⟨_, ranG', keptG, runU, _⟩ := localG s holdsG (fun c _ _ => .refl c s) ⟨r, found, qG⟩ u b ranG
  rw [ranG] at ranG'
  cases ranG'
  rw [found, Option.map_some] at runT runU
  obtain ⟨x, runs, atX, runX, touchedX⟩ := localG t atT (fun c reads shared => by
    by_cases own : c = .running
    · subst own; exact still rest restT
    · exact ((keptF c shared).2 fun writes => (apart c writes own shared).1 reads).1) ⟨_, runT, qG'⟩ u b ranG
  obtain ⟨y, runs', atY, runY, touchedY⟩ := localF u atU (fun c reads shared => by
    by_cases own : c = .running
    · subst own; exact still rest restU
    · exact ((keptG c shared).2 fun writes => apart' c writes own shared reads).1) ⟨_, runU, qF'⟩ t a ranF
  have restX := endsG x b runs
  have restY := endsF y a runs'
  have runsAgree : runOf K x = runOf K y := by
    rw [runX, runY, runT, runU, Option.map_some, Option.map_some, comm]
  have agree : ∀ c : Cell, c.Agree x y := Cell.Agree.keyed fun c keyed => by
    by_cases own : c = .running
    · subst own; exact still restX restY
    by_cases shared : Shared K c
    · rcases shared with same | same | ⟨context, same⟩ <;> subst same
      · exact runsAgree.symm
      · simp only [Cell.Agree]; rw [touchedX, touchedY]
      · exact (holder_of_run restX.formed restY.formed runsAgree context)
    by_cases byF : F.writes c
    · have notG := (apart c byF own shared).2 keyed
      exact ((atX c shared).2 notG).2.symm.trans ((atY c shared).1 byF fun scan => absurd scan keyed)
    · by_cases byG : G.writes c
      · exact ((atX c shared).1 byG fun scan => absurd scan keyed).symm.trans ((atY c shared).2 byF).2
      · exact ((atX c shared).2 byG).2.symm.trans (((atY c shared).2 byF).1.symm.trans
          (((atX c shared).2 byG).1.trans ((atY c shared).2 byF).2))
  have same : y = x := Cell.ext agree
    (gathered_of restX.formed restY.formed restX.compact restY.compact agree restX.quiet restY.quiet)
  exact ⟨x, runs, same ▸ runs'⟩

end K5bStateSquare.Shared

#print axioms K5bStateSquare.Shared.units_commute_shared
