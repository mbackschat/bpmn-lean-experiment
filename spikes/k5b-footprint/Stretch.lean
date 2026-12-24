module

public import EqualAt
public import Offered
public import Exchange
import all Kernel.State

/-! # Spike (K5b, repricing): the second unit's success before the first

The reference run gives two units one after the other: the first ran, and the second ran after it. That the second also runs *before* the
first is the exchange's first half (`K5bExchange.Meets`), and nothing says so beforehand. `units_meet` reads it off the failure half every
hook's theorem has (`Runs.fails`): had the second failed at the start, it would fail alike after the first, which writes nothing it reads.
Both footprints are asked for at the start alone, where `told_apart` compares them, and neither may take its unit's success for granted. -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal

open Kernel Kernel.Step Kernel.Laws.State Kernel.Laws.Step K5bOffered

/-- **Two units apart, the second known only after the first, run in the other order and end alike.** -/
theorem units_meet {α β : Type} {program : Program} {HoldsF HoldsG : State → Prop} {f : State → Except Failure (State × α)}
    {g : State → Except Failure (State × β)} {F G : Footprint} {s t x : State} {a : α} {b : β} (ranF : f s = .ok (t, a)) (ranG : g t = .ok (x, b))
    (runsF : K5bOffered.Runs HoldsF f F s) (runsG : K5bOffered.Runs HoldsG g G s) (holdsF : HoldsF s) (holdsG : HoldsG s) (atT : HoldsG t)
    (atU : ∀ u b, g s = .ok (u, b) → HoldsF u) (rest : Rested program s) (restT : Rested program t) (restU : ∀ u b, g s = .ok (u, b) → Rested program u)
    (restX : ∀ y b, g t = .ok (y, b) → Rested program y) (restY : ∀ u b y a, g s = .ok (u, b) → f u = .ok (y, a) → Rested program y)
    (apart : ∀ c, F.writes c → c ≠ .running → ¬ G.reads c ∧ (¬ c.Scan → ¬ G.writes c)) (apart' : ∀ c, G.writes c → c ≠ .running → ¬ F.reads c) :
    ∃ u, g s = .ok (u, b) ∧ f u = .ok (x, a) := by
  cases made : g s with
  | error e =>
    obtain ⟨_, _, kept⟩ := runsF.located s holdsF (fun c _ => .refl c s) t a ranF
    obtain ⟨e', failed⟩ := runsG.fails t atT (fun c reads => by
      by_cases own : c = .running
      · subst own; exact restT.running.trans rest.running.symm
      · exact ((kept c).2 fun writes => (apart c writes own).1 reads).1) e made
    rw [failed] at ranG; cases ranG
  | ok out =>
    obtain ⟨u, b'⟩ := out
    obtain ⟨x', one, two⟩ := units_commute_beside runsF.located runsG.located holdsF holdsG atT (atU u b' made) rest restT (restU u b' made)
      restX (fun y a ran => restY u b' y a made ran) ranF made apart apart'
    rw [ranG] at one; cases one
    exact ⟨u, rfl, two⟩

end Kernel.Proofs.Concurrency.Equal
