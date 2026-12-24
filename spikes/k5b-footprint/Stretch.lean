module

public import EqualAt
import all Kernel.State

/-! # Spike (K5b, repricing): two whole stretches exchange where their units are apart

Under `Due` a token or an idle check runs with every signal it causes before another one may start. `units_commute_beside` compares two
units that both ran from one state. Of two stretches the reference run gives something else: the first ran from `s`, the second only from
where the first ended. `stretches_commute` starts there and gives the reverse order's success with it, so no state is asked about that the
two orders do not pass. A stretch's footprint is its units' together, so the exchange asks only that each unit of one is apart from each
unit of the other. -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal

open Kernel Kernel.Step Kernel.Laws.State Kernel.Laws.Step

/-- **Two steps, the second known only after the first, run in the other order and end alike.** -/
theorem stretches_commute {α β : Type} {program : Program} {HoldsF HoldsG : State → Prop}
    {f : State → Except Failure (State × α)} {g : State → Except Failure (State × β)} {F G : Footprint} {s t x : State} {a : α} {b : β}
    (ranF : f s = .ok (t, a)) (ranG : g t = .ok (x, b)) (localF : LocalAt HoldsF f F s) (localG : LocalAt HoldsG g G t)
    (holdsF : HoldsF s) (atT : HoldsG t) (holdsG : HoldsG s) (atU : ∀ u b, g s = .ok (u, b) → HoldsF u)
    (rest : Rested program s) (restT : Rested program t) (restX : Rested program x)
    (restU : ∀ u b, g s = .ok (u, b) → Rested program u)
    (restY : ∀ u b y a, g s = .ok (u, b) → f u = .ok (y, a) → Rested program y)
    (apart : ∀ c, F.writes c → c ≠ .running → ¬ G.reads c ∧ (¬ c.Scan → ¬ G.writes c)) (apart' : ∀ c, G.writes c → c ≠ .running → ¬ F.reads c) :
    ∃ u, g s = .ok (u, b) ∧ f u = .ok (x, a) := by
  have still : ∀ {s t : State}, Rested program s → Rested program t → Cell.running.Agree s t :=
    fun a b => b.running.trans a.running.symm
  obtain ⟨_, _, keptF⟩ := localF s holdsF (fun c _ => .refl c s) t a ranF
  obtain ⟨u, ranU, atX⟩ := localG s holdsG (fun c reads => by
    by_cases own : c = .running
    · subst own; exact still restT rest
    · exact ((keptF c).2 fun writes => (apart c writes own).1 reads).1.symm) x b ranG
  obtain ⟨y, ranY, atY⟩ := localF u (atU u b ranU) (fun c reads => by
    by_cases own : c = .running
    · subst own; exact still rest (restU u b ranU)
    · exact ((atX c).2 fun writes => apart' c writes own reads).2) t a ranF
  have restY := restY u b y a ranU ranY
  have agree : ∀ c : Cell, c.Agree x y := Cell.Agree.keyed fun c keyed => by
    by_cases own : c = .running
    · subst own; exact still restX restY
    by_cases byF : F.writes c
    · have notG := (apart c byF own).2 keyed
      exact ((atX c).2 notG).1.symm.trans ((atY c).1 byF fun scan => absurd scan keyed)
    · by_cases byG : G.writes c
      · exact ((atX c).1 byG fun scan => absurd scan keyed).trans ((atY c).2 byF).2
      · exact ((atX c).2 byG).1.symm.trans (((atY c).2 byF).1.symm.trans (((atX c).2 byG).2.trans ((atY c).2 byF).2))
  have same : y = x := Cell.ext agree
    (gathered_of restX.formed restY.formed restX.compact restY.compact agree restX.quiet restY.quiet)
  exact ⟨u, ranU, same ▸ ranY⟩

/-- The steps `as` one after another, each answering `a`. -/
def chain {κ α : Type} (step : κ → State → Except Failure (State × α)) : List κ → State → Except Failure (State × List α)
  | [], s => .ok (s, [])
  | k :: ks, s => andThen (step k) (fun a t => (chain step ks t).map fun (u, as) => (u, a :: as)) s

/-- What a list of steps reads and writes, each at the state it ran from. -/
inductive Prints {κ α : Type} (Holds : State → Prop) (step : κ → State → Except Failure (State × α)) (P : Footprint → Prop) :
    List κ → State → State → List α → Footprint → Prop where
  | nil {s} : Prints Holds step P [] s s [] ⟨fun _ => False, fun _ => False⟩
  | cons {k ks s t u a as F G} : step k s = .ok (t, a) → LocalAt Holds (step k) F s → P F → Prints Holds step P ks t u as G →
      Prints Holds step P (k :: ks) s u (a :: as) (F.seq G)

theorem LocalAt.answered {α β : Type} {Holds : State → Prop} {f : State → Except Failure (State × α)} {F : Footprint} {s : State} (answer : α → β)
    (localF : LocalAt Holds f F s) : LocalAt Holds (fun t => (f t).map fun (u, a) => (u, answer a)) F s := by
  intro s' holds agree t b ran
  dsimp only at ran ⊢
  cases made : f s with
  | error e => rw [made] at ran; cases ran
  | ok out =>
    obtain ⟨t0, a⟩ := out
    rw [made] at ran; cases ran
    obtain ⟨t', ran', cells⟩ := localF s' holds agree t0 a made
    exact ⟨t', by rw [ran']; rfl, cells⟩

/-- **A stretch is local at the state it starts from**, its footprint its units' together, where each of its steps keeps `Holds`. -/
theorem Prints.local {κ α : Type} {Holds : State → Prop} {step : κ → State → Except Failure (State × α)} {P : Footprint → Prop}
    (keeps : ∀ {k s t a}, Holds s → step k s = .ok (t, a) → Holds t) {ks : List κ} {s u : State} {as : List α} {F : Footprint}
    (prints : Prints Holds step P ks s u as F) : Holds s → chain step ks s = .ok (u, as) ∧ LocalAt Holds (chain step ks) F s := by
  induction prints with
  | nil =>
    intro _
    refine ⟨rfl, fun s' _ _ t a ran => ?_⟩
    cases ran
    exact ⟨s', rfl, fun c => ⟨False.elim, fun _ => ⟨.refl c _, .refl c _⟩⟩⟩
  | @cons k ks s t u a as F G ran localF _ _ ih =>
    intro holds
    obtain ⟨ran', localG⟩ := ih (keeps holds ran)
    refine ⟨by simp only [chain, andThen, ran, ran']; rfl, ?_⟩
    refine localF.bind (Then := Holds) holds (fun t' a' made => ?_) fun s' t' a' holds' _ made => keeps holds' made
    rw [ran] at made; cases made
    exact localG.answered (a :: ·)

/-- A cell a stretch touches, one of its units touches. -/
theorem Prints.cells {κ α : Type} {Holds : State → Prop} {step : κ → State → Except Failure (State × α)} {P : Footprint → Prop} {ks : List κ}
    {s u : State} {as : List α} {F : Footprint} (prints : Prints Holds step P ks s u as F) :
    (∀ c, F.reads c → ∃ G, P G ∧ G.reads c) ∧ ∀ c, F.writes c → ∃ G, P G ∧ G.writes c := by
  induction prints with
  | nil => exact ⟨fun _ => False.elim, fun _ => False.elim⟩
  | cons _ _ holds _ ih =>
    exact ⟨fun c inside => inside.elim (fun h => ⟨_, holds, h⟩) fun h => ih.1 c h.2, fun c inside => inside.elim (fun h => ⟨_, holds, h⟩) (ih.2 c)⟩

/-- **Two stretches whose units are pairwise apart exchange**: `ks` from `s` and then `ls`, against `ls` from `s` and then `ks`. Every unit
is asked about only at the state it ran from, and `Holds` only along the two orders. -/
theorem chains_commute {κ α : Type} {program : Program} {Holds : State → Prop} (rests : ∀ s, Holds s → Rested program s)
    {step : κ → State → Except Failure (State × α)} (keeps : ∀ {k s t a}, Holds s → step k s = .ok (t, a) → Holds t)
    {P Q : Footprint → Prop} {ks ls : List κ} {s t x : State} {as bs : List α} {F G : Footprint} (holds : Holds s)
    (one : Prints Holds step P ks s t as F) (two : Prints Holds step Q ls t x bs G)
    (apart : ∀ F G, P F → Q G → ∀ c, c ≠ .running → (F.writes c → ¬ G.reads c ∧ (¬ c.Scan → ¬ G.writes c)) ∧ (G.writes c → ¬ F.reads c)) :
    ∃ u, chain step ls s = .ok (u, bs) ∧ chain step ks u = .ok (x, as) := by
  have along : ∀ (ks : List κ) {s t : State} {as : List α}, Holds s → chain step ks s = .ok (t, as) → Holds t := by
    intro ks
    induction ks with
    | nil => intro s t as held ran; cases ran; exact held
    | cons k ks ih =>
      intro s t as held ran
      simp only [chain, andThen] at ran
      split at ran
      · cases ran
      · next made =>
        cases rest : chain step ks _ with
        | error e => rw [rest] at ran; cases ran
        | ok out => rw [rest] at ran; cases ran; exact ih (keeps held made) rest
  obtain ⟨ranF, localF⟩ := one.local keeps holds
  have atT := along ks holds ranF
  obtain ⟨ranG, localG⟩ := two.local keeps atT
  refine stretches_commute ranF ranG localF localG holds atT holds (fun u b ran => along ls holds ran) (rests _ holds) (rests _ atT)
    (rests _ (along ls atT ranG)) (fun u b ran => rests _ (along ls holds ran)) (fun u b y a ran ran' => rests _ (along ks (along ls holds ran) ran'))
    (fun c writes other => ?_) fun c writes other reads => ?_
  · obtain ⟨F', inP, byF⟩ := one.cells.2 c writes
    exact ⟨fun reads => let ⟨G', inQ, byG⟩ := two.cells.1 c reads; ((apart F' G' inP inQ c other).1 byF).1 byG,
      fun keyed wrote => let ⟨G', inQ, byG⟩ := two.cells.2 c wrote; ((apart F' G' inP inQ c other).1 byF).2 keyed byG⟩
  · obtain ⟨G', inQ, byG⟩ := two.cells.2 c writes
    obtain ⟨F', inP, byF⟩ := one.cells.1 c reads
    exact (apart F' G' inP inQ c other).2 byG byF

end Kernel.Proofs.Concurrency.Equal
