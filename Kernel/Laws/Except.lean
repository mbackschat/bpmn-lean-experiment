module

/-! # Laws of `Except`: what a successful run of a monadic step ran

The three facts the feature Laws modules read off a hook body's `Except` steps when the hook succeeded: a bind ran both
steps, a map mapped a success and a fold kept what its steps keep (`Kernel.Laws.Propagation`, `Kernel.Laws.Subscriptions`). They read no kernel module.
Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws

/-- A bind that succeeded ran both steps. -/
theorem ok_bind {α β ε : Type} {x : Except ε α} {f : α → Except ε β} {b : β} (ran : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error failure => exact absurd ran (by simp [bind, Except.bind])
  | ok a => exact ⟨a, by simp, by simpa [bind, Except.bind] using ran⟩

/-- A map that succeeded mapped a success. -/
theorem ok_map {α β ε : Type} {x : Except ε α} {f : α → β} {b : β} (ran : x.map f = .ok b) :
    ∃ a, x = .ok a ∧ b = f a := by
  cases x with
  | error failure => simp [Except.map] at ran
  | ok a => exact ⟨a, rfl, (Except.ok.inj ran).symm⟩

/-- A monadic left fold in `Except` keeps what each step keeps of the items folded. -/
theorem foldlM_holds {α β ε : Type} {holds : β → Prop} {f : β → α → Except ε β} :
    ∀ (items : List α), (∀ b a after, a ∈ items → holds b → f b a = .ok after → holds after) →
      ∀ (b after : β), holds b → items.foldlM f b = .ok after → holds after
  | [], _, _, _, start, ran => by
    simp only [List.foldlM_nil] at ran
    exact (Except.ok.inj ran) ▸ start
  | _ :: rest, each, _, after, start, ran => by
    simp only [List.foldlM_cons] at ran
    obtain ⟨mid, stepped, ran⟩ := ok_bind ran
    exact foldlM_holds rest (fun b a after inside => each b a after (List.mem_cons_of_mem _ inside)) mid after
      (each _ _ _ List.mem_cons_self start stepped) ran

end Kernel.Laws
