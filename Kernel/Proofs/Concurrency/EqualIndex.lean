module

public import Kernel.Proofs.Concurrency.EqualLocal
public import Kernel.Laws.State.Invariant
public import Kernel.Laws.State.ReachKept
public import Kernel.Laws.State.BusyIndex

/-! # Spike: content fixes the gathered indexes, so two local units apart run in either order to one state -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal

open Kernel Kernel.Laws.State

/-- The compensation registry's indexes keep no zero count and no empty entry. -/
structure CompactRegistry (c : Compensations) : Prop where
  holders : ∀ (k : ScopeOccurrenceId) inner, c.holders[k]? = some inner → inner ≠ ∅
  resumes : ∀ (k : ScopeOccurrenceId) inner, c.resumes[k]? = some inner → inner ≠ ∅
  triggers : ∀ k : InstanceName, c.triggers[k]? ≠ some 0
  retainedIn : ∀ (k : ScopeOccurrenceId) inner, c.retainedIn[k]? = some inner → inner ≠ ∅

/-- No counting index keeps a count of zero, and no gathering index an empty entry: what `countUnmark`, `reachUnmark` and
`tokensDrop` erase. `WellFormed` states it of `owners`, `attached`, `elements` and `reachIn`'s inner maps only. -/
structure Compact (s : State) : Prop where
  busyCount : ∀ k : ScopeOccurrenceId, s.busyCount[k]? ≠ some 0
  calledIn : ∀ k : InstanceName, s.calledIn[k]? ≠ some 0
  offerRounds : ∀ k : UnitKey, s.offerRounds[k]? ≠ some 0
  tokensIn : ∀ (k : ScopeOccurrenceId) inner, s.tokensIn[k]? = some inner → inner ≠ ∅
  reachIn : ∀ (k : ScopeOccurrenceId) inner, s.reachIn[k]? = some inner → inner ≠ ∅
  registry : CompactRegistry s.slots.compensation

theorem counts_unique {κ : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ] {a b : TreeMap κ Nat compare}
    (full : ∀ k : κ, a[k]? ≠ some 0) (full' : ∀ k : κ, b[k]? ≠ some 0) (same : ∀ k, a.getD k 0 = b.getD k 0) : a = b :=
  Std.ExtTreeMap.ext_getElem? fun k => by
    have at_ := same k
    have fa := full k
    have fb := full' k
    rw [Std.ExtTreeMap.getD_eq_getD_getElem?, Std.ExtTreeMap.getD_eq_getD_getElem?] at at_
    cases ha : a[k]? <;> cases hb : b[k]? <;> rw [ha] at at_ fa <;> rw [hb] at at_ fb <;> simp at at_ fa fb ⊢ <;> omega

theorem nested_unique {κ ι β : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ] [Ord ι] [Std.TransOrd ι] [Std.LawfulEqOrd ι]
    {a b : TreeMap κ (TreeMap ι β compare) compare} (full : ∀ (k : κ) inner, a[k]? = some inner → inner ≠ ∅)
    (full' : ∀ (k : κ) inner, b[k]? = some inner → inner ≠ ∅) (same : ∀ k, a.getD k ∅ = b.getD k ∅) : a = b :=
  Std.ExtTreeMap.ext_getElem? fun k => by
    have at_ := same k
    rw [Std.ExtTreeMap.getD_eq_getD_getElem?, Std.ExtTreeMap.getD_eq_getD_getElem?] at at_
    cases ha : a[k]? with
    | none =>
      cases hb : b[k]? with
      | none => rfl
      | some inner => rw [ha, hb] at at_; exact absurd at_.symm (full' k inner hb)
    | some inner =>
      cases hb : b[k]? with
      | none => rw [ha, hb] at at_; exact absurd at_ (full k inner ha)
      | some inner' => rw [ha, hb] at at_; exact congrArg some at_

/-- **Content fixes the gathered indexes.** Two well-formed, compact states that agree on every cell, with no reach
reports, agree on every index. -/
theorem gathered_of {program : Program} {s t : State} (formed : WellFormed program s) (formed' : WellFormed program t)
    (compact : Compact s) (compact' : Compact t) (agree : ∀ c : Cell, c.Agree s t) (quiet : s.reporting = [])
    (quiet' : t.reporting = []) : Gathered s t := by
  have running := agree .running
  simp only [Cell.Agree, runningOf, Prod.mk.injEq] at running
  obtain ⟨-, -, batch, -, -, -, -⟩ := running
  have records : t.occurrenceMap = s.occurrenceMap := Std.ExtTreeMap.ext_getElem? fun k => agree (.record k)
  have scopes : t.scopeMap = s.scopeMap := Std.ExtTreeMap.ext_getElem? fun k => agree (.scope k)
  have items : t.openItems = s.openItems := Std.ExtTreeMap.ext_getElem? fun k => agree (.item k)
  have tokens : t.queuedTokens = s.queuedTokens := Std.ExtTreeMap.ext_getElem? fun k => agree (.token k)
  have ran : t.transitions = s.transitions := Std.ExtTreeMap.ext_getElem? fun k => agree (.transition k)
  have parked : t.slots.parkedMap = s.slots.parkedMap := Std.ExtTreeMap.ext_getElem? fun k => agree (.parked k)
  have held : t.slots.heldMap = s.slots.heldMap := Std.ExtTreeMap.ext_getElem? fun k => agree (.held k)
  have listed : t.scopes = s.scopes := by rw [scopes_eq, scopes_eq, scopes]
  have queued : allQueuedTokens t = allQueuedTokens s := by simp only [allQueuedTokens, tokens, batch]
  have runs : t.slots.compensation.runMap = s.slots.compensation.runMap := Std.ExtTreeMap.ext_getElem? fun k => agree (.run k)
  have retained : t.slots.compensation.retained = s.slots.compensation.retained := Std.ExtTreeMap.ext_getElem? fun k => agree (.retained k)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, quiet'.trans quiet.symm, ?_, ?_, ?_, ?_⟩
  · refine counts_unique compact'.busyCount compact.busyCount fun k => ?_
    rw [formed'.busy k, formed.busy k, busyScopes_eq, busyScopes_eq, queued, items, listed, occurrences_eq, occurrences_eq, records, keptAlive_eq, keptAlive_eq, parked, held]
  · refine nested_unique compact'.tokensIn compact.tokensIn fun k => Std.ExtTreeMap.ext_mem_unit fun u => ?_
    rw [formed'.tokensIn k u, formed.tokensIn k u, tokens]
  · exact formed'.elements.unique (items ▸ formed.elements)
  · refine nested_unique compact'.reachIn compact.reachIn fun k => ?_
    have entries : t.reachEntries = s.reachEntries := by
      rw [reachEntries_eq, reachEntries_eq, queued, items, listed, parked_eq, parked_eq, held_eq, held_eq, parked, held]
    have full : ∀ {x : State}, ReachCounted x → ∀ key : ReachKey, (x.reachIn.getD k ∅)[key]? ≠ some 0 := by
      intro x counted key found
      refine counted.positive k key (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl)) ?_
      rw [reachCount, Std.ExtTreeMap.getD_eq_getD_getElem?, found]; rfl
    refine counts_unique (full formed'.reach) (full formed.reach) fun key => ?_
    have a := formed'.reach.count k key
    have b := formed.reach.count k key
    rw [entries] at a
    exact a.trans b.symm
  · refine counts_unique compact'.calledIn compact.calledIn fun k => ?_
    rw [formed'.called k, formed.called k, listed]
  · refine counts_unique compact'.offerRounds compact.offerRounds fun k => ?_
    rw [formed'.rounds k, formed.rounds k, ran]
  · refine Std.ExtTreeMap.ext_getElem? fun k => ?_
    have a := formed'.parkedIndexed k
    have b := formed.parkedIndexed k
    rw [parked] at a
    have same := a.trans b.symm
    cases ha : t.slots.parkedIndex[k]? <;> cases hb : s.slots.parkedIndex[k]? <;> simp [ha, hb] at same ⊢
  · refine nested_unique compact'.registry.holders compact.registry.holders fun k => Std.ExtTreeMap.ext_mem_unit fun key => ?_
    rw [formed'.holders k key, formed.holders k key, runs]
  · refine nested_unique compact'.registry.resumes compact.registry.resumes fun k => ?_
    have full : ∀ {x : State}, ResumesCounted x.slots.compensation → ∀ key : ReachKey, (x.slots.compensation.resumes.getD k ∅)[key]? ≠ some 0 := by
      intro x counted key found
      refine counted.positive k key (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl)) ?_
      rw [reachCount, Std.ExtTreeMap.getD_eq_getD_getElem?, found]; rfl
    refine counts_unique (full formed'.resumes) (full formed.resumes) fun key => ?_
    have a := formed'.resumes.count k key
    have b := formed.resumes.count k key
    rw [runs] at a
    exact a.trans b.symm
  · refine counts_unique compact'.registry.triggers compact.registry.triggers fun k => ?_
    rw [formed'.triggers k, formed.triggers k, runs]
  · refine nested_unique compact'.registry.retainedIn compact.registry.retainedIn fun k => Std.ExtTreeMap.ext_mem_unit fun key => ?_
    rw [formed'.retainedIn k key, formed.retainedIn k key, retained]

/-- Every well-formed state is compact: `WellFormed` carries each clause. -/
theorem WellFormed.compact {program : Program} {s : State} (formed : WellFormed program s) : Compact s :=
  ⟨formed.busyCompact, formed.indexes.calledIn, formed.indexes.offerRounds, formed.indexes.tokensIn,
    formed.reach.nonEmpty, ⟨formed.registryCompact.holders, formed.registryCompact.resumes, formed.registryCompact.triggers,
      formed.registryCompact.retainedIn⟩⟩

/-! ## The frame law to equality -/

/-- What holds between two micro-steps of a closure, and what its proof needs: the state's invariant, no zero count or
empty entry, no reach report, and the running micro-step's own parts at rest. -/
structure Rested (program : Program) (s : State) : Prop where
  formed : WellFormed program s
  compact : Compact s
  quiet : s.reporting = []
  running : runningOf s = (.ofRoot .seed, 0, [], [], [], [], {})

/-- A footprint without the running micro-step's own parts. -/
def Footprint.rested (F : State → Footprint) (s : State) : Footprint where
  reads c := (F s).reads c ∧ c ≠ .running
  writes c := (F s).writes c ∧ c ≠ .running

/-- A unit that starts and ends at rest neither reads nor writes the running micro-step's parts, as another unit sees it. -/
theorem Local.rested {α : Type} {program : Program} {f : State → Except Failure (State × α)} {F : State → Footprint}
    (localF : Local (Rested program) f F) (keeps : ∀ s t a, Rested program s → f s = .ok (t, a) → Rested program t) :
    Local (Rested program) f (Footprint.rested F) := by
  have still : ∀ {s t : State}, Rested program s → Rested program t → Cell.running.Agree s t :=
    fun a b => b.running.trans a.running.symm
  intro s s' atS atS' agree
  obtain ⟨fails, runs⟩ := localF s s' atS atS' fun c reads => by
    by_cases own : c = .running
    · subst own; exact still atS atS'
    · exact agree c ⟨reads, own⟩
  refine ⟨fails, fun t a ran => ?_⟩
  obtain ⟨t', ran', cells⟩ := runs t a ran
  refine ⟨t', ran', fun c => ⟨fun written => (cells c).1 written.1, fun unwritten => ?_⟩⟩
  by_cases own : c = .running
  · subst own; exact ⟨still atS (keeps s t a atS ran), still atS' (keeps s' t' a atS' ran')⟩
  · exact (cells c).2 fun h => unwritten ⟨h, own⟩

/-- **Two local units apart commute to one state.** Each unit is local and keeps what holds between micro-steps; neither
writes a cell the other reads or writes. Then both orders run, and they end in equal states. No premise names a feature. -/
theorem units_commute {α β : Type} {program : Program} {f : State → Except Failure (State × α)}
    {g : State → Except Failure (State × β)} {F G : State → Footprint} (localF : Local (Rested program) f F)
    (localG : Local (Rested program) g G) (keepsF : ∀ s t a, Rested program s → f s = .ok (t, a) → Rested program t)
    (keepsG : ∀ s t b, Rested program s → g s = .ok (t, b) → Rested program t) {s t u : State} {a : α} {b : β}
    (rested : Rested program s) (ranF : f s = .ok (t, a)) (ranG : g s = .ok (u, b))
    (apart : ∀ c, (F s).writes c → c ≠ .running → ¬ (G s).reads c ∧ ¬ (G s).writes c)
    (apart' : ∀ c, (G s).writes c → c ≠ .running → ¬ (F s).reads c) :
    ∃ x, g t = .ok (x, b) ∧ f u = .ok (x, a) := by
  have atT := keepsF s t a rested ranF
  have atU := keepsG s u b rested ranG
  obtain ⟨x, y, runs, runs', agree⟩ := (localF.rested keepsF).square (localG.rested keepsG) rested atT atU ranF ranG
    (fun c writes => ⟨fun reads => (apart c writes.1 writes.2).1 reads.1, fun writes' => (apart c writes.1 writes.2).2 writes'.1⟩)
    (fun c writes reads => apart' c writes.1 writes.2 reads.1)
  have atX := keepsG t x b atT runs
  have atY := keepsF u y a atU runs'
  have same : y = x := Cell.ext agree (gathered_of atX.formed atY.formed atX.compact atY.compact agree atX.quiet atY.quiet)
  exact ⟨x, runs, same ▸ runs'⟩

end Kernel.Proofs.Concurrency.Equal
