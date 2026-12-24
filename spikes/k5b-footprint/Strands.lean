module

public import Kernel.Proofs.Concurrency.Schedules
import all Kernel.Proofs.Concurrency.Schedules

/-! # Spike (K5b, measurement 2 of the repricing): one looser relation instead of the exchange of whole batches

**Refuted on 2026-12-24 by the external review, and replaced by `Due`** ([README](README.md)): what this file proves holds, but the relation it
describes allows orders that end elsewhere. `Due` and `Lineage` use its lemmas on keys.

Every schedule runs a pending batch to its end before another batch's next signal, so two units of different batches are never offered
one after the other's first signal, and commuting them one at a time leaves the relation. The looser relation `Loose` lets a unit run
beside signals another line of work still has queued. It keeps what the runs showed no order may break:

- a signal waits for its batch's earlier signals and for every batch it descends from;
- a token waits for every signal of its own strand, the work that goes back to the same token or root unit without another token between.

Both are read off the keys; no state records them. Proved here: the general schedule offers only loose units (`offers_loose`,
`offers_loose_token`), and a loose unit stays loose while another runs (`signal_stays`, `token_stays`). An idle check's rule is a fact of
the state's scope tree and is not in this file. -/

@[expose] public section

namespace K5bStrands

open Kernel Kernel.Step Kernel.Laws.Step Kernel.Laws.State Kernel.Proofs.Concurrency.Schedules

/-- `a` is `b` or an ancestor of it. -/
def Below (a b : UnitKey) : Prop := a.root = b.root ∧ a.path <:+ b.path

theorem Below.refl (a : UnitKey) : Below a a := ⟨rfl, List.suffix_refl _⟩

theorem Below.trans {a b c : UnitKey} (one : Below a b) (two : Below b c) : Below a c := ⟨one.1.trans two.1, one.2.trans two.2⟩

theorem Below.push (a : UnitKey) (step : UnitStep) : Below a (a.push step) := ⟨rfl, List.suffix_cons _ _⟩

theorem ne_push (a : UnitKey) (step : UnitStep) : a ≠ a.push step := fun same => by
  have := congrArg (·.path.length) same; simp at this

/-- What is below a pushed key is that key or below what it was pushed on. -/
theorem Below.of_push {a b : UnitKey} {step : UnitStep} (below : Below a (b.push step)) : a = b.push step ∨ Below a b := by
  rcases List.suffix_cons_iff.mp below.2 with same | inner
  · exact .inl (UnitKey.ext below.1 same)
  · exact .inr ⟨below.1, inner⟩

/-- Two keys each below the other are one. -/
theorem Below.antisymm {a b : UnitKey} (one : Below a b) (two : Below b a) : a = b :=
  UnitKey.ext one.1 (one.2.eq_of_length_le two.2.length_le)

/-- Whether a step is a signal's. -/
def isSignal : UnitStep → Bool
  | .signal _ => true
  | .token _ | .idle _ | .offer .. | .finish .. | .ready .. => false

/-- Where a unit's strand begins: its nearest ancestor, itself included, that no signal step made. -/
def strand (unit : UnitKey) : UnitRoot × List UnitStep := (unit.root, unit.path.dropWhile isSignal)

theorem strand_signal (unit : UnitKey) (index : Nat) : strand (unit.signalUnit index) = strand unit := by
  simp [strand, show isSignal (.signal index) = true from rfl]

/-- `k`'s batch is one `u`'s batch descends from. -/
def Ahead (k u : UnitKey) : Prop := Below (batchOf k) (batchOf u) ∧ batchOf k ≠ batchOf u

/-- A queued signal the relation may run. -/
def LooseSignal (s : State) (u : UnitKey) : Prop :=
  ∀ (k : UnitKey) sig, s.queuedSignals[k]? = some sig → groupRoot k = false → k ≠ u →
    ¬ Ahead k u ∧ (batchOf k = batchOf u → UnitKey.breadth.val u k = .lt)

/-- A queued token of the unit `q` the relation may run. -/
def LooseToken (s : State) (q : UnitKey) : Prop :=
  ∀ (k : UnitKey) sig, s.queuedSignals[k]? = some sig → groupRoot k = false → strand k ≠ strand q

/-- Every unit behind a queued one has run. -/
def Issued (s : State) (key : UnitKey) : Prop := ∀ p, Below p key → p ≠ key → Journalled s p

/-! ## A loose unit stays loose -/

variable {s t : State} {a : UnitKey}

/-- The queue's frame of one unit (`Schedules.closureStep_signals`). -/
def Leaves (s t : State) (a : UnitKey) : Prop :=
  ∀ (key : UnitKey) sig, t.queuedSignals[key]? = some sig →
    (key ≠ a ∧ ∃ old, s.queuedSignals[key]? = some old) ∨ (∃ i, key = a.signalUnit i) ∨ groupRoot key = true

theorem signal_stays (leaves : Leaves s t a) (unrun : ¬ Journalled s a) {b : UnitKey} (issued : Issued s b) (apart : a ≠ b)
    (loose : LooseSignal s b) : LooseSignal t b := by
  intro k sig queued plain other
  rcases leaves k sig queued with ⟨_, old, before⟩ | ⟨i, rfl⟩ | grouped
  · exact loose k old before plain other
  · -- a signal `a` just queued: were `b` behind it or beside it, `a` would have run before
    have never : ¬ Below a (batchOf b) := fun below => by
      rcases batchOf_cases b with ⟨-, same⟩ | ⟨step, same⟩
      · exact unrun (issued a (same ▸ below) apart)
      · refine unrun (issued a ?_ apart)
        rw [same]; exact below.trans (.push _ _)
    refine ⟨fun ahead => never ?_, fun same => (never ?_).elim⟩
    · have := ahead.1; rwa [batchOf_signalUnit] at this
    · rw [batchOf_signalUnit] at same; exact same ▸ .refl a
  · rw [grouped] at plain; cases plain

/-- A key whose path no signal step heads begins its own strand, and lies below every key of that strand. -/
theorem below_of_strand {q : UnitKey} (heads : a.path.dropWhile isSignal = a.path) (same : strand a = strand q) : Below a q := by
  have parts := Prod.mk.inj same
  exact ⟨parts.1, heads ▸ parts.2 ▸ List.dropWhile_suffix _⟩

/-- A token stays loose beside a signal, itself queued, and beside a unit that begins its own strand. -/
theorem token_stays (leaves : Leaves s t a) (unrun : ¬ Journalled s a) {q : UnitKey} {j : Nat} (issued : Issued s (q.tokenUnit j))
    (runs : (∃ sig, s.queuedSignals[a]? = some sig ∧ groupRoot a = false) ∨ a.path.dropWhile isSignal = a.path)
    (loose : LooseToken s q) : LooseToken t q := by
  intro k sig queued plain
  rcases leaves k sig queued with ⟨_, old, before⟩ | ⟨i, rfl⟩ | grouped
  · exact loose k old before plain
  · rw [strand_signal]
    rcases runs with ⟨_, inside, ungrouped⟩ | heads
    · exact loose a _ inside ungrouped
    · intro same
      have below := below_of_strand heads same
      exact unrun (issued a (below.trans (.push _ _)) fun same => by
        rw [same] at below; exact ne_push q _ (Below.antisymm (.push _ _) below))
  · rw [grouped] at plain; cases plain

/-! ## The general schedule offers only loose units -/

/-- Only the draining batch has work queued behind it. -/
def Nested (s : State) (d : Option UnitKey) : Prop :=
  ∀ (k u : UnitKey) sk su, s.queuedSignals[k]? = some sk → s.queuedSignals[u]? = some su → groupRoot k = false → Ahead k u → d = some (batchOf k)

theorem offers_loose {d : Option UnitKey} {idle : List ScopeOccurrence} {u : UnitKey} {sig : Signal} {b : UnitKey} (nested : Nested s d)
    (offered : Enabled.signal u sig b ∈ enabledUnits s d idle) : LooseSignal s u := by
  intro k sk queued plain other
  have own := mem_enabledUnits offered
  obtain ⟨⟨_, _⟩, inside, same⟩ := (enabled_heads (d := d) (idle := idle) own).1 _ offered
  cases same
  refine ⟨fun ahead => ?_, fun batch => ?_⟩
  · have drains := nested k _ _ _ queued own plain ahead
    obtain ⟨⟨_, _⟩, _, same, batch⟩ := (enabled_heads (d := d) (idle := idle) queued).2.2 drains _ offered
    cases same
    exact ahead.2 batch.symm
  · exact (Laws.State.UnitKey.breadth_total fun same => other same.symm).resolve_right ((headsOf_spec s).least _ inside _ (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr queued) batch)

theorem offers_loose_token {d : Option UnitKey} {idle : List ScopeOccurrence} {q : UnitKey} {j : Nat} {token : Token}
    (offered : Enabled.token (q.tokenUnit j) token ∈ enabledUnits s d idle) : LooseToken s q := by
  intro k sig queued _
  obtain ⟨_, _, same⟩ := (enabled_heads (d := d) (idle := idle) queued).1 _ offered
  cases same

/-- `Nested` after a signal the schedule offered, which then drains its batch. The one new way to break it is a group root queued under a
unit an outside batch still precedes, which `grouped` rules out: a loop's finish. -/
theorem nested_signal {p : UnitKey} {i : Nat} {d : Option UnitKey} {idle : List ScopeOccurrence} {next : Signal} {b : UnitKey} (nested : Nested s d) (leaves : Leaves s t (p.signalUnit i))
    (unrun : ¬ Journalled s (p.signalUnit i)) (issued : ∀ (k : UnitKey) sig, s.queuedSignals[k]? = some sig → Issued s k)
    (offered : Enabled.signal (p.signalUnit i) next b ∈ enabledUnits s d idle)
    (grouped : ∀ (k u : UnitKey) sk su, t.queuedSignals[k]? = some sk → t.queuedSignals[u]? = some su → groupRoot k = false → groupRoot u = true →
      Ahead k u → batchOf k = p) : Nested t (drainsFixed (p.signalUnit i)) := by
  have loose := offers_loose nested offered
  intro k u sk su queuedK queuedU plain ahead
  have drains : drainsFixed (p.signalUnit i) = some p := by unfold drainsFixed; rw [not_grouped_push, batchOf_signalUnit]; rfl
  rw [drains]
  -- a batch still queued whose signals precede the running unit's batch is behind no loose unit
  have old : ∀ {k : UnitKey} {sk}, s.queuedSignals[k]? = some sk → groupRoot k = false → k ≠ p.signalUnit i →
      Below (batchOf k) p → batchOf k = p := fun {k _} before plain other below => Classical.byContradiction fun apart =>
    (loose k _ before plain other).1 ⟨by rwa [batchOf_signalUnit], by rwa [batchOf_signalUnit]⟩
  have fresh : ∀ {u : UnitKey} {su}, s.queuedSignals[u]? = some su → u ≠ p.signalUnit i → ¬ Below (p.signalUnit i) (batchOf u) :=
    fun {u _} before other below => by
      rcases batchOf_cases u with ⟨-, same⟩ | ⟨step, same⟩
      · exact unrun (issued u _ before _ (same ▸ below) fun e => other e.symm)
      · exact unrun (issued u _ before _ (by rw [same]; exact below.trans (.push _ _)) fun e => other e.symm)
  cases group : groupRoot u with
  | true => rw [grouped k u sk su queuedK queuedU plain group ahead]
  | false =>
    rcases leaves u su queuedU with ⟨otherU, _, beforeU⟩ | ⟨j, rfl⟩ | bad
    · rcases leaves k sk queuedK with ⟨otherK, _, beforeK⟩ | ⟨j, rfl⟩ | bad
      · -- both were queued: the batch `k` belongs to drained, so the offered unit was one of it
        have drained := nested k u _ _ beforeK beforeU plain ahead
        obtain ⟨⟨_, _⟩, _, same, batch⟩ := (enabled_heads (d := d) (idle := idle) beforeK).2.2 drained _ offered
        cases same
        rw [← batch, batchOf_signalUnit]
      · have := ahead.1; rw [batchOf_signalUnit] at this
        exact (fresh beforeU otherU this).elim
      · rw [bad] at plain; cases plain
    · rcases leaves k sk queuedK with ⟨otherK, _, beforeK⟩ | ⟨j', rfl⟩ | bad
      · have below := ahead.1; rw [batchOf_signalUnit] at below
        rcases below.of_push with same | inner
        · exact absurd (by rw [batchOf_signalUnit]; exact same) ahead.2
        · rw [old beforeK plain otherK inner]
      · exact absurd (by rw [batchOf_signalUnit, batchOf_signalUnit]) ahead.2
      · rw [bad] at plain; cases plain
    · rw [bad] at group; cases group

end K5bStrands
