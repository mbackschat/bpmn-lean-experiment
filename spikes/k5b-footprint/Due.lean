module

public import Kernel.Proofs.Concurrency.Contained
import all Kernel.Proofs.Concurrency.Contained
import all Kernel.Proofs.Concurrency.Schedules
public import Strands
import all Strands

/-! # Spike (K5b, repricing): the relation that replaces the looser one

The external review of 2026-12-24 refuted the looser relation of `Strands` twice. An idle check beside a queued broadcast lets a second broadcast
overtake the first, and the general schedule itself runs a child before the rest of its batch once a loop's finish has interrupted the
batch. `due` answers both and tracks no draining batch:

- a token or an idle check runs only where no signal is queued, as in the kernel;
- a signal runs once its batch's earlier signals and every batch it descends from have run.

Proved here: the kernel's own order is a run of it (`kernel_due`), and so is any order of the enabled units where the queue nests
(`any_due`, whose one premise is `Nesting`). A due signal stays due while another one runs (`Clear.stays`). -/

@[expose] public section

namespace K5bDue

open Kernel Kernel.Step Kernel.Laws.Step Kernel.Laws.State Kernel.Proofs.Concurrency Kernel.Proofs.Concurrency.Metered
open Kernel.Proofs.Concurrency.Schedules K5bStrands

/-- No batch `u` descends from has a signal queued. A group root is no part of the batch it stands beside. -/
def Clear (s : State) (u : UnitKey) : Prop :=
  ∀ (k : UnitKey) sig, s.queuedSignals[k]? = some sig → groupRoot k = false → ¬ Ahead k u

/-- What may run at `s`: what `Step.enabledUnits` offers while no batch drains, a signal only where it is clear. -/
def Due (s : State) (e : Enabled) : Prop :=
  e ∈ enabledUnits s none (idleChecks s) ∧ ∀ u sig b, e = .signal u sig b → Clear s u

/-- The schedule that contains both compared ones. -/
def due (ctx : Ctx) : Sched where
  body := fun _ => ctx
  picks := fun m e => Due m.state e
  drains := fun _ => none
  rest := fun m => enabledUnits m.state none (idleChecks m.state) = []

/-! ## The kernel's own order -/

theorem ahead_shallower {k u : UnitKey} (ahead : Ahead k u) : k.path.length < u.path.length := by
  have shorter : (batchOf k).path.length < (batchOf u).path.length := by
    refine Nat.lt_of_le_of_ne ahead.1.2.length_le fun same => ahead.2 ?_
    exact UnitKey.ext ahead.1.1 (ahead.1.2.eq_of_length same)
  rcases batchOf_cases k with ⟨emptyK, sameK⟩ | ⟨stepK, sameK⟩ <;> rcases batchOf_cases u with ⟨emptyU, sameU⟩ | ⟨stepU, sameU⟩
  · rw [sameK, sameU] at shorter; exact shorter
  · rw [emptyK]; rw [sameU]; simp [UnitKey.push]
  · rw [sameU, emptyU] at shorter; simp at shorter
  · rw [sameK, sameU]; simpa using shorter

/-- The global breadth minimum is behind no queued batch, whichever they are. -/
theorem first_clear {s : State} {u : UnitKey} {sig : Signal} (next : firstBreadth s.queuedSignals = some (u, sig)) : Clear s u := by
  intro k sk queued _ ahead
  have shallower := ahead_shallower ahead
  have other : k ≠ u := fun same => by subst same; exact absurd shallower (Nat.lt_irrefl _)
  exact breadth_asymm (breadth_shallower shallower) (firstBreadth_least next queued other)

theorem first_due {s : State} {u : UnitKey} {sig : Signal} (next : firstBreadth s.queuedSignals = some (u, sig)) :
    Due s (.signal u sig (batchOf u)) := by
  refine ⟨?_, fun _ _ _ same => by cases same; exact first_clear next⟩
  have offered := picks_fixed (whole_none s) (idle := idleChecks s) next
  rcases List.mem_append.mp offered with own | root
  · exact own
  · -- a group root that is the minimum heads its batch, and with no batch draining every head is offered
    have listed : Enabled.signal u sig (batchOf u) ∈ signalsOf (headsOf s) := mem_signalsOf.mpr ⟨_, first_head next, rfl⟩
    rw [enabledUnits_eq]
    unfold enabledTail
    simp only [Option.bind_none]
    have nonempty : (signalsOf (headsOf s)).isEmpty = false := by
      cases h : signalsOf (headsOf s) with
      | nil => rw [h] at listed; cases listed
      | cons _ _ => rfl
    simp only [nonempty, Bool.not_false, ↓reduceIte]
    exact listed

/-- **The kernel's own order is a run of `due`**, and nothing about the state is needed for it. -/
theorem kernel_carries {hooks : Hooks} {ctx : Ctx} (ordered : ctx.program.options.branchSchedule = .orderInvariant)
    (fixed : ∀ log s, settleCtx ctx log s = ctx) : Carries hooks (kernelSched ctx) (due ctx) SameBut where
  same related := related
  body _ := fixed _ _
  picks {m n e} related _ picked := by
    show Due n.state e
    rw [related.state]
    cases e with
    | signal unit next batch => obtain ⟨batched, first⟩ := picked; subst batched; exact first_due first
    | token unit token =>
      obtain ⟨unsignalled, next⟩ := picked
      rw [nextToken_orderInvariant ordered] at next
      refine ⟨?_, fun _ _ _ same => by cases same⟩
      rw [enabled_unsignalled unsignalled]
      exact List.mem_append_left _
        (List.mem_map.mpr ⟨(unit, token), Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr (earliest_mem next), rfl⟩)
    | idle scope =>
      obtain ⟨unsignalled, _, idle⟩ := picked
      rw [idleScope?_eq, ← idleChecks_eq] at idle
      refine ⟨?_, fun _ _ _ same => by cases same⟩
      rw [enabled_unsignalled unsignalled]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨scope, leastPosition_mem idle, rfl⟩)
  rest {m n} related rested := by
    show enabledUnits n.state none (idleChecks n.state) = []
    rw [related.state]
    obtain ⟨unsignalled, untokened, unidle⟩ := rested
    rw [fixed] at unidle
    exact enabled_rested ordered unsignalled untokened unidle
  unit related _ _ _ := related.charge _ _ _ _ _
  join related _ _ _ := related.charge _ _ _ _ _

/-! ## Any order of the enabled units -/

/-- Wherever `anySched` stands, only the draining batch has queued work behind it. -/
structure Nesting (hooks : Hooks) (ctx : Ctx) (P : Metered → Prop) : Prop where
  nested : ∀ {m}, P m → Nested m.state m.draining
  unit : ∀ {m e key after}, P m → m.state.status = .running → (anySched ctx).picks m e → runEnabled hooks ctx e m.state = .ok (key, after) →
    P (m.charge key ((anySched ctx).drains e) [] { after with reporting := [] })
  join : ∀ {m slot later key after}, P m → m.state.status = .running → JoinNext hooks (anySched ctx) m slot later → fireJoin hooks ctx slot m.state = .ok (key, after) →
    P (m.charge key none later { after with reporting := [] })

theorem offered_clear {s : State} {d : Option UnitKey} {idle : List ScopeOccurrence} {u : UnitKey} {sig : Signal} {b : UnitKey}
    (nested : Nested s d) (offered : Enabled.signal u sig b ∈ enabledUnits s d idle) : Clear s u := by
  intro k sk queued plain ahead
  by_cases same : k = u
  · subst same; exact ahead.2 rfl
  · exact (offers_loose nested offered k sk queued plain same).1 ahead

/-- **Any order of the enabled units is a run of `due`**, where the queue nests. -/
theorem any_carries {hooks : Hooks} {ctx : Ctx} {P : Metered → Prop} (nesting : Nesting hooks ctx P) :
    Carries hooks (anySched ctx) (due ctx) fun m n => SameBut m n ∧ P m where
  same related := related.1
  body _ := rfl
  picks {m n e} related _ picked := by
    show Due n.state e
    rw [related.1.state]
    exact ⟨enabled_none picked, fun u sig b same => by subst same; exact offered_clear (nesting.nested related.2) picked⟩
  rest {m n} related rested := by
    show enabledUnits n.state none (idleChecks n.state) = []
    rw [related.1.state]
    have := rests_general none rested
    exact (List.append_eq_nil_iff.mp this).1
  unit related running picked ran := ⟨related.1.charge _ _ _ _ _, nesting.unit related.2 running picked ran⟩
  join related running next fired := ⟨related.1.charge _ _ _ _ _, nesting.join related.2 running next fired⟩

/-! ## A due signal stays due -/

theorem Clear.stays {s t : State} {a b : UnitKey} (leaves : Leaves s t a) (unrun : ¬ Journalled s a) (issued : Issued s b) (apart : a ≠ b)
    (clear : Clear s b) : Clear t b := by
  intro k sig queued plain ahead
  rcases leaves k sig queued with ⟨_, old, before⟩ | ⟨i, rfl⟩ | grouped
  · exact clear k old before plain ahead
  · have below := ahead.1
    rw [batchOf_signalUnit] at below
    rcases batchOf_cases b with ⟨-, same⟩ | ⟨step, same⟩
    · exact unrun (issued a (same ▸ below) apart)
    · refine unrun (issued a ?_ apart)
      rw [same]; exact below.trans (.push _ _)
  · rw [grouped] at plain; cases plain

end K5bDue
