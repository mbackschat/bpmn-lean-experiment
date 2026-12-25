module

public import Neighbours
import all Neighbours
import all Blending
import all Hearing
import all Overheard
import all Crossing
import all Mixing
import all Waking
import all Offered
import all Offer
import all Bounded
import all Ends
import all Accuracy
import all AccuracyLaws
import all Stands
import all Kernel.Feature.Subscriptions.Conditions
import all Closers
import all Scribes
import all Exits
import all Batch
import all Survive
import all Bound
import all Needs
import all Kinds
import all Raised
import all Tells
import all Stretch
import all EqualLeave
import all EqualBound
import all EqualIndex
import all Kernel.Proofs.Concurrency.Absence
import all Tallied
import all Writes
import all Strangers
import all Siblings
import all Passes
import all Counts
import all Settles
import all Removes
import all Works
import all Cancels
import all Crosses
import all Fired
import all Signalled
import all Stages
import all Unit
import all Leaves
import all Mixed
import all Lineage
import all EqualWrite
import all EqualNames
import all Kernel.State
import all Kernel.State.Items
import all Kernel.State.Wait
import all Kernel.State.Token
import all Kernel.State.Removal
import all Kernel.State.Busy
import all Kernel.State.Draft
import all Kernel.Hooks
import all Kernel.IL.Types
import all Kernel.Step
import all Kernel.Step.Begin
import all Kernel.Step.Stale
import all Kernel.Step.Outputs
import all Kernel.Step.Release
import all Kernel.Registry
import all Kernel.Feature.Flow
import all Kernel.Feature.Data
import all Kernel.Feature.Compensation
import all Kernel.Feature.Subscriptions
import all Kernel.Laws.Step
import all Kernel.Step.Finish
import all Kernel.State.Tree
import all Kernel.Feature.Scopes
import all Kernel.Laws.Hooks
import all Bared
import all Standing
import all Arrived
import all Hosts
import all Guarded
import all Pair
import all Batches
import all Grid
import all Begun
import all Stays
import all Exchange

/-!
# Spike (K5b, eleventh pilot): a completion beside any unit that writes nothing

`Mixing` exchanges a completion no condition hears with each of the ten kinds. Here it is exchanged with any `Neighbour`, so with a unit that runs an element
through as well, by the same proof.
-/

@[expose] public section

namespace K5bClosers

open Kernel Kernel.Step Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bGeneral K5bOffered K5bExchange K5bUnit K5bPlain K5bWipes
open Kernel.Laws.State hiding ordered HangsOn Fired
open K5bWaking (conditionReads)
open K5bTallied (tally Bare)
open K5bAccuracy (Wired)

local instance waitsMingling : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t u : State} {v w : UnitKey} {x : ScopeOccurrenceId} {entry : ScopeOccurrence} {o : Occurrence} {header : Header} {payload : ScopePayload} {type_ : String}
  {writes : List (String × Value)} {flows : List FlowId} {q : Own} {e' : Effect} {G V : Foot} {run : State → Outcome} {Holds : State → Prop}

section
variable (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (whole : Whole ctx s) (model : Model ctx o header payload type_ writes flows) (c : Pends ctx v x entry o s) (untokened : s.queuedTokens[v]? = none)
  (b : Neighbour ctx w q e' G V run Holds s) (sep : Sep s (closerOwn o) q) (unrelated : Unrelated v w) (apart : Apart' (closerEffect o writes) e')
include wired asked whole model c untokened b sep unrelated apart

theorem closer_rests {r r' : State} (whole : Whole ctx r) (c : Pends ctx v x entry o r) (bare : r.queuedTokens[v]? = none) (ran : tally ctx v x entry r = .ok r') : Whole ctx r' ∧ Rested ctx.program r' :=
  have l := closer_left wired model c.closes ran
  have whole' := closer_whole wired asked whole c bare l.bound ran
  ⟨whole', whole'.mixed.placed.1, l.compact, l.quiet, l.running⟩

/-- The other unit after the completion. -/
theorem neighbour_outlasts (ran : tally ctx v x entry s = .ok t) : Holds t ∧ ∀ y, run t = .ok y → Rested ctx.program y := by
  have cells := (mixed_apart c.closes b.tells sep unrelated whole.called (free_of asked whole) c.unheld untokened apart).1
  have adds := closer_adds wired model c.closes ran
  obtain ⟨_, _, kept⟩ := (closer_held wired model c.closes).located s ⟨c.closes, rfl⟩ (fun c _ => .refl c s) t () (lift_ok.mpr ran)
  exact b.lasts (closerOwn o) t sep (fun item stands acts => absurd (Option.some.inj acts).symm (c.closes.waits _ item stands).1) adds (closer_whole wired asked whole c untokened (adds.bound whole.bound) ran)
    fun d reads own => ((kept d).2 fun written => (cells d written own).1 reads).1

/-- The completion after the other unit. -/
theorem closer_remains (ran : run s = .ok t) : Pends ctx v x entry o t ∧ t.queuedTokens[v]? = none :=
  have cells := (mixed_apart c.closes b.tells sep unrelated whole.called (free_of asked whole) c.unheld untokened apart).2
  closer_lasts (writes := writes) asked whole c untokened sep (b.adds t ran) (b.rested ran) fun {d} reads own => b.still ran fun written => cells d (b.writes d written) own reads

/-- **The completion, then the other unit.** -/
theorem closer_neighbour_meet {y : State} (ran : tally ctx v x entry s = .ok t) (ran' : run t = .ok y) : ∃ u, run s = .ok u ∧ tally ctx v x entry u = .ok y := by
  have cells := mixed_apart c.closes b.tells sep unrelated whole.called (free_of asked whole) c.unheld untokened apart
  have rests := fun {r r' : State} => closer_rests (r := r) (r' := r') wired asked whole model c untokened b sep unrelated apart
  have atT := neighbour_outlasts wired asked whole model c untokened b sep unrelated apart ran
  have atU := fun {u} (made : run s = .ok u) => closer_remains wired asked whole model c untokened b sep unrelated apart made
  obtain ⟨u, one, two⟩ := units_meet (a := ()) (b := ()) (lift_ok.mpr ran) (lift_ok.mpr ran') (closer_held wired model c.closes) b.runs ⟨c.closes, rfl⟩ b.holds atT.1 (fun u _ made => have at_ := (atU (lift_ok.mp made)).1; ⟨at_.closes, at_.found.trans c.found.symm⟩)
    c.closes.rest (rests whole c untokened ran).2 (fun u _ made => b.rested (lift_ok.mp made)) (fun z _ made => atT.2 z (lift_ok.mp made))
    (fun u _ z _ made then_ => (rests (b.whole u (lift_ok.mp made)) (atU (lift_ok.mp made)).1 (atU (lift_ok.mp made)).2 (lift_ok.mp then_)).2)
    (fun d written own => ⟨fun read => (cells.1 d written own).1 (b.reads d read), fun keyed written' => (cells.1 d written own).2 keyed (b.writes d written')⟩) fun d written own read => cells.2 d (b.writes d written) own (.inl read)
  exact ⟨u, (lift_ok (a := ())).mp one, (lift_ok (a := ())).mp two⟩

/-- **The other unit, then the completion.** -/
theorem neighbour_closer_meet {y : State} (ran : run s = .ok t) (ran' : tally ctx v x entry t = .ok y) : ∃ u, tally ctx v x entry s = .ok u ∧ run u = .ok y := by
  have cells := mixed_apart c.closes b.tells sep unrelated whole.called (free_of asked whole) c.unheld untokened apart
  have rests := fun {r r' : State} => closer_rests (r := r) (r' := r') wired asked whole model c untokened b sep unrelated apart
  have atT := closer_remains wired asked whole model c untokened b sep unrelated apart ran
  have atU := fun {u} (made : tally ctx v x entry s = .ok u) => neighbour_outlasts wired asked whole model c untokened b sep unrelated apart made
  obtain ⟨u, one, two⟩ := units_meet (a := ()) (b := ()) (lift_ok.mpr ran) (lift_ok.mpr ran') b.runs (closer_held wired model c.closes) b.holds ⟨c.closes, rfl⟩ ⟨atT.1.closes, atT.1.found.trans c.found.symm⟩ (fun u _ made => (atU (lift_ok.mp made)).1)
    c.closes.rest (b.rested ran) (fun u _ made => (rests whole c untokened (lift_ok.mp made)).2) (fun z _ made => (rests (b.whole t ran) atT.1 atT.2 (lift_ok.mp made)).2)
    (fun u _ z _ made then_ => (atU (lift_ok.mp made)).2 z (lift_ok.mp then_))
    (fun d written own => ⟨fun read => cells.2 d (b.writes d written) own (.inl read), fun keyed written' => (cells.1 d written' own).2 keyed (b.writes d written)⟩) fun d written own read => (cells.1 d written own).1 (b.reads d read)
  exact ⟨u, (lift_ok (a := ())).mp one, (lift_ok (a := ())).mp two⟩
end

end K5bClosers

#print axioms K5bClosers.closer_neighbour_meet
#print axioms K5bClosers.neighbour_closer_meet
