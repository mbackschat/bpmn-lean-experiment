module

public import Paths
public import Closes
public import Meeting
import all Meeting
import all Paths
import all Closes
import all Tended
import all Queued
import all Lanes
import all Allots
import all Passages
import all Throughs
import all Crossing
import all Exits
import all Closers
import all Born
import all Lines
import all Kinds
import all Batch
import all Survive
import all Inner
import all Solo
import all Signalled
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
import all Accounts
import all Fork
import all Alone
import all Twins
import all Ties
import all Exchange
import all Growing
import all Due
import all Heirs
import all Tells
import all Bared
import all Arrived
import all Begun
import all Strands
import all Kernel.State.ParkedOrder
import all Kernel.Laws.State
import all Kernel.Step.Order
import all Kernel.Step.Offer

/-!
# How far the lineage's square reaches

`agrees_of_square` over the states of a path. Two idle checks are proved (`idles_square`). What is missing is named by `Remains`: the other pairs, and that
each unit leaves such a state again, which `Walks.keeps` proves for a token, a queued begin and a Sub-Process entered, and nothing yet proves for an
idle check's completion.
-/

public section

namespace K5bLanes

open Kernel Kernel.Step Kernel.Laws.Step Kernel.Proofs.Concurrency Kernel.Proofs.Concurrency.Equal
open Kernel.Laws.State hiding ordered HangsOn Fired
open Kernel.Proofs.Concurrency.Metered Kernel.Proofs.Concurrency.Schedules
open Kernel.Proofs.Concurrency.Paired (Item Lineage)
open K5bGeneral K5bDue K5bExchange K5bTies
open K5bAccuracy (Wired)

local instance waitsTying : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {R : ElementId → Prop}

/-- A state the closure reaches from `b`. -/
def Reaches' (ctx : Ctx) (b c : Config) : Prop := ∃ trace, K5bExchange.Runs (closure Registry.hooks ctx) b trace c

theorem Reaches'.step {b c c' : Config} {a : Action} (reached : Reaches' ctx b c) (offered : (closure Registry.hooks ctx).offered c a) (ran : (closure Registry.hooks ctx).run a c = some c') : Reaches' ctx b c' :=
  let ⟨_, runs⟩ := reached
  ⟨_, runs.append (.cons offered ran .nil)⟩

/-- A state of a path, with a lineage. -/
def Good (ctx : Ctx) (R : ElementId → Prop) (b c : Config) : Prop := Reaches' ctx b c ∧ (c.over = true ∨ c.round = [] ∧ Flat ctx R c.state ∧ ∃ g, Lined ctx.program R c.state g)

/-- **What the square of the whole closure still asks**, both of the states the closure reaches from `b`. -/
structure Remains (ctx : Ctx) (R : ElementId → Prop) (b : Config) : Prop where
  /-- Two due units of which one is no idle check. -/
  pairs : ∀ {c : Config} {e e' : Enabled} {g}, Reaches' ctx b c → Flat ctx R c.state → Lined ctx.program R c.state g → c.over = false → c.state.status = .running → c.round = [] → Due c.state e → Due c.state e' → e ≠ e' →
    (∀ x y, ¬ (e = .idle x ∧ e' = .idle y)) → SquareAt (closure Registry.hooks ctx) Eq c (.unit e) (.unit e')
  /-- Each due unit leaves a state of a path, with a lineage. -/
  steps : ∀ {c : Config} {t : State} {e : Enabled} {g}, Reaches' ctx b c → Flat ctx R c.state → Lined ctx.program R c.state g → Due c.state e → ranUnit Registry.hooks ctx e c.state = some t → Flat ctx R t ∧ ∃ g', Lined ctx.program R t g'

theorem Flat.joinless {s : State} (flat : Flat ctx R s) : readyJoins Registry.hooks ctx s = .ok [] := by
  have index : s.slots.parkedIndex = ∅ := by
    rw [← parkedIndexOf_restores flat.rest.formed.parkedIndexed, flat.unparked]; rfl
  have none_ : offerKeys ctx s = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun slot member => ?_
    have := mem_offerKeys.mp member
    have nothing : joinSlots s = [] := by unfold joinSlots; rw [index]; simp [ParkedIndex.buckets, keepRuns]
    rw [nothing] at this; cases this
  unfold readyJoins
  rw [none_]; rfl

/-- **Every schedule of such a closure ends as one does**, but for what `Remains` names. -/
theorem agrees_but_for {program : Program} (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (modelled : Modelled ctx R) (same : ctx.program = program) {clocked start first : State} (remains : Remains ctx R (at_ (Metered.initial ctx start)))
    (flat : Flat ctx R { start with reporting := [] }) {g : Lineage ctx.program} (lined : Lined ctx.program R { start with reporting := [] } g) {trace : List Action} {settled : State × RunLog}
    (run : MRuns Registry.hooks (due ctx) (Metered.initial ctx start) trace (.ok settled)) (closed : closing program clocked (.ok settled) = .ok first) : Agreement.Agrees Registry.hooks program ctx clocked start first (due ctx) := by
  refine agrees_of_square (good := Good ctx R (at_ (Metered.initial ctx start))) (same ▸ asked.ordered) (square_of_units fun {c e e'} good over running round due due' other => ?_) (fun {c a c'} good offered ran => ?_) ⟨⟨_, .nil⟩, .inr ⟨rfl, flat, _, lined⟩⟩ run closed
  · obtain ⟨reached, good⟩ := good
    rcases good with no | ⟨_, flat, _, lined⟩
    · rw [over] at no; cases no
    · by_cases idles : ∃ x y, e = .idle x ∧ e' = .idle y
      · obtain ⟨x, y, rfl, rfl⟩ := idles
        exact idles_square wired asked modelled flat lined running due due' fun same => other (same ▸ rfl)
      · exact remains.pairs reached flat lined over running round due due' other fun x y both => idles ⟨x, y, both⟩
  · refine ⟨good.1.step offered ran, ?_⟩
    obtain ⟨reached, good⟩ := good
    obtain ⟨over, _, offers⟩ := offered
    rcases good with no | ⟨round, flat, _, lined⟩
    · rw [over] at no; cases no
    cases a with
    | unit e =>
      obtain ⟨t, made, rfl⟩ := K5bTwins.unit_run.mp ran
      exact .inr ⟨rfl, remains.steps reached flat lined offers.2 made⟩
    | join slot =>
      obtain ⟨later, one | ⟨_, _, ready⟩⟩ := offers
      · rw [round] at one; cases one
      · rw [flat.joinless] at ready; cases ready
    | finish =>
      simp only [closure, flat.joinless, Option.map_eq_some_iff] at ran
      obtain ⟨_, _, rfl⟩ := ran
      exact .inl rfl

#print axioms agrees_but_for

end K5bLanes
