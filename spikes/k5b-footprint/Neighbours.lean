module

public import Blending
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

/-! # Spike (K5b, sixth pilot): what any unit that writes nothing owes to be exchanged

`Neighbour` is what `kinds_meet` and `heard_kind_meet` read of a `Kind`, with no kind named: its cells, told; what it adds; and that it lasts beside any
unit apart from it. `neighbours_meet` exchanges two of them and `heard_neighbour_meet` one with a completion conditions hear, so a new sort of unit
is exchanged with every other by one proof of `Neighbour`. -/

@[expose] public section

namespace K5bClosers

open Kernel Kernel.Step Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bGeneral K5bOffered K5bExchange K5bUnit K5bPlain K5bWipes
open Kernel.Laws.State hiding ordered HangsOn Fired
open K5bWaking (conditionReads)
open K5bTallied (tally Bare)
open K5bSignalled (Rim Brim)
open K5bAccuracy (Wired Accurate Sorts)

local instance waitsNeighbours : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t u : State} {v w : UnitKey} {x : ScopeOccurrenceId} {entry : ScopeOccurrence} {o : Occurrence} {header : Header} {payload : ScopePayload} {type_ : String}
  {writes : List (String × Value)} {flows : List FlowId} {q p : Own} {e e' : Effect} {F W G V : Foot} {run ran_ : State → Outcome} {Holds Holds' : State → Prop}

/-- **A unit that writes nothing, as any unit beside it sees it.** `F` is what it touches, `W` that and what it asks of the state it starts from. -/
structure Neighbour (ctx : Ctx) (w : UnitKey) (q : Own) (e : Effect) (F W : Foot) (run : State → Outcome) (Holds : State → Prop) (s : State) : Prop where
  tells : Tells (conditionReads ctx) ctx.program w q e W s
  reads : ∀ c, F.reads c → W.reads c
  writes : ∀ c, F.writes c → W.writes c
  runs : Runs Holds (lift run) F s
  holds : Holds s
  seat : ∀ id, q.acts = some id → id.scope = q.home
  adds : ∀ t, run s = .ok t → Adds q s t
  whole : ∀ t, run s = .ok t → Whole ctx t
  /-- It lasts beside any unit apart from it, and runs to a state at rest there. -/
  lasts : ∀ (p : Own) t, Sep s p q → (∀ item : OpenItem, s.openItems[item.id]? = some item → p.acts = some item.id.occurrence → item.attachedTo = none) → Adds p s t → Whole ctx t →
    (∀ c, W.reads c → c ≠ .running → c.Agree s t) → Holds t ∧ ∀ y, run t = .ok y → Rested ctx.program y

theorem Neighbour.rested (b : Neighbour ctx w q e F W run Holds s) (ran : run s = .ok t) : Rested ctx.program t :=
  ⟨(b.whole t ran).mixed.placed.1, (b.adds t ran).compact, (b.adds t ran).quiet, (b.adds t ran).running⟩

theorem Neighbour.still (b : Neighbour ctx w q e F W run Holds s) (ran : run s = .ok t) {c : Cell} (unwritten : ¬ F.writes c) : c.Agree s t :=
  have ⟨_, _, agree⟩ := b.runs.located s b.holds (fun c _ => .refl c s) t () (lift_ok.mpr ran)
  ((agree c).2 unwritten).1

/-- **The ten kinds are such units.** -/
theorem known_neighbour (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (whole : Whole ctx s) {k : Kind} (a : k.Known ctx w s) :
    Neighbour ctx w k.own (k.effect ctx s) (k.foot ctx w s) (k.wide ctx w s) (k.next.run ctx w) (k.Holds ctx w s) s where
  tells := a.tells wired
  reads _ read := .inl read
  writes _ written := written
  runs := a.runs wired
  holds := a.holds
  seat := a.seat
  adds _ ran := a.adds wired ran
  whole _ ran := whole.next wired asked a ran
  lasts _ _ sep waits adds whole' same :=
    have ⟨known, holds⟩ := kind_lasts wired whole.bound a sep waits adds whole'.mixed.placed.1 fun {c} reads own => same c reads own
    ⟨holds, fun _ ran => known.rested wired asked whole' ran⟩

/-- **Two units that write nothing exchange.** -/
theorem neighbours_meet (whole : Whole ctx s) (rest : Rested ctx.program s) (a : Neighbour ctx v p e F W run Holds s) (b : Neighbour ctx w q e' G V ran_ Holds' s) (sep : Sep s p q) (unrelated : Unrelated v w) {y : State}
    (ran : run s = .ok t) (ran' : ran_ t = .ok y) : ∃ u, ran_ s = .ok u ∧ run u = .ok y := by
  obtain ⟨cells, cells'⟩ := tells_apart rest.formed (Kind.idle_of rest) whole.called a.tells b.tells sep unrelated a.seat b.seat
  have atT := b.lasts p t sep a.tells.waits (a.adds t ran) (a.whole t ran) fun c read own => a.still ran fun written => (cells c (a.writes c written) own).1 read
  have atU := fun u (made : ran_ s = .ok u) => a.lasts q u sep.symm b.tells.waits (b.adds u made) (b.whole u made) fun c read own => b.still made fun written => cells' c (b.writes c written) own read
  obtain ⟨u, one, two⟩ := units_meet (a := ()) (b := ()) (lift_ok.mpr ran) (lift_ok.mpr ran') a.runs b.runs a.holds b.holds atT.1 (fun u _ made => (atU u (lift_ok.mp made)).1)
    rest (a.rested ran) (fun u _ made => b.rested (lift_ok.mp made)) (fun z _ made => atT.2 z (lift_ok.mp made)) (fun u _ z _ made then_ => (atU u (lift_ok.mp made)).2 z (lift_ok.mp then_))
    (fun c written own => ⟨fun read => (cells c (a.writes c written) own).1 (b.reads c read), fun keyed written' => (cells c (a.writes c written) own).2 keyed (b.writes c written')⟩)
    fun c written own read => cells' c (b.writes c written) own (a.reads c read)
  exact ⟨u, (lift_ok (a := ())).mp one, (lift_ok (a := ())).mp two⟩

/-! ## Beside a completion that conditions hear -/

/-- What a heard completion and such a unit owe of each other. -/
structure Blended (ctx : Ctx) (v w : UnitKey) (o : Occurrence) (writes : List (String × Value)) (q : Own) (e' : Effect) (s : State) : Prop where
  sep : Sep s (closerOwn o) q
  unrelated : Unrelated v w
  apart : Apart' (heardEffect ctx o writes s) e'
  unwoken : Unwoken (conditionReads ctx) ctx.program s (heardEffect ctx o writes s) e' q

theorem blended_cells (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (whole : Whole ctx s) (c : Listened ctx v x entry o s) (b : Neighbour ctx w q e' G V run Holds s) (blends : Blended ctx v w o writes q e' s) :
    (∀ c, (heardCells ctx v o x writes s).writes c → c ≠ .running → ¬ V.reads c ∧ (¬ c.Scan → ¬ V.writes c)) ∧ ∀ c, V.writes c → c ≠ .running → ¬ ((heardCells ctx v o x writes s).reads c ∨ c = .token v) :=
  mixing_apart c.pends.closes b.tells blends.sep blends.unrelated whole.called (free_of asked whole) c.pends.unheld c.untokened blends.apart blends.unwoken (heard_hearkens wired whole.mixed.placed.1)

section
variable [Std.TransCmp ctx.issuerOrder] (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (whole : Whole ctx s) (frame : Frame ctx o header payload type_ writes flows)
include wired asked whole frame

/-- The state after the completion, and the other unit in it. -/
theorem neighbour_after (c : Listened ctx v x entry o s) (b : Neighbour ctx w q e' G V run Holds s) (blends : Blended ctx v w o writes q e' s) (ran : tally ctx v x entry s = .ok t) (draftless : t.draft = {}) :
    Rested ctx.program t ∧ Holds t ∧ ∀ y, run t = .ok y → Rested ctx.program y := by
  have left := heard_left wired frame c.pends.closes c.pends.found c.attuned whole.mixed.rests.sorts ran draftless
  have wholeT := closer_whole wired asked whole c.pends c.untokened left.bound ran
  obtain ⟨_, _, kept⟩ := (heard_held wired frame (c.tuned whole)).located s (c.tuned whole) (fun c _ => .refl c s) t () (lift_ok.mpr ran)
  have cells := (blended_cells wired asked whole c b blends).1
  exact ⟨⟨wholeT.mixed.placed.1, left.compact, left.quiet, left.running⟩, b.lasts (closerOwn o) t blends.sep (fun item stands acts => absurd (Option.some.inj acts).symm (c.pends.closes.waits _ item stands).1) left.adds wholeT
    fun d reads own => ((kept d).2 fun written => (cells d written own).1 reads).1⟩

/-- The completion in the state after the other unit. -/
theorem heard_lasts (c : Listened ctx v x entry o s) (b : Neighbour ctx w q e' G V run Holds s) (blends : Blended ctx v w o writes q e' s) (ran : run s = .ok t) (attuned : Attuned ctx t) : Listened ctx v x entry o t :=
  have cells := (blended_cells wired asked whole c b blends).2
  have ⟨pends, untokened⟩ := closer_lasts (writes := writes) asked whole c.pends c.untokened blends.sep (b.adds t ran) (b.rested ran) fun {d} reads own => b.still ran fun written => cells d (b.writes d written) own (reads.imp .inl id)
  ⟨pends, untokened, attuned⟩

theorem heard_resting (c : Listened ctx v x entry o s) (b : Neighbour ctx w q e' G V run Holds s) (blends : Blended ctx v w o writes q e' s) (draftless : ∀ r, tally ctx v x entry s = .ok r → r.draft = {}) (ran : run s = .ok u) (attuned : Attuned ctx u) {y : State}
    (then_ : tally ctx v x entry u = .ok y) : Rested ctx.program y := by
  have wholeU := b.whole u ran
  have at_ := heard_lasts wired asked whole frame c b blends ran attuned
  have draft := draftless_there (heard_held wired frame (c.tuned whole)) (.inl (.inl (.brim (.rim .running)))) (Listened.moved wired whole c at_ wholeU) (fun cell read => by
    by_cases own : cell = .running
    · subst own; exact (b.rested ran).running.trans c.pends.closes.rest.running.symm
    · exact b.still ran fun written => (blended_cells wired asked whole c b blends).2 cell (b.writes cell written) own (.inl read)) draftless then_
  have left := heard_left wired frame at_.pends.closes at_.pends.found at_.attuned wholeU.mixed.rests.sorts then_ draft
  exact ⟨(closer_whole wired asked wholeU at_.pends at_.untokened left.bound then_).mixed.placed.1, left.compact, left.quiet, left.running⟩

/-- **The heard completion, then the other unit.** -/
theorem heard_neighbour_meet (c : Listened ctx v x entry o s) (b : Neighbour ctx w q e' G V run Holds s) (blends : Blended ctx v w o writes q e' s) (draftless : ∀ r, tally ctx v x entry s = .ok r → r.draft = {})
    (attuned : ∀ r, run s = .ok r → Attuned ctx r) {y : State} (ran : tally ctx v x entry s = .ok t) (ran' : run t = .ok y) : ∃ u, run s = .ok u ∧ tally ctx v x entry u = .ok y := by
  have cells := blended_cells wired asked whole c b blends
  have ⟨restT, holdsT, restsT⟩ := neighbour_after wired asked whole frame c b blends ran (draftless t ran)
  obtain ⟨u, one, two⟩ := units_meet (a := ()) (b := ()) (lift_ok.mpr ran) (lift_ok.mpr ran') (heard_held wired frame (c.tuned whole)) b.runs (c.tuned whole) b.holds holdsT
    (fun u _ made => Listened.moved wired whole c (heard_lasts wired asked whole frame c b blends (lift_ok.mp made) (attuned u (lift_ok.mp made))) (b.whole u (lift_ok.mp made)))
    c.pends.closes.rest restT (fun u _ made => b.rested (lift_ok.mp made)) (fun z _ made => restsT z (lift_ok.mp made))
    (fun u _ z _ made then_ => heard_resting wired asked whole frame c b blends draftless (lift_ok.mp made) (attuned u (lift_ok.mp made)) (lift_ok.mp then_))
    (fun d written own => ⟨fun read => (cells.1 d written own).1 (b.reads d read), fun keyed written' => (cells.1 d written own).2 keyed (b.writes d written')⟩) fun d written own read => cells.2 d (b.writes d written) own (.inl read)
  exact ⟨u, (lift_ok (a := ())).mp one, (lift_ok (a := ())).mp two⟩

/-- **The other unit, then the heard completion.** -/
theorem neighbour_heard_meet (c : Listened ctx v x entry o s) (b : Neighbour ctx w q e' G V run Holds s) (blends : Blended ctx v w o writes q e' s) (draftless : ∀ r, tally ctx v x entry s = .ok r → r.draft = {})
    (ran : run s = .ok t) (attuned : Attuned ctx t) {y : State} (ran' : tally ctx v x entry t = .ok y) : ∃ u, tally ctx v x entry s = .ok u ∧ run u = .ok y := by
  have cells := blended_cells wired asked whole c b blends
  have after := fun u (made : tally ctx v x entry s = .ok u) => neighbour_after wired asked whole frame c b blends made (draftless u made)
  obtain ⟨u, one, two⟩ := units_meet (a := ()) (b := ()) (lift_ok.mpr ran) (lift_ok.mpr ran') b.runs (heard_held wired frame (c.tuned whole)) b.holds (c.tuned whole)
    (Listened.moved wired whole c (heard_lasts wired asked whole frame c b blends ran attuned) (b.whole t ran)) (fun u _ made => (after u (lift_ok.mp made)).2.1)
    c.pends.closes.rest (b.rested ran) (fun u _ made => (after u (lift_ok.mp made)).1) (fun z _ made => heard_resting wired asked whole frame c b blends draftless ran attuned (lift_ok.mp made))
    (fun u _ z _ made then_ => (after u (lift_ok.mp made)).2.2 z (lift_ok.mp then_))
    (fun d written own => ⟨fun read => cells.2 d (b.writes d written) own (.inl read), fun keyed written' => (cells.1 d written' own).2 keyed (b.writes d written)⟩) fun d written own read => (cells.1 d written own).1 (b.reads d read)
  exact ⟨u, (lift_ok (a := ())).mp one, (lift_ok (a := ())).mp two⟩
end

end K5bClosers

#print axioms K5bClosers.known_neighbour
#print axioms K5bClosers.neighbours_meet
#print axioms K5bClosers.heard_neighbour_meet
#print axioms K5bClosers.neighbour_heard_meet
