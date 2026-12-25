module

public import Crossing
public import Overheard
public import Hearing
import all Hearing
import all Overheard
import all Crossing
public import Waking
public import Mixing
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
import all Crossing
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

/-! # Spike (K5b, sixth pilot): a completion a condition hears, and a unit of a concurrent branch that writes nothing

One theorem for the ten kinds, in both orders, as `closer_kind_meet` is where nothing hears the completion. Beside `Sep` and `Apart'` the pair owes
`Unwoken`: the kind resumes, ends and clears nothing that the writes wake. -/

@[expose] public section

namespace K5bClosers

open Kernel Kernel.Step Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bGeneral K5bOffered K5bExchange K5bUnit K5bPlain K5bWipes
open Kernel.Laws.State hiding ordered HangsOn Fired
open K5bCancels (Gone Departed Stranger Foreign)
open K5bWaking (conditionReads)
open K5bTallied (tally Bare)
open K5bSignalled (Rim Brim)
open Kernel.Feature.Subscriptions (itemCondition? homeScope offer)
open K5bAccuracy (Wired Accurate Sorts)


local instance waitsBlending : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t u m : State} {v w : UnitKey} {x x' : ScopeOccurrenceId} {entry entry' : ScopeOccurrence} {o o' : Occurrence} {header header' : Header} {payload payload' : ScopePayload} {type_ type' : String}
  {writes writes' : List (String × Value)} {flows flows' : List FlowId} {ref : OccurrenceKey}

/-- **Between units with no firing of a condition and no start of a called process queued, every open condition is as its variables stand.** -/
theorem attuned_of (whole : Whole ctx s) (fires : ∀ key write, Signal.fire key (.condition write) ∉ allSignals s) (starts : ∀ request, Signal.begin request ∈ allSignals s → ((ctx.program.element? request.element).bind (·.start?)).isSome = false) : Attuned ctx s :=
  fun item inside trigger condition => (whole.mixed.rests.settled item inside trigger condition).resolve_right (by
    rintro (⟨key, write, _, queued, _⟩ | ⟨_, _, request, queued, _, begins, _⟩)
    · exact fires key write queued
    · rw [starts request queued] at begins; cases begins)

theorem heard_wakes (wired : Wired ctx) (formed : WellFormed ctx.program s) {item : OpenItem} (woken : Hears ctx writes s item) : Wakened (conditionReads ctx) ctx.program s (heardEffect ctx o writes s) item := by
  have named : (writes.map fun write => (⟨o.scope, write.1, .create⟩ : WriteEvent)).map (·.name) = writes.map (·.1) := by simp
  have wakened := K5bWaking.waking_wakes wired formed (writes := writes.map fun write => (⟨o.scope, write.1, .create⟩ : WriteEvent)) (item := item) (by rw [named]; exact woken)
  refine ⟨woken.1, fun id used => (wakened.hangs id used).imp fun takes uses => ⟨_, named, uses⟩, fun name reads scope => ⟨item, woken, reads⟩, ?_⟩
  obtain ⟨name, inside, reads⟩ := K5bWaking.Woken.meets woken.2
  exact .inl ⟨name, o.scope, reads, List.suffix_refl _, inside⟩

/-- **What the offer touches is told, and read for what it wakes.** -/
theorem heard_hearkens (wired : Wired ctx) (formed : WellFormed ctx.program s) : Hearkens (conditionReads ctx) ctx.program v s (heardEffect ctx o writes s) (offerCells ctx (wakes ctx (writes.map (·.1))) True s) where
  told := heard_told wired formed
  named scope name reads := by
    generalize at_ : Cell.binding scope name = c at reads
    cases reads with
    | binding woken condition above held =>
      cases at_
      have lies := K5bWaking.home_lies formed woken.1 above
      exact ⟨_, heard_wakes wired formed woken, .binding lies.1 above lies.2 ⟨_, condition, held⟩⟩
    | home _ home => cases home <;> cases at_
    | _ => cases at_
  seen p key item reads found hit := by
    generalize at_ : Cell.itemsWhere p = c at reads
    cases reads with
    | scan => cases at_; exact heard_wakes wired formed ⟨by rw [formed.distinct.items _ _ found]; exact found, hit⟩
    | home _ home => cases home <;> cases at_
    | _ => cases at_

/-- What a heard completion and a kind owe of each other. -/
structure Blends (ctx : Ctx) (v w : UnitKey) (o : Occurrence) (writes : List (String × Value)) (k : Kind) (s : State) : Prop where
  sep : Sep s (closerOwn o) k.own
  unrelated : Unrelated v w
  apart : Apart' (heardEffect ctx o writes s) (k.effect ctx s)
  unwoken : Unwoken (conditionReads ctx) ctx.program s (heardEffect ctx o writes s) (k.effect ctx s) k.own

theorem blends_cells (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (whole : Whole ctx s) (c : Listened ctx v x entry o s) {k : Kind} (a : k.Known ctx w s) (blends : Blends ctx v w o writes k s) :
    (∀ c, (heardCells ctx v o x writes s).writes c → c ≠ .running → ¬ (k.wide ctx w s).reads c ∧ (¬ c.Scan → ¬ (k.foot ctx w s).writes c)) ∧
      ∀ c, (k.foot ctx w s).writes c → c ≠ .running → ¬ ((heardCells ctx v o x writes s).reads c ∨ c = .token v) :=
  mixing_apart c.pends.closes (a.tells wired) blends.sep blends.unrelated whole.called (free_of asked whole) c.pends.unheld c.untokened blends.apart blends.unwoken (heard_hearkens wired whole.mixed.placed.1)

section
variable [Std.TransCmp ctx.issuerOrder] (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (whole : Whole ctx s) (frame : Frame ctx o header payload type_ writes flows)
include wired asked whole frame

/-- The state after it, and the kind in it. -/
theorem kind_after (c : Listened ctx v x entry o s) {k : Kind} (a : k.Known ctx w s) (blends : Blends ctx v w o writes k s) (ran : tally ctx v x entry s = .ok t) (draftless : t.draft = {}) :
    Whole ctx t ∧ Rested ctx.program t ∧ k.Known ctx w t ∧ k.Holds ctx w s t := by
  have left := heard_left wired frame c.pends.closes c.pends.found c.attuned whole.mixed.rests.sorts ran draftless
  have wholeT := closer_whole wired asked whole c.pends c.untokened left.bound ran
  obtain ⟨_, _, kept⟩ := (heard_held wired frame (c.tuned whole)).located s (c.tuned whole) (fun c _ => .refl c s) t () (lift_ok.mpr ran)
  have cells := (blends_cells wired asked whole c a blends).1
  exact ⟨wholeT, ⟨wholeT.mixed.placed.1, left.compact, left.quiet, left.running⟩, kind_outlasts wired whole c.pends a blends.sep left.adds wholeT.mixed.placed.1 fun reads own => ((kept _).2 fun written => (cells _ written own).1 reads).1⟩

/-- The completion in the state after the kind. -/
theorem heard_stays (c : Listened ctx v x entry o s) {k : Kind} (a : k.Known ctx w s) (blends : Blends ctx v w o writes k s) (ran : k.next.run ctx w s = .ok t) (attuned : Attuned ctx t) : Listened ctx v x entry o t :=
  have ⟨pends, untokened⟩ := closer_outstays (writes := writes) wired asked whole c.pends c.untokened a blends.sep (fun c' written own read => (blends_cells wired asked whole c a blends).2 c' written own (read.imp .inl id)) ran
  ⟨pends, untokened, attuned⟩

omit asked frame in
theorem Listened.moved (c : Listened ctx v x entry o s) (at_ : Listened ctx v x entry o t) (wholeT : Whole ctx t) : Tuned ctx v x entry o s t :=
  ⟨⟨at_.pends.closes, at_.pends.found.trans c.pends.found.symm⟩, at_.pends.found, at_.attuned, wholeT.mixed.rests.sorts⟩

/-- The completion after the kind drops no firing either, and leaves a state at rest. -/
theorem heard_rests (c : Listened ctx v x entry o s) {k : Kind} (a : k.Known ctx w s) (blends : Blends ctx v w o writes k s) (draftless : ∀ r, tally ctx v x entry s = .ok r → r.draft = {}) (ran : k.next.run ctx w s = .ok u) (attuned : Attuned ctx u) {y : State}
    (then_ : tally ctx v x entry u = .ok y) : Rested ctx.program y := by
  have wholeU := whole.next wired asked a ran
  have at_ := heard_stays wired asked whole frame c a blends ran attuned
  have draft := draftless_there (heard_held wired frame (c.tuned whole)) (.inl (.inl (.brim (.rim .running)))) (Listened.moved wired whole c at_ wholeU) (fun cell read => by
    by_cases own : cell = .running
    · subst own; exact (a.rested wired asked whole ran).running.trans c.pends.closes.rest.running.symm
    · exact a.still wired ran fun written => (blends_cells wired asked whole c a blends).2 cell written own (.inl read)) draftless then_
  have left := heard_left wired frame at_.pends.closes at_.pends.found at_.attuned wholeU.mixed.rests.sorts then_ draft
  exact ⟨(closer_whole wired asked wholeU at_.pends at_.untokened left.bound then_).mixed.placed.1, left.compact, left.quiet, left.running⟩

/-- **The heard completion, then the kind.** -/
theorem heard_kind_meet (c : Listened ctx v x entry o s) {k : Kind} (a : k.Known ctx w s) (blends : Blends ctx v w o writes k s) (draftless : ∀ r, tally ctx v x entry s = .ok r → r.draft = {})
    (attuned : ∀ r, k.next.run ctx w s = .ok r → Attuned ctx r) {y : State} (ran : tally ctx v x entry s = .ok t) (ran' : k.next.run ctx w t = .ok y) :
    ∃ u, k.next.run ctx w s = .ok u ∧ tally ctx v x entry u = .ok y := by
  have cells := blends_cells wired asked whole c a blends
  have ⟨wholeT, restT, knownT, holdsT⟩ := kind_after wired asked whole frame c a blends ran (draftless t ran)
  obtain ⟨u, one, two⟩ := units_meet (a := ()) (b := ()) (lift_ok.mpr ran) (lift_ok.mpr ran') (heard_held wired frame (c.tuned whole)) (a.runs wired) (c.tuned whole) a.holds holdsT
    (fun u _ made => Listened.moved wired whole c (heard_stays wired asked whole frame c a blends (lift_ok.mp made) (attuned u (lift_ok.mp made))) (whole.next wired asked a (lift_ok.mp made)))
    c.pends.closes.rest restT (fun u _ made => a.rested wired asked whole (lift_ok.mp made)) (fun z _ made => knownT.rested wired asked wholeT (lift_ok.mp made))
    (fun u _ z _ made then_ => heard_rests wired asked whole frame c a blends draftless (lift_ok.mp made) (attuned u (lift_ok.mp made)) (lift_ok.mp then_))
    (fun c written own => ⟨fun read => (cells.1 c written own).1 (.inl read), (cells.1 c written own).2⟩) fun c written own read => cells.2 c written own (.inl read)
  exact ⟨u, (lift_ok (a := ())).mp one, (lift_ok (a := ())).mp two⟩

/-- **The kind, then the heard completion.** -/
theorem kind_heard_meet (c : Listened ctx v x entry o s) {k : Kind} (a : k.Known ctx w s) (blends : Blends ctx v w o writes k s) (draftless : ∀ r, tally ctx v x entry s = .ok r → r.draft = {})
    (ran : k.next.run ctx w s = .ok t) (attuned : Attuned ctx t) {y : State} (ran' : tally ctx v x entry t = .ok y) :
    ∃ u, tally ctx v x entry s = .ok u ∧ k.next.run ctx w u = .ok y := by
  have cells := blends_cells wired asked whole c a blends
  have after := fun u (made : tally ctx v x entry s = .ok u) => kind_after wired asked whole frame c a blends made (draftless u made)
  obtain ⟨u, one, two⟩ := units_meet (a := ()) (b := ()) (lift_ok.mpr ran) (lift_ok.mpr ran') (a.runs wired) (heard_held wired frame (c.tuned whole)) a.holds (c.tuned whole)
    (Listened.moved wired whole c (heard_stays wired asked whole frame c a blends ran attuned) (whole.next wired asked a ran)) (fun u _ made => (after u (lift_ok.mp made)).2.2.2)
    c.pends.closes.rest (a.rested wired asked whole ran) (fun u _ made => (after u (lift_ok.mp made)).2.1) (fun z _ made => heard_rests wired asked whole frame c a blends draftless ran attuned (lift_ok.mp made))
    (fun u _ z _ made then_ => (after u (lift_ok.mp made)).2.2.1.rested wired asked (after u (lift_ok.mp made)).1 (lift_ok.mp then_))
    (fun c written own => ⟨fun read => cells.2 c written own (.inl read), fun keyed written' => (cells.1 c written' own).2 keyed written⟩) fun c written own read => (cells.1 c written own).1 (.inl read)
  exact ⟨u, (lift_ok (a := ())).mp one, (lift_ok (a := ())).mp two⟩
end

end K5bClosers

#print axioms K5bClosers.heard_kind_meet
#print axioms K5bClosers.kind_heard_meet
