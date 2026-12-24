module

public import Survive
public import Bound
import all Survive
import all Needs
import all Bound
import all Kinds
import all Tells
import all Grid
import all Exchange
import all Mixed
import all Signalled
import all Kernel.Laws.Step

/-! # Spike (K5b, second trial): the exchange of any two units, and of any two batches

`kinds_meet` exchanges two pending units of any two kinds from what each is and that they lie apart. `Pending` says of two whole stretches that
every unit still to run is known and every two lie apart; each unit that runs keeps it, so `batches_meet` asks for it at the first state alone. -/

@[expose] public section

namespace K5bGeneral

open Kernel Kernel.Step Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bOffered K5bUnit K5bSignalled
open Kernel.Laws.State hiding ordered HangsOn Fired
open K5bAccuracy (Wired)
open K5bMixed (Mixed)
open K5bFired (act_mixed)

local instance : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t u : State} {v w : UnitKey}

/-- What holds of the whole state, whatever is pending. -/
structure Whole (ctx : Ctx) (s : State) : Prop where
  mixed : Mixed ctx s
  calls : Proofs.Former.CallsFormed ctx.program s
  references : Laws.IL.ReferencesPlaced ctx.program
  /-- A process's authored identifiers name one element each. -/
  apart : Proofs.Former.PublicIdsApart ctx.program
  bound : VarsBound s

theorem Whole.called (whole : Whole ctx s) : CalledOnce s := calledOnce_of whole.mixed.placed.1 whole.calls (whole.mixed.placed.2 whole.references).placed whole.apart

theorem unreported_calls (formed : Proofs.Former.Formed ctx.program s) : Proofs.Former.CallsFormed ctx.program { s with reporting := [] } :=
  ((Proofs.Former.formed_phases Proofs.Step.phases).toClosurePhases.unreport _ _ formed).2

/-- One unit keeps the lane of called instances. -/
theorem Kind.Known.calls (mixed : Mixed ctx s) (calls : Proofs.Former.CallsFormed ctx.program s) {k : Kind} (known : k.Known ctx v s) (ran : k.next.run ctx v s = .ok t) : Proofs.Former.CallsFormed ctx.program t := by
  have queued := known.site.queued
  cases work : k.next with
  | signal next =>
    rw [work] at queued ran
    obtain ⟨raw, step, rfl⟩ := act_steps queued ran
    exact unreported_calls (calls_mixed ⟨mixed.placed.1, calls⟩ mixed.between (.fired step))
  | token flow scope source =>
    rw [work] at queued ran
    unfold Work.run tokenUnit at ran
    dsimp only at ran
    cases moved : moveToken Registry.hooks ctx v (.flow flow scope source) (s.takeToken v) with
    | error e => rw [moved] at ran; cases ran
    | ok a => rw [moved] at ran; cases ran; exact unreported_calls (calls_mixed ⟨mixed.placed.1, calls⟩ mixed.between (.token queued moved))

theorem Whole.next (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (whole : Whole ctx s) {k : Kind} (known : k.Known ctx v s) (ran : k.next.run ctx v s = .ok t) : Whole ctx t :=
  have adds := known.adds wired ran
  ⟨known.mixed wired asked whole.mixed ran, known.calls whole.mixed whole.calls ran, whole.references, whole.apart, adds.bound whole.bound⟩

theorem Kind.Known.rested (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (whole : Whole ctx s) {k : Kind} (known : k.Known ctx v s) (ran : k.next.run ctx v s = .ok t) : Rested ctx.program t :=
  have adds := known.adds wired ran
  ⟨(whole.next wired asked known ran).mixed.placed.1, adds.compact, adds.quiet, adds.running⟩

/-- **Two pending units exchange**, whatever kind each is: the reference ran `v` and then `w`; `w` runs first too, `v` after it, and both orders end
in one state. -/
theorem kinds_meet (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (whole : Whole ctx s) {k j : Kind} (a : k.Known ctx v s) (b : j.Known ctx w s) (sep : Sep s k.own j.own) (unrelated : Unrelated v w) {y : State}
    (ran : k.next.run ctx v s = .ok t) (ran' : j.next.run ctx w t = .ok y) : ∃ u, j.next.run ctx w s = .ok u ∧ k.next.run ctx v u = .ok y := by
  have rest := a.site.rest
  obtain ⟨cells, cells'⟩ := tells_apart rest.formed (Kind.idle_of rest) whole.called (a.tells wired) (b.tells wired) sep unrelated a.seat b.seat
  have atT := b.survives wired asked whole.mixed whole.called whole.bound a sep.symm (K5bGeneral.Unrelated.symm unrelated) ran
  have atU : ∀ u c, lift (j.next.run ctx w) s = .ok (u, c) → k.Known ctx v u ∧ k.Holds ctx v s u := fun u _ made => a.survives wired asked whole.mixed whole.called whole.bound b sep unrelated (lift_ok.mp made)
  have wholeT := whole.next wired asked a ran
  obtain ⟨u, one, two⟩ := units_meet (a := ()) (b := ()) (lift_ok.mpr ran) (lift_ok.mpr ran') (a.runs wired) (b.runs wired) a.holds b.holds atT.2 (fun u c made => (atU u c made).2)
    rest (a.rested wired asked whole ran) (fun u c made => (atU u c made).1.site.rest) (fun z _ made => atT.1.rested wired asked wholeT (lift_ok.mp made))
    (fun u c z _ made then_ => (atU u c made).1.rested wired asked (whole.next wired asked b (lift_ok.mp made)) (lift_ok.mp then_))
    (fun c written own => ⟨fun read => (cells c written own).1 (.inl read), (cells c written own).2⟩) fun c written own read => cells' c written own (.inl read)
  exact ⟨u, (lift_ok (a := ())).mp one, (lift_ok (a := ())).mp two⟩

/-! ## Whole batches -/

/-- A pending signal with the kind it is of. -/
abbrev Job := UnitKey × Kind

def Job.act (job : Job) : UnitKey × Work := (job.1, job.2.next)

/-- Pending units run by their keys, signals and tokens alike. -/
def works (ctx : Ctx) : K5bExchange.Sys State (UnitKey × Work) := ⟨fun s a => a.2.Queued a.1 s, fun a s => (a.2.run ctx a.1 s).toOption⟩

theorem work_iff {a : UnitKey × Work} : (works ctx).run a s = some t ↔ a.2.run ctx a.1 s = .ok t := by
  unfold works
  dsimp only
  cases a.2.run ctx a.1 s <;> simp [Except.toOption]

/-- Two pending units that lie apart. -/
structure Apart (s : State) (a b : Job) : Prop where
  sep : Sep s a.2.own b.2.own
  unrelated : Unrelated a.1 b.1

theorem Apart.symm {a b : Job} (apart : Apart s a b) : Apart s b a := ⟨apart.sep.symm, K5bGeneral.Unrelated.symm apart.unrelated⟩

/-- **What is known of all that is pending**: every unit where it waits, and every two apart. -/
structure Pending (ctx : Ctx) (jobs : List Job) (s : State) : Prop where
  whole : Whole ctx s
  known : ∀ job ∈ jobs, job.2.Known ctx job.1 s
  apart : jobs.Pairwise (Apart s)

theorem region_kept {k j : Kind} (wired : Wired ctx) (a : k.Known ctx v s) (known : j.Known ctx w s) (sep : Sep s k.own j.own) (formed' : WellFormed ctx.program t) (ran : j.next.run ctx w s = .ok t)
    (record : ∀ id, k.own.acts = some id → ∃ o, s.occurrenceMap[id]? = some o) {x : ScopeOccurrenceId} (inside : k.own.region t x) : k.own.region s x := by
  obtain ⟨id, acts, inside⟩ := inside
  exact ⟨id, acts, (known.adds wired ran).region_old a.site.rest.formed formed' (record id acts) (sep.acts id acts) inside⟩

theorem Kind.Known.record {k : Kind} (known : k.Known ctx v s) : ∀ id, k.own.acts = some id → ∃ o, s.occurrenceMap[id]? = some o := by
  cases k with
  | fire => rintro _ ⟨⟩; exact known.2.seized.record
  | cancel => rintro _ ⟨⟩; exact ⟨_, (CancelKnown.ending known).cancelable.record⟩
  | bare => rintro _ ⟨⟩; exact ⟨_, (BareKnown.baring known).bareable.record⟩
  | pass => rintro _ ⟨⟩; exact ⟨_, (PassKnown.start known).record⟩
  | begin => rintro _ ⟨⟩
  | job => rintro _ ⟨⟩
  | enter => rintro _ ⟨⟩
  | guard => rintro _ ⟨⟩
  | nest => rintro _ ⟨⟩
  | dial => rintro _ ⟨⟩

/-- **A unit that runs keeps it for the rest**, whichever of them it is. -/
theorem Pending.next (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) {before after : List Job} {job : Job} (pending : Pending ctx (before ++ job :: after) s) (ran : job.2.next.run ctx job.1 s = .ok t) :
    Pending ctx (before ++ after) t := by
  have mine := pending.known job (by simp)
  have others : ∀ b ∈ before ++ after, Apart s b job := fun b inside => by
    obtain ⟨_, rest, across⟩ := List.pairwise_append.mp pending.apart
    rcases List.mem_append.mp inside with one | two
    · exact across b one job (.head _)
    · exact ((List.pairwise_cons.mp rest).1 b two).symm
  have listed : ∀ b ∈ before ++ after, b.2.Known ctx b.1 s := fun b inside => pending.known b (by
    rcases List.mem_append.mp inside with one | two
    · exact List.mem_append_left _ one
    · exact List.mem_append_right _ (.tail _ two))
  have whole := pending.whole.next wired asked mine ran
  have shrinks : ∀ b ∈ before ++ after, ∀ {x}, b.2.own.region t x → b.2.own.region s x := fun b inside {x} there =>
    region_kept wired (listed b inside) mine (others b inside).sep whole.mixed.placed.1 ran (listed b inside).record there
  refine ⟨whole, fun b inside => ((listed b inside).survives wired asked pending.whole.mixed pending.whole.called pending.whole.bound mine (others b inside).sep (others b inside).unrelated ran).1, ?_⟩
  have pairs : (before ++ after).Pairwise (Apart s) := pending.apart.sublist (List.Sublist.append_left (List.sublist_cons_self _ _) _)
  refine List.Pairwise.imp_of_mem (fun {a b} inA inB apart => ⟨⟨apart.sep.acts, fun x there => ?_, fun y there => ?_⟩, apart.unrelated⟩) pairs
  · have := apart.sep.clear x (shrinks a inA there); exact ⟨this.1, fun y other => this.2 y (shrinks b inB other)⟩
  · have := apart.sep.clear' y (shrinks b inB there); exact ⟨this.1, fun x other => this.2 x (shrinks a inA other)⟩

/-- What the grid knows of two stretches. -/
def Across (ctx : Ctx) (xs ys : List (UnitKey × Work)) (s : State) : Prop := ∃ one two : List Job, xs = one.map Job.act ∧ ys = two.map Job.act ∧ Pending ctx (one ++ two) s

/-- **Two batches exchange**, of any kinds and any length, known at the first state alone. -/
theorem batches_meet (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) {one two : List Job} (pending : Pending ctx (one ++ two) s) {m : State}
    (first : K5bExchange.Path (works ctx) s (one.map Job.act) t) (second : K5bExchange.Path (works ctx) t (two.map Job.act) m) :
    ∃ n, K5bExchange.Path (works ctx) s (two.map Job.act) n ∧ K5bExchange.Path (works ctx) n (one.map Job.act) m := by
  refine K5bExchange.grid (At := Across ctx) (fun {as x bs c a} at_ ran => ?_) (fun {as y bs c b} at_ ran => ?_) (fun {as x bs y c} at_ {a m} ran ran' => ?_) ⟨one, two, rfl, rfl, pending⟩ first second
  · obtain ⟨one, two, same, rfl, pending⟩ := at_
    cases one with
    | nil => cases same
    | cons job rest => cases same; exact ⟨rest, two, rfl, rfl, pending.next (before := []) wired asked (work_iff.mp ran)⟩
  · obtain ⟨one, two, rfl, same, pending⟩ := at_
    cases two with
    | nil => cases same
    | cons job rest => cases same; exact ⟨one, rest, rfl, rfl, pending.next wired asked (work_iff.mp ran)⟩
  · obtain ⟨one, two, same, same', pending⟩ := at_
    cases one with
    | nil => cases same
    | cons job rest =>
      cases two with
      | nil => cases same'
      | cons job' rest' =>
        cases same; cases same'
        have apart := (List.pairwise_append.mp pending.apart).2.2 job (.head _) job' (.head _)
        have one : job.2.next.run ctx job.1 c = .ok a := work_iff.mp ran
        have two : job'.2.next.run ctx job'.1 a = .ok m := work_iff.mp ran'
        obtain ⟨u, one, two⟩ := kinds_meet wired asked pending.whole (pending.known job (.head _)) (pending.known job' (List.mem_append_right _ (.head _))) apart.sep apart.unrelated one two
        exact ⟨u, work_iff.mpr one, work_iff.mpr two⟩

end K5bGeneral
