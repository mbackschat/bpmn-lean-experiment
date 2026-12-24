module

public import Heirs
import all Heirs
import all Batch
import all Survive
import all Kinds
import all Tells
import all Grid
import all Exchange
import all Mixed
import all Signalled
import all Crosses
import all Disarms
import all Breaks
import all Kernel.Laws.Step

/-! # Spike (K5b, second trial): the exchange of two stretches that grow while they run

`Waiting` says of two stretches that every unit still to run is known where it waits, or is owed to a firing before it that is (`Child`), and that
every two lie apart but a firing and its own. Whichever unit runs first keeps it: what lies apart survives, and what a firing owes is born known.
So `stretches_meet` exchanges two stretches of firings, cancellations, completions and begins, of any length, known at the first state alone. -/

@[expose] public section

namespace K5bGeneral

open Kernel Kernel.Step Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bOffered K5bUnit K5bSignalled
open Kernel.Laws.State hiding ordered HangsOn Fired
open K5bAccuracy (Wired)
open K5bMixed (Mixed)
open K5bBegun (Act signals ran_iff)

local instance : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t u : State} {v w : UnitKey}

/-- `b` is one of the two units the firing `a` queues. -/
def Child (ctx : Ctx) (s : State) (a b : Job) : Prop :=
  ∃ item fired host k o bear flows type_, a.2 = .fire item fired host ∧ Heir ctx item host k o bear flows type_ s ∧
    (b = (a.1.signalUnit 0, k) ∨ b = (a.1.signalUnit 1, .pass bear flows type_))

/-- One stretch's units: known, or owed to a firing among them; and each apart from those after it but its own. -/
structure Row (ctx : Ctx) (s : State) (jobs : List Job) : Prop where
  status : ∀ b ∈ jobs, b.2.Known ctx b.1 s ∨ ∃ a ∈ jobs, Child ctx s a b
  apart : jobs.Pairwise fun a b => Apart s a b ∨ Child ctx s a b

structure Waiting (ctx : Ctx) (one two : List Job) (s : State) : Prop where
  whole : Whole ctx s
  left : Row ctx s one
  right : Row ctx s two
  across : ∀ a ∈ one, ∀ b ∈ two, Apart s a b

theorem Waiting.symm {one two : List Job} (waiting : Waiting ctx one two s) : Waiting ctx two one s :=
  ⟨waiting.whole, waiting.right, waiting.left, fun a one b two => (waiting.across b two a one).symm⟩

/-- A firing is no firing's own. -/
theorem Child.childless {a b c : Job} (one : Child ctx s a b) (two : Child ctx t b c) : False := by
  obtain ⟨_, _, _, _, _, _, _, _, _, heir, rfl | rfl⟩ := one <;> obtain ⟨_, _, _, _, _, _, _, _, no, _⟩ := two
  · exact heir.own.2 _ _ _ no
  · cases no

/-- What a firing owes does not lie apart from it, whichever comes first. -/
theorem Child.unapart {a b : Job} (child : Child ctx s a b) (apart : Apart t b a) : False := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl | rfl⟩ := child
  · exact (apart.unrelated.2 0).2.1 rfl
  · exact (apart.unrelated.2 1).2.1 rfl

theorem Row.parent {jobs : List Job} (row : Row ctx s jobs) {a b : Job} (inside : a ∈ jobs) (child : Child ctx s a b) : a.2.Known ctx a.1 s :=
  (row.status a inside).resolve_right fun ⟨_, _, no⟩ => no.childless child

/-- The next unit of a stretch is known. -/
theorem Row.head {jobs : List Job} {b : Job} (row : Row ctx s (b :: jobs)) : b.2.Known ctx b.1 s :=
  (row.status b (.head _)).resolve_right fun ⟨a, inside, child⟩ => by
    rcases List.mem_cons.mp inside with rfl | later
    · exact child.childless child
    · exact ((List.pairwise_cons.mp row.apart).1 a later).elim child.unapart fun no => child.childless no

theorem Child.survives (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (whole : Whole ctx s) {a b c : Job} (child : Child ctx s a b) (known : a.2.Known ctx a.1 s) (other : c.2.Known ctx c.1 s) (apart : Apart s a c)
    (ran : act ctx c.1 c.2.next s = .ok t) : Child ctx t a b := by
  obtain ⟨v, k⟩ := a
  obtain ⟨item, fired, host, x, o, bear, flows, type_, same, heir, which⟩ := child
  dsimp only at same known
  subst same
  exact ⟨item, fired, host, x, o, bear, flows, type_, rfl, heir.survives wired asked whole known other apart.sep apart.unrelated ran, which⟩

theorem Child.born (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (whole : Whole ctx s) {a b : Job} (child : Child ctx s a b) (known : a.2.Known ctx a.1 s) (ran : act ctx a.1 a.2.next s = .ok t) : b.2.Known ctx b.1 t := by
  obtain ⟨v, k⟩ := a
  obtain ⟨item, fired, host, x, o, bear, flows, type_, same, heir, which⟩ := child
  dsimp only at same known ran
  subst same
  have born := heir.born wired asked whole known ran
  rcases which with rfl | rfl
  · exact born.1
  · exact born.2

/-- The occurrence a waiting unit goes on with stands. -/
theorem Row.record {jobs : List Job} (row : Row ctx s jobs) {b : Job} (inside : b ∈ jobs) {id : OccurrenceId} (acts : b.2.own.acts = some id) : ∃ o, s.occurrenceMap[id]? = some o := by
  rcases row.status b inside with known | ⟨a, _, _, _, _, _, _, _, _, _, _, heir, rfl | rfl⟩
  · exact known.record id acts
  · rw [heir.own.1] at acts; cases acts; exact ⟨_, heir.record⟩
  · cases acts; exact ⟨_, heir.reserved⟩

/-- **A unit that runs gives no waiting unit's occurrence more to own.** -/
theorem owns_no_more (wired : Wired ctx) (whole : Whole ctx s) (formed' : WellFormed ctx.program t) {c b : Job} (known : c.2.Known ctx c.1 s) (ran : act ctx c.1 c.2.next s = .ok t) (record : ∀ id, b.2.own.acts = some id → ∃ o, s.occurrenceMap[id]? = some o)
    (rel : Apart s c b ∨ Child ctx s c b) {x : ScopeOccurrenceId} (inside : b.2.own.region t x) : b.2.own.region s x := by
  obtain ⟨id, acts, inside⟩ := inside
  refine ⟨id, acts, ?_⟩
  rcases rel with apart | child
  · exact (known.adds wired ran).region_old whole.mixed.placed.1 formed' (record id acts) (fun same => apart.sep.acts id same acts) inside
  · obtain ⟨v, k⟩ := c
    obtain ⟨item, fired, host, _, _, _, _, _, same, _, _⟩ := child
    dsimp only at same known ran
    subst same
    rw [← (K5bFired.fire_leaves wired known.1 known.2.start ran).1.owners]; exact inside

theorem apart_kept {a b : Job} (apart : Apart s a b) (one : ∀ {x}, a.2.own.region t x → a.2.own.region s x) (two : ∀ {x}, b.2.own.region t x → b.2.own.region s x) : Apart t a b :=
  ⟨⟨apart.sep.acts, fun x there => ⟨(apart.sep.clear x (one there)).1, fun y other => (apart.sep.clear x (one there)).2 y (two other)⟩,
    fun y there => ⟨(apart.sep.clear' y (two there)).1, fun x other => (apart.sep.clear' y (two there)).2 x (one other)⟩⟩, apart.unrelated⟩

/-- **The first stretch's next unit runs, and both stretches wait on.** -/
theorem Waiting.next (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) {one two : List Job} {c : Job} (waiting : Waiting ctx (c :: one) two s) (ran : act ctx c.1 c.2.next s = .ok t) : Waiting ctx one two t := by
  have whole := waiting.whole
  have mine := waiting.left.head
  have wholeT := whole.next wired asked mine ran
  have formed' := wholeT.mixed.placed.1
  obtain ⟨firsts, laters⟩ := List.pairwise_cons.mp waiting.left.apart
  have cross : ∀ b ∈ two, Apart s c b := fun b inside => waiting.across c (.head _) b inside
  -- a firing that waits stays known and owing beside `c`
  have owing : ∀ {a b : Job}, a.2.Known ctx a.1 s → (Apart s c a ∨ Child ctx s c a) → Child ctx s a b → a.2.Known ctx a.1 t ∧ Child ctx t a b := fun {a b} known rel child => by
    have apart := (rel.resolve_right fun no => no.childless child).symm
    exact ⟨(known.survives wired asked whole.mixed whole.called whole.bound mine apart.sep apart.unrelated ran).1, child.survives wired asked whole known mine apart ran⟩
  have shrinks : ∀ {b}, (b ∈ one ∨ b ∈ two) → ∀ {x}, b.2.own.region t x → b.2.own.region s x := fun {b} inside {x} there =>
    inside.elim (fun first => owns_no_more wired whole formed' mine ran (fun id acts => waiting.left.record (.tail _ first) acts) (firsts b first) there)
      fun second => owns_no_more wired whole formed' mine ran (fun id acts => waiting.right.record second acts) (.inl (cross b second)) there
  refine ⟨wholeT, ⟨fun b inside => ?_, ?_⟩, ⟨fun b inside => ?_, ?_⟩, fun a first b second => apart_kept (waiting.across a (.tail _ first) b second) (shrinks (.inl first)) (shrinks (.inr second))⟩
  · rcases firsts b inside with apart | child
    · rcases waiting.left.status b (.tail _ inside) with known | ⟨a, listed, child⟩
      · exact .inl (known.survives wired asked whole.mixed whole.called whole.bound mine apart.symm.sep apart.symm.unrelated ran).1
      · rcases List.mem_cons.mp listed with rfl | later
        · exact .inl (child.born wired asked whole mine ran)
        · exact .inr ⟨a, later, (owing (waiting.left.parent listed child) (firsts a later) child).2⟩
    · exact .inl (child.born wired asked whole mine ran)
  · refine List.Pairwise.imp_of_mem (fun {a b} inA inB rel => ?_) laters
    exact rel.imp (fun apart => apart_kept apart (shrinks (.inl inA)) (shrinks (.inl inB))) fun child => (owing (waiting.left.parent (.tail _ inA) child) (firsts a inA) child).2
  · rcases waiting.right.status b inside with known | ⟨a, listed, child⟩
    · exact .inl (known.survives wired asked whole.mixed whole.called whole.bound mine (cross b inside).symm.sep (cross b inside).symm.unrelated ran).1
    · exact .inr ⟨a, listed, (owing (waiting.right.parent listed child) (.inl (cross a listed)) child).2⟩
  · refine List.Pairwise.imp_of_mem (fun {a b} inA inB rel => ?_) waiting.right.apart
    exact rel.imp (fun apart => apart_kept apart (shrinks (.inr inA)) (shrinks (.inr inB))) fun child => (owing (waiting.right.parent inA child) (.inl (cross a inA)) child).2

/-- What the grid knows of two stretches. -/
def Meeting (ctx : Ctx) (xs ys : List Act) (s : State) : Prop := ∃ one two : List Job, xs = one.map Job.act ∧ ys = two.map Job.act ∧ Waiting ctx one two s

/-- **Two stretches exchange**, known at the first state alone, though their firings queue what comes after. -/
theorem stretches_meet (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) {one two : List Job} (waiting : Waiting ctx one two s) {m : State}
    (first : K5bExchange.Path (signals ctx) s (one.map Job.act) t) (second : K5bExchange.Path (signals ctx) t (two.map Job.act) m) :
    ∃ n, K5bExchange.Path (signals ctx) s (two.map Job.act) n ∧ K5bExchange.Path (signals ctx) n (one.map Job.act) m := by
  refine K5bExchange.grid (At := Meeting ctx) (fun {as x bs c a} at_ ran => ?_) (fun {as y bs c b} at_ ran => ?_) (fun {as x bs y c} at_ {a m} ran ran' => ?_) ⟨one, two, rfl, rfl, waiting⟩ first second
  · obtain ⟨one, two, same, rfl, waiting⟩ := at_
    cases one with
    | nil => cases same
    | cons job rest => cases same; exact ⟨rest, two, rfl, rfl, waiting.next wired asked (ran_iff.mp ran)⟩
  · obtain ⟨one, two, rfl, same, waiting⟩ := at_
    cases two with
    | nil => cases same
    | cons job rest => cases same; exact ⟨one, rest, rfl, rfl, (waiting.symm.next wired asked (ran_iff.mp ran)).symm⟩
  · obtain ⟨one, two, same, same', waiting⟩ := at_
    cases one with
    | nil => cases same
    | cons job rest =>
      cases two with
      | nil => cases same'
      | cons job' rest' =>
        cases same; cases same'
        have apart := waiting.across job (.head _) job' (.head _)
        have one : act ctx job.1 job.2.next c = .ok a := ran_iff.mp ran
        have two : act ctx job'.1 job'.2.next a = .ok m := ran_iff.mp ran'
        obtain ⟨u, one, two⟩ := kinds_meet wired asked waiting.whole waiting.left.head waiting.right.head apart.sep apart.unrelated one two
        exact ⟨u, ran_iff.mpr one, ran_iff.mpr two⟩

end K5bGeneral
