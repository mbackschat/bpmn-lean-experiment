module

public import Tended
public import Accounts
public import Ties
import all Tended
import all Accounts
import all Lines
import all Fork
public import Alone
import all Alone
import all Twins
import all Ties
import all Queued
import all Exchange
import all Growing
import all Born
import all Due
import all Heirs
import all Batch
import all Survive
import all Kinds
import all Tells
import all Bared
import all Cancels
import all Crosses
import all Fired
import all Passes
import all Strangers
import all Signalled
import all Stages
import all Unit
import all Arrived
import all Begun
import all Mixed
import all Lineage
import all Strands
import all Kernel.State.ParkedOrder
import all Kernel.Laws.State
import all Kernel.Laws.Step
import all Kernel.Step
import all Kernel.Step.Order
import all Kernel.Step.Offer

/-! # Spike (K5b, second pilot): the case closes

From `Inv` at the first state after the opening unit to the agreement `Agreement.Agrees` states: a due unit is a known job, it stays due beside any
other, two of them change places, no join waits, and `agrees_of_square` does the rest. -/

@[expose] public section

namespace K5bTwins

open Kernel Kernel.Step Kernel.Laws.Step Kernel.Laws.State Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency
open Kernel.Proofs.Concurrency.Metered Kernel.Proofs.Concurrency.Schedules
open K5bGeneral K5bSignalled K5bDue K5bExchange K5bTies K5bLines
open K5bStrands (ne_push Leaves Issued)
open K5bAccuracy (Wired)
open K5bMixed (Mixed)
open Kernel.Proofs.Concurrency.Paired (Lineage)

local instance waitsCloses : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t : State} {v w : UnitKey} {jobs : List Job}

/-! ## A due unit is a known job -/

/-- What the closure offers for a job. -/
def offer (job : Job) : Enabled :=
  match job.2.next with
  | .signal sig => .signal job.1 sig (batchOf job.1)
  | .token flow scope source => .token job.1 (.flow flow scope source)

theorem offer_run {job : Job} : ranUnit Registry.hooks ctx (offer job) s = (job.2.next.run ctx job.1 s).toOption := by
  unfold offer ranUnit Work.run
  cases job.2.next with
  | signal sig => simp only [act, runEnabled]; cases microStep Registry.hooks ctx job.1 (.signal (signalName sig)) none State.root (dispatchSignal Registry.hooks ctx sig) { s with queuedSignals := s.queuedSignals.erase job.1 } <;> rfl
  | token flow scope source => simp only [tokenUnit, runEnabled]; cases moveToken Registry.hooks ctx job.1 (.flow flow scope source) (s.takeToken job.1) <;> rfl

/-- **A due unit is a known job.** `tended`: no scope occurrence is idle where no signal is queued. -/
theorem due_job (inv : Inv ctx jobs s) (tended : (∀ k : UnitKey, s.queuedSignals[k]? = none) → idleChecks s = []) {e : Enabled} (due : Due s e) : ∃ job ∈ jobs, job.2.Known ctx job.1 s ∧ e = offer job := by
  by_cases loud : ∃ (k : UnitKey) (sig : Signal), s.queuedSignals[k]? = some sig
  · obtain ⟨k, sig, queued⟩ := loud
    obtain ⟨key, signal, rfl, head, _⟩ := (due_signal queued).mp due
    obtain ⟨kind, there, work⟩ := inv.signals _ _ head.queued
    exact ⟨(key, kind), there, inv.known there (by rw [work]; exact head.queued), by simp [offer, work]⟩
  · have quiet : ∀ k : UnitKey, s.queuedSignals[k]? = none := fun k => by
      cases found : s.queuedSignals[k]? with
      | none => rfl
      | some sig => exact (loud ⟨k, sig, found⟩).elim
    rcases (due_rest quiet).mp due with ⟨key, token, rfl, found⟩ | ⟨_, no, _⟩
    · obtain ⟨kind, flow, scope, source, there, work, rfl⟩ := inv.tokens _ _ found
      exact ⟨(key, kind), there, inv.known there (by rw [work]; exact found), by simp [offer, work]⟩
    · rw [tended quiet] at no; cases no

/-! ## It stays due -/

theorem issued_of (rooted : K5bDue.Rooted s) {k : UnitKey} (hung : Hung s k) : Issued s k := fun p below other => by
  rcases batchOf_cases k with ⟨empty, -⟩ | ⟨step, same⟩
  · exact (other (UnitKey.ext below.1 (by rw [empty]; exact List.suffix_nil.mp (empty ▸ below.2)))).elim
  · rw [same] at below other
    exact rooted.below (hung _ step same) (below.of_push.resolve_left other)

theorem left_leaves (wired : Wired ctx) (inv : Inv ctx jobs s) {c : Job} (inside : c ∈ jobs) (known : c.2.Known ctx c.1 s) (ran : c.2.next.run ctx c.1 s = .ok t) : Leaves s t c.1 := fun k sig found => by
  rcases left_signals wired inv inside known ran found with ⟨old, other⟩ | ⟨i, _, same, _⟩
  · exact .inl ⟨other, sig, old⟩
  · exact .inr (.inl ⟨i, same⟩)

/-- **Beside any other unit a due unit stays due.** -/
theorem stays_due (wired : Wired ctx) (asked : Asked ctx.program) (inv : Inv ctx jobs s) {a b : Job} (inA : a ∈ jobs) (inB : b ∈ jobs) (knownA : a.2.Known ctx a.1 s) (knownB : b.2.Known ctx b.1 s) (other : a.1 ≠ b.1)
    (dueA : Due s (offer a)) (dueB : Due s (offer b)) (ran : a.2.next.run ctx a.1 s = .ok t) : Due t (offer b) := by
  have mixed := inv.whole.mixed
  have apart := inv.row.meets mixed inA inB knownA knownB other
  have after := (knownB.survives wired asked mixed inv.whole.called inv.whole.bound knownA apart.symm.sep apart.symm.unrelated ran).1
  have unrun : ¬ Journalled s a.1 := fun held => held.elim (fun held => by rw [knownA.site.unrun] at held; cases held) knownA.unseeded
  have left := fun {k sig} => left_signals wired inv inA knownA ran (k := k) (sig := sig)
  rcases known_queued after with ⟨sig, work, found⟩ | ⟨flow, scope, source, work, found⟩
  · have before : s.queuedSignals[b.1]? = some sig := by have := knownB.site.queued; rw [work] at this; exact this
    have hung := mixed.rooted.signals _ (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [before]; rfl))
    have offered : offer b = .signal b.1 sig (batchOf b.1) := by simp [offer, work]
    rw [offered] at dueB ⊢
    obtain ⟨_, _, same, head, clear⟩ := (due_signal before).mp dueB
    cases same
    refine (due_signal found).mpr ⟨_, _, rfl, ⟨found, fun k sig' queued batch => ?_⟩, clear.stays (left_leaves wired inv inA knownA ran) unrun (issued_of mixed.rooted hung) other⟩
    rcases left queued with ⟨old, _⟩ | ⟨i, _, rfl, _⟩
    · exact head.least k sig' old batch
    · rw [batchOf_signalUnit] at batch
      rcases batchOf_cases b.1 with ⟨_, root⟩ | ⟨step, pushed⟩
      · exact (other (batch.trans root)).elim
      · exact (unrun (hung _ step (by rw [batch]; exact pushed))).elim
  · -- a token is due where no signal is queued, and then the other unit is a token too
    have offered : offer b = .token b.1 (.flow flow scope source) := by simp [offer, work]
    have silent : ∀ k : UnitKey, s.queuedSignals[k]? = none := due_silent dueB fun _ _ _ same => by rw [offered] at same; cases same
    have quiet : ∀ k : UnitKey, t.queuedSignals[k]? = none := fun k => by
      cases queued : t.queuedSignals[k]? with
      | none => rfl
      | some sig =>
        rcases left queued with ⟨old, _⟩ | ⟨i, kind, rfl, there, work'⟩
        · rw [silent] at old; cases old
        · cases inv.shaped a inA with
          | fire => have := knownA.site.queued; exact nomatch (silent _).symm.trans this
          | cancel => have := knownA.site.queued; exact nomatch (silent _).symm.trans this
          | bare => have := knownA.site.queued; exact nomatch (silent _).symm.trans this
          | pass => have := knownA.site.queued; exact nomatch (silent _).symm.trans this
          | enter => rw [enter_signals wired knownA ran, silent] at queued; cases queued
    rw [offered]
    exact (due_rest quiet).mpr (.inl ⟨_, _, rfl, found⟩)

/-- The instance runs on. -/
theorem known_status (wired : Wired ctx) {c : Job} (known : c.2.Known ctx c.1 s) (ran : c.2.next.run ctx c.1 s = .ok t) : t.status = s.status := by
  have := known.still wired ran (c := .status) fun written => by
    rcases (known.tells wired).writes _ written with extra | wrote
    · cases extra with
      | gone _ _ _ gone => cases gone
      | departed _ _ _ _ departed => cases departed with | gone gone => cases gone
    · cases wrote with
      | own owned => cases owned
      | solely _ _ named => obtain ⟨_, no⟩ := named; cases no
      | acted _ acted => cases acted
      | taken _ _ held => cases held
      | removed _ _ _ _ clears => cases clears
      | closing _ closed => cases closed
      | counting _ counted => cases counted
      | ended removes whole places stands final =>
        -- it would remove the scope occurrence it works in, and what an occurrence owns lies strictly below it
        have calm := (known.tells wired).calm
        obtain ⟨x, ⟨id, acts, inside⟩, reach⟩ := calm.removes _ removes
        have above := reach ⟨c.2.own.home, ⟨""⟩⟩ (whole ⟨c.2.own.home, ⟨""⟩⟩ calm.homes)
        exact owned_strict known.site.rest.formed inside (by rw [known.seat _ acts]; exact above)
      | unhosted _ no => cases no
      | gone _ no => cases no
      | marked _ _ _ no => cases no
  exact this

/-! ## No join waits -/

theorem no_joins (inv : Inv ctx jobs s) : readyJoins Registry.hooks ctx s = .ok [] := by
  have empty : s.slots.parkedMap = ∅ := Std.ExtTreeMap.ext_getElem? fun i => (inv.parkless i).trans (by simp)
  have index : s.slots.parkedIndex = ∅ := by
    rw [← parkedIndexOf_restores inv.whole.mixed.placed.1.parkedIndexed, empty]; rfl
  have none_ : offerKeys ctx s = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun slot member => ?_
    have := mem_offerKeys.mp member
    have nothing : joinSlots s = [] := by unfold joinSlots; rw [index]; simp [ParkedIndex.buckets, keepRuns]
    rw [nothing] at this; cases this
  unfold readyJoins
  rw [none_]; rfl

/-! ## Two due units change places -/

theorem unit_run {e : Enabled} {c c' : Config} : (closure Registry.hooks ctx).run (.unit e) c = some c' ↔ ∃ t, ranUnit Registry.hooks ctx e c.state = some t ∧ c' = ⟨[], false, t⟩ := by
  simp only [closure, Option.map_eq_some_iff]
  exact ⟨fun ⟨t, ran, same⟩ => ⟨t, ran, same.symm⟩, fun ⟨t, ran, same⟩ => ⟨t, ran, same.symm⟩⟩

theorem job_run {job : Job} : ranUnit Registry.hooks ctx (offer job) s = some t ↔ job.2.next.run ctx job.1 s = .ok t := by
  rw [offer_run]
  cases job.2.next.run ctx job.1 s <;> simp [Except.toOption]

theorem offer_apart (inv : Inv ctx jobs s) {a b : Job} (inA : a ∈ jobs) (inB : b ∈ jobs) (known : a.2.Known ctx a.1 s) (other : offer a ≠ offer b) : a.1 ≠ b.1 := fun same => by
  obtain ⟨before, after, rfl⟩ := List.append_of_mem inA
  have front := inv.row.front inv.whole.mixed known
  rcases List.mem_append.mp inB with one | two
  · exact front.once (List.mem_append_left _ one) same.symm
  · rcases List.mem_cons.mp two with rfl | two
    · exact other rfl
    · exact front.once (List.mem_append_right _ two) same.symm

theorem jobs_square (wired : Wired ctx) (asked : Asked ctx.program) {c : Config} (inv : Inv ctx jobs c.state) (running : c.state.status = .running)
    {a b : Job} (inA : a ∈ jobs) (inB : b ∈ jobs) (knownA : a.2.Known ctx a.1 c.state) (knownB : b.2.Known ctx b.1 c.state) (dueA : Due c.state (offer a)) (dueB : Due c.state (offer b)) (other : a.1 ≠ b.1) (apart : Apart c.state a b) :
    SquareAt (closure Registry.hooks ctx) Eq c (.unit (offer a)) (.unit (offer b)) := by
  have stands : ∀ {a b : Job}, a ∈ jobs → b ∈ jobs → a.2.Known ctx a.1 c.state → b.2.Known ctx b.1 c.state → Due c.state (offer a) → Due c.state (offer b) → a.1 ≠ b.1 →
      ∀ {t}, a.2.next.run ctx a.1 c.state = .ok t → (closure Registry.hooks ctx).offered ⟨[], false, t⟩ (.unit (offer b)) := fun {a b} inA inB knownA knownB dueA dueB other {t} ran =>
    ⟨rfl, (known_status wired knownA ran).trans running, rfl, stays_due wired asked inv inA inB knownA knownB other dueA dueB ran⟩
  refine fun {_} => SquareAt.ofUnits (fun {m} made => ?_) fun {m n} made made' => ?_
  · obtain ⟨t, ran, rfl⟩ := unit_run.mp made
    exact stands inA inB knownA knownB dueA dueB other (job_run.mp ran)
  · obtain ⟨t, ran, rfl⟩ := unit_run.mp made
    obtain ⟨y, ran', rfl⟩ := unit_run.mp made'
    have ran := job_run.mp ran
    have ran' := job_run.mp ran'
    obtain ⟨u, one, two⟩ := kinds_meet wired asked inv.whole knownA knownB apart.sep apart.unrelated ran ran'
    exact ⟨_, unit_run.mpr ⟨u, job_run.mpr one, rfl⟩, stands inB inA knownB knownA dueB dueA other.symm one, _, unit_run.mpr ⟨y, job_run.mpr two, rfl⟩, rfl⟩

/-! ## The closure -/

/-- What holds of all that waits between two units. -/
structure Stage (ctx : Ctx) (jobs : List Job) (s : State) : Prop where
  inv : Inv ctx jobs s
  strung : Strung ctx.program s
  tended : Tended s

/-- A due job is live. -/
theorem due_lives {s : State} {job : Job} (known : job.2.Known ctx job.1 s) (due : Due s (offer job)) : Live s (itemOf job) := by
  have queued := known.site.queued
  cases work : job.2.next with
  | signal sig => simp only [itemOf, work]; exact due_live due (k := job.1) (sig := sig) (by simp [offer, work])
  | token flow scope source => rw [work] at queued; simp only [itemOf, work]; exact ⟨_, queued⟩

/-- **The case**, at the state the input's opening leaves. -/
structure Case (ctx : Ctx) (start : State) (v : UnitKey) (next : Signal) : Prop where
  wired : Wired ctx
  asked : Asked ctx.program
  listed : Listed ctx
  onward : Onward ctx.program
  /-- The input queued one signal, its write. -/
  queued : start.queuedSignals[v]? = some next
  sole : ∀ (k : UnitKey) sig, start.queuedSignals[k]? = some sig → k = v
  /-- What the write's unit leaves waits: firings of interrupting boundaries that no contest binds, and nothing idle. -/
  woken : ∀ t, act ctx v next { start with reporting := [] } = .ok t → Forked ctx t ∧ idleChecks t = []

/-- What holds along the closure, and with it `More`. -/
def Good (ctx : Ctx) (start : State) (More : State → Prop) (c : Config) : Prop :=
  c.over = true ∨ c.over = false ∧ c.round = [] ∧ (c.state = { start with reporting := [] } ∨ (∃ jobs, Stage ctx jobs c.state) ∧ More c.state)

/-- `More` holds from the first fork on. -/
structure Lasts (ctx : Ctx) (start : State) (v : UnitKey) (next : Signal) (More : State → Prop) : Prop where
  first : ∀ t, act ctx v next { start with reporting := [] } = .ok t → More t
  later : ∀ {jobs s t} {c : Job}, Stage ctx jobs s → More s → c ∈ jobs → c.2.Known ctx c.1 s → Live s (itemOf c) → c.2.next.run ctx c.1 s = .ok t → More t

/-- Before the first fork's units run, nothing else is queued. -/
theorem Forked.strung {t : State} (forked : Forked ctx t) : Strung ctx.program t where
  followed k id found := by obtain ⟨strike, rfl, stands⟩ := forked.struck _ _ found; exact nomatch stands.brood.known.site.queued.symm.trans found
  drawn k o flows writes rule found := by obtain ⟨strike, rfl, stands⟩ := forked.struck _ _ found; exact nomatch stands.brood.known.site.queued.symm.trans found

theorem Stage.next (wired : Wired ctx) (asked : Asked ctx.program) (listed : Listed ctx) (onward : Onward ctx.program) (stage : Stage ctx jobs s) {c : Job} (inside : c ∈ jobs) (known : c.2.Known ctx c.1 s) (live : Live s (itemOf c)) (ran : c.2.next.run ctx c.1 s = .ok t) :
    ∃ jobs, Stage ctx jobs t := by
  obtain ⟨jobs', inv⟩ := stage.inv.next wired asked inside known ran
  exact ⟨jobs', inv, (stage.strung.next wired asked listed stage.inv inside known live ran).1, stage.tended.next wired asked onward stage.inv stage.strung inside known ran⟩

theorem Case.sole_due {start : State} {next : Signal} (case_ : Case ctx start v next) {e : Enabled} (due : Due { start with reporting := [] } e) : e = .signal v next (batchOf v) := by
  obtain ⟨key, signal, rfl, head, _⟩ := (due_signal (s := { start with reporting := [] }) case_.queued).mp due
  obtain rfl := case_.sole _ _ head.queued
  have := head.queued.symm.trans case_.queued
  cases this; rfl

theorem Case.keeps {start : State} {next : Signal} (case_ : Case ctx start v next) {More : State → Prop} (lasts : Lasts ctx start v next More) {c c' : Config} {a : Action} (good : Good ctx start More c) (offered : (closure Registry.hooks ctx).offered c a)
    (made : (closure Registry.hooks ctx).run a c = some c') : Good ctx start More c' := by
  obtain ⟨over, running, offers⟩ := offered
  obtain ⟨-, round, stage⟩ := good.resolve_left fun no => by rw [over] at no; cases no
  cases a with
  | unit e =>
    obtain ⟨t, ran, rfl⟩ := unit_run.mp made
    refine .inr ⟨rfl, rfl, .inr ?_⟩
    rcases stage with fresh | ⟨⟨jobs, stage⟩, more⟩
    · have due := offers.2
      rw [fresh] at due ran
      obtain rfl := case_.sole_due due
      suffices made_ : act ctx v next { start with reporting := [] } = .ok t from by
        obtain ⟨forked, busy⟩ := case_.woken t made_
        obtain ⟨jobs, inv⟩ := forked.inv case_.wired
        exact ⟨⟨jobs, inv, forked.strung, fun entry inside => by rw [busy] at inside; cases inside⟩, lasts.first t made_⟩
      simp only [ranUnit, act, runEnabled] at ran ⊢
      revert ran
      cases microStep Registry.hooks ctx v (.signal (signalName next)) none State.root (dispatchSignal Registry.hooks ctx next) { ({ start with reporting := [] } : State) with queuedSignals := start.queuedSignals.erase v } with
      | error => intro ran; cases ran
      | ok made => intro ran; cases ran; rfl
    · obtain ⟨job, inside, known, rfl⟩ := due_job stage.inv stage.tended.quiet offers.2
      exact ⟨stage.next case_.wired case_.asked case_.listed case_.onward inside known (due_lives known offers.2) (job_run.mp ran), lasts.later stage more inside known (due_lives known offers.2) (job_run.mp ran)⟩
  | join slot =>
    obtain ⟨later, one | ⟨_, rests, ready⟩⟩ := offers
    · rw [round] at one; cases one
    · rcases stage with fresh | ⟨⟨jobs, stage⟩, more⟩
      · have due := (due_signal (s := { start with reporting := [] }) case_.queued).mpr ⟨v, next, rfl, ⟨case_.queued, fun k _ queued _ lt => ?_⟩, fun k _ queued _ ahead => ?_⟩
        · have := due.1; rw [← fresh, rests] at this; cases this
        · rw [case_.sole _ _ queued, Laws.State.UnitKey.breadth_eq_eq.mpr rfl] at lt; cases lt
        · rw [case_.sole _ _ queued] at ahead; exact ahead.2 rfl
      · rw [no_joins stage.inv] at ready; cases ready
  | finish =>
    refine .inl ?_
    simp only [closure] at made
    split at made
    · cases made
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp made; rfl

theorem Case.square {start : State} {next : Signal} (case_ : Case ctx start v next) : Square (closure Registry.hooks ctx) (Good ctx start fun _ => True) Eq := by
  refine square_of_units fun {c e e'} good over running round due due' other => ?_
  obtain ⟨-, -, stage⟩ := good.resolve_left fun no => by rw [over] at no; cases no
  rcases stage with fresh | ⟨⟨jobs, stage⟩, more⟩
  · rw [fresh] at due due'
    exact (other ((case_.sole_due due).trans (case_.sole_due due').symm)).elim
  · have tended := stage.tended.quiet
    have inv := stage.inv
    obtain ⟨a, inA, knownA, rfl⟩ := due_job inv tended due
    obtain ⟨b, inB, knownB, rfl⟩ := due_job inv tended due'
    exact fun {_} => jobs_square case_.wired case_.asked inv running inA inB knownA knownB due due' (offer_apart inv inA inB knownA other) (inv.row.meets inv.whole.mixed inA inB knownA knownB (offer_apart inv inA inB knownA other))

/-- **The chain closes on the case**: one commit of `due` fixes what every run of it does. -/
theorem Case.agrees {program : Program} (same : ctx.program = program) {clocked start first : State} {next : Signal} (case_ : Case ctx start v next) {trace : List Action} {settled : State × RunLog}
    (run : MRuns Registry.hooks (due ctx) (Metered.initial ctx start) trace (.ok settled)) (closed : closing program clocked (.ok settled) = .ok first) :
    Agreement.Agrees Registry.hooks program ctx clocked start first (due ctx) :=
  agrees_of_square (good := Good ctx start fun _ => True) (same ▸ case_.asked.ordered) case_.square (case_.keeps ⟨fun _ _ => trivial, fun _ _ _ _ _ _ => trivial⟩) (.inr ⟨rfl, rfl, .inl rfl⟩) run closed

/-- **Every two schedules of the closure agree**, for one input whose closure is the case: what `ClosuresAgree` says of that program, state and input. -/
theorem closure_agrees {program : Program} {before : Option State} {input : Input} {clocked start : State} {v : UnitKey} {next : Signal} (asks : Asked program)
    (ready : ∀ state, before = some state → K5bDue.Ready program state) (opened : inputOpening Registry.hooks program before input = .ok (clocked, start))
    (case_ : Case (Agreement.closureCtx Registry.hooks program input) start v next) {schedule schedule' : Sched}
    (claimed : Agreement.Claimed (Agreement.closureCtx Registry.hooks program input) schedule) (claimed' : Agreement.Claimed (Agreement.closureCtx Registry.hooks program input) schedule')
    {trace : List Action} {settled : State × RunLog} {left : State}
    (run : MRuns Registry.hooks schedule (Metered.initial (Agreement.closureCtx Registry.hooks program input) start) trace (.ok settled)) (closed : closing program clocked (.ok settled) = .ok left) :
    Agreement.Agrees Registry.hooks program (Agreement.closureCtx Registry.hooks program input) clocked start left schedule' := by
  have named : (Agreement.closureCtx Registry.hooks program input).program = program := inputCtx_program
  have asks' : Asked (Agreement.closureCtx Registry.hooks program input).program := by rw [named]; exact asks
  have along := opening_along asks ready opened
  have kernel := kernel_carries (hooks := Registry.hooks) (ctx := Agreement.closureCtx Registry.hooks program input) asks'.ordered (fun _ _ => settleCtx_orderInvariant asks.ordered)
  have free := any_carries (any_nesting asks')
  have start_ : SameBut (Metered.initial (Agreement.closureCtx Registry.hooks program input) start) (Metered.initial (Agreement.closureCtx Registry.hooks program input) start) := rfl
  have contained : MRuns Registry.hooks (due (Agreement.closureCtx Registry.hooks program input)) (Metered.initial (Agreement.closureCtx Registry.hooks program input) start) trace (.ok settled) := by
    rcases claimed with rfl | rfl
    · exact free.runs ⟨start_, along⟩ run
    · exact kernel.runs start_ run
  have general_ := case_.agrees inputCtx_program contained closed
  rcases claimed' with rfl | rfl
  · exact general_.of_carries free ⟨start_, along⟩
  · exact general_.of_carries kernel start_

/-! ## The same separation from the lineage

The closure above keeps the units apart by where they work (`Inv.next`). Below, the lineage is carried along the same closure, and at every step it gives
the separation the square takes. It asks more: `Wakes` of the first fork and `Seated` of the state. -/

/-- **A lineage of all that is live holds in every state the closure reaches.** -/
theorem Case.lineage {start : State} {next : Signal} (case_ : Case ctx start v next) (wakes : ∀ t, act ctx v next { start with reporting := [] } = .ok t → Wakes ctx t) {trace : List Action} {c : Config}
    (runs : Runs (closure Registry.hooks ctx) (at_ (Metered.initial ctx start)) trace c) (over : c.over = false) (after : c.state ≠ { start with reporting := [] }) : ∃ jobs g, Stage ctx jobs c.state ∧ Lined ctx.program c.state g := by
  have lasts : Lasts ctx start v next fun s => ∃ g, Lined ctx.program s g :=
    ⟨fun t made => forked_lined case_.wired (case_.woken t made).1 (wakes t made) v, fun stage ⟨_, lined⟩ inside known live ran => lined.next case_.wired case_.asked case_.listed stage.inv inside known live ran⟩
  have good : ∀ {b c : Config} {trace : List Action}, Runs (closure Registry.hooks ctx) b trace c → Good ctx start (fun s => ∃ g, Lined ctx.program s g) b → Good ctx start (fun s => ∃ g, Lined ctx.program s g) c := fun runs => by
    induction runs with
    | nil => exact id
    | cons offered made _ later => exact fun good => later (case_.keeps lasts good offered made)
  rcases good runs (.inr ⟨rfl, rfl, .inl rfl⟩) with no | ⟨_, _, fresh | ⟨⟨jobs, stage⟩, g, lined⟩⟩
  · rw [over] at no; cases no
  · exact (after fresh).elim
  · exact ⟨jobs, g, stage, lined⟩

/-- **Two due units stand apart by their lineage**, wherever the scope tree is seated. What the lineage does not say is that they act on two occurrences;
`other` is that, and the invariant holds it. -/
theorem Stage.apart_by_lineage (wired : Wired ctx) (asked : Asked ctx.program) (seated : Seated ctx s) (stage : Stage ctx jobs s) {g : Lineage ctx.program} (lined : Lined ctx.program s g) {a b : Job} (inA : a ∈ jobs) (inB : b ∈ jobs)
    (knownA : a.2.Known ctx a.1 s) (knownB : b.2.Known ctx b.1 s) (dueA : Due s (offer a)) (dueB : Due s (offer b)) (keys : a.1 ≠ b.1) : Apart s a b := by
  have apart := stage.inv.row.meets stage.inv.whole.mixed inA inB knownA knownB keys
  refine ⟨lined.sep wired asked.ordered seated stage.inv inA inB knownA knownB (due_lives knownA dueA) (due_lives knownB dueB) (fun same => keys ?_) apart.sep.acts, apart.unrelated⟩
  obtain ⟨p, k⟩ := a
  obtain ⟨q, j⟩ := b
  unfold itemOf at same
  dsimp only at same ⊢
  revert same
  cases k.next <;> cases j.next <;> intro same <;> first | cases same; done | (cases same; rfl)

end K5bTwins
