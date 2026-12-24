module

public import Kernel.Proofs.Concurrency.Schedules
public import Kernel.Proofs.Concurrency.Settles

/-! # Proofs: one schedule contains both compared ones (P6, #415)

The agreement statements compare two schedules, any order of the enabled units (`Metered.anySched`) and the kernel's own
(`Metered.kernelSched`), and neither contains the other: the kernel interrupts a draining batch for a group root
(`Schedules.groupRoot`), which `Step.enabledUnits` does not offer there. `general` is the schedule K5b's exchange argument
runs on. It offers what `Step.enabledUnits` offers and such a root (`Schedules.enabledFixed`), and after a group root no
batch drains. `any_general` and `kernel_general`: every complete run of either is one of `general` with the same actions
and outcome, capacity stops and failures included. So agreement of `general`'s runs gives the statements' agreement.
Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Schedules

open Kernel Kernel.Proofs.Concurrency Kernel.Proofs.Concurrency.Metered

/-- The batch that drains once `enabled` ran: a signal's, none after a group root, a token or an idle check. -/
def generalDrains : Step.Enabled → Option UnitKey
  | .signal unit _ _ => drainsFixed unit
  | .token _ _ | .idle _ => none

/-- The schedule that contains both compared ones. -/
def general (ctx : Ctx) : Sched where
  body := fun _ => ctx
  picks := fun m e => e ∈ enabledFixed m.state m.draining (Step.idleChecks m.state)
  drains := generalDrains
  rest := fun m => enabledFixed m.state m.draining (Step.idleChecks m.state) = []

/-- `n` is `m` but for the batch it says is draining. -/
def SameBut (m n : Metered) : Prop := n = { m with draining := n.draining }

theorem SameBut.charge {m n : Metered} (same : SameBut m n) (key : UnitKey) (d d' : Option UnitKey) (round : List SlotKey) (state : State) :
    SameBut (m.charge key d round state) (n.charge key d' round state) := by
  unfold SameBut at same ⊢
  rw [same]
  rfl

/-- **What carries runs of `S` to runs of `G`**: along `R`, which relates states equal but for the draining batch, `G`
offers every pick of `S`, rests where `S` rests, reads the same context, and `R` is kept by every move. -/
structure Carries (hooks : Hooks) (S G : Sched) (R : Metered → Metered → Prop) : Prop where
  same : ∀ {m n}, R m n → SameBut m n
  body : ∀ {m n}, R m n → S.body m = G.body n
  picks : ∀ {m n e}, R m n → m.state.status = .running → S.picks m e → G.picks n e
  rest : ∀ {m n}, R m n → S.rest m → G.rest n
  unit : ∀ {m n e key after}, R m n → m.state.status = .running → S.picks m e →
    Step.runEnabled hooks (S.body m) e m.state = .ok (key, after) →
      R (m.charge key (S.drains e) [] { after with reporting := [] }) (n.charge key (G.drains e) [] { after with reporting := [] })
  join : ∀ {m n slot later key after}, R m n → m.state.status = .running → JoinNext hooks S m slot later →
    Step.fireJoin hooks (S.body m) slot m.state = .ok (key, after) →
      R (m.charge key none later { after with reporting := [] }) (n.charge key none later { after with reporting := [] })

section Carries

variable {hooks : Hooks} {S G : Sched} {R : Metered → Metered → Prop}

theorem SameBut.state {m n : Metered} (same : SameBut m n) : n.state = m.state := by rw [show n = _ from same]
theorem SameBut.round {m n : Metered} (same : SameBut m n) : n.round = m.round := by rw [show n = _ from same]
theorem SameBut.log {m n : Metered} (same : SameBut m n) : n.log = m.log := by rw [show n = _ from same]
theorem SameBut.spendable {m n : Metered} (same : SameBut m n) : Spendable m → Spendable n := by
  rw [show n = _ from same]; exact id

theorem Carries.joinNext (carries : Carries hooks S G R) {m n : Metered} (related : R m n) {slot : SlotKey} {later : List SlotKey}
    (next : JoinNext hooks S m slot later) : JoinNext hooks G n slot later := by
  have same := carries.same related
  unfold JoinNext at next ⊢
  rw [same.round, same.state, ← carries.body related]
  exact next.imp id fun ⟨empty, rested, ready⟩ => ⟨empty, carries.rest related rested, ready⟩

theorem Carries.finishes (carries : Carries hooks S G R) {m n : Metered} (related : R m n) (finishes : Finishes hooks S m) :
    Finishes hooks G n := by
  have same := carries.same related
  unfold Finishes at finishes ⊢
  rw [same.round, same.state, ← carries.body related]
  exact ⟨finishes.1, carries.rest related finishes.2.1, finishes.2.2⟩

theorem Carries.offered (carries : Carries hooks S G R) {m n : Metered} (related : R m n) (running : m.state.status = .running)
    {a : Action} (offered : Offered hooks S m a) : Offered hooks G n a := by
  cases a with
  | unit e => exact ⟨(carries.same related).round.trans offered.1, carries.picks related running offered.2⟩
  | join slot => exact offered.imp fun _ next => carries.joinNext related next
  | finish => exact carries.finishes related offered

theorem Carries.moves (carries : Carries hooks S G R) {m n m' : Metered} (related : R m n) {a : Action} (moved : Moves hooks S m a m') :
    ∃ n', Moves hooks G n a n' ∧ R m' n' := by
  have same := carries.same related
  cases moved with
  | unit running empty picked spend ran =>
    refine ⟨_, .unit (by rw [same.state]; exact running) (same.round.trans empty) (carries.picks related running picked)
      (same.spendable spend) (by rw [← carries.body related, same.state]; exact ran), carries.unit related running picked ran⟩
  | join running next spend fired =>
    exact ⟨_, .join (by rw [same.state]; exact running) (carries.joinNext related next) (same.spendable spend)
      (by rw [← carries.body related, same.state]; exact fired), carries.join related running next fired⟩

theorem Carries.reaches (carries : Carries hooks S G R) {m m' : Metered} {trace : List Action} (reach : MReaches hooks S m trace m') :
    ∀ {n}, R m n → ∃ n', MReaches hooks G n trace n' ∧ R m' n' := by
  induction reach with
  | refl m => intro n related; exact ⟨n, .refl _, related⟩
  | step moved _ ih =>
    intro n related
    obtain ⟨n₁, moved', related'⟩ := carries.moves related moved
    obtain ⟨n', reach', last⟩ := ih related'
    exact ⟨n', .step moved' reach', last⟩

theorem Carries.fails (carries : Carries hooks S G R) {m n : Metered} (related : R m n) {failure : Failure}
    (fails : MFails hooks S m failure) : MFails hooks G n failure := by
  have same := carries.same related
  cases fails with
  | ready running empty rested ready =>
    exact .ready (by rw [same.state]; exact running) (same.round.trans empty) (carries.rest related rested)
      (by rw [← carries.body related, same.state]; exact ready)
  | unit running empty picked spend ran =>
    exact .unit (by rw [same.state]; exact running) (same.round.trans empty) (carries.picks related running picked)
      (same.spendable spend) (by rw [← carries.body related, same.state]; exact ran)
  | join running next spend fired =>
    exact .join (by rw [same.state]; exact running) (carries.joinNext related next) (same.spendable spend)
      (by rw [← carries.body related, same.state]; exact fired)
  | finish running finishes spend ended =>
    exact .finish (by rw [same.state]; exact running) (carries.finishes related finishes) (same.spendable spend)
      (by rw [← carries.body related, same.state]; exact ended)

theorem Carries.stops (carries : Carries hooks S G R) {m n : Metered} (related : R m n) (stops : Stops hooks S m) : Stops hooks G n := by
  have same := carries.same related
  obtain ⟨running, ⟨a, offered⟩, spent⟩ := stops
  refine ⟨by rw [same.state]; exact running, ⟨a, carries.offered related running offered⟩, fun spend => spent ?_⟩
  rw [show n = _ from same] at spend
  exact spend

/-- **Complete runs are carried**, with their actions and their outcome. -/
theorem Carries.runs (carries : Carries hooks S G R) {m n : Metered} (related : R m n) {trace : List Action}
    {outcome : Except Failure (State × Step.RunLog)} (run : MRuns hooks S m trace outcome) : MRuns hooks G n trace outcome := by
  cases run with
  | @settled _ m' reach settled =>
    obtain ⟨n', reach', last⟩ := carries.reaches reach related
    have same := carries.same last
    rw [← same.state, ← same.log]
    refine .settled reach' (settled.imp (fun stopped => same.state ▸ stopped) fun ⟨empty, rested, rest⟩ => ?_)
    rw [same.round, same.state, ← carries.body last]
    exact ⟨empty, carries.rest last rested, rest⟩
  | @finished _ m' after reach running finishes spend ended =>
    obtain ⟨n', reach', last⟩ := carries.reaches reach related
    have same := carries.same last
    rw [← same.log]
    exact .finished reach' (by rw [same.state]; exact running) (carries.finishes last finishes) (same.spendable spend)
      (by rw [← carries.body last, same.state]; exact ended)
  | failed reach fails =>
    obtain ⟨n', reach', last⟩ := carries.reaches reach related
    exact .failed reach' (carries.fails last fails)
  | stopped reach stops =>
    obtain ⟨n', reach', last⟩ := carries.reaches reach related
    exact .stopped reach' (carries.stops last stops)

end Carries

/-- Where no unit is enabled, no signal is queued, so none is enabled whatever batch drains, and no group root waits. -/
theorem rests_general {s : State} {d : Option UnitKey} (d' : Option UnitKey)
    (rested : Step.enabledUnits s d (Step.idleChecks s) = []) : enabledFixed s d' (Step.idleChecks s) = [] := by
  cases first : Step.firstBreadth s.queuedSignals with
  | some p =>
    exact absurd rested (Laws.Step.enabled_heads (Laws.Step.firstBreadth_mem (unit := p.1) (signal := p.2) first)).2.1
  | none =>
    unfold enabledFixed rootFirst
    rw [enabled_unsignalled first] at rested ⊢
    simp [rested, first]

/-- What `any_general` relates: the batch the general schedule says is draining is the other's, or none. -/
def Looser (m n : Metered) : Prop := SameBut m n ∧ (n.draining = m.draining ∨ n.draining = none)

theorem any_carries (hooks : Hooks) (ctx : Ctx) : Carries hooks (anySched ctx) (general ctx) Looser where
  same related := related.1
  body _ := rfl
  picks {m n e} related _ picked := by
    have member : e ∈ Step.enabledUnits m.state m.draining (Step.idleChecks m.state) := picked
    show e ∈ enabledFixed n.state n.draining (Step.idleChecks n.state)
    rw [related.1.state]
    refine List.mem_append_left _ ?_
    rcases related.2 with same | none_
    · rw [same]; exact member
    · rw [none_]; exact enabled_none member
  rest {m n} related rested := by
    show enabledFixed n.state n.draining (Step.idleChecks n.state) = []
    rw [related.1.state]
    exact rests_general _ rested
  unit {m n e key after} related _ _ _ := by
    refine ⟨related.1.charge _ _ _ _ _, ?_⟩
    show generalDrains e = (unitOf e).draining ∨ generalDrains e = none
    cases e with
    | signal unit => 
      show drainsFixed unit = some (Step.batchOf unit) ∨ drainsFixed unit = none
      unfold drainsFixed; split
      · exact .inr rfl
      · exact .inl rfl
    | token | idle => exact .inr rfl
  join related _ _ _ := ⟨related.1.charge _ _ _ _ _, .inl rfl⟩

/-- **Any order of the enabled units is a run of the general schedule.** -/
theorem any_general {hooks : Hooks} {ctx : Ctx} {m : Metered} {trace : List Action} {outcome : Except Failure (State × Step.RunLog)}
    (run : MRuns hooks (anySched ctx) m trace outcome) : MRuns hooks (general ctx) m trace outcome :=
  (any_carries hooks ctx).runs (m := m) (n := m) ⟨rfl, .inl rfl⟩ run

section Kernel

variable {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} {inv base : Program → State → Prop} {ctx : Ctx}

/-- What `kernel_general` relates: the kernel's run between two micro-steps, with every queued key a signal unit or a
group root, and the batch the general schedule says is draining whole. -/
structure Ordered (inv : Program → State → Prop) (ctx : Ctx) (m n : Metered) : Prop where
  same : SameBut m n
  holds : inv ctx.program m.state
  between : Laws.Step.Between m.state
  keyed : Keyed m.state
  whole : Whole m.state n.draining

theorem whole_none (s : State) : Whole s none := fun _ _ _ _ _ _ drained => by cases drained

/-- A move of the kernel's order is one micro-step of `Step.settle` (`Laws.Step.ClosureStep`), under the unit it logs. -/
theorem kernel_step {log : Step.RunLog} {state : State} {e : Step.Enabled} {key : UnitKey} {after : State} (running : state.status = .running)
    (picked : Laws.Step.Picked ctx log state e)
    (ran : Step.runEnabled hooks (Step.settleCtx ctx log state) e state = .ok (key, after)) :
    Laws.Step.ClosureStep hooks ctx log key state after ∧ ∀ unit next batch, e = .signal unit next batch → key = unit := by
  rw [Laws.Step.runEnabled_eq] at ran
  cases e with
  | signal unit next batch =>
    obtain ⟨left, stepped, same⟩ := Laws.Step.bind_ok ran
    cases same
    exact ⟨.signal running picked.2 stepped, fun _ _ _ named => by cases named; rfl⟩
  | token unit token =>
    obtain ⟨left, stepped, same⟩ := Laws.Step.bind_ok ran
    cases same
    exact ⟨.token running picked.1 picked.2 stepped, fun _ _ _ named => by cases named⟩
  | idle scope =>
    dsimp only at ran
    split at ran
    · cases ran
    · rename_i keyed
      obtain ⟨left, stepped, same⟩ := Laws.Step.bind_ok ran
      cases same
      exact ⟨.idle running picked.1 picked.2.1 picked.2.2 keyed stepped, fun _ _ _ named => by cases named⟩

theorem kernel_carries (contract : Laws.Step.HookContract hooks hookWrites inv) (phases : Laws.Step.ClosurePhases inv)
    (facts : Laws.Step.StateFacts) (pipeline : Laws.Step.PipelineKeeps hooks inv) (framing : Laws.Step.Framing hooks hookWrites base)
    (based : ∀ program s, inv program s → base program s) (ordered : ctx.program.options.branchSchedule = .orderInvariant)
    (fixed : ∀ log s, Step.settleCtx ctx log s = ctx) : Carries hooks (kernelSched ctx) (general ctx) (Ordered inv ctx) := by
  -- after a unit's micro-step, whatever batch the general schedule then drains is whole
  have after_ : ∀ {m n : Metered} {key : UnitKey} {after : State} {d d' : Option UnitKey} {round : List SlotKey}, Ordered inv ctx m n →
      Laws.Step.ClosureStep hooks ctx m.log key m.state after → (Keyed after → Whole after d') →
      Ordered inv ctx (m.charge key d round { after with reporting := [] }) (n.charge key d' round { after with reporting := [] }) := by
    intro m n key after d d' round related step whole
    have carried := Laws.Step.closureStep_carries contract phases facts pipeline framing based related.holds related.between step
    have keyed := (kernel_step_whole contract phases facts pipeline framing based related.holds related.between related.keyed step).1
    exact ⟨related.same.charge _ _ _ _ _, phases.unreport _ _ carried.1,
      ⟨carried.2.untabled, carried.2.seed, carried.2.seeded⟩, keyed, whole keyed⟩
  refine ⟨fun related => related.same, fun _ => fixed _ _, ?picks, ?rest, ?unit, ?join⟩
  case picks =>
    intro m n e related _ picked
    show e ∈ enabledFixed n.state n.draining (Step.idleChecks n.state)
    rw [related.same.state]
    cases e with
    | signal unit next batch =>
      obtain ⟨batched, first⟩ := picked
      subst batched
      exact picks_fixed related.whole first
    | token unit token =>
      obtain ⟨unsignalled, next⟩ := picked
      rw [Laws.Step.nextToken_orderInvariant ordered] at next
      refine List.mem_append_left _ ?_
      rw [enabled_unsignalled unsignalled]
      exact List.mem_append_left _
        (List.mem_map.mpr ⟨(unit, token), Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr (Laws.Step.earliest_mem next), rfl⟩)
    | idle scope =>
      obtain ⟨unsignalled, _, idle⟩ := picked
      rw [Laws.Step.idleScope?_eq, ← Laws.Step.idleChecks_eq] at idle
      refine List.mem_append_left _ ?_
      rw [enabled_unsignalled unsignalled]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨scope, Laws.Step.leastPosition_mem idle, rfl⟩)
  case rest =>
    intro m n related rested
    show enabledFixed n.state n.draining (Step.idleChecks n.state) = []
    rw [related.same.state]
    obtain ⟨unsignalled, untokened, unidle⟩ := rested
    rw [fixed] at unidle
    exact rests_general (d := none) _ (enabled_rested ordered unsignalled untokened unidle)
  case unit =>
    intro m n e key after related running picked ran
    obtain ⟨step, own⟩ := kernel_step running picked ran
    refine after_ related step fun _ => ?_
    cases e with
    | token | idle => exact whole_none _
    | signal unit next batch =>
      obtain rfl := own _ _ _ rfl
      exact (kernel_step_whole contract phases facts pipeline framing based related.holds related.between related.keyed step).2 _ picked.2
  case join =>
    intro m n slot later key after related running _ fired
    cases Laws.Step.fireJoin_ok fired with
    | intro fires keyed stepped => exact after_ related (.join running fires keyed stepped) fun _ => whole_none _

/-- **The kernel's own order is a run of the general schedule**, from a state between two micro-steps whose queued keys are
signal units and group roots, under the contracts the hooks already keep. -/
theorem kernel_general (contract : Laws.Step.HookContract hooks hookWrites inv) (phases : Laws.Step.ClosurePhases inv)
    (facts : Laws.Step.StateFacts) (pipeline : Laws.Step.PipelineKeeps hooks inv) (framing : Laws.Step.Framing hooks hookWrites base)
    (based : ∀ program s, inv program s → base program s) (ordered : ctx.program.options.branchSchedule = .orderInvariant)
    (fixed : ∀ log s, Step.settleCtx ctx log s = ctx) {m : Metered} (undrained : m.draining = none)
    (holds : inv ctx.program m.state) (between : Laws.Step.Between m.state) (keyed : Keyed m.state) {trace : List Action}
    {outcome : Except Failure (State × Step.RunLog)} (run : MRuns hooks (kernelSched ctx) m trace outcome) :
    MRuns hooks (general ctx) m trace outcome :=
  (kernel_carries contract phases facts pipeline framing based ordered fixed).runs (m := m) (n := m)
    ⟨rfl, holds, between, keyed, undrained ▸ whole_none _⟩ run

end Kernel

end Kernel.Proofs.Concurrency.Schedules
