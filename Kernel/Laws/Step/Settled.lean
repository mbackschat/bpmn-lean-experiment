module

public import Kernel.Laws.Step.OfferKept

/-! # Laws of the step function: the closure the indexes run is `Step.settle` (DC21)

`Step.settleIndexed` reads the closure's next token, next idle scope occurrence and next offer off the indexes its
settle record carries beside the run log (`TokenQueue`, `IdleRanked`, the arrivals' record, `OfferQueue`), and runs as
`Step.settle` from a state they cover (`settleIndexed_eq`), so `Step.settleFrom` commits what `Step.settle` commits
(`settleFrom_settle`, `running_settles`). Nothing executable imports this module.
-/

public section

namespace Kernel.Laws.Step

open Kernel Kernel.Step Kernel.Laws.State

section Walk

variable {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} {inv : Program → State → Prop} {base : Program → State → Prop}

/-- The closure's indexes cover a state as they cover it with its reach reports emptied, which none reads. -/
theorem indexes_unreport {ctx : Ctx} {log : RunLog} {queue : TokenQueue} {idle : IdleRanked} {runs : ParkedIndex}
    {state : State} (indexed : Indexed log queue state)
    (idled : IdleIndexed ctx.program.options.branchSchedule log idle state)
    (exact : RunsExact ctx.program.options.branchSchedule log runs state) :
    Indexed log queue { state with reporting := [] } ∧
      IdleIndexed ctx.program.options.branchSchedule log idle { state with reporting := [] } ∧
      RunsExact ctx.program.options.branchSchedule log runs { state with reporting := [] } :=
  ⟨⟨indexed.placed, indexed.covers, indexed.ran⟩, ⟨idled.covered.of_same rfl rfl, idled.journalled, idled.below, idled.distinct⟩,
    exact.unreport⟩

/-- `Step.settleIndexed` runs as `Step.settle` from a state that reports nothing and that the token schedule index, the
idle index, the settle record and the offer queue cover, between micro-steps that leave no running batch, for hooks that
keep `inv` and, beside it, queue no token outside the running batch, report what they may leave idle, the arrivals whose
parking they change and what a parked join's offer reads, and refuse offers only by what they read (`Framing`). -/
theorem settleIndexed_eq (contract : HookContract hooks hookWrites inv) (phases : ClosurePhases inv) (facts : StateFacts)
    (pipeline : PipelineKeeps hooks inv) (framing : Framing hooks hookWrites base)
    (based : ∀ program s, inv program s → base program s) {ctx : Ctx} :
    ∀ (fuel work : Nat) (log : RunLog) (round : List SlotKey) (queue : TokenQueue) (idle : IdleRanked)
      (runs : ParkedIndex) (offers : OfferQueue) (state : State),
      inv ctx.program state → Between state → state.batchSignals = [] → Unreported state → Indexed log queue state →
      IdleIndexed ctx.program.options.branchSchedule log idle state →
      RunsExact ctx.program.options.branchSchedule log runs state →
      Covered hooks (settleCtx ctx log state) log state offers →
      settleIndexed hooks ctx fuel work log round queue idle runs offers state =
        settle hooks ctx fuel work log round state :=
  fun fuel work log round queue idle runs offers state holds between unbatched unreported indexed idled exact cover =>
    settleIndexed_eq_of (fun log queue idle runs offers state =>
        Unreported state ∧ ((inv ctx.program state ∧ Between state) ∧ state.batchSignals = []) ∧ Indexed log queue state ∧
        IdleIndexed ctx.program.options.branchSchedule log idle state ∧
        RunsExact ctx.program.options.branchSchedule log runs state ∧
        Covered hooks (settleCtx ctx log state) log state offers)
      (fun _ _ _ _ _ _ related => related.1)
      (fun _ _ _ _ _ _ related => related.2.2.2.2.1.agree)
      (fun _ _ _ _ _ _ related _ =>
        have read := nextIndexed_indexed (ctx := ctx)
          (framing.formed _ _ (based _ _ related.2.1.1.1)).distinct.scopesKeyed related.2.2.1 related.2.2.2.1
        ⟨read.1, related.1, related.2.1, read.2.1, read.2.2, related.2.2.2.2⟩)
      (fun _ _ _ _ _ _ related _ =>
        have read := idleIndexed_indexed (ctx := ctx) (framing.formed _ _ (based _ _ related.2.1.1.1))
          related.2.1.1.2 related.2.2.2.1
        ⟨read.1, related.1, related.2.1, related.2.2.1, read.2, related.2.2.2.2⟩)
      (fun _ _ _ _ _ _ related _ =>
        have read := readyIndexed_eq (hooks := hooks)
          (tagged_of_covers (framing.formed _ _ (based _ _ related.2.1.1.1)).parkedIndexed) rfl related.2.2.2.2.2
        ⟨read.1, related.1, related.2.1, related.2.2.1, related.2.2.2.1, related.2.2.2.2.1, read.2⟩)
      (fun _ _ _ _ _ _ _ _ related step =>
        have exact := closureStep_runsExact contract phases facts pipeline framing based related.2.1.1.1 related.2.1.1.2
          related.2.2.1 related.2.2.2.1 related.2.2.2.2.1 step
        have carried := closureStep_carries contract phases facts pipeline framing based related.2.1.1.1 related.2.1.1.2 step
        have unbatchedAfter := (closureStep_unbatched framing.queueUnbatched step).1
        have indexes := indexes_unreport
          (closureStep_indexed contract phases facts pipeline framing based related.2.1.1.1 related.2.1.1.2 related.2.2.1 step)
          (closureStep_idleIndexed contract phases facts pipeline framing based related.2.1.1.1 related.2.1.1.2
            related.2.2.1 related.2.2.2.1 step) exact
        have covers := closureStep_offersCover contract phases facts pipeline framing based related.2.1.1.1
          related.2.1.1.2 related.2.1.2 related.2.2.1 related.2.2.2.1 related.2.2.2.2.2 step
        ⟨rfl, ⟨⟨phases.unreport _ _ carried.1, carried.2.untabled, carried.2.seed, carried.2.seeded⟩, unbatchedAfter⟩, indexes.1, indexes.2.1,
          indexes.2.2, offersCover_unreport framing.offers
            (tagged_of_covers (framing.formed _ _ (based _ _ carried.1)).parkedIndexed) unbatchedAfter covers⟩)
      fuel work log round queue idle runs offers state
      ⟨unreported, ⟨⟨holds, between⟩, unbatched⟩, indexed, idled, exact, cover⟩

/-- A state between micro-steps that has run no unit holds no fresh position: every issue it tables is the issuer's
or a unit's that ran, and it tables none of the issuer's. -/
theorem untransitioned_logged {program : Program} {log : RunLog} {state : State} (facts : StateFacts)
    (formed : Laws.State.WellFormed program state) (between : Between state) (untransitioned : state.transitions = ∅) :
    (∀ w ∈ state.slots.parked, ∀ u i, w.occurrence.ordinal = .fresh u i → u ∈ log.positions) ∧
      ∀ id o, state.occurrence? id = some o → ∀ u i, o.position = .fresh u i → u ∈ log.positions := by
  have never : ∀ u i slot, state.issued[Issue.fresh u i]? = some slot → False := fun u i _ issued => by
    rcases formed.issuer.ran u i _ issued with ran | issuing
    · rw [untransitioned] at ran; simp at ran
    · rw [issuing, between.untabled i] at issued
      cases issued
  refine ⟨fun w member u i fresh => ?_, fun id o found u i fresh => ?_⟩
  · exact (never u i _ ((formed.settled.parked w member).1.2.2.2 u i fresh)).elim
  · obtain ⟨member, -⟩ := facts.found state id o found
    obtain ⟨slot, issued⟩ := formed.issued.occurrencePositions o member u i fresh
    exact (never u i _ issued).elim

/-- What `Step.settleFrom`'s offer queue needs of the state an input's closure begins from, under the context `ctx`: no
unit run, no running batch, and every join slot outside its offer seed refused (`Rested`). -/
abbrev Seeded (hooks : Hooks) (ctx : Ctx) (start : State) : Prop :=
  start.transitions = ∅ ∧ start.batchSignals = [] ∧ Covered hooks (settleCtx ctx {} start) {} start { pending := start.offerSeed }

/-- What `Step.settleFrom` commits after a closure's first micro-step, from a state that queued no token, ran no unit,
reported every idle scope occurrence and refuses every join slot outside its offer seed, is what `Step.settle` commits:
the indexes it builds cover the queue and the idle scope occurrences (`indexed_first`, `idleIndexed_first`), the offer
queue covers the state once it takes the unit's reports pending (`markReported_covers`), and `settleIndexed_eq` from the
state with the unit's reach reports emptied, which `Step.settle` empties first (`settle_unreport`). -/
theorem settleFrom_settle (contract : HookContract hooks hookWrites inv) (phases : ClosurePhases inv) (facts : StateFacts)
    (pipeline : PipelineKeeps hooks inv) (framing : Framing hooks hookWrites base)
    (based : ∀ program s, inv program s → base program s) {ctx : Ctx} {unit : UnitKey} {cause : Cause}
    {element : Option ElementId} {owner : ScopeOccurrenceId} {body : State → Outcome} {start moved : State}
    {fuel work : Nat} (holds : inv ctx.program start) (between : Between start)
    (unqueued : start.queuedTokens = ∅ ∧ start.transitions = ∅ ∧ Laws.State.IdleTracked start)
    (seeded : Seeded hooks ctx start)
    (byBody : ∀ {pick : Pick} (keep : Program → State → Prop), HookContract hooks hookWrites keep → BodyPhases keep pick →
      keep ctx.program { start with issuing := unit, issueNext := 0 } →
      ∀ next, body { start with issuing := unit, issueNext := 0 } = .ok next → keep ctx.program next)
    (stepped : microStep hooks ctx unit cause element owner body start = .ok moved) :
    settleFrom hooks ctx fuel work unit start moved = settle hooks ctx fuel work (RunLog.record {} unit) [] moved := by
  have movedHolds := microStep_carries contract phases pipeline framing based holds between byBody stepped
  rw [settleFrom_eq, ← settle_unreport]
  have queued := microStep_queued contract phases pipeline framing based holds between byBody stepped
  have formed := framing.formed _ _ (based _ _ holds)
  have exact := runsExact_first (schedule := ctx.program.options.branchSchedule) formed between unqueued.2.1
    (microStep_parked contract phases pipeline framing based holds between byBody stepped)
  have indexes := indexes_unreport (ctx := ctx) (indexed_first unqueued.1 queued)
    (idleIndexed_first unqueued.2.1 queued (framing.formed _ _ (based _ _ movedHolds.1)).distinct.scopesKeyed unqueued.2.2)
    exact
  have unbatchedAfter := (microStep_unbatched framing.queueUnbatched stepped).1
  have logged := untransitioned_logged (log := {}) facts formed between seeded.1
  have covers := markReported_covers framing.offers facts formed (framing.formed _ _ (based _ _ movedHolds.1))
    seeded.2.1 unbatchedAfter (by simp) logged.1 logged.2
    (microStep_parked contract phases pipeline framing based holds between byBody stepped)
    (microStep_reach contract phases pipeline framing based holds between byBody stepped) seeded.2.2
  exact settleIndexed_eq contract phases facts pipeline framing based _ _ _ _ _ _ _ _ _
    (phases.unreport _ _ movedHolds.1) ⟨movedHolds.2.untabled, movedHolds.2.seed, movedHolds.2.seeded⟩ unbatchedAfter rfl indexes.1
    indexes.2.1 indexes.2.2 (offersCover_unreport framing.offers
      (tagged_of_covers (framing.formed _ _ (based _ _ movedHolds.1)).parkedIndexed) unbatchedAfter covers)

/-- `Step.settleFrom` settles as `Step.settle` after an input's transition, from a state that keeps `inv`, queues no
token, reports every idle scope occurrence and refuses every join slot outside its offer seed: what a walk generic in its
hooks takes as a premise where it reads the closure through `Step.settle`. -/
abbrev SettlesFrom (hooks : Hooks) (inv : Program → State → Prop) : Prop :=
  ∀ (ctx : Ctx) (unit : UnitKey) (cause : Cause) (transition : State → Outcome) (start moved : State) (fuel work : Nat),
    RunsTransition hooks ctx transition → inv ctx.program start → Between start → Laws.State.InputStart start →
    start.queuedTokens = ∅ ∧ start.transitions = ∅ ∧ Laws.State.IdleTracked start → Seeded hooks ctx start →
    microStep hooks ctx unit cause none State.root transition start = .ok moved →
    settleFrom hooks ctx fuel work unit start moved = settle hooks ctx fuel work (RunLog.record {} unit) [] moved

theorem settlesFrom_of (contract : HookContract hooks hookWrites inv) (phases : ClosurePhases inv) (facts : StateFacts)
    (pipeline : PipelineKeeps hooks inv) (framing : Framing hooks hookWrites base)
    (based : ∀ program s, inv program s → base program s) : SettlesFrom hooks inv :=
  fun _ _ _ _ _ _ _ _ runs holds between first unqueued seeded stepped =>
    settleFrom_settle contract phases facts pipeline framing based holds between unqueued seeded
      (fun _ keeps keepPhases kept _ transitioned => transition_keeps keeps keepPhases runs kept first transitioned) stepped

/-- What a committed state keeps for the next closure's offer queue: no running batch of signals or tokens, and, while
the instance runs,
every join slot outside its offer seed refused under every context of `program` (`State.offerSeed`), as its closure's
last read refused it and the commit moved nothing that read reads at a scope occurrence outside the seed. -/
@[expose] def Rested (hooks : Hooks) (program : Program) (s : State) : Prop :=
  s.batchSignals = [] ∧ s.batchTokens = [] ∧ (s.status = .running → ∀ ctx : Ctx, ctx.program = program → ∀ slot ∈ joinSlots s,
    slot.scope ∉ s.offerSeed → offerSlot hooks (settleCtx ctx {} s) s slot = .ok none)

/-- A state an input may start from: well-formed under the program it runs, committed and rested, which every committed
input reads of its before-state beside a lane's own invariant and leaves of its after-state
(`Kernel.Proofs.State.StepKeepsWellFormed`). Not a clause of `WellFormed`: a closure's intermediate states, which every
State primitive keeps well-formed, are neither committed nor rested. -/
structure AtRest (hooks : Hooks) (program : Program) (s : State) : Prop where
  formed : Laws.State.WellFormed program s
  committed : Laws.State.Committed s
  rested : Rested hooks program s

/-- **A join slot's refused offer carries to every state that reads alike at its scope occurrence**: the offered
arrival (`PickAgree`), the reach and resume entries (`OfferAgree`), and a record of the offered arrival's occurrence
there of its incoming flow and scope occurrence, under a context of the same program, between unbatched states, for an
offer-stable hook. The records themselves may differ, as a commit renames what they name. -/
theorem offerSlot_transport {hooks : Hooks} (stable : OfferStable hooks) {ctx ctx' : Ctx} {s t : State} {slot : SlotKey}
    (agree : PickAgree ctx ctx' s t slot.scope) (unbatched : s.batchSignals = []) (unbatchedT : t.batchSignals = [])
    (keys : ∀ occurrence ∈ s.occurrences, occurrence.id.scope = occurrence.scope)
    (records : ∀ id o, id.scope = slot.scope → s.slots.parkedMap.contains id = true → s.occurrence? id = some o →
      ∃ o', t.occurrence? id = some o' ∧ o'.incoming = o.incoming ∧ o'.scope = o.scope)
    (offer : Laws.State.OfferAgree s t slot.scope slot.scope)
    (refused : offerSlot hooks ctx s slot = .ok none) : offerSlot hooks ctx' t slot = .ok none := by
  have pickT := slotPick_congr agree
  cases picked : slotPick ctx s slot with
  | none => exact offerSlot_none (pickT.trans picked)
  | some w =>
    have refusedW : offerParked hooks ctx s w [w] = .ok none := offerSlot_some picked ▸ refused
    rw [slotPick_def] at picked
    obtain ⟨wParked, wScope⟩ := mem_slotCandidates_scope agree.tagged (slotOffer_mem picked)
    obtain ⟨o, found⟩ := offerParked_found refusedW
    have named := occurrence_id found
    have contains := contains_of_parked wParked
    obtain ⟨o', foundT, incoming, sameScope⟩ := records w.occurrence o wScope contains found
    have scope : o.scope = slot.scope := by
      rw [← keys o (occurrence?_some found).1, named, wScope]
    have parkedT : t.slots.parkedMap.contains o'.id = true := by
      rw [occurrence_id foundT, Std.ExtTreeMap.contains_eq_isSome_getElem?, ← agree.parked _ wScope,
        ← Std.ExtTreeMap.contains_eq_isSome_getElem?]
      exact contains
    rw [offerSlot_some (pickT.trans (by rw [slotPick_def]; exact picked))]
    exact offerParked_refused_congr stable agree.program unbatched unbatchedT found foundT incoming
      (by rw [sameScope, scope]; exact offer) (named ▸ contains) parkedT refusedW

/-- The state an input's closure begins from, a committed state with its per-input record emptied and its clock
advanced, gives `Step.settleFrom`'s offer queue what it needs when the committed state is rested, for an offer-stable
hook: neither the emptying nor the clock moves what a join slot's offer reads. -/
theorem rested_seeded {hooks : Hooks} (stable : OfferStable hooks) {program : Program} {ctx : Ctx} {before start : State}
    {at? : Option Nat} (same : ctx.program = program) (tagged : Tagged before.slots.parkedIndex)
    (keys : ∀ occurrence ∈ before.occurrences, occurrence.id.scope = occurrence.scope) (running : before.status = .running)
    (rested : Rested hooks program before)
    (clocked : advanceClock at? { before with journal := [], intents := [], transitions := ∅, offerRounds := ∅, outboxes := ∅, draft := {}, writes := [], completionBase := before.nextOrder } = .ok start) :
    Seeded hooks ctx start := by
  have frame : start.slots = before.slots ∧ start.occurrenceMap = before.occurrenceMap ∧ start.reachIn = before.reachIn := by
    rcases advanceClock_ok clocked with rfl | ⟨_, rfl⟩ <;> exact ⟨rfl, rfl, rfl⟩
  have reset : start.batchSignals = before.batchSignals ∧ start.offerSeed = before.offerSeed ∧ start.transitions = ∅ := by
    rcases advanceClock_ok clocked with rfl | ⟨_, rfl⟩ <;> exact ⟨rfl, rfl, rfl⟩
  obtain ⟨slots, records, reach⟩ := frame
  obtain ⟨batch, seed, transitions⟩ := reset
  have joins : ∀ slot, slot ∈ joinSlots start ↔ slot ∈ joinSlots before := fun slot => by
    rw [mem_joinSlots_iff (slots ▸ tagged), mem_joinSlots_iff tagged,
      scopeSlots_congr tagged (slots ▸ tagged) (fun _ _ => by rw [slots])]
  refine ⟨transitions, batch.trans rested.1, fun slot inside unseeded _ => ?_, fun slot p dirty => by simp at dirty⟩
  rw [seed] at unseeded
  exact offerSlot_transport (ctx := settleCtx ctx {} before) (ctx' := settleCtx ctx {} start) stable
    ⟨rfl, tagged, slots ▸ tagged, fun _ _ => by rw [slots], fun _ _ => by simp only [runsOf_slots {} slots],
      fun _ _ => by rw [slots],
      fun _ _ _ _ _ _ => by rw [Laws.Hooks.positionLe_eq, Laws.Hooks.positionLe_eq]⟩ rested.1 (batch.trans rested.1) keys
    (fun _ o _ _ found => ⟨o, by simp only [Laws.State.occurrence?_def] at found ⊢; rw [records]; exact found, rfl, rfl⟩)
    ⟨by rw [reach], by rw [slots]⟩ (rested.2.2 running ctx same slot ((joins slot).mp inside) unseeded)

/-- A running input starts its first work from the reset state (`Laws.State.InputStart`): a committed state queues
nothing, a rested one batches nothing, and the reset clears the transitions and the draft. -/
theorem reset_inputStart {program : Program} {before start : State} {at? : Option Nat} (committed : Laws.State.Committed before)
    (rested : Rested hooks program before)
    (clocked : advanceClock at? { before with journal := [], intents := [], transitions := ∅, offerRounds := ∅, outboxes := ∅, draft := {}, writes := [], completionBase := before.nextOrder } = .ok start) :
    Laws.State.InputStart start := by
  rcases advanceClock_ok clocked with rfl | ⟨_, rfl⟩ <;>
    exact ⟨rested.1, by simp [committed.unsignalled], by simp [committed.unqueued], by simp, rfl, committed.issued⟩

/-- `Step.step` on a running instance settles in a state that keeps `inv` of the program it runs, whose journal and
intents ordered by the run log (`Step.orderJournal`) are the committed state's, for hooks that keep their contract,
from a committed, rested before-state whose input start keeps it. It needs no `Phases.runOrder`, so an invariant of the
closure's keyed content holds there. -/
theorem running_settles (contract : HookContract hooks hookWrites inv) (phases : ClosurePhases inv) (facts : StateFacts)
    (pipeline : PipelineKeeps hooks inv) (framing : Framing hooks hookWrites base)
    (based : ∀ program s, inv program s → base program s) {program : Program} {before : State} {input : Input}
    {after : State} (committed : Laws.State.Committed before) (rested : Rested hooks program before)
    (holds : inv program { before with journal := [], intents := [], transitions := ∅, offerRounds := ∅, outboxes := ∅, draft := {}, writes := [], completionBase := before.nextOrder })
    (ran : step hooks program (some before) input = .ok after) :
    ∃ (start : State) (settled : State × RunLog), (inv program settled.1 ∧ Between settled.1) ∧
      orderJournal program.options.branchSchedule start (.ok settled) = .ok after := by
  rcases step_ok ran with ⟨_, _, fresh, _⟩ | ⟨_, _, runs, ran⟩
  · simp at fresh
  · obtain ⟨state, start, moved, rest⟩ := onRunning_ok ran
    obtain ⟨settled, present, running, rest⟩ := rest
    obtain ⟨clocked, stepped, settling, made⟩ := rest
    obtain rfl := Option.some.inj present
    have entered : inv (inputCtx hooks program (some before) input).program
        { before with journal := [], intents := [], transitions := ∅, offerRounds := ∅, outboxes := ∅, draft := {}, writes := [], completionBase := before.nextOrder } := by
      rw [inputCtx_program]
      exact holds
    have started := advanceClock_keeps phases.toBodyPhases entered clocked
    have between := advanceClock_between (reset_between committed) clocked
    have first := reset_inputStart committed rested clocked
    have seeded := rested_seeded (before := before) framing.offers (inputCtx_program (hooks := hooks) (before := some before) (input := input))
      (tagged_of_covers (framing.formed _ _ (based _ _ holds)).parkedIndexed) committed.keyed running rested clocked
    rw [settleFrom_settle contract phases facts pipeline framing based started between (reset_unqueued committed clocked)
      seeded (fun _ keeps keepPhases kept _ transitioned => transition_keeps keeps keepPhases runs kept first transitioned) stepped]
      at settling
    have done := input_carries contract phases facts pipeline framing based runs started between first stepped settling
    rw [inputCtx_program] at done made
    exact ⟨start, settled, done, made⟩

end Walk

end Kernel.Laws.Step
