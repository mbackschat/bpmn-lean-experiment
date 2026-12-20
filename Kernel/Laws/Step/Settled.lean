module

public import Kernel.Laws.Step.Indexed
public import Kernel.Laws.Step.OfferQueue
public import Kernel.Laws.Step.OfferCongr

/-! # Laws of the step function: the closure the indexes run is `Step.settle` (DC21)

`Step.settleIndexed` reads the closure's next token, next idle scope occurrence and next offer off the indexes its
settle record carries beside the run log (`TokenQueue`, `IdleRanked`, the arrivals' record, `OfferQueue`), and runs as
`Step.settle` from a state they cover (`settleIndexed_eq`), so `Step.settleFrom` commits what `Step.settle` commits
(`settleFrom_settle`, `running_settles`). Nothing executable imports this module.
-/

public section

/-! ## Laws of the step function: the offer queue across a closure micro-step (DC21)

A closure micro-step leaves every scope occurrence where the state parked an arrival as it was, or reports it: its
arrivals under its unit (`ParkedSince`) and its reach entries, parked records and compensation resumes in the reach
reports (`ReachSince`). A scope occurrence it did not report reads alike before and after (`slotsAgree_step`), its places
included, since the unit is new to the run log and every fresh position the state holds is a unit's that ran. So the
queue `OfferQueue.markReported` leaves pending the reported scope occurrences and keeps covering the state
(`markReported_covers`, `closureStep_offersCover`): a slot it neither
holds nor has pending was refused before and is refused again, for an offer-stable hook (`Framing.offers`).
-/

namespace Kernel.Laws.Step

open Kernel Kernel.Step Kernel.Laws.State

/-- What a micro-step of the unit `unit` leaves of what a parked join's offer reads beside the arrivals (DC21): at
every scope occurrence where `state` parked an arrival, `after` agrees with it, reports it, or reports a parking change
there under `unit`. -/
def ReachSince (unit : UnitKey) (state after : State) : Prop :=
  ∀ x, (∃ w ∈ state.slots.parked, w.occurrence.scope = x) →
    ReachAgree state after x ∨ x ∈ after.reporting ∨
      ∃ w ∈ after.slots.parkedBy.getD unit [], w.occurrence.scope = x

/-- The scope occurrences `OfferQueue.markReported` leaves pending after a micro-step of `unit` to `after`: those it
reported, among them every one whose resumes it moved, which a parked join's offer reads (`offerParked_refused_congr`),
and those where it parked under `unit`. -/
def reportedScopes (unit : UnitKey) (after : State) : List ScopeOccurrenceId :=
  after.reporting ++ (after.slots.parkedBy.getD unit []).map (·.occurrence.scope)

section Walk

variable {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} {inv : Program → State → Prop} {base : Program → State → Prop}

/-- A conclusion from a state the hooks framed since the body began at `state` leaves what `ReachSince` says: the
journal and the hooks it runs keep what the body reported (`Laws.State.Reported`), and queueing the batch reports what
it unmarks (`Framing.queueReach`). -/
theorem conclude_reach (framing : Framing hooks hookWrites base) {ctx : Ctx} {unit : UnitKey} {cause : Cause}
    {element : Option ElementId} {owner : ScopeOccurrenceId} {state mid after : State}
    (framedMid : Framed base { state with issuing := unit, issueNext := 0 } ctx.program mid)
    (unrun : state.transitions.contains unit = false)
    (concluded : conclude hooks ctx unit cause element owner mid = .ok after) : ReachSince unit state after := by
  obtain ⟨folded, written, grouped, ⟨fold, writing, _, rfl⟩⟩ := conclude_ok concluded
  obtain ⟨based', ⟨transitions, _⟩, -, ⟨-, ⟨parkedMid, reachMid⟩⟩⟩ :=
    notified_keeps (P := Framed base _ ctx.program) (fun _ _ _ kept ran => (framing.contract _).cancelled _ _ _ _ kept ran)
      (fun _ _ _ kept ran => ((framing.contract _).processListen _ _ _ _ _ kept ran).1) framedMid fold
  have fresh : folded.transitions.contains unit = false := by rw [transitions]; exact unrun
  let transition : Transition := folded.draft.transition cause element owner
  have journalledBase := framing.phases.journal _ folded unit transition based' (Laws.State.getElem?_of_contains fresh)
    (by simp [transition]) (by simp [transition])
  have framedWritten := framing.written journalledBase writing
  obtain ⟨_, -, -, ⟨-, ⟨parkedWritten, reachWritten⟩⟩⟩ := framedWritten
  have parkedKept : ParkedReported { state with issuing := unit, issueNext := 0 }
      { folded with transitions := folded.transitions.insert unit transition, offerRounds := folded.offerCounted unit, draft := {}, writes := [] } :=
    parkedMid.kept rfl (.same rfl rfl)
  have reachKept : ReachReported { state with issuing := unit, issueNext := 0 }
      { folded with transitions := folded.transitions.insert unit transition, offerRounds := folded.offerCounted unit, draft := {}, writes := [] } :=
    reachMid
  obtain ⟨-, -, local_⟩ := framing.queueReach _ _ unit grouped
    ⟨parkedKept.trans parkedWritten, reachKept.trans parkedKept reachWritten parkedWritten⟩
  exact local_

/-- A closure micro-step leaves what `ReachSince` says. -/
theorem closureStep_reach (contract : HookContract hooks hookWrites inv) (phases : ClosurePhases inv) (facts : StateFacts)
    (pipeline : PipelineKeeps hooks inv) (framing : Framing hooks hookWrites base)
    (based : ∀ program s, inv program s → base program s) {ctx : Ctx} {log : RunLog} {unit : UnitKey}
    {state after : State} (holds : inv ctx.program state) (between : Between state)
    (step : ClosureStep hooks ctx log unit state after) : ReachSince unit state after := by
  obtain ⟨unrun, unseeded⟩ := closureStep_fresh step
  have framed : Framed base { state with issuing := unit, issueNext := 0 } ctx.program
      { state with issuing := unit, issueNext := 0 } :=
    ⟨framing.phases.enterUnit _ _ _ (based _ _ holds) unrun unseeded between, ⟨rfl, rfl⟩,
      .refl _, .refl _, .refl _⟩
  obtain ⟨mid, _, _, ⟨_, ⟨_, framedMid⟩, concluded⟩⟩ := closureStep_concludes contract phases.toBodyPhases pipeline
    (framing.contract _) (framing.body _) (framing.pipeline _) facts
    (phases.enterUnit _ _ _ holds unrun unseeded between) framed step
  exact conclude_reach (ctx := settleCtx ctx log state) framing framedMid unrun concluded

/-- A micro-step whose body keeps every invariant its hooks and phases keep leaves what `ReachSince` says. -/
theorem microStep_reach (contract : HookContract hooks hookWrites inv) (phases : ClosurePhases inv)
    (pipeline : PipelineKeeps hooks inv) (framing : Framing hooks hookWrites base) (based : ∀ program s, inv program s → base program s)
    {ctx : Ctx} {unit : UnitKey} {cause : Cause} {element : Option ElementId} {owner : ScopeOccurrenceId}
    {body : State → Outcome} {state after : State} (holds : inv ctx.program state) (between : Between state)
    (byBody : ∀ {pick : Pick} (keep : Program → State → Prop), HookContract hooks hookWrites keep → BodyPhases keep pick →
      keep ctx.program { state with issuing := unit, issueNext := 0 } →
      ∀ next, body { state with issuing := unit, issueNext := 0 } = .ok next → keep ctx.program next)
    (ran : microStep hooks ctx unit cause element owner body state = .ok after) : ReachSince unit state after := by
  obtain ⟨unrun, unseeded, -⟩ := microStep_ok ran
  have entered := phases.enterUnit _ _ _ holds unrun unseeded between
  have framed : Framed base { state with issuing := unit, issueNext := 0 } ctx.program
      { state with issuing := unit, issueNext := 0 } :=
    ⟨framing.phases.enterUnit _ _ _ (based _ _ holds) unrun unseeded between, ⟨rfl, rfl⟩,
      .refl _, .refl _, .refl _⟩
  obtain ⟨mid, ⟨_, framedMid⟩, concluded⟩ := microStep_concludes phases.toBodyPhases pipeline (framing.body _)
    (framing.pipeline _) (fun next ran => ⟨byBody _ contract phases.toBodyPhases entered next ran,
      byBody _ (framing.contract _) (framing.body _) framed next ran⟩) ran
  exact conclude_reach framing framedMid unrun concluded

end Walk

/-- An arrival in a scope occurrence a micro-step did not report is parked after it as before. -/
theorem parked_unreported {unit : UnitKey} {state after : State} (since : ParkedSince unit state after)
    {x : ScopeOccurrenceId} (unreported : x ∉ reportedScopes unit after) :
    ∀ w : Parked, w.occurrence.scope = x → (w ∈ after.slots.parked ↔ w ∈ state.slots.parked) := fun w scope => by
  obtain ⟨-, local_⟩ := since
  rcases local_ w with same | reported
  · exact same
  · exact absurd (by simp only [reportedScopes, List.mem_append]; exact .inr (List.mem_map.mpr ⟨w, reported, scope⟩)) unreported

/-- A scope occurrence a micro-step did not report, where the state parked an arrival, reads alike. -/
theorem reach_unreported {unit : UnitKey} {state after : State} (since : ReachSince unit state after)
    {x : ScopeOccurrenceId} (unreported : x ∉ reportedScopes unit after)
    (held : ∃ w ∈ state.slots.parked, w.occurrence.scope = x) : ReachAgree state after x := by
  simp only [reportedScopes, List.mem_append, not_or] at unreported
  rcases since x held with agree | reported | ⟨w, reportedW, scope⟩
  · exact agree
  · exact absurd reported unreported.1
  · exact absurd (List.mem_map.mpr ⟨w, reportedW, scope⟩) unreported.2

/-- A scope occurrence holding no resume reads none. -/
theorem resumes_unreported {m : ReachIndex} {x : ScopeOccurrenceId} (absent : x ∉ m.keys) : m.getD x ∅ = ∅ := by
  rw [Std.ExtTreeMap.getD_eq_fallback (fun inside => absent (Std.ExtTreeMap.mem_keys.mpr inside))]

/-- The parked map reads alike at a scope occurrence whose arrivals two states hold alike. -/
theorem parkedMap_agree {s t : State} {x : ScopeOccurrenceId}
    (same : ∀ w : Parked, w.occurrence.scope = x → (w ∈ t.slots.parked ↔ w ∈ s.slots.parked)) :
    ∀ id : OccurrenceId, id.scope = x → s.slots.parkedMap[id]? = t.slots.parkedMap[id]? := fun id scope => by
  cases hs : s.slots.parkedMap[id]? with
  | none =>
    cases ht : t.slots.parkedMap[id]? with
    | none => rfl
    | some flow =>
      have back := mem_parkedList.mp ((same { occurrence := id, flow } scope).mp (mem_parkedList.mpr ht))
      rw [hs] at back
      cases back
  | some flow => exact (mem_parkedList.mp ((same { occurrence := id, flow } scope).mpr (mem_parkedList.mpr hs))).symm

/-- A run log that records a unit new to it keeps the position of every unit it recorded. -/
theorem runPosition_kept {log : RunLog} {unit key : UnitKey} (unlogged : unit ∉ log.positions)
    (old : key ∈ log.positions) : (log.record unit).runPosition key = log.runPosition key := by
  have apart : key ≠ unit := fun same => unlogged (same ▸ old)
  rw [runPosition_record log unit key (.inr old), ite_eq_right_iff.mpr fun same => absurd same apart]

/-- Positions of units the log recorded compare alike once it records a unit new to it. -/
theorem notAfter_record {schedule : BranchSchedule} {log : RunLog} {unit : UnitKey} (unlogged : unit ∉ log.positions)
    {p q : Issue} (lp : ∀ u i, p = .fresh u i → u ∈ log.positions) (lq : ∀ u i, q = .fresh u i → u ∈ log.positions) :
    Issue.notAfter (issuerOrder schedule (log.record unit)) p q = Issue.notAfter (issuerOrder schedule log) p q := by
  cases schedule with
  | orderInvariant => rw [Laws.Step.issuerOrder_orderInvariant, Laws.Step.issuerOrder_orderInvariant]
  | declarationDepthFirst =>
    cases p with
    | committed a => cases q <;> simp only [Laws.State.notAfter_committed, Laws.State.notAfter_committed_fresh]
    | fresh u i =>
      cases q with
      | committed b => simp only [Laws.State.notAfter_fresh_committed]
      | fresh v j =>
        simp only [Laws.State.notAfter_fresh_fresh, Laws.Step.issuerOrder_declarationDepthFirst, compareLex, compareOn, orderKey_fst,
          runPosition_kept unlogged (lp u i rfl), runPosition_kept unlogged (lq v j rfl)]

/-- Between micro-steps every fresh position of an occurrence record of a well-formed state is a unit's the log
recorded, as `IdleIndexed.logged` says of a scope occurrence's. -/
theorem IdleIndexed.recordLogged {schedule : BranchSchedule} {log : RunLog} {idle : IdleRanked} {state : State}
    {program : Program} (indexed : IdleIndexed schedule log idle state) (formed : Laws.State.WellFormed program state)
    (between : Between state) (facts : StateFacts) :
    ∀ id o, state.occurrence? id = some o → ∀ u i, o.position = .fresh u i → u ∈ log.positions :=
  fun id o found u i fresh => by
    obtain ⟨member, -⟩ := facts.found state id o found
    obtain ⟨slot, issued⟩ := formed.issued.occurrencePositions o member u i fresh
    rcases formed.issuer.ran u i _ issued with ran | issuing
    · exact indexed.journalled u ran
    · rw [issuing, between.untabled i] at issued
      cases issued

/-- A join slot's order position is fresh only under a unit the log recorded. -/
theorem slotPosition_logged {ctx : Ctx} {log : RunLog} {state : State} {slot : SlotKey}
    (parked : ∀ w ∈ state.slots.parked, ∀ u i, w.occurrence.ordinal = .fresh u i → u ∈ log.positions)
    (records : ∀ id o, state.occurrence? id = some o → ∀ u i, o.position = .fresh u i → u ∈ log.positions) :
    ∀ u i, slotPosition ctx state slot = .fresh u i → u ∈ log.positions := fun u i fresh => by
  rw [slotPosition_def] at fresh
  cases least : Parked.leastBy ctx.positionLe (slotCandidates ctx state slot) with
  | none => rw [least] at fresh; cases fresh
  | some w =>
    rw [least] at fresh
    simp only [Option.map_some, Option.getD_some, parkedPosition_def] at fresh
    have member := mem_slotCandidates (leastBy_mem least)
    cases found : state.occurrence? w.occurrence with
    | none =>
      rw [found] at fresh
      exact parked w member u i fresh
    | some o =>
      rw [found] at fresh
      exact records _ o found u i fresh

/-- A scope occurrence a closure micro-step reported nothing of reads alike before it and after it (`SlotsAgree`), under
the contexts the closure gives the units' bodies. -/
theorem slotsAgree_step {ctx : Ctx} {log : RunLog} {unit : UnitKey} {state after : State} {program program' : Program}
    (formed : Laws.State.WellFormed program state) (formedAfter : Laws.State.WellFormed program' after)
    (unlogged : unit ∉ log.positions)
    (logged : ∀ w ∈ state.slots.parked, ∀ u i, w.occurrence.ordinal = .fresh u i → u ∈ log.positions)
    (parkedSince : ParkedSince unit state after) (reachSince : ReachSince unit state after)
    {x : ScopeOccurrenceId} (unreported : x ∉ reportedScopes unit after) :
    SlotsAgree (settleCtx ctx log state) (settleCtx ctx (log.record unit) after) state after x := by
  have same := parked_unreported parkedSince unreported
  refine ⟨⟨rfl, tagged_of_covers formed.parkedIndexed, tagged_of_covers formedAfter.parkedIndexed,
    fun p scope => ?_, fun p scope => ?_, parkedMap_agree same, fun a aIn b bIn _ _ => ?_⟩,
    fun id scope contains => ?_⟩
  · rw [formed.parkedIndexed p, formedAfter.parkedIndexed p]
    constructor
    · rintro ⟨w, member, rfl⟩
      exact ⟨w, (same w (by simpa only [Laws.State.ofArrival_scope] using scope)).mpr member, rfl⟩
    · rintro ⟨w, member, rfl⟩
      exact ⟨w, (same w (by simpa only [Laws.State.ofArrival_scope] using scope)).mp member, rfl⟩
  · show ((scheduledRuns ctx.program.options.branchSchedule (runsOf log state))[p]?).isSome = true ↔
      ((scheduledRuns ctx.program.options.branchSchedule (runsOf (log.record unit) after))[p]?).isSome = true
    cases ctx.program.options.branchSchedule with
    | orderInvariant => simp only [Laws.Step.scheduledRuns_orderInvariant]
    | declarationDepthFirst =>
      simp only [Laws.Step.scheduledRuns_declarationDepthFirst]
      rw [mem_runsOf, mem_runsOf]
      constructor
      · rintro ⟨w, member, fresh, rfl⟩
        exact ⟨w, (same w (by simpa only [Laws.State.ofArrival_scope] using scope)).mpr member, fresh, by rw [parkedRank_record unlogged (logged w member)]⟩
      · rintro ⟨w, member, fresh, rfl⟩
        have old := (same w (by simpa only [Laws.State.ofArrival_scope] using scope)).mp member
        exact ⟨w, old, fresh, by rw [parkedRank_record unlogged (logged w old)]⟩
  · simp only [Laws.Hooks.positionLe_eq]
    exact notAfter_record unlogged (logged a aIn) (logged b bIn)
  · obtain ⟨w, member, rfl⟩ := parked_of_contains contains
    exact (reach_unreported reachSince unreported ⟨w, member, scope⟩).2.1 _ scope contains

section Walk

variable {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} {inv : Program → State → Prop} {base : Program → State → Prop}

/-- A state that parks nothing has no join slot. -/
theorem joinSlots_unparked {program : Program} {s : State} (formed : Laws.State.WellFormed program s)
    (empty : s.slots.parkedMap.isEmpty = true) {slot : SlotKey} (inside : slot ∈ joinSlots s) : False := by
  obtain ⟨p, member, -⟩ := (mem_joinScopes (tagged_of_covers formed.parkedIndexed)).mp (mem_joinSlots.mp inside).1
  obtain ⟨w, wIn, -⟩ := (formed.parkedIndexed p).mp member
  have contains := contains_of_parked wIn
  rw [Std.ExtTreeMap.isEmpty_iff.mp empty] at contains
  simp at contains

/-- **A micro-step keeps the offer queue covering the state** once the queue takes pending the scope occurrences the
micro-step reported (`OfferQueue.markReported`), from a state whose fresh positions are units' the log recorded, the unit
new to it: a slot it holds keeps its place, read alike, unless pending, and one it neither holds nor has pending was
refused and is refused again, for an offer-stable hook. -/
theorem markReported_covers {hooks : Hooks} (stable : OfferStable hooks) (facts : StateFacts) {program program' : Program}
    {ctx : Ctx} {log : RunLog} {unit : UnitKey} {state after : State} {offers : OfferQueue}
    (formed : Laws.State.WellFormed program state) (formedAfter : Laws.State.WellFormed program' after)
    (unbatched : state.batchSignals = []) (unbatchedAfter : after.batchSignals = []) (unlogged : unit ∉ log.positions)
    (logged : ∀ w ∈ state.slots.parked, ∀ u i, w.occurrence.ordinal = .fresh u i → u ∈ log.positions)
    (recordsLogged : ∀ id o, state.occurrence? id = some o → ∀ u i, o.position = .fresh u i → u ∈ log.positions)
    (parkedSince : ParkedSince unit state after) (reachSince : ReachSince unit state after)
    (covered : Covered hooks (settleCtx ctx log state) log state offers) :
    Covered hooks (settleCtx ctx (log.record unit) after) (log.record unit) after (offers.markReported unit after) := by
  have tagged := tagged_of_covers formed.parkedIndexed
  have taggedAfter := tagged_of_covers formedAfter.parkedIndexed
  have agreeAt := fun x (unreported : x ∉ reportedScopes unit after) =>
    slotsAgree_step (ctx := ctx) formed formedAfter unlogged logged parkedSince reachSince unreported
  have joinIff : ∀ slot : SlotKey, slot.scope ∉ reportedScopes unit after →
      (slot ∈ joinSlots after ↔ slot ∈ joinSlots state) := fun slot unreported => by
    rw [mem_joinSlots_iff tagged, mem_joinSlots_iff taggedAfter,
      scopeSlots_congr tagged taggedAfter (agreeAt _ unreported).index]
  rw [markReported_eq]
  split
  · rename_i empty
    refine ⟨fun slot inside => absurd inside fun inside => joinSlots_unparked formedAfter empty inside,
      fun slot p dirty => ?_⟩
    obtain ⟨named, inside, _⟩ := covered.placed slot p dirty
    exact ⟨named, inside, fun join => absurd join fun join => joinSlots_unparked formedAfter empty join⟩
  have split : ∀ x, x ∉ reportedScopes unit after ++ offers.pending →
      x ∉ reportedScopes unit after ∧ x ∉ offers.pending := fun x outside =>
    ⟨fun reported => outside (List.mem_append_left _ reported), fun pending => outside (List.mem_append_right _ pending)⟩
  refine ⟨fun slot inside unpending unmarked => ?_, fun slot p dirty => ?_⟩
  · obtain ⟨unreported, unpendingOld⟩ := split _ unpending
    have agree := agreeAt _ unreported
    have before := covered.refused slot ((joinIff slot unreported).mp inside) unpendingOld unmarked
    have pickAfter := slotPick_congr agree.toPickAgree
    cases picked : slotPick (settleCtx ctx log state) state slot with
    | none => exact offerSlot_none (pickAfter.trans picked)
    | some w =>
      have refused : offerParked hooks (settleCtx ctx log state) state w [w] = .ok none := offerSlot_some picked ▸ before
      rw [offerSlot_some (pickAfter.trans picked)]
      rw [slotPick_def] at picked
      obtain ⟨wParked, wScope⟩ := mem_slotCandidates_scope tagged (slotOffer_mem picked)
      have wAfter := (parked_unreported parkedSince unreported w wScope).mpr wParked
      obtain ⟨o, foundS⟩ := offerParked_found refused
      have named := occurrence_id foundS
      have records := agree.records w.occurrence wScope (contains_of_parked wParked)
      have foundT : after.occurrence? w.occurrence = some o := by
        simp only [Laws.State.occurrence?_def] at foundS ⊢
        rw [← records]
        exact foundS
      have inScope : o.scope = slot.scope := by
        have keyed := formed.owned.occurrenceKeys o (facts.found state _ o foundS).1
        rw [← keyed, named, wScope]
      have reach := reach_unreported reachSince unreported ⟨w, wParked, wScope⟩
      exact offerParked_refused_congr (ctx := settleCtx ctx log state) (ctx' := settleCtx ctx (log.record unit) after)
        stable rfl unbatched unbatchedAfter foundS foundT rfl
        ⟨by rw [inScope]; exact reach.1,
          by rw [inScope]; exact reach.2.2⟩
        (named ▸ contains_of_parked wParked) (named ▸ contains_of_parked wAfter) refused
  · obtain ⟨named, inside, placed⟩ := covered.placed slot p dirty
    refine ⟨named, inside, fun join unpending => ?_⟩
    obtain ⟨unreported, unpendingOld⟩ := split _ unpending
    have agree := agreeAt _ unreported
    rw [placed ((joinIff slot unreported).mp join) unpendingOld]
    cases schedule : ctx.program.options.branchSchedule with
    | orderInvariant =>
      rw [offerPlace_oi (ctx := settleCtx ctx log state) schedule,
        offerPlace_oi (ctx := settleCtx ctx (log.record unit) after) schedule]
    | declarationDepthFirst =>
      rw [offerPlace_ddf (ctx := settleCtx ctx log state) schedule,
        offerPlace_ddf (ctx := settleCtx ctx (log.record unit) after) schedule, slotPosition_congr agree]
      have fresh := slotPosition_logged (ctx := settleCtx ctx log state) (slot := slot) logged recordsLogged
      unfold placeOf
      cases atSlot : slotPosition (settleCtx ctx log state) state slot with
      | committed n => rfl
      | fresh u i => simp only [orderKey_fst, runPosition_kept unlogged (fresh u i atSlot)]

/-- **A closure micro-step keeps the offer queue covering the state** once the queue takes pending the scope
occurrences it reported (`markReported_covers`). -/
theorem closureStep_offersCover (contract : HookContract hooks hookWrites inv) (phases : ClosurePhases inv) (facts : StateFacts)
    (pipeline : PipelineKeeps hooks inv) (framing : Framing hooks hookWrites base)
    (based : ∀ program s, inv program s → base program s) {ctx : Ctx} {log : RunLog} {queue : TokenQueue}
    {idle : IdleRanked} {offers : OfferQueue} {unit : UnitKey} {state after : State} (holds : inv ctx.program state)
    (between : Between state) (unbatched : state.batchSignals = []) (indexed : Indexed log queue state)
    (idled : IdleIndexed ctx.program.options.branchSchedule log idle state)
    (cover : Covered hooks (settleCtx ctx log state) log state offers)
    (step : ClosureStep hooks ctx log unit state after) :
    Covered hooks (settleCtx ctx (log.record unit) after) (log.record unit) after (offers.markReported unit after) := by
  have formed := framing.formed _ _ (based _ _ holds)
  have unlogged : unit ∉ log.positions := fun logged => by
    have := Std.ExtTreeMap.mem_iff_contains.mp (indexed.ran unit logged)
    rw [(closureStep_fresh step).1] at this
    cases this
  exact markReported_covers framing.offers facts formed
    (framing.formed _ _ (based _ _ (closureStep_carries contract phases facts pipeline framing based holds between step).1))
    unbatched (closureStep_unbatched framing.queueUnbatched step).1 unlogged (idled.parkedLogged formed between)
    (idled.recordLogged formed between facts) (closureStep_parked contract phases facts pipeline framing based holds between step)
    (closureStep_reach contract phases facts pipeline framing based holds between step) cover

end Walk

/-- Emptying the reach reports keeps the offer queue covering the state, for an offer-stable hook: what a join slot's
offer and place read stands, and a slot refused before is refused again (`offerParked_refused_congr`). -/
theorem offersCover_unreport {hooks : Hooks} (stable : OfferStable hooks) {ctx : Ctx} {log : RunLog} {state : State}
    {offers : OfferQueue} (tagged : Tagged state.slots.parkedIndex) (unbatched : state.batchSignals = [])
    (covered : Covered hooks (settleCtx ctx log state) log state offers) :
    Covered hooks (settleCtx ctx log { state with reporting := [] }) log { state with reporting := [] } offers := by
  rw [settleCtx_unreport]
  have agree : ∀ x, SlotsAgree (settleCtx ctx log state) (settleCtx ctx log state) state
      { state with reporting := [] } x :=
    fun _ => ⟨⟨rfl, tagged, tagged, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩,
      fun _ _ _ => rfl⟩
  have joins : ∀ slot, slot ∈ joinSlots { state with reporting := [] } ↔ slot ∈ joinSlots state := fun slot => by
    rw [mem_joinSlots_iff tagged, mem_joinSlots_iff (s := { state with reporting := [] }) tagged,
      scopeSlots_congr (t := { state with reporting := [] }) tagged tagged (agree slot.scope).index]
  refine ⟨fun slot inside unpending unmarked => ?_, fun slot p dirty => ?_⟩
  · have before := covered.refused slot ((joins slot).mp inside) unpending unmarked
    have pickAfter := slotPick_congr (agree slot.scope).toPickAgree
    cases picked : slotPick (settleCtx ctx log state) state slot with
    | none => exact offerSlot_none (pickAfter.trans picked)
    | some w =>
      have refused : offerParked hooks (settleCtx ctx log state) state w [w] = .ok none := offerSlot_some picked ▸ before
      rw [offerSlot_some (pickAfter.trans picked)]
      rw [slotPick_def] at picked
      obtain ⟨wParked, -⟩ := mem_slotCandidates_scope tagged (slotOffer_mem picked)
      obtain ⟨o, found⟩ := offerParked_found refused
      have named := occurrence_id found
      exact offerParked_refused_congr stable rfl unbatched unbatched found
        (by simpa only [Laws.State.occurrence?_def] using found) rfl ⟨rfl, rfl⟩
        (named ▸ contains_of_parked wParked) (named ▸ contains_of_parked wParked) refused
  · obtain ⟨named, inside, placed⟩ := covered.placed slot p dirty
    refine ⟨named, inside, fun join unpending => ?_⟩
    rw [placed ((joins slot).mp join) unpending]
    cases schedule : ctx.program.options.branchSchedule with
    | orderInvariant =>
      rw [offerPlace_oi (ctx := settleCtx ctx log state) schedule, offerPlace_oi (ctx := settleCtx ctx log state) schedule]
    | declarationDepthFirst =>
      rw [offerPlace_ddf (ctx := settleCtx ctx log state) schedule,
        offerPlace_ddf (ctx := settleCtx ctx log state) schedule, slotPosition_congr (agree slot.scope)]

end Kernel.Laws.Step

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
