module

public import Kernel.Laws.Step.Indexed
public import Kernel.Laws.Step.OfferQueue
public import Kernel.Laws.Step.OfferCongr

/-! # Laws of the step function: the offer queue across a closure micro-step (DC21)

A closure micro-step leaves every scope occurrence where the state parked an arrival as it was, or reports it: its
arrivals under its unit (`ParkedSince`) and its reach entries and parked records in the reach reports (`ReachSince`). A
scope occurrence it did not report, where no compensation run holds a resume before or after it, reads alike before and
after (`slotsAgree_step`), its places included, since the unit is new to the run log and every fresh position the state
holds is a unit's that ran. So the queue `OfferQueue.markReported` marks the join slots of the reported scope
occurrences and of those holding a resume and keeps covering the state (`closureStep_offersCover`): a slot it does not
hold was refused before and is refused again, for an offer-stable hook (`Framing.offers`). Nothing executable imports
this module.
-/

public section

namespace Kernel.Laws.Step

open Kernel Kernel.Step Kernel.Laws.State

/-- What a micro-step of the unit `unit` leaves of what a parked join's offer reads beside the arrivals (DC21): at
every scope occurrence where `state` parked an arrival, `after` agrees with it, reports it, or reports a parking change
there under `unit`. -/
def ReachSince (unit : UnitKey) (state after : State) : Prop :=
  ∀ x, (∃ w ∈ state.slots.parked, w.occurrence.scope = x) →
    ReachAgree state after x ∨ x ∈ after.reporting ∨
      ∃ w ∈ after.slots.parkedBy.getD unit [], w.occurrence.scope = x

/-- The scope occurrences whose join slots `OfferQueue.markReported` marks after a micro-step of `unit` from `state` to
`after`: those it reported, those where it parked under `unit`, and those where a compensation run holds a resume
before or after it, whose resumes a parked join's offer reads (`offerParked_refused_congr`). -/
def reportedScopes (unit : UnitKey) (state after : State) : List ScopeOccurrenceId :=
  after.reporting ++ (after.slots.parkedBy.getD unit []).map (·.occurrence.scope) ++
    state.slots.compensation.resumes.keys ++ after.slots.compensation.resumes.keys

section Walk

variable {hooks : Hooks} {inv : Program → State → Prop} {base : Program → State → Prop}

/-- A conclusion from a state the hooks framed since the body began at `state` leaves what `ReachSince` says: the
journal and the hooks it runs keep what the body reported (`Laws.State.Reported`), and queueing the batch reports what
it unmarks (`Framing.queueReach`). -/
theorem conclude_reach (framing : Framing hooks base) {ctx : Ctx} {unit : UnitKey} {cause : Cause}
    {element : Option ElementId} {owner : ScopeOccurrenceId} {state mid after : State}
    (framedMid : Framed base { state with issuing := unit, issueNext := 0 } ctx.program mid)
    (unrun : state.transitions.contains unit = false)
    (concluded : conclude hooks ctx unit cause element owner mid = .ok after) : ReachSince unit state after := by
  obtain ⟨based', ⟨transitions, _⟩, -, ⟨-, ⟨parkedMid, reachMid⟩⟩⟩ := framedMid
  obtain ⟨notified, written, grouped, ⟨notifying, writing, _, rfl⟩⟩ := conclude_ok concluded
  have fresh : mid.transitions.contains unit = false := by rw [transitions]; exact unrun
  let transition : Transition := ⟨cause, element, owner, mid.draft.started, mid.draft.ended, mid.draft.ready⟩
  have journalledBase := framing.phases.journal _ mid unit transition based' (Laws.State.getElem?_of_contains fresh)
    (by simp [transition]) (by simp [transition])
  have framedWritten := (framing.contract _).written _ _ _ _ (foldlM_keeps
    (fun _ _ _ kept ran => (framing.contract _).cancelled _ _ _ _ kept ran) _ _ _
    (⟨journalledBase, ⟨rfl, rfl⟩, fun _ inside => inside, .refl _, .refl _⟩ : Framed base
      { mid with transitions := mid.transitions.insert unit transition, offerRounds := mid.offerCounted unit, draft := {}, writes := [] } ctx.program
      { mid with transitions := mid.transitions.insert unit transition, offerRounds := mid.offerCounted unit, draft := {}, writes := [] }) notifying) writing
  obtain ⟨_, -, -, ⟨-, ⟨parkedWritten, reachWritten⟩⟩⟩ := framedWritten
  have parkedKept : ParkedReported { state with issuing := unit, issueNext := 0 }
      { mid with transitions := mid.transitions.insert unit transition, offerRounds := mid.offerCounted unit, draft := {}, writes := [] } :=
    parkedMid.kept rfl (.same rfl rfl)
  have reachKept : ReachReported { state with issuing := unit, issueNext := 0 }
      { mid with transitions := mid.transitions.insert unit transition, offerRounds := mid.offerCounted unit, draft := {}, writes := [] } :=
    reachMid
  obtain ⟨-, -, local_⟩ := framing.queueReach _ _ unit grouped
    ⟨parkedKept.trans parkedWritten, reachKept.trans parkedKept reachWritten parkedWritten⟩
  exact local_

/-- A closure micro-step leaves what `ReachSince` says. -/
theorem closureStep_reach (contract : HookContract hooks inv) (phases : ClosurePhases inv) (facts : StateFacts)
    (pipeline : PipelineKeeps hooks inv) (framing : Framing hooks base)
    (based : ∀ program s, inv program s → base program s) {ctx : Ctx} {log : RunLog} {unit : UnitKey}
    {state after : State} (holds : inv ctx.program state) (between : Between state)
    (step : ClosureStep hooks ctx log unit state after) : ReachSince unit state after := by
  obtain ⟨unrun, unseeded⟩ := closureStep_fresh step
  have framed : Framed base { state with issuing := unit, issueNext := 0 } ctx.program
      { state with issuing := unit, issueNext := 0 } :=
    ⟨framing.phases.enterUnit _ _ _ (based _ _ holds) unrun unseeded between.untabled, ⟨rfl, rfl⟩,
      fun _ inside => inside, .refl _, .refl _⟩
  obtain ⟨mid, _, _, ⟨_, ⟨_, framedMid⟩, concluded⟩⟩ := closureStep_concludes contract phases.toBodyPhases pipeline
    (framing.contract _) (framing.body _) (framing.pipeline _) facts
    (phases.enterUnit _ _ _ holds unrun unseeded between.untabled) framed step
  exact conclude_reach (ctx := settleCtx ctx log state) framing framedMid unrun concluded

end Walk

/-- An arrival in a scope occurrence a micro-step did not report is parked after it as before. -/
theorem parked_unreported {unit : UnitKey} {state after : State} (since : ParkedSince unit state after)
    {x : ScopeOccurrenceId} (unreported : x ∉ reportedScopes unit state after) :
    ∀ w : Parked, w.occurrence.scope = x → (w ∈ after.slots.parked ↔ w ∈ state.slots.parked) := fun w scope => by
  obtain ⟨-, local_⟩ := since
  rcases local_ w with same | reported
  · exact same
  · exact absurd (by simp only [reportedScopes, List.mem_append]; exact .inl (.inl (.inr (List.mem_map.mpr ⟨w, reported, scope⟩)))) unreported

/-- A scope occurrence a micro-step did not report, where the state parked an arrival, reads alike. -/
theorem reach_unreported {unit : UnitKey} {state after : State} (since : ReachSince unit state after)
    {x : ScopeOccurrenceId} (unreported : x ∉ reportedScopes unit state after)
    (held : ∃ w ∈ state.slots.parked, w.occurrence.scope = x) : ReachAgree state after x := by
  simp only [reportedScopes, List.mem_append, not_or] at unreported
  rcases since x held with agree | reported | ⟨w, reportedW, scope⟩
  · exact agree
  · exact absurd reported unreported.1.1.1
  · exact absurd (List.mem_map.mpr ⟨w, reportedW, scope⟩) unreported.1.1.2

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
  | orderInvariant => rfl
  | declarationDepthFirst =>
    cases p with
    | committed a => cases q <;> rfl
    | fresh u i =>
      cases q with
      | committed b => rfl
      | fresh v j =>
        simp only [Issue.notAfter, issuerOrder, compareLex, compareOn, orderKey_fst,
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
    {x : ScopeOccurrenceId} (unreported : x ∉ reportedScopes unit state after) :
    SlotsAgree (settleCtx ctx log state) (settleCtx ctx (log.record unit) after) state after x := by
  have same := parked_unreported parkedSince unreported
  refine ⟨rfl, tagged_of_covers formed.parkedIndexed, tagged_of_covers formedAfter.parkedIndexed,
    fun p scope => ?_, fun p scope => ?_, parkedMap_agree same, fun id scope contains => ?_,
    fun a aIn b bIn _ _ => ?_⟩
  · rw [formed.parkedIndexed p, formedAfter.parkedIndexed p]
    constructor
    · rintro ⟨w, member, rfl⟩
      exact ⟨w, (same w scope).mpr member, rfl⟩
    · rintro ⟨w, member, rfl⟩
      exact ⟨w, (same w scope).mp member, rfl⟩
  · show ((scheduledRuns ctx.program.options.branchSchedule (runsOf log state))[p]?).isSome = true ↔
      ((scheduledRuns ctx.program.options.branchSchedule (runsOf (log.record unit) after))[p]?).isSome = true
    cases ctx.program.options.branchSchedule with
    | orderInvariant => exact Iff.rfl
    | declarationDepthFirst =>
      simp only [scheduledRuns]
      rw [mem_runsOf, mem_runsOf]
      constructor
      · rintro ⟨w, member, fresh, rfl⟩
        exact ⟨w, (same w scope).mpr member, fresh, by rw [parkedRank_record unlogged (logged w member)]⟩
      · rintro ⟨w, member, fresh, rfl⟩
        have old := (same w scope).mp member
        exact ⟨w, old, fresh, by rw [parkedRank_record unlogged (logged w old)]⟩
  · obtain ⟨w, member, rfl⟩ := parked_of_contains contains
    exact (reach_unreported reachSince unreported ⟨w, member, scope⟩).2 _ scope contains
  · simp only [Ctx.positionLe]
    exact notAfter_record unlogged (logged a aIn) (logged b bIn)

section Walk

variable {hooks : Hooks} {inv : Program → State → Prop} {base : Program → State → Prop}

/-- **A closure micro-step keeps the offer queue covering the state** once the queue marks the join slots of the scope
occurrences the micro-step reported (`OfferQueue.markReported`): a slot it holds keeps its place, read alike, and one it does not
hold was refused and is refused again, for an offer-stable hook. -/
theorem closureStep_offersCover (contract : HookContract hooks inv) (phases : ClosurePhases inv) (facts : StateFacts)
    (pipeline : PipelineKeeps hooks inv) (framing : Framing hooks base)
    (based : ∀ program s, inv program s → base program s) {ctx : Ctx} {log : RunLog} {queue : TokenQueue}
    {idle : IdleRanked} {offers : OfferQueue} {unit : UnitKey} {state after : State} (holds : inv ctx.program state)
    (between : Between state) (unbatched : state.batchSignals = []) (indexed : Indexed log queue state)
    (idled : IdleIndexed ctx.program.options.branchSchedule log idle state)
    (cover : OffersCover hooks (settleCtx ctx log state) log state offers)
    (step : ClosureStep hooks ctx log unit state after) :
    OffersCover hooks (settleCtx ctx (log.record unit) after) (log.record unit) after
      (offers.markReported (settleCtx ctx (log.record unit) after) (log.record unit) unit state after) := by
  have formed := framing.formed _ _ (based _ _ holds)
  have formedAfter := framing.formed _ _
    (based _ _ (closureStep_carries contract phases facts pipeline framing based holds between step).1)
  have unbatchedAfter := (closureStep_unbatched framing.queueUnbatched step).1
  have parkedSince := closureStep_parked contract phases facts pipeline framing based holds between step
  have reachSince := closureStep_reach contract phases facts pipeline framing based holds between step
  have unlogged : unit ∉ log.positions := fun logged => by
    have := Std.ExtTreeMap.mem_iff_contains.mp (indexed.ran unit logged)
    rw [(closureStep_fresh step).1] at this
    cases this
  have logged := idled.parkedLogged formed between
  have recordsLogged := idled.recordLogged formed between facts
  have tagged := tagged_of_covers formed.parkedIndexed
  have taggedAfter := tagged_of_covers formedAfter.parkedIndexed
  have agreeAt := fun x (unreported : x ∉ reportedScopes unit state after) =>
    slotsAgree_step (ctx := ctx) formed formedAfter unlogged logged parkedSince reachSince unreported
  have joinIff : ∀ slot : SlotKey, slot.scope ∉ reportedScopes unit state after →
      (slot ∈ joinSlots after ↔ slot ∈ joinSlots state) := fun slot unreported => by
    rw [mem_joinSlots_iff tagged, mem_joinSlots_iff taggedAfter,
      scopeSlots_congr tagged taggedAfter (agreeAt _ unreported).index]
  rw [markReported_eq]
  cases all : offers.all with
  | true => rw [ite_eq_left rfl]; exact Or.inl all
  | false =>
    have covered : Covered hooks (settleCtx ctx log state) log state offers := Or.resolve_left cover (by rw [all]; simp)
    rw [ite_eq_right Bool.false_ne_true]
    · refine Or.inr ?_
      generalize reportedDef : after.reporting ++ (after.slots.parkedBy.getD unit []).map (·.occurrence.scope) ++
        state.slots.compensation.resumes.keys ++ after.slots.compensation.resumes.keys = reported
      have reportedEq : reported = reportedScopes unit state after := reportedDef.symm
      obtain ⟨-, marked, kept, places⟩ :=
        marks_spec (settleCtx ctx (log.record unit) after) (log.record unit) after (reported.flatMap (scopeSlots after)) offers
      have outside : ∀ slot ∈ joinSlots after, slot ∉ reported.flatMap (scopeSlots after) →
          slot.scope ∉ reportedScopes unit state after := fun slot inside unmarked reportedScope => by
        rw [← reportedEq] at reportedScope
        exact unmarked (List.mem_flatMap.mpr ⟨_, reportedScope, (mem_joinSlots_iff taggedAfter).mp inside⟩)
      refine ⟨fun slot inside unmarked => ?_, fun slot p dirty => ?_⟩
      · have unmarkedM : slot ∉ reported.flatMap (scopeSlots after) := fun inM => by
          rw [marked slot inM] at unmarked; cases unmarked
        rw [kept slot unmarkedM] at unmarked
        have unreported := outside slot inside unmarkedM
        have agree := agreeAt _ unreported
        have before := covered.refused slot ((joinIff slot unreported).mp inside) unmarked
        show (slotPick _ after slot).elim _ _ = _
        rw [slotPick_congr agree]
        cases picked : slotPick (settleCtx ctx log state) state slot with
        | none => rfl
        | some w =>
          have refused : offerParked hooks (settleCtx ctx log state) state w [w] = .ok none := by
            simpa [slotTry, picked] using before
          rw [slotPick_def] at picked
          obtain ⟨wParked, wScope⟩ := mem_slotCandidates_scope tagged (slotOffer_mem picked)
          have wAfter := (parked_unreported parkedSince unreported w wScope).mpr wParked
          obtain ⟨o, foundS⟩ := offerParked_found refused
          have named := occurrence_id foundS
          have records := agree.records w.occurrence wScope (contains_of_parked wParked)
          have foundT : after.occurrence? w.occurrence = some o := by
            unfold State.occurrence? at foundS ⊢
            rw [← records]
            exact foundS
          have inScope : o.scope = slot.scope := by
            have keyed := formed.owned.occurrenceKeys o (facts.found state _ o foundS).1
            rw [← keyed, named, wScope]
          have reach := reach_unreported reachSince unreported ⟨w, wParked, wScope⟩
          have unresumed := unreported
          simp only [reportedScopes, List.mem_append, not_or] at unresumed
          simp only [Option.elim]
          exact offerParked_refused_congr (ctx := settleCtx ctx log state) (ctx' := settleCtx ctx (log.record unit) after)
            framing.offers rfl unbatched unbatchedAfter foundS foundT rfl
            ⟨by rw [inScope]; exact reach.1,
              by rw [inScope, resumes_unreported unresumed.1.2, resumes_unreported unresumed.2]⟩
            (named ▸ contains_of_parked wParked) (named ▸ contains_of_parked wAfter) refused
      · by_cases inM : slot ∈ reported.flatMap (scopeSlots after)
        · rw [marked slot inM] at dirty
          cases dirty
          exact ⟨offerPlace_slot _ _ _ _, places _ (.inr ⟨slot, inM, rfl⟩), fun _ => rfl⟩
        · rw [kept slot inM] at dirty
          obtain ⟨named, inside, placed⟩ := covered.placed slot p dirty
          refine ⟨named, places _ (.inl inside), fun join => ?_⟩
          have unreported := outside slot join inM
          have agree := agreeAt _ unreported
          rw [placed ((joinIff slot unreported).mp join)]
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

end Walk

/-- Emptying the reach reports keeps the offer queue covering the state, for an offer-stable hook: what a join slot's
offer and place read stands, and a slot refused before is refused again (`offerParked_refused_congr`). -/
theorem offersCover_unreport {hooks : Hooks} (stable : OfferStable hooks) {ctx : Ctx} {log : RunLog} {state : State}
    {offers : OfferQueue} (tagged : Tagged state.slots.parkedIndex) (unbatched : state.batchSignals = [])
    (cover : OffersCover hooks (settleCtx ctx log state) log state offers) :
    OffersCover hooks (settleCtx ctx log { state with reporting := [] }) log { state with reporting := [] } offers := by
  rw [settleCtx_unreport]
  rcases cover with all | covered
  · exact .inl all
  have agree : ∀ x, SlotsAgree (settleCtx ctx log state) (settleCtx ctx log state) state
      { state with reporting := [] } x :=
    fun _ => ⟨rfl, tagged, tagged, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => rfl, fun _ _ _ => rfl,
      fun _ _ _ _ _ _ => rfl⟩
  have joins : ∀ slot, slot ∈ joinSlots { state with reporting := [] } ↔ slot ∈ joinSlots state := fun slot => by
    rw [mem_joinSlots_iff tagged, mem_joinSlots_iff (s := { state with reporting := [] }) tagged,
      scopeSlots_congr (t := { state with reporting := [] }) tagged tagged (agree slot.scope).index]
  refine .inr ⟨fun slot inside unmarked => ?_, fun slot p dirty => ?_⟩
  · have before := covered.refused slot ((joins slot).mp inside) unmarked
    show (slotPick _ _ slot).elim _ _ = _
    rw [slotPick_congr (agree slot.scope)]
    cases picked : slotPick (settleCtx ctx log state) state slot with
    | none => rfl
    | some w =>
      have refused : offerParked hooks (settleCtx ctx log state) state w [w] = .ok none := by
        simpa [slotTry, picked] using before
      rw [slotPick_def] at picked
      obtain ⟨wParked, -⟩ := mem_slotCandidates_scope tagged (slotOffer_mem picked)
      obtain ⟨o, found⟩ := offerParked_found refused
      have named := occurrence_id found
      simp only [Option.elim]
      exact offerParked_refused_congr stable rfl unbatched unbatched found found rfl ⟨rfl, rfl⟩
        (named ▸ contains_of_parked wParked) (named ▸ contains_of_parked wParked) refused
  · obtain ⟨named, inside, placed⟩ := covered.placed slot p dirty
    refine ⟨named, inside, fun join => ?_⟩
    rw [placed ((joins slot).mp join)]
    cases schedule : ctx.program.options.branchSchedule with
    | orderInvariant =>
      rw [offerPlace_oi (ctx := settleCtx ctx log state) schedule, offerPlace_oi (ctx := settleCtx ctx log state) schedule]
    | declarationDepthFirst =>
      rw [offerPlace_ddf (ctx := settleCtx ctx log state) schedule,
        offerPlace_ddf (ctx := settleCtx ctx log state) schedule, slotPosition_congr (agree slot.scope)]

end Kernel.Laws.Step
