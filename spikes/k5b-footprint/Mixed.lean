module

public import Lineage
import all Lineage
public import Accuracy
public import Ends
import all Kernel.Laws.Step
import all Kernel.Laws.Step.Keeps
import all Kernel.State.Issue
import all Kernel.State.Key

/-! # Spike (K5b, repricing): a state where a prefix of each of two stretches has run

The grid (`K5bExchange.grid`) asks what holds after some units of one stretch and some of the other. Along either stretch alone every unit is
one the kernel runs (`Laws.Step.FireStep`), and every invariant it keeps comes with it. In between, the one unit the kernel would not run
there is the second stretch's token, beside signals the first one queued (`MixedStep.token`). -/

@[expose] public section

namespace K5bMixed

open Kernel Kernel.Step Kernel.Laws.Step Kernel.Laws.State Kernel.Proofs.Concurrency K5bDue K5bAccuracy

variable {hooks : Hooks} {hookWrites : PipelineWrites} {inv base : Program → State → Prop} {ctx : Ctx}

/-- One unit at a state between two stretches: the kernel's own, or a flow token whatever is queued. -/
inductive MixedStep (hooks : Hooks) (ctx : Ctx) : UnitKey → State → State → Prop where
  | fired {unit s t} : FireStep .free hooks ctx unit s t → MixedStep hooks ctx unit s t
  | token {unit s t flow scope source} : s.queuedTokens[unit]? = some (.flow flow scope source) →
      moveToken hooks ctx unit (.flow flow scope source) (s.takeToken unit) = .ok t → MixedStep hooks ctx unit s t

/-! ## The witness without signals -/

/-- `s` with no signal queued: what a proof about a token starts from, never what runs. -/
abbrev calm (s : State) : State := { s with queuedSignals := ∅ }

/-- What survives taking any signal off the queue survives taking all. -/
theorem calmed {P : State → Prop} (unqueue : ∀ s unit, P s → P { s with queuedSignals := s.queuedSignals.erase unit }) :
    ∀ s, P s → P (calm s) := by
  suffices h : ∀ n (s : State), s.queuedSignals.size = n → P s → P (calm s) from fun s held => h _ s rfl held
  intro n
  induction n with
  | zero =>
    intro s size held
    have empty : s.queuedSignals = ∅ := Std.ExtTreeMap.isEmpty_iff.mp (by simp [Std.ExtTreeMap.isEmpty_eq_size_beq_zero, size])
    have same : calm s = s := by unfold calm; rw [← empty]
    rw [same]; exact held
  | succ n ih =>
    intro s size held
    have some_ : ∃ key, key ∈ s.queuedSignals := by
      apply Classical.byContradiction; intro none_
      have : s.queuedSignals = ∅ := by
        apply Std.ExtTreeMap.ext_getElem?; intro k
        rw [Std.ExtTreeMap.getElem?_eq_none fun inside => none_ ⟨k, inside⟩]; simp
      rw [this] at size; simp at size
    obtain ⟨key, inside⟩ := some_
    have := ih { s with queuedSignals := s.queuedSignals.erase key } (by simp [Std.ExtTreeMap.size_erase, inside, size]) (unqueue s key held)
    exact this

/-- An invariant a signal's leaving never breaks, whoever issues. -/
def Unqueues (inv : Program → State → Prop) : Prop := ∀ program s unit, inv program s → inv program { s with queuedSignals := s.queuedSignals.erase unit }

/-! ## A token beside signals -/

/-- `p` serves as the queue a token of `s` was taken from: no signal, the same tokens, scope occurrences and slots. -/
structure Witness (s p : State) : Prop where
  quiet : p.queuedSignals = ∅
  tokens : p.queuedTokens = s.queuedTokens
  scopes : p.scopeMap = s.scopeMap
  slots : p.slots = s.slots

/-- **A token's unit beside queued signals concludes from a state that keeps `inv`**, as `fireStep_concludes` says of one beside none: the
arrival reads of the queue it was taken from only the scope occurrences and slots, so any witness that shares them serves, each invariant its
own (`p` and `q`). -/
theorem token_concludes {side : Program → State → Prop} (contract : HookContract hooks hookWrites inv)
    (phases : BodyPhases inv .free) (pipeline : PipelineKeeps hooks inv) (sideContract : HookContract hooks hookWrites side)
    (sidePhases : BodyPhases side) (sidePipeline : PipelineKeeps hooks side) (facts : StateFacts)
    {unit : UnitKey} {flow : FlowId} {scope : ScopeOccurrenceId} {source : Option FlowSource} {state after : State}
    (holds : inv ctx.program { state with issuing := unit, issueNext := 0 }) (sideHolds : side ctx.program { state with issuing := unit, issueNext := 0 })
    {p q : State} (likeP : Witness state p) (likeQ : Witness state q) (erased : inv ctx.program p) (sideErased : side ctx.program q)
    (queued : state.queuedTokens[unit]? = some (.flow flow scope source))
    (ran : moveToken hooks ctx unit (.flow flow scope source) (state.takeToken unit) = .ok after) :
    ∃ mid cause element owner, (inv ctx.program mid ∧ side ctx.program mid) ∧ conclude hooks ctx unit cause element owner mid = .ok after := by
  have present : ∀ {P : State → Prop} {p : State}, Witness state p → P p →
      TakenFlow P ctx.program flow scope source { (state.takeToken unit) with issuing := unit, issueNext := 0 } := fun like held =>
    ⟨_, _, held, ⟨firstBreadth_eq_none.mpr (by rw [like.quiet]; simp), unit, like.tokens ▸ queued, rfl⟩,
      by simp only [takeToken_eq, Laws.State.scopes_eq, like.scopes], by simp only [takeToken_eq, like.slots]⟩
  obtain ⟨mid, kept, concluded⟩ := microStep_concludes phases pipeline sidePhases sidePipeline (fun next arrived =>
    ⟨arrive_keeps contract phases facts (takeToken_issuing state unit unit 0 ▸ phases.untoken _ _ _ rfl holds) (present likeP erased) arrived,
      arrive_keeps sideContract sidePhases facts (takeToken_issuing state unit unit 0 ▸ sidePhases.untoken _ _ _ rfl sideHolds) (present likeQ sideErased) arrived⟩)
    (moveToken_flow ran)
  exact ⟨mid, _, _, _, kept, concluded⟩

theorem mixedStep_fresh {unit : UnitKey} {s t : State} (step : MixedStep hooks ctx unit s t) :
    s.transitions.contains unit = false ∧ unit ≠ .ofRoot .seed := by
  cases step with
  | fired step => exact fireStep_fresh step
  | token _ ran => have fresh := moveToken_fresh ran; rw [takeToken_eq] at fresh; exact fresh

/-- **The walk between two stretches**: `fireStep_concludes`, beside the frame every invariant's own proof needs. -/
theorem mixedStep_concludes (contract : HookContract hooks hookWrites inv) (phases : ClosurePhases inv) (facts : StateFacts)
    (pipeline : PipelineKeeps hooks inv) (framing : Framing hooks hookWrites WellFormed) (based : ∀ program s, inv program s → WellFormed program s)
    (unqueues : Unqueues inv) {unit : UnitKey} {s t : State} (holds : inv ctx.program s) (between : Between s) (step : MixedStep hooks ctx unit s t) :
    ∃ mid cause element owner, (inv ctx.program mid ∧ Framed WellFormed { s with issuing := unit, issueNext := 0 } ctx.program mid) ∧
      conclude hooks ctx unit cause element owner mid = .ok t := by
  obtain ⟨unrun, unseeded⟩ := mixedStep_fresh step
  have entered := phases.enterUnit _ _ _ holds unrun unseeded between
  have formed := framing.phases.enterUnit _ _ _ (based _ _ holds) unrun unseeded between
  have framed : Framed WellFormed { s with issuing := unit, issueNext := 0 } ctx.program { s with issuing := unit, issueNext := 0 } :=
    ⟨formed, ⟨rfl, rfl⟩, .refl _, .refl _, .refl _⟩
  cases step with
  | fired step => exact fireStep_concludes contract phases.toBodyPhases pipeline (framing.contract _) (framing.body _) (framing.pipeline _) facts entered framed step
  | token queued ran =>
    exact token_concludes (p := calm { s with issuing := unit, issueNext := 0 }) (q := calm { s with issuing := unit, issueNext := 0 }) contract phases.toBodyPhases pipeline (framing.contract _) (framing.body _) (framing.pipeline _) facts entered framed ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩
      (calmed (unqueues _) _ entered)
      ⟨calmed (P := WellFormed ctx.program) (fun _ unit held => unqueue_wellFormed held unit) _ formed, ⟨rfl, rfl⟩,
        ⟨fun _ _ => id, fun _ _ found => by simp at found, fun _ => id⟩, (IdleReported.refl _).of_base rfl rfl rfl rfl, .refl _⟩ queued ran

/-- **Every invariant the closure's units keep, a unit between two stretches keeps.** -/
theorem mixedStep_carries (contract : HookContract hooks hookWrites inv) (phases : ClosurePhases inv) (facts : StateFacts)
    (pipeline : PipelineKeeps hooks inv) (framing : Framing hooks hookWrites WellFormed) (based : ∀ program s, inv program s → WellFormed program s)
    (unqueues : Unqueues inv) {unit : UnitKey} {s t : State} (holds : inv ctx.program s) (between : Between s) (step : MixedStep hooks ctx unit s t) :
    inv ctx.program t ∧ Between t := by
  obtain ⟨unrun, unseeded⟩ := mixedStep_fresh step
  obtain ⟨mid, _, _, _, ⟨kept, framedMid⟩, concluded⟩ := mixedStep_concludes contract phases facts pipeline framing based unqueues holds between step
  exact conclude_carries (b := { s with issuing := unit, issueNext := 0 }) contract phases framing rfl unrun unseeded between.seed kept framedMid concluded

/-! ## The invariant, on the registered hooks -/

section Registered

local instance : Waits := .all

/-- **What is known at a state of the grid**, whichever prefixes of the two stretches have run: every fact the closure's own states have but
the two that say which batch drains (`K5bStrands.Nested`, `Behind`), which no exchange reads. -/
structure Mixed (ctx : Ctx) (s : State) : Prop where
  placed : Proofs.Former.PlacedForm ctx.program s
  between : Between s
  absent : Absence.Held ctx.program s
  rooted : K5bDue.Rooted s
  rests : Rests ctx s
  beside : Beside ctx.program s

/-- **The grid's edges**: a state the closure reaches is one, given what is proved of every such state already. -/
theorem Kept.mixed {s : State} {d : Option UnitKey} (kept : Kept ctx.program s d) (rests : Rests ctx s) (beside : Beside ctx.program s) :
    Mixed ctx s := ⟨kept.placed, kept.between, kept.absent, kept.rooted, rests, beside⟩

/-! ### Each part survives a signal's leaving -/

theorem placed_unqueues : Unqueues Proofs.Former.PlacedForm := fun program s unit held =>
  ⟨unqueue_wellFormed held.1 unit, (Proofs.Former.placedStepAlongside program).unqueue s unit held.1 held.2⟩

theorem absent_unqueues : Unqueues Absence.Held := fun program s unit held =>
  ⟨unqueue_wellFormed held.1 unit, (Absence.absent_step program).unqueue s unit held.1 held.2⟩

theorem unframed_unqueues : Unqueues Unframed.Held := fun program s unit held =>
  ⟨unqueue_wellFormed held.1 unit, (Unframed.kept_step program).unqueue s unit held.1 held.2⟩

theorem once_unqueues : Unqueues Sole.Held := fun program s unit held =>
  ⟨unqueue_wellFormed held.1 unit, (Sole.once_step program).unqueue s unit held.1 held.2⟩

theorem held_unqueues : Unqueues HeldInv := fun _ _ unit held => ⟨unqueue_wellFormed held.1 unit, held.2.same rfl rfl⟩

/-! ### Each part is kept -/

theorem placed_mixed {unit : UnitKey} {s t : State} (held : Proofs.Former.PlacedForm ctx.program s) (between : Between s)
    (step : MixedStep Registry.hooks ctx unit s t) : Proofs.Former.PlacedForm ctx.program t ∧ Between t := by
  have phases := Proofs.Frame.phases_alongside Proofs.Step.phases Proofs.Former.placedStepAlongside Proofs.Former.placing_reissue
  exact mixedStep_carries Proofs.Step.placed_contract phases.toClosurePhases Proofs.State.stateFacts
    (Laws.Step.complete_keeps Proofs.Step.placed_contract phases.toBodyPhases (Proofs.Former.placed_pipelinePhases Proofs.Step.pipelinePhases) Proofs.State.stateFacts)
    Proofs.Step.registered_framing (fun _ _ held => held.1) placed_unqueues held between step

theorem absent_mixed {unit : UnitKey} {s t : State} (held : Absence.Held ctx.program s) (between : Between s)
    (step : MixedStep Registry.hooks ctx unit s t) : Absence.Held ctx.program t :=
  (mixedStep_carries Absence.absent_contract Absence.absent_phases.toClosurePhases Proofs.State.stateFacts Absence.absent_complete
    Proofs.Step.registered_framing (fun _ _ held => held.1) absent_unqueues held between step).1

theorem beside_mixed (plain : Absence.Plain ctx.program) {unit : UnitKey} {s t : State} (held : Beside ctx.program s) (between : Between s)
    (step : MixedStep Registry.hooks ctx unit s t) : Beside ctx.program t := by
  have unframed := (mixedStep_carries Unframed.kept_contract Unframed.kept_phases.toClosurePhases Proofs.State.stateFacts Unframed.kept_complete
    Proofs.Step.registered_framing (fun _ _ kept => kept.1) unframed_unqueues held.unframed between step).1
  refine ⟨unframed, ?_, ?_, ?_⟩
  · obtain ⟨unrun, unseeded⟩ := mixedStep_fresh step
    obtain ⟨mid, _, _, _, ⟨_, framedMid⟩, concluded⟩ := mixedStep_concludes Absence.absent_contract Absence.absent_phases.toClosurePhases
      Proofs.State.stateFacts Absence.absent_complete Proofs.Step.registered_framing (fun _ _ held => held.1) absent_unqueues held.unframed.absence between step
    exact Schedules.conclude_unready Proofs.Step.registered_framing framedMid unrun concluded held.unready
      (fun key => by rw [Std.ExtTreeMap.get?_eq_getElem?]; exact Absence.no_run (unframed.absence.2 plain) key)
  · exact (mixedStep_carries Sole.once_contract Sole.once_phases.toClosurePhases Proofs.State.stateFacts Sole.once_complete
      Proofs.Step.registered_framing (fun _ _ kept => kept.1) once_unqueues held.once between step).1
  · have holds := Held.held_contract
    exact (mixedStep_carries holds (Laws.Step.phases_held Proofs.Step.phases).toClosurePhases Proofs.State.stateFacts
      (Laws.Step.complete_keeps holds (Laws.Step.bodyPhases_held Proofs.Step.bodyPhases) (Laws.Step.pipelinePhases_held Proofs.Step.pipelinePhases)
        Proofs.State.stateFacts) Proofs.Step.registered_framing (fun _ _ kept => kept.1) held_unqueues held.held between step).1

/-- What a unit adds to the journal and the queues, beside signals too. -/
theorem ran_mixed (asked : Asked ctx.program) {unit : UnitKey} {s t : State} (mixed : Mixed ctx s) (step : MixedStep Registry.hooks ctx unit s t) :
    Ran s t unit ∧ Hung s unit := by
  have phases := Proofs.Frame.phases_alongside Proofs.Step.phases Proofs.Former.placedStepAlongside Proofs.Former.placing_reissue
  obtain ⟨placed, between⟩ := placed_mixed mixed.placed mixed.between step
  have absent := absent_mixed mixed.absent mixed.between step
  obtain ⟨unrun, unseeded⟩ := mixedStep_fresh step
  obtain ⟨mid, _, _, _, ⟨_, framedMid⟩, concluded⟩ := mixedStep_concludes Proofs.Step.placed_contract phases.toClosurePhases Proofs.State.stateFacts
    (Laws.Step.complete_keeps Proofs.Step.placed_contract phases.toBodyPhases (Proofs.Former.placed_pipelinePhases Proofs.Step.pipelinePhases) Proofs.State.stateFacts)
    Proofs.Step.registered_framing (fun _ _ held => held.1) placed_unqueues mixed.placed mixed.between step
  refine ⟨concluded_ran Proofs.Step.registered_framing framedMid unrun concluded placed.1 between
    (fun run stood => (placed.2 asked.references).issued _ (.inr (.inr (.inr (.inr ⟨run, stood, rfl⟩)))))
    (fun name => by rw [Std.ExtTreeMap.get?_eq_getElem?]; exact Absence.no_run (absent.2 asked.plain) name), ?_⟩
  cases step with
  | fired step => exact fireStep_hung mixed.placed.1 mixed.between mixed.rooted step
  | token queued _ => exact mixed.rooted.tokens unit (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [queued]; rfl))

/-! ### Accuracy, beside signals -/

/-- Where a flow token's target is a Terminate End, no pending firing names an item in the region it clears. The one premise of a token's unit
the kernel's order gave, by an empty queue; between two stretches it is a part of their separation. -/
def ClearEnd (ctx : Ctx) (s : State) (unit : UnitKey) : Prop :=
  ∀ flow scope source target, s.queuedTokens[unit]? = some (.flow flow scope source) → ctx.program.target? flow = some target → Terminates ctx target →
    Clear s scope

/-- `Lane.arrives` beside signals: a Terminate End asks that no pending firing reaches the region it clears. -/
theorem arrives_mixed (wired : Wired ctx) {s t : State} {flow : FlowId} {scope : ScopeOccurrenceId} {source : Option FlowSource}
    (based : Absence.Held ctx.program s) (settled : Settled ctx s) (still : s.draft.offered = s.writes.length) (sorts : Sorts ctx s)
    (sole : ∀ target, ctx.program.target? flow = some target → ScopeAlone ctx s target scope) (held : HeldBegun s)
    (clear : ∀ target, ctx.program.target? flow = some target → Terminates ctx target → Clear s scope)
    (present : TakenFlow (Absence.Held ctx.program) ctx.program flow scope source s) (ran : arrive Registry.hooks ctx flow scope source s = .ok t) :
    Upkept ctx (fun _ => False) (Excused ctx) t := by
  have lane := wired.lane
  have idles := wired.idles
  have bound : s.draft.offered ≤ s.writes.length := Nat.le_of_eq still
  obtain ⟨target, ends, taken, goes, ⟨stands, took⟩, rest⟩ := arrive_ok ran
  obtain ⟨rfl, rfl⟩ : taken = s ∧ goes = true := by
    rcases took with ⟨raised, -⟩ | ⟨silent, went⟩ | ⟨heard, _, _, listening, -⟩
    · cases (idles.untaken _ _ _ _ _ _ raised).2
    · exact ⟨(idles.untaken _ _ _ _ _ _ silent).1, went⟩
    · cases (idles.untaken _ _ _ _ _ _ listening).2
  rcases rest with ⟨off, -⟩ | ⟨-, ⟨marked, stands, opened⟩ | ⟨_, begun⟩⟩
  · cases off
  · rw [lane.begins.standBefore] at opened
    exact (standBefore_carried lane.laws.flow ⟨lane.implies _ _ based, settled.upkept bound sorts⟩ stands
      (fun _ same => by cases same; exact ends) (lane.admits.unmarked _ marked) opened).2
  · exact begin_clear lane.implies lane.phases lane.contract lane.pipeline lane.begins lane.admits lane.laws based
      ⟨bound, fun item inside trigger condition => (settled item inside trigger condition).imp_right .inr, sorts⟩ held admitted_fresh
      (.inl ⟨rfl, rfl, .inl ⟨flow, source, ⟨ends, rfl⟩, present⟩⟩)
      (fun element names => by
        rcases names with rfl | ⟨_, _, reserved, _⟩
        · exact sole _ ends
        · cases reserved) nofun
      (fun element names terminates => by
        rcases names with rfl | ⟨_, _, reserved, _⟩
        · exact clear _ ends terminates
        · cases reserved) (fun _ _ _ => ⟨still, rfl, .inl rfl⟩) begun

/-- **A unit between two stretches leaves every condition accurate or excused.** -/
theorem rests_mixed (wired : Wired ctx) {unit : UnitKey} {s t : State} (mixed : Mixed ctx s) (clearEnd : ClearEnd ctx s unit)
    (step : MixedStep Registry.hooks ctx unit s t) : Rests ctx t := by
  have lane := wired.lane
  have ends := wired.concludes
  have closing := Absence.absent_phases.toClosurePhases
  have extras := beside_extras wired.plain wired.nested
  have standing := extras.stands _ mixed.beside mixed.rests.batches.1
  cases step with
  | fired step => exact lane.step wired.idles ends Absence.absent_complete closing mixed.absent mixed.between mixed.rests standing (fun _ => trivial) step
  | @token flow scope source queued ran =>
    obtain ⟨settled, drained, sorts, batches⟩ := mixed.rests
    have formed := mixed.absent.1
    have facts := Proofs.State.stateFacts
    have moved := moveToken_flow ran
    have transitions : s.transitions = (s.takeToken unit).transitions := by rw [takeToken_eq]
    obtain ⟨unrun, unseeded⟩ := mixedStep_fresh (.token queued ran)
    have holds : Absence.Held ctx.program { s with issuing := unit, issueNext := 0 } := closing.enterUnit _ _ _ mixed.absent unrun unseeded mixed.between
    have formedE : WellFormed ctx.program { s with issuing := unit, issueNext := 0 } := holds.1
    have framed : Framed WellFormed { s with issuing := unit, issueNext := 0 } ctx.program { s with issuing := unit, issueNext := 0 } :=
      ⟨formedE, ⟨rfl, rfl⟩, .refl _, .refl _, .refl _⟩
    have settledE : Settled ctx { s with issuing := unit, issueNext := 0 } := settled.same rfl rfl rfl rfl rfl fun _ inside => inside
    have sortsE : Sorts ctx { s with issuing := unit, issueNext := 0 } := sorts.same rfl rfl rfl rfl
    have standingE := standing.enters unit 0
    obtain ⟨p, is⟩ : ∃ p, p = { (s.takeToken unit) with issuing := unit, issueNext := 0 } := ⟨_, rfl⟩
    have popped : ∀ {inv : State → Prop}, inv (State.takeToken { s with issuing := unit, issueNext := 0 } unit) → inv p := fun held => by
      rw [is]; exact takeToken_issuing s unit unit 0 ▸ held
    obtain ⟨items, scopes, owners, variables, clock, writes, offered, signals⟩ : p.openItems = s.openItems ∧ p.scopeMap = s.scopeMap ∧ p.owners = s.owners ∧
        p.variables = s.variables ∧ p.logicalTimeMs = s.logicalTimeMs ∧ p.writes = s.writes ∧ p.draft.offered = s.draft.offered ∧ allSignals p = allSignals s := by
      rw [is, takeToken_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have issued : p.issued = s.issued := by rw [is, takeToken_eq]
    have tokens : ∀ token ∈ allQueuedTokens p, token ∈ allQueuedTokens s := fun token inside => by
      rw [is] at inside; exact allQueuedTokens_untoken token inside
    have present : ∀ {P : State → Prop}, P (calm { s with issuing := unit, issueNext := 0 }) → TakenFlow P ctx.program flow scope source p := fun held =>
      ⟨_, _, held, ⟨firstBreadth_eq_none.mpr (by simp), unit, queued, rfl⟩, by rw [is]; simp only [takeToken_eq, Laws.State.scopes_eq], by rw [is]; simp only [takeToken_eq]⟩
    refine lane.unit ends formed transitions (fun _ arrived => ?_) moved
    rw [← is] at arrived
    have holdsP : Absence.Held ctx.program p := popped (inv := Absence.Held ctx.program) (lane.phases.untoken _ _ _ rfl holds)
    have framedP := popped (inv := Framed WellFormed { s with issuing := unit, issueNext := 0 } ctx.program) ((ends.framing.body _).untoken _ _ _ rfl framed)
    have erased := present (calmed (absent_unqueues ctx.program) _ holds)
    have erasedF : TakenFlow (Framed WellFormed { s with issuing := unit, issueNext := 0 } ctx.program) ctx.program flow scope source p :=
      present ⟨calmed (P := WellFormed ctx.program) (fun _ unit held => unqueue_wellFormed held unit) _ formedE, ⟨rfl, rfl⟩,
        ⟨fun _ _ => id, fun _ _ found => by simp at found, fun _ => id⟩, (IdleReported.refl _).of_base rfl rfl rfl rfl, .refl _⟩
    have shapeP : p.slots = s.slots ∧ p.queuedTokens = s.queuedTokens.erase unit := by rw [is, takeToken_eq]; exact ⟨rfl, rfl⟩
    exact ⟨arrive_keeps lane.contract lane.phases facts holdsP erased arrived,
      arrive_keeps (ends.framing.contract _) (ends.framing.body _) facts framedP erasedF arrived,
      arrives_mixed wired holdsP (settled.same items scopes owners variables clock (by rw [signals]; exact fun _ inside => inside))
        (by rw [writes, offered]; exact drained)
        (sorts.taken (by rw [signals]; exact fun _ inside => inside) tokens issued (by rw [items]; exact fun _ inside => inside)
          (.of shapeP.1) (by rw [is, takeToken_eq]))
        (fun target ends inScope => (standing.taken _ _ _ (List.mem_append_left _ (mem_values.mpr ⟨_, queued⟩)) target ends inScope).same scopes owners)
        (by unfold HeldBegun; rw [is, takeToken_eq]; exact standing.held) (fun target ends terminates => (clearEnd _ _ _ _ queued ends terminates).same signals items) erased arrived⟩

/-- **One unit of either stretch keeps the invariant**, whatever the other has queued. -/
theorem Mixed.step (wired : Wired ctx) (asked : Asked ctx.program) {unit : UnitKey} {s t : State} (mixed : Mixed ctx s) (clearEnd : ClearEnd ctx s unit)
    (step : MixedStep Registry.hooks ctx unit s t) : Mixed ctx t := by
  obtain ⟨placed, between⟩ := placed_mixed mixed.placed mixed.between step
  obtain ⟨ran, hung⟩ := ran_mixed asked mixed step
  exact ⟨placed, between, absent_mixed mixed.absent mixed.between step, mixed.rooted.step ran hung, rests_mixed wired mixed clearEnd step,
    beside_mixed asked.plain mixed.beside mixed.between step⟩

end Registered

end K5bMixed
