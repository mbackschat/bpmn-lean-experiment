module

public import Due
import all Due
public import Kernel.Proofs.Concurrency.Excluded
public import Kernel.Proofs.Concurrency.Reduction
public import Kernel.Proofs.Step
public import Kernel.Proofs.Former.PlacedFrame
public import Kernel.Laws.Step.Turn
import all Kernel.Laws.Step.Indexed
import all Kernel.Proofs.Concurrency.Schedules
import all Kernel.Laws.Step
import all Kernel.Step.Finish
import all Kernel.State.Issue
import all Kernel.State.Key

/-! # Spike (K5b, repricing): a queue that nests, along every order

What `Due.any_carries` asks for. A unit's key names the unit it hangs below, and that unit has run (`Lineage`): the queues' keys and the
issue table say so for every kind of unit, a loop's finish included, whose scope occurrence the placement lane knows was issued. So where a batch still has signals queued and work behind it has
run, that batch is the one draining (`Behind`), and no unit the schedule offers breaks it. -/

@[expose] public section

namespace K5bDue

open Kernel Kernel.Step Kernel.Laws.Step Kernel.Laws.State Kernel.Proofs.Concurrency Kernel.Proofs.Concurrency.Metered
open Kernel.Proofs.Concurrency.Schedules K5bStrands

/-! ## Whoever issued has run -/

/-- The unit that took a tabled issue has run, or runs. -/
theorem issuer_journalled {program : Program} {s : State} (formed : WellFormed program s) (issuing : Journalled s s.issuing)
    {unit : UnitKey} {index : Nat} {slot : ClaimSlot} (tabled : s.issued[Issue.fresh unit index]? = some slot) : Journalled s unit := by
  rcases formed.issuer.ran unit index _ tabled with ran | same
  · exact .ran ran
  · exact same ▸ issuing

theorem scope_journalled {program : Program} {s : State} (formed : WellFormed program s) (issuing : Journalled s s.issuing)
    {x : ScopeOccurrenceId} (issued : ScopeIssued s x) {segment : ScopeSegment} {rest : List ScopeSegment} (same : x.segments = segment :: rest)
    {unit : UnitKey} {index : Nat} (fresh : segment.ordinal = .fresh unit index) : Journalled s unit := by
  obtain ⟨H, history, held⟩ := issued
  rw [← ScopeOccurrenceId.ofSegments_eta x, same] at held
  exact issuer_journalled formed issuing (history.tabled segment rest unit index held fresh)

/-- What a key hangs below has run. -/
def Hung (s : State) (key : UnitKey) : Prop := ∀ parent step, key = parent.push step → Journalled s parent

theorem hung_root (s : State) (root : UnitRoot) : Hung s (.ofRoot root) := fun parent step same => by
  have := congrArg (·.path) same
  simp [UnitKey.ofRoot] at this

theorem hung_push {s : State} {parent : UnitKey} {step : UnitStep} (ran : Journalled s parent) : Hung s (parent.push step) :=
  fun _ _ same => by
    have parts := UnitKey.push_inj.mp same
    exact parts.1 ▸ ran

theorem finish_hung {program : Program} {s : State} (formed : WellFormed program s) (issuing : Journalled s s.issuing) {scope : ScopeOccurrenceId}
    (issued : ScopeIssued s scope) {element : ElementId} {ordinal : Nat} {key : UnitKey} (keyed : UnitKey.finishUnit? scope element ordinal = some key) :
    Hung s key := by
  unfold UnitKey.finishUnit? at keyed
  split at keyed
  · cases keyed
  · rename_i segment rest same
    split at keyed
    · rename_i unit index fresh
      cases keyed
      exact hung_push (scope_journalled formed issuing issued same fresh)
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp keyed
      exact hung_root _ _

theorem idle_hung {program : Program} {s : State} (formed : WellFormed program s) (issuing : Journalled s s.issuing) {scope : ScopeOccurrenceId}
    (issued : ScopeIssued s scope) {key : UnitKey} (keyed : UnitKey.idleUnit? scope = some key) : Hung s key := by
  unfold UnitKey.idleUnit? at keyed
  split at keyed
  · cases keyed; exact hung_root _ _
  · rename_i segment rest same
    split at keyed
    · rename_i unit index fresh
      cases keyed
      exact hung_push (scope_journalled formed issuing issued same fresh)
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp keyed
      exact hung_root _ _

theorem offer_hung {program : Program} {s : State} (formed : WellFormed program s) (issuing : Journalled s s.issuing) {occurrence : OccurrenceId}
    (issued : OccurrenceIssued s occurrence) {round : Nat} {key : UnitKey} (keyed : UnitKey.offerUnit? occurrence round = some key) : Hung s key := by
  unfold UnitKey.offerUnit? at keyed
  split at keyed
  · rename_i unit index fresh
    cases keyed
    exact hung_push (issuer_journalled formed issuing (issued.2.2.2 unit index fresh))
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp keyed
    exact hung_root _ _

/-- What a commit's group roots are, but for a compensation run's readiness: the finish of a loop that stands. -/
theorem conclude_finishes {hooks : Hooks} {ctx : Ctx} {unit : UnitKey} {cause : Cause} {element : Option ElementId}
    {owner : ScopeOccurrenceId} {state after : State} (ran : conclude hooks ctx unit cause element owner state = .ok after) :
    ∃ (folded written : State) (grouped : Nat → Option UnitKey),
      Notified hooks ctx state folded ∧
      Offers hooks ctx (folded.writes.drop folded.draft.offered) folded.writes
        { folded with
          transitions := folded.transitions.insert unit (folded.draft.transition cause element owner),
          offerRounds := folded.offerCounted unit, draft := {}, writes := [] } written ∧
      (∀ index key, grouped index = some key →
        (∃ run ∈ written.slots.multiInstances, ∃ ordinal, UnitKey.finishUnit? run.scope run.element ordinal = some key) ∨
          ∃ name record, written.slots.compensation.runMap.get? name = some record) ∧
      after = { written.queueBatch unit grouped with issuing := .ofRoot .seed, issueNext := 0 } := by
  unfold conclude at ran
  obtain ⟨cancelled, fold, ran⟩ := bind_ok ran
  obtain ⟨folded, ended, ran⟩ := bind_ok ran
  rw [journalDraft_eq] at ran
  obtain ⟨offered, wrote, ran⟩ := bind_ok ran
  obtain ⟨groups, keyed, ran⟩ := bind_ok ran
  split at ran
  · cases ran
  split at ran
  · cases ran
  refine ⟨folded, _, _, ⟨cancelled, fold, ended⟩, ⟨offered, wrote, rfl⟩, fun index key found => ?_, (Except.ok.inj ran).symm⟩
  obtain ⟨_, _, holds⟩ := groupKeys_each (holds := fun _ key =>
    (∃ run ∈ (queueReleases ctx folded.writes offered).slots.multiInstances, ∃ ordinal, UnitKey.finishUnit? run.scope run.element ordinal = some key) ∨
      ∃ name record, (queueReleases ctx folded.writes offered).slots.compensation.runMap.get? name = some record)
    (fun work key groupedAt => by
      rcases groupKey_keyed groupedAt with ⟨completes, _⟩ | ⟨_, _, _, _, record, found, _⟩
      · unfold groupKey? at groupedAt
        cases finished : finishKey? ctx (queueReleases ctx folded.writes offered) work with
        | error _ => rw [finished] at groupedAt; cases groupedAt
        | ok root =>
          rw [finished] at groupedAt
          cases root with
          | some root =>
            cases groupedAt
            unfold finishKey? at finished
            split at finished
            · cases finished
            · rename_i run finishes
              split at finished
              · rename_i rooted
                cases finished
                refine .inl ⟨run, ?_, _, rooted⟩
                unfold finishOf? at finishes
                split at finishes
                · cases finishes
                · split at finishes
                  · obtain ⟨record, stood, rfl⟩ := Option.map_eq_some_iff.mp finishes
                    rw [multiInstances_eq]
                    exact mem_multiInstanceList.mpr (by simpa only [run_occurrence, record_run] using stood)
                  · cases finishes
              · cases finished
          | none =>
            obtain ⟨scope, trigger, ordinal, -, record, found, -⟩ := (groupKey_keyed (ctx := ctx) (work := { work with completion := false }) (key := key) (by
              unfold groupKey? finishKey? finishOf?
              dsimp only at groupedAt ⊢
              cases ctx.program.options.branchSchedule <;> simpa [bind, Except.bind, readyKey?] using groupedAt)).resolve_left (by simp)
            exact .inr ⟨_, record, found⟩
      · exact .inr ⟨_, record, found⟩) keyed index key found
  exact holds

/-! ## What a unit leaves -/

variable {hooks : Hooks} {hookWrites : PipelineWrites} {inv : Program → State → Prop} {ctx : Ctx}

/-- What the unit `e` leaves in the journal and in the queues. -/
structure Ran (s t : State) (e : UnitKey) : Prop where
  journal : ∀ r, Journalled t r ↔ Journalled s r ∨ r = e
  signals : ∀ key ∈ t.queuedSignals, key ∈ s.queuedSignals ∨ (∃ i, key = e.signalUnit i) ∨ groupRoot key = true ∧ Hung t key
  tokens : ∀ key ∈ t.queuedTokens, key ∈ s.queuedTokens ∨ ∃ i, key = e.tokenUnit i

theorem concluded_ran (framing : Framing hooks hookWrites WellFormed) {e : UnitKey} {s mid t : State} {cause : Cause} {element : Option ElementId}
    {owner : ScopeOccurrenceId} (framedMid : Framed WellFormed { s with issuing := e, issueNext := 0 } ctx.program mid)
    (unrun : s.transitions.contains e = false) (concluded : conclude hooks ctx e cause element owner mid = .ok t)
    (formed : WellFormed ctx.program t) (after : Between t) (bodies : ∀ run ∈ t.slots.multiInstances, ScopeIssued t run.scope)
    (runless : ∀ name, t.slots.compensation.runMap.get? name = none) : Ran s t e := by
  obtain ⟨_, ⟨-, tokens⟩, ⟨grows, own, journal⟩, -⟩ := conclude_queued framing framedMid unrun concluded
  have journalled : ∀ r, Journalled t r ↔ Journalled s r ∨ r = e := fun r => by
    unfold Journalled
    simp only [← Std.ExtTreeMap.mem_iff_contains]
    constructor
    · rintro (inside | seed)
      · exact (journal r inside).imp .inl id
      · exact .inl (.inr seed)
    · rintro ((inside | seed) | rfl)
      · exact .inl (grows r inside)
      · exact .inr seed
      · exact .inl own
  refine ⟨journalled, fun key inside => ?_, fun key inside => (tokens key inside).imp id fun ⟨i, _, same⟩ => ⟨i, same⟩⟩
  obtain ⟨folded, written, grouped, ⟨fold, writing, roots, same⟩⟩ := conclude_finishes concluded
  obtain ⟨based', ⟨transitions, issuer⟩, queuedMid, -⟩ := notified_keeps (P := Framed WellFormed _ ctx.program)
    (fun _ _ _ kept ran => (framing.contract _).cancelled _ _ _ _ kept ran)
    (fun _ _ _ kept ran => ((framing.contract _).processListen _ _ _ _ _ kept ran).1) framedMid fold
  have fresh : folded.transitions.contains e = false := by rw [transitions]; exact unrun
  let transition : Transition := folded.draft.transition cause element owner
  have journalledBase := framing.phases.journal _ folded e transition based' (Laws.State.getElem?_of_contains fresh)
    (Laws.State.transition_started ..) (Laws.State.transition_ended ..)
  obtain ⟨-, -, queuedWritten, -⟩ := framing.written journalledBase writing
  have kept : t.slots = written.slots := by
    subst same; rw [Laws.State.queueBatch_grouped_eq]
  rw [same] at inside
  change key ∈ (written.queueBatch e grouped).queuedSignals at inside
  rw [Laws.State.queueBatch_grouped_eq] at inside
  rcases (Laws.State.mem_foldl_insert_key (batchKey e grouped) _ _ _).mp inside with old | ⟨entry, -, named⟩
  · exact .inl (queuedMid.keys.2.1 key (queuedWritten.keys.2.1 key old))
  · cases found : grouped entry.2 with
    | none => rw [batchKey_none found] at named; exact .inr (.inl ⟨_, named⟩)
    | some root =>
      rw [batchKey_some found] at named
      subst named
      rcases roots _ _ found with ⟨run, stood, ordinal, rooted⟩ | ⟨name, record, stood⟩
      · exact .inr (.inr ⟨finishUnit_grouped rooted,
          finish_hung formed (by rw [after.seeded]; exact .seed _) (bodies run (kept ▸ stood)) rooted⟩)
      · rw [← kept, runless name] at stood; cases stood

theorem fireStep_ran (contract : HookContract hooks hookWrites inv) (phases : ClosurePhases inv) (facts : StateFacts)
    (pipeline : PipelineKeeps hooks inv) (framing : Framing hooks hookWrites WellFormed)
    (based : ∀ program s, inv program s → WellFormed program s) {e : UnitKey} {s t : State}
    (holds : inv ctx.program s) (between : Between s) (formed : WellFormed ctx.program t) (after : Between t)
    (bodies : ∀ run ∈ t.slots.multiInstances, ScopeIssued t run.scope) (runless : ∀ name, t.slots.compensation.runMap.get? name = none)
    (step : FireStep .free hooks ctx e s t) : Ran s t e := by
  obtain ⟨unrun, unseeded⟩ := fireStep_fresh step
  have framed : Framed WellFormed { s with issuing := e, issueNext := 0 } ctx.program { s with issuing := e, issueNext := 0 } :=
    ⟨framing.phases.enterUnit _ _ _ (based _ _ holds) unrun unseeded between, ⟨rfl, rfl⟩, .refl _, .refl _, .refl _⟩
  obtain ⟨mid, cause, element, owner, ⟨_, framedMid⟩, concluded⟩ := fireStep_concludes contract phases.toBodyPhases pipeline
    (framing.contract _) (framing.body _) (framing.pipeline _) facts (phases.enterUnit _ _ _ holds unrun unseeded between) framed step
  exact concluded_ran framing framedMid unrun concluded formed after bodies runless

/-! ## The invariant -/

/-- Every key hangs below a unit that has run: a journalled one's, and a queued one's. -/
structure Rooted (s : State) : Prop where
  ran : ∀ key, Journalled s key → Hung s key
  signals : ∀ key ∈ s.queuedSignals, Hung s key
  tokens : ∀ key ∈ s.queuedTokens, Hung s key

/-- Where work behind a batch has run while the batch still has signals queued, the batch is the one draining. -/
def Behind (s : State) (d : Option UnitKey) : Prop :=
  ∀ (r k : UnitKey), Journalled s r → k ∈ s.queuedSignals → groupRoot k = false → Below (batchOf k) r → batchOf k ≠ r → d = some (batchOf k)

theorem Hung.grow {s t : State} {key : UnitKey} (hung : Hung s key) (grows : ∀ r, Journalled s r → Journalled t r) : Hung t key :=
  fun parent step same => grows _ (hung parent step same)

/-- Everything below a unit that has run has run. -/
theorem Rooted.below {s : State} (rooted : Rooted s) : ∀ {r p : UnitKey}, Journalled s r → Below p r → Journalled s p := by
  intro r
  induction h : r.path.length generalizing r with
  | zero =>
    intro p ran below
    have empty := List.length_eq_zero_iff.mp h
    have : p = r := UnitKey.ext below.1 (by rw [empty]; exact List.suffix_nil.mp (empty ▸ below.2))
    exact this ▸ ran
  | succ n ih =>
    intro p ran below
    rcases batchOf_cases r with ⟨empty, -⟩ | ⟨step, same⟩
    · rw [empty] at h; cases h
    · rw [same] at below
      rcases below.of_push with self | inner
      · rw [self, ← same]; exact ran
      · exact ih (by rw [same] at h; simpa [UnitKey.push] using h) (rooted.ran r ran _ step same) inner

theorem Rooted.step {s t : State} {e : UnitKey} (rooted : Rooted s) (ran : Ran s t e) (hung : Hung s e) : Rooted t := by
  have grows : ∀ r, Journalled s r → Journalled t r := fun r held => (ran.journal r).mpr (.inl held)
  have own : Journalled t e := (ran.journal e).mpr (.inr rfl)
  refine ⟨fun key held => ?_, fun key inside => ?_, fun key inside => ?_⟩
  · rcases (ran.journal key).mp held with old | rfl
    · exact (rooted.ran key old).grow grows
    · exact hung.grow grows
  · rcases ran.signals key inside with old | ⟨i, rfl⟩ | ⟨-, root⟩
    · exact (rooted.signals key old).grow grows
    · exact hung_push own
    · exact root
  · rcases ran.tokens key inside with old | ⟨i, rfl⟩
    · exact (rooted.tokens key old).grow grows
    · exact hung_push own

theorem behind_step {s t : State} {e : UnitKey} {d d' : Option UnitKey} (rooted : Rooted s) (behind : Behind s d) (ran : Ran s t e)
    (hung : Hung s e) (unrun : ¬ Journalled s e)
    (drains : ∀ k ∈ s.queuedSignals, d' = some (batchOf e) ∧ (d = some (batchOf k) → batchOf e = batchOf k)) : Behind t d' := by
  intro r k journalled queued plain below apart
  rcases ran.signals k queued with old | ⟨i, rfl⟩ | ⟨root, -⟩
  · obtain ⟨now, follows⟩ := drains k old
    have before : ∀ r, Journalled s r → Below (batchOf k) r → batchOf k ≠ r → d' = some (batchOf k) := fun r held below apart => by
      rw [now, follows (behind r k held old plain below apart)]
    rcases (ran.journal r).mp journalled with held | rfl
    · exact before r held below apart
    · rcases batchOf_cases r with ⟨empty, -⟩ | ⟨step, same⟩
      · exact absurd (UnitKey.ext below.1 (by rw [empty]; exact List.suffix_nil.mp (empty ▸ below.2))) apart
      · have inner := below
        rw [same] at inner
        rcases inner.of_push with self | inner
        · exact absurd (self.trans same.symm) apart
        · by_cases equal : batchOf k = batchOf r
          · rw [now, equal]
          · exact before _ (hung _ step same) inner equal
  · rw [batchOf_signalUnit] at below apart
    rcases (ran.journal r).mp journalled with held | rfl
    · exact absurd (rooted.below held below) unrun
    · exact absurd rfl apart
  · rw [root] at plain; cases plain

theorem nested_of {s : State} {d : Option UnitKey} (rooted : Rooted s) (behind : Behind s d) : Nested s d := by
  intro k u sk su queuedK queuedU plain ahead
  have inside : ∀ {key : UnitKey} {sig}, s.queuedSignals[key]? = some sig → key ∈ s.queuedSignals := fun found =>
    Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl)
  rcases batchOf_cases u with ⟨empty, same⟩ | ⟨step, same⟩
  · have below := ahead.1
    rw [same] at below
    exact absurd (UnitKey.ext below.1 (by rw [empty]; exact List.suffix_nil.mp (empty ▸ below.2)) |>.trans same.symm) ahead.2
  · exact behind _ k (rooted.signals u (inside queuedU) _ step same) (inside queuedK) plain ahead.1 ahead.2

/-! ## Along any order of the enabled units -/

/-- What a unit the free order picks, or a join, hangs below has run. -/
theorem fireStep_hung {e : UnitKey} {s t : State} (formed : WellFormed ctx.program s) (between : Between s) (rooted : Rooted s)
    (step : FireStep .free hooks ctx e s t) : Hung s e := by
  have issuing : Journalled s s.issuing := by rw [between.seeded]; exact .seed _
  have inside : ∀ {γ : Type} {m : TreeMap UnitKey γ compare} {x : γ}, m[e]? = some x → e ∈ m := fun found =>
    Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl)
  cases step with
  | signal picked => exact rooted.signals e (inside picked.queued)
  | token _ picked => exact rooted.tokens e (inside picked)
  | idle member keyed =>
    exact idle_hung formed issuing (formed.historic.issued member) keyed
  | offer listed offered keyed =>
    obtain ⟨id, occurrence, _, _, ⟨waiting, parked, named, -⟩, found, rfl, -⟩ := offerParked_ok listed offered
    have : occurrence.id = waiting.occurrence := by rw [named]; exact (occurrence?_some found).2
    exact offer_hung formed issuing (this ▸ (formed.settled.parked waiting parked).1) keyed
  | finish => exact hung_root _ _

/-- What the free order's nesting asks of the program: it compensates nothing, and its references stay in one process. -/
structure Asked (program : Program) : Prop where
  plain : Absence.Plain program
  references : Laws.IL.ReferencesPlaced program
  ordered : program.options.branchSchedule = .orderInvariant
  ends : Laws.IL.IncomingEnds program

/-- What holds wherever the free order stands. -/
structure Kept (program : Program) (s : State) (d : Option UnitKey) : Prop where
  placed : Proofs.Former.PlacedForm program s
  between : Between s
  absent : Absence.Held program s
  rooted : Rooted s
  behind : Behind s d

theorem kept_step {ctx : Ctx} (asked : Asked ctx.program) {s t : State} {e : UnitKey} {d d' : Option UnitKey} (kept : Kept ctx.program s d)
    (step : FireStep .free Registry.hooks ctx e s t)
    (behind : Ran s t e → Hung s e → ¬ Journalled s e → Behind t d') : Kept ctx.program t d' ∧ Ran s t e := by
  have phases := Proofs.Frame.phases_alongside Proofs.Step.phases Proofs.Former.placedStepAlongside Proofs.Former.placing_reissue
  have complete := Laws.Step.complete_keeps Proofs.Step.placed_contract phases.toBodyPhases (Proofs.Former.placed_pipelinePhases Proofs.Step.pipelinePhases)
    Proofs.State.stateFacts
  obtain ⟨placed, between⟩ := fireStep_carries Proofs.Step.placed_contract phases.toClosurePhases Proofs.State.stateFacts complete
    Proofs.Step.registered_framing (fun _ _ held => held.1) kept.placed kept.between step
  obtain ⟨absent, -⟩ := fireStep_carries Absence.absent_contract Absence.absent_phases.toClosurePhases Proofs.State.stateFacts
    Absence.absent_complete Proofs.Step.registered_framing (fun _ _ held => held.1) kept.absent kept.between step
  have ran := fireStep_ran Proofs.Step.placed_contract phases.toClosurePhases Proofs.State.stateFacts complete
    Proofs.Step.registered_framing (fun _ _ held => held.1) kept.placed kept.between placed.1 between
    (fun run stood => (placed.2 asked.references).issued _ (.inr (.inr (.inr (.inr ⟨run, stood, rfl⟩)))))
    (fun name => by rw [Std.ExtTreeMap.get?_eq_getElem?]; exact Absence.no_run (absent.2 asked.plain) name) step
  have hung := fireStep_hung kept.placed.1 kept.between kept.rooted step
  obtain ⟨unrun, unseeded⟩ := fireStep_fresh step
  exact ⟨⟨placed, between, absent, kept.rooted.step ran hung,
    behind ran hung fun held => held.elim (fun inside => by rw [unrun] at inside; cases inside) unseeded⟩, ran⟩

theorem Kept.unreport {program : Program} {s : State} {d : Option UnitKey} (kept : Kept program s d) : Kept program { s with reporting := [] } d :=
  have phases := Proofs.Frame.phases_alongside Proofs.Step.phases Proofs.Former.placedStepAlongside Proofs.Former.placing_reissue
  ⟨phases.toClosurePhases.unreport _ _ kept.placed, ⟨kept.between.untabled, kept.between.seed, kept.between.seeded⟩,
    Absence.absent_phases.toClosurePhases.unreport _ _ kept.absent, ⟨kept.rooted.ran, kept.rooted.signals, kept.rooted.tokens⟩, kept.behind⟩

/-- No arrival parked at a join was issued by a unit whose own signals are queued, or by one below it: what a round of joins keeps, so that
none of its firings hangs below an earlier one of it. -/
def Parks (s : State) : Prop :=
  ∀ waiting ∈ s.slots.parked, ∀ unit index, waiting.occurrence.ordinal = .fresh unit index →
    ∀ k ∈ s.queuedSignals, groupRoot k = false → ¬ Below (batchOf k) unit

/-- What holds along the free order: `Kept`, and beside it what the joins of a round, which fire one after another with the signals of
the earlier ones queued, need of one another. -/
structure Along (ctx : Ctx) (m : Metered) : Prop where
  kept : Kept ctx.program m.state m.draining
  drained : Drained m.state
  round : m.round ≠ [] → m.draining = none ∧ Parks m.state

theorem fireStep_drained {ctx : Ctx} {e : UnitKey} {s t : State} (step : FireStep .free Registry.hooks ctx e s t) : Drained t := by
  cases step with
  | signal _ stepped => exact microStep_drained Proofs.Step.registered_notices stepped
  | token _ _ moved =>
    obtain ⟨_, _, _, ⟨_, stepped⟩⟩ := moveToken_microStep moved
    exact microStep_drained Proofs.Step.registered_notices stepped
  | idle _ _ stepped => exact microStep_drained Proofs.Step.registered_notices stepped
  | offer _ _ _ stepped => exact microStep_drained Proofs.Step.registered_notices stepped
  | finish stepped => exact microStep_drained Proofs.Step.registered_notices stepped

theorem drained_unreport {s : State} (drained : Drained s) : Drained { s with reporting := [] } :=
  ⟨drained.1, drained.2, drained.3, drained.4⟩

/-- A firing leaves its unit's signals behind no arrival still parked. -/
theorem parks_step {ctx : Ctx} (asked : Asked ctx.program) {s t : State} {slot : SlotKey} {e : UnitKey} (kept : Kept ctx.program s none) (drained : Drained s)
    (running : s.status = .running) (parks : Parks s) (fired : fireJoin Registry.hooks ctx slot s = .ok (e, t)) (ran : Ran s t e) :
    Parks { t with reporting := [] } := by
  have change := fireJoin_changes Proofs.Step.registered_turns Proofs.Step.registered_notices asked.ordered asked.ends kept.placed.1 drained running
    (fireJoin_ok fired)
  obtain ⟨unrun, unseeded⟩ := fireStep_fresh (fireStep_join (pick := .free) fired)
  intro waiting inside unit index fresh k queued plain below
  have before := change.parked waiting inside
  have issuing : Journalled s s.issuing := by rw [kept.between.seeded]; exact .seed _
  have journalled := issuer_journalled kept.placed.1 issuing ((kept.placed.1.settled.parked waiting before).1.2.2.2 unit index fresh)
  rcases ran.signals k queued with old | ⟨i, rfl⟩ | ⟨root, -⟩
  · exact parks waiting before unit index fresh k old plain below
  · rw [batchOf_signalUnit] at below
    rcases kept.rooted.below journalled below with inside | seed
    · rw [unrun] at inside; cases inside
    · exact unseeded seed
  · rw [root] at plain; cases plain

/-- A round's firing hangs below no batch still queued. -/
theorem behind_join {s t : State} {e : UnitKey} (rooted : Rooted s) (behind : Behind s none) (ran : Ran s t e) (hung : Hung s e)
    (unrun : ¬ Journalled s e) (apart : ∀ k ∈ s.queuedSignals, groupRoot k = false → ∀ parent step, e = parent.push step → batchOf k ≠ parent) :
    Behind t none := by
  intro r k journalled queued plain below other
  rcases ran.signals k queued with old | ⟨i, rfl⟩ | ⟨root, -⟩
  · rcases (ran.journal r).mp journalled with held | rfl
    · exact behind r k held old plain below other
    · rcases batchOf_cases r with ⟨empty, -⟩ | ⟨step, same⟩
      · exact absurd (UnitKey.ext below.1 (by rw [empty]; exact List.suffix_nil.mp (empty ▸ below.2))) other
      · have inner := below
        rw [same] at inner
        rcases inner.of_push with self | inner
        · exact absurd (self.trans same.symm) other
        · exact behind _ k (hung _ step same) old plain inner (apart k old plain _ step same)
  · rw [batchOf_signalUnit] at below other
    rcases (ran.journal r).mp journalled with held | rfl
    · exact absurd (rooted.below held below) unrun
    · exact absurd rfl other
  · rw [root] at plain; cases plain

/-- **The queue nests along every order of the enabled units.** -/
theorem any_nesting {ctx : Ctx} (asked : Asked ctx.program) : Nesting Registry.hooks ctx (Along ctx) where
  nested along := nested_of along.kept.rooted along.kept.behind
  unit {m e key after} along _ picked ran := by
    have kept := along.kept
    have listed := mem_enabledUnits picked
    have sole : ∀ k ∈ m.state.queuedSignals, ∃ p : UnitKey × Signal, e = .signal p.1 p.2 (batchOf p.1) ∧ (m.draining = some (batchOf k) → batchOf p.1 = batchOf k) := by
      intro k inside
      obtain ⟨sig, queued⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp inside)
      obtain ⟨p, _, named⟩ := (enabled_heads (d := m.draining) (idle := idleChecks m.state) queued).1 _ picked
      refine ⟨p, named, fun drains => ?_⟩
      obtain ⟨p', _, named', batch⟩ := (enabled_heads (d := m.draining) (idle := idleChecks m.state) queued).2.2 drains _ picked
      rw [named] at named'
      rw [(Enabled.signal.inj named').1]; exact batch
    have finish : ∀ {t : State} {u : UnitKey}, FireStep .free Registry.hooks ctx u m.state t →
        (∀ k ∈ m.state.queuedSignals, (anySched ctx).drains e = some (batchOf u) ∧ (m.draining = some (batchOf k) → batchOf u = batchOf k)) →
        Along ctx (m.charge u ((anySched ctx).drains e) [] { t with reporting := [] }) := fun step drains =>
      ⟨(kept_step asked kept step fun ran hung unrun => behind_step kept.rooted kept.behind ran hung unrun drains).1.unreport,
        drained_unreport (fireStep_drained step), fun some_ => absurd rfl some_⟩
    cases e with
    | signal unit next batch =>
      obtain ⟨same, stepped⟩ := runEnabled_signal ran
      subst same
      refine finish (.signal listed stepped) fun k inside => ?_
      obtain ⟨p, named, batch⟩ := sole k inside
      cases named
      exact ⟨rfl, batch⟩
    | token unit token =>
      obtain ⟨same, moved⟩ := runEnabled_token ran
      subst same
      exact finish (.token listed.2 listed.1 moved) fun k inside => by obtain ⟨_, named, _⟩ := sole k inside; cases named
    | idle scope =>
      obtain ⟨keyed, stepped⟩ := runEnabled_idle ran
      simp only [idleChecks_eq] at listed
      exact finish (.idle (List.mem_filter.mp listed).1 keyed stepped) fun k inside => by obtain ⟨_, named, _⟩ := sole k inside; cases named
  join {m slot later key after} along running next fired := by
    have start : Kept ctx.program m.state none ∧ Parks m.state := by
      rcases next with round | ⟨-, rested, -⟩
      · obtain ⟨none_, parks⟩ := along.round (by rw [round]; simp)
        exact ⟨none_ ▸ along.kept, parks⟩
      · have silent : ∀ k, k ∉ m.state.queuedSignals := fun k inside => by
          obtain ⟨sig, queued⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp inside)
          exact (enabled_heads (d := m.draining) (idle := idleChecks m.state) queued).2.1 rested
        have kept := along.kept
        exact ⟨⟨kept.placed, kept.between, kept.absent, kept.rooted, fun _ k _ inside => absurd inside (silent k)⟩,
          fun _ _ _ _ _ k inside => absurd inside (silent k)⟩
    obtain ⟨kept, parks⟩ := start
    have step := fireStep_join (pick := .free) fired
    obtain ⟨kept', ran⟩ := kept_step asked kept (d' := none) step fun ran hung unrun =>
      behind_join kept.rooted kept.behind ran hung unrun fun k inside plain parent below named same => by
        cases fireJoin_ok fired with
        | intro fires keyed stepped =>
          obtain ⟨waiting, parked, offered⟩ := offerSlot_offered fires
          obtain ⟨id, occurrence, _, _, ⟨waiting', parked', isId, -⟩, found, rfl, -⟩ :=
            offerParked_ok (fun _ member => List.mem_singleton.mp member ▸ parked) offered
          have own : occurrence.id = waiting'.occurrence := by rw [isId]; exact (occurrence?_some found).2
          unfold UnitKey.offerUnit? at keyed
          split at keyed
          · rename_i unit index fresh
            cases keyed
            have parts := UnitKey.push_inj.mp named
            exact parks waiting' parked' unit index (own ▸ fresh) k inside plain (by rw [same, ← parts.1]; exact .refl _)
          · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp keyed
            have := congrArg (·.path) named
            simp [UnitKey.ofRoot] at this
    exact ⟨kept'.unreport, drained_unreport (fireStep_drained step),
      fun _ => ⟨rfl, parks_step asked kept along.drained running parks fired ran⟩⟩

/-! ## From where an input's closure begins -/

/-- What a state an input may start from has to have. -/
structure Ready (program : Program) (s : State) : Prop where
  rest : AtRest Registry.hooks program s
  free : Absence.Free s
  placed : Proofs.Former.PlacedForm program s

/-- **What the free order's nesting asks holds where every attempted input's closure begins.** -/
theorem opening_along {program : Program} {before : Option State} {input : Input} {clocked start : State} (asked : Asked program)
    (ready : ∀ state, before = some state → Ready program state)
    (opened : inputOpening Registry.hooks program before input = .ok (clocked, start)) :
    Along (Agreement.closureCtx Registry.hooks program input) (Metered.initial (Agreement.closureCtx Registry.hooks program input) start) := by
  have phases := Proofs.Frame.phases_alongside Proofs.Step.phases Proofs.Former.placedStepAlongside Proofs.Former.placing_reissue
  have complete := Laws.Step.complete_keeps Proofs.Step.placed_contract phases.toBodyPhases (Proofs.Former.placed_pipelinePhases Proofs.Step.pipelinePhases)
    Proofs.State.stateFacts
  have initial : ∀ instanceId variables businessKey, WellFormed program (State.initial instanceId variables businessKey) ∧
      Between ((State.initial instanceId variables businessKey).queueBatch (.ofRoot .seed)) :=
    fun _ _ _ => ⟨Proofs.Step.initial_wellFormed program _ _ _, (Proofs.State.initial_between _ _ _).1⟩
  obtain ⟨cause, element, body, began⟩ := Agreement.inputOpening_began (hookWrites := Proofs.Step.registeredWrites) Proofs.Step.phases.toClosurePhases
    Proofs.State.stateFacts Proofs.Step.registered_framing (fun state named => (ready state named).rest) initial opened
  obtain ⟨-, between, excluded⟩ := excluded_opening asked.plain (fun state named => ⟨(ready state named).rest, (ready state named).free⟩) opened
  have same : (inputCtx Registry.hooks program before input).program = program := inputCtx_program
  have clockedPlaced : Proofs.Former.PlacedForm program clocked := by
    cases inputOpening_ok opened with
    | start admitted chosen advanced stepped =>
      exact advanceClock_keeps phases.toBodyPhases (phases.toClosurePhases.queueBatch _ _ _ _ (groupsRoots_none _)
        (groupsQueued_initial _ _ _) (Journalled.seed _) ⟨Proofs.Step.initial_wellFormed program _ _ _,
          fun _ => Proofs.Former.placedLane_initial program _ _ _⟩) advanced
    | running running runs advanced stepped =>
      exact advanceClock_keeps phases.toBodyPhases (Proofs.Former.placed_reset (ready _ rfl).placed (ready _ rfl).rest.committed) advanced
  have placed := microStep_carries Proofs.Step.placed_contract phases.toClosurePhases complete Proofs.Step.registered_framing
    (fun _ _ held => held.1) (by rw [same]; exact clockedPlaced) began.between began.byBody began.stepped
  rw [same] at placed
  obtain ⟨unrun, unseeded, -⟩ := microStep_ok began.stepped
  have framed : Framed WellFormed { clocked with issuing := .ofRoot .input, issueNext := 0 } (inputCtx Registry.hooks program before input).program
      { clocked with issuing := .ofRoot .input, issueNext := 0 } :=
    ⟨Proofs.Step.registered_framing.phases.enterUnit _ _ _ began.formed unrun unseeded began.between, ⟨rfl, rfl⟩, .refl _, .refl _, .refl _⟩
  obtain ⟨mid, ⟨_, framedMid⟩, concluded⟩ := microStep_concludes phases.toBodyPhases complete (Proofs.Step.registered_framing.body _)
    (Proofs.Step.registered_framing.pipeline _) (fun next ran => ⟨began.byBody _ Proofs.Step.placed_contract phases.toBodyPhases
      (phases.toClosurePhases.enterUnit _ _ _ (by rw [same]; exact clockedPlaced) unrun unseeded began.between) next ran,
      began.byBody _ (Proofs.Step.registered_framing.contract _) (Proofs.Step.registered_framing.body _) framed next ran⟩) began.stepped
  have ran : Ran clocked start (.ofRoot .input) := concluded_ran Proofs.Step.registered_framing framedMid unrun concluded
    (by rw [same]; exact placed.1.1) placed.2
    (fun run stood => (placed.1.2 asked.references).issued _ (.inr (.inr (.inr (.inr ⟨run, stood, rfl⟩)))))
    (fun name => by rw [Std.ExtTreeMap.get?_eq_getElem?]; exact Absence.no_run excluded.free name)
  have none_ : ∀ r, Journalled clocked r → r = .ofRoot .seed := fun r held => held.elim (fun inside => by
    rw [began.unqueued.2.1] at inside; simp at inside) id
  have rootedClocked : Rooted clocked := ⟨fun key held => none_ key held ▸ hung_root _ _,
    fun key inside => by rw [began.unsignalled] at inside; exact absurd inside Std.ExtTreeMap.not_mem_empty,
    fun key inside => by rw [began.unqueued.1] at inside; exact absurd inside Std.ExtTreeMap.not_mem_empty⟩
  have silent : ∀ k, k ∉ clocked.queuedSignals := fun k inside => by
    rw [began.unsignalled] at inside; exact Std.ExtTreeMap.not_mem_empty inside
  have kept : Kept program start none := ⟨placed.1, between, ⟨placed.1.1, fun _ => excluded.free⟩, rootedClocked.step ran (hung_root _ _),
    behind_step (d := none) rootedClocked (fun _ k _ inside => absurd inside (silent k)) ran (hung_root _ _)
      (fun held => unseeded (none_ _ held)) fun k inside => absurd inside (silent k)⟩
  have named : (Agreement.closureCtx Registry.hooks program input).program = program := inputCtx_program
  exact ⟨by rw [named]; exact kept.unreport, drained_unreport (microStep_drained Proofs.Step.registered_notices began.stepped), fun some_ => absurd rfl some_⟩

/-- **What is left to prove**, over the one relation: a commit of `due` makes `due` agree with it. -/
def DueAgrees (domain : Program → Prop) (good : Program → State → Prop) : Prop :=
  ∀ (program : Program) (before : Option State) (input : Input) (clocked start : State), domain program →
    (∀ state, before = some state → good program state) → inputOpening Registry.hooks program before input = .ok (clocked, start) →
    ∀ (trace : List Action) (settled : State × Step.RunLog) (left : State),
      MRuns Registry.hooks (due (Agreement.closureCtx Registry.hooks program input)) (Metered.initial (Agreement.closureCtx Registry.hooks program input) start) trace (.ok settled) →
      closing program clocked (.ok settled) = .ok left →
      Agreement.Agrees Registry.hooks program (Agreement.closureCtx Registry.hooks program input) clocked start left (due (Agreement.closureCtx Registry.hooks program input))

/-- **One relation is enough**: agreement of `due` is agreement of the kernel's order and of every order of the enabled units. -/
theorem closuresAgree_of_due {domain : Program → Prop} {good : Program → State → Prop} (asked : ∀ program, domain program → Asked program)
    (ready : ∀ program state, domain program → good program state → Ready program state) (agrees : DueAgrees domain good) :
    Agreement.ClosuresAgree Registry.hooks domain good := by
  intro program before input clocked start stage held opened schedule schedule' claimed claimed' trace settled left run closed
  have asks := asked program stage
  have named : (Agreement.closureCtx Registry.hooks program input).program = program := inputCtx_program
  have asks' : Asked (Agreement.closureCtx Registry.hooks program input).program := by rw [named]; exact asks
  have along := opening_along asks (fun _ given => ready _ _ stage (held _ given)) opened
  have kernel := kernel_carries (hooks := Registry.hooks) (ctx := Agreement.closureCtx Registry.hooks program input) asks'.ordered
    (fun _ _ => settleCtx_orderInvariant asks.ordered)
  have free := any_carries (any_nesting asks')
  have start_ : SameBut (Metered.initial (Agreement.closureCtx Registry.hooks program input) start) (Metered.initial (Agreement.closureCtx Registry.hooks program input) start) := rfl
  have contained : MRuns Registry.hooks (due (Agreement.closureCtx Registry.hooks program input))
      (Metered.initial (Agreement.closureCtx Registry.hooks program input) start) trace (.ok settled) := by
    rcases claimed with rfl | rfl
    · exact free.runs ⟨start_, along⟩ run
    · exact kernel.runs start_ run
  have general_ := agrees program before input clocked start stage held opened trace settled left contained closed
  rcases claimed' with rfl | rfl
  · exact general_.of_carries free ⟨start_, along⟩
  · exact general_.of_carries kernel start_

end K5bDue
