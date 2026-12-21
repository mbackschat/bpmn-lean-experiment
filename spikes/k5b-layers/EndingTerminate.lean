module

public import Kernel.Proofs.Concurrency.EqualTerminate
public import Kernel.Proofs.Concurrency.EqualConfined
public import Kernel.Proofs.Concurrency.EqualThrow
public import Kernel.Laws.Propagation
import all Kernel.IL.Types
import all Kernel.IL.Footprint
import all Kernel.State.Wait
import all Kernel.Laws.IL.Reads
import all Kernel.State
import all Kernel.State.Busy
import all Kernel.State.Removal
import all Kernel.State.Tree
import all Kernel.State.Reach
import all Kernel.State.Map
import all Kernel.Hooks
import all Kernel.Step
import all Kernel.Step.Begin
import all Kernel.Step.Jobs
import all Kernel.Step.Finish
import all Kernel.Step.Stale
import all Kernel.Step.Outputs
import all Kernel.State.Draft
import all Kernel.State.Summarized
import all Kernel.Feature.Propagation.Throws
import all Kernel.Feature.Subscriptions
import all Kernel.Feature.Flow
import all Kernel.Feature.Data
import all Kernel.Feature.Compensation

/-! Scratch (K5b layers, task 2): calibration of the unbuilt token kind of a Terminate End whose arrival ends the
instance (`ctx.endsInstance σ`, `AbnormalScopeEnd.withoutOutflow`). `arriveThrow` queues its completion and
`endInstance` together, so `absorb` takes neither: the unit's run is the clearing, both signals queued, and the
micro-step's end with its batch ungrouped. -/

@[expose] public section

namespace K5bLayers.Ending

variable {source : Option FlowSource}

open Kernel Kernel.Step Kernel.Laws.State Kernel.Laws.Step Kernel.Feature.Propagation Kernel.Proofs.Concurrency Kernel.Proofs.Concurrency.Equal
open Kernel.Laws.Hooks (Declared)

/-- A token on `flow` reaches the Terminate End `element` in a scope occurrence whose abnormal end ends the instance. -/
structure EndingTerminate (ctx : Ctx) (flow : FlowId) (scope : ScopeOccurrenceId) (element : ElementId) (header : Header) (payload : EventPayload) : Prop where
  target : ctx.program.target? flow = some element
  found : ctx.program.element? element = some (.event header payload)
  role : payload.role = .throw .terminate
  before : (Element.event header payload).jobBefore = false
  unframed : payload.envelope.inputs = [] ∧ ctx.program.framesElement (.event header payload) = false
  ends : ctx.endsInstance scope = true
  schedule : ctx.program.options.branchSchedule = .orderInvariant

def completeOf (u : UnitKey) (d : ElementId) (σ : ScopeOccurrenceId) : Signal :=
  .complete ⟨σ, d, .fresh u 0⟩ (.flows []) (.values []) .outward

def endingRun (ctx : Ctx) (u : UnitKey) (f : FlowId) (d : ElementId) (σ : ScopeOccurrenceId) (type_ : String) : State → Except Failure (State × Unit) :=
  andThen (fun s => .ok (openedTask u f d σ type_ s)) fun _ =>
  andThen (fun s => .ok (s.clearInside ctx.positionLe σ [⟨σ, d, .fresh u 0⟩], ())) fun _ =>
  andThen (fun s => .ok ((s.signal (completeOf u d σ)).signal (.endInstance .terminated none), ())) fun _ =>
  andThen (fun s => .ok (batchEnded u (.arrive f) (some d) σ s, ())) fun _ =>
  fun s => .ok ({ s with reporting := [] }, ())

/-- `conclude_cancelled` for a micro-step whose batch is two ungrouped signals that queue no change ahead of what they
end (`ordered`, `writeAheadOfEnd`). -/
theorem conclude_two {ctx : Ctx} (unoffered : Unoffered Registry.hooks ctx) (silent : Unlistened ctx) {unit : UnitKey} {cause : Cause}
    {element : Option ElementId} {owner : ScopeOccurrenceId} {s : State} (unwritten : s.writes = []) {one two : Signal}
    (batched : s.batchSignals = [one, two])
    (ordered : writeAheadOfEnd (journalDraft unit cause element owner s) ([one, two].map (signalWork Registry.hooks ctx)) = false)
    (ungrouped : ∀ t : State, t.batchSignals = s.batchSignals → t.slots = s.slots → t.scopeMap = s.scopeMap → t.occurrenceMap = s.occurrenceMap →
      (groupKey? ctx t (signalWork Registry.hooks ctx one) = .ok none ∧ groupKey? ctx t (signalWork Registry.hooks ctx two) = .ok none)) :
    conclude Registry.hooks ctx unit cause element owner s = .ok (batchEnded unit cause element owner s) := by
  have quiet : ∀ (gone : List Occurrence) (t : State), ∃ frames,
      gone.foldlM (fun state occurrence => Registry.hooks.cancelled ctx occurrence state) t = .ok { t with draft := { t.draft with frames } } := by
    intro gone
    induction gone with
    | nil => intro t; exact ⟨t.draft.frames, rfl⟩
    | cons first rest ih =>
      intro t
      obtain ⟨frames, ran⟩ := silent.cancelled first t
      obtain ⟨frames', rest⟩ := ih { t with draft := { t.draft with frames } }
      exact ⟨frames', by rw [List.foldlM_cons, ran]; exact rest⟩
  obtain ⟨frames, removed⟩ := quiet s.draft.cancelled s
  have written : ∀ writes t, Registry.hooks.written ctx writes t = .ok t := unoffered
  have same : journalDraft unit cause element owner { s with draft := { s.draft with frames } } = journalDraft unit cause element owner s := by
    rw [journalDraft_eq, journalDraft_eq]; rfl
  obtain ⟨first, second⟩ := ungrouped (journalDraft unit cause element owner s) (by rw [journalDraft_eq]) (by rw [journalDraft_eq])
    (by rw [journalDraft_eq]) (by rw [journalDraft_eq])
  have signals : (journalDraft unit cause element owner s).batchSignals = [one, two] := by rw [journalDraft_eq]; exact batched
  have none_ : (fun index : Nat => ([none, none] : List (Option UnitKey))[index]?.join) = fun _ => (none : Option UnitKey) := by
    funext index
    match index with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => rfl
  unfold conclude
  simp only [removed, silent.processEnd, bind, Except.bind]
  rw [same]
  simp only [written, unwritten, queueReleases_nil, signals, List.mapM_cons, List.mapM_nil, first, second, pure, Except.pure]
  show (if (!groupsFresh (journalDraft unit cause element owner s) [none, none]) = true then _ else _) = _
  simp only [groupsFresh, Bool.not_true, Bool.false_eq_true, ite_false, ordered, none_, batchEnded]

/-- **The unit is its stages**: open the occurrence, clear around it, queue its completion and `endInstance`, end the
micro-step with neither grouped. -/
theorem tokenUnit_ending {ctx : Ctx} {s : State} (at_ : Resting ctx.program s) (unmarked : Unmarked ctx.program)
    (unoffered : Unoffered Registry.hooks ctx) (silent : Unlistened ctx) {u : UnitKey} (unseeded : u ≠ .ofRoot .seed) (fresh : s.transitions.contains u = false)
    {f : FlowId} {σ : ScopeOccurrenceId} {d : ElementId} {header : Header} {payload : EventPayload}
    (plain : EndingTerminate ctx f σ d header payload) {type_ : String} (typed : ctx.program.sourceType? d = some type_)
    (stands : s.stands σ = true) :
    lift (tokenUnit Registry.hooks ctx u (.flow f σ source)) s = endingRun ctx u f d σ type_ s := by
  have run := at_.running
  simp only [runningOf, Prod.mk.injEq] at run
  obtain ⟨_, _, _, signals, intents, unwritten, draft⟩ := run
  have formed := at_.formed
  have issuing : s.issuing = .ofRoot .seed := congrArg Prod.fst at_.running
  have absent := unissued_occurrence formed issuing fresh unseeded σ d 0
  have bodiless := unissued_body formed issuing fresh unseeded σ d 0
  have role : roleOf ctx.program (request d σ f) = .element := by simp [roleOf, plain.found, Laws.IL.envelope?_event]
  have named := openedTask_eq u f d σ type_ s
  have ready := opened_ready (u := u) (f := f) (d := d) (σ := σ) (type_ := type_) formed
  obtain ⟨scopes, variables, clock, owners, items, attached, signals', intents', writes', cancelled, entered, slots, found⟩ :=
    openedTask_kept (u := u) (f := f) (d := d) (σ := σ) (type_ := type_) s
  have stood : ({ s.takeToken u with issuing := u, issueNext := 0 } : State).stands σ = true := by
    rw [← stands]; simp [State.stands, State.scopeOf?, takeToken_eq]
  generalize opened : openedTask u f d σ type_ s = begun at *
  obtain ⟨t, occurrence⟩ := begun
  dsimp only at scopes variables clock owners items attached signals' intents' writes' cancelled entered slots found named ready
  subst named
  have unbatched : t.batchSignals = [] := signals'.trans signals
  have ran : arrive Registry.hooks ctx f σ source { s.takeToken u with issuing := u, issueNext := 0 } =
      .ok (((t.clearInside ctx.positionLe σ [⟨σ, d, .fresh u 0⟩]).signal (completeOf u d σ)).signal (.endInstance .terminated none)) := by
    unfold arrive takeFlow
    simp only [plain.target, requireScope, stood, ite_true, silent.take, bind, Except.bind, pure, Except.pure,
      show (Listened.silent == Listened.raised) = false from rfl, show (Listened.silent == Listened.silent) = true from rfl,
      Bool.false_eq_true, ite_false, Bool.not_true, Bool.not_false]
    simp only [plain.found, Option.any_some, plain.before, Bool.false_eq_true, ite_false]
    unfold begin
    have opened' : ({ s.takeToken u with issuing := u, issueNext := 0 } : State).beginOccurrence (request d σ f) .element type_ =
        (t, begunTask u f d σ) := opened
    simp only [typed, requireScope, stood, ite_true, role, bind, Except.bind, opened', deferred_unmarked unmarked]
    simp only [dispatch, runStages, entryOf, plain.found, bodyLoop?, eventEntry, plain.role, Laws.Registry.hooks_enterEvent,
      Laws.Work.enterEvent_unframed plain.unframed, Laws.Registry.hooks_arriveThrow,
      bind, Except.bind, List.isEmpty_nil, ite_true, afterEntry, openStage, silent.listen, Option.isNone_none, Bool.not_false,
      Bool.and_self, show (Listened.silent == Listened.raised) = false from rfl,
      show (Listened.silent == Listened.silent) = true from rfl, Bool.false_eq_true, ite_false, Bool.true_and, pure, Except.pure]
    refine (Laws.Propagation.arriveThrow_terminate ctx header payload (begunTask u f d σ) t).trans ?_
    simp only [show (begunTask u f d σ).scope = σ from rfl, plain.ends, ite_true]
    rfl
  have seed : (u == UnitKey.ofRoot .seed) = false := by simpa using unseeded
  have unrun : (s.takeToken u).transitions.contains u = false := by rw [← fresh]; simp [takeToken_eq]
  have empty : (s.takeToken u).batchSignals.length = 0 := by simp [takeToken_eq, signals]
  obtain ⟨found', items', scopes', _, signals'', intents'', writes'', issuing'', bodies⟩ := clearInside_kept (le := ctx.positionLe) t σ ⟨σ, d, .fresh u 0⟩ ready
  generalize cleared : t.clearInside ctx.positionLe σ [⟨σ, d, .fresh u 0⟩] = a at *
  have none_ : a.slots.multiInstanceMap[(⟨σ, d, .fresh u 0⟩ : OccurrenceId)]? = none := by
    rcases bodies ⟨σ, d, .fresh u 0⟩ with none_ | same
    · exact none_
    · rw [same, slots]; exact bodiless
  have queued : a.batchSignals = [] := signals''.trans unbatched
  have two : ((a.signal (completeOf u d σ)).signal (.endInstance .terminated none)).batchSignals = [completeOf u d σ, .endInstance .terminated none] := by
    simp [signal_eq, queued]
  have kept : absorb Registry.hooks ctx 0 ((a.signal (completeOf u d σ)).signal (.endInstance .terminated none)) =
      .ok ((a.signal (completeOf u d σ)).signal (.endInstance .terminated none)) := by
    unfold absorb; rw [two]; rfl
  unfold lift tokenUnit moveToken microStep endingRun
  simp only [unrun, seed, Bool.or_self, Bool.false_eq_true, ite_false, bind, Except.bind, deferred_unmarked unmarked, ran, andThen,
    opened, empty, kept, cleared, Except.mapError]
  rw [plain.target, conclude_two unoffered silent (by simp [signal_eq, writes'', writes', unwritten]) two rfl fun t batch slots' _ _ => by
    have finish : ∀ work : SignalWork, work.acts = [⟨σ, d, .fresh u 0⟩] ∨ work.completion = false → work.ready = none →
        groupKey? ctx t work = .ok none := fun work acts ready' => by
      have fin : finishOf? ctx t work = none := by
        unfold finishOf?
        rcases acts with acts | completion
        · have gone : t.slots.multiInstanceMap[(⟨σ, d, .fresh u 0⟩ : OccurrenceId)]? = none := by
            rw [slots']; simpa [signal_eq] using none_
          simp only [plain.schedule, acts]
          split
          · rename_i body same
            cases same
            rw [gone]; rfl
          · rfl
        · simp only [plain.schedule, completion]
      unfold groupKey? finishKey? readyKey?
      simp only [fin, ready']
      rfl
    exact ⟨finish _ (.inl rfl) rfl, finish _ (.inr rfl) rfl⟩]
  rfl

/-- Queuing both signals reads and writes only the micro-step's running state. -/
theorem queued_local {u : UnitKey} {c e : Signal} {s : State} :
    LocalAt (fun _ => True) (fun s => .ok ((s.signal c).signal e, ())) ⟨Owns u, Owns u⟩ s := by
  refine LocalAt.step (fun _ owned _ => owned) fun s' _ agree => ⟨rfl, fun cell => ?_⟩
  have run := agree _ .running
  simp only [Cell.Agree, runningOf, Prod.mk.injEq] at run
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := run
  cases cell with
  | running => exact .inl ⟨.running, fun _ => by simp only [Cell.Agree, runningOf, signal_eq, r1, r2, r3, r4, r5, r6, r7]⟩
  | _ => exact .inr ⟨by simp [Cell.Agree, signal_eq], by simp [Cell.Agree, signal_eq]⟩

theorem ending_local {ctx : Ctx} (unmarked : Unmarked ctx.program) (unoffered : Unoffered Registry.hooks ctx) (silent : Unlistened ctx) {u : UnitKey}
    (unseeded : u ≠ .ofRoot .seed) {f : FlowId} {σ : ScopeOccurrenceId} {d : ElementId} {header : Header}
    {payload : EventPayload} (plain : EndingTerminate ctx f σ d header payload) {type_ : String} (typed : ctx.program.sourceType? d = some type_)
    {s : State} (at_ : Resting ctx.program s) (fresh : s.transitions.contains u = false) (stands : σ ∈ s.scopeMap) :
    LocalAt (fun t => Resting ctx.program t ∧ SameInside σ s t) (lift (tokenUnit Registry.hooks ctx u (.flow f σ source))) ⟨TermReads u σ s, TermWrites u σ s⟩ s := by
  have issuing : s.issuing = .ofRoot .seed := congrArg Prod.fst at_.running
  have absent := unissued_occurrence at_.formed issuing fresh unseeded σ d 0
  have covers := term_covers (u := u) (σ := σ) (s := s)
  have standing := Std.ExtTreeMap.mem_iff_isSome_getElem?.mp stands
  have whole : Resting ctx.program s ∧ SameInside σ s s := ⟨at_, .refl _ _⟩
  refine LocalAt.congr (f := endingRun ctx u f d σ type_) ?_ whole fun s' at' agree => ?_
  · have kept := openedTask_kept (u := u) (f := f) (d := d) (σ := σ) (type_ := type_) s
    have clearable := opened_clearable (u := u) (f := f) (d := d) (type_ := type_) at_.formed standing (.refl σ s)
    have clears := fun c => opened_clears (c := c) (u := u) (f := f) (d := d) (σ := σ) (type_ := type_) at_.formed issuing
    have ready := opened_ready (u := u) (f := f) (d := d) (σ := σ) (type_ := type_) at_.formed
    unfold endingRun
    refine LocalAt.next (Then := fun t => Clearable σ (openedTask u f d σ type_ s).1 t ∧ t.issuing = u) covers
      ((openedTask_local absent).widen (fun c reads => ?_) (fun c owned => .inl owned) fun c written keyed => .inr (covers c written keyed)) whole
      (fun t' o ran => ?_) fun s' t' o at' agree ran => ?_
    · cases reads with
      | own owned => exact .own owned
      | placed placed => exact .placed placed
    · obtain rfl : (openedTask u f d σ type_ s).1 = t' := congrArg Prod.fst (Except.ok.inj ran)
      have entered := kept.2.2.2.2.2.2.2.2.2.2.1
      have cleared := clearInside_kept (le := ctx.positionLe) (openedTask u f d σ type_ s).1 σ ⟨σ, d, .fresh u 0⟩ ready
      refine LocalAt.next (Then := fun s => s.issuing = u) covers
        (((clear_local clearable).weaken fun _ both => both.1).widen (fun c reads => ?_) (fun c written => clears c written)
          fun c written keyed => .inr (covers c written keyed)) ⟨clearable, entered⟩
        (fun a _ ran => ?_) fun s' a _ at' agree ran => ?_
      · cases reads with
        | cleared written keyed => exact covers c (clears c written) keyed
        | above above => exact .placed (.scope above)
        | instanceId => exact .placed .instanceId
      · cases ok_state ran
        have stands' : ((openedTask u f d σ type_ s).1.clearInside ctx.positionLe σ [⟨σ, d, .fresh u 0⟩]).issuing = u :=
          cleared.2.2.2.2.2.2.2.1.trans entered
        refine LocalAt.next (Then := fun s => s.issuing = u) covers
          (((queued_local (u := u)).weaken (Fewer := fun s => s.issuing = u) fun _ _ => trivial).widen (G := ⟨TermReads u σ s, TermWrites u σ s⟩)
            (fun c reads => .own reads) (fun c owned => .inl owned) fun c written keyed => .inr (covers c written keyed)) stands'
          (fun e _ ran => ?_) fun s' e _ at' _ ran => ?_
        · have entered' : e.issuing = u := by
            cases ok_state ran
            simp [signal_eq, stands']
          refine LocalAt.next (Then := fun _ => True) covers
            ((batchEnded_at (Holds := fun s => s.issuing = u) entered' entered').widen (fun c owned => .own owned) (fun c owned => .inl owned)
              fun c written keyed => .inr (covers c written keyed)) entered'
            (fun _ _ _ => reported_local.widen (fun _ h => h.elim) (fun _ h => h.elim) fun c written keyed => .inr (covers c written keyed))
            fun _ _ _ _ _ _ => trivial
        · cases ok_state ran
          simp [signal_eq, at']
      · cases ok_state ran
        have cleared' := clearInside_kept (le := ctx.positionLe) s' σ ⟨σ, d, .fresh u 0⟩ at'.1.ready
        exact cleared'.2.2.2.2.2.2.2.1.trans at'.2
    · cases ok_state ran
      exact ⟨opened_clearable at'.1.formed (by rw [at'.2.scopes σ (atOrBelow_suffix.mpr (List.suffix_refl _))]; exact standing) at'.2,
        (openedTask_kept (u := u) (f := f) (d := d) (σ := σ) (type_ := type_) s').2.2.2.2.2.2.2.2.2.2.1⟩
  · have ran := agree _ (.own .transition)
    simp only [Cell.Agree] at ran
    exact tokenUnit_ending at'.1 unmarked unoffered silent unseeded
      (by rw [← fresh, Std.ExtTreeMap.contains_eq_isSome_getElem?, Std.ExtTreeMap.contains_eq_isSome_getElem?, ran]) plain typed
      (stands_of at'.1.formed (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [at'.2.scopes σ (atOrBelow_suffix.mpr (List.suffix_refl _))]; exact standing)))

/-! ## What it leaves -/

theorem endingRun_indexes {ctx : Ctx} {u : UnitKey} {f : FlowId} {d : ElementId} {σ : ScopeOccurrenceId} {type_ : String} {s t : State}
    (at_ : Resting ctx.program s) (ran : endingRun ctx u f d σ type_ s = .ok (t, ())) :
    Compact t ∧ VarsBound t ∧ runningOf t = (.ofRoot .seed, 0, [], [], [], [], {}) := by
  obtain ⟨a, _, opened, ran⟩ := andThen_split ran
  obtain ⟨b, _, clears, ran⟩ := andThen_split ran
  obtain ⟨c, _, ends_, ran⟩ := andThen_split ran
  obtain ⟨e, _, ended, last⟩ := andThen_split ran
  obtain rfl := congrArg Prod.fst (Except.ok.inj opened)
  have clears := ok_state clears
  have ends_ := ok_state ends_
  have ended := ok_state ended
  have last := ok_state last
  dsimp only at clears ends_ ended last
  obtain ⟨scopes, variables, _, _, _, _, signals, _⟩ := openedTask_kept (u := u) (f := f) (d := d) (σ := σ) (type_ := type_) s
  have openedBound : VarsBound (openedTask u f d σ type_ s).1 := at_.bound.frame scopes variables
  have compactB : Compact b := clears ▸ clearInside_compact (openedTask_compact at_.compact u f d σ type_) σ _
  have boundB : VarsBound b := clears ▸ clearInside_bound openedBound (scopes ▸ at_.formed.distinct.scopesKeyed) σ _
  have compactC : Compact c := ends_ ▸ compactB.congr (by simp [signal_eq]) (by simp [signal_eq]) (by simp [signal_eq]) (by simp [signal_eq]) (by simp [signal_eq])
  have boundC : VarsBound c := ends_ ▸ boundB.frame (by simp [signal_eq]) (by simp [signal_eq])
  subst ended last
  have compact : Compact (batchEnded u (.arrive f) (some d) σ c) :=
    (queueBatch_compact (journalDraft_compact compactC u (.arrive f) (some d) σ) u fun _ => none).congr rfl rfl rfl rfl rfl
  have bound : VarsBound (batchEnded u (.arrive f) (some d) σ c) :=
    boundC.frame (by simp [batchEnded, queueBatch_grouped_eq, journalDraft_eq]) (by simp [batchEnded, queueBatch_grouped_eq, journalDraft_eq])
  exact ⟨compact.congr rfl rfl rfl rfl rfl, bound.frame rfl rfl, by simp [runningOf, batchEnded, queueBatch_grouped_eq, journalDraft_eq]⟩

theorem ending_settled {ctx : Ctx} {s t : State} (unmarked : Unmarked ctx.program) (unoffered : Unoffered Registry.hooks ctx) (silent : Unlistened ctx) (at_ : Settled ctx.program s)
    {u : UnitKey} {f : FlowId} {σ : ScopeOccurrenceId}
    (queued : s.queuedTokens[u]? = some (.flow f σ source)) {d : ElementId} {header : Header} {payload : EventPayload}
    (plain : EndingTerminate ctx f σ d header payload) {type_ : String} (typed : ctx.program.sourceType? d = some type_)
    (ran : tokenUnit Registry.hooks ctx u (.flow f σ source) s = .ok t) : Settled ctx.program t := by
  obtain ⟨formed, between⟩ := tokenUnit_formed at_.formed at_.between queued ran
  obtain ⟨fresh, unseeded⟩ := ran_fresh ran
  have staged := tokenUnit_ending (source := source) at_.toResting unmarked unoffered silent unseeded fresh plain typed
    (stands_of at_.formed (queued_stands at_.formed queued))
  obtain ⟨compact, bound, running⟩ := endingRun_indexes at_.toResting (staged ▸ lift_ok.mpr ran)
  exact { formed, compact, quiet := tokenUnit_unreported ran, running, bound, between }

/-! ## What it owes -/

theorem ending_confined {ctx : Ctx} (unmarked : Unmarked ctx.program) (unoffered : Unoffered Registry.hooks ctx) (silent : Unlistened ctx) {u : UnitKey}
    {f : FlowId} {σ : ScopeOccurrenceId} {d : ElementId} {header : Header} {payload : EventPayload} (plain : EndingTerminate ctx f σ d header payload)
    {type_ : String} (typed : ctx.program.sourceType? d = some type_) {s t : State} (at_ : Settled ctx.program s)
    (queued : s.queuedTokens[u]? = some (.flow f σ source)) (ran : tokenUnit Registry.hooks ctx u (.flow f σ source) s = .ok t) {base : ScopeOccurrenceId}
    (outside : ¬ Above σ base) (around : ¬ Above base σ) : SameInside base s t := by
  obtain ⟨fresh, unseeded⟩ := ran_fresh ran
  have stands := queued_stands at_.formed queued
  have ran' : endingRun ctx u f d σ type_ s = .ok (t, ()) := tokenUnit_ending at_.toResting unmarked unoffered silent unseeded fresh plain typed
    (stands_of at_.formed stands) ▸ lift_ok.mpr ran
  obtain ⟨a, _, opened, ran⟩ := andThen_split ran'
  obtain ⟨b, _, clears, ran⟩ := andThen_split ran
  obtain ⟨c, _, ends_, ran⟩ := andThen_split ran
  obtain ⟨e, _, ended, last⟩ := andThen_split ran
  obtain rfl := congrArg Prod.fst (Except.ok.inj opened)
  have clearable := opened_clearable (u := u) (f := f) (d := d) (type_ := type_) at_.formed (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp stands) (.refl σ s)
  have first := openedTask_confined (d := d) (type_ := type_) queued outside
  have second := clear_confined (le := ctx.positionLe) clearable (fun one two => (above_linear one two).elim outside around) [⟨σ, d, .fresh u 0⟩]
  have unbatched : c.batchTokens = [] := by
    obtain ⟨draft, made⟩ := clearInside_eq (le := ctx.positionLe) (openedTask u f d σ type_ s).1 σ [⟨σ, d, .fresh u 0⟩]
    rw [ok_state ends_, ok_state clears]
    simp [signal_eq, made, (openedTask_maps (u := u) (f := f) (d := d) (σ := σ) (type_ := type_) s).2.2.1,
      show s.batchTokens = [] from congrArg (·.2.2.1) at_.running]
  rw [ok_state last, ok_state ended]
  have clears := ok_state clears
  have ends_ := ok_state ends_
  dsimp only at clears ends_
  rw [← clears] at second
  subst ends_
  have unbatchedB : b.batchTokens = [] := by simpa [signal_eq] using unbatched
  exact (((first.trans second).trans (.of rfl rfl rfl rfl rfl)).trans
    (.of (by simp [batchEnded, queueBatch_grouped_eq, journalDraft_eq, signal_eq]) (by simp [batchEnded, queueBatch_grouped_eq, journalDraft_eq, signal_eq])
    (by simp [batchEnded, queueBatch_grouped_eq, journalDraft_eq, signal_eq]) (by simp [batchEnded, queueBatch_grouped_eq, journalDraft_eq, signal_eq, unbatchedB])
    (by simp [batchEnded, queueBatch_grouped_eq, journalDraft_eq, signal_eq]))).trans (.of rfl rfl rfl rfl rfl)

theorem ending_beside {ctx : Ctx} {u : UnitKey} {f : FlowId} {σ : ScopeOccurrenceId} {d : ElementId} {header : Header} {payload : EventPayload}
    (plain : EndingTerminate ctx f σ d header payload) {s : State} (formed : WellFormed ctx.program s) (queued : s.queuedTokens[u]? = some (.flow f σ source))
    {entry : ScopeOccurrence} (found : s.scopeMap[σ]? = some entry) (anchors : Removal.Anchors ctx.program (terminated header) entry) {W : Cell → Prop} :
    Beside ctx.program u s (terminateEffect σ d entry s) ⟨TermReads u σ s, W⟩ where
  stands _ places := by cases places; exact Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl)
  seat token seated := ⟨⟨σ, d⟩, rfl, by rw [queued] at seated; cases seated; exact (busyScope_flow f σ source).symm⟩
  named _ names := names.elim False.elim False.elim
  seen _ _ _ reads := by
    cases reads with
    | own owned => cases owned
    | placed placed => cases placed
    | cleared _ keyed => exact (keyed trivial).elim
  outside _ places _ _ _ _ interior named := by
    cases places
    obtain ⟨element, stands, level | active⟩ := interior d named
    · rw [plain.found] at stands; cases stands; rw [Laws.IL.scope?_event] at level; cases level
    · rw [plain.found] at stands; cases stands; rw [Laws.IL.activity?_event] at active; cases active
  rooted _ reaches := ⟨⟨σ, d⟩, rfl, terminate_reaches formed found anchors, terminate_within formed found reaches⟩

/-- What the ending Terminate End's unit owes, beside another removal or not. -/
theorem ending_owed {ctx : Ctx} (unmarked : Unmarked ctx.program) (unoffered : Unoffered Registry.hooks ctx) (silent : Unlistened ctx) {u : UnitKey}
    (unseeded : u ≠ .ofRoot .seed) {f : FlowId} {σ : ScopeOccurrenceId} {d : ElementId} {header : Header}
    {payload : EventPayload} (plain : EndingTerminate ctx f σ d header payload) {type_ : String} (typed : ctx.program.sourceType? d = some type_)
    {s : State} (at_ : Settled ctx.program s) (fresh : s.transitions.contains u = false) {entry : ScopeOccurrence}
    (found : s.scopeMap[σ]? = some entry) (anchors : Removal.Anchors ctx.program (terminated header) entry) (queued : s.queuedTokens[u]? = some (.flow f σ source)) :
    Owed Registry.hooks ctx (.token u (.flow f σ source)) u s (terminateEffect σ d entry s) True := by
  refine token_owed ?_ (fun at_ queued ran => ending_settled unmarked unoffered silent at_ queued plain typed ran)
    fun _ _ ran _ _ outside gone => ending_confined unmarked unoffered silent plain typed at_ queued ran (outside _ rfl) (gone σ (terminate_reaches at_.formed found anchors))
  have reaches := terminate_reaches (d := d) at_.formed found anchors
  have stands : σ ∈ s.scopeMap := Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl)
  refine ⟨_, (ending_local unmarked unoffered silent unseeded plain typed at_.toResting fresh stands).weaken
    fun _ keeping => ⟨keeping.1, keeping.2 σ reaches⟩, ⟨fun c writes => ?_, fun c reads => ?_⟩, .own .taken,
    fun _ => ending_beside plain at_.formed queued found anchors⟩
  · exact writes.elim .own fun cleared => .removed reaches cleared.1 cleared.2.1 cleared.2.2
  · cases reads with
    | own owned => exact .own owned
    | placed placed => exact .placed (place := ⟨σ, d⟩) rfl stands placed
    | cleared cleared keyed => exact .removing reaches keyed cleared.1 cleared.2.1 cleared.2.2

end K5bLayers.Ending

#print axioms K5bLayers.Ending.tokenUnit_ending
#print axioms K5bLayers.Ending.ending_local
#print axioms K5bLayers.Ending.ending_owed
