module

public import Kernel.Proofs.Concurrency.EqualWoken
public import Kernel.Proofs.Concurrency.EqualSettled
public import Kernel.Proofs.Concurrency.EqualApart
import all Kernel.State
import all Kernel.State.Removal
import all Kernel.Hooks
import all Kernel.Step
import all Kernel.IL.Types.Work
import all Kernel.Step.Begin
import all Kernel.Step.Commit
import all Kernel.Step.Finish
import all Kernel.Step.Jobs
import all Kernel.Step.Stale
import all Kernel.Feature.Work
import all Kernel.Feature.Subscriptions
import all Kernel.Feature.Subscriptions.Conditions
import all Kernel.Feature.Flow
import all Kernel.Feature.Compensation
import all Kernel.Feature.Data
import all Kernel.Laws.IL.Reads

/-! # Spike: a writing Task's unit that wakes open Conditionals

The unit of a token that begins a plain Task: the begin, the outputs, the write, the leave and the end, which offers the write to
the open Conditionals. Its footprint is the writing unit's (`WriterReads`) and the conditions its names decide (`WokenReads`). -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal

open Kernel Kernel.Step Kernel.Laws.State Kernel.Laws.Step Kernel.Feature.Subscriptions
open Kernel.Laws.IL (SameAt)
open Kernel.Laws.Hooks (Declared)

/-! ## The Task -/

/-- `flow` leads to a Task without type, input, boundary, loop, handler or job, with outputs `outputs` and the one
unconditioned outgoing flow `out`, under the schedule P6 is about and conditions read after the outputs. -/
structure PlainWriter (ctx : Ctx) (flow : FlowId) (element : ElementId) (outputs : List Mapping) (out : FlowId) : Prop where
  target : ctx.program.target? flow = some element
  found : ∃ header payload, ctx.program.element? element = some (.activity header payload) ∧ payload.work = .none ∧
    payload.envelope.inputs = [] ∧ payload.envelope.outputs = outputs ∧ payload.envelope.boundaries = [] ∧
    payload.envelope.multiInstance = none ∧ payload.envelope.compensationHandlers = [] ∧ payload.envelope.defaultFlow = none ∧
    (Element.activity header payload).jobBefore = false ∧ (Element.activity header payload).jobAfter = false ∧
    (Element.activity header payload).outgoing = [out]
  flow : ∃ found, ctx.program.flow? out = some found ∧ found.condition = none
  unframed : ∀ found, ctx.program.element? element = some found → ctx.program.framesElement found = false
  writes : outputs ≠ []
  schedule : ctx.program.options.branchSchedule = .orderInvariant
  after : ctx.program.options.conditionOrder = .afterOutputs

/-- What the Task's outputs make, read from the variables seen from `scope` (`Feature.Work.completionOutputs`). -/
def outputsOf (ctx : Ctx) (s : State) (scope : ScopeOccurrenceId) (outputs : List Mapping) : Except Failure (List (String × Value)) :=
  Feature.Work.completionOutputs ctx s.logicalTimeMs .outputSet outputs
    (match ctx.program.options.outputContext with
      | .submission => ([], [])
      | .activityScope => ([], s.visible ctx.program scope)) [] []

/-- Outputs read, of the variables seen from outside, only the names their sources name. -/
theorem completionOutputs_reads {ctx : Ctx} (declared : Declared ctx) {outputs : List Mapping} {nowMs : Nat} {unconsumed : LocalValues}
    {own installed values left right : List (String × Value)} (same : SameAt (mappingReads outputs) left right) :
    Feature.Work.completionOutputs ctx nowMs unconsumed outputs (own, right) installed values =
      Feature.Work.completionOutputs ctx nowMs unconsumed outputs (own, left) installed values := by
  have each : ∀ variables, ctx.evaluateMappingsWith (ctx.outputReads nowMs (variables ++ own) installed right) outputs =
      ctx.evaluateMappingsWith (ctx.outputReads nowMs (variables ++ own) installed left) outputs := by
    intro variables
    unfold Ctx.evaluateMappingsWith
    rw [Laws.Hooks.foldlM_congr fun mapping inside made => ?_]
    obtain ⟨made, available⟩ := made
    have source : ctx.evaluateSource (ctx.outputReads nowMs (variables ++ own) installed right made) mapping.source =
        ctx.evaluateSource (ctx.outputReads nowMs (variables ++ own) installed left made) mapping.source := by
      unfold Ctx.outputReads
      cases ctx.program.options.outputContext with
      | submission => exact Laws.Hooks.evaluateSource_reads declared (context := { variables := installed ++ (variables ++ own) ++ left, nowMs, bounds := ctx.program.options.bounds }) ((same.mapping inside).behind _)
      | activityScope =>
        dsimp only
        exact Laws.Hooks.evaluateSource_reads declared
          (context := { variables := _ ++ left, nowMs, bounds := ctx.program.options.bounds }) ((same.mapping inside).behind _)
    dsimp only
    rw [source]
  unfold Feature.Work.completionOutputs
  simp only [each]

theorem outputsOf_names {ctx : Ctx} (declared : Declared ctx) {scope : ScopeOccurrenceId} {outputs : List Mapping} {s s' : State}
    (agree : ∀ c, EvalAt scope (mappingReads outputs) c → c.Agree s s') : outputsOf ctx s' scope outputs = outputsOf ctx s scope outputs := by
  have seen := visible_sameAt (program := ctx.program) (base := scope) fun c reads => agree c (.seen reads)
  have clock := agree _ .clock
  simp only [Cell.Agree] at clock
  unfold outputsOf
  rw [clock]
  cases ctx.program.options.outputContext with
  | submission => rfl
  | activityScope => exact completionOutputs_reads declared seen

/-- What the outputs make is named by their targets. -/
theorem outputsOf_targets {ctx : Ctx} {s : State} {scope : ScopeOccurrenceId} {outputs : List Mapping} {ws : List (String × Value)}
    (made : outputsOf ctx s scope outputs = .ok ws) : ∀ entry ∈ ws, Laws.IL.Holds (targetsOf outputs) entry.1 := by
  intro entry inside
  unfold outputsOf Feature.Work.completionOutputs at made
  dsimp only at made
  split at made
  · cases made
  · split at made
    · cases made
    · cases made
    · rename_i evaluated
      have found := evaluateMappingsWith_targets evaluated
      split at made <;> cases made <;>
        (obtain ⟨mapping, listed, same⟩ := found entry inside; exact Or.inr (List.mem_map.mpr ⟨mapping, listed, same⟩))

/-- The absorbed completion of the Task, from the state its begin leaves: the write and the leave, or the write's failure. -/
theorem complete_task {ctx : Ctx} {s : State} (formed : WellFormed ctx.program s) (unmarked : Unmarked ctx.program) {u : UnitKey}
    {f : FlowId} {σ : ScopeOccurrenceId} {d : ElementId} {outputs : List Mapping} {out : FlowId}
    (plain : PlainWriter ctx f d outputs out) {typeU : String} (typed : ctx.program.sourceType? d = some typeU)
    (absent : s.occurrenceMap[(⟨σ, d, .fresh u 0⟩ : OccurrenceId)]? = none) {ws : List (String × Value)} {a : State}
    (found : a.occurrenceMap[(⟨σ, d, .fresh u 0⟩ : OccurrenceId)]? = some (begunTask u f d σ)) (items : a.openItems = s.openItems)
    (attached : a.attached = s.attached) (owners : a.owners = s.owners) (scopes : a.scopeMap = s.scopeMap) :
    complete Registry.hooks ctx ⟨σ, d, .fresh u 0⟩ .outgoing ws .outward a =
      (Registry.hooks.writeOutputs ctx σ ws .outward a).map (leftTask (begunTask u f d σ) out) := by
  have seen : a.occurrence? ⟨σ, d, .fresh u 0⟩ = some (begunTask u f d σ) := by simp [State.occurrence?, found]
  cases landed : Registry.hooks.writeOutputs ctx σ ws .outward a with
  | error e =>
    unfold complete
    simp only [seen, typed, State.startReserved, ite_true, Laws.Registry.hooks_leave, Feature.Subscriptions.leave,
      closeOwnItems_none formed absent items, disarm_none formed absent items attached, bind, Except.bind,
      Laws.Registry.hooks_select, Feature.Flow.select, plain.after, landed, Except.map]
  | ok b =>
    obtain ⟨header, payload, element, work, noInputs, outputs_, noBoundaries, noLoop, noHandlers, noDefault, before, after, outgoing⟩ := plain.found
    obtain ⟨flow, flowFound, unconditioned⟩ := plain.flow
    have shape : b.owners = a.owners ∧ b.scopeMap = a.scopeMap := by
      obtain ⟨_, _, rfl⟩ := writeOutputs_shape landed; exact ⟨rfl, rfl⟩
    have none_ : s.ownedBy ⟨σ, d, .fresh u 0⟩ = [] := unowned formed absent
    have owned : ∀ t : State, t.owners = s.owners → t.scopeMap = s.scopeMap → t.ownedBy ⟨σ, d, .fresh u 0⟩ = [] := fun t o c => by
      rw [← none_]; simp [State.ownedBy, o, c]
    have placed : Feature.Compensation.placement ctx (begunTask u f d σ) b = none ∨
        Feature.Compensation.placement ctx (begunTask u f d σ) b = some (none, σ) := by
      unfold Feature.Compensation.placement
      simp only [element, Option.bind_some, Laws.IL.envelope?_activity, Laws.IL.scope?_activity, noHandlers, noLoop, List.head?_nil,
        Option.isSome_none, Bool.false_eq_true, ite_false, Bool.false_and]
      split
      · exact .inl rfl
      · repeat' split
        all_goals first | exact .inl rfl | exact .inr rfl
    have kept : Feature.Compensation.completed ctx (begunTask u f d σ) b = .ok b := by
      unfold Feature.Compensation.completed
      rcases placed with none_ | some_
      · rw [none_]
      · rw [some_]
        simp [Feature.Compensation.ownedScope?, element, Laws.IL.scope?_activity]
    have left : ∀ t : State, Feature.Flow.outflow ctx (begunTask u f d σ) .outgoing t = .ok (t.emit [out] σ) := by
      intro t
      have chosen : Feature.Flow.ownFlows ctx (.activity header payload) (t.evalContext ctx.program σ) = .ok [out] := by
        simp [Feature.Flow.ownFlows, Feature.Flow.inclusiveChoice, Feature.Flow.holding, Feature.Flow.condition, outgoing,
          Laws.IL.envelope?_activity, noDefault, flowFound, unconditioned, bind, Except.bind, pure, Except.pure]
      have order : Feature.Flow.lastFirst (ctx.takeOrder t ⟨σ, d, .fresh u 0⟩) 1 = .ok false ∨
          Feature.Flow.lastFirst (ctx.takeOrder t ⟨σ, d, .fresh u 0⟩) 1 = .ok true := by
        cases ctx.takeOrder t ⟨σ, d, .fresh u 0⟩ <;> simp [Feature.Flow.lastFirst]
      unfold Feature.Flow.outflow
      simp only [element, outgoing, List.isEmpty_cons, Bool.false_and, Bool.false_eq_true, ite_false, chosen, bind, Except.bind]
      unfold Feature.Flow.leaveBy
      have jobs : Feature.Flow.leavesByJobs ctx (begunTask u f d σ) = false := by
        simp [Feature.Flow.leavesByJobs, element, after]
      rcases order with order | order <;>
        simp [order, jobs, Feature.Flow.queued, plain.schedule, bind, Except.bind]
    have removed : b.removeOccurrence ctx.positionLe ⟨σ, d, .fresh u 0⟩ = b.withoutRecord ⟨σ, d, .fresh u 0⟩ := by
      unfold State.removeOccurrence
      simp only [owned (b.withoutRecord ⟨σ, d, .fresh u 0⟩) (by rw [withoutRecord_eq]; exact shape.1.trans owners)
        (by rw [withoutRecord_eq]; exact shape.2.trans scopes), List.mergeSort_nil, List.foldl_nil]
    unfold complete
    simp only [seen, typed, State.startReserved, ite_true, Laws.Registry.hooks_leave, Feature.Subscriptions.leave,
      closeOwnItems_none formed absent items, disarm_none formed absent items attached, bind, Except.bind,
      Laws.Registry.hooks_select, Feature.Flow.select, plain.after, landed, Laws.Registry.hooks_completed, kept, removed,
      continueAfter, Laws.Registry.hooks_outflow, left, deferred_unmarked unmarked, leftTask, Except.map, Bool.false_eq_true, ite_false]

theorem openedTask_midway {ctx : Ctx} {s : State} (at_ : Resting ctx.program s) {u : UnitKey} {f : FlowId} {d : ElementId}
    {σ : ScopeOccurrenceId} {type_ : String} : Midway (begunTask u f d σ) u (openedTask u f d σ type_ s).1 := by
  have run := at_.running
  simp only [runningOf, Prod.mk.injEq] at run
  obtain ⟨_, _, _, signals, intents, _, draft⟩ := run
  obtain ⟨scopes, variables, _, _, _, _, signals', intents', _, cancelled, entered, _, found⟩ :=
    openedTask_kept (u := u) (f := f) (d := d) (σ := σ) (type_ := type_) s
  exact { issuing := entered, stands := found, signals := signals'.trans signals, intents := intents'.trans intents
          cancelled := by rw [cancelled, draft], sound := (Sound.of at_.formed at_.bound).congr scopes variables }

/-! ## The stages -/

/-- `LocalAt.next` where what holds after the first stage may name what it returned. -/
theorem LocalAt.after {α β : Type} {Holds : State → Prop} {Then : α → State → Prop} {f : State → Except Failure (State × α)}
    {g : α → State → Except Failure (State × β)} {F : Footprint} {s : State} (covers : ∀ c, F.writes c → ¬ c.Scan → F.reads c)
    (localF : LocalAt Holds f F s) (holds : Holds s) (localG : ∀ t a, f s = .ok (t, a) → LocalAt (Then a) (g a) F t)
    (keeps : ∀ s' t a, Holds s' → (∀ c, F.reads c → c.Agree s s') → f s' = .ok (t, a) → Then a t) : LocalAt Holds (andThen f g) F s := by
  cases ran : f s with
  | error e => intro s' _ _ t a whole; unfold andThen at whole; rw [ran] at whole; cases whole
  | ok made =>
    obtain ⟨t₀, a₀⟩ := made
    refine LocalAt.next (Then := Then a₀) covers localF holds (fun t a one => ?_) fun s' t a at' agree one => ?_
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj (ran.symm.trans one)); exact localG _ _ ran
    · obtain ⟨_, ran', _⟩ := localF s' at' agree t₀ a₀ ran
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj (ran'.symm.trans one))
      exact keeps s' t a₀ at' agree one

/-- The unit's stages: begun, its outputs read, written, left, and ended. -/
def wakerRun (ctx : Ctx) (u : UnitKey) (f : FlowId) (d : ElementId) (σ : ScopeOccurrenceId) (type_ : String)
    (outputs : List Mapping) (out : FlowId) : State → Except Failure (State × Unit) :=
  andThen (fun s => .ok (openedTask u f d σ type_ s)) fun _ =>
  andThen (fun s => (outputsOf ctx s σ outputs).map (s, ·)) fun ws =>
  andThen (lift (Registry.hooks.writeOutputs ctx σ ws .outward)) fun _ =>
  andThen (fun s => .ok (leftTask (begunTask u f d σ) out s, ())) fun _ =>
  andThen (lift (wokenEnded ctx u (.arrive f) (some d) σ)) fun _ =>
  fun s => .ok ({ s with reporting := [] }, ())

/-- What a plain Task's behaviour does. By `unfold`: rewriting with the function's equation would put that equation, which
names every kind a work waits by, among this module's theorems (KD8). -/
theorem behaveActivity_plain {hooks : Feature.Work.WorkHooks} {ctx : Ctx} {header : Header} {payload : ActivityPayload} {occurrence : Occurrence}
    {inputs : List (String × Value)} {arrived state : State} (work : payload.work = .none) :
    Feature.Work.behaveActivity hooks ctx header payload occurrence inputs arrived state =
      (Feature.Work.completionOutputs ctx state.logicalTimeMs .outputSet payload.envelope.outputs
        (Feature.Work.activityScope ctx state occurrence.id occurrence.scope) [] []).bind fun written =>
          .ok (state.signal (.complete occurrence.id .outgoing written .outward)) := by
  unfold Feature.Work.behaveActivity
  simp only [work]
  first | done | rfl

/-- The Task's arrival leaves its begun occurrence and its completion queued, or the outputs' failure. -/
theorem writer_arrives {ctx : Ctx} {s : State} (formed : WellFormed ctx.program s) (unmarked : Unmarked ctx.program)
    (idle : runningOf s = (.ofRoot .seed, 0, [], [], [], [], {})) {u : UnitKey}
    (unseeded : u ≠ .ofRoot .seed) (fresh : s.transitions.contains u = false) (absorbs : Absorbs ctx u)
    {f : FlowId} {σ : ScopeOccurrenceId} {d : ElementId} {outputs : List Mapping} {out : FlowId}
    (plain : PlainWriter ctx f d outputs out) {type_ : String} (typed : ctx.program.sourceType? d = some type_)
    (stands : s.stands σ = true) :
    arrive Registry.hooks ctx f σ { s.takeToken u with issuing := u, issueNext := 0 } =
      (outputsOf ctx (openedTask u f d σ type_ s).1 σ outputs).map fun ws =>
        (openedTask u f d σ type_ s).1.signal (.complete ⟨σ, d, .fresh u 0⟩ .outgoing ws .outward) := by
  simp only [runningOf, Prod.mk.injEq] at idle
  obtain ⟨issuing, _, tokens, signals, intents, writes, draft⟩ := idle
  obtain ⟨header, payload, element, work, noInputs, outputs_, noBoundaries, noLoop, noHandlers, noDefault, before, after, outgoing⟩ := plain.found
  have absent := unissued_occurrence formed issuing fresh unseeded σ d 0
  have bodiless := unissued_body formed issuing fresh unseeded σ d 0
  obtain ⟨scopes, variables, clock, owners, items, attached, signals', intents', writes', cancelled, entered, slots, found⟩ :=
    openedTask_kept (u := u) (f := f) (d := d) (σ := σ) (type_ := type_) s
  have role : roleOf ctx.program (request d σ f) = .element := by simp [roleOf, element, Laws.IL.envelope?_activity, noLoop]
  have none_ : ∀ c : EvalContext, ctx.evaluateMappings c [] = .ok (some []) := fun c => by
    simp [Ctx.evaluateMappings, Ctx.evaluateMappingsWith, lastWrites, pure, Except.pure, bind, Except.bind, keyed_eq.1]
  have named := openedTask_eq u f d σ type_ s
  have stood : ({ s.takeToken u with issuing := u, issueNext := 0 } : State).stands σ = true := by
    rw [← stands]; simp [State.stands, State.scopeOf?, takeToken_eq]
  generalize opened : openedTask u f d σ type_ s = begun at *
  obtain ⟨t, occurrence⟩ := begun
  dsimp only at scopes variables clock owners items attached signals' intents' writes' cancelled entered slots found named
  subst named
  have local_ : t.localScope? ⟨σ, d, .fresh u 0⟩ = none := by
    have : t.ownedBy ⟨σ, d, .fresh u 0⟩ = [] := by rw [← unowned formed absent]; simp [State.ownedBy, owners, scopes]
    simp [State.localScope?, this]
  unfold arrive
  simp only [plain.target, element, Option.any_some, before, Bool.false_eq_true, ite_false]
  unfold begin
  have opened' : ({ s.takeToken u with issuing := u, issueNext := 0 } : State).beginOccurrence (request d σ f) .element type_ =
      (t, begunTask u f d σ) := opened
  simp only [typed, requireScope, stood, ite_true, role, bind, Except.bind, opened', deferred_unmarked unmarked]
  simp only [dispatch, runStages, entryOf, element, bodyLoop?, activityEntry, Laws.Registry.hooks_enterActivity,
    Laws.Registry.hooks_behaveActivity, Laws.Registry.hooks_openTimers, Feature.Work.openTimers, Feature.Work.enterActivity, noInputs, none_, work,
    bind, Except.bind, Work.call?, Work.user?, Feature.Work.enterLocal, afterEntry, opensBoundaries, noBoundaries, behaveActivity_plain work,
    Laws.IL.envelope?_activity, Option.bind_some, noLoop, Option.map_none, Option.map_some, Option.any_none, List.isEmpty_nil, Option.isNone_none,
    Option.getD_none, List.foldlM_nil, Feature.Work.instanceFrames, Option.isSome_none, Feature.Work.enterInputs, plain.unframed _ element, pure, Except.pure, Bool.not_true, Bool.not_false, Bool.false_and, Bool.and_self, Bool.false_eq_true, ite_true, ite_false, ite_self]
  have framed : Feature.Work.activityScope ctx t ⟨σ, d, .fresh u 0⟩ σ =
      (match ctx.program.options.outputContext with
        | .submission => ([], [])
        | .activityScope => ([], t.visible ctx.program σ)) := by
    unfold Feature.Work.activityScope
    rw [local_]; cases ctx.program.options.outputContext <;> rfl
  simp only [Laws.IL.envelope?_activity, Option.bind_some, noLoop, Option.map_none, ite_self, List.isEmpty_nil, ite_true,
    Option.any_none, Bool.false_eq_true, ite_false, Option.isNone_none, Bool.and_self, Bool.not_true, Bool.false_and,
    outputs_, framed]
  unfold outputsOf
  cases Feature.Work.completionOutputs ctx t.logicalTimeMs .outputSet outputs
    (match ctx.program.options.outputContext with
      | .submission => ([], [])
      | .activityScope => ([], t.visible ctx.program σ)) [] [] <;> rfl

/-- Absorbing that completion writes the outputs and leaves. -/
theorem writer_absorbs {ctx : Ctx} {s : State} (formed : WellFormed ctx.program s) (unmarked : Unmarked ctx.program)
    (idle : runningOf s = (.ofRoot .seed, 0, [], [], [], [], {})) {u : UnitKey}
    (unseeded : u ≠ .ofRoot .seed) (fresh : s.transitions.contains u = false) (absorbs : Absorbs ctx u)
    {f : FlowId} {σ : ScopeOccurrenceId} {d : ElementId} {outputs : List Mapping} {out : FlowId}
    (plain : PlainWriter ctx f d outputs out) {type_ : String} (typed : ctx.program.sourceType? d = some type_)
    (stands : s.stands σ = true) (ws : List (String × Value)) :
    absorb Registry.hooks ctx 0 ((openedTask u f d σ type_ s).1.signal (.complete ⟨σ, d, .fresh u 0⟩ .outgoing ws .outward)) =
      (Registry.hooks.writeOutputs ctx σ ws .outward (openedTask u f d σ type_ s).1).map (leftTask (begunTask u f d σ) out) := by
  simp only [runningOf, Prod.mk.injEq] at idle
  obtain ⟨issuing, _, tokens, signals, intents, writes, draft⟩ := idle
  obtain ⟨header, payload, element, work, noInputs, outputs_, noBoundaries, noLoop, noHandlers, noDefault, before, after, outgoing⟩ := plain.found
  have absent := unissued_occurrence formed issuing fresh unseeded σ d 0
  have bodiless := unissued_body formed issuing fresh unseeded σ d 0
  obtain ⟨scopes, variables, clock, owners, items, attached, signals', intents', writes', cancelled, entered, slots, found⟩ :=
    openedTask_kept (u := u) (f := f) (d := d) (σ := σ) (type_ := type_) s
  have role : roleOf ctx.program (request d σ f) = .element := by simp [roleOf, element, Laws.IL.envelope?_activity, noLoop]
  have none_ : ∀ c : EvalContext, ctx.evaluateMappings c [] = .ok (some []) := fun c => by
    simp [Ctx.evaluateMappings, Ctx.evaluateMappingsWith, lastWrites, pure, Except.pure, bind, Except.bind, keyed_eq.1]
  have named := openedTask_eq u f d σ type_ s
  have stood : ({ s.takeToken u with issuing := u, issueNext := 0 } : State).stands σ = true := by
    rw [← stands]; simp [State.stands, State.scopeOf?, takeToken_eq]
  generalize opened : openedTask u f d σ type_ s = begun at *
  obtain ⟨t, occurrence⟩ := begun
  dsimp only at scopes variables clock owners items attached signals' intents' writes' cancelled entered slots found named
  subst named
  have local_ : t.localScope? ⟨σ, d, .fresh u 0⟩ = none := by
    have : t.ownedBy ⟨σ, d, .fresh u 0⟩ = [] := by rw [← unowned formed absent]; simp [State.ownedBy, owners, scopes]
    simp [State.localScope?, this]
  have unbatched : t.batchSignals = [] := signals'.trans signals
  have back : ({ t.signal (.complete ⟨σ, d, .fresh u 0⟩ .outgoing ws .outward) with batchSignals := [] } : State) = t := by
    rw [signal_eq, ← unbatched]
  have none_ : t.slots.multiInstanceMap[(⟨σ, d, .fresh u 0⟩ : OccurrenceId)]? = none := by rw [slots]; exact bodiless
  have off : ∀ queued, offerFiring ctx { t with batchSignals := queued } = false := fun _ => absorbs _ entered
  unfold absorb
  simp only [signal_eq, unbatched, List.nil_append, List.drop_zero, signalWork, finishOf?, plain.schedule, none_, Option.map_none,
    Option.isNone_none, Bool.true_and, off, Bool.not_false, ite_true, List.take_zero]
  rw [signal_eq, unbatched, List.nil_append] at back
  have seen : t.occurrence? ⟨σ, d, .fresh u 0⟩ = some (begunTask u f d σ) := by simp [State.occurrence?, found]
  rw [back, Laws.Step.perform_run (by simp [stale]) (by simp [gone, seen])]
  exact complete_task formed unmarked plain typed absent found items attached owners scopes

/-- **The unit is its stages**, failures included. -/
theorem tokenUnit_waker {ctx : Ctx} {s : State} (formed : WellFormed ctx.program s) (unmarked : Unmarked ctx.program)
    (idle : runningOf s = (.ofRoot .seed, 0, [], [], [], [], {})) {u : UnitKey}
    (unseeded : u ≠ .ofRoot .seed) (fresh : s.transitions.contains u = false) (absorbs : Absorbs ctx u)
    {f : FlowId} {σ : ScopeOccurrenceId} {d : ElementId} {outputs : List Mapping} {out : FlowId}
    (plain : PlainWriter ctx f d outputs out) {type_ : String} (typed : ctx.program.sourceType? d = some type_)
    (stands : s.stands σ = true) :
    lift (tokenUnit Registry.hooks ctx u (.flow f σ)) s = wakerRun ctx u f d σ type_ outputs out s := by
  have arrives := writer_arrives formed unmarked idle unseeded fresh absorbs plain typed stands
  have absorbing := writer_absorbs formed unmarked idle unseeded fresh absorbs plain typed stands
  simp only [runningOf, Prod.mk.injEq] at idle
  obtain ⟨issuing, _, tokens, signals, intents, writes, draft⟩ := idle
  obtain ⟨_, _, _, _, _, _, signals', intents', _, cancelled, _⟩ := openedTask_kept (u := u) (f := f) (d := d) (σ := σ) (type_ := type_) s
  have seed : (u == UnitKey.ofRoot .seed) = false := by simpa using unseeded
  have unrun : (s.takeToken u).transitions.contains u = false := by rw [← fresh]; simp [takeToken_eq]
  have empty : (s.takeToken u).batchSignals.length = 0 := by simp [takeToken_eq, signals]
  unfold lift tokenUnit moveToken microStep wakerRun
  simp only [unrun, seed, Bool.or_self, Bool.false_eq_true, ite_false, bind, Except.bind, deferred_unmarked unmarked, arrives, andThen, empty]
  generalize (openedTask u f d σ type_ s).1 = t at *
  cases made : outputsOf ctx t σ outputs with
  | error e => rfl
  | ok ws =>
    simp only [Except.map, absorbing]
    cases landed : Registry.hooks.writeOutputs ctx σ ws .outward t with
    | error e =>
      have lifted : lift (Registry.hooks.writeOutputs ctx σ ws .outward) t = .error e := by unfold lift; rw [landed]; rfl
      rw [lifted]
    | ok b =>
      have lifted : lift (Registry.hooks.writeOutputs ctx σ ws .outward) t = .ok (b, ()) := by unfold lift; rw [landed]; rfl
      have written : Written (leftTask (begunTask u f d σ) out b) := by
        obtain ⟨_, _, rfl⟩ := writeOutputs_shape landed
        constructor <;> simp [leftTask, recordEnd_eq, emit_eq, withoutRecord_eq, signals', signals, intents', intents, cancelled, draft]
      dsimp only
      rw [plain.target, conclude_woken Laws.Registry.hooks_written written, lifted]
      dsimp only
      unfold lift
      cases wokenEnded ctx u (.arrive f) (some d) σ (leftTask (begunTask u f d σ) out b) <;> rfl

/-! ## What holds where the writes are offered -/

/-- Between two units, the recorded value of every open Conditional that names what it reads the one its condition has. -/
structure Current (ctx : Ctx) (s : State) : Prop extends Settled ctx.program s where
  recorded : RecordedAt ctx (named ctx) s

section Stages

variable {ctx : Ctx} {u : UnitKey} {f : FlowId} {d : ElementId} {σ : ScopeOccurrenceId} {type_ : String} {outputs : List Mapping} {out : FlowId}

/-- What the unit is given. -/
structure Given (ctx : Ctx) (u : UnitKey) (f : FlowId) (σ : ScopeOccurrenceId) (s : State) : Prop extends Current ctx s where
  fresh : s.transitions.contains u = false
  queued : s.queuedTokens[u]? = some (.flow f σ)

theorem Given.stands {s : State} (at_ : Given ctx u f σ s) : s.stands σ = true := stands_of at_.formed (queued_stands at_.formed at_.queued)

/-- The state after the begin, after the write and after the leave of a unit so given. -/
def Opened (ctx : Ctx) (u : UnitKey) (f : FlowId) (d : ElementId) (σ : ScopeOccurrenceId) (type_ : String) (t : State) : Prop :=
  ∃ s, Given ctx u f σ s ∧ (openedTask u f d σ type_ s).1 = t

def Landed (ctx : Ctx) (u : UnitKey) (f : FlowId) (d : ElementId) (σ : ScopeOccurrenceId) (type_ : String) (outputs : List Mapping) (b : State) : Prop :=
  ∃ t ws, Opened ctx u f d σ type_ t ∧ outputsOf ctx t σ outputs = .ok ws ∧ Registry.hooks.writeOutputs ctx σ ws .outward t = .ok b

theorem Opened.midway {t : State} (opened : Opened ctx u f d σ type_ t) : Midway (begunTask u f d σ) u t := by
  obtain ⟨s, at_, rfl⟩ := opened; exact openedTask_midway at_.toResting

theorem Landed.midway {b : State} (landed : Landed ctx u f d σ type_ outputs b) : Midway (begunTask u f d σ) u b := by
  obtain ⟨t, ws, opened, _, ran⟩ := landed; exact writeOutputs_midway opened.midway ran

/-- The journalled state is well-formed: the registered contract over the arrival and the absorbed completion. -/
theorem left_formed (unmarked : Unmarked ctx.program) (unseeded : u ≠ .ofRoot .seed) (absorbs : Absorbs ctx u)
    (plain : PlainWriter ctx f d outputs out) (typed : ctx.program.sourceType? d = some type_) {b : State}
    (landed : Landed ctx u f d σ type_ outputs b) {cause : Cause} {element : Option ElementId} {owner : ScopeOccurrenceId} :
    WellFormed ctx.program (journalDraft u cause element owner (leftTask (begunTask u f d σ) out b)) := by
  obtain ⟨t, ws, ⟨s, at_, rfl⟩, made, ran⟩ := landed
  have contract := Proofs.Step.registered_contract Proofs.Step.registeredOps_wellFormed Proofs.State.stateFacts
  have phases := Proofs.Step.phases.toClosurePhases
  have pipeline := complete_keeps contract Proofs.Step.bodyPhases Proofs.Step.pipelinePhases Proofs.State.stateFacts
  have arrives := writer_arrives at_.formed unmarked at_.running unseeded at_.fresh absorbs plain typed at_.stands
  have absorbing := writer_absorbs at_.formed unmarked at_.running unseeded at_.fresh absorbs plain typed at_.stands ws
  rw [made] at arrives
  rw [ran] at absorbing
  have entered := phases.enterUnit _ _ _ at_.formed at_.fresh unseeded at_.between
  have taken : TokenTaken .free ctx.program { s with issuing := u, issueNext := 0 } (.flow f σ)
      { (s.takeToken u) with issuing := u, issueNext := 0 } :=
    ⟨(nomatch ·), u, at_.queued, takeToken_issuing s u u 0⟩
  have holds : WellFormed ctx.program { (s.takeToken u) with issuing := u, issueNext := 0 } :=
    takeToken_issuing s u u 0 ▸ Proofs.Step.bodyPhases.untoken _ _ _ rfl entered
  have kept : WellFormed ctx.program ((openedTask u f d σ type_ s).1.signal (.complete ⟨σ, d, .fresh u 0⟩ .outgoing ws .outward)) := by
    obtain ⟨_, target, ⟨_, stands, opened⟩ | ⟨_, begun⟩⟩ := arrive_ok arrives
    · exact contract.standBefore _ _ _ _ _ _ holds stands (fun _ same => by cases same; exact target) opened
    · exact begin_keeps contract Proofs.Step.bodyPhases Proofs.State.stateFacts holds admitted_fresh
        (.inl ⟨rfl, rfl, .inl ⟨_, f, entered, ⟨target, rfl⟩, taken.free⟩⟩) begun
  have absorbed := absorb_keeps Proofs.Step.bodyPhases pipeline kept absorbing
  have unrun : (leftTask (begunTask u f d σ) out b).transitions.contains u = false := by
    obtain ⟨_, _, rfl⟩ := writeOutputs_shape ran
    rw [← at_.fresh]; simp [leftTask, recordEnd_eq, emit_eq, withoutRecord_eq, openedTask, beginOccurrence_eq, takeToken_eq]
  rw [journalDraft_eq]
  exact phases.journal _ _ u _ absorbed (getElem?_of_contains unrun) (by simp) (by simp)

/-- What the unit changed before its writes are offered, as an open item is read: the names its outputs write alone. -/
theorem left_seen {s b : State} (bound : VarsBound s) (formed : WellFormed ctx.program s) {ws : List (String × Value)}
    (targets : ∀ entry ∈ ws, Laws.IL.Holds (targetsOf outputs) entry.1) (ran : Registry.hooks.writeOutputs ctx σ ws .outward (openedTask u f d σ type_ s).1 = .ok b)
    {cause : Cause} {element : Option ElementId} {owner : ScopeOccurrenceId} {j : State}
    (journalled : j = journalDraft u cause element owner (leftTask (begunTask u f d σ) out b)) :
    j.openItems = s.openItems ∧ j.owners = s.owners ∧ j.scopeMap = s.scopeMap ∧ j.logicalTimeMs = s.logicalTimeMs ∧
      ∀ x name, ¬ Laws.IL.Holds (targetsOf outputs) name → (Cell.binding x name).Agree s j := by
  obtain ⟨scopes, variables, clock, owners, items, _⟩ := openedTask_kept (u := u) (f := f) (d := d) (σ := σ) (type_ := type_) s
  have sound : Sound (openedTask u f d σ type_ s).1 := (Sound.of formed bound).congr scopes variables
  obtain ⟨_, _, cells⟩ := (writeOutputs_local ctx σ targets).at sound _ sound (fun c _ => .refl c _) _ () (lift_ok.mpr ran)
  have left : j.openItems = b.openItems ∧ j.owners = b.owners ∧ j.scopeMap = b.scopeMap ∧ j.logicalTimeMs = b.logicalTimeMs ∧ j.variables = b.variables := by
    subst journalled; simp [journalDraft_eq, leftTask, recordEnd_eq, emit_eq, withoutRecord_eq]
  obtain ⟨l1, l2, l3, l4, l5⟩ := left
  have shape := writeOutputs_shape ran
  refine ⟨?_, ?_, ?_, ?_, fun x name unwritten => ?_⟩
  · rw [l1, ← items]; obtain ⟨_, _, rfl⟩ := shape; rfl
  · rw [l2, ← owners]; obtain ⟨_, _, rfl⟩ := shape; rfl
  · rw [l3, ← scopes]; obtain ⟨_, _, rfl⟩ := shape; rfl
  · rw [l4, ← clock]; obtain ⟨_, _, rfl⟩ := shape; rfl
  · have := ((cells (.binding x name)).2 fun h => by cases h with | binding _ held => exact unwritten held).1
    simp only [Cell.Agree, variables] at this
    simp only [Cell.Agree, l5, this]

/-- **A write leaves the recorded value of every condition it does not decide the one it has.** -/
theorem recorded_beside (declared : Declared ctx) {names : NameSet} (some_ : names.names ≠ []) {s j : State} (items : j.openItems = s.openItems) (owners : j.owners = s.owners)
    (scopes : j.scopeMap = s.scopeMap) (clock : j.logicalTimeMs = s.logicalTimeMs)
    (bindings : ∀ x name, ¬ Laws.IL.Holds names name → (Cell.binding x name).Agree s j) (recorded : RecordedAt ctx (named ctx) s) :
    RecordedAt ctx (!woken ctx names ·) j := by
  intro k item found beside trigger detail conditioned kind
  obtain ⟨value, last, read⟩ := recorded k item (items ▸ found) (named_of_beside some_ (by simpa using beside)) trigger detail conditioned kind
  refine ⟨value, last, (reading_seen declared (homeScope_congr owners scopes item) fun c reads => ?_).trans read⟩
  have apart : (expressionReads trigger.condition).meets names = false := by
    unfold itemCondition? at conditioned
    simpa [woken, conditioned] using beside
  cases reads with
  | clock => exact clock
  | seen reads => cases reads with
    | scope _ => simp only [Cell.Agree, scopes]
    | binding _ held =>
      refine bindings _ _ fun written => ?_
      rw [Laws.IL.NameSet.meets_of_holds held written] at apart; cases apart

theorem Landed.offering (declared : Declared ctx) (unmarked : Unmarked ctx.program) (unseeded : u ≠ .ofRoot .seed) (absorbs : Absorbs ctx u)
    (plain : PlainWriter ctx f d outputs out) (typed : ctx.program.sourceType? d = some type_) {b : State}
    (landed : Landed ctx u f d σ type_ outputs b) :
    Offering ctx (targetsOf outputs) u (.arrive f) (some d) σ (leftTask (begunTask u f d σ) out b) where
  toWritten := leftTask_written landed.midway.toWritten
  formed := left_formed unmarked unseeded absorbs plain typed landed
  recorded := by
    obtain ⟨t, ws, ⟨s, at_, rfl⟩, made, ran⟩ := landed
    obtain ⟨items, owners, scopes, clock, bindings⟩ := left_seen at_.bound at_.formed (outputsOf_targets made) ran rfl
    exact recorded_beside declared (by simpa [targetsOf] using plain.writes) items owners scopes clock bindings at_.recorded

end Stages

/-! ## The whole unit -/

/-- What the unit reads: a writing unit's cells, and the conditions its names decide. -/
inductive WakerReads (ctx : Ctx) (u : UnitKey) (σ : ScopeOccurrenceId) (outputs : List Mapping) (s : State) : Cell → Prop where
  | writer {c} : WriterReads ctx u σ outputs s c → WakerReads ctx u σ outputs s c
  | woken {c} : WokenReads ctx (targetsOf outputs) s c → WakerReads ctx u σ outputs s c

/-- What it writes: a writing unit's cells, and what those conditions' items recorded. -/
inductive WakerWrites (ctx : Ctx) (u : UnitKey) (σ : ScopeOccurrenceId) (outputs : List Mapping) (s : State) : Cell → Prop where
  | writer {c} : WriterWrites u σ outputs c → WakerWrites ctx u σ outputs s c
  | woken {c} : WokenWrites (woken ctx (targetsOf outputs)) s c → WakerWrites ctx u σ outputs s c

/-- **The whole unit of a plain writing Task that wakes open Conditionals is local**: the names it reads and writes, the held
entries its writes may release and the conditions they decide. -/
theorem waker_local {ctx : Ctx} [Std.TransCmp ctx.issuerOrder] (edge : ctx.program.options.conditionalRetrigger = .edge) (declared : Declared ctx)
    (unmarked : Unmarked ctx.program) {u : UnitKey} (unseeded : u ≠ .ofRoot .seed) (absorbs : Absorbs ctx u) {f : FlowId} {σ : ScopeOccurrenceId}
    {d : ElementId} {outputs : List Mapping} {out : FlowId} (plain : PlainWriter ctx f d outputs out)
    {type_ : String} (typed : ctx.program.sourceType? d = some type_) {s : State}
    (quiet : ∀ item, AskedIn (woken ctx (targetsOf outputs)) s item → withdrawal ctx item = none) (at_ : Given ctx u f σ s) :
    LocalAt (Current ctx) (lift (tokenUnit Registry.hooks ctx u (.flow f σ)))
      ⟨WakerReads ctx u σ outputs s, WakerWrites ctx u σ outputs s⟩ s := by
  have absent := unissued_occurrence at_.formed (congrArg Prod.fst at_.running) at_.fresh unseeded σ d 0
  have given : ∀ s', Current ctx s' → (∀ c, WakerReads ctx u σ outputs s c → c.Agree s s') → Given ctx u f σ s' := fun s' at' agree => by
    have ran := agree _ (.writer (.own .transition))
    have token := agree _ (.writer (.own .taken))
    simp only [Cell.Agree] at ran token
    exact { toCurrent := at', queued := token.trans at_.queued,
            fresh := by rw [← at_.fresh, Std.ExtTreeMap.contains_eq_isSome_getElem?, Std.ExtTreeMap.contains_eq_isSome_getElem?, ran] }
  refine LocalAt.congr (f := wakerRun ctx u f d σ type_ outputs out) ?_ at_.toCurrent fun s' at' agree =>
    tokenUnit_waker at'.formed unmarked at'.running unseeded (given s' at' agree).fresh absorbs plain typed (given s' at' agree).stands
  have kept := openedTask_kept (u := u) (f := f) (d := d) (σ := σ) (type_ := type_) s
  have first : Opened ctx u f d σ type_ (openedTask u f d σ type_ s).1 := ⟨s, at_, rfl⟩
  have unowning : ∀ (x : ScopeOccurrenceId) (entry : ScopeOccurrence), s.scopeMap[x]? = some entry →
      entry.occurrence ≠ some ⟨σ, d, .fresh u 0⟩ := fun x entry found =>
    ownerless at_.formed absent entry (mem_scopeList.mpr ⟨_, found⟩)
  generalize begun : (openedTask u f d σ type_ s).1 = t at kept first
  obtain ⟨scopes, _, _, owners, items, _, _, _, writes, _, _, slots, _⟩ := kept
  have records : ∀ o : OccurrenceId, o ≠ ⟨σ, d, .fresh u 0⟩ → t.occurrenceMap[o]? = s.occurrenceMap[o]? := by
    intro o other
    rw [← begun]
    simp [openedTask, beginOccurrence_eq, takeToken_eq, Std.ExtTreeMap.getElem?_insert, Ne.symm other]
  have covers : ∀ c, WakerWrites ctx u σ outputs s c → ¬ c.Scan → WakerReads ctx u σ outputs s c := fun c written keyed => by
    cases written with
    | writer written => cases written with
      | own owned => exact .writer (.own owned)
      | binding above held => exact .writer (.landing (.chain (.binding above held)))
    | woken written => cases written with
      | item found held => exact .woken (.item found held)
      | scan _ _ _ => exact absurd trivial keyed
  have place : ∀ {b : State} {c}, b.scopeMap = t.scopeMap → b.occurrenceMap = t.occurrenceMap → OpenReads u σ b c →
      WakerReads ctx u σ outputs s c := fun {b c} scopes' records' reads => by
    cases reads with
    | own owned => exact .writer (.own owned)
    | placed placed => exact .writer (.placed (placed.congr (scopes'.trans scopes) fun x entry o owner found owned stands => by
        rw [records', records o fun same => unowning x entry found (owned.trans (congrArg some same))] at stands
        exact stands))
  unfold wakerRun
  refine LocalAt.after (Then := fun _ => Opened ctx u f d σ type_) covers
    ((openedTask_local absent).widen (fun c reads => ?_) (fun c owned => .writer (.own owned)) fun c written keyed => .inr (covers c written keyed)) at_.toCurrent
    (fun t' o ran => ?_) fun s' t' o at' agree ran => ⟨s', given s' at' agree, congrArg Prod.fst (Except.ok.inj ran)⟩
  · cases reads with
    | own owned => exact .writer (.own owned)
    | placed placed => exact .writer (.placed placed)
  obtain rfl : t = t' := by rw [← begun]; exact congrArg Prod.fst (Except.ok.inj ran)
  refine LocalAt.after (Then := fun ws t => Opened ctx u f d σ type_ t ∧ outputsOf ctx t σ outputs = .ok ws) covers
    ((LocalAt.read (reads := EvalAt σ (mappingReads outputs)) fun s' _ agree => outputsOf_names declared agree).widen
      (fun c reads => .writer (.source reads)) (fun c h => h.elim) fun c written keyed => .inr (covers c written keyed)) first
    (fun t' ws ran => ?_) fun s' t' ws at' _ ran => ?_
  · obtain ⟨rfl, made⟩ := read_split ran
    have targets := outputsOf_targets made
    refine LocalAt.after (Then := fun _ => Landed ctx u f d σ type_ outputs) covers
      (((writeOutputs_local ctx σ targets).at first.midway.sound).weaken (fun _ at' => at'.1.midway.sound) |>.widen
        (fun c reads => ?_) (fun c written => ?_) fun c written keyed => .inr (covers c written keyed)) ⟨first, made⟩
      (fun b _ ran => ?_) fun s' b _ at' _ ran => ⟨_, _, at'.1, at'.2, lift_ok.mp ran⟩
    · cases reads with
      | landing lands => exact .writer (.landing lands)
      | running => exact .writer (.own .running)
    · cases written with
      | running => exact .writer (.own .running)
      | binding above held => exact .writer (.binding above held)
    · have wrote := lift_ok.mp ran
      have landed : Landed ctx u f d σ type_ outputs b := ⟨_, _, first, made, wrote⟩
      have logged : Logged σ (targetsOf outputs) b.writes := writeOutputs_logged targets
        (by rw [writes, show s.writes = [] from congrArg (·.2.2.2.2.2.1) at_.running]; exact fun _ h => (nomatch h)) wrote
      obtain ⟨variables, log, shape⟩ := writeOutputs_shape wrote
      refine LocalAt.after (Then := fun _ => Offering ctx (targetsOf outputs) u (.arrive f) (some d) σ) covers
        ((leftTask_local (out := out) ⟨0, rfl⟩ ⟨1, rfl⟩ landed.midway.toStanding).weaken (fun _ at' => at'.midway.toStanding) |>.widen
          (fun c reads => place (by rw [shape]) (by rw [shape]) reads) (fun c owned => .writer (.own owned))
          fun c written keyed => .inr (covers c written keyed)) landed
        (fun e _ ran => ?_) fun s' e _ at' _ ran => ok_state ran ▸ at'.offering declared unmarked unseeded absorbs plain typed
      obtain rfl := ok_state ran
      dsimp only
      have left := leftTask_kept (occurrence := begunTask u f d σ) (out := out) b
      have offering := landed.offering declared unmarked unseeded absorbs plain typed (out := out)
      have issues : (leftTask (begunTask u f d σ) out b).issuing = u := left.2.2.trans landed.midway.issuing
      have still : (leftTask (begunTask u f d σ) out b).openItems = s.openItems ∧ (leftTask (begunTask u f d σ) out b).owners = s.owners ∧
          (leftTask (begunTask u f d σ) out b).scopeMap = s.scopeMap := by
        rw [shape, ← items, ← owners, ← scopes]; simp [leftTask, recordEnd_eq, emit_eq, withoutRecord_eq]
      refine LocalAt.after (Then := fun _ _ => True) covers
        ((wokenEnded_local edge declared offering fun _ _ _ => contests_quiet fun item asked =>
            quiet item ⟨asked.1, by simpa only [journalDraft_eq, still.1] using asked.2⟩).widen (fun c reads => ?_) (fun c written => ?_)
          fun c written keyed => .inr (covers c written keyed)) offering
        (fun _ _ _ => reported_local.widen (fun _ h => h.elim) (fun _ h => h.elim) fun c written keyed => .inr (covers c written keyed))
        fun _ _ _ _ _ _ => trivial
      · cases reads with
        | woken reads => exact .woken (reads.of_still still.1 still.2.1 still.2.2)
        | ended reads => cases reads with
          | own written => exact .writer (.own (ended_owns issues written))
          | releases reads =>
            have held : (leftTask (begunTask u f d σ) out b).slots.heldMap = s.slots.heldMap := by rw [left.1, shape, ← slots]
            rw [left.2.1] at reads
            refine .writer (.releases logged ?_)
            cases reads with
            | held => exact .held
            | record found may => exact .record (held ▸ found) may
            | scope found may above => exact .scope (held ▸ found) may above
      · cases written with
        | ended written => exact .writer (.own (ended_owns issues written))
        | woken written => exact .woken (written.of_items still.1.symm)
  · obtain ⟨rfl, made⟩ := read_split ran
    exact ⟨at', made⟩

end Kernel.Proofs.Concurrency.Equal
