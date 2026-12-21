module

public import Kernel.Proofs.Concurrency.EqualTerminate
public import Kernel.Laws.Compensation
public import Kernel.Laws.Registry
import all Kernel.IL.Types
import all Kernel.IL.Types.Work
import all Kernel.State
import all Kernel.State.Removal
import all Kernel.State.Occurrence
import all Kernel.State.Summarized
import all Kernel.State.Busy
import all Kernel.Hooks
import all Kernel.Step
import all Kernel.Step.Begin
import all Kernel.Step.Jobs
import all Kernel.Step.Finish
import all Kernel.Step.Stale
import all Kernel.Step.Outputs
import all Kernel.Feature.Work
import all Kernel.Feature.Flow
import all Kernel.Feature.Data
import all Kernel.Feature.Subscriptions
import all Kernel.Feature.Compensation

/-! # Spike (K5b StateSquare calibration): the unit that begins and completes a plain compensation handler

Gate 3's `x`: the signal unit of a handler's begin, `Signal.begin` of a plain Task in a compensation context. The Task
completes with the empty submission, and its absorbed completion's continuation is `Hooks.handlerCompleted`, which
releases the context the run holds. `unitRun_handler` reduces the whole unit to its stages up to the run's `advance`,
taking as premises what the completion reads of the begun state (`Lone`, the context idle, the holder, the run not
ended) and the advance's result `d`; `advance_quiet` (`RunSquare.lean`) supplies `d` at the reached pair. -/

@[expose] public section

namespace K5bStateSquare.HandlerUnit

open Kernel Kernel.Step Kernel.Laws.State Kernel.Proofs.Concurrency.Equal

/-- A plain Task begun as a compensation handler: no inputs, properties, boundaries, frame, loop or timers. -/
structure PlainHandler (ctx : Ctx) (request : BeginRequest) (header : Header) (payload : ActivityPayload) : Prop where
  found : ctx.program.element? request.element = some (.activity header payload)
  work : payload.work = .none
  inputs : payload.envelope.inputs = []
  boundaries : payload.envelope.boundaries = []
  unlooped : payload.envelope.multiInstance = none
  unframed : ctx.program.framesElement (.activity header payload) = false
  handler : ∃ home, request.continuation = .compensation home
  plain : request.reserved = none
  unwritten : request.writes = []
  outputs : payload.envelope.outputs = []
  unhandled : payload.envelope.compensationHandlers = []
  order : ctx.program.options.conditionOrder = .afterOutputs

/-- The begin's occurrence and the state it leaves, with the completion queued. -/
def begun (request : BeginRequest) (type_ : String) (e : State) : State × Occurrence :=
  e.beginOccurrence request .element type_

theorem begin_handler {ctx : Ctx} (unmarked : Unmarked ctx.program) (silent : Unlistened ctx) {request : BeginRequest}
    {header : Header} {payload : ActivityPayload} (plain : PlainHandler ctx request header payload) {type_ : String}
    (typed : ctx.program.sourceType? request.element = some type_) {e : State} (stands : e.stands request.scope = true) :
    dispatchSignal Registry.hooks ctx (.begin request) e =
      .ok ((begun request type_ e).1.signal (.complete (begun request type_ e).2.id .outgoing (.activity .outputSet [] []) .outward)) := by
  obtain ⟨home, continued⟩ := plain.handler
  have role : roleOf ctx.program request = .element := by
    simp [roleOf, continued, Continuation.body?, plain.found, Element.envelope?, plain.unlooped]
  unfold dispatchSignal
  rw [Laws.Step.perform_run (by simp [stale, signalWork, stands]) (by simp [gone, signalWork, beginActs, continued, Continuation.body?])]
  have elem : (begun request type_ e).2.element = request.element := by simp [begun, beginOccurrence_eq plain.plain]
  have roleOcc : (begun request type_ e).2.role = .element := by simp [begun, beginOccurrence_eq plain.plain]
  simp only [signalWork, begin, typed, requireScope, stands, ite_true, role, bind, Except.bind]
  simp only [begun] at elem roleOcc ⊢
  generalize e.beginOccurrence request .element type_ = b at elem roleOcc ⊢
  obtain ⟨t, occ⟩ := b
  dsimp only at elem roleOcc ⊢
  rw [Laws.Step.deferred_unmarked unmarked]
  have mapped : ctx.evaluateMappings (t.evalContext ctx.program occ.scope) [] = .ok (some []) := by
    simp [Ctx.evaluateMappings, Ctx.evaluateMappingsWith, lastWrites, keyed, pure, Except.pure, bind, Except.bind]
  simp only [dispatch, runStages, entryOf, elem, plain.found, bodyLoop?, roleOcc, activityEntry, Laws.Registry.hooks_enterActivity,
    Feature.Work.enterActivity, plain.work, Work.user?, Option.map_none, Option.getD_none, List.isEmpty_nil, ite_true,
    plain.inputs, mapped, Feature.Work.enterLocal, Feature.Work.instanceFrames, plain.unlooped, Option.isSome_none,
    Bool.false_and, Bool.false_eq_true, ite_false, Feature.Work.enterInputs, plain.unframed, Bool.not_false, Bool.and_self,
    Work.call?, Option.any_none, plain.unwritten, bind, Except.bind, pure, Except.pure, afterEntry, openStage, opensBoundaries,
    plain.boundaries, Bool.not_true, Laws.Registry.hooks_openTimers, Feature.Work.openTimers, List.foldlM_nil, silent.listen,
    Option.isNone_none, show (Listened.silent == Listened.raised) = false from rfl,
    show (Listened.silent == Listened.silent) = true from rfl, Laws.Registry.hooks_behaveActivity, Feature.Work.behaveActivity]
  simp only [show (ActivationRole.element == ActivationRole.multiInstanceBody) = false from rfl, Bool.false_eq_true, ite_false,
    Option.map_some, bind, Except.bind, afterEntry, openStage, opensBoundaries, plain.boundaries, List.isEmpty_nil, Bool.not_true,
    Bool.false_and, Bool.false_eq_true, ite_false, Option.isNone_none, Bool.not_false, Bool.true_and, Bool.false_and,
    Feature.Work.openTimers, plain.work, Work.user?, Option.map_none, Option.getD_none, List.foldlM_nil, pure, Except.pure,
    silent.listen, show (Listened.silent == Listened.raised) = false from rfl,
    show (Listened.silent == Listened.silent) = true from rfl, Feature.Work.behaveActivity, Bool.and_self, ite_true]
  rfl

/-! ## The completion: the pipeline, then the run's release -/

open Kernel.Laws.Step in
theorem complete_handler {ctx : Ctx} (unmarked : Unmarked ctx.program) (silent : Unlistened ctx) {request : BeginRequest}
    {header : Header} {payload : ActivityPayload} (plain : PlainHandler ctx request header payload) {type_ : String}
    {occ : Occurrence} (named : occ.element = request.element) (typed : ctx.program.sourceType? occ.element = some type_)
    (continued : ∃ home, occ.continuation = .compensation home) (role : occ.role = .element) (started : occ.begun = true)
    {a : State} (found : a.occurrenceMap[occ.id]? = some occ)
    (lone : Lone occ.id a) :
    complete Registry.hooks ctx occ.id .outgoing (.activity .outputSet [] []) .outward [] a =
      (Feature.Compensation.handlerCompleted ctx occ (a.withoutRecord occ.id)).map
        fun t => t.recordEnd (a.keyOf occ) .completed := by
  obtain ⟨home, continued⟩ := continued
  have seen : a.occurrence? occ.id = some occ := by simp [State.occurrence?, found]
  have element : ctx.program.element? occ.element = some (.activity header payload) := named ▸ plain.found
  have landed : ∀ writer, Registry.hooks.writeOutputs ctx occ.scope [] writer a = .ok a := fun _ => by
    rw [Laws.Registry.hooks_writeOutputs]; rfl
  have outputs : resolveOutputs ctx occ (.activity .outputSet [] []) a = .ok [] := by
    simp [resolveOutputs, element, Laws.IL.envelope?_activity, plain.outputs, Ctx.completionOutputs, Ctx.evaluateMappingsWith,
      lastWrites, Kernel.keyed, pure, Except.pure, bind, Except.bind]
  have uninterrupted : a.interruptedIn occ.id = false := by
    simp [State.interruptedIn, State.localScope?, lone.owns]
  have ownedNone : Feature.Compensation.ownedScope? ctx occ a = none := by
    simp [Feature.Compensation.ownedScope?, element, Laws.IL.scope?_activity]
  have placed : Feature.Compensation.placement ctx occ a = none ∨
      ∃ target, Feature.Compensation.placement ctx occ a = some (none, target) := by
    unfold Feature.Compensation.placement
    simp only [element, Option.bind_some, Laws.IL.envelope?_activity, plain.unhandled, List.head?_nil, Option.bind_none]
    repeat' split
    all_goals first | exact .inl rfl | exact .inr ⟨_, rfl⟩
  have kept : Feature.Compensation.completed ctx occ a = .ok a := by
    unfold Feature.Compensation.completed
    rcases placed with h | ⟨target, h⟩ <;> rw [h]
    simp [ownedNone]
  have removed : a.removeOccurrence ctx.positionLe occ.id = a.withoutRecord occ.id := by
    have owns : (a.withoutRecord occ.id).ownedBy occ.id = [] :=
      (lone.sub (t := a.withoutRecord occ.id) (by rw [withoutRecord_eq]; exact ItemsSub.refl _)
        (by rw [withoutRecord_eq]; exact fun _ _ h => h)).owns
    unfold State.removeOccurrence
    simp only [owns, List.mergeSort_nil, List.foldl_nil]
  have through : listenEnd Registry.hooks ctx occ .outgoing a = .ok (a, true) :=
    Laws.Step.listenEnd_through (.inl (silent.listen _ _ _ _))
  unfold complete
  simp only [seen, typed, State.startReserved, started, ite_true, Laws.Step.offerCaught_nil, Laws.Registry.hooks_leave,
    Feature.Subscriptions.leave, lone.closes, lone.disarms, bind, Except.bind, Laws.Registry.hooks_select, Feature.Flow.select,
    plain.order, through, outputs, landed, uninterrupted, Laws.Registry.hooks_completed, kept, removed, continueAfter,
    continued, Laws.Registry.hooks_handlerCompleted, Laws.Step.deferred_unmarked unmarked, Bool.false_eq_true, ite_false,
    Bool.not_true]
  cases Feature.Compensation.handlerCompleted ctx occ (a.withoutRecord occ.id) <;> rfl

/-- A completed handler whose context is idle and held by a run it does not end advances the run after leaving it. -/
theorem handlerCompleted_release {ctx : Ctx} {occ : Occurrence} {b : State} {owner : CompensationRun}
    (idle : b.idle occ.scope = true) (held : b.slots.compensation.holder? occ.scope = some owner)
    (going : Feature.Compensation.endsRun ctx occ.scope owner = false) :
    Feature.Compensation.handlerCompleted ctx occ b =
      Feature.Compensation.advance ctx owner.scope owner.trigger (Feature.Compensation.leaveContext ctx occ.scope owner b)
        (2 * (ctx.program.elements.length + occ.scope.spine.level) + 1) := by
  unfold Feature.Compensation.handlerCompleted
  simp only [idle, Bool.not_true, Bool.false_eq_true, ite_false, held, Feature.Compensation.runBound]
  rw [show 2 * (ctx.program.elements.length + occ.scope.spine.level) + 2 =
    (2 * (ctx.program.elements.length + occ.scope.spine.level) + 1) + 1 from rfl]
  simp only [Feature.Compensation.release, going, Bool.false_eq_true, ite_false]

/-- The unit's opening. -/
def opened (u : UnitKey) (s : State) : State := { s with queuedSignals := s.queuedSignals.erase u, issuing := u, issueNext := 0 }

/-- The unit after its run advanced to `d`: the end recorded, the batch concluded and the reports emptied. -/
def handlerRun (u : UnitKey) (sig : Signal) (key : OccurrenceKey) (d : State) : State :=
  { batchEnded u (.signal (signalName sig)) none State.root (d.recordEnd key .completed) with reporting := [] }

/-- **The handler's unit is its stages**: its begin, its absorbed completion, the run's release and advance to `d`, and
the unit's end, from a state at rest, given what the completion reads of the begun state. -/
theorem unitRun_handler {ctx : Ctx} {s : State} (at_ : Rested ctx.program s) (unmarked : Unmarked ctx.program)
    (unoffered : Unoffered Registry.hooks ctx) (silent : Unlistened ctx) {u : UnitKey} (unseeded : u ≠ .ofRoot .seed)
    (fresh : s.transitions.contains u = false) (absorbs : Absorbs ctx u) {request : BeginRequest} {header : Header}
    {payload : ActivityPayload} (plain : PlainHandler ctx request header payload) {type_ : String}
    (typed : ctx.program.sourceType? request.element = some type_) (stands : s.stands request.scope = true)
    (schedule : ctx.program.options.branchSchedule = .orderInvariant)
    (lone : Lone (begun request type_ (opened u s)).2.id (begun request type_ (opened u s)).1)
    {owner : CompensationRun} {d : State}
    (idle : ((begun request type_ (opened u s)).1.withoutRecord (begun request type_ (opened u s)).2.id).idle request.scope = true)
    (held : s.slots.compensation.holder? request.scope = some owner)
    (going : Feature.Compensation.endsRun ctx request.scope owner = false)
    (advanced : Feature.Compensation.advance ctx owner.scope owner.trigger
      (Feature.Compensation.leaveContext ctx request.scope owner
        ((begun request type_ (opened u s)).1.withoutRecord (begun request type_ (opened u s)).2.id))
      (2 * (ctx.program.elements.length + request.scope.spine.level) + 1) = .ok d)
    (quietD : d.batchSignals = []) (unwrittenD : d.writes = []) (cleanD : d.draft.cancelled = [])
    (batch : UnitKey) :
    unitRun Registry.hooks ctx (.signal u (.begin request) batch) s =
      .ok (handlerRun u (.begin request) ((begun request type_ (opened u s)).1.keyOf (begun request type_ (opened u s)).2) d) := by
  have run := at_.running
  simp only [runningOf, Prod.mk.injEq] at run
  obtain ⟨_, _, _, signals, _, unwritten, draft⟩ := run
  obtain ⟨home, continued⟩ := plain.handler
  have stands' : (opened u s).stands request.scope = true := by
    rw [← stands]; simp [opened, State.stands, State.scopeOf?]
  have body := begin_handler unmarked silent plain typed stands'
  have shape := beginOccurrence_eq (s := opened u s) plain.plain .element type_
  have named : (begun request type_ (opened u s)).2.element = request.element := by rw [begun, shape]
  have placedIn : (begun request type_ (opened u s)).2.scope = request.scope := by rw [begun, shape]
  have contOcc : (begun request type_ (opened u s)).2.continuation = .compensation home := by rw [begun, shape]; simp [continued]
  have roleOcc : (begun request type_ (opened u s)).2.role = .element := by rw [begun, shape]
  have startedOcc : (begun request type_ (opened u s)).2.begun = true := by rw [begun, shape]
  have foundOcc : (begun request type_ (opened u s)).1.occurrenceMap[(begun request type_ (opened u s)).2.id]? =
      some (begun request type_ (opened u s)).2 := by rw [begun, shape]; simp
  have idOcc : (begun request type_ (opened u s)).2.id = ⟨request.scope, request.element, .fresh u 0⟩ := by
    rw [begun, shape]; rfl
  have bodiless := unissued_body at_.formed (congrArg Prod.fst at_.running) fresh unseeded request.scope request.element 0
  have unbatched : (begun request type_ (opened u s)).1.batchSignals = [] := by rw [begun, shape]; simp [opened, signals]
  have slotsSame : (begun request type_ (opened u s)).1.slots = s.slots := by rw [begun, shape]; simp [opened]
  have issuingT : (begun request type_ (opened u s)).1.issuing = u := by rw [begun, shape]; simp [opened]
  have writesT : (begun request type_ (opened u s)).1.writes = [] := by rw [begun, shape]; simp [opened, unwritten]
  generalize begun request type_ (opened u s) = B at *
  obtain ⟨t, occ⟩ := B
  dsimp only at *
  rw [← placedIn] at idle going advanced held
  have completed := complete_handler unmarked silent plain named (named ▸ typed) ⟨home, contOcc⟩ roleOcc startedOcc foundOcc lone
  have released : Feature.Compensation.handlerCompleted ctx occ (t.withoutRecord occ.id) = .ok d := by
    rw [handlerCompleted_release idle (by simpa [withoutRecord_eq, slotsSame] using held) going, advanced]
  have seen : t.occurrence? occ.id = some occ := by simp [State.occurrence?, foundOcc]
  have absorbed : absorb Registry.hooks ctx 0 (t.signal (.complete occ.id .outgoing (.activity .outputSet [] []) .outward)) =
      .ok (d.recordEnd (t.keyOf occ) .completed) := by
    have back : ({ t.signal (.complete occ.id .outgoing (.activity .outputSet [] []) .outward) with batchSignals := [] } : State) = t := by
      rw [signal_eq, ← unbatched]
    have quiet : offerFiring ctx (t.signal (.complete occ.id .outgoing (.activity .outputSet [] []) .outward)) = false :=
      absorbs _ (by rw [signal_eq]; exact issuingT)
    unfold absorb
    rw [signal_eq] at back quiet ⊢
    have none_ : t.slots.multiInstanceMap[occ.id]? = none := by rw [slotsSame, idOcc]; exact bodiless
    simp only [unbatched, List.nil_append, List.drop_zero, signalWork, finishOf?, schedule, Option.map_none, none_,
      Option.isNone_none, Bool.true_and, List.take_zero] at back quiet ⊢
    simp only [quiet, Bool.not_false, ite_true]
    rw [back, Laws.Step.perform_run (by simp [stale]) (by simp [gone, seen])]
    dsimp only
    rw [completed, released]
    rfl
  have seed : (u == UnitKey.ofRoot .seed) = false := by simpa using unseeded
  have empty : s.batchSignals.length = 0 := by simp [signals]
  unfold unitRun runEnabled microStep handlerRun
  simp only [fresh, seed, Bool.or_self, Bool.false_eq_true, ite_false, bind, Except.bind, pure, Except.pure,
    Laws.Step.deferred_unmarked unmarked, empty]
  have body' : dispatchSignal Registry.hooks ctx (.begin request)
      { s with queuedSignals := s.queuedSignals.erase u, issuing := u, issueNext := 0 } =
      .ok (t.signal (.complete occ.id .outgoing (.activity .outputSet [] []) .outward)) := body
  rw [body']
  dsimp only
  rw [absorbed]
  dsimp only
  rw [conclude_batched unoffered silent (by simp [recordEnd_eq, unwrittenD]) (by simp [recordEnd_eq, cleanD])
    (by simp [recordEnd_eq, quietD]) (by simp [recordEnd_eq, quietD, writeAheadOfEnd])]
  rfl

/-! ## Leaving an emptied context is local -/

/-- A context left with nothing in it: no scope occurrence, occurrence, item or token inside to clear, no retained
record in it, no called instance and no owning occurrence. -/
structure Emptied (le : Issue → Issue → Bool) (X : ScopeOccurrenceId) (st : State) : Prop where
  cleared : st.clearInside le X = st
  unretained : st.slots.compensation.dropRetainedIn [X] = st.slots.compensation
  uncalled : st.calledAt X = []
  ownerless : (st.scopeMap[X]?).bind (·.occurrence) = none

/-- What leaving `X` writes, which it reads as well. -/
inductive LeaveCells (X : ScopeOccurrenceId) (st : State) : Cell → Prop where
  | running : LeaveCells X st .running
  | scope : LeaveCells X st (.scope X)
  | idled : LeaveCells X st (.idled st.issuing)
  | scopeOrdinal {slot : ScopeSlot} : slot.parent = X → LeaveCells X st (.scopeOrdinal slot)
  | occurrenceOrdinal {slot : ScopeSlot} : slot.parent = X → LeaveCells X st (.occurrenceOrdinal slot)
  | binding (name) : LeaveCells X st (.binding X name)
  | bound : LeaveCells X st (.bound X)
  | interrupted : LeaveCells X st (.interrupted X)
  | calls : LeaveCells X st (.calls X)

theorem leaveScope_shape {le : Issue → Issue → Bool} {X : ScopeOccurrenceId} {st : State} (empty : Emptied le X st) :
    ∃ busy reach reported called, st.leaveScope le X = { st with
      scopeMap := st.scopeMap.erase X
      busyCount := busy, reachIn := reach, reporting := reported, calledIn := called
      idled := idleReport st.idled st.issuing ((st.scopeMap[X]?).toList.filterMap (·.parent))
      scopeOrdinals := st.scopeOrdinals.filter fun slot _ => slot.parent != X
      occurrenceOrdinals := st.occurrenceOrdinals.filter fun slot _ => slot.parent != X
      variables := st.variables.erase X
      draft := { st.draft with frames := st.draft.frames ++ st.framesOf [X] }
      interrupted := st.interrupted.erase X
      slots := { st.slots with instances := st.slots.instances.erase X } } := by
  have dropped := empty.unretained
  have owned := empty.ownerless
  apply Exists.intro; apply Exists.intro; apply Exists.intro; apply Exists.intro
  unfold State.leaveScope
  simp only [empty.cleared, empty.uncalled, owned, ownersDrop, eraseCounters_eq, dropped]
  rfl

theorem framesOf_seen {X : ScopeOccurrenceId} {s s' : State} (scopeAgree : (Cell.scope X).Agree s s')
    (bound : (Cell.bound X).Agree s s') (names : ∀ name, (Cell.binding X name).Agree s s') :
    s'.framesOf [X] = s.framesOf [X] := by
  simp only [Cell.Agree] at scopeAgree bound names
  have vars : s'.variables.getD X ∅ = s.variables.getD X ∅ := by
    rw [Std.ExtTreeMap.getD_eq_getD_getElem?, Std.ExtTreeMap.getD_eq_getD_getElem?]
    cases h : s.variables[X]? with
    | none =>
      have : s'.variables[X]? = none := by
        cases h' : s'.variables[X]? with
        | none => rfl
        | some _ => rw [h, h'] at bound; cases bound
      rw [this]
    | some v =>
      cases h' : s'.variables[X]? with
      | none => rw [h, h'] at bound; cases bound
      | some v' =>
        simp only [Option.getD_some]
        exact Std.ExtTreeMap.ext_getElem? fun name => by simpa [h, h'] using names name
  simp only [State.framesOf, List.filterMap_cons, List.filterMap_nil, State.scopeOf?, scopeAgree, vars]

theorem filter_kept {α : Type} (o : Option α) : o.filter (fun _ => true) = o := by cases o <;> rfl

theorem leaveScope_local {le : Issue → Issue → Bool} {X : ScopeOccurrenceId} {st : State} (empty : Emptied le X st) :
    LocalAt (Emptied le X) (fun t => .ok (t.leaveScope le X, ())) ⟨LeaveCells X st, LeaveCells X st⟩ st := by
  refine LocalAt.step (w := fun t : State => (t.leaveScope le X, ())) (fun _ h _ => h) fun s' empty' agree => ⟨rfl, fun c => ?_⟩
  have run := agree _ .running
  simp only [Cell.Agree, runningOf, Prod.mk.injEq] at run
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := run
  have here := agree _ .scope
  have report := agree _ .idled
  simp only [Cell.Agree] at here report
  have frames := framesOf_seen (agree _ .scope) (agree _ .bound) fun name => agree _ (.binding name)
  dsimp only
  obtain ⟨_, _, _, _, shape⟩ := leaveScope_shape empty
  obtain ⟨_, _, _, _, shape'⟩ := leaveScope_shape empty'
  rw [shape, shape']
  cases c
  case running => exact .inl ⟨.running, fun _ => by simp [Cell.Agree, runningOf, r1, r2, r3, r4, r5, r6, r7, frames]⟩
  case scope x =>
    by_cases same : X = x
    · subst same; exact .inl ⟨.scope, fun _ => by simp [Cell.Agree]⟩
    · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, Std.ExtTreeMap.getElem?_erase, same]
  case idled unit =>
    by_cases same : st.issuing = unit
    · subst same
      exact .inl ⟨.idled, fun _ => by
        simp only [Cell.Agree, r1, here]
        exact idleReport_congr _ report⟩
    · refine .inr ⟨?_, ?_⟩
      · simp only [Cell.Agree]; exact idleReport_other _ _ same
      · simp only [Cell.Agree]; exact idleReport_other _ _ (r1 ▸ same)
  case scopeOrdinal slot =>
    by_cases same : slot.parent = X
    · exact .inl ⟨.scopeOrdinal same, fun _ => by simp [Cell.Agree, Std.ExtTreeMap.getElem?_filter, same]⟩
    · have keep : (slot.parent != X) = true := by simp [same]
      refine .inr ⟨?_, ?_⟩ <;> simp only [Cell.Agree, Std.ExtTreeMap.getElem?_filter', keep, filter_kept]
  case occurrenceOrdinal slot =>
    by_cases same : slot.parent = X
    · exact .inl ⟨.occurrenceOrdinal same, fun _ => by simp [Cell.Agree, Std.ExtTreeMap.getElem?_filter, same]⟩
    · have keep : (slot.parent != X) = true := by simp [same]
      refine .inr ⟨?_, ?_⟩ <;> simp only [Cell.Agree, Std.ExtTreeMap.getElem?_filter', keep, filter_kept]
  case binding x name =>
    by_cases same : X = x
    · subst same; exact .inl ⟨.binding name, fun _ => by simp [Cell.Agree]⟩
    · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, Std.ExtTreeMap.getElem?_erase, same]
  case bound x =>
    by_cases same : X = x
    · subst same; exact .inl ⟨.bound, fun _ => by simp [Cell.Agree]⟩
    · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, Std.ExtTreeMap.getElem?_erase, same]
  case interrupted x =>
    by_cases same : X = x
    · subst same; exact .inl ⟨.interrupted, fun _ => by simp [Cell.Agree]⟩
    · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, Std.ExtTreeMap.getElem?_erase, same]
  case calls x =>
    by_cases same : X = x
    · subst same; exact .inl ⟨.calls, fun _ => by simp [Cell.Agree]⟩
    · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, Std.ExtTreeMap.getElem?_erase, same]
  all_goals exact .inr ⟨by simp [Cell.Agree], by simp [Cell.Agree]⟩

end K5bStateSquare.HandlerUnit

#print axioms K5bStateSquare.HandlerUnit.begin_handler
#print axioms K5bStateSquare.HandlerUnit.complete_handler
#print axioms K5bStateSquare.HandlerUnit.unitRun_handler
#print axioms K5bStateSquare.HandlerUnit.leaveScope_local
