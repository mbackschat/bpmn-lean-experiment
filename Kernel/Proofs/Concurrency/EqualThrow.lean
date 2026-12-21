module

public import Kernel.Proofs.Concurrency.EqualToken
public import Kernel.Laws.Propagation
import all Kernel.IL.Types
import all Kernel.IL.Footprint
import all Kernel.State.Wait
import all Kernel.Laws.IL.Reads
import all Kernel.State
import all Kernel.State.Busy
import all Kernel.State.Removal
import all Kernel.Hooks
import all Kernel.Step
import all Kernel.Step.Begin
import all Kernel.Step.Jobs
import all Kernel.Step.Finish
import all Kernel.Step.Stale
import all Kernel.Step.Outputs
import all Kernel.Feature.Propagation.Throws
import all Kernel.Feature.Subscriptions
import all Kernel.Feature.Flow
import all Kernel.Feature.Data
import all Kernel.Feature.Compensation

/-! # Spike: the unit of a token that begins an intermediate Signal throw

The unit evaluates, reads every open subscription of its Signal, queues a firing for each and its own completion; with no
receiver the completion runs within it. -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal

open Kernel Kernel.Step Kernel.Laws.State Kernel.Laws.Step Kernel.Feature.Propagation
open Kernel.Laws.Hooks (Declared)

/-- A token on `flow` reaches the intermediate Signal throw `element`, which leaves on its one unconditional flow. -/
structure PlainThrow (ctx : Ctx) (flow : FlowId) (element : ElementId) (header : Header) (payload : EventPayload)
    (record : SignalThrow) (out : FlowId) : Prop where
  target : ctx.program.target? flow = some element
  found : ctx.program.element? element = some (.event header payload)
  role : payload.role = .throw (.signal record)
  placement : payload.placement = .intermediate
  before : (Element.event header payload).jobBefore = false
  unframed : payload.envelope.inputs = [] ∧ ctx.program.framesElement (.event header payload) = false
  after : (Element.event header payload).jobAfter = false
  outgoing : payload.outgoing = [out]
  flow : ∃ found, ctx.program.flow? out = some found ∧ found.condition = none
  schedule : ctx.program.options.branchSchedule = .orderInvariant
  order : ctx.program.options.conditionOrder = .afterOutputs

/-- What the throw evaluates and whom it reaches. -/
structure Heard where
  businessKey : Option String
  variables : List (String × Value)
  address : SignalAddress
  issuer : Option Issuer
  thrower : OccurrenceName
  receivers : List OpenItem
  asynchronous : Bool

def heardAt (ctx : Ctx) (record : SignalThrow) (origin : Origin) (σ : ScopeOccurrenceId) (s : State) : Except Failure Heard := do
  let context := s.evalContext ctx.program σ
  let businessKey ← ctx.evaluateBusinessKey context "signal-business-key-type" record.businessKey
  let variables ← signalPayload ctx context context.variables record
  let address ← thrownAddress ctx context record
  let issuer ← ctx.recordedIssuer s record.asynchronous
  .ok { businessKey, variables, address, issuer, thrower := throwerRef s origin, receivers := ownReceivers ctx s address
        asynchronous := record.asynchronous }

/-- The batches: the broadcast, and behind a receiver's firing the completion. -/
def noted (occurrence : Occurrence) (found : Heard) (s : State) : State :=
  { s with
    batchIntents := s.batchIntents ++ [{ address := found.address, variables := found.variables, businessKey := found.businessKey
                                         origin := found.thrower, issuer := found.issuer }]
    batchSignals := s.batchSignals ++ (if found.receivers.isEmpty then [] else
      found.receivers.map (fun item => .fire item.id (.signal (thrownFiring found.address found.variables found.asynchronous))) ++
        [.complete occurrence.id .outgoing (.values []) .outward]) }

/-- The end of a unit that wrote and cancelled nothing. -/
def batchEnded (unit : UnitKey) (cause : Cause) (element : Option ElementId) (owner : ScopeOccurrenceId) (s : State) : State :=
  { (journalDraft unit cause element owner s).queueBatch unit with issuing := .ofRoot .seed, issueNext := 0 }

abbrev originOf (occurrence : Occurrence) : Origin :=
  { element := occurrence.element, scope := occurrence.scope, activation := occurrence.activation, thrower := occurrence.id }

def throwRun (ctx : Ctx) (u : UnitKey) (f : FlowId) (d : ElementId) (σ : ScopeOccurrenceId) (type_ : String) (record : SignalThrow)
    (origin : Origin) (out : FlowId) : State → Except Failure (State × Unit) :=
  andThen (fun s => .ok (openedTask u f d σ type_ s)) fun _ =>
  andThen (fun s => (heardAt ctx record origin σ s).map (s, ·)) fun found =>
  andThen (fun s => .ok (noted (begunTask u f d σ) found s, ())) fun _ =>
  andThen (fun s => .ok (if found.receivers.isEmpty then leftTask (begunTask u f d σ) out s else s, ())) fun _ =>
  andThen (fun s => .ok (batchEnded u (.arrive f) (some d) σ s, ())) fun _ =>
  fun s => .ok ({ s with reporting := [] }, ())

/-! ## Its completion -/

theorem complete_throw {ctx : Ctx} {s : State} (formed : WellFormed ctx.program s) (unmarked : Unmarked ctx.program) (silent : Unlistened ctx) {u : UnitKey}
    {f : FlowId} {σ : ScopeOccurrenceId} {d : ElementId} {header : Header} {payload : EventPayload} {record : SignalThrow} {out : FlowId}
    (plain : PlainThrow ctx f d header payload record out) {type_ : String} (typed : ctx.program.sourceType? d = some type_)
    (absent : s.occurrenceMap[(⟨σ, d, .fresh u 0⟩ : OccurrenceId)]? = none) {a : State}
    (found : a.occurrenceMap[(⟨σ, d, .fresh u 0⟩ : OccurrenceId)]? = some (begunTask u f d σ)) (items : a.openItems = s.openItems)
    (attached : a.attached = s.attached) (owners : a.owners = s.owners) (scopes : a.scopeMap = s.scopeMap) :
    complete Registry.hooks ctx ⟨σ, d, .fresh u 0⟩ .outgoing (.values []) .outward [] a = .ok (leftTask (begunTask u f d σ) out a) := by
  have seen : a.occurrence? ⟨σ, d, .fresh u 0⟩ = some (begunTask u f d σ) := by simp [State.occurrence?, found]
  obtain ⟨flow, flowFound, unconditioned⟩ := plain.flow
  have none_ : s.ownedBy ⟨σ, d, .fresh u 0⟩ = [] := unowned formed absent
  have owned : ∀ t : State, t.owners = s.owners → t.scopeMap = s.scopeMap → t.ownedBy ⟨σ, d, .fresh u 0⟩ = [] := fun t o c => by
    rw [← none_]; simp [State.ownedBy, o, c]
  have landed : ∀ writer, Registry.hooks.writeOutputs ctx σ [] writer a = .ok a := fun _ => by rw [Laws.Registry.hooks_writeOutputs]; rfl
  have placed : Feature.Compensation.placement ctx (begunTask u f d σ) a = none ∨
      Feature.Compensation.placement ctx (begunTask u f d σ) a = some (none, σ) := by
    unfold Feature.Compensation.placement
    simp only [plain.found, Option.bind_some, Laws.IL.envelope?_event, Laws.IL.scope?_event, Option.bind_none,
      Option.isSome_none, Bool.false_eq_true, ite_false, Bool.false_and]
    split
    · exact .inl rfl
    · split
      · exact .inl rfl
      · split
        · exact .inl rfl
        · exact .inr rfl
  have kept : Feature.Compensation.completed ctx (begunTask u f d σ) a = .ok a := by
    unfold Feature.Compensation.completed
    rcases placed with none_ | some_
    · rw [none_]
    · rw [some_]
      simp [Feature.Compensation.ownedScope?, plain.found, Laws.IL.scope?_event]
  have left : ∀ t : State, Feature.Flow.outflow ctx (begunTask u f d σ) .outgoing t =
      .ok (t.emit [out] σ (Feature.Flow.leaveSource (begunTask u f d σ))) := by
    intro t
    have outgoing : (Element.event header payload).outgoing = [out] := by rw [Laws.IL.outgoing_event]; exact plain.outgoing
    have chosen : Feature.Flow.ownFlows ctx (.event header payload) (t.evalContext ctx.program σ) = .ok [out] := by
      simp [Feature.Flow.ownFlows, Feature.Flow.inclusiveChoice, Feature.Flow.holding, Feature.Flow.condition, outgoing,
        Laws.IL.envelope?_event, flowFound, unconditioned, bind, Except.bind, pure, Except.pure]
    have order : Feature.Flow.lastFirst (ctx.takeOrder t ⟨σ, d, .fresh u 0⟩) 1 = .ok false ∨
        Feature.Flow.lastFirst (ctx.takeOrder t ⟨σ, d, .fresh u 0⟩) 1 = .ok true := by
      cases ctx.takeOrder t ⟨σ, d, .fresh u 0⟩ <;> simp [Feature.Flow.lastFirst]
    unfold Feature.Flow.outflow
    simp only [plain.found, outgoing, List.isEmpty_cons, Bool.false_and, Bool.false_eq_true, ite_false, chosen, bind, Except.bind]
    unfold Feature.Flow.leaveBy
    have jobs : Feature.Flow.leavesByJobs ctx (begunTask u f d σ) = false := by
      simp [Feature.Flow.leavesByJobs, plain.found, plain.after]
    rcases order with order | order <;>
      simp [order, jobs, Feature.Flow.queued, plain.schedule, bind, Except.bind]
  have removed : a.removeOccurrence ctx.positionLe ⟨σ, d, .fresh u 0⟩ = a.withoutRecord ⟨σ, d, .fresh u 0⟩ := by
    unfold State.removeOccurrence
    simp only [owned (a.withoutRecord ⟨σ, d, .fresh u 0⟩) (by rw [withoutRecord_eq]; exact owners)
      (by rw [withoutRecord_eq]; exact scopes), List.mergeSort_nil, List.foldl_nil]
  have uninterrupted : a.interruptedIn ⟨σ, d, .fresh u 0⟩ = false := by
    simp [State.interruptedIn, State.localScope?, owned a owners scopes]
  have through : listenEnd Registry.hooks ctx (begunTask u f d σ) .outgoing a = .ok (a, true) :=
    Laws.Step.listenEnd_through (.inl (silent.listen _ _ _ _))
  unfold complete
  simp only [seen, typed, State.startReserved, ite_true, Laws.Step.offerCaught_nil, Laws.Registry.hooks_leave, Feature.Subscriptions.leave,
    closeOwnItems_none formed absent items, disarm_none formed absent items attached, bind, Except.bind,
    Laws.Registry.hooks_select, Feature.Flow.select, plain.order, through, resolveOutputs, landed, uninterrupted,
    Laws.Registry.hooks_completed, kept, removed,
    continueAfter, Laws.Registry.hooks_outflow, left, deferred_unmarked unmarked, leftTask, Bool.false_eq_true, ite_false, Bool.not_true]

/-! ## Its end -/

/-- A batch none of whose work changes a variable queues no change ahead of what it ends (`writeAheadOfEnd`). -/
theorem writeAheadOfEnd_unchanging {s : State} : ∀ {works : List SignalWork}, (∀ work ∈ works, work.changes = false) →
    writeAheadOfEnd s works = false
  | [], _ => rfl
  | work :: rest, unchanged => by
    simp only [writeAheadOfEnd, unchanged work (.head _), Bool.false_and, Bool.false_or]
    exact writeAheadOfEnd_unchanging fun other inside => unchanged other (.tail _ inside)

/-- `Laws.Step.conclude_ungrouped` with the process end listeners silent in place of a running instance: a unit may end
its instance, and admission refuses every process listener. Like it, the batch queues no change ahead of what it ends
(`ordered`). -/
theorem conclude_batched {ctx : Ctx} (unoffered : Unoffered Registry.hooks ctx) (silent : Unlistened ctx) {unit : UnitKey} {cause : Cause}
    {element : Option ElementId} {owner : ScopeOccurrenceId} {s : State} (unwritten : s.writes = []) (clean : s.draft.cancelled = [])
    (ungrouped : ∀ signal ∈ s.batchSignals,
      groupKey? ctx (journalDraft unit cause element owner s) (signalWork Registry.hooks ctx signal) = .ok none)
    (ordered : writeAheadOfEnd (journalDraft unit cause element owner s) (s.batchSignals.map (signalWork Registry.hooks ctx)) = false) :
    conclude Registry.hooks ctx unit cause element owner s = .ok (batchEnded unit cause element owner s) := by
  have signals : (journalDraft unit cause element owner s).batchSignals = s.batchSignals := by rw [journalDraft_eq]
  have keyed : ∀ l : List Signal, (∀ signal ∈ l,
      groupKey? ctx (journalDraft unit cause element owner s) (signalWork Registry.hooks ctx signal) = .ok none) →
      l.mapM (fun signal => groupKey? ctx (journalDraft unit cause element owner s) (signalWork Registry.hooks ctx signal)) =
        .ok (l.map fun _ => none) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons first rest ih =>
      intro each
      simp only [List.mapM_cons, each first (by simp), ih (fun signal member => each signal (by simp [member])), bind,
        Except.bind, pure, Except.pure, List.map_cons]
  have fresh : ∀ (t : State) (l : List Signal), groupsFresh t (l.map fun _ => none) = true := by
    intro t l
    induction l with
    | nil => exact groupsFresh_nil t
    | cons _ _ ih => simp only [List.map_cons, groupsFresh_none, ih]
  unfold conclude batchEnded
  simp only [clean, List.foldlM_nil, silent.processEnd, pure, Except.pure, bind, Except.bind, unoffered _ _, unwritten,
    queueReleases_nil, signals, keyed _ ungrouped, fresh, Bool.not_true, Bool.false_eq_true, ite_false, ordered]
  have grouped : (fun (index : Nat) => (s.batchSignals.map fun _ => (none : Option UnitKey))[index]?.join) = fun _ => none := by
    funext index
    cases found : s.batchSignals[index]? <;> simp [found]
  rw [grouped]

/-- **The end of a unit that queues its batches under its own keys is local at what it owns**, whatever it queues. -/
theorem batchEnded_at {Holds : State → Prop} {u : UnitKey} {cause : Cause} {element : Option ElementId} {owner : ScopeOccurrenceId} {s : State}
    (holds : Holds s) (issuing : s.issuing = u) :
    LocalAt Holds (fun s => .ok (batchEnded u cause element owner s, ())) ⟨Owns u, Owns u⟩ s := by
  have covers : ∀ c, Owns u c → ¬ c.Scan → Owns u c := fun _ h _ => h
  have same : (fun s => .ok (batchEnded u cause element owner s, ()) : State → Except Failure (State × Unit)) =
      andThen (journal u cause element owner) fun _ s => .ok (closing u [] s, ()) := by
    funext s; simp [andThen, journal, batchEnded, closing]
  rw [same]
  refine LocalAt.next (Then := Any) covers (((journal_local u cause element owner).at holds).widen (fun c h => ?_) (fun c h => ?_)
    fun c h keyed => .inr h) holds (fun t _ ran => ?_) fun _ _ _ _ _ _ => trivial
  · cases h; exact .running
  · rcases h with rfl | rfl
    · exact .running
    · exact .transition
  · have entered : t.issuing = u := by
      cases ok_state ran; simp only [journalDraft_eq]; exact issuing
    have owned : ∀ c, ClosingWrites u [] t c → Owns u c := fun c h => by
      cases h with
      | running => exact .running
      | idled => rw [entered]; exact .idled
      | outbox => exact .outbox
      | token index => exact .token index
      | signal index => rw [batchKey_none (by simp)]; exact .signal _
    exact ((closing_local u []).at trivial).widen owned owned fun c h _ => .inr h

/-! ## The unit is its stages -/

theorem throwSignal_heard {ctx : Ctx} (unmarked : Unmarked ctx.program) {payload : EventPayload} (placement : payload.placement = .intermediate)
    (record : SignalThrow) (origin : Origin) (occurrence : Occurrence) (s : State) (unbatched : s.batchSignals = [])
    (own : s.ownScope occurrence.id occurrence.scope = occurrence.scope) :
    throwSignal ctx payload record origin occurrence s = (heardAt ctx record origin occurrence.scope s).map fun found =>
      if found.receivers.isEmpty then (noted occurrence found s).signal (.complete occurrence.id .outgoing (.values []) .outward) else noted occurrence found s := by
  have visible : s.visible ctx.program occurrence.scope = (s.evalContext ctx.program occurrence.scope).variables := by
    simp only [Laws.Hooks.evalContext_eq]
  have leave : throwLeave payload = .outgoing := by simp only [throwLeave, placement]
  unfold throwSignal heardAt
  simp only [own, visible, crossed_unmarked unmarked, bind, Except.bind, Bool.false_eq_true, ite_false, leave]
  cases ctx.evaluateBusinessKey (s.evalContext ctx.program occurrence.scope) "signal-business-key-type" record.businessKey with
  | error e => rfl
  | ok key =>
    dsimp only
    cases signalPayload ctx (s.evalContext ctx.program occurrence.scope) (s.evalContext ctx.program occurrence.scope).variables record with
    | error e => rfl
    | ok variables =>
      dsimp only
      cases thrownAddress ctx (s.evalContext ctx.program occurrence.scope) record with
      | error e => rfl
      | ok address =>
        dsimp only
        cases ctx.recordedIssuer s record.asynchronous with
        | error e => rfl
        | ok issuer =>
          dsimp only [Except.map]
          rw [signals_fold]
          cases ownReceivers ctx s address with
          | nil => simp [noted, signal_eq, unbatched]
          | cons first rest => simp [noted, signal_eq, unbatched]

theorem tokenUnit_throw {ctx : Ctx} {s : State} (at_ : Resting ctx.program s) (unmarked : Unmarked ctx.program)
    (unoffered : Unoffered Registry.hooks ctx) (silent : Unlistened ctx) {u : UnitKey} (unseeded : u ≠ .ofRoot .seed) (fresh : s.transitions.contains u = false) (absorbs : Absorbs ctx u)
    {f : FlowId} {σ : ScopeOccurrenceId} {d : ElementId} {header : Header} {payload : EventPayload} {record : SignalThrow} {out : FlowId}
    (plain : PlainThrow ctx f d header payload record out) {type_ : String} (typed : ctx.program.sourceType? d = some type_)
    (stands : s.stands σ = true) {source : Option FlowSource} :
    lift (tokenUnit Registry.hooks ctx u (.flow f σ source)) s =
      (throwRun ctx u f d σ type_ record { originOf (begunTask u f d σ) with element := header.id } out s).mapError (located (some d) u s) := by
  have run := at_.running
  simp only [runningOf, Prod.mk.injEq] at run
  obtain ⟨_, _, _, signals, intents, unwritten, draft⟩ := run
  have formed := at_.formed
  have issuing : s.issuing = .ofRoot .seed := congrArg Prod.fst at_.running
  have absent := unissued_occurrence formed issuing fresh unseeded σ d 0
  have bodiless := unissued_body formed issuing fresh unseeded σ d 0
  have role : roleOf ctx.program (request d σ f) = .element := by simp [roleOf, plain.found, Laws.IL.envelope?_event]
  have named := openedTask_eq u f d σ type_ s
  obtain ⟨scopes, variables, clock, owners, items, attached, signals', intents', writes', cancelled, entered, slots, found⟩ :=
    openedTask_kept (u := u) (f := f) (d := d) (σ := σ) (type_ := type_) s
  have stood : ({ s.takeToken u with issuing := u, issueNext := 0 } : State).stands σ = true := by
    rw [← stands]; simp [State.stands, State.scopeOf?, takeToken_eq]
  generalize opened : openedTask u f d σ type_ s = begun at *
  obtain ⟨t, occurrence⟩ := begun
  dsimp only at scopes variables clock owners items attached signals' intents' writes' cancelled entered slots found named
  subst named
  have unbatched : t.batchSignals = [] := signals'.trans signals
  have own : t.ownScope (begunTask u f d σ).id σ = σ := begun_frameless formed absent owners scopes
  have ran : arrive Registry.hooks ctx f σ source { s.takeToken u with issuing := u, issueNext := 0 } =
      throwSignal ctx payload record { originOf (begunTask u f d σ) with element := header.id } (begunTask u f d σ) t := by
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
      Bool.and_self, arriveThrow, show (Listened.silent == Listened.raised) = false from rfl,
      show (Listened.silent == Listened.silent) = true from rfl, Bool.false_eq_true, ite_false, Bool.true_and, pure, Except.pure]
    rfl
  have seed : (u == UnitKey.ofRoot .seed) = false := by simpa using unseeded
  have unrun : (s.takeToken u).transitions.contains u = false := by rw [← fresh]; simp [takeToken_eq]
  have empty : (s.takeToken u).batchSignals.length = 0 := by simp [takeToken_eq, signals]
  have none_ : t.slots.multiInstanceMap[(⟨σ, d, .fresh u 0⟩ : OccurrenceId)]? = none := by rw [slots]; exact bodiless
  have off : ∀ b : State, b.issuing = t.issuing → offerFiring ctx b = false := fun _ same => absorbs _ (same.trans entered)
  rw [show located (some d) u s = located (some d) u (s.takeToken u) by simp [located, takeToken_eq]]
  unfold lift tokenUnit moveToken microStep throwRun
  simp only [unrun, seed, Bool.or_self, Bool.false_eq_true, ite_false, bind, Except.bind, deferred_unmarked unmarked, ran, andThen,
    opened, empty, throwSignal_heard unmarked plain.placement record _ _ t unbatched own, plain.target, located]
  cases heardAt ctx record { originOf (begunTask u f d σ) with element := header.id } σ t with
  | error e => rfl
  | ok heard =>
    dsimp only [Except.map]
    by_cases alone : heard.receivers.isEmpty = true
    · have shape : noted (begunTask u f d σ) heard t = { t with batchIntents := (noted (begunTask u f d σ) heard t).batchIntents } := by
        simp [noted, alone]
      generalize (noted (begunTask u f d σ) heard t).batchIntents = intents'' at shape
      have seen : (noted (begunTask u f d σ) heard t).occurrence? ⟨σ, d, .fresh u 0⟩ = some (begunTask u f d σ) := by
        rw [shape]; simp [State.occurrence?, found]
      have absorbed : absorb Registry.hooks ctx 0 ((noted (begunTask u f d σ) heard t).signal (.complete ⟨σ, d, .fresh u 0⟩ .outgoing (.values []) .outward)) =
          .ok (leftTask (begunTask u f d σ) out (noted (begunTask u f d σ) heard t)) := by
        have back : ({ (noted (begunTask u f d σ) heard t).signal (.complete ⟨σ, d, .fresh u 0⟩ .outgoing (.values []) .outward) with batchSignals := [] } : State) =
            noted (begunTask u f d σ) heard t := by rw [signal_eq, shape, ← unbatched]
        have queued : (noted (begunTask u f d σ) heard t).batchSignals = [] := by rw [shape]; exact unbatched
        have slots' : (noted (begunTask u f d σ) heard t).slots.multiInstanceMap[(⟨σ, d, .fresh u 0⟩ : OccurrenceId)]? = none := by rw [shape]; exact none_
        have quiet : offerFiring ctx ((noted (begunTask u f d σ) heard t).signal (.complete ⟨σ, d, .fresh u 0⟩ .outgoing (.values []) .outward)) = false :=
          off _ (by rw [signal_eq, shape])
        unfold absorb
        rw [signal_eq] at back quiet ⊢
        simp only [queued, List.nil_append, List.drop_zero, signalWork, finishOf?, plain.schedule, slots', Option.map_none,
          Option.isNone_none, Bool.true_and, List.take_zero] at back quiet ⊢
        simp only [quiet, Bool.not_false, ite_true]
        rw [back, Laws.Step.perform_run (by simp [stale]) (by simp [gone, seen])]
        have done := complete_throw (a := noted (begunTask u f d σ) heard t) formed unmarked silent plain typed absent (by rw [shape]; exact found)
          (by rw [shape]; exact items) (by rw [shape]; exact attached) (by rw [shape]; exact owners) (by rw [shape]; exact scopes)
        dsimp only
        rw [done]
        rfl
      have signals'' : (leftTask (begunTask u f d σ) out (noted (begunTask u f d σ) heard t)).batchSignals = [] := by
        rw [shape]; simp [leftTask, recordEnd_eq, emit_eq, withoutRecord_eq, unbatched]
      simp only [alone, ite_true]
      rw [absorbed]
      dsimp only
      rw [conclude_batched unoffered silent (by rw [shape]; simp [leftTask, recordEnd_eq, emit_eq, withoutRecord_eq, writes', unwritten])
        (by rw [shape]; simp [leftTask, recordEnd_eq, emit_eq, withoutRecord_eq, cancelled, draft]) (by rw [signals'']; exact fun _ h => (nomatch h))
        (by rw [signals'']; rfl)]
      rfl
    · have queued : (noted (begunTask u f d σ) heard t).batchSignals = heard.receivers.map (fun item => .fire item.id (.signal (thrownFiring heard.address heard.variables heard.asynchronous))) ++
          [.complete (begunTask u f d σ).id .outgoing (.values []) .outward] := by simp [noted, alone, unbatched]
      have many : ∀ sole, (noted (begunTask u f d σ) heard t).batchSignals.drop 0 ≠ [sole] := by
        intro sole same
        rw [queued] at same
        have := congrArg List.length same
        simp only [List.drop_zero, List.length_append, List.length_map, List.length_singleton] at this
        exact alone (List.isEmpty_iff.mpr (List.length_eq_zero_iff.mp (by omega)))
      simp only [alone, Bool.false_eq_true, ite_false]
      rw [absorb_unsole many]
      dsimp only
      have ungrouped : ∀ signal ∈ (noted (begunTask u f d σ) heard t).batchSignals,
          groupKey? ctx (journalDraft u (.arrive f) (some d) σ (noted (begunTask u f d σ) heard t)) (signalWork Registry.hooks ctx signal) =
            .ok none := by
        intro signal inside
        rw [queued] at inside
        rcases List.mem_append.mp inside with fires | completes
        · obtain ⟨item, _, rfl⟩ := List.mem_map.mp fires
          simp [groupKey?, finishKey?, finishOf?, readyKey?, signalWork, plain.schedule, bind, Except.bind]
        · rw [List.mem_singleton.mp completes]
          have none_' : (journalDraft u (.arrive f) (some d) σ (noted (begunTask u f d σ) heard t)).slots.multiInstanceMap[(⟨σ, d, .fresh u 0⟩ : OccurrenceId)]? = none := by
            rw [← none_]; simp [journalDraft_eq, noted]
          simp [groupKey?, finishKey?, finishOf?, readyKey?, signalWork, plain.schedule, none_', bind, Except.bind]
      have ordered : writeAheadOfEnd (journalDraft u (.arrive f) (some d) σ (noted (begunTask u f d σ) heard t))
          ((noted (begunTask u f d σ) heard t).batchSignals.map (signalWork Registry.hooks ctx)) = false := by
        rw [queued]
        refine writeAheadOfEnd_unchanging fun work inside => ?_
        obtain ⟨signal, member, rfl⟩ := List.mem_map.1 inside
        rcases List.mem_append.1 member with fires | completes
        · obtain ⟨item, _, rfl⟩ := List.mem_map.1 fires; rfl
        · rw [List.mem_singleton.1 completes]; rfl
      rw [conclude_batched unoffered silent (by simp [noted, writes', unwritten]) (by simp [noted, cancelled, draft]) ungrouped ordered]
      rfl

/-! ## It is local -/

/-- What the unit reads: its own cells, the place it runs in, the names its element reads as it begins, and the open
subscriptions of the Signal it throws with the places that order them. -/
inductive ThrowsReads (ctx : Ctx) (u : UnitKey) (σ : ScopeOccurrenceId) (names : NameSet) (record : SignalThrow) (s : State) : Cell → Prop where
  | own {c} : Owns u c → ThrowsReads ctx u σ names record s c
  | placed {c} : Placed s σ c → ThrowsReads ctx u σ names record s c
  | source {c} : EvalAt σ names c → ThrowsReads ctx u σ names record s c
  | receivers {address c} : thrownAddress ctx (s.evalContext ctx.program σ) record = .ok address → ReceiverReads address s c →
      ThrowsReads ctx u σ names record s c

theorem heardAt_names {ctx : Ctx} (declared : Declared ctx) (unmarked : Unmarked ctx.program)
    (invariant : ctx.program.options.branchSchedule = .orderInvariant) {header : Header} {payload : EventPayload} {record : SignalThrow}
    (role : payload.role = .throw (.signal record)) {origin : Origin} {σ : ScopeOccurrenceId} (scope : origin.scope = σ) {u : UnitKey} {s s' : State}
    (agree : ∀ c, ThrowsReads ctx u σ (beginReads ctx.program (.event header payload)) record s c → c.Agree s s') :
    heardAt ctx record origin σ s' = heardAt ctx record origin σ s := by
  obtain ⟨variables, context, alike⟩ := evalContext_sameAt (program := ctx.program) fun c reads => agree c (.source reads)
  obtain ⟨name, copies, key⟩ := Laws.IL.throwReads_begins (Laws.IL.event?_event header payload)
    (show payload.throw? = some (.signal record) by simp only [EventPayload.throw?, role]) alike
  have thrower : throwerRef s' origin = throwerRef s origin := by
    simp only [throwerRef, scope]
    rw [instanceOf_seen (fun c seen => by cases seen with | scope above => exact agree _ (.placed (.scope above))) (agree _ (.placed .instanceId))]
  have issuers : ctx.recordedIssuer s' record.asynchronous = ctx.recordedIssuer s record.asynchronous := by
    simp only [Ctx.recordedIssuer, crossed_unmarked unmarked]
  unfold heardAt
  rw [context]
  dsimp only
  rw [Laws.Hooks.evaluateBusinessKey_reads declared key, Laws.Propagation.signalPayload_reads declared copies, Laws.Propagation.thrownAddress_reads declared name,
    issuers, thrower]
  cases addressed : thrownAddress ctx (s.evalContext ctx.program σ) record with
  | error e => rfl
  | ok address =>
    have receivers := ownReceivers_congr invariant fun c reads => agree c (.receivers addressed reads)
    simp only [bind, Except.bind, receivers]

theorem noted_local {Holds : State → Prop} {u : UnitKey} (occurrence : Occurrence) (found : Heard) {s : State} :
    LocalAt Holds (fun s => .ok (noted occurrence found s, ())) ⟨Owns u, Owns u⟩ s := by
  refine LocalAt.step (w := fun s => (noted occurrence found s, ())) (fun _ owned _ => owned) fun s' _ agree => ⟨rfl, fun c => ?_⟩
  have run := agree _ .running
  simp only [Cell.Agree, runningOf, Prod.mk.injEq] at run
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := run
  cases c
  case running => exact .inl ⟨.running, fun _ => by simp [Cell.Agree, runningOf, noted, r1, r2, r3, r4, r5, r6, r7]⟩
  all_goals exact .inr ⟨rfl, rfl⟩

theorem noted_standing {occurrence : Occurrence} {u : UnitKey} {found : Heard} {s : State} (standing : Standing occurrence u s) :
    Standing occurrence u (noted occurrence found s) := ⟨standing.issuing, standing.stands⟩

/-- **The unit of a token that begins a Signal throw is local**, at what it owns, the names its element reads as it begins,
and the open subscriptions of the Signal it throws. -/
theorem throw_local {ctx : Ctx} (declared : Declared ctx) (unmarked : Unmarked ctx.program) (unoffered : Unoffered Registry.hooks ctx) {u : UnitKey}
    (unseeded : u ≠ .ofRoot .seed) (absorbs : Absorbs ctx u) {f : FlowId} {σ : ScopeOccurrenceId} {d : ElementId} {header : Header}
    {payload : EventPayload} {record : SignalThrow} {out : FlowId} (plain : PlainThrow ctx f d header payload record out) {type_ : String}
    (typed : ctx.program.sourceType? d = some type_) {s : State} (at_ : Resting ctx.program s)
    (fresh : s.transitions.contains u = false) (stands : s.stands σ = true) (silent : Unlistened ctx) {source : Option FlowSource} :
    LocalAt (Resting ctx.program) (lift (tokenUnit Registry.hooks ctx u (.flow f σ source)))
      ⟨ThrowsReads ctx u σ (beginReads ctx.program (.event header payload)) record s, Owns u⟩ s := by
  have issuing : s.issuing = .ofRoot .seed := congrArg Prod.fst at_.running
  have absent := unissued_occurrence at_.formed issuing fresh unseeded σ d 0
  have covers : ∀ c, Owns u c → ¬ c.Scan → ThrowsReads ctx u σ (beginReads ctx.program (.event header payload)) record s c := fun _ owned _ => .own owned
  refine LocalAt.located (f := throwRun ctx u f d σ type_ record { originOf (begunTask u f d σ) with element := header.id } out) ?_ at_ fun s' at' agree => ?_
  · have kept := openedTask_kept (u := u) (f := f) (d := d) (σ := σ) (type_ := type_) s
    have opened : Standing (begunTask u f d σ) u (openedTask u f d σ type_ s).1 := ⟨kept.2.2.2.2.2.2.2.2.2.2.1, kept.2.2.2.2.2.2.2.2.2.2.2.2⟩
    have unowning : ∀ (x : ScopeOccurrenceId) (entry : ScopeOccurrence), s.scopeMap[x]? = some entry →
        entry.occurrence ≠ some ⟨σ, d, .fresh u 0⟩ := fun x entry found =>
      ownerless at_.formed absent entry (mem_scopeList.mpr ⟨_, found⟩)
    generalize begun : (openedTask u f d σ type_ s).1 = t at kept opened
    obtain ⟨scopes, variables, clock, _, items, _, _, _, _, _, _, _, _⟩ := kept
    have records : ∀ o : OccurrenceId, o ≠ ⟨σ, d, .fresh u 0⟩ → t.occurrenceMap[o]? = s.occurrenceMap[o]? := by
      intro o other
      rw [← begun]
      simp [openedTask, beginOccurrence_eq, takeToken_eq, Std.ExtTreeMap.getElem?_insert, Ne.symm other]
    have place : ∀ {b : State} {c}, b.scopeMap = t.scopeMap → b.occurrenceMap = t.occurrenceMap → Placed b σ c → Placed s σ c :=
      fun {b c} scopes' records' placed => placed.congr (scopes'.trans scopes) fun x entry o owner found owned stands => by
        rw [records', records o fun same => unowning x entry found (owned.trans (congrArg some same))] at stands
        exact stands
    have context : t.evalContext ctx.program σ = s.evalContext ctx.program σ := by
      simp only [Laws.Hooks.evalContext_eq, visible_congr scopes variables ctx.program σ, clock]
    unfold throwRun
    refine LocalAt.next (Then := Standing (begunTask u f d σ) u) covers
      ((openedTask_local absent).widen (fun c reads => ?_) (fun c owned => owned) fun c written keyed => .inr (covers c written keyed)) at_
      (fun t' o ran => ?_) fun s' t' o at' _ ran => ?_
    · cases reads with
      | own owned => exact .own owned
      | placed placed => exact .placed placed
    · obtain rfl : t = t' := by rw [← begun]; exact congrArg Prod.fst (Except.ok.inj ran)
      refine LocalAt.next (Then := Standing (begunTask u f d σ) u) covers
        ((LocalAt.read (reads := ThrowsReads ctx u σ (beginReads ctx.program (.event header payload)) record t) fun s' _ agree =>
          heardAt_names declared unmarked plain.schedule plain.role rfl agree).widen (fun c reads => ?_) (fun c h => h.elim)
            fun c written keyed => .inr (covers c written keyed)) opened
        (fun t' found ran => ?_) fun s' t' found at' _ ran => (read_split ran).1 ▸ at'
      · cases reads with
        | own owned => exact .own owned
        | placed placed => exact .placed (place rfl rfl placed)
        | source reads => exact .source reads
        | receivers addressed reads =>
          rw [context] at addressed
          refine .receivers addressed ?_
          cases reads with
          | waiting => exact .waiting
          | seen found waits chain => exact .seen (items ▸ found) waits chain
          | instanceId => exact .instanceId
          | suspension found waits above => exact .suspension (items ▸ found) waits above
      obtain rfl := (read_split ran).1
      refine LocalAt.next (Then := Standing (begunTask u f d σ) u) covers
        ((noted_local _ found).widen (fun c owned => .own owned) (fun c owned => owned) fun c written keyed => .inr (covers c written keyed)) opened
        (fun b _ ran => ?_) fun s' b _ at' _ ran => ok_state ran ▸ noted_standing at'
      cases ok_state ran
      have noted_ := noted_standing (found := found) opened
      refine LocalAt.next (Then := fun s => s.issuing = u) covers (?_ : LocalAt (Standing (begunTask u f d σ) u) _ _ _) noted_
        (fun e _ ran => ?_) fun s' e _ at' _ ran => ?_
      · by_cases alone : found.receivers.isEmpty = true
        · simp only [alone, ite_true]
          refine (leftTask_local (out := out) ⟨0, rfl⟩ ⟨1, rfl⟩ noted_).widen (fun c reads => ?_) (fun c owned => owned)
            fun c written keyed => .inr (covers c written keyed)
          cases reads with
          | own owned => exact .own owned
          | placed placed => exact .placed (place (b := noted (begunTask u f d σ) found t') rfl rfl placed)
        · simp only [alone, Bool.false_eq_true, ite_false]
          exact LocalAt.step (w := fun s => (s, ())) covers fun _ _ _ => ⟨rfl, fun c => .inr ⟨.refl c _, .refl c _⟩⟩
      · have entered : e.issuing = u := by
          cases ok_state ran
          split
          · exact (leftTask_kept _).2.2.trans noted_.issuing
          · exact noted_.issuing
        refine LocalAt.next (Then := fun _ => True) covers
          ((batchEnded_at (Holds := fun s => s.issuing = u) entered entered).widen (fun c owned => .own owned) (fun c owned => owned)
            fun c written keyed => .inr (covers c written keyed)) entered
          (fun _ _ _ => reported_local.widen (fun _ h => h.elim) (fun _ h => h.elim) fun c written keyed => .inr (covers c written keyed))
          fun _ _ _ _ _ _ => trivial
      · cases ok_state ran
        split
        · exact (leftTask_kept _).2.2.trans at'.issuing
        · exact at'.issuing
    · cases ok_state ran
      have kept := openedTask_kept (u := u) (f := f) (d := d) (σ := σ) (type_ := type_) s'
      exact ⟨kept.2.2.2.2.2.2.2.2.2.2.1, kept.2.2.2.2.2.2.2.2.2.2.2.2⟩
  · have ran := agree _ (.own .transition)
    have scope := agree _ (.placed (.scope (List.suffix_refl _)))
    simp only [Cell.Agree] at ran scope
    exact ⟨_, tokenUnit_throw at' unmarked unoffered silent unseeded
      (by rw [← fresh, Std.ExtTreeMap.contains_eq_isSome_getElem?, Std.ExtTreeMap.contains_eq_isSome_getElem?, ran]) absorbs plain typed
      (by rw [← stands]; simp only [State.stands, State.scopeOf?, scope])⟩

/-! ## What it owes the law -/

/-- What the unit does, in the law's vocabulary: it reads `names` where it stands, and uses what hangs where a subscription
of its Signal stands open or may open. -/
def throwEffect (ctx : Ctx) (σ : ScopeOccurrenceId) (d : ElementId) (names : NameSet) (record : SignalThrow) (s : State) : Bridge.Effect where
  opens _ := False
  uses used := used.takes = false ∧ used.named = false ∧ ∃ address item id, thrownAddress ctx (s.evalContext ctx.program σ) record = .ok address ∧
    Waits address item = true ∧ Addressed ctx.program item ∧ HangsOn ctx.program item id ∧ used.thing = .subscriptions id
  ends _ := False
  reads cell := Above σ cell.1 ∧ Laws.IL.Holds names cell.2
  writes _ := False
  removes _ := False
  places place := place = ⟨σ, d⟩ ∨ ∃ address, ∃ key : ItemKey, ∃ item, thrownAddress ctx (s.evalContext ctx.program σ) record = .ok address ∧
    s.openItems[key]? = some item ∧ Waits address item = true ∧ place = ⟨item.scope, item.element⟩

theorem throw_told {ctx : Ctx} {u : UnitKey} {d : ElementId} {σ : ScopeOccurrenceId} {names : NameSet} {record : SignalThrow} {s : State}
    (formed : WellFormed ctx.program s) (stands : σ ∈ s.scopeMap) :
    Told ctx.program u s (throwEffect ctx σ d names record s) ⟨ThrowsReads ctx u σ names record s, Owns u⟩ where
  writes c owned := .own owned
  reads c read := by
    cases read with
    | own owned => exact .own owned
    | placed placed => exact .placed (place := ⟨σ, d⟩) (.inl rfl) stands placed
    | source read =>
      cases read with
      | clock => exact .clock
      | seen read =>
        cases read with
        | scope above => exact .placed (place := ⟨σ, d⟩) (.inl rfl) stands (.scope above)
        | binding above held => exact .binding stands above ⟨above, held⟩
    | @receivers address _ addressed read =>
      cases read with
      | waiting => exact .scanned fun item waits named id hangs =>
          ⟨⟨.subscriptions id, false, false⟩, ⟨rfl, rfl, address, item, id, addressed, waits, named, hangs, rfl⟩, rfl, rfl⟩
      | @seen key item _ found waits chain =>
        refine .placed (place := ⟨item.scope, item.element⟩) (.inr ⟨address, key, item, addressed, found, waits, rfl⟩) ?_ ?_
        · exact scopeMap_of_ids formed.distinct (formed.owned.itemScopes item (mem_itemList.mpr ⟨_, found⟩))
        · cases chain with | scope above => exact .scope above
      | instanceId => exact .placed (place := ⟨σ, d⟩) (.inl rfl) stands .instanceId
      | @suspension key item _ found waits above =>
        refine .placed (place := ⟨item.scope, item.element⟩) (.inr ⟨address, key, item, addressed, found, waits, rfl⟩) ?_ ?_
        · exact scopeMap_of_ids formed.distinct (formed.owned.itemScopes item (mem_itemList.mpr ⟨_, found⟩))
        · exact .calls above

/-- An item a throw's address reaches is of a subscription that hears the thrown Signal. -/
theorem waits_same {ctx : Ctx} {context : EvalContext} {record : SignalThrow} {address : SignalAddress}
    (addressed : thrownAddress ctx context record = .ok address) {signal : SignalTrigger} {opened : SignalAddress} (reaches : address.matches opened = true)
    (named : ctx.program.options.signalNames = .identifier → signal.signalRef.map SignalAddress.qualified = some opened) :
    Laws.Flow.SameSignal ctx.program { signalRef := record.signalRef, name := record.name } signal := by
  intro identifier
  have named := named identifier
  simp only [thrownAddress, identifier] at addressed
  cases ref : record.signalRef with
  | none => simp only [ref] at addressed; cases addressed
  | some text =>
    simp only [ref] at addressed
    cases addressed
    cases ref' : signal.signalRef with
    | none => rw [ref'] at named; cases named
    | some text' =>
      rw [ref'] at named
      cases named
      simp only [SignalAddress.matches, decide_eq_true_eq] at reaches
      rw [SignalAddress.qualified.inj reaches]

/-- **The unit stays within the account of any unit of work that runs its element.** -/
theorem throw_sound {ctx : Ctx} {unit : Laws.Flow.WorkUnit} {header : Header} {payload : EventPayload} {record : SignalThrow}
    (role : payload.role = .throw (.signal record)) {chain : List ElementId}
    (walked : Laws.Flow.Walked ctx.program unit (.enters (.event header payload)) chain) (runs : ¬ Laws.Flow.Stops unit.walk (.event header payload))
    {bounded : Laws.Flow.Region → (Bridge.Place → Prop) → Prop} (σ : ScopeOccurrenceId) (d : ElementId) (s : State) :
    Bridge.Sound ctx.program bounded (unit.account ctx.program) (throwEffect ctx σ d (beginReads ctx.program (.event header payload)) record s) where
  reads cell read := ⟨_, ⟨_, _, walked, .inl (.inr ⟨runs, rfl⟩)⟩, Laws.IL.NameSet.union_holds (.inl (Laws.IL.NameSet.union_holds
    (.inl (Laws.IL.NameSet.union_holds (.inl read.2)))))⟩
  writes _ written := written.elim
  opens _ opened := opened.elim
  uses used uses := by
    classical
    obtain ⟨untaken, unnamed, address, item, id, addressed, waits, named, hangs, thing⟩ := uses
    obtain ⟨detail, opens, reaches⟩ : ∃ detail, item.kind.view.signal = some detail ∧ address.matches detail.address = true := by
      unfold Waits at waits
      cases opens : item.kind.view.signal with
      | none => rw [opens] at waits; cases waits
      | some detail => rw [opens] at waits; exact ⟨detail, rfl, waits⟩
    obtain ⟨visit, signal, ⟨element, inside, catching⟩, named, anchors⟩ := named detail opens
    have hears : ∀ subscription : Subscription, (triggerView subscription.trigger).signal = some signal →
        Laws.Flow.Hears ctx.program { signalRef := record.signalRef, name := record.name } subscription :=
      fun _ declared => ⟨signal, declared, waits_same addressed reaches named⟩
    have caught : Laws.Flow.Catching (Laws.Flow.Hears ctx.program { signalRef := record.signalRef, name := record.name }) element visit := by
      cases catching with
      | caught event catches picks => exact .caught event catches (hears _ picks)
      | attached envelope boundary picks => exact .attached envelope boundary (hears _ picks)
      | started start picks => exact .started start (hears _ picks)
    have throws : Laws.Flow.Thrown (.event header payload) (.signal record) :=
      ⟨header, payload, Laws.IL.event?_event header payload, by simp only [EventPayload.throw?, role]⟩
    exact ⟨{ thing := .subscriptions id, takes := decide (Laws.Flow.TakesSubscription visit) }, .signals (.inr ⟨⟨_, walked⟩, runs⟩)
      ⟨_, _, throws, by simp only [throwView], element, inside, caught⟩ (anchors id hangs) decide_eq_true_iff, thing.symm, unnamed.symm,
      fun taken => by rw [untaken] at taken; cases taken⟩
  ends _ ended := ended.elim
  withdraws _ removes := removes.elim

/-! ## What it leaves -/

theorem throwRun_indexes {ctx : Ctx} {u : UnitKey} {f : FlowId} {d : ElementId} {σ : ScopeOccurrenceId} {type_ : String} {record : SignalThrow}
    {origin : Origin} {out : FlowId} {s t : State} (at_ : Resting ctx.program s) (ran : throwRun ctx u f d σ type_ record origin out s = .ok (t, ())) :
    Compact t ∧ VarsBound t ∧ runningOf t = (.ofRoot .seed, 0, [], [], [], [], {}) := by
  obtain ⟨a, _, opened, ran⟩ := andThen_split ran
  obtain ⟨a', found, read, ran⟩ := andThen_split ran
  obtain ⟨b, _, notes, ran⟩ := andThen_split ran
  obtain ⟨c, _, leaves, ran⟩ := andThen_split ran
  obtain ⟨e, _, ended, last⟩ := andThen_split ran
  obtain rfl := congrArg Prod.fst (Except.ok.inj opened)
  obtain ⟨rfl, -⟩ := read_split read
  have notes := ok_state notes
  have leaves := ok_state leaves
  have ended := ok_state ended
  have last := ok_state last
  dsimp only at notes leaves ended last
  obtain ⟨scopes, variables, _⟩ := openedTask_kept (u := u) (f := f) (d := d) (σ := σ) (type_ := type_) s
  have openedBound : VarsBound (openedTask u f d σ type_ s).1 := at_.bound.frame scopes variables
  have compactB : Compact b := by subst notes; exact (openedTask_compact at_.compact u f d σ type_).congr rfl rfl rfl rfl rfl
  have boundB : VarsBound b := by subst notes; exact openedBound.frame rfl rfl
  have whole : Compact c ∧ VarsBound c := by
    subst leaves
    split
    · exact ⟨recordEnd_compact (emit_compact (withoutRecord_compact compactB _) _ _ _) _ _,
        boundB.frame (by simp [leftTask, recordEnd_eq, emit_eq, withoutRecord_eq]) (by simp [leftTask, recordEnd_eq, emit_eq, withoutRecord_eq])⟩
    · exact ⟨compactB, boundB⟩
  subst ended last
  have compact : Compact (batchEnded u (.arrive f) (some d) σ c) :=
    (queueBatch_compact (journalDraft_compact whole.1 u (.arrive f) (some d) σ) u fun _ => none).congr rfl rfl rfl rfl rfl
  have bound : VarsBound (batchEnded u (.arrive f) (some d) σ c) :=
    whole.2.frame (by simp [batchEnded, queueBatch_grouped_eq, journalDraft_eq]) (by simp [batchEnded, queueBatch_grouped_eq, journalDraft_eq])
  exact ⟨compact.congr rfl rfl rfl rfl rfl, bound.frame rfl rfl, by simp [runningOf, batchEnded, queueBatch_grouped_eq, journalDraft_eq]⟩

/-- The unit leaves what it found between units. -/
theorem throw_settled {ctx : Ctx} {s t : State} (unmarked : Unmarked ctx.program) (unoffered : Unoffered Registry.hooks ctx) (silent : Unlistened ctx)
    (at_ : Settled ctx.program s) {u : UnitKey} (absorbs : Absorbs ctx u) {f : FlowId} {σ : ScopeOccurrenceId} {source : Option FlowSource}
    (queued : s.queuedTokens[u]? = some (.flow f σ source)) {d : ElementId} {header : Header} {payload : EventPayload} {record : SignalThrow}
    {out : FlowId} (plain : PlainThrow ctx f d header payload record out) {type_ : String} (typed : ctx.program.sourceType? d = some type_)
    (ran : tokenUnit Registry.hooks ctx u (.flow f σ source) s = .ok t) : Settled ctx.program t := by
  obtain ⟨formed, between⟩ := tokenUnit_formed at_.formed at_.between queued ran
  obtain ⟨fresh, unseeded⟩ := ran_fresh ran
  have staged := tokenUnit_throw at_.toResting unmarked unoffered silent unseeded fresh absorbs plain typed
    (stands_of at_.formed (queued_stands at_.formed queued)) (source := source)
  obtain ⟨compact, bound, running⟩ := throwRun_indexes at_.toResting (mapError_ok' (staged ▸ lift_ok.mpr ran))
  exact { formed, compact, quiet := tokenUnit_unreported ran, running, bound, between }

/-- What the throw's unit owes. -/
theorem throw_owed {ctx : Ctx} (declared : Declared ctx) (unmarked : Unmarked ctx.program) (unoffered : Unoffered Registry.hooks ctx) {u : UnitKey}
    (unseeded : u ≠ .ofRoot .seed) (absorbs : Absorbs ctx u) {f : FlowId} {σ : ScopeOccurrenceId} {d : ElementId} {header : Header}
    {payload : EventPayload} {record : SignalThrow} {out : FlowId} (plain : PlainThrow ctx f d header payload record out) {type_ : String}
    (typed : ctx.program.sourceType? d = some type_) {s : State} (at_ : Settled ctx.program s) (fresh : s.transitions.contains u = false)
    (stands : σ ∈ s.scopeMap) (silent : Unlistened ctx) {source : Option FlowSource} :
    Owed Registry.hooks ctx (.token u (.flow f σ source)) u s (throwEffect ctx σ d (beginReads ctx.program (.event header payload)) record s) False :=
  token_owed ⟨_, (throw_local declared unmarked unoffered unseeded absorbs plain typed at_.toResting fresh (stands_of at_.formed stands) silent).weaken
      fun _ keeping => keeping.1, throw_told at_.formed stands, .own .taken, False.elim⟩
    (fun at_ queued ran => throw_settled unmarked unoffered silent at_ absorbs queued plain typed ran) False.elim

end Kernel.Proofs.Concurrency.Equal
