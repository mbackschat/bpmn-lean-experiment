module

public import Inner
public import Calls
public import Hosts
public import Guarded
public import Arrived
import all Arrived
import all Hosts
import all Guarded
import all Begun
import all Standing
import all Pair
import all Jobs
import all Opens
import all Leads
import all Own
import all Hosted
import all Enters
import all Begins
import all Scoped
import all EqualTask
import all EqualBegin
import all EqualCompact
import all EqualSettled
import all EqualWrite
import all EqualHook
import all EqualBound
import all Kernel.Step.Release
import all Kernel.Step.Jobs
import all Kernel.Step.Finish
import all Kernel.Step.Commit
import all Kernel.Step.Order
import all Kernel.State.Token
import all Works
import all Removes
import all Cancels
import all Crosses
import all Fired
import all Signalled
import all Stages
import all Unit
import all Mixed
import all Lineage
import all Kernel.State
import all Kernel.State.Items
import all Kernel.State.Wait
import all Kernel.State.Removal
import all Kernel.State.Busy
import all Kernel.State.Draft
import all Kernel.Hooks
import all Kernel.IL.Types
import all Kernel.Step
import all Kernel.Step.Begin
import all Kernel.Step.Stale
import all Kernel.Registry
import all Kernel.Laws.Step
import all Kernel.Feature.Scopes
import all Kernel.Feature.Flow
import all Kernel.Feature.Subscriptions
import all Kernel.Feature.Subscriptions.Conditions

import all Inner
import all Calls
import all Kernel.State.Called
import all Kernel.IL.Types.Expression
import all Kernel.Feature.Work
import all Kernel.Feature.Work.Call

/-! # Spike (K5b, second trial): a token that begins a Call

A Call that passes nothing and whose called process waits for nothing as it starts: it enters the called instance and queues its none start's begin there. -/

@[expose] public section

namespace K5bDialed

open Kernel Kernel.Step Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bOffered K5bUnit K5bStages K5bPlain K5bWaking K5bWipes K5bCarried K5bLeaves K5bOpens K5bSignalled K5bHosts K5bEnters K5bScoped K5bInner
open Kernel.Laws.State hiding ordered HangsOn Fired
open Kernel.Laws.Step (journalDraft_eq groupsFresh_nil queueReleases_eq)
open K5bAccuracy (Wired)
open K5bArrived (ArriveStart)
open K5bHosted (startOf)
open K5bCalls (Calling calling call_picks callLevel binds naming entering entering_shape entering_id)

local instance : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t u : State} {v : UnitKey} {flow : FlowId} {source : Option FlowSource} {task : ElementId} {scope : ScopeOccurrenceId} {header : Header} {payload : ActivityPayload}
  {work : CallWork} {called : Calling} {type_ : String}

/-- A Call that passes nothing in, holds no boundary, and calls a process that opens nothing as it starts. -/
structure PlainCall (ctx : Ctx) (task : ElementId) (header : Header) (payload : ActivityPayload) (work : CallWork) (called : Calling) : Prop where
  declared : ctx.program.element? task = some (.activity header payload)
  calls : payload.work = .call work
  unmapped : payload.envelope.inputs = []
  unbound : payload.envelope.boundaries = []
  single : payload.envelope.multiInstance = none
  unfed : work.inputs = []
  unkeyed : work.businessKeys = []
  unlocal : ∀ (o : Occurrence) (w : State), Feature.Work.enterLocal ctx.program header payload [] o w = w
  uninitiated : (ctx.program.options.initiator == .installsActor) = false
  bound : Feature.Work.Call.calledProcess ctx header work = .ok called.process
  starts : (ctx.program.calledStart? called.process).map (·.id) = some called.start
  bare : called.variables = [] ∧ called.key = none
  level : ∀ child ∈ callLevel ctx.program called.process, startOf ctx child = none
  numbered : ctx.numbersExact = false

theorem PlainCall.decides (plain : PlainCall ctx task header payload work called) (o : Occurrence) (u : State) : calling ctx header work o u = .ok called := by
  unfold calling
  have copied : Feature.Work.Call.inputCopies ctx u o work = .ok (some []) := by
    unfold Feature.Work.Call.inputCopies Ctx.spliceCopies
    rw [plain.unfed]
    simp only [bind, Except.bind, List.foldlM_nil, pure, Except.pure, ↓reduceIte, Except.ok.injEq, Option.some.injEq]
    exact List.eq_nil_of_length_eq_zero (by unfold lastWrites; rw [List.length_mergeSort]; rfl)
  have initiated : Feature.Work.Call.calledInitiator ctx u o called.process = .ok [] := by
    unfold Feature.Work.Call.calledInitiator; simp [plain.uninitiated]
  obtain ⟨start, begins, named⟩ := Option.map_eq_some_iff.mp plain.starts
  simp only [plain.bound, copied, plain.unkeyed, begins, initiated, bind, Except.bind, List.getLast?_nil, List.append_nil]
  have keyed : ctx.evaluateBusinessKey (K5bWorks.inner ctx o u) "call-business-key-type" none = .ok none := rfl
  rw [keyed]
  obtain ⟨p, vars, key, st⟩ := called
  obtain ⟨rfl, rfl⟩ := plain.bare
  cases named; rfl

/-- What the begin does behind its record: it enters the called instance, then queues its start's begin there. -/
def dials (ctx : Ctx) (called : Calling) (host : Occurrence) (u : State) : State :=
  (entering ctx.program host called u).1.signal (.begin { element := called.start, scope := (entering ctx.program host called u).2 })

theorem PlainCall.acts (plain : PlainCall ctx task header payload work called) (o : Occurrence) (u : State) : called.act ctx o u = .ok (dials ctx called o u) := by
  unfold Calling.act dials
  have none_ : K5bHosted.startsRun ctx (entering ctx.program o called u).2 (callLevel ctx.program called.process) = [] := by
    unfold K5bHosted.startsRun
    exact List.filterMap_eq_nil_iff.mpr fun child inside => by rw [plain.level child inside]; rfl
  rw [none_]; rfl

theorem call_begins (wired : Wired ctx) (plain : PlainCall ctx task header payload work called) (typed : ctx.program.sourceType? task = some type_) (target : ctx.program.target? flow = some task)
    (unmarked : (ctx.program.element? task).any (·.jobBefore) = false) (unseeded : v ≠ .ofRoot .seed) (site : K5bUnit.Site ctx v flow scope source s) :
    arrive Registry.hooks ctx flow scope source (opened v s) = .ok (dials ctx called (begunTask v flow task scope) (openedTask v flow task scope type_ s).1) := by
  have open_ := opened_open unseeded site
  have standing : (opened v s).stands scope = true := by
    unfold State.stands State.scopeOf?
    obtain ⟨entry, found⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp open_.stands)
    rw [found]
    simp [Option.filter, (opened_formed unseeded site).distinct.scopesKeyed _ _ found]
  have unlistened := K5bSilent.silent wired.stage.admitted
  have role : roleOf ctx.program { element := task, scope, incoming := some flow } = .element := by unfold roleOf; simp [plain.declared, Element.envelope?, plain.single, Continuation.body?]
  have loops : bodyLoop? (.activity header payload) (begunTask v flow task scope) = none := by unfold bodyLoop?; simp
  have deferred_ := fun a b => Laws.Step.deferred_unmarked (K5bThrown.unmarked wired) a b
  have made_ : (opened v s).beginOccurrence { element := task, scope, incoming := some flow } .element type_ = ((openedTask v flow task scope type_ s).1, begunTask v flow task scope) :=
    Prod.ext rfl (openedTask_eq v flow task scope type_ s)
  unfold arrive takeFlow
  simp only [target, requireScope, standing, ite_true, unlistened.take, bind, Except.bind, pure, Except.pure, unmarked]
  simp only [reduceCtorEq, beq_iff_eq, ite_false, Bool.not_true, Bool.false_eq_true, ite_true, show ((Heard.silent == Heard.raised) = false) from rfl, show ((Heard.silent == Heard.silent) = true) from rfl]
  show begin Registry.hooks ctx { element := task, scope, incoming := some flow } (opened v s) = _
  unfold begin
  simp only [typed, requireScope, standing, ite_true, role, made_, deferred_, bind, Except.bind]
  unfold dispatch runStages entryOf
  simp only [plain.declared, loops, List.isEmpty_nil, ite_true]
  have picked : ∀ c, ctx.evaluateMappings c [] = .ok (some []) := fun _ => by
    unfold Ctx.evaluateMappings Ctx.evaluateMappingsWith
    simp only [bind, Except.bind, List.foldlM_nil, pure, Except.pure, ↓reduceIte, Except.ok.injEq, Option.some.injEq]
    exact List.eq_nil_of_length_eq_zero (by unfold lastWrites; rw [List.length_mergeSort]; rfl)
  have fed : ∀ o w, Feature.Work.Call.inputsUnavailable ctx work o w = false := fun o w => by
    unfold Feature.Work.Call.inputsUnavailable
    rw [plain.unfed]
    have none_ : copiedMappings [] = [] := by simp [copiedMappings]
    rw [none_, picked]
  have works : payload.work.call? = some work := by rw [plain.calls]; rfl
  unfold activityEntry
  rw [Laws.Registry.hooks_enterActivity]
  unfold Feature.Work.enterActivity
  simp only [plain.calls, Work.user?, Work.call?, Option.map_none, Option.getD_none, List.isEmpty_nil, ite_true, plain.unmapped, picked, plain.unlocal, fed, bind, Except.bind, Option.any_some, Bool.false_eq_true, ite_false, Option.map_some]
  unfold afterEntry openStage opensBoundaries
  simp only [plain.unbound, List.isEmpty_nil, Bool.not_true, Bool.false_and, Bool.not_false, Option.isNone_none, Bool.true_and, ite_true, unlistened.listen, Laws.Registry.hooks_openTimers, Feature.Work.openTimers, plain.calls, Work.user?, Option.map_none, Option.getD_none,
    List.foldlM_nil, pure, Except.pure, bind, Except.bind]
  rw [ite_eq_right (by decide +kernel), ite_eq_left (by decide +kernel), Laws.Registry.hooks_behaveActivity,
    call_picks wired plain.numbered works (begunTask v flow task scope) [] (by unfold K5bWorks.tokened; rfl), plain.decides]
  exact plain.acts _ _

/-- The place it enters. -/
abbrev line (task : ElementId) (v : UnitKey) (scope : ScopeOccurrenceId) : ScopeOccurrenceId := scope.child task (.fresh v 2)

theorem entering_compact {w : State} (compact : Compact w) (program : Program) (host : Occurrence) (called : Calling) : Compact ((K5bCalls.entering program host called w).1) := by
  unfold K5bCalls.entering; rw [enterCalled_eq]; compacts compact

/-- **What stands once the called instance is entered.** -/
theorem dials_shape (bare : called.variables = []) (unseeded : v ≠ .ofRoot .seed) (start_ : ArriveStart ctx v flow scope source s) :
    let host := begunTask v flow task scope
    let t := dials ctx called host (openedTask v flow task scope type_ s).1
    let x := line task v scope
    Batched [inward task called.start v scope] t ∧ t.issuing = v ∧ t.draft.offered = 0 ∧
      t.slots = { s.slots with instances := s.slots.instances.insert x { businessKey := called.key, definition := some called.process.definition } } ∧ t.openItems = s.openItems ∧
      t.queuedTokens = s.queuedTokens.erase v ∧ t.queuedSignals = s.queuedSignals ∧ t.occurrenceMap = s.occurrenceMap.insert host.id host ∧ t.variables = s.variables.insert x (Variables.ofBindings []) ∧
      (∃ entry : ScopeOccurrence, ∃ name, entry.id = x ∧ entry.occurrence = some host.id ∧ entry.element = some task ∧ entry.calledInstance = some name ∧ t.scopeMap = s.scopeMap.insert x entry) ∧ Compact t := by
  intro host t x
  have run := start_.site.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  obtain ⟨scopes, variables, _, _, items, _, signals, intents, writes, _, issuing, slots, _⟩ := openedTask_kept (u := v) (f := flow) (d := task) (σ := scope) (type_ := type_) s
  obtain ⟨records, tokens, batch, _⟩ := K5bArrived.opened_shape (flow := flow) (type_ := type_) (start_.absent (task := task) unseeded)
  have offered : (openedTask v flow task scope type_ s).1.draft.offered = 0 := by simp [openedTask, beginOccurrence_eq, takeToken_eq, run]
  have next : (openedTask v flow task scope type_ s).1.issueNext = 2 := by simp [openedTask, beginOccurrence_eq, takeToken_eq]
  have queue : (openedTask v flow task scope type_ s).1.queuedSignals = s.queuedSignals := by simp [openedTask, beginOccurrence_eq, takeToken_eq]
  have compact : Compact (openedTask v flow task scope type_ s).1 := openedTask_compact start_.site.rest.compact v flow task scope type_
  show Batched _ (dials ctx called host _) ∧ _
  have made : t = dials ctx called host (openedTask v flow task scope type_ s).1 := rfl
  rw [made]
  clear made
  clear_value t
  unfold dials
  rw [entering_id]
  generalize (openedTask v flow task scope type_ s).1 = w at *
  have grown : Compact ((K5bCalls.entering ctx.program host called w).1) := entering_compact compact _ _ _
  unfold K5bCalls.entering at grown ⊢
  rw [enterCalled_eq] at grown ⊢
  simp only [State.signal, issuing, next, bare] at grown ⊢
  refine ⟨⟨by rw [signals, run.2.2.2.1]; rfl, batch.trans run.2.2.1, intents.trans run.2.2.2.2.1, writes.trans run.2.2.2.2.2.1⟩, trivial, offered, by rw [slots], items, tokens, queue, records, by rw [variables], ⟨_, _, rfl, rfl, rfl, rfl, by rw [scopes]⟩, ?_⟩
  exact ⟨grown.busyCount, grown.calledIn, grown.offerRounds, grown.tokensIn, grown.reachIn, grown.registry⟩

/-- **The unit is its stages**: the begin, the called instance entered, the end with its start's begin. -/
theorem dial_stages (wired : Wired ctx) (plain : PlainCall ctx task header payload work called) (typed : ctx.program.sourceType? task = some type_) (target : ctx.program.target? flow = some task)
    (unmarked : (ctx.program.element? task).any (·.jobBefore) = false) (unseeded : v ≠ .ofRoot .seed) (s : State) (start_ : ArriveStart ctx v flow scope source s) :
    ∃ h : Failure → Failure, lift (tokenUnit Registry.hooks ctx v (.flow flow scope source)) s =
      (andThen (fun s => .ok ((openedTask v flow task scope type_ s).1, ())) (fun _ => andThen (fun u => .ok (dials ctx called (begunTask v flow task scope) u, ())) fun _ t => .ok (firesEnded v flow scope task t, ())) s).mapError h := by
  have site := start_.site
  have unlistened := K5bSilent.silent wired.stage.admitted
  have run := site.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  have unrun : (s.takeToken v).transitions.contains v = false := by simpa [takeToken_eq] using site.unrun
  have before : (s.takeToken v).batchSignals.length = 0 := by simp [takeToken_eq, run.2.2.2.1]
  have body := call_begins wired plain typed target unmarked unseeded site
  refine ⟨locate (some task <|> v.parent?.bind fun (parent, _) => (s.takeToken v).transitions[parent]?.bind (·.element)), ?_⟩
  unfold tokenUnit moveToken microStep
  simp only [target, unrun, beq_eq_false_iff_ne.mpr unseeded, Bool.or_false, Bool.false_eq_true, ite_false, Laws.Step.deferred_unmarked (K5bThrown.unmarked wired), before]
  unfold lift
  dsimp only
  rw [if_neg (by rw [unrun]; exact Bool.false_ne_true)]
  change Except.map _ (Except.map _ (Except.mapError _ ((arrive Registry.hooks ctx flow scope source (opened v s)).bind _))) = _
  rw [body, List.length_eq_zero_iff.mp before]
  obtain ⟨batched, _⟩ := dials_shape (ctx := ctx) (task := task) (called := called) (type_ := type_) plain.bare.1 unseeded start_
  generalize made : dials ctx called (begunTask v flow task scope) (openedTask v flow task scope type_ s).1 = t at *
  have absorbed : absorb Registry.hooks ctx 0 t = .ok t := by unfold absorb; rw [batched.signals]; rfl
  have concluded := fires_conclude (v := v) (flow := flow) (task := task) (scope := scope) unlistened (Asks := fun _ => True) (fun _ _ _ _ _ held => held) inward_ungrouped batched.signals batched.unwritten trivial
  cases ends : conclude Registry.hooks ctx v (.arrive flow) (some task) scope t with
  | error e => rw [ends] at concluded; cases concluded
  | ok w =>
    rw [ends] at concluded
    simp only [Except.map, Except.ok.injEq] at concluded
    simp [andThen, bind, Except.bind, Except.map, Except.mapError, absorbed, ends, concluded, made]


/-- What the entry of the called instance names is the unit's own. -/
theorem binds_own (name : InstanceName) (key : OccurrenceKey) (index : Nat) (t : State) :
    Runs (fun _ => True) (fun u => .ok (binds called name key (scope.child task (.fresh v index)) u, ())) ⟨Owns v, Owns v⟩ t := by
  refine ⟨LocalAt.step (fun _ own _ => own) fun u _ agree => ⟨rfl, fun c => ?_⟩, fun _ _ _ _ failed => by cases failed⟩
  have run := agree _ .running
  simp only [Cell.Agree, runningOf, Prod.mk.injEq] at run
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := run
  cases c
  case running => exact .inl ⟨.running, fun _ => by simp [Cell.Agree, runningOf, binds, r1, r2, r3, r4, r5, r6, r7]⟩
  case scope x =>
    by_cases same : scope.child task (.fresh v index) = x
    · subst same
      have before := agree _ (.scope (parent := scope) (element := task) ⟨index, rfl⟩)
      simp only [Cell.Agree] at before
      exact .inl ⟨.scope ⟨index, rfl⟩, fun _ => by simp only [Cell.Agree, binds, Std.ExtTreeMap.getElem?_modify, before]⟩
    · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, binds, Std.ExtTreeMap.getElem?_modify, same]
  case calls x =>
    by_cases same : scope.child task (.fresh v index) = x
    · subst same; exact .inl ⟨.calls ⟨index, rfl⟩, fun _ => by simp [Cell.Agree, binds]⟩
    · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, binds, Std.ExtTreeMap.getElem?_insert, same]
  all_goals exact .inr ⟨rfl, rfl⟩

/-- **The whole unit runs in its own cells.** -/
theorem dial_held (wired : Wired ctx) (plain : PlainCall ctx task header payload work called) (typed : ctx.program.sourceType? task = some type_) (target : ctx.program.target? flow = some task)
    (unmarked : (ctx.program.element? task).any (·.jobBefore) = false) (unseeded : v ≠ .ofRoot .seed) (start_ : ArriveStart ctx v flow scope source s) :
    Runs (ArriveStart ctx v flow scope source) (lift (tokenUnit Registry.hooks ctx v (.flow flow scope source))) (nestCells v scope s) s := by
  refine Runs.relabel ?_ start_ fun s' start' => dial_stages wired plain typed target unmarked unseeded s' start'
  refine Runs.next (Then := fun t => ∃ s, ArriveStart ctx v flow scope source s ∧ t = (openedTask v flow task scope type_ s).1) nest_covers
    (((Runs.mk (openedTask_local (start_.absent unseeded)) (fun _ _ _ e ran => by cases ran) : Runs (ArriveStart ctx v flow scope source) (fun s => .ok (openedTask v flow task scope type_ s)) _ s).map (fun _ => ()) fun _ => rfl).widen (fun _ => id) (fun _ => id) nest_covers) start_ ?_
    fun u t _ held _ ran => by cases ran; exact ⟨u, held, rfl⟩
  intro t _ ran
  cases ran
  refine Runs.next (Then := fun u => Batched u.batchSignals u ∧ u.issuing = v) nest_covers ?_ ⟨s, start_, rfl⟩ ?_ fun u t _ held _ ran => ?_
  · have issuing : (openedTask v flow task scope type_ s).1.issuing = v := by obtain ⟨_, _, _, _, _, _, _, _, _, _, issuing, _, _⟩ := openedTask_kept (u := v) (f := flow) (d := task) (σ := scope) (type_ := type_) s; exact issuing
    have own : Of v (begunTask v flow task scope).id.ordinal := ⟨0, rfl⟩
    have mine : ∀ c, EnterWrites task scope (some (begunTask v flow task scope).id) (openedTask v flow task scope type_ s).1 c → Owns v c := fun c written =>
      (entered_mine (opened_sound unseeded start_) issuing written).elim id fun same => same ▸ .owners own
    have enters : Runs (fun _ => True) (fun u => .ok (u.enterScope task scope called.variables (some (begunTask v flow task scope).id))) (nestCells v scope s) (openedTask v flow task scope type_ s).1 :=
      (Runs.mk ((enterScope_local (Holds := fun _ => True) task scope called.variables (some (begunTask v flow task scope).id)).at trivial) (fun _ _ _ _ failed => by cases failed)).widen (fun c read => .own (mine c read)) mine nest_covers
    have names : Runs (fun _ => True) (fun u => .ok (u, naming ctx.program (begunTask v flow task scope) u)) (nestCells v scope s) (openedTask v flow task scope type_ s).1 :=
      K5bBegins.runs_answer nest_covers fun u _ agree => by
        have chain : ∀ c, Chain scope c → c.Agree (openedTask v flow task scope type_ s).1 u := fun c read => by cases read with | scope above => exact agree _ (.placed (.scope above))
        have named := agree _ (.placed .instanceId)
        unfold naming
        rw [instanceOf_seen chain named, keyOf_seen chain named]
    refine ((Runs.next (Then := fun _ => True) (g := fun named => andThen (fun u => .ok (u.enterScope task scope called.variables (some (begunTask v flow task scope).id))) fun x =>
        andThen (fun u => .ok (binds called named.1 named.2 x u, ())) fun _ u => .ok (u.signal (.begin { element := called.start, scope := x }), ())) nest_covers names trivial
      (fun t named ran => ?_) fun _ _ _ _ _ _ => trivial).map id fun u => ?_).on ⟨s, start_, rfl⟩ (fun _ _ => trivial) fun _ _ => rfl
    · cases ran
      refine Runs.next (Then := fun _ => True) nest_covers enters trivial (fun t x ran => ?_) fun _ _ _ _ _ _ => trivial
      rw [enterScope_eq] at ran
      cases ran
      rw [issuing]
      refine Runs.next (Then := fun _ => True) nest_covers ((binds_own _ _ _ _).widen (fun _ => .own) (fun _ => id) nest_covers) trivial (fun t _ _ => (K5bScoped.signal_runs _).widen (fun c read => ?_) (fun c same => same ▸ .running) nest_covers)
        fun _ _ _ _ _ _ => trivial
      rcases read with rfl | no
      · exact .own .running
      · cases no
    · unfold dials
      rw [entering_shape]
      unfold andThen
      dsimp only
      rw [enterScope_eq]
      rfl
  · intro t _ ran
    cases ran
    obtain ⟨batched, issuing, _⟩ := dials_shape (ctx := ctx) (task := task) (called := called) (type_ := type_) plain.bare.1 unseeded start_
    exact (fires_end ⟨rfl, batched.tokens, batched.intents, batched.unwritten⟩ issuing).widen (fun _ rim => .own rim.owns) (fun _ rim => rim.owns) nest_covers
  · obtain ⟨s', start', rfl⟩ := held
    cases ran
    obtain ⟨batched, issuing, _⟩ := dials_shape (ctx := ctx) (task := task) (called := called) (type_ := type_) plain.bare.1 unseeded start'
    exact ⟨⟨rfl, batched.tokens, batched.intents, batched.unwritten⟩, issuing⟩

/-- **What the unit leaves**: its record, the called instance's root and that start's begin new, all else as it was. -/
theorem dial_leaves (wired : Wired ctx) (plain : PlainCall ctx task header payload work called) (typed : ctx.program.sourceType? task = some type_) (target : ctx.program.target? flow = some task)
    (unmarked : (ctx.program.element? task).any (·.jobBefore) = false) (unseeded : v ≠ .ofRoot .seed) (start_ : ArriveStart ctx v flow scope source s)
    (ran : tokenUnit Registry.hooks ctx v (.flow flow scope source) s = .ok t) :
    let host := begunTask v flow task scope
    let x := line task v scope
    t.slots = { s.slots with instances := s.slots.instances.insert x { businessKey := called.key, definition := some called.process.definition } } ∧ t.openItems = s.openItems ∧ t.queuedTokens = s.queuedTokens.erase v ∧
      t.queuedSignals = s.queuedSignals.insert (v.signalUnit 0) (inward task called.start v scope) ∧ t.occurrenceMap = s.occurrenceMap.insert host.id host ∧ t.variables = s.variables.insert x (Variables.ofBindings []) ∧
      (∃ entry : ScopeOccurrence, ∃ name, entry.id = x ∧ entry.occurrence = some host.id ∧ entry.element = some task ∧ entry.calledInstance = some name ∧ t.scopeMap = s.scopeMap.insert x entry) ∧
      Compact t ∧ t.reporting = [] ∧ runningOf t = (.ofRoot .seed, 0, [], [], [], [], {}) := by
  intro host x
  obtain ⟨_, same⟩ := dial_stages wired plain typed target unmarked unseeded s start_
  have whole_ : lift (tokenUnit Registry.hooks ctx v (.flow flow scope source)) s = .ok (t, ()) := lift_ok.mpr ran
  rw [same] at whole_
  simp only [andThen, Except.mapError, Except.ok.injEq, Prod.mk.injEq, and_true] at whole_
  subst whole_
  obtain ⟨batched, _, _, slots, items, tokens, queue, records, variables, entry, compact⟩ := dials_shape (ctx := ctx) (task := task) (called := called) (type_ := type_) plain.bare.1 unseeded start_
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := fires_ended (v := v) (flow := flow) (scope := scope) (task := task) batched.tokens
  refine ⟨f4.trans slots, f2.trans items, f6.trans tokens, ?_, f3.trans records, f5.trans variables, ?_, fires_compact compact, f7, f8⟩
  · rw [← queue]
    simp [firesEnded, queueBatch_grouped_eq, Laws.Step.journalDraft_eq, batched.signals, batchKey_none]
    rfl
  · obtain ⟨e, name, a, b, c, d, scopes⟩ := entry
    exact ⟨e, name, a, b, c, d, f1.trans scopes⟩

end K5bDialed
