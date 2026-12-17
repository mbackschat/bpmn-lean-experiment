module

public import Kernel.Proofs.Concurrency.EqualToken
public import Kernel.Proofs.Concurrency.EqualConfined
import all Kernel.State
import all Kernel.Hooks
import all Kernel.Step
import all Kernel.Step.Stale
import all Kernel.Step.Begin
import all Kernel.Step.Jobs
import all Kernel.Feature.Subscriptions
import all Kernel.Feature.Subscriptions.Conditions
import all Kernel.State.Wait
import all Kernel.IL.Types
import all Kernel.Laws.IL.Reads

/-! # Spike: the unit of a token that begins a catch Event

One unit for every catch whose subscription waits on a stimulus and evaluates no condition: a Message's, a Timer's and a
Signal's. -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal

open Kernel Kernel.Step Kernel.Laws.State Kernel.Laws.Step
open Kernel.Laws.Hooks (Declared)

/-- A token on `flow` reaches the catch Event `element`, whose subscription opens unconditioned. -/
structure PlainCatch (ctx : Ctx) (flow : FlowId) (element : ElementId) (header : Header) (payload : EventPayload)
    (subscription : Subscription) : Prop where
  target : ctx.program.target? flow = some element
  found : ctx.program.element? element = some (.event header payload)
  role : payload.role = .catch subscription
  unconditioned : Feature.Subscriptions.conditionOf? ctx element = none
  before : (Element.event header payload).jobBefore = false

/-- What the catch waits for, read where its occurrence stands. -/
def kindAt (ctx : Ctx) (subscription : Subscription) (σ : ScopeOccurrenceId) (s : State) : Except Failure OpenKind := do
  match ← Feature.Subscriptions.waitKind ctx { values := s.evalContext ctx.program σ } subscription with
  | some kind => .ok kind
  | none => .error (.unsupported "event-catch-error")

/-- The unit: the begin, the item its subscription opens, and the end. -/
def catchRun (ctx : Ctx) (v : UnitKey) (g : FlowId) (e : ElementId) (τ : ScopeOccurrenceId) (type_ : String) (subscription : Subscription) :
    State → Except Failure (State × Unit) :=
  andThen (fun s => .ok (openedTask v g e τ type_ s)) fun _ =>
  andThen (fun s => (kindAt ctx subscription τ s).map (s, ·)) fun kind =>
  andThen (fun s => .ok (s.openItem kind (begunTask v g e τ), ())) fun _ =>
  andThen (fun s => .ok (writeEnded ctx v (.arrive g) (some e) τ s, ())) fun _ =>
  fun s => .ok ({ s with reporting := [] }, ())

/-- The catch's behaviour evaluates none of its items: its element's subscription has no condition. -/
theorem behaveCatch_quiet {ctx : Ctx} {occurrence : Occurrence} {s : State}
    (unconditioned : ∀ item ∈ s.ownItems occurrence.id, Feature.Subscriptions.conditionOf? ctx item.element = none) :
    Feature.Subscriptions.behaveCatch ctx occurrence s = .ok s := by
  have walk : ∀ items : List OpenItem, (∀ item ∈ items, Feature.Subscriptions.conditionOf? ctx item.element = none) →
      Feature.Subscriptions.evaluateItems ctx items s = .ok (s, []) := by
    intro items none_
    unfold Feature.Subscriptions.evaluateItems
    induction items with
    | nil => rfl
    | cons first rest ih =>
      rw [List.foldlM_cons]
      simp only [Feature.Subscriptions.itemCondition?, none_ first (.head _), pure_bind]
      exact ih fun item inside => none_ item (.tail _ inside)
  simp [Feature.Subscriptions.behaveCatch, walk _ unconditioned, Feature.Subscriptions.fireAll, bind, Except.bind, pure, Except.pure]

/-- The items of a fresh occurrence that opened one are that one. -/
theorem openItem_own {program : Program} {s t : State} (formed : WellFormed program s) {occurrence : Occurrence}
    (absent : s.occurrenceMap[occurrence.id]? = none) (items : t.openItems = s.openItems) (kind : OpenKind) :
    ∀ item ∈ (t.openItem kind occurrence).ownItems occurrence.id, item.element = occurrence.element := by
  intro item inside
  rw [ownItems_def, Range.rangeValues_eq_filter _ (RangeScopes.own_interval _ _ _)] at inside
  obtain ⟨⟨k, found⟩, member, rfl⟩ := List.mem_map.mp inside
  obtain ⟨member, named⟩ := List.mem_filter.mp member
  have held := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp member
  simp only [openItem_eq, putItem_eq, Std.ExtTreeMap.getElem?_insert, items] at held
  split at held
  · cases held; rfl
  · have named : k.occurrence = occurrence.id := by simpa using named
    have keyed := formed.distinct.items _ _ held
    exact absurd ((congrArg ItemKey.occurrence keyed).trans named) (unwaited formed absent _ (mem_itemList.mpr ⟨_, held⟩)).1

theorem tokenUnit_catch {ctx : Ctx} {s : State} (at_ : Resting ctx.program s) (unmarked : Unmarked ctx.program)
    (unoffered : Unoffered ctx) {v : UnitKey} (unseeded : v ≠ .ofRoot .seed) (fresh : s.transitions.contains v = false)
    {g : FlowId} {τ : ScopeOccurrenceId} {e : ElementId} {header : Header} {payload : EventPayload} {subscription : Subscription}
    (plain : PlainCatch ctx g e header payload subscription) {type_ : String} (typed : ctx.program.sourceType? e = some type_)
    (stands : s.stands τ = true) :
    lift (tokenUnit Registry.hooks ctx v (.flow g τ)) s = catchRun ctx v g e τ type_ subscription s := by
  have run := at_.running
  simp only [runningOf, Prod.mk.injEq] at run
  obtain ⟨_, _, _, signals, _⟩ := run
  have issuing : s.issuing = .ofRoot .seed := congrArg Prod.fst at_.running
  have absent := absent_record at_.formed (untabled_of at_.formed issuing fresh unseeded) (id := (begunTask v g e τ).id) ⟨0, rfl⟩
  have role : roleOf ctx.program (request e τ g) = .element := by simp [roleOf, plain.found, Laws.IL.envelope?_event]
  have named := openedTask_eq v g e τ type_ s
  have begun := openedTask_begun at_ (u := v) (f := g) (d := e) (σ := τ) (type_ := type_)
  have items := (openedTask_kept (u := v) (f := g) (d := e) (σ := τ) (type_ := type_) s).2.2.2.2.1
  have stood : ({ s.takeToken v with issuing := v, issueNext := 0 } : State).stands τ = true := by
    rw [← stands]; simp [State.stands, State.scopeOf?, takeToken_eq]
  generalize opened : openedTask v g e τ type_ s = made at *
  obtain ⟨t, occurrence⟩ := made
  dsimp only at named begun items
  subst named
  have ran : arrive Registry.hooks ctx g τ { s.takeToken v with issuing := v, issueNext := 0 } =
      (kindAt ctx subscription τ t).map fun kind => t.openItem kind (begunTask v g e τ) := by
    unfold arrive
    simp only [plain.target, plain.found, Option.any_some, plain.before, Bool.false_eq_true, ite_false]
    unfold begin
    have opened' : ({ s.takeToken v with issuing := v, issueNext := 0 } : State).beginOccurrence (request e τ g) .element type_ =
        (t, begunTask v g e τ) := opened
    simp only [typed, requireScope, stood, ite_true, role, bind, Except.bind, opened', deferred_unmarked unmarked]
    simp only [dispatch, runStages, entryOf, plain.found, bodyLoop?, eventEntry, plain.role, Laws.Registry.hooks_openCatch,
      Laws.Registry.hooks_behaveCatch, bind, Except.bind, List.isEmpty_nil, ite_true, Feature.Subscriptions.openCatch, kindAt]
    cases Feature.Subscriptions.waitKind ctx { values := t.evalContext ctx.program τ } subscription with
    | error e => rfl
    | ok kind =>
      cases kind with
      | none => rfl
      | some kind =>
        simp only [afterEntry, Option.isNone_none, Bool.not_false, Bool.and_self, ite_true, bind, Except.bind, Except.map]
        exact behaveCatch_quiet fun item inside => by
          rw [openItem_own at_.formed absent items kind item inside]; exact plain.unconditioned
  have seed : (v == UnitKey.ofRoot .seed) = false := by simpa using unseeded
  have unrun : (s.takeToken v).transitions.contains v = false := by rw [← fresh]; simp [takeToken_eq]
  have empty : (s.takeToken v).batchSignals.length = 0 := by simp [takeToken_eq, signals]
  unfold lift tokenUnit moveToken microStep catchRun
  simp only [unrun, seed, Bool.or_self, Bool.false_eq_true, ite_false, bind, Except.bind, deferred_unmarked unmarked, ran, andThen,
    opened, empty]
  cases kindAt ctx subscription τ t with
  | error e => rfl
  | ok kind =>
    dsimp only [Except.map]
    have written := (begun.openItem kind).toWritten
    rw [absorb_quiet (by rw [written.signals]; rfl), plain.target]
    dsimp only
    rw [conclude_written unoffered written]

/-- What the catch waits for reads the names its subscription's opening evaluates. -/
theorem kindAt_names {ctx : Ctx} (declared : Declared ctx) {subscription : Subscription} {τ : ScopeOccurrenceId} {s s' : State}
    (agree : ∀ c, EvalAt τ (armingReads subscription.trigger) c → c.Agree s s') :
    kindAt ctx subscription τ s' = kindAt ctx subscription τ s := by
  obtain ⟨variables, context, alike⟩ := evalContext_sameAt (program := ctx.program) agree
  unfold kindAt
  rw [context]
  rw [Laws.Subscriptions.waitKind_reads declared (values := s.evalContext ctx.program τ) (names := s.evalContext ctx.program τ) alike alike]

/-- **The whole unit of a token that begins a catch Event is local**, at what it owns and the names its opening evaluates. -/
theorem catch_local {ctx : Ctx} (declared : Declared ctx) (unmarked : Unmarked ctx.program) (unoffered : Unoffered ctx) {v : UnitKey}
    (unseeded : v ≠ .ofRoot .seed) {g : FlowId} {τ : ScopeOccurrenceId} {e : ElementId} {header : Header} {payload : EventPayload}
    {subscription : Subscription} (plain : PlainCatch ctx g e header payload subscription) {type_ : String}
    (typed : ctx.program.sourceType? e = some type_) {s : State} (at_ : Resting ctx.program s)
    (fresh : s.transitions.contains v = false) (stands : s.stands τ = true) :
    LocalAt (Resting ctx.program) (lift (tokenUnit Registry.hooks ctx v (.flow g τ)))
      ⟨ReaderReads v τ (armingReads subscription.trigger) s, ItemWrites v (begunTask v g e τ) fun kind => kindAt ctx subscription τ s = .ok kind⟩ s := by
  have issuing : s.issuing = .ofRoot .seed := congrArg Prod.fst at_.running
  have untabled := untabled_of at_.formed issuing fresh unseeded
  have own : Of v (begunTask v g e τ).id.ordinal := ⟨0, rfl⟩
  have absent := absent_record at_.formed untabled own
  refine LocalAt.congr (f := catchRun ctx v g e τ type_ subscription) ?_ at_ fun s' at' agree => ?_
  · have kept := openedTask_kept (u := v) (f := g) (d := e) (σ := τ) (type_ := type_) s
    have opened := openedTask_begun at_ (u := v) (f := g) (d := e) (σ := τ) (type_ := type_)
    generalize begun : (openedTask v g e τ type_ s).1 = t at kept opened
    obtain ⟨scopes, variables, clock, _, items, _, _, _, writes, _, _, _, _⟩ := kept
    have same : kindAt ctx subscription τ t = kindAt ctx subscription τ s := by
      unfold kindAt
      simp only [Laws.Hooks.evalContext_eq, visible_congr scopes variables ctx.program τ, clock]
    unfold catchRun
    refine LocalAt.next (Then := Begun (begunTask v g e τ) v) item_covers
      ((openedTask_local absent).widen (fun c reads => ?_) (fun c owned => .own owned) fun c written keyed => .inr (item_covers c written keyed)) at_
      (fun t' o ran => ?_) fun s' t' o at' _ ran => ?_
    · cases reads with
      | own owned => exact .own owned
      | placed placed => exact .placed placed
    · obtain rfl : t = t' := by rw [← begun]; exact congrArg Prod.fst (Except.ok.inj ran)
      refine LocalAt.next (Then := Begun (begunTask v g e τ) v) item_covers
        ((LocalAt.read (reads := EvalAt τ (armingReads subscription.trigger)) fun s' _ agree => kindAt_names declared agree).widen
          (fun c reads => .source reads) (fun c h => h.elim) fun c written keyed => .inr (item_covers c written keyed)) opened
        (fun t' kind ran => ?_) fun s' t' kind at' _ ran => (read_split ran).1 ▸ at'
      obtain rfl := (read_split ran).1
      refine LocalAt.next (Then := Begun (begunTask v g e τ) v) item_covers
        (openItem_at own kind opened (same.symm.trans (read_split ran).2) (by rw [items]; exact fun index => unissued_item at_.formed issuing fresh unseeded _ _ index)) opened
        (fun b _ ran' => ?_) fun s' b _ at' _ ran => ok_state ran ▸ at'.openItem kind
      cases ok_state ran'
      have ended := opened.openItem kind
      have unwritten : (t'.openItem kind (begunTask v g e τ)).writes = [] := by
        rw [show (t'.openItem kind (begunTask v g e τ)).writes = t'.writes by simp [openItem_eq, putItem_eq], writes]
        exact congrArg (·.2.2.2.2.2.1) at_.running
      refine LocalAt.next (Then := fun _ => True) item_covers
        (((writeEnded_unwritten ended.issuing ended.toWritten unwritten).weaken (fun _ => Begun.toWritten)).widen (fun c reads => .own reads)
          (fun c written => .own written) fun c written keyed => .inr (item_covers c written keyed)) ended
        (fun _ _ _ => reported_local.widen (fun _ h => h.elim) (fun _ h => h.elim) fun c written keyed => .inr (item_covers c written keyed))
        fun _ _ _ _ _ _ => trivial
    · cases ok_state ran
      exact openedTask_begun at'
  · have ran := agree _ (.own .transition)
    have scope := agree _ (.placed (.scope (List.suffix_refl _)))
    simp only [Cell.Agree] at ran scope
    exact tokenUnit_catch at' unmarked unoffered unseeded
      (by rw [← fresh, Std.ExtTreeMap.contains_eq_isSome_getElem?, Std.ExtTreeMap.contains_eq_isSome_getElem?, ran]) plain typed
      (by rw [← stands]; simp only [State.stands, State.scopeOf?, scope])

/-! ## What it owes the law -/

/-- What the unit does, in the law's vocabulary: it reads `names` where it stands and opens what hangs on its element. -/
def catchEffect (τ : ScopeOccurrenceId) (e : ElementId) (names : NameSet) : Bridge.Effect where
  opens thing := thing = .subscriptions e
  uses _ := False
  ends _ := False
  reads cell := Above τ cell.1 ∧ Laws.IL.Holds names cell.2
  writes _ := False
  removes _ := False
  places place := place = ⟨τ, e⟩

/-- A catch waits for the Signal its subscription names. -/
theorem kindAt_signal {ctx : Ctx} {subscription : Subscription} {τ : ScopeOccurrenceId} {s : State} {kind : OpenKind}
    (opens : kindAt ctx subscription τ s = .ok kind) {detail : SignalWaitDetail} (waits : kind.view.signal = some detail) :
    ∃ signal, (triggerView subscription.trigger).signal = some signal ∧
      (ctx.program.options.signalNames = .identifier → signal.signalRef.map SignalAddress.qualified = some detail.address) := by
  unfold kindAt Feature.Subscriptions.waitKind at opens
  cases trigger : subscription.trigger with
  | signal payload =>
    refine ⟨payload, by simp only [triggerView], fun named => ?_⟩
    rw [trigger] at opens
    simp only [Feature.Subscriptions.signalAddress, named, bind, Except.bind, pure, Except.pure] at opens
    cases ref : payload.signalRef with
    | none => simp only [ref] at opens; cases opens
    | some text =>
      simp only [ref] at opens
      cases opens
      cases waits
      rfl
  | timer payload =>
    simp only [trigger, Functor.map, Except.map, bind, Except.bind, Function.comp_def] at opens
    cases made : Feature.Subscriptions.timerDetail ctx { values := s.evalContext ctx.program τ } payload with
    | error e => simp only [made] at opens; cases opens
    | ok timer =>
      simp only [made] at opens
      cases opens
      simp only [OpenKind.view] at waits
      split at waits <;> cases waits
  | message payload =>
    simp only [trigger, bind, Except.bind, pure, Except.pure] at opens
    cases made : Feature.Subscriptions.resolveName ctx (s.evalContext ctx.program τ) payload.name with
    | error e => simp only [made] at opens; cases opens
    | ok name =>
      simp only [made] at opens
      by_cases many : payload.correlation.length > 1
      · simp only [many, ite_true, throw, throwThe, MonadExceptOf.throw] at opens; cases opens
      · simp only [many, ite_false] at opens; cases opens; cases waits
  | condition payload => simp only [trigger, bind, Except.bind] at opens; cases opens; cases waits
  | error payload => simp only [trigger, bind, Except.bind] at opens; cases opens
  | escalation payload => simp only [trigger, bind, Except.bind] at opens; cases opens
  | compensation => simp only [trigger, bind, Except.bind] at opens; cases opens
  | cancel => simp only [trigger, bind, Except.bind] at opens; cases opens
  | unlisted payload => simp only [trigger, bind, Except.bind] at opens; cases opens

theorem catch_told {ctx : Ctx} {v : UnitKey} {g : FlowId} {e : ElementId} {τ : ScopeOccurrenceId} {header : Header}
    {payload : EventPayload} {subscription : Subscription} (plain : PlainCatch ctx g e header payload subscription) {s : State}
    (stands : τ ∈ s.scopeMap) :
    Told ctx.program v s (catchEffect τ e (armingReads subscription.trigger))
      ⟨ReaderReads v τ (armingReads subscription.trigger) s, ItemWrites v (begunTask v g e τ) fun kind => kindAt ctx subscription τ s = .ok kind⟩ where
  writes c written := by
    cases written with
    | own owned => exact .own owned
    | @scanned p item anchored element site opens hit =>
      refine .opened (item := item) (by rw [anchored]; exact ⟨0, rfl⟩) (fun detail waits => ?_) ⟨e, ?_, rfl⟩ hit
      · obtain ⟨signal, declared, named⟩ := kindAt_signal opens waits
        refine ⟨.completes (.event header payload), signal, ⟨_, Laws.IL.element?_mem plain.found,
          .caught (Laws.IL.event?_event header payload) (by simp only [EventPayload.catch?, plain.role]) declared⟩, named, fun id hangs => ?_⟩
        have named : (Element.event header payload).header.id = e := Laws.IL.element?_header plain.found
        cases hangs with
        | wait => exact .inl (element.trans named.symm)
        | boundary at_ => rw [site] at at_; cases at_
        | arm at_ => rw [site] at at_; cases at_
        | start at_ => rw [site] at at_; cases at_
      · have := HangsOn.wait (program := ctx.program) site
        rwa [element] at this
  reads c read := by
    cases read with
    | own owned => exact .own owned
    | placed placed => exact .placed (place := ⟨τ, e⟩) rfl stands placed
    | source read =>
      cases read with
      | clock => exact .clock
      | seen read =>
        cases read with
        | scope above => exact .placed (place := ⟨τ, e⟩) rfl stands (.scope above)
        | binding above held => exact .binding stands above ⟨above, held⟩

/-- **The unit stays within the account of any unit of work that reaches its element.** -/
theorem catch_sound {program : Program} {unit : Laws.Flow.WorkUnit} {header : Header} {payload : EventPayload} {subscription : Subscription}
    (role : payload.role = .catch subscription) {chain : List ElementId}
    (walked : Laws.Flow.Walked program unit (.enters (.event header payload)) chain) {e : ElementId}
    (named : (Element.event header payload).header.id = e)
    {bounded : Laws.Flow.Region → (Bridge.Place → Prop) → Prop} (τ : ScopeOccurrenceId) :
    Bridge.Sound program bounded (unit.account program) (catchEffect τ e (armingReads subscription.trigger)) where
  reads cell read := ⟨{ reads := armingReads subscription.trigger }, ⟨_, _, walked, .inr ⟨_, .inl (.evaluates
    (.caught (Laws.IL.event?_event header payload) (by simp only [EventPayload.catch?, role]))), rfl⟩⟩, read.2⟩
  writes _ written := written.elim
  opens thing opened := by cases opened; exact ⟨.event header payload, named, _, walked⟩
  uses _ used := used.elim
  ends _ ended := ended.elim
  withdraws _ removes := removes.elim

theorem catchRun_indexes {ctx : Ctx} {v : UnitKey} {g : FlowId} {e : ElementId} {τ : ScopeOccurrenceId} {type_ : String}
    {subscription : Subscription} {s t : State} (at_ : Resting ctx.program s) (ran : catchRun ctx v g e τ type_ subscription s = .ok (t, ())) :
    Compact t ∧ VarsBound t ∧ runningOf t = (.ofRoot .seed, 0, [], [], [], [], {}) := by
  obtain ⟨a, _, opened, ran⟩ := andThen_split ran
  obtain ⟨a', kind, read, ran⟩ := andThen_split ran
  obtain ⟨c, _, opens, ran⟩ := andThen_split ran
  obtain ⟨d, _, ended, last⟩ := andThen_split ran
  obtain rfl := congrArg Prod.fst (Except.ok.inj opened)
  obtain ⟨rfl, -⟩ := read_split read
  have opens := ok_state opens
  have ended := ok_state ended
  have last := ok_state last
  dsimp only at opens ended last
  obtain ⟨scopes, variables, _⟩ := openedTask_kept (u := v) (f := g) (d := e) (σ := τ) (type_ := type_) s
  have openedBound : VarsBound (openedTask v g e τ type_ s).1 := at_.bound.frame scopes variables
  have begun := (openedTask_begun at_ (u := v) (f := g) (d := e) (σ := τ) (type_ := type_)).openItem kind
  subst opens ended last
  have compact := writeEnded_compact (openItem_compact (openedTask_compact at_.compact v g e τ type_) kind (begunTask v g e τ)) ctx v (.arrive g) (some e) τ
  have bound := writeEnded_bound (ctx := ctx) (unit := v) (cause := .arrive g) (element := some e) (owner := τ)
    (openedBound.frame (t := (openedTask v g e τ type_ s).1.openItem kind (begunTask v g e τ)) (by simp [openItem_eq, putItem_eq]) (by simp [openItem_eq, putItem_eq]))
  exact ⟨compact.congr rfl rfl rfl rfl rfl, bound.frame rfl rfl, writeEnded_running (ctx := ctx) begun.toWritten⟩

/-- The unit leaves what it found between units, and queues no signal. -/
theorem catch_settled {ctx : Ctx} {s t : State} (unmarked : Unmarked ctx.program) (unoffered : Unoffered ctx) (at_ : Settled ctx.program s)
    (quiet : firstBreadth s.queuedSignals = none) {v : UnitKey} {g : FlowId} {τ : ScopeOccurrenceId}
    (queued : s.queuedTokens[v]? = some (.flow g τ)) {e : ElementId} {header : Header} {payload : EventPayload} {subscription : Subscription}
    (plain : PlainCatch ctx g e header payload subscription) {type_ : String} (typed : ctx.program.sourceType? e = some type_)
    (ran : tokenUnit Registry.hooks ctx v (.flow g τ) s = .ok t) : Settled ctx.program t ∧ firstBreadth t.queuedSignals = none := by
  obtain ⟨formed, between⟩ := tokenUnit_formed at_.formed at_.between quiet queued ran
  obtain ⟨fresh, unseeded⟩ := ran_fresh ran
  have staged := tokenUnit_catch at_.toResting unmarked unoffered unseeded fresh plain typed
    (stands_of at_.formed (queued_stands at_.formed queued))
  have ran' : catchRun ctx v g e τ type_ subscription s = .ok (t, ()) := staged ▸ lift_ok.mpr ran
  obtain ⟨compact, bound, running⟩ := catchRun_indexes at_.toResting ran'
  refine ⟨{ formed, compact, quiet := tokenUnit_unreported ran, running, bound, between }, ?_⟩
  obtain ⟨a, _, opened, ran⟩ := andThen_split ran'
  obtain ⟨a', kind, read, ran⟩ := andThen_split ran
  obtain ⟨c, _, opens, ran⟩ := andThen_split ran
  obtain ⟨d, _, ended, last⟩ := andThen_split ran
  obtain rfl := congrArg Prod.fst (Except.ok.inj opened)
  obtain ⟨rfl, -⟩ := read_split read
  have unwritten : c.writes = [] := by
    rw [ok_state opens, ← show s.writes = [] from congrArg (·.2.2.2.2.2.1) at_.running]
    simp [openItem_eq, putItem_eq, (openedTask_kept (u := v) (f := g) (d := e) (σ := τ) (type_ := type_) s).2.2.2.2.2.2.2.2.1]
  have same : t.queuedSignals = s.queuedSignals := by
    rw [ok_state last]
    show d.queuedSignals = _
    rw [ok_state ended]
    simp only [writeEnded, unwritten, releases_nil, List.map_nil]
    rw [ok_state opens]
    simp [queueBatch_grouped_eq, journalDraft_eq, openItem_eq, putItem_eq, openedTask, beginOccurrence_eq, takeToken_eq]
  rw [same]; exact quiet

/-- **The catch beside a removal**: its work lies at its own place, and an Event is no scope occurrence's element. -/
theorem catch_beside {ctx : Ctx} {v : UnitKey} {g : FlowId} {e : ElementId} {τ : ScopeOccurrenceId} {header : Header} {payload : EventPayload}
    {subscription : Subscription} (plain : PlainCatch ctx g e header payload subscription) {s : State} (stands : τ ∈ s.scopeMap)
    (queued : s.queuedTokens[v]? = some (.flow g τ)) {names : NameSet} {W : Cell → Prop} :
    Beside ctx.program v s (catchEffect τ e names) ⟨ReaderReads v τ names s, W⟩ where
  stands _ places := by cases places; exact stands
  seat token found := ⟨⟨τ, e⟩, rfl, by rw [queued] at found; cases found; exact (busyScope_flow g τ).symm⟩
  named _ names := names.elim (fun reads => ⟨⟨τ, e⟩, rfl, reads.1⟩) False.elim
  seen _ _ _ reads := by
    cases reads with
    | own owned => cases owned
    | placed placed => cases placed
    | source reads => cases reads with | seen reads => cases reads
  outside _ places _ _ _ _ interior named := by
    cases places
    obtain ⟨element, found, level | active⟩ := interior e named
    · rw [plain.found] at found; cases found; rw [Laws.IL.scope?_event] at level; cases level
    · rw [plain.found] at found; cases found; rw [Laws.IL.activity?_event] at active; cases active

/-- The unit leaves alone what every scope occurrence its token lies outside of holds. -/
theorem catch_confined {ctx : Ctx} (unmarked : Unmarked ctx.program) (unoffered : Unoffered ctx) {v : UnitKey} {g : FlowId} {e : ElementId}
    {τ : ScopeOccurrenceId} {header : Header} {payload : EventPayload} {subscription : Subscription}
    (plain : PlainCatch ctx g e header payload subscription) {type_ : String} (typed : ctx.program.sourceType? e = some type_) {s t : State}
    (at_ : Settled ctx.program s) (queued : s.queuedTokens[v]? = some (.flow g τ)) (ran : tokenUnit Registry.hooks ctx v (.flow g τ) s = .ok t)
    {base : ScopeOccurrenceId} (outside : ¬ Above τ base) : SameInside base s t := by
  obtain ⟨fresh, unseeded⟩ := ran_fresh ran
  have ran' : catchRun ctx v g e τ type_ subscription s = .ok (t, ()) := tokenUnit_catch at_.toResting unmarked unoffered unseeded fresh plain typed
    (stands_of at_.formed (queued_stands at_.formed queued)) ▸ lift_ok.mpr ran
  obtain ⟨a, _, opened, ran⟩ := andThen_split ran'
  obtain ⟨a', kind, read, ran⟩ := andThen_split ran
  obtain ⟨c, _, opens, ran⟩ := andThen_split ran
  obtain ⟨b, _, ended, last⟩ := andThen_split ran
  obtain rfl := congrArg Prod.fst (Except.ok.inj opened)
  obtain ⟨rfl, -⟩ := read_split read
  have first := openedTask_confined (d := e) (type_ := type_) queued outside
  have second := first.trans (openItem_confined kind (occurrence := begunTask v g e τ) outside)
  have unbatched : c.batchTokens = [] := by
    rw [ok_state opens, ← show s.batchTokens = [] from congrArg (·.2.2.1) at_.running]
    simp [openItem_eq, putItem_eq, (openedTask_maps (u := v) (f := g) (d := e) (σ := τ) (type_ := type_) s).2.2.1]
  rw [ok_state last, ok_state ended]
  rw [ok_state opens] at unbatched ⊢
  exact (second.trans (writeEnded_confined unbatched)).trans (.of rfl rfl rfl rfl rfl)

/-- Its account exposes its place, where the program nests it. -/
theorem catch_exposes {program : Program} {unit : Laws.Flow.WorkUnit} {header : Header} {payload : EventPayload} {g : FlowId} {e : ElementId}
    (target : program.target? g = some e) (found : program.element? e = some (.event header payload))
    (shared : Laws.Flow.Shared program unit (.enters (.event header payload))) {v : UnitKey} {τ : ScopeOccurrenceId} {s : State}
    (formed : WellFormed program s) (nests : Nests program s) (queued : s.queuedTokens[v]? = some (.flow g τ)) {names : NameSet} :
    Exposes program s (unit.account program) (catchEffect τ e names) := fun place places => by
  cases places
  obtain ⟨holder, held⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp (queued_stands formed queued))
  have member : holder ∈ s.scopes := by rw [scopes_eq]; exact mem_scopeList.mpr ⟨_, held⟩
  have same := formed.distinct.scopesKeyed _ _ held
  exact ⟨.inl ⟨_, Laws.IL.element?_header found, shared⟩, by rw [found]; rfl, holder, member, same,
    nests.2.flows g τ (mem_allQueuedTokens_of queued) e target holder member same⟩

/-- What the catch's unit owes, beside a removal or not. -/
theorem catch_owed {ctx : Ctx} (declared : Declared ctx) (unmarked : Unmarked ctx.program) (unoffered : Unoffered ctx) {v : UnitKey}
    (unseeded : v ≠ .ofRoot .seed) {g : FlowId} {τ : ScopeOccurrenceId} {e : ElementId} {header : Header} {payload : EventPayload}
    {subscription : Subscription} (plain : PlainCatch ctx g e header payload subscription) {type_ : String}
    (typed : ctx.program.sourceType? e = some type_) {s : State} (at_ : Settled ctx.program s) (fresh : s.transitions.contains v = false)
    (queued : s.queuedTokens[v]? = some (.flow g τ)) :
    Owed ctx (.token v (.flow g τ)) v s (catchEffect τ e (armingReads subscription.trigger)) True :=
  have stands := queued_stands at_.formed queued
  token_owed ⟨_, (catch_local declared unmarked unoffered unseeded plain typed at_.toResting fresh (stands_of at_.formed stands)).weaken fun _ keeping => keeping.1,
      catch_told plain stands, .own .taken, fun _ => catch_beside plain stands queued⟩
    (fun at_ quiet queued ran => (catch_settled unmarked unoffered at_ quiet queued plain typed ran).1)
    fun _ _ ran _ _ outside => catch_confined unmarked unoffered plain typed at_ queued ran (outside _ rfl)

end Kernel.Proofs.Concurrency.Equal
