module

public import Kernel.Proofs.Concurrency.EqualToken
public import Kernel.Proofs.Concurrency.EqualConfined
public import Kernel.Laws.Subscriptions
import all Kernel.IL.Reads
import all Kernel.State.Wait

/-! # Spike: the unit of a token that begins a catch Event

One unit for every catch whose subscription waits on a stimulus and evaluates no condition: a Message's, a Timer's and a
Signal's. -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal

variable {source : Option FlowSource}

open Kernel Kernel.Step Kernel.Laws.State Kernel.Laws.Step
open Kernel.Laws.Hooks (Declared)
open Kernel.Laws.Subscriptions (waitingAt)

/-- A token on `flow` reaches the catch Event `element`, whose subscription opens unconditioned. -/
structure PlainCatch (ctx : Ctx) (flow : FlowId) (element : ElementId) (header : Header) (payload : EventPayload)
    (subscription : Subscription) : Prop where
  target : ctx.program.target? flow = some element
  found : ctx.program.element? element = some (.event header payload)
  role : payload.role = .catch subscription
  unconditioned : Feature.Subscriptions.conditionOf? ctx element = none
  before : (Element.event header payload).jobBefore = false
  unframed : payload.envelope.inputs = [] ∧ ctx.program.framesElement (.event header payload) = false
  /-- No job priority is evaluated as it opens (R-43): admission refuses every priority (`job.priority`). -/
  unpriced : ctx.program.jobPrioritySource element false = none

/-- The hooks that run a catch are the subscriptions feature's. -/
structure Binds (hooks : Hooks) : Prop where
  opens : hooks.openCatch = Feature.Subscriptions.openCatch
  enters : hooks.enterEvent = Feature.Work.enterEvent
  behaves : hooks.behaveCatch = Feature.Subscriptions.behaveCatch

/-- The listeners a catch's begin runs are silent: no take listener on its flow, no start listener on its element. -/
structure Silent (hooks : Hooks) (ctx : Ctx) : Prop where
  listen : ∀ occurrence t, hooks.listen ctx occurrence none [] t = .ok (t, .silent)
  take : ∀ flow scope source t, hooks.take ctx flow scope source t = .ok (t, .silent)
  processEnd : ∀ t, processEnd hooks ctx t = .ok t

theorem Unlistened.silentAt {ctx : Ctx} (silent : Unlistened ctx) : Silent Registry.hooks ctx :=
  ⟨fun _ _ => silent.listen _ _ _ _, silent.take, silent.processEnd⟩

/-- The unit: the begin, the item its subscription opens, and the end. -/
def catchRun (ctx : Ctx) (v : UnitKey) (g : FlowId) (e : ElementId) (τ : ScopeOccurrenceId) (type_ : String) (subscription : Subscription) :
    State → Except Failure (State × Unit) :=
  andThen (fun s => .ok (openedTask v g e τ type_ s)) fun _ =>
  andThen (fun s => (waitingAt ctx subscription e τ s).map (s, ·)) fun kind =>
  andThen (fun s => .ok (s.openItem kind (begunTask v g e τ), ())) fun _ =>
  andThen (fun s => .ok (writeEnded ctx v (.arrive g) (some e) τ s, ())) fun _ =>
  fun s => .ok ({ s with reporting := [] }, ())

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

theorem tokenUnit_catch {hooks : Hooks} (binds : Binds hooks) {ctx : Ctx} {s : State} (at_ : Resting ctx.program s) (unmarked : Unmarked ctx.program)
    (unoffered : Unoffered hooks ctx) (quiet : Silent hooks ctx) {v : UnitKey} (unseeded : v ≠ .ofRoot .seed) (fresh : s.transitions.contains v = false)
    {g : FlowId} {τ : ScopeOccurrenceId} {e : ElementId} {header : Header} {payload : EventPayload} {subscription : Subscription}
    (plain : PlainCatch ctx g e header payload subscription) {type_ : String} (typed : ctx.program.sourceType? e = some type_)
    (stands : s.stands τ = true) :
    lift (tokenUnit hooks ctx v (.flow g τ source)) s = (catchRun ctx v g e τ type_ subscription s).mapError (located (some e) v s) := by
  have signals : s.batchSignals = [] := congrArg (·.2.2.2.1) at_.running
  have issuing : s.issuing = .ofRoot .seed := congrArg Prod.fst at_.running
  have absent := absent_record at_.formed (untabled_of at_.formed issuing fresh unseeded) (id := (begunTask v g e τ).id) ⟨0, rfl⟩
  have named := openedTask_eq v g e τ type_ s
  have begun := openedTask_begun at_ (u := v) (f := g) (d := e) (σ := τ) (type_ := type_)
  obtain ⟨scopes, _, _, owners, items, _⟩ := openedTask_kept (u := v) (f := g) (d := e) (σ := τ) (type_ := type_) s
  have own : (openedTask v g e τ type_ s).1.ownScope (begunTask v g e τ).id τ = τ := begun_frameless at_.formed absent owners scopes
  clear scopes owners
  have stood : ({ s.takeToken v with issuing := v, issueNext := 0 } : State).stands τ = true := by
    rw [← stands]; exact stands_congr (by simp [takeToken_eq])
  generalize opened : openedTask v g e τ type_ s = made at *
  obtain ⟨t, occurrence⟩ := made
  dsimp only at named begun items own
  subst named
  have seed : (s.takeToken v).transitions.contains v = false := by rw [← fresh]; simp [takeToken_eq]
  have empty : (s.takeToken v).batchSignals.length = 0 := by simp [takeToken_eq, signals]
  rw [show located (some e) v s = located (some e) v (s.takeToken v) by simp [located, takeToken_eq]]
  unfold lift tokenUnit catchRun
  rw [moveToken_begins plain.target plain.found plain.before seed unseeded stood (quiet.take g τ source),
    begin_catch plain.found plain.role (fun t => by rw [binds.enters]; exact Laws.Work.enterEvent_unframed plain.unframed) (quiet.listen _) typed stood opened rfl]
  simp only [deferred_unmarked unmarked, binds.opens, binds.behaves, Laws.Subscriptions.openCatch_waits, andThen, opened, empty, located]
  cases waits : waitingAt ctx subscription e τ t with
  | error refused => simp only [show (begunTask v g e τ).scope = τ from rfl, own, waits, Except.map, Except.bind, Except.mapError]
  | ok kind =>
    have calm : Feature.Subscriptions.behaveCatch ctx (begunTask v g e τ) (t.openItem kind (begunTask v g e τ)) = .ok (t.openItem kind (begunTask v g e τ)) :=
      Laws.Subscriptions.behaveCatch_quiet fun item inside => by
        rw [openItem_own at_.formed absent items kind item inside]; exact plain.unconditioned
    have ended := (begun.openItem kind).toWritten
    have scope : (begunTask v g e τ).scope = τ := rfl
    simp only [scope, own, waits, Except.map, Except.bind, calm, absorb_quiet (show (t.openItem kind (begunTask v g e τ)).batchSignals.drop 0 = [] by rw [ended.signals]; rfl),
      conclude_written unoffered quiet.processEnd ended, Except.mapError]

/-- What the catch waits for reads the names its subscription's opening evaluates. -/
theorem waitingAt_names {ctx : Ctx} (declared : Declared ctx) {subscription : Subscription} {e : ElementId}
    (unpriced : ctx.program.jobPrioritySource e false = none) {τ : ScopeOccurrenceId} {s s' : State}
    (agree : ∀ c, EvalAt τ (armingReads subscription.trigger) c → c.Agree s s') :
    waitingAt ctx subscription e τ s' = waitingAt ctx subscription e τ s := by
  obtain ⟨variables, context, alike⟩ := evalContext_sameAt (program := ctx.program) agree
  unfold waitingAt
  rw [context]
  rw [Laws.Subscriptions.waitKind_reads declared (values := s.evalContext ctx.program τ) (names := s.evalContext ctx.program τ) alike alike (by rw [unpriced]; exact ⟨fun every => by simp [valuesRead] at every, fun name held => by simp [valuesRead, Laws.IL.holds_iff] at held⟩)]

/-- **The whole unit of a token that begins a catch Event is local**, at what it owns and the names its opening evaluates. -/
theorem catch_local {hooks : Hooks} (binds : Binds hooks) {ctx : Ctx} (declared : Declared ctx) (unmarked : Unmarked ctx.program) (unoffered : Unoffered hooks ctx) (quiet : Silent hooks ctx) {v : UnitKey}
    (unseeded : v ≠ .ofRoot .seed) {g : FlowId} {τ : ScopeOccurrenceId} {e : ElementId} {header : Header} {payload : EventPayload}
    {subscription : Subscription} (plain : PlainCatch ctx g e header payload subscription) {type_ : String}
    (typed : ctx.program.sourceType? e = some type_) {s : State} (at_ : Resting ctx.program s)
    (fresh : s.transitions.contains v = false) (stands : s.stands τ = true) :
    LocalAt (Resting ctx.program) (lift (tokenUnit hooks ctx v (.flow g τ source)))
      ⟨ReaderReads v τ (armingReads subscription.trigger) s, ItemWrites v (begunTask v g e τ) fun kind => waitingAt ctx subscription e τ s = .ok kind⟩ s := by
  have issuing : s.issuing = .ofRoot .seed := congrArg Prod.fst at_.running
  have untabled := untabled_of at_.formed issuing fresh unseeded
  have own : Of v (begunTask v g e τ).id.ordinal := ⟨0, rfl⟩
  have absent := absent_record at_.formed untabled own
  refine LocalAt.located (f := catchRun ctx v g e τ type_ subscription) ?_ at_ fun s' at' agree => ?_
  · have kept := openedTask_kept (u := v) (f := g) (d := e) (σ := τ) (type_ := type_) s
    have opened := openedTask_begun at_ (u := v) (f := g) (d := e) (σ := τ) (type_ := type_)
    generalize begun : (openedTask v g e τ type_ s).1 = t at kept opened
    obtain ⟨scopes, variables, clock, kept⟩ := kept
    have items := kept.2.1
    have writes := kept.2.2.2.2.2.1
    have same : waitingAt ctx subscription e τ t = waitingAt ctx subscription e τ s := by
      unfold waitingAt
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
        ((LocalAt.read (reads := EvalAt τ (armingReads subscription.trigger)) fun s' _ agree => waitingAt_names declared plain.unpriced agree).widen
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
    exact ⟨_, tokenUnit_catch binds at' unmarked unoffered quiet unseeded
      (by rw [← fresh, Std.ExtTreeMap.contains_eq_isSome_getElem?, Std.ExtTreeMap.contains_eq_isSome_getElem?, ran]) plain typed
      ((stands_congr scope).trans stands)⟩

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

/-- A created kind's Signal is the kind's: `OpenKind.createdJob` makes only a job and `OpenKind.createdTimer` only a Timer. -/
theorem created_signal {kind : OpenKind} {suspended : JobDefinitionRef → Bool} {element : ElementId} {detail : SignalWaitDetail}
    (waits : (kind.created suspended element).view.signal = some detail) : kind.view.signal = some detail := by
  revert waits
  unfold OpenKind.created
  cases kind.view.job with
  | some job =>
    dsimp only
    unfold OpenKind.createdJob
    repeat' split
    all_goals first | exact id | (intro waits; rw [job_unsignalled] at waits; cases waits)
  | none =>
    cases kind.view.timer with
    | some armed =>
      dsimp only
      unfold OpenKind.createdTimer
      split
      · intro waits; rw [timer_unsignalled] at waits; cases waits
      · exact id
    | none => exact id

theorem catch_told {ctx : Ctx} {v : UnitKey} {g : FlowId} {e : ElementId} {τ : ScopeOccurrenceId} {header : Header}
    {payload : EventPayload} {subscription : Subscription} (plain : PlainCatch ctx g e header payload subscription) {s : State}
    (stands : τ ∈ s.scopeMap) :
    Told ctx.program v s (catchEffect τ e (armingReads subscription.trigger))
      ⟨ReaderReads v τ (armingReads subscription.trigger) s, ItemWrites v (begunTask v g e τ) fun kind => waitingAt ctx subscription e τ s = .ok kind⟩ where
  writes c written := by
    cases written with
    | own owned => exact .own owned
    | @scanned p item anchored element site opens hit =>
      obtain ⟨kind, suspended, opens, made⟩ := opens
      refine .opened (item := item) (by rw [anchored]; exact ⟨0, rfl⟩) (fun detail waits => ?_) ⟨e, ?_, rfl⟩ hit
      · rw [made] at waits
        obtain ⟨signal, declared, named⟩ := Laws.Subscriptions.waitingAt_signal opens (created_signal waits)
        refine ⟨.completes (.event header payload), signal, ⟨_, Laws.IL.element?_mem plain.found,
          .caught (Laws.IL.event?_event header payload) (Laws.IL.catch?_catch plain.role) declared⟩, named, fun id hangs => ?_⟩
        have named : (Element.event header payload).header.id = e := Laws.IL.element?_header plain.found
        exact .inl (((HangsOn.wait (program := ctx.program) site).unique hangs).symm.trans (element.trans named.symm))
      · have := HangsOn.wait (program := ctx.program) site
        rwa [element] at this
  reads c read := by
    cases read with
    | own owned => exact .own owned
    | placed placed => exact .placed (place := ⟨τ, e⟩) rfl stands placed
    | suspension above => exact .placed (place := ⟨τ, e⟩) rfl stands (.calls above)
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
    (.caught (Laws.IL.event?_event header payload) (Laws.IL.catch?_catch role))), rfl⟩⟩, Laws.IL.holds_iff.mp read.2⟩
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

/-- The unit leaves what it found between units. -/
theorem catch_settled {hooks : Hooks} (binds : Binds hooks) {ctx : Ctx} (forms : Forms hooks ctx) {s t : State} (unmarked : Unmarked ctx.program) (unoffered : Unoffered hooks ctx) (quiet : Silent hooks ctx) (at_ : Settled ctx.program s)
    {v : UnitKey} {g : FlowId} {τ : ScopeOccurrenceId}
    (queued : s.queuedTokens[v]? = some (.flow g τ source)) {e : ElementId} {header : Header} {payload : EventPayload} {subscription : Subscription}
    (plain : PlainCatch ctx g e header payload subscription) {type_ : String} (typed : ctx.program.sourceType? e = some type_)
    (ran : tokenUnit hooks ctx v (.flow g τ source) s = .ok t) : Settled ctx.program t := by
  obtain ⟨formed, between⟩ := forms at_.formed at_.between queued ran
  obtain ⟨fresh, unseeded⟩ := ran_fresh ran
  have staged := tokenUnit_catch (source := source) binds at_.toResting unmarked unoffered quiet unseeded fresh plain typed
    (stands_of at_.formed (queued_stands at_.formed queued))
  have ran' : catchRun ctx v g e τ type_ subscription s = .ok (t, ()) := mapError_ok' (staged ▸ lift_ok.mpr ran)
  obtain ⟨compact, bound, running⟩ := catchRun_indexes at_.toResting ran'
  exact { formed, compact, quiet := tokenUnit_unreported ran, running, bound, between }

/-- **The catch beside a removal**: its work lies at its own place, and an Event is no scope occurrence's element. -/
theorem catch_beside {ctx : Ctx} {v : UnitKey} {g : FlowId} {e : ElementId} {τ : ScopeOccurrenceId} {header : Header} {payload : EventPayload}
    {subscription : Subscription} (plain : PlainCatch ctx g e header payload subscription) {s : State} (stands : τ ∈ s.scopeMap)
    (queued : s.queuedTokens[v]? = some (.flow g τ source)) {names : NameSet} {W : Cell → Prop} :
    Beside ctx.program v s (catchEffect τ e names) ⟨ReaderReads v τ names s, W⟩ where
  stands _ places := by cases places; exact stands
  seat token found := ⟨⟨τ, e⟩, rfl, by rw [queued] at found; cases found; exact (busyScope_flow g τ source).symm⟩
  named _ names := names.elim (fun reads => ⟨⟨τ, e⟩, rfl, reads.1⟩) False.elim
  seen _ _ _ reads := by
    cases reads with
    | own owned => cases owned
    | placed placed => cases placed
    | source reads => cases reads with | seen reads => cases reads
  rooted _ reaches := by
    obtain ⟨_, _, _, unremoving⟩ := reaches
    exact unremoving.2.1.elim
  outside _ places _ _ _ _ interior named := by
    cases places
    obtain ⟨element, found, level | active⟩ := interior e named
    · rw [plain.found] at found; cases found; rw [Laws.IL.scope?_event] at level; cases level
    · rw [plain.found] at found; cases found; rw [Laws.IL.activity?_event] at active; cases active

/-- The unit leaves alone what every scope occurrence its token lies outside of holds. -/
theorem catch_confined {hooks : Hooks} (binds : Binds hooks) {ctx : Ctx} (unmarked : Unmarked ctx.program) (unoffered : Unoffered hooks ctx) (quiet : Silent hooks ctx) {v : UnitKey} {g : FlowId} {e : ElementId}
    {τ : ScopeOccurrenceId} {header : Header} {payload : EventPayload} {subscription : Subscription}
    (plain : PlainCatch ctx g e header payload subscription) {type_ : String} (typed : ctx.program.sourceType? e = some type_) {s t : State}
    (at_ : Settled ctx.program s) (queued : s.queuedTokens[v]? = some (.flow g τ source)) (ran : tokenUnit hooks ctx v (.flow g τ source) s = .ok t)
    {base : ScopeOccurrenceId} (outside : ¬ Above τ base) : SameInside base s t := by
  obtain ⟨fresh, unseeded⟩ := ran_fresh ran
  have ran' : catchRun ctx v g e τ type_ subscription s = .ok (t, ()) := mapError_ok' (tokenUnit_catch (source := source) binds at_.toResting unmarked unoffered quiet
    unseeded fresh plain typed (stands_of at_.formed (queued_stands at_.formed queued)) ▸ lift_ok.mpr ran)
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
theorem token_exposes {program : Program} {unit : Laws.Flow.WorkUnit} {header : Header} {payload : EventPayload} {g : FlowId} {e : ElementId}
    (target : program.target? g = some e) (found : program.element? e = some (.event header payload))
    (shared : Laws.Flow.Shared program unit (.enters (.event header payload))) {v : UnitKey} {τ : ScopeOccurrenceId} {s : State}
    (formed : WellFormed program s) (nests : Nests program s) (queued : s.queuedTokens[v]? = some (.flow g τ source)) {effect : Bridge.Effect}
    (placed : ∀ place, effect.places place → place = ⟨τ, e⟩) : Exposes program s (unit.account program) effect := fun place places => by
  cases placed place places
  obtain ⟨holder, held⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp (queued_stands formed queued))
  have member : holder ∈ s.scopes := by rw [scopes_eq]; exact mem_scopeList.mpr ⟨_, held⟩
  have same := formed.distinct.scopesKeyed _ _ held
  exact ⟨.inl ⟨_, Laws.IL.element?_header found, shared⟩, by rw [found]; rfl, holder, member, same, .flow,
    nests.2.flows g τ source (mem_allQueuedTokens_of queued) e target holder member same⟩

/-- What the catch's unit owes, beside a removal or not. -/
theorem catch_owed {hooks : Hooks} (binds : Binds hooks) {ctx : Ctx} (forms : Forms hooks ctx) (declared : Declared ctx) (unmarked : Unmarked ctx.program) (unoffered : Unoffered hooks ctx) (quiet : Silent hooks ctx) {v : UnitKey}
    (unseeded : v ≠ .ofRoot .seed) {g : FlowId} {τ : ScopeOccurrenceId} {e : ElementId} {header : Header} {payload : EventPayload}
    {subscription : Subscription} (plain : PlainCatch ctx g e header payload subscription) {type_ : String}
    (typed : ctx.program.sourceType? e = some type_) {s : State} (at_ : Settled ctx.program s) (fresh : s.transitions.contains v = false)
    (queued : s.queuedTokens[v]? = some (.flow g τ source)) :
    Owed hooks ctx (.token v (.flow g τ source)) v s (catchEffect τ e (armingReads subscription.trigger)) True :=
  have stands := queued_stands at_.formed queued
  token_owed ⟨_, (catch_local binds declared unmarked unoffered quiet unseeded plain typed at_.toResting fresh (stands_of at_.formed stands)).weaken fun _ keeping => keeping.1,
      catch_told plain stands, .own .taken, fun _ => catch_beside plain stands queued⟩
    (fun at_ queued ran => catch_settled binds forms unmarked unoffered quiet at_ queued plain typed ran)
    fun _ _ ran _ _ outside _ => catch_confined binds unmarked unoffered quiet plain typed at_ queued ran (outside _ rfl)

end Kernel.Proofs.Concurrency.Equal
