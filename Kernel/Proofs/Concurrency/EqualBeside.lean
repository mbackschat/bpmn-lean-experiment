module

public import Kernel.Proofs.Concurrency.EqualUnits
public import Kernel.Proofs.Concurrency.EqualRuns
import all Kernel.State
import all Kernel.Step.Commit
import all Kernel.Feature.Work

/-! # Spike: a Signal throw beside a removal

A throw reads every open item its Signal reaches, so beside a removal it says where each of them stands. -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal

variable {source source' : Option FlowSource}

open Kernel Kernel.Step Kernel.Laws.State Kernel.Laws.Step
open Kernel.State (atOrBelow)
open Kernel.Laws.Hooks (Declared)

/-- Queuing tokens that lie outside a scope occurrence, under keys that hold none within it, leaves alone what it holds. -/
theorem queued_outside {base : ScopeOccurrenceId} {unit : UnitKey} : ∀ (xs : List (Token × Nat)) (m : TreeMap UnitKey Token compare),
    (∀ x ∈ xs, atOrBelow base x.1.busyScope = false) → (∀ (i : Nat) (token : Token), m[unit.tokenUnit i]? = some token → atOrBelow base token.busyScope = false) →
    ∀ (key : UnitKey) (token : Token), atOrBelow base token.busyScope = true →
      ((xs.foldl (fun queued (token, index) => queued.insert (unit.tokenUnit index) token) m)[key]? = some token ↔ m[key]? = some token)
  | [], _, _, _, _, _, _ => .rfl
  | (one, i) :: xs, m, outside, held, key, token, inside => by
    have first := outside _ (.head _)
    refine (queued_outside xs (m.insert (unit.tokenUnit i) one) (fun x h => outside x (.tail _ h)) (fun j other found => ?_) key token inside).trans ?_
    · rw [Std.ExtTreeMap.getElem?_insert] at found
      split at found
      · cases found; exact first
      · exact held j other found
    · rw [Std.ExtTreeMap.getElem?_insert]
      split
      · rename_i same
        have same := Std.LawfulEqCmp.eq_of_compare same
        subst same
        refine ⟨fun found => ?_, fun found => ?_⟩
        · cases found; rw [first] at inside; cases inside
        · rw [held i token found] at inside; cases inside
      · exact .rfl

theorem batchEnded_confined {unit : UnitKey} {cause : Cause} {element : Option ElementId} {owner base : ScopeOccurrenceId} {s : State}
    (outside : ∀ token ∈ s.batchTokens, ¬ Above token.busyScope base) (fresh : ∀ i, s.queuedTokens[unit.tokenUnit i]? = none) :
    SameInside base s (batchEnded unit cause element owner s) := by
  unfold batchEnded
  rw [journalDraft_eq, queueBatch_grouped_eq]
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun key token inside => ?_, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => .rfl, fun _ _ _ => .rfl⟩
  exact queued_outside s.batchTokens.zipIdx s.queuedTokens (fun x h => outside_of (outside _ (List.fst_mem_of_mem_zipIdx h)))
    (fun i other found => by rw [fresh i] at found; cases found) key token inside

theorem leftTask_confined {base : ScopeOccurrenceId} {occurrence : Occurrence} {out : FlowId} (outside : ¬ Above occurrence.id.scope base) (s : State) :
    SameInside base s (leftTask occurrence out s) := by
  unfold leftTask
  rw [recordEnd_eq, emit_eq, withoutRecord_eq]
  refine ⟨fun _ _ => rfl, fun id inside => ?_, fun _ _ => rfl, fun _ _ _ => .rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => .rfl, fun _ _ _ => .rfl⟩
  have other : occurrence.id ≠ id := fun same => outside (atOrBelow_suffix.mp (by rw [← same] at inside; exact inside))
  simp [Std.ExtTreeMap.getElem?_erase, other]

variable {ctx : Ctx}

/-- The unit leaves alone what every scope occurrence its token lies outside of holds, whomever it reaches. -/
theorem throw_confined (unmarked : Unmarked ctx.program) (unoffered : Unoffered Registry.hooks ctx) (silent : Unlistened ctx) {u : UnitKey} (absorbs : Absorbs ctx u) {f : FlowId}
    {σ : ScopeOccurrenceId} {d : ElementId} {header : Header} {payload : EventPayload} {record : SignalThrow} {out : FlowId}
    (plain : PlainThrow ctx f d header payload record out) {type_ : String} (typed : ctx.program.sourceType? d = some type_) {s t : State}
    (at_ : Settled ctx.program s) (queued : s.queuedTokens[u]? = some (.flow f σ source)) (ran : tokenUnit Registry.hooks ctx u (.flow f σ source) s = .ok t)
    {base : ScopeOccurrenceId} (outside : ¬ Above σ base) : SameInside base s t := by
  obtain ⟨fresh, unseeded⟩ := ran_fresh ran
  have ran' : throwRun ctx u f d σ type_ record { originOf (begunTask u f d σ) with element := header.id } out s = .ok (t, ()) := mapError_ok' (tokenUnit_throw (source := source) at_.toResting unmarked unoffered silent unseeded fresh absorbs plain typed (stands_of at_.formed (queued_stands at_.formed queued)) ▸ lift_ok.mpr ran)
  unfold throwRun at ran'
  obtain ⟨a, _, opened, ran⟩ := andThen_split ran'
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
  have maps := openedTask_maps (u := u) (f := f) (d := d) (σ := σ) (type_ := type_) s
  have empty : s.batchTokens = [] := congrArg (·.2.2.1) at_.running
  have absent : ∀ i, s.queuedTokens[u.tokenUnit i]? = none := fun i => by
    cases held : s.queuedTokens[u.tokenUnit i]? with
    | none => rfl
    | some _ => exact ((at_.formed.queues.absent fresh unseeded).1 i (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [held]; rfl))).elim
  have first := openedTask_confined (d := d) (type_ := type_) queued outside
  have second : SameInside base (openedTask u f d σ type_ s).1 b := by rw [notes]; exact .of rfl rfl rfl rfl rfl
  have third : SameInside base b c := by
    rw [leaves]
    split
    · exact leftTask_confined outside b
    · exact .refl _ _
  have tokens : c.queuedTokens = s.queuedTokens.erase u := by
    rw [leaves, notes, ← maps.2.1]
    split <;> simp [leftTask, recordEnd_eq, emit_eq, withoutRecord_eq, noted]
  have batch : ∀ token ∈ c.batchTokens, token.busyScope = σ := by
    rw [leaves, notes]
    split <;> simp [leftTask, recordEnd_eq, emit_eq, withoutRecord_eq, noted, maps.2.2.1, empty, busyScope_flow, begunTask]
  have fourth : SameInside base c e := by
    rw [ended]
    refine batchEnded_confined (fun token inside => by rw [batch token inside]; exact outside) fun i => ?_
    rw [tokens, Std.ExtTreeMap.getElem?_erase, absent i, ite_self]
  rw [last]
  exact (((first.trans second).trans third).trans fourth).trans (.of rfl rfl rfl rfl rfl)

/-- No open item a Signal reaches lies within an occurrence of its own element, as where a process calls itself it may. -/
def Unnested (program : Program) (s : State) : Prop :=
  ∀ (key : ItemKey) item, s.openItems[key]? = some item → ∀ x entry, Above item.scope x → s.scopeMap[x]? = some entry → Interior program entry →
    entry.element ≠ some item.element

theorem item_scope {program : Program} {s : State} (formed : WellFormed program s) {key : ItemKey} {item : OpenItem} (found : s.openItems[key]? = some item) :
    item.scope = key.occurrence.scope := by
  obtain ⟨_, inside, at_, _, scope⟩ := formed.owned.itemOccurrences _ (mem_itemList.mpr ⟨_, found⟩)
  have there := formed.owned.occurrenceKeys _ inside
  rw [at_, formed.distinct.items _ _ found] at there
  rw [← scope, ← there]

/-- How the throw lies beside a removal: at its token's scope occurrence, and at each open item its Signal reaches. -/
theorem throw_beside {u : UnitKey} {f : FlowId} {σ : ScopeOccurrenceId} {d : ElementId} {header : Header} {payload : EventPayload} {record : SignalThrow}
    {out : FlowId} (plain : PlainThrow ctx f d header payload record out) {s : State} (formed : WellFormed ctx.program s)
    (queued : s.queuedTokens[u]? = some (.flow f σ source)) (unnested : Unnested ctx.program s) {names : NameSet} {W : Cell → Prop} :
    Beside ctx.program u s (throwEffect ctx σ d names record s) ⟨ThrowsReads ctx u σ names record s, W⟩ where
  stands _ places := by
    rcases places with rfl | ⟨_, key, item, _, found, _, rfl⟩
    · exact queued_stands formed queued
    · exact scopeMap_of_ids formed.distinct (formed.owned.itemScopes item (mem_itemList.mpr ⟨_, found⟩))
  seat token seated := ⟨⟨σ, d⟩, .inl rfl, by rw [queued] at seated; cases seated; exact (busyScope_flow f σ source).symm⟩
  named _ names := names.elim (fun reads => ⟨⟨σ, d⟩, .inl rfl, reads.1⟩) False.elim
  seen _ key item reads found hit := by
    cases reads with
    | own owned => cases owned
    | placed placed => cases placed
    | source reads => cases reads with | seen reads => cases reads
    | receivers addressed read =>
      cases read with
      | waiting => exact ⟨_, .inr ⟨_, key, item, addressed, found, hit, rfl⟩, item_scope formed found⟩
      | seen _ _ chain => cases chain
  outside _ places x entry above stands interior named := by
    rcases places with rfl | ⟨_, key, item, _, found, _, rfl⟩
    · obtain ⟨element, found, level | active⟩ := interior d named
      · rw [plain.found] at found; cases found; rw [Laws.IL.scope?_event] at level; cases level
      · rw [plain.found] at found; cases found; rw [Laws.IL.activity?_event] at active; cases active
    · exact unnested key item found x entry above stands interior named
  rooted _ := fun ⟨_, _, _, _, removes, _⟩ => removes.elim

/-- What the throw's unit owes, beside a removal or not, whoever it reaches. -/
theorem throw_owed_beside (declared : Declared ctx) (unmarked : Unmarked ctx.program) (unoffered : Unoffered Registry.hooks ctx) (silent : Unlistened ctx) {u : UnitKey} (unseeded : u ≠ .ofRoot .seed)
    (absorbs : Absorbs ctx u) {f : FlowId} {σ : ScopeOccurrenceId} {d : ElementId} {header : Header} {payload : EventPayload} {record : SignalThrow}
    {out : FlowId} (plain : PlainThrow ctx f d header payload record out) {type_ : String} (typed : ctx.program.sourceType? d = some type_) {s : State}
    (at_ : Settled ctx.program s) (fresh : s.transitions.contains u = false) (queued : s.queuedTokens[u]? = some (.flow f σ source)) (unnested : Unnested ctx.program s) :
    Owed Registry.hooks ctx (.token u (.flow f σ source)) u s (throwEffect ctx σ d (beginReads ctx.program (.event header payload)) record s) True :=
  have stands := queued_stands at_.formed queued
  token_owed ⟨_, (throw_local declared unmarked unoffered unseeded absorbs plain typed at_.toResting fresh (stands_of at_.formed stands) silent).weaken
      fun _ keeping => keeping.1, throw_told at_.formed stands, .own .taken, fun _ => throw_beside plain at_.formed queued unnested⟩
    (fun at_ queued ran => throw_settled unmarked unoffered silent at_ absorbs queued plain typed ran)
    fun _ _ ran _ _ outside _ => throw_confined unmarked unoffered silent absorbs plain typed at_ queued ran (outside _ (.inl rfl))

/-! ## What the throw's account exposes of its receivers -/

/-- The element `id` is neither a Scope nor an Activity. -/
def Leaf (program : Program) (id : ElementId) : Prop :=
  ∀ element, program.element? id = some element → element.scope? = none ∧ element.activity? = none

/-- What an account removes whole is a Scope or an Activity: a boundary's host, or a looping Activity. -/
def RootsWhole (program : Program) (account : Laws.Flow.Account) : Prop :=
  ∀ region root, account.withdraws region → region.inclusive = true → region.root = some root → ¬ Leaf program root

/-- The account exposes each place of the work: at its own element, or where an Event waits there for another element it
exposes, such as a boundary's host or the Event Sub-Process a start begins. -/
def ExposesWaits (program : Program) (s : State) (account : Laws.Flow.Account) (effect : Bridge.Effect) : Prop :=
  ∀ place, effect.places place → ∃ id, account.exposed id ∧ (program.element? id).isSome = true ∧ ∃ holder ∈ s.scopes, holder.id = place.scope ∧
    ((id = place.element ∧ ∃ work, PlacedIn program holder work id) ∨ (Leaf program place.element ∧ (∃ work, LiesIn program holder work id) ∧
      ∀ outer ∈ s.scopes, Laws.State.Within s place.scope outer.id → outer.element ≠ some id))

/-- `exposed_apart`, for work that also waits for an element beside its own. -/
theorem waits_apart {program : Program} (il : Laws.IL.ILNested program) {s : State} (nested : NestedKey program s) (formed : WellFormed program s)
    {own other : Laws.Flow.Account} {effect effect' : Bridge.Effect} (whole : RootsWhole program own) (exposes : ExposesWaits program s other effect') :
    Bridge.ExposedApart program (Removal.RunRemoves program s) own other effect effect' :=
  fun _ _ place withdraws _ bounded places reached => by
    obtain ⟨id, exposed, known, holder, held, at_, ⟨rfl, _, placed⟩ | ⟨leaf, ⟨_, lies⟩, inner⟩⟩ := exposes place places
    · exact ⟨_, exposed, .removes (Removal.removes_of_run il nested formed.distinct bounded held at_ placed known reached)⟩
    · refine ⟨id, exposed, ?_⟩
      rcases bounded with everything | within
      · exact .removes (.everything everything)
      rcases within place reached with ⟨inclusive, rooted⟩ | ⟨anchor, anchored⟩
      · exact (whole _ _ withdraws inclusive rooted leaf).elim
      · exact .removes ((Removal.covered_within il nested formed.distinct anchored.member anchored.anchors anchored.within rfl holder held at_ _ id lies known).resolve_right
          fun ⟨_, named⟩ => inner anchor anchored.member anchored.within named)

/-- What the visit a throw makes to a receiver exposes: the element the receiver's subscription hangs on, or the Event Sub-Process
the visit begins. -/
inductive Exposing (program : Program) : Laws.Flow.Visit → ElementId → Prop where
  | anchor {visit : Laws.Flow.Visit} {id : ElementId} : Laws.Flow.Anchors program visit id → Exposing program visit id
  | begun {element : Element} : Exposing program (.enters element) element.header.id

/-- **A throw's account exposes where its token stands and every open item its Signal reaches**, whatever it waits at. Where an item
stands is one fact of the item and its subscription. -/
theorem throw_exposes {unit : Laws.Flow.WorkUnit} {g : FlowId} {e : ElementId} {header : Header} {payload : EventPayload} {record : SignalThrow}
    {out : FlowId} (plain : PlainThrow ctx g e header payload record out) (shared : Laws.Flow.Shared ctx.program unit (.enters (.event header payload)))
    (runs : ¬ Laws.Flow.Stops unit.walk (.event header payload)) {v : UnitKey} {τ : ScopeOccurrenceId} {s : State} (formed : WellFormed ctx.program s)
    (nests : Nests ctx.program s) (queued : s.queuedTokens[v]? = some (.flow g τ source'))
    (sited : ∀ (address : SignalAddress) (key : ItemKey) item, Feature.Propagation.thrownAddress ctx (s.evalContext ctx.program τ) record = .ok address →
      s.openItems[key]? = some item → Waits address item = true → ∃ visit id, Laws.Flow.SignalCaught ctx.program (.event header payload) visit ∧
        Exposing ctx.program visit id ∧ (ctx.program.element? id).isSome = true ∧ ∃ holder ∈ s.scopes, holder.id = item.scope ∧
          ((id = item.element ∧ ∃ work, PlacedIn ctx.program holder work id) ∨ (Leaf ctx.program item.element ∧ (∃ work, LiesIn ctx.program holder work id) ∧
            ∀ outer ∈ s.scopes, Laws.State.Within s item.scope outer.id → outer.element ≠ some id))) :
    ExposesWaits ctx.program s (unit.account ctx.program) (throwEffect ctx τ e (beginReads ctx.program (.event header payload)) record s) := fun place places => by
  classical
  rcases places with rfl | ⟨address, key, item, addressed, found, waits, rfl⟩
  · obtain ⟨exposed, known, holder, held, at_, placed⟩ :=
      token_exposes plain.target plain.found shared formed nests queued (effect := catchEffect τ e {}) (fun _ h => h) _ rfl
    exact ⟨_, exposed, known, holder, held, at_, .inl ⟨rfl, placed⟩⟩
  · obtain ⟨visit, id, caught, exposing, known, where_⟩ := sited address key item addressed found waits
    refine ⟨id, ?_, known, where_⟩
    have acts : Laws.Flow.Acts ctx.program unit (.event header payload) := .inr ⟨⟨_, shared⟩, runs⟩
    cases exposing with
    | anchor anchors => exact .inr ⟨{ thing := .subscriptions id, takes := decide (Laws.Flow.TakesSubscription visit) }, .signals acts caught anchors decide_eq_true_iff, rfl⟩
    | begun => exact .inl ⟨_, rfl, resumed_walked acts caught⟩

/-- **A Terminate End and a Signal throw that begin concurrently commute on the registered hooks, from the admission law**, though the
throw reads every open item and the Terminate End removes some: the law has no throw reach a subscription within what a concurrent unit
removes. `exposes` is the throw's own (`throw_exposes`), `whole` the program's. -/
theorem terminate_throw_commute (declared : Declared ctx) (law : Laws.Flow.Apart ctx.program) (unmarked : Unmarked ctx.program)
    (unconditional : ∀ id, Feature.Subscriptions.conditionOf? ctx id = none) (silent : Unlistened ctx) (il : Laws.IL.ILNested ctx.program) {mechanism : QueuingMechanism}
    {unit unit' : Laws.Flow.WorkUnit} (concurrent : Laws.Flow.Concurrent ctx.program mechanism (unit.account ctx.program) (unit'.account ctx.program))
    {f g : FlowId} {σ τ : ScopeOccurrenceId} {d e : ElementId} {header header' : Header} {payload payload' : EventPayload} {record : SignalThrow} {out : FlowId}
    (terminates : PlainTerminate ctx f σ d header payload) (throws : PlainThrow ctx g e header' payload' record out)
    {chain chain' : List ElementId} (walked : Laws.Flow.Walked ctx.program unit (.enters (.event header payload)) chain)
    (walked' : Laws.Flow.Walked ctx.program unit' (.enters (.event header' payload')) chain') (runs : ¬ Laws.Flow.Stops unit'.walk (.event header' payload'))
    {typeD typeE : String} (typedD : ctx.program.sourceType? d = some typeD) (typedE : ctx.program.sourceType? e = some typeE)
    {s t t' : State} (at_ : Settled ctx.program s) (nested : NestedKey ctx.program s) (unnested : Unnested ctx.program s) {p q : UnitKey} {i j : Nat}
    (distinct : p.tokenUnit i ≠ q.tokenUnit j) (queued : s.queuedTokens[p.tokenUnit i]? = some (.flow f σ source))
    (queued' : s.queuedTokens[q.tokenUnit j]? = some (.flow g τ source')) {entry : ScopeOccurrence} (found : s.scopeMap[σ]? = some entry)
    (anchors : Removal.Anchors ctx.program (terminated header) entry)
    (whole : RootsWhole ctx.program (unit.account ctx.program)) (exposes : ExposesWaits ctx.program s (unit'.account ctx.program) (throwEffect ctx τ e (beginReads ctx.program (.event header' payload')) record s))
    (ran : tokenUnit Registry.hooks ctx (p.tokenUnit i) (.flow f σ source) s = .ok t) (ran' : tokenUnit Registry.hooks ctx (q.tokenUnit j) (.flow g τ source') s = .ok t') :
    (t.queuedTokens[q.tokenUnit j]? = some (.flow g τ source') ∧ t'.queuedTokens[p.tokenUnit i]? = some (.flow f σ source)) ∧
      ∃ x, tokenUnit Registry.hooks ctx (q.tokenUnit j) (.flow g τ source') t = .ok x ∧ tokenUnit Registry.hooks ctx (p.tokenUnit i) (.flow f σ source) t' = .ok x := by
  have unoffered := unoffered_of unconditional
  obtain ⟨fresh, unseeded⟩ := ran_fresh ran
  obtain ⟨fresh', unseeded'⟩ := ran_fresh ran'
  have idle : ¬ ∃ base, Reaches ctx.program s (throwEffect ctx τ e (beginReads ctx.program (.event header' payload')) record s) base := fun ⟨_, _, _, _, _, h, _⟩ => h
  simp only [← unitRun_token] at ran ran' ⊢
  exact concurrent_commute (a := .token _ (.flow f σ source)) (b := .token _ (.flow g τ source')) law concurrent at_ distinct rfl rfl (shaped_token _ _ _) (shaped_token _ _ _) queued queued'
    (terminate_owed unmarked unoffered silent unseeded (absorbs_token ctx p i) terminates typedD at_ fresh found anchors queued)
    (throw_owed_beside declared unmarked unoffered silent unseeded' (absorbs_token ctx q j) throws typedE at_ fresh' queued' unnested)
    (fun _ => trivial) (fun _ => trivial) (fun _ h => (idle h).elim)
    (terminate_sound terminates.role walked at_.formed d found anchors) (throw_sound throws.role walked' runs τ e s)
    (waits_apart il nested at_.formed whole exposes) (fun _ _ _ _ removes => removes.elim) ran ran'

end Kernel.Proofs.Concurrency.Equal
