module

public import Cuts
public import Interrupts
import all Kernel.State
import all Kernel.State.Items
import all Kernel.State.Fired
import all Kernel.State.Busy
import all Kernel.State.Removal
import all Kernel.Hooks
import all Kernel.Registry
import all Kernel.Laws.Admission.Profile
import all Kernel.IL.Types.Options
import all Kernel.IL.Types
import all Kernel.Feature.Work
import all Kernel.Feature.Subscriptions
import all Kernel.Feature.Subscriptions.Delivery
import Kernel.Laws.State.Fire

/-! Scratch (K5b Q3, second half): a queued Signal or Conditional firing runs. A catch Event completes, with its Event-Based Gateway where
it is an arm. -/

@[expose] public section

namespace K5bFires

open Kernel Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bOffered K5bWaking K5bBegins K5bLeaves K5bEnters K5bDisarms K5bRaised K5bCuts
open Kernel.Laws.State hiding ordered HangsOn Fired
open Kernel.Laws.Flow (WorkUnit Walked Acts)
open Kernel.Feature.Subscriptions (trigger fireCatch fireBoundary fireEventStart admitFiring catchTargets scheduledSignal)
open K5bAccuracy (Wired)

local instance : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t u : State} {v : UnitKey} {item : OpenItem} {fired : Fired}

/-! ## What a queued firing asks -/

/-- A firing another unit queued: a Signal's or a condition's. A Timer's and a Message's run as their input's own first unit, alone. -/
def Queued : Fired → Prop
  | .signal firing => scheduledSignal (.signal firing) = false
  | .condition _ => True
  | .timer _ | .message _ => False

/-- `triggerActivity` answers a queued firing with a fault, whatever the state. -/
theorem triggerActivity_queued (queued : Queued fired) (header : Header) (payload : ActivityPayload) :
    ∃ e, ∀ u, Registry.hooks.triggerActivity ctx header payload item fired u = .error e := by
  rw [Laws.Registry.hooks_triggerActivity]
  cases fired with
  | signal => exact ⟨_, fun _ => rfl⟩
  | condition => exact ⟨_, fun _ => rfl⟩
  | timer | message => exact queued.elim

theorem Queued.unscheduled (queued : Queued fired) : scheduledSignal fired = false := by
  cases fired with
  | signal => exact queued
  | condition => rfl
  | timer | message => exact queued.elim

theorem Queued.bare (queued : Queued fired) : Feature.Subscriptions.firedTargets fired = ([], []) := by
  cases fired with
  | signal | condition => rfl
  | timer | message => exact queued.elim

/-- Whether a queued firing is admitted reads no state, and it brings no value. -/
theorem admit_queued (wired : Wired ctx) (queued : Queued fired) (hooks : Feature.Subscriptions.SubscriptionsHooks) (subscription : Subscription) (item : OpenItem) :
    ∃ check : Except Failure Unit, ∀ u, admitFiring hooks ctx subscription item fired u = check.map fun _ => (u, []) := by
  have carries : ctx.program.options.signalPayload = .none := by
    rw [Laws.AdmissionRegistry.standards_of_admit wired.stage.admitted wired.stage.invariant]; rfl
  cases fired with
  | timer | message => exact queued.elim
  | condition =>
    unfold admitFiring
    dsimp only
    cases item.kind.view.conditional.isSome with
    | false => exact ⟨.error _, fun _ => rfl⟩
    | true => exact ⟨.ok (), fun _ => rfl⟩
  | signal firing =>
    unfold admitFiring Feature.Subscriptions.signalVariables
    simp only [carries]
    cases item.kind.view.signal with
    | none => exact ⟨.error _, fun _ => rfl⟩
    | some detail =>
      cases Feature.Subscriptions.signalDelivered firing.trigger with
      | none => exact ⟨.error _, fun _ => rfl⟩
      | some address =>
        dsimp only
        cases !address.matches detail.address with
        | true => exact ⟨.error _, fun _ => rfl⟩
        | false =>
          cases firing.payload.isSome with
          | true => exact ⟨.error _, fun _ => rfl⟩
          | false =>
            cases firing.variables.isEmpty with
            | false => exact ⟨.error _, fun _ => rfl⟩
            | true => exact ⟨.ok (), fun _ => rfl⟩

/-- A step behind a check that asks the state nothing. -/
theorem runs_checked {Holds : State → Prop} {F : Kernel.Proofs.Concurrency.Equal.Footprint} {f g : State → Outcome} {check : Except Failure Unit}
    (same : ∀ u, f u = check.bind fun _ => g u) (runs : Runs Holds (lift g) F s) : Runs Holds (lift f) F s := by
  cases check with
  | ok => rw [show f = g from funext same]; exact runs
  | error e =>
    refine ⟨fun s' _ _ t a ran => ?_, fun s' _ _ e' failed => ⟨e', ?_⟩⟩
    · rw [lift_ok, same] at ran; cases ran
    · unfold lift at failed ⊢; rw [same] at failed ⊢; exact failed

/-! ## A catch Event completes -/

/-- What a catch's firing does once admitted. -/
def caught (ctx : Ctx) (item : OpenItem) (gateway : Option OccurrenceId) (u : State) : Outcome :=
  let closed := u.closeItem item.id
  let closed := match gateway with
    | some gateway => (closed.disarm gateway).signal (.complete gateway (.flows []) (.values []) .outward)
    | none => closed
  (ctx.requireFrame closed item.element item.id.occurrence).map fun _ => closed.signal (.complete item.id.occurrence .outgoing (.values []) .outward)

/-- The gateway whose arm the item is, if it is one. -/
def gatewayOf (item : OpenItem) : Option OccurrenceId :=
  match item.site with
  | .arm gateway => some gateway
  | _ => none

theorem fireCatch_eq (wired : Wired ctx) (queued : Queued fired) (hooks : Feature.Subscriptions.SubscriptionsHooks) (subscription : Subscription) (gateway : Option OccurrenceId) :
    ∃ check : Except Failure Unit, ∀ u, fireCatch hooks ctx subscription gateway item fired u = check.bind fun _ => caught ctx item gateway u := by
  obtain ⟨check, admits⟩ := admit_queued wired queued hooks subscription item
  refine ⟨check, fun u => ?_⟩
  unfold fireCatch catchTargets caught
  rw [admits, queued.bare]
  cases check with
  | error => rfl
  | ok =>
    cases gateway with
    | none =>
      simp only [Except.map, bind, Except.bind, Ctx.frameWrite, List.append_nil, List.isEmpty_nil, ite_true, List.filter_nil]
    | some gateway =>
      simp only [Except.map, bind, Except.bind, List.isEmpty_nil, Bool.and_self, ite_true, List.filter_nil]

/-- The item is a catch Event's own wait or an arm. -/
def Catches (item : OpenItem) : Prop := item.site = .wait ∨ ∃ gateway, item.site = .arm gateway

theorem trigger_catch (wired : Wired ctx) (queued : Queued fired) (catches : Catches item) :
    ∃ check : Except Failure Unit, ∀ u, Registry.hooks.trigger ctx item fired u = check.bind fun _ => caught ctx item (gatewayOf item) u := by
  rw [Laws.Registry.hooks_trigger]
  unfold trigger gatewayOf
  cases Feature.Subscriptions.retriesExhausted item.kind.view with
  | true => exact ⟨.error _, fun _ => rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false, queued.unscheduled]
    rcases catches with site | ⟨gateway, site⟩ <;> rw [site] <;> dsimp only
    all_goals
      split
      · exact fireCatch_eq wired queued _ _ _
      · exact ⟨.error _, fun _ => rfl⟩

/-! ## What it touches -/

/-- What closing the open `item` writes. -/
inductive ItemWrites (item : OpenItem) (s : State) : Cell → Prop where
  | item : ItemWrites item s (.item item.id)
  | itemsWhere {p : OpenItem → Bool} : p item = true → ItemWrites item s (.itemsWhere p)
  | attached {host : OccurrenceId} : item.attachedTo = some host → ItemWrites item s (.attached host)
  | idled : ItemWrites item s (.idled s.issuing)

inductive CatchReads (item : OpenItem) (s : State) : Cell → Prop where
  | running : CatchReads item s .running
  | item {c} : ItemWrites item s c → ¬ c.Scan → CatchReads item s c
  | owners : CatchReads item s (.owners item.id.occurrence)
  | arms {gateway c} : gatewayOf item = some gateway → DisarmReads gateway s c → CatchReads item s c

inductive CatchWrites (item : OpenItem) (s : State) : Cell → Prop where
  | running : CatchWrites item s .running
  | item {c} : ItemWrites item s c → CatchWrites item s c
  | arms {gateway c} : gatewayOf item = some gateway → DisarmWrites gateway s c → CatchWrites item s c

def catchCells (item : OpenItem) (s : State) : Kernel.Proofs.Concurrency.Equal.Footprint := ⟨CatchReads item s, CatchWrites item s⟩

theorem catch_covers (c : Cell) (written : (catchCells item s).writes c) (keyed : ¬ c.Scan) : (catchCells item s).reads c := by
  cases written with
  | running => exact .running
  | item written => exact .item written keyed
  | arms at_ written => exact .arms at_ (.own written keyed)

/-- What a state a queued firing runs in holds. -/
structure Waits (ctx : Ctx) (item : OpenItem) (u : State) : Prop where
  formed : WellFormed ctx.program u
  stands : u.openItems[item.id]? = some item

/-- Closing the fired item is local. -/
theorem closeItem_runs {F : Kernel.Proofs.Concurrency.Equal.Footprint} (covers : ∀ c, F.writes c → ¬ c.Scan → F.reads c) (at_ : Waits ctx item s) (running : F.reads .running)
    (writes : ∀ c, ItemWrites item s c → F.writes c) : Runs (Waits ctx item) (fun u => .ok (u.closeItem item.id, ())) F s := by
  refine closes_runs (gone := fun u => (u.openItems[item.id]?).toList) covers at_ (fun u at_ => closeItem_closes at_.formed.distinct.items item.id) (fun t' at' _ => by rw [at'.stands, at_.stands])
    running ⟨covers _ (writes _ .idled) (fun h => h), writes _ .idled⟩ fun other inside => ?_
  rw [at_.stands, Option.toList_some, List.mem_singleton] at inside
  subst inside
  exact ⟨writes _ .item, fun p hit => writes _ (.itemsWhere hit), fun host hangs => writes _ (.attached hangs)⟩

theorem closeItem_formed (at_ : Waits ctx item s) : WellFormed ctx.program (s.closeItem item.id) :=
  (closeItem_fired at_.formed (mem_itemList.mpr ⟨_, at_.stands⟩)).1

/-- Disarming touches no more once items are gone. -/
theorem disarm_fewer {gateway : OccurrenceId} (scopes : t.scopeMap = s.scopeMap) (issuing : t.issuing = s.issuing) (instance_ : t.instanceId = s.instanceId)
    (items : ∀ (key : ItemKey) item, t.openItems[key]? = some item → s.openItems[key]? = some item)
    (records : ∀ (id : OccurrenceId) o, t.occurrenceMap[id]? = some o → s.occurrenceMap[id]? = some o) :
    (∀ c, DisarmWrites gateway t c → DisarmWrites gateway s c) ∧ ∀ c, DisarmReads gateway t c → DisarmReads gateway s c := by
  have hung : ∀ {other}, Hung gateway t other → Hung gateway s other := fun hung => ⟨items _ _ hung.1, hung.2⟩
  have named : ∀ o, key t o = key s o := fun o => by
    rw [← keyOf_eq_key, ← keyOf_eq_key]
    exact keyOf_seen (fun c seen => by cases seen with | scope _ => simp only [Cell.Agree, scopes]) instance_
  have writes : ∀ c, DisarmWrites gateway t c → DisarmWrites gateway s c := fun c written => by
    cases written with
    | idled => rw [issuing]; exact .idled
    | attached => exact .attached
    | item at_ => exact .item (hung at_)
    | itemsWhere at_ hit => exact .itemsWhere (hung at_) hit
    | record at_ => exact .record (hung at_)
    | itemOrdinal at_ => exact .itemOrdinal (hung at_)
    | ref at_ found => rw [named]; exact .ref (hung at_) (records _ _ found)
  refine ⟨writes, fun c read => ?_⟩
  cases read with
  | own written keyed => exact .own (writes _ written) keyed
  | running => exact .running
  | chain at_ found above => exact .chain (hung at_) (records _ _ found) above
  | instanceId => exact .instanceId

/-- An occurrence that owns no scope occurrence has no frame. -/
theorem frameless (formed : WellFormed ctx.program s) {id : OccurrenceId} (unowning : ∀ (x : ScopeOccurrenceId) (entry : ScopeOccurrence), s.scopeMap[x]? = some entry → entry.occurrence ≠ some id)
    (index : (Cell.owners id).Agree s t) : t.localScope? id = none := by
  have none_ : ∀ x, x ∉ s.owners.getD id ∅ := fun x inside => by
    have owned := (formed.owners.members _ _).mp inside
    unfold ownerIn at owned
    obtain ⟨entry, found, named⟩ := Option.bind_eq_some_iff.mp owned
    exact unowning _ _ found named
  have empty : (s.owners.getD id ∅).keys = [] := List.eq_nil_iff_forall_not_mem.mpr fun x inside => none_ x (Std.ExtTreeMap.mem_keys.mp inside)
  have same := K5bContests.ownedBy_seen index fun k inside => by rw [empty] at inside; cases inside
  have bare : s.ownedBy id = [] := by simp only [State.ownedBy, ownedIn, empty, List.filterMap_nil]
  simp only [State.localScope?, same, bare, List.find?_nil, Option.map_none]

theorem closeItem_frame (u : State) (key : ItemKey) (id : OccurrenceId) : (u.closeItem key).localScope? id = u.localScope? id := by rfl

theorem disarm_frame (u : State) (host id : OccurrenceId) : (u.disarm host).localScope? id = u.localScope? id := by rw [disarm_def]; rfl

theorem signal_frame (u : State) (signal : Signal) (id : OccurrenceId) : (u.signal signal).localScope? id = u.localScope? id := by rw [signal_eq]; rfl

/-- What the step has left once the fired item is closed: an indexed state in which its occurrence has no frame. -/
def Closed (item : OpenItem) (u : State) : Prop := Indexed u ∧ u.localScope? item.id.occurrence = none

/-- **The completion of a fired catch is local.** -/
theorem catch_runs (at_ : Waits ctx item s) (unowning : ∀ (x : ScopeOccurrenceId) (entry : ScopeOccurrence), s.scopeMap[x]? = some entry → entry.occurrence ≠ some item.id.occurrence) :
    Runs (Waits ctx item) (lift (caught ctx item (gatewayOf item))) (catchCells item s) s := by
  have closed : ∀ {u}, Waits ctx item u → (Cell.owners item.id.occurrence).Agree s u → Closed item (u.closeItem item.id) := fun {u} held index =>
    ⟨⟨(closeItem_formed held).rangeKeyed, (closeItem_formed held).attached⟩, by rw [closeItem_frame]; exact frameless at_.formed unowning index⟩
  have fewer : ∀ {gateway}, _ := fun {gateway} => disarm_fewer (gateway := gateway) (t := s.closeItem item.id) (s := s) rfl rfl rfl
    (fun key other found => by
      rw [closeItem_eq] at found
      simp only [Std.ExtTreeMap.getElem?_erase] at found
      split at found
      · cases found
      · exact found) fun _ _ found => found
  have arms : Runs (Closed item) (fun u => .ok (match gatewayOf item with
      | some gateway => (u.disarm gateway).signal (.complete gateway (.flows []) (.values []) .outward)
      | none => u, ())) (catchCells item s) (s.closeItem item.id) := by
    cases arm : gatewayOf item with
    | none => exact batched_runs catch_covers .running .running (g := id) batched_id ()
    | some gateway =>
      have one : Runs (Closed item) (fun u => .ok (u.disarm gateway, ())) (catchCells item s) (s.closeItem item.id) :=
        ⟨((disarm_local (closed at_ (.refl _ _)).1).weaken fun u held => held.1).widen (fun c read => .arms arm (fewer.2 c read)) (fun c written => .arms arm (fewer.1 c written))
          fun c written keyed => .inr (catch_covers c written keyed), fun _ _ _ _ failed => by cases failed⟩
      exact (Runs.next (Then := Any) (g := fun _ u => .ok (u.signal (.complete gateway (.flows []) (.values []) .outward), ())) catch_covers one (closed at_ (.refl _ _))
        (fun t _ _ => batched_runs catch_covers .running .running (batched_signal _) ()) fun _ _ _ _ _ _ => trivial).map id fun _ => rfl
  refine (Runs.next (Then := Closed item) (g := fun _ => andThen (fun u => .ok (match gatewayOf item with
      | some gateway => (u.disarm gateway).signal (.complete gateway (.flows []) (.values []) .outward)
      | none => u, ())) fun _ => andThen (fun u => (ctx.requireFrame u item.element item.id.occurrence).map fun answer => (u, answer)) fun _ u =>
        .ok (u.signal (.complete item.id.occurrence .outgoing (.values []) .outward), ())) catch_covers
    (closeItem_runs catch_covers at_ .running fun _ => .item) at_ (fun t _ ran => ?_) fun u t _ held agree ran => ?_).map id fun u => ?_
  · cases ran
    refine Runs.next (Then := fun u => u.localScope? item.id.occurrence = none) catch_covers arms (closed at_ (.refl _ _)) (fun t _ ran => ?_) fun u t _ held _ ran => ?_
    · have bare : t.localScope? item.id.occurrence = none := by
        cases ran
        have := (closed at_ (.refl _ _)).2
        cases gatewayOf item with
        | none => exact this
        | some gateway => dsimp only; rw [signal_frame, disarm_frame]; exact this
      exact Runs.next (Then := Any) catch_covers (runs_question (pick := fun u => ctx.requireFrame u item.element item.id.occurrence) catch_covers fun t' held _ => by
        unfold Ctx.requireFrame; rw [held, bare]) bare (fun t _ _ => batched_runs catch_covers .running .running (batched_signal _) ()) fun _ _ _ _ _ _ => trivial
    · cases ran
      cases gatewayOf item with
      | none => exact held.2
      | some gateway => dsimp only; rw [signal_frame, disarm_frame]; exact held.2
  · cases ran; exact closed held (agree _ .owners)
  · unfold lift caught andThen
    dsimp only
    cases gatewayOf item <;> dsimp only <;> cases ctx.requireFrame _ item.element item.id.occurrence <;> rfl

/-! ## What it does, told -/

/-- What the unit that fires `item` knows of it: an earlier unit armed it, and nothing but it uses its occurrence. -/
structure Fireable (ctx : Ctx) (s : State) (item : OpenItem) : Prop where
  record : ∃ occurrence, s.occurrenceMap[item.id.occurrence]? = some occurrence
  addressed : Addressed UsedAt ctx.program item
  alone : ∀ (key : ItemKey) other, s.openItems[key]? = some other → key.occurrence = item.id.occurrence → key = item.id
  /-- A Signal catch's own wait alone has something hang on its occurrence: its scheduled deliveries. -/
  bare : ∀ (key : ItemKey) other, s.openItems[key]? = some other → other.attachedTo = some item.id.occurrence → item.attachedTo = none ∧ Riding ctx s other
  unowning : ∀ (x : ScopeOccurrenceId) (entry : ScopeOccurrence), s.scopeMap[x]? = some entry → entry.occurrence ≠ some item.id.occurrence

/-- The effect takes a fired item it resumes. -/
theorem Fireable.taken {effect : Effect} (fires : Fireable ctx s item) (stands : s.openItems[item.id]? = some item) (spends : Spends (conditionReads ctx) ctx.program effect item)
    (acts : effect.acts (item.attachedTo.getD item.id.occurrence)) (placed : ∃ place, effect.places place ∧ place.scope = item.id.occurrence.scope) : ∃ occurrence, Takes (conditionReads ctx) ctx.program s effect item occurrence :=
  let ⟨occurrence, record⟩ := fires.record
  ⟨occurrence, stands, record, fires.addressed, spends, fires.alone, fires.unowning, placed, fun key other found at_ => by
    obtain ⟨free, riding⟩ := fires.bare key other found at_
    exact riding.spends at_ (by rw [free] at acts; exact acts)⟩

/-- What a catch's firing asks of its unit: it takes the item, and at an arm all that hangs on the gateway. -/
structure Firing (ctx : Ctx) (v : UnitKey) (item : OpenItem) (s : State) (effect : Effect) : Prop where
  takes : ∃ occurrence, Takes (conditionReads ctx) ctx.program s effect item occurrence
  hangs : ∀ host, item.attachedTo = some host → gatewayOf item = some host
  arms : ∀ gateway, gatewayOf item = some gateway → Parting ctx v s effect gateway

theorem catch_told (at_ : Waits ctx item s) (issuing : s.issuing = v) {effect : Effect} (does : Firing ctx v item s effect) :
    Told (conditionReads ctx) ctx.program v s effect (catchCells item s) := by
  obtain ⟨occurrence, takes⟩ := does.takes
  refine ⟨fun c written => ?_, fun c read => ?_⟩
  · cases written with
    | running => exact .own .running
    | arms arm written => exact (disarm_told at_.formed issuing (does.arms _ arm)).writes c written
    | item written =>
      cases written with
      | item => exact .taken takes (fun h => h) .item
      | itemsWhere hit => exact .closed takes.ended hit
      | attached hangs => exact (disarm_told at_.formed issuing (does.arms _ (does.hangs _ hangs))).writes _ .attached
      | idled => rw [issuing]; exact .own .idled
  · cases read with
    | running => exact .own .running
    | owners => exact .held takes .owners
    | arms arm read => exact (disarm_told at_.formed issuing (does.arms _ arm)).reads c read
    | item written keyed =>
      cases written with
      | item => exact .held takes .item
      | itemsWhere => exact absurd trivial keyed
      | attached hangs => exact (disarm_told at_.formed issuing (does.arms _ (does.hangs _ hangs))).reads _ (.own .attached keyed)
      | idled => rw [issuing]; exact .own .idled

/-! ## Its effect -/

/-- What the firing of a catch does: it works where the catch waits and resumes it, or all the arms of its gateway. -/
def catchingEffect (item : OpenItem) (s : State) : Effect where
  opens _ := False
  uses _ := False
  ends _ := False
  reads _ := False
  writes _ := False
  removes _ := False
  places := (· = ⟨item.id.occurrence.scope, item.element⟩)
  acts := (· = item.attachedTo.getD item.id.occurrence)
  resumes thing := ∃ (key : ItemKey) (other : OpenItem), s.openItems[key]? = some other ∧ other.attachedTo.getD other.id.occurrence = item.attachedTo.getD item.id.occurrence ∧
    ∃ id, UsedAt ctx.program other id ∧ thing = .subscriptions id

/-- What the arms of a gateway are to the unit that fires one: each stands on the gateway in its scope occurrence, armed by an earlier unit. -/
structure Arms (ctx : Ctx) (s : State) (item : OpenItem) (gateway : OccurrenceId) : Prop where
  hangs : item.attachedTo = some gateway
  record : ∃ occurrence, s.occurrenceMap[gateway]? = some occurrence
  stands : gateway.scope ∈ s.scopeMap
  each : ∀ other, Hung gateway s other → (Fireable ctx s other ∧ ∃ id, UsedAt ctx.program other id) ∨ Riding ctx s other

theorem catching_firing (at_ : Waits ctx item s) (fires : Fireable ctx s item) (used : ∃ id, UsedAt ctx.program item id) (hangs : ∀ host, item.attachedTo = some host → gatewayOf item = some host)
    (arms : ∀ gateway, gatewayOf item = some gateway → Arms ctx s item gateway) : Firing ctx v item s (catchingEffect (ctx := ctx) item s) := by
  obtain ⟨id, used⟩ := used
  refine ⟨fires.taken at_.stands (.resumes used ⟨_, _, at_.stands, rfl, id, used, rfl⟩ rfl) rfl ⟨_, rfl, rfl⟩, hangs, fun gateway arm => ?_⟩
  have own := arms gateway arm
  have lies : item.id.occurrence.scope = gateway.scope := by
    obtain ⟨_, record⟩ := fires.record
    rw [← hung_scope at_.formed ⟨at_.stands, own.hangs⟩ record, ← at_.formed.owned.occurrenceKeys _ (mem_occurrenceList.mpr ⟨_, record⟩), at_.formed.distinct.occurrencesKeyed _ _ record]
  have spends : ∀ other, Hung gateway s other → Spends (conditionReads ctx) ctx.program (catchingEffect (ctx := ctx) item s) other := fun other hung => by
    have same : other.attachedTo.getD other.id.occurrence = item.attachedTo.getD item.id.occurrence := by rw [hung.2, own.hangs]; rfl
    rcases own.each other hung with ⟨_, id, used⟩ | riding
    · exact .resumes used ⟨_, other, hung.1, same, id, used, rfl⟩ same
    · exact riding.spends hung.2 (by rw [hung.2] at same; exact same)
  have keyed : ∀ {key : ItemKey} {other}, s.openItems[key]? = some other → other.attachedTo = some gateway → Hung gateway s other := fun found at' =>
    ⟨by rw [at_.formed.distinct.items _ _ found]; exact found, at'⟩
  refine ⟨.inr ⟨own.record, ⟨_, rfl, lies⟩, fun key other found at' => spends other (keyed found at'), .inr ⟨_, _, at_.stands, own.hangs⟩⟩, ⟨_, rfl, lies ▸ own.stands, lies⟩, fun other hung => .inr ?_⟩
  have placed : other.id.occurrence.scope = gateway.scope := by
    obtain ⟨_, record⟩ := (own.each other hung).elim (·.1.record) (·.record)
    rw [← hung_scope at_.formed hung record, ← at_.formed.owned.occurrenceKeys _ (mem_occurrenceList.mpr ⟨_, record⟩), at_.formed.distinct.occurrencesKeyed _ _ record]
  have same : gateway = item.attachedTo.getD item.id.occurrence := by rw [own.hangs]; rfl
  rcases own.each other hung with ⟨fireable, _⟩ | riding
  · exact fireable.taken hung.1 (spends other hung) (by rw [hung.2]; exact same) ⟨_, rfl, lies.trans placed.symm⟩
  · exact riding.taken hung same ⟨_, rfl, lies.trans placed.symm⟩

/-- Its unit's account is charged with nothing: the use is the broadcast's or the write's that queued the firing. -/
theorem catching_sound {bounded : Laws.Flow.Region → (Place → Prop) → Prop} {account : Laws.Flow.Account} :
    Kernel.Proofs.Concurrency.Bridge.Sound ctx.program bounded account (catchingEffect (ctx := ctx) item s) :=
  ⟨fun _ read => read.elim, fun _ written => written.elim, fun _ opened => opened.elim, fun _ used => used.elim, fun _ ended => ended.elim, fun _ removed => removed.elim⟩

/-- **The second half of Q3 for `trigger` at a catch Event or an arm.** -/
theorem catch_held (wired : Wired ctx) (queued : Queued fired) (catches : Catches item) (at_ : Waits ctx item s) (issuing : s.issuing = v) (fires : Fireable ctx s item) :
    Runs (Waits ctx item) (lift (Registry.hooks.trigger ctx item fired)) (catchCells item s) s ∧
      ∀ effect, Firing ctx v item s effect → Told (conditionReads ctx) ctx.program v s effect (catchCells item s) := by
  obtain ⟨check, same⟩ := trigger_catch wired queued catches
  exact ⟨runs_checked same (catch_runs at_ fires.unowning), fun effect does => catch_told at_ issuing does⟩

end K5bFires

#print axioms K5bFires.frameless
#print axioms K5bFires.trigger_catch
#print axioms K5bFires.triggerActivity_queued
#print axioms K5bFires.catch_held
#print axioms K5bFires.catching_firing
