module

public import Thrown
public import Joining
public import Neighbours
public import Inner
import all Inner
import all Thrown
import all Joining
import all Mixing
import all Batch
import all EqualScan
import all Raised
import all Caught
import all Neighbours
import all Arrived
import all Begins
import all Begun
import all Cancels
import all Crosses
import all Enters
import all EqualBegin
import all EqualBound
import all EqualCompact
import all EqualHook
import all EqualSettled
import all EqualTask
import all EqualWrite
import all Fired
import all Guarded
import all Hosted
import all Hosts
import all Jobs
import all Kernel.Feature.Flow
import all Kernel.Feature.Scopes
import all Kernel.Feature.Subscriptions
import all Kernel.Feature.Subscriptions.Conditions
import all Kernel.Hooks
import all Kernel.IL.Types
import all Kernel.Laws.Step
import all Kernel.Registry
import all Kernel.State
import all Kernel.State.Busy
import all Kernel.State.Draft
import all Kernel.State.Items
import all Kernel.State.Removal
import all Kernel.State.Token
import all Kernel.State.Wait
import all Kernel.Step
import all Kernel.Step.Begin
import all Kernel.Step.Commit
import all Kernel.Step.Finish
import all Kernel.Step.Jobs
import all Kernel.Step.Order
import all Kernel.Step.Release
import all Kernel.Step.Stale
import all Leads
import all Lineage
import all Mixed
import all Opens
import all Own
import all Pair
import all Removes
import all Scoped
import all Signalled
import all Stages
import all Standing
import all Unit
import all Works
import all Kernel.Feature.Propagation
import all Kernel.Feature.Propagation.Throws
import all Kernel.Feature.Work
import all Kernel.Laws.Hooks
import all Kernel.Laws.IL.Reads

/-!
# Spike (K5b, sixteenth pilot): a token that reaches a Signal throw

The whole unit where at least one item hears the Signal: the begin, `arriveThrow`, and the end that queues one firing for each receiver and the throw's own
completion behind them. Where nobody hears it the completion runs in the same unit, which `Throughs` treats.
-/

@[expose] public section

namespace K5bCasting

open Kernel Kernel.Step Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bOffered K5bUnit K5bStages K5bWaking K5bCarried K5bLeaves K5bOpens K5bThrown K5bHosts
open Kernel.Laws.State hiding ordered HangsOn Fired
open Kernel.Laws.Step (journalDraft_eq)
open Kernel.Feature.Propagation (throwSignal)
open K5bAccuracy (Wired)
open K5bArrived (ArriveStart)

local instance waitsCasting : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t u : State} {v : UnitKey} {flow : FlowId} {source : Option FlowSource} {e : ElementId} {scope : ScopeOccurrenceId} {header : Header} {payload : EventPayload} {record : SignalThrow} {type_ : String}

/-- A throw Event of a Signal whose begin maps and frames nothing. -/
structure PlainThrow (ctx : Ctx) (e : ElementId) (header : Header) (payload : EventPayload) (record : SignalThrow) : Prop where
  declared : ctx.program.element? e = some (.event header payload)
  throws : payload.role = .throw (.signal record)
  unmapped : payload.envelope.inputs = []
  unframed : ctx.program.framesElement (.event header payload) = false

/-- What the hook runs in. -/
abbrev arrived (v : UnitKey) (flow : FlowId) (e : ElementId) (scope : ScopeOccurrenceId) (type_ : String) (s : State) : State := (openedTask v flow e scope type_ s).1

/-- What the throw picks there. -/
abbrev picks (ctx : Ctx) (header : Header) (payload : EventPayload) (record : SignalThrow) (o : Occurrence) (u : State) : Except Failure (State → State) :=
  broadcasting ctx payload record (K5bThrown.source header o) o u

/-- **Who hears a throw, and what they are fired with**: the items that wait for its address where it runs. -/
def Receives (ctx : Ctx) (header : Header) (payload : EventPayload) (record : SignalThrow) (o : Occurrence) (u : State) (receivers : List OpenItem) (firing : SignalFiring) : Prop :=
  ∃ address variables, Feature.Propagation.thrownAddress ctx (u.evalContext ctx.program (u.ownScope o.id o.scope)) record = Except.ok address ∧ receivers = Feature.Propagation.ownReceivers ctx u address ∧ firing = Feature.Propagation.thrownFiring address variables record.asynchronous

/-- Somebody hears it: the throw queues more than its own completion. -/
def Heard_ (ctx : Ctx) (header : Header) (payload : EventPayload) (record : SignalThrow) (o : Occurrence) (u : State) : Prop :=
  ∀ g, picks ctx header payload record o u = .ok g → ∃ item rest firing intent, g = broadcast (item :: rest) firing intent (leaving payload o)

/-- What the unit starts from. -/
structure CastStart (ctx : Ctx) (v : UnitKey) (flow : FlowId) (scope : ScopeOccurrenceId) (source : Option FlowSource) (e : ElementId) (header : Header) (payload : EventPayload) (record : SignalThrow) (type_ : String) (s : State) : Prop
    extends ArriveStart ctx v flow scope source s where
  heard : Heard_ ctx header payload record (begunTask v flow e scope) (arrived v flow e scope type_ s)

/-- Dropping the reports touches no cell. -/
theorem unreported_agree (c : Cell) (t : State) : c.Agree t { t with reporting := [] } := by cases c <;> exact rfl

theorem unreported_runs {Holds : State → Prop} : Runs Holds (fun u => .ok ({ u with reporting := [] }, ())) ⟨fun _ => False, fun _ => False⟩ t :=
  ⟨fun t' _ _ u a ran => by
    cases ran
    exact ⟨_, rfl, fun c => ⟨fun no => no.elim, fun _ => ⟨unreported_agree c t, unreported_agree c t'⟩⟩⟩, fun _ _ _ _ failed => by cases failed⟩

/-- How a unit ends that queued signals, whatever it hands the population. -/
theorem queued_end {task : ElementId} (issuing : t.issuing = v) :
    Runs (fun u => u.issuing = v) (fun u => .ok (firesEnded v flow scope task u, ())) ⟨Owns v, Owns v⟩ t := by
  have covers : ∀ c, (⟨Owns v, Owns v⟩ : Foot).writes c → ¬ c.Scan → (⟨Owns v, Owns v⟩ : Foot).reads c := fun _ own _ => own
  have same : (fun u : State => (.ok (firesEnded v flow scope task u, ()) : Except Failure (State × Unit))) =
      andThen (journal v (.arrive flow) (some task) scope) fun _ => andThen (fun u => .ok (closing v [] u, ())) fun _ u => .ok ({ u with reporting := [] }, ()) := by
    funext u; rfl
  rw [same]
  refine Runs.next (Then := fun u => u.issuing = v) covers ((Runs.mk ((journal_local (Holds := fun u => u.issuing = v) v (.arrive flow) (some task) scope).at issuing) (fun _ _ _ _ failed => by cases failed)).widen (fun c read => ?_) (fun c wrote => ?_) covers) issuing ?_ ?_
  · cases (show c = .running from read); exact .running
  · rcases wrote with same | same <;> cases same
    · exact .running
    · exact .transition
  · intro t1 a ran
    cases ran
    have idle : (journalDraft v (.arrive flow) (some task) scope t).issuing = v := by rw [journalDraft_eq]; exact issuing
    have mine : ∀ c, ClosingWrites v [] (journalDraft v (.arrive flow) (some task) scope t) c → Owns v c := fun c wrote => by
      cases wrote with
      | running => exact .running
      | idled => rw [idle]; exact .idled
      | outbox => exact .outbox
      | token index => exact .token index
      | signal index => rw [batchKey_none (by simp)]; exact .signal _
    exact Runs.next (Then := fun _ => True) covers ((Runs.mk ((closing_local (Holds := fun u => u.issuing = v) v []).at idle) (fun _ _ _ _ failed => by cases failed)).widen mine mine covers) idle
      (fun _ _ _ => unreported_runs.widen (fun _ no => no.elim) (fun _ no => no.elim) covers) fun _ _ _ _ _ _ => trivial
  · intro u t1 _ held _ ran
    cases ran; rw [journalDraft_eq]; exact held

/-! ## The unit is its stages -/

theorem throw_dispatches (wired : Wired ctx) (plain : PlainThrow ctx e header payload record) {o : Occurrence} (named : o.element = e) :
    dispatch Registry.hooks ctx o {} [] u = Registry.hooks.arriveThrow ctx header payload (.signal record) o u := by
  have unlistened := K5bSilent.silent wired.stage.admitted
  have enters : Registry.hooks.enterEvent ctx header payload o u = .ok u := by
    rw [Laws.Registry.hooks_enterEvent]; exact Laws.Work.enterEvent_unframed ⟨plain.unmapped, plain.unframed⟩
  have entered : entryOf Registry.hooks ctx o {} [] u = .ok (u, some { behave := Registry.hooks.arriveThrow ctx header payload (.signal record) o }) := by
    unfold entryOf
    have unlooped : bodyLoop? (.event header payload) o = none := by simp [bodyLoop?, Element.envelope?]
    simp only [named, plain.declared, unlooped, List.isEmpty_nil, ite_true]
    unfold eventEntry
    simp only [plain.throws, enters, bind, Except.bind]
  unfold dispatch runStages
  simp only [entered, bind, Except.bind]
  unfold afterEntry openStage
  simp only [Bool.not_false, Option.isNone_none, Bool.true_and, ite_true, unlistened.listen, bind, Except.bind, pure, Except.pure]
  rw [ite_eq_right (by decide +kernel), ite_eq_left (by decide +kernel)]

theorem cast_begins (wired : Wired ctx) (plain : PlainThrow ctx e header payload record) (typed : ctx.program.sourceType? e = some type_) (target : ctx.program.target? flow = some e)
    (unmarked : (ctx.program.element? e).any (·.jobBefore) = false) (unseeded : v ≠ .ofRoot .seed) (site : K5bUnit.Site ctx v flow scope source s) :
    arrive Registry.hooks ctx flow scope source (opened v s) = Registry.hooks.arriveThrow ctx header payload (.signal record) (begunTask v flow e scope) (arrived v flow e scope type_ s) := by
  have open_ := opened_open unseeded site
  have standing : (opened v s).stands scope = true := by
    unfold State.stands State.scopeOf?
    obtain ⟨entry, found⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp open_.stands)
    rw [found]
    simp [Option.filter, (opened_formed unseeded site).distinct.scopesKeyed _ _ found]
  have unlistened := K5bSilent.silent wired.stage.admitted
  have role : roleOf ctx.program { element := e, scope, incoming := some flow } = .element := by unfold roleOf; simp [plain.declared, Element.envelope?, Continuation.body?]
  have deferred_ := fun a b => Laws.Step.deferred_unmarked (K5bThrown.unmarked wired) a b
  have made_ : (opened v s).beginOccurrence { element := e, scope, incoming := some flow } .element type_ = (arrived v flow e scope type_ s, begunTask v flow e scope) :=
    Prod.ext rfl (openedTask_eq v flow e scope type_ s)
  unfold arrive takeFlow
  simp only [target, requireScope, standing, ite_true, unlistened.take, bind, Except.bind, pure, Except.pure, unmarked]
  simp only [reduceCtorEq, beq_iff_eq, ite_false, Bool.not_true, Bool.false_eq_true, ite_true, show ((Heard.silent == Heard.raised) = false) from rfl, show ((Heard.silent == Heard.silent) = true) from rfl]
  show begin Registry.hooks ctx { element := e, scope, incoming := some flow } (opened v s) = _
  unfold begin
  simp only [typed, requireScope, standing, ite_true, role, made_, deferred_, bind, Except.bind]
  exact throw_dispatches wired plain rfl

/-- The batch a heard throw leaves behind its receivers: one firing for each and its own completion last. -/
def shots (receivers : List OpenItem) (firing : SignalFiring) (leave : Signal) : List Signal := receivers.map (fun item : OpenItem => .fire item.id (.signal firing)) ++ [leave]

theorem broadcast_shape (receivers : List OpenItem) (firing : SignalFiring) (intent : BroadcastIntent) (leave : Signal) (u : State) :
    broadcast receivers firing intent leave u = { u with batchSignals := u.batchSignals ++ shots receivers firing leave, batchIntents := u.batchIntents ++ [intent] } := by
  unfold broadcast shots
  rw [queue_made, signal_eq]
  simp only [List.append_assoc]

theorem picks_receives {o : Occurrence} {u : State} {g : State → State} (picked : picks ctx header payload record o u = .ok g) : ∃ receivers firing intent, Receives ctx header payload record o u receivers firing ∧ g = broadcast receivers firing intent (leaving payload o) := by
  unfold picks broadcasting at picked
  simp only [bind, Except.bind] at picked
  split at picked
  · cases picked
  split at picked
  · cases picked
  split at picked
  · cases picked
  rename_i address addressed
  cases picked
  exact ⟨_, _, _, ⟨address, _, addressed, rfl, rfl⟩, rfl⟩

/-- A list that queues as much as one with a receiver has one. -/
theorem broadcast_filled {receivers : List OpenItem} {item : OpenItem} {rest : List OpenItem} {firing firing' : SignalFiring} {intent intent' : BroadcastIntent} {leave : Signal}
    (same : broadcast receivers firing intent leave = broadcast (item :: rest) firing' intent' leave) : ∃ one more, receivers = one :: more := by
  cases receivers with
  | cons one more => exact ⟨one, more, rfl⟩
  | nil =>
    have := congrArg (fun g : State → State => (g (State.initial "" [] none)).batchSignals.length) same
    simp [broadcast_shape, shots] at this

/-- Its signals each run under a key of the throw's own. -/
theorem shots_ungrouped (wired : Wired ctx) {o : Occurrence} {receivers : List OpenItem} {firing : SignalFiring} :
    K5bSignalled.Ungrouped ctx (fun u => u.slots.multiInstanceMap[o.id]? = none) (shots receivers firing (leaving payload o)) where
  keys u none_ signal inside := by
    rcases List.mem_append.mp inside with inside | inside
    · obtain ⟨item, _, rfl⟩ := List.mem_map.mp inside
      unfold groupKey? finishKey? finishOf? readyKey?
      simp only [wired.stage.invariant, signalWork]
      rfl
    · rw [List.mem_singleton.mp inside]
      unfold groupKey? finishKey? finishOf? readyKey? leaving
      simp only [wired.stage.invariant, signalWork, none_, Option.map_none]
      rfl
  ordered u := by
    unfold shots
    induction receivers with
    | nil => rfl
    | cons item rest ih => exact ih

/-- What stands as the hook runs. -/
theorem arrived_shape (unseeded : v ≠ .ofRoot .seed) (start : ArriveStart ctx v flow scope source s) :
    let t := arrived v flow e scope type_ s
    t.scopeMap = s.scopeMap ∧ t.slots = s.slots ∧ t.openItems = s.openItems ∧ t.variables = s.variables ∧ t.queuedTokens = s.queuedTokens.erase v ∧ t.queuedSignals = s.queuedSignals ∧ t.interrupted = s.interrupted ∧
      t.occurrenceMap = s.occurrenceMap.insert (begunTask v flow e scope).id (begunTask v flow e scope) ∧ t.owners = s.owners ∧
      t.issuing = v ∧ t.batchSignals = [] ∧ t.batchTokens = [] ∧ t.batchIntents = [] ∧ t.writes = [] ∧ Compact t ∧ t.status = s.status ∧ t.transients = s.transients ∧ ∀ w : UnitKey, t.transitions[w]? = s.transitions[w]? := by
  intro t
  have run := start.site.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  obtain ⟨scopes, variables, _, owners, items, _, signals, intents, writes, _, issuing, slots, _⟩ := openedTask_kept (u := v) (f := flow) (d := e) (σ := scope) (type_ := type_) s
  obtain ⟨records, tokens, batch, _⟩ := K5bArrived.opened_shape (flow := flow) (type_ := type_) (start.absent (task := e) unseeded)
  refine ⟨scopes, slots, items, variables, tokens, ?_, ?_, records, owners, issuing, signals.trans run.2.2.2.1, batch.trans run.2.2.1, intents.trans run.2.2.2.2.1, writes.trans run.2.2.2.2.2.1, openedTask_compact start.site.rest.compact v flow e scope type_, ?_, ?_, fun w => ?_⟩
  all_goals simp [t, arrived, openedTask, beginOccurrence_eq, takeToken_eq]

/-- **What stands once a heard throw ran**, against the state the unit started from. -/
structure Threw (v : UnitKey) (o : Occurrence) (leave : Signal) (receivers : List OpenItem) (firing : SignalFiring) (s t : State) : Prop where
  scopes : t.scopeMap = s.scopeMap
  slots : t.slots = s.slots
  items : t.openItems = s.openItems
  variables : t.variables = s.variables
  tokens : t.queuedTokens = s.queuedTokens.erase v
  queue : t.queuedSignals = s.queuedSignals
  marks : t.interrupted = s.interrupted
  records : t.occurrenceMap = s.occurrenceMap.insert o.id o
  issuing : t.issuing = v
  batch : t.batchSignals = shots receivers firing leave
  bare : t.batchTokens = []
  writes : t.writes = []
  compact : Compact t
  status : t.status = s.status
  transients : t.transients = s.transients
  ran : ∀ w : UnitKey, t.transitions[w]? = s.transitions[w]?

theorem threw_of {w : State} {o : Occurrence} {leave : Signal} {receivers : List OpenItem} {firing : SignalFiring} {intent : BroadcastIntent}
    (shape : w.scopeMap = s.scopeMap ∧ w.slots = s.slots ∧ w.openItems = s.openItems ∧ w.variables = s.variables ∧ w.queuedTokens = s.queuedTokens.erase v ∧ w.queuedSignals = s.queuedSignals ∧ w.interrupted = s.interrupted ∧
      w.occurrenceMap = s.occurrenceMap.insert o.id o ∧ w.owners = s.owners ∧
      w.issuing = v ∧ w.batchSignals = [] ∧ w.batchTokens = [] ∧ w.batchIntents = [] ∧ w.writes = [] ∧ Compact w ∧ w.status = s.status ∧ w.transients = s.transients ∧ ∀ k : UnitKey, w.transitions[k]? = s.transitions[k]?) :
    Threw v o leave receivers firing s (broadcast receivers firing intent leave w) := by
  obtain ⟨a, b, c, d, f, g, h, i, -, j, k, l, -, m, n, p, q, r⟩ := shape
  rw [broadcast_shape]
  exact ⟨a, b, c, d, f, g, h, i, j, by show w.batchSignals ++ _ = _; rw [k, List.nil_append], l, m, ⟨n.busyCount, n.calledIn, n.offerRounds, n.tokensIn, n.reachIn, n.registry⟩, p, q, r⟩

/-- **What a heard throw does**: it queues its shots and hands the population its broadcast. -/
theorem heard_throws (wired : Wired ctx) (unseeded : v ≠ .ofRoot .seed) (start : CastStart ctx v flow scope source e header payload record type_ s)
    (ran : Registry.hooks.arriveThrow ctx header payload (.signal record) (begunTask v flow e scope) (arrived v flow e scope type_ s) = .ok t) :
    ∃ item rest firing, Receives ctx header payload record (begunTask v flow e scope) (arrived v flow e scope type_ s) (item :: rest) firing ∧
      Threw v (begunTask v flow e scope) (leaving payload (begunTask v flow e scope)) (item :: rest) firing s t := by
  rw [Laws.Registry.hooks_arriveThrow] at ran
  have ran : throwSignal ctx payload record (K5bThrown.source header (begunTask v flow e scope)) (begunTask v flow e scope) (arrived v flow e scope type_ s) = .ok t := ran
  rw [throwSignal_picks wired] at ran
  cases picked : broadcasting ctx payload record (K5bThrown.source header (begunTask v flow e scope)) (begunTask v flow e scope) (arrived v flow e scope type_ s) with
  | error => rw [picked] at ran; cases ran
  | ok g =>
    rw [picked] at ran
    obtain ⟨_, _, _, _, filled⟩ := start.heard g picked
    obtain ⟨receivers, firing, intent, receives, rfl⟩ := picks_receives picked
    obtain ⟨item, rest, rfl⟩ := broadcast_filled filled
    cases ran
    exact ⟨item, rest, firing, receives, threw_of (arrived_shape unseeded start.toArriveStart)⟩

theorem absorb_many {a b : Signal} {l : List Signal} (batch : t.batchSignals = a :: b :: l) : absorb Registry.hooks ctx 0 t = .ok t := by
  unfold absorb; rw [batch]; rfl

theorem shots_many (item : OpenItem) (rest : List OpenItem) (firing : SignalFiring) (leave : Signal) : ∃ a b l, shots (item :: rest) firing leave = a :: b :: l := by
  cases rest with
  | nil => exact ⟨_, _, _, rfl⟩
  | cons => exact ⟨_, _, _, rfl⟩

theorem Threw.concludes (wired : Wired ctx) {o : Occurrence} {item : OpenItem} {rest : List OpenItem} {firing : SignalFiring} (threw : Threw v o (leaving payload o) (item :: rest) firing s t) (unlooped : s.slots.multiInstanceMap[o.id]? = none) :
    absorb Registry.hooks ctx 0 t = .ok t ∧ (conclude Registry.hooks ctx v (.arrive flow) (some e) scope t).map (fun u => { u with reporting := [] }) = .ok (firesEnded v flow scope e t) := by
  obtain ⟨a, b, l, many⟩ := shots_many item rest firing (leaving payload o)
  exact ⟨absorb_many (threw.batch.trans many), fires_conclude (v := v) (flow := flow) (task := e) (scope := scope) (K5bSilent.silent wired.stage.admitted) (Asks := fun u => u.slots.multiInstanceMap[o.id]? = none)
    (fun _ _ _ _ _ held => by rw [journalDraft_eq]; exact held) (shots_ungrouped wired) threw.batch threw.writes (by rw [threw.slots]; exact unlooped)⟩

theorem start_unlooped (unseeded : v ≠ .ofRoot .seed) (start : ArriveStart ctx v flow scope source s) : s.slots.multiInstanceMap[(begunTask v flow e scope).id]? = none := by
  have run := start.site.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  exact unissued_body start.site.rest.formed run.1 start.site.unrun unseeded scope e 0

/-- **The unit is its stages**: the begin, the throw, the end with its shots queued. -/
theorem cast_stages (wired : Wired ctx) (plain : PlainThrow ctx e header payload record) (typed : ctx.program.sourceType? e = some type_) (target : ctx.program.target? flow = some e)
    (unmarked : (ctx.program.element? e).any (·.jobBefore) = false) (unseeded : v ≠ .ofRoot .seed) (s : State) (start : CastStart ctx v flow scope source e header payload record type_ s) :
    ∃ h : Failure → Failure, lift (tokenUnit Registry.hooks ctx v (.flow flow scope source)) s =
      (andThen (fun s => .ok (arrived v flow e scope type_ s, ())) (fun _ => andThen (lift (Registry.hooks.arriveThrow ctx header payload (.signal record) (begunTask v flow e scope))) fun _ t => .ok (firesEnded v flow scope e t, ())) s).mapError h := by
  have site := start.site
  have unlistened := K5bSilent.silent wired.stage.admitted
  have run := site.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  have unrun : (s.takeToken v).transitions.contains v = false := by simpa [takeToken_eq] using site.unrun
  have before : (s.takeToken v).batchSignals.length = 0 := by simp [takeToken_eq, run.2.2.2.1]
  have body := cast_begins wired plain typed target unmarked unseeded site
  refine ⟨locate (some e <|> v.parent?.bind fun (parent, _) => (s.takeToken v).transitions[parent]?.bind (·.element)), ?_⟩
  unfold tokenUnit moveToken microStep
  simp only [target, unrun, beq_eq_false_iff_ne.mpr unseeded, Bool.or_false, Bool.false_eq_true, ite_false, Laws.Step.deferred_unmarked (K5bThrown.unmarked wired), before]
  unfold lift
  dsimp only
  rw [if_neg (by rw [unrun]; exact Bool.false_ne_true)]
  change Except.map _ (Except.map _ (Except.mapError _ ((arrive Registry.hooks ctx flow scope source (opened v s)).bind _))) = _
  rw [body, List.length_eq_zero_iff.mp before]
  cases ran : Registry.hooks.arriveThrow ctx header payload (.signal record) (begunTask v flow e scope) (arrived v flow e scope type_ s) with
  | error e => simp [andThen, ran, Except.bind, Except.map, Except.mapError]
  | ok t =>
    obtain ⟨item, rest, firing, -, threw⟩ := heard_throws wired unseeded start ran
    obtain ⟨absorbed, concluded⟩ := threw.concludes (flow := flow) (e := e) (scope := scope) wired (start_unlooped unseeded start.toArriveStart)
    cases ends : conclude Registry.hooks ctx v (.arrive flow) (some e) scope t with
    | error _ => rw [ends] at concluded; cases concluded
    | ok w =>
      rw [ends] at concluded
      simp only [Except.map, Except.ok.injEq] at concluded
      simp [andThen, ran, bind, Except.bind, Except.map, Except.mapError, absorbed, ends, concluded]

/-! ## What it touches -/

/-- What the throw's begin does, read at the state its hook runs in. -/
abbrev castEffect (ctx : Ctx) (v : UnitKey) (flow : FlowId) (e : ElementId) (scope : ScopeOccurrenceId) (type_ : String) (header : Header) (payload : EventPayload) (record : SignalThrow) (s : State) : Effect :=
  throwingEffect ctx (.event header payload) (.signal record) (begunTask v flow e scope) (·.element) (arrived v flow e scope type_ s)

theorem cast_mute : Mute (castEffect ctx v flow e scope type_ header payload record s) := ⟨fun _ no => no, fun _ no => no⟩
theorem cast_plain : K5bPlain.Plain v s (castEffect ctx v flow e scope type_ header payload record s) := ⟨fun _ no => no.elim, fun _ no => no.elim, fun _ no => (nomatch no.1), fun _ used => used.1⟩

theorem arrived_formed (unseeded : v ≠ .ofRoot .seed) (start : ArriveStart ctx v flow scope source s) : WellFormed ctx.program (arrived v flow e scope type_ s) := K5bInner.opened_sound unseeded start

theorem arrived_throwing (unseeded : v ≠ .ofRoot .seed) (start : ArriveStart ctx v flow scope source s) :
    Throwing ctx v (.signal record) (begunTask v flow e scope) (arrived v flow e scope type_ s) (arrived v flow e scope type_ s) := by
  have behaving := K5bArrived.Arrives.behaving (task := e) (type_ := type_) unseeded ⟨s, start, rfl⟩
  exact ⟨behaving.begun, behaving.framing, behaving.unwaiting, fun no => nomatch no⟩

theorem arrived_grown (unseeded : v ≠ .ofRoot .seed) (start : ArriveStart ctx v flow scope source s) : Grown s (begunTask v flow e scope) (arrived v flow e scope type_ s) := by
  obtain ⟨scopes, -, items, -, -, -, -, records, -⟩ := arrived_shape (e := e) (type_ := type_) unseeded start
  refine ⟨fun id o found => ?_, fun x entry found => .inr (scopes ▸ found), fun key i found => items ▸ found⟩
  rw [records, Std.ExtTreeMap.getElem?_insert] at found
  split at found
  · rename_i same; exact .inl (Std.LawfulEqCmp.eq_of_compare same).symm
  · exact .inr found

/-- What the hook runs in, for any start. -/
def Arrives (ctx : Ctx) (v : UnitKey) (flow : FlowId) (scope : ScopeOccurrenceId) (source : Option FlowSource) (e : ElementId) (header : Header) (payload : EventPayload) (record : SignalThrow) (type_ : String) (t : State) : Prop :=
  ∃ s, CastStart ctx v flow scope source e header payload record type_ s ∧ t = arrived v flow e scope type_ s

/-- What the unit touches: what its effect tells at the state it starts in. -/
abbrev castCells (ctx : Ctx) (v : UnitKey) (flow : FlowId) (e : ElementId) (scope : ScopeOccurrenceId) (type_ : String) (header : Header) (payload : EventPayload) (record : SignalThrow) (s : State) : Foot :=
  whole (conditionReads ctx) ctx.program v s (castEffect ctx v flow e scope type_ header payload record s)

/-- **The whole unit of a heard Signal throw runs within what its effect tells**, in success and in failure. -/
theorem cast_held (wired : Wired ctx) (plain : PlainThrow ctx e header payload record) (typed : ctx.program.sourceType? e = some type_) (target : ctx.program.target? flow = some e)
    (unmarked : (ctx.program.element? e).any (·.jobBefore) = false) (unseeded : v ≠ .ofRoot .seed) (start : CastStart ctx v flow scope source e header payload record type_ s)
    (interior : ∀ entry, s.scopeMap[scope]? = some entry → Interior ctx.program entry) :
    Runs (CastStart ctx v flow scope source e header payload record type_) (lift (tokenUnit Registry.hooks ctx v (.flow flow scope source))) (castCells ctx v flow e scope type_ header payload record s) s := by
  have at_ := start.toArriveStart
  have run := at_.site.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  have untabled := at_.untabled unseeded
  have starts : Starts ctx.program v s (castEffect ctx v flow e scope type_ header payload record s) := ⟨cast_plain, at_.site.rest.formed, untabled, run.1, at_.runless, K5bRaised.unheld_none at_.site.rest.formed at_.runless⟩
  have stands : scope ∈ s.scopeMap := queued_stands at_.site.rest.formed at_.site.queued
  have own : Of v (begunTask v flow e scope).id.ordinal := ⟨0, rfl⟩
  have first : Runs (CastStart ctx v flow scope source e header payload record type_) (fun s => .ok (arrived v flow e scope type_ s, ())) (castCells ctx v flow e scope type_ header payload record s) s :=
    fits ((Runs.mk (openedTask_local (at_.absent unseeded)) (fun _ _ _ e ran => by cases ran) : Runs _ (fun s => .ok (openedTask v flow e scope type_ s)) _ s).map (fun _ => ()) fun _ => rfl)
      ⟨fun _ own => .own own, fun c read => by cases read with | own own => exact .own own | placed placed => exact .placed (place := ⟨scope, e⟩) (.inl rfl) stands placed⟩
  have shape := arrived_shape (e := e) (type_ := type_) unseeded at_
  have between : Between (conditionReads ctx) ctx.program v s (castEffect ctx v flow e scope type_ header payload record s) (arrived v flow e scope type_ s) :=
    ⟨arrived_formed unseeded at_, shape.2.2.2.2.2.2.2.2.2.1, first.changed start rfl, (arrived_grown unseeded at_).seated cast_mute at_.site.rest.formed untabled ⟨⟨scope, e⟩, .inl rfl, stands, rfl⟩⟩
  have hook := arriveThrow_held wired (header := header) (payload := payload) (thrown := .signal record) (occurrence := begunTask v flow e scope) (owner := .event header payload) (element := (·.element)) (s := arrived v flow e scope type_ s)
    plain.declared rfl (by unfold EventPayload.throw?; rw [plain.throws]) own (arrived_formed unseeded at_) (by rw [shape.1]; exact stands) (arrived_throwing unseeded at_) (fun entry found => interior entry (shape.1 ▸ found))
  have throwing : ∀ u, Arrives ctx v flow scope source e header payload record type_ u → Throwing ctx v (.signal record) (begunTask v flow e scope) (arrived v flow e scope type_ s) u := fun u ⟨s', start', same⟩ => by
    subst same
    have := arrived_throwing (e := e) (record := record) (type_ := type_) unseeded start'.toArriveStart
    exact ⟨this.begun, this.framing, this.unwaiting, fun no => nomatch no⟩
  have arrives : Arrives ctx v flow scope source e header payload record type_ (arrived v flow e scope type_ s) := ⟨s, start, rfl⟩
  obtain ⟨second, -⟩ := between.hook starts arrives (hook.1.on arrives throwing fun _ _ => rfl) (hook.2 _ ⟨fun _ => id, fun _ => id, fun _ => id, fun _ => id, fun _ => id⟩)
  refine Runs.relabel ?_ start fun s' start' => cast_stages wired plain typed target unmarked unseeded s' start'
  refine Runs.next (Then := Arrives ctx v flow scope source e header payload record type_) whole_covers first start (fun t _ ran => ?_) fun u t _ held _ ran => by cases ran; exact ⟨u, held, rfl⟩
  cases ran
  refine Runs.next (Then := fun u => u.issuing = v) whole_covers second arrives (fun t _ ran => ?_) fun u t _ held _ ran => ?_
  · obtain ⟨_, _, _, _, threw⟩ := heard_throws wired unseeded start (lift_ok.mp ran)
    exact (queued_end threw.issuing).widen (fun _ own => .inl (.own own)) (fun _ own => .own own) whole_covers
  · obtain ⟨s', start', rfl⟩ := held
    obtain ⟨_, _, _, _, threw⟩ := heard_throws wired unseeded start' (lift_ok.mp ran)
    exact threw.issuing

/-- **What the unit leaves**: its record new, its token gone, its shots queued under its own key in their order. -/
theorem cast_leaves (wired : Wired ctx) (plain : PlainThrow ctx e header payload record) (typed : ctx.program.sourceType? e = some type_) (target : ctx.program.target? flow = some e)
    (unmarked : (ctx.program.element? e).any (·.jobBefore) = false) (unseeded : v ≠ .ofRoot .seed) (start : CastStart ctx v flow scope source e header payload record type_ s)
    (ran : tokenUnit Registry.hooks ctx v (.flow flow scope source) s = .ok t) :
    ∃ item rest firing w, Receives ctx header payload record (begunTask v flow e scope) (arrived v flow e scope type_ s) (item :: rest) firing ∧
      Threw v (begunTask v flow e scope) (leaving payload (begunTask v flow e scope)) (item :: rest) firing s w ∧ t = firesEnded v flow scope e w := by
  obtain ⟨_, same⟩ := cast_stages wired plain typed target unmarked unseeded s start
  have whole_ : lift (tokenUnit Registry.hooks ctx v (.flow flow scope source)) s = .ok (t, ()) := lift_ok.mpr ran
  rw [same] at whole_
  cases threw : Registry.hooks.arriveThrow ctx header payload (.signal record) (begunTask v flow e scope) (arrived v flow e scope type_ s) with
  | error => simp [andThen, lift, threw, Except.map, Except.mapError] at whole_
  | ok w =>
    simp only [andThen, lift, threw, Except.map, Except.mapError, Except.ok.injEq, Prod.mk.injEq, and_true] at whole_
    obtain ⟨item, rest, firing, picked, left⟩ := heard_throws wired unseeded start threw
    exact ⟨item, rest, firing, w, picked, left, whole_.symm⟩

end K5bCasting
