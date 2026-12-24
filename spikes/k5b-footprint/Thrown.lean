module

public import Raised
import all Kernel.State
import all Kernel.State.Items
import all Kernel.State.Wait
import all Kernel.Hooks
import all Kernel.Registry
import all Kernel.IL.Types.Options
import all Kernel.IL.Types
import all Kernel.IL.Reads
import all Kernel.IL.Footprint
import all Kernel.Laws.IL.Reads
import all Kernel.Laws.Flow.Walk
import all Kernel.Feature.Subscriptions
import all Kernel.Feature.Subscriptions.Conditions
import all Kernel.Feature.Propagation
import all Kernel.Feature.Propagation.Throws

/-! Scratch (K5b Q3, second half): `arriveThrow`, what a throw Event does as it begins.

A Terminate End clears its scope occurrence and a bound Message throw opens an effect; every other throw queues alone, and a Signal throw
picks the receivers it queues for by reading around each item that waits for its address. -/

@[expose] public section

namespace K5bThrown

open Kernel Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bOffered K5bWaking K5bQueues K5bLeaves K5bHosted K5bJobs K5bBegins K5bEnters K5bInterrupts K5bRaised
open Kernel.Laws.State hiding ordered HangsOn
open Kernel.Laws.IL (SameAt)
open Kernel.Feature.Propagation
open K5bAccuracy (Wired)
open Kernel.Laws.Flow (WorkUnit Walked Visit Acts Region Thrown SignalCaught Anchors)
open K5bStarted (Inside)
open Kernel.Feature.Subscriptions (conditionOf?)

local instance : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s : State} {v : UnitKey}

/-! ## The throws that queue -/

/-- Where a throw raises from. -/
def source (header : Header) (occurrence : Occurrence) : Origin :=
  { element := header.id, scope := occurrence.scope, activation := occurrence.activation, thrower := some occurrence.id }

def leaving (payload : EventPayload) (occurrence : Occurrence) : Signal := .complete occurrence.id (throwLeave payload) (.values []) .outward

/-- What a Signal throw queues and hands the population. -/
def broadcast (receivers : List OpenItem) (firing : SignalFiring) (intent : BroadcastIntent) (leave : Signal) (u : State) : State :=
  { queue (receivers.map fun item : OpenItem => .fire item.id (.signal firing)) u with batchIntents := u.batchIntents ++ [intent] }.signal leave

/-- What a Signal throw picks. -/
def broadcasting (ctx : Ctx) (payload : EventPayload) (record : SignalThrow) (origin : Origin) (occurrence : Occurrence) (s : State) : Except Failure (State → State) := do
  let context := s.evalContext ctx.program (s.ownScope occurrence.id occurrence.scope)
  let businessKey ← ctx.evaluateBusinessKey context "signal-business-key-type" record.businessKey
  let variables ← signalPayload ctx context context.variables record
  let address ← thrownAddress ctx context record
  .ok (broadcast (ownReceivers ctx s address) (thrownFiring address variables record.asynchronous)
    { address, variables, businessKey, origin := throwerRef s origin, issuer := if record.asynchronous then none else ctx.issuer } (leaving payload occurrence))

/-- What a throw that queues alone picks, where it evaluates nothing. -/
def posting (header : Header) (payload : EventPayload) (thrown : Throw) (occurrence : Occurrence) : Except Failure (List Signal) :=
  match thrown with
  | .none => .ok [leaving payload occurrence]
  | .error record => match record.code with
    | none => .error (.unsupported "throw-error-without-code")
    | some code => .ok [leaving payload occurrence, .raise (.error code (record.message.bind ValueSource.literal?)) (source header occurrence)]
  | .escalation record => match record.code with
    | none => .error (.unsupported "throw-escalation-without-code")
    | some code => .ok [.raise (.escalation code) (source header occurrence)]
  | .cancel => .ok [leaving payload occurrence, .raise .cancel (source header occurrence)]
  | .message _ => .ok [leaving payload occurrence]
  | _ => .error (.semanticFailure .invariant "throw-unlisted")

theorem unmarked (wired : Wired ctx) : Laws.State.Unmarked ctx.program :=
  Laws.AdmissionRegistry.unmarked_of_admit wired.stage.admitted wired.stage.invariant Laws.Step.marks_of_event

theorem issuer_recorded (wired : Wired ctx) (behind : Bool) (u : State) : ctx.recordedIssuer u behind = .ok (if behind then none else ctx.issuer) := by
  unfold Ctx.recordedIssuer
  rw [Laws.State.crossed_unmarked (unmarked wired)]
  cases ctx.issuer <;> cases behind <;> rfl

theorem fold_queue (items : List OpenItem) (made : OpenItem → Signal) (u : State) :
    items.foldl (fun state item => state.signal (made item)) u = queue (items.map made) u := by
  unfold queue; rw [List.foldl_map]

theorem queue_made (signals : List Signal) (u : State) : queue signals u = { u with batchSignals := u.batchSignals ++ signals } := by
  induction signals generalizing u with
  | nil => simp [queue]
  | cons signal rest ih =>
    show queue rest (u.signal signal) = _
    rw [ih, signal_eq]
    simp only [List.append_assoc, List.singleton_append]

theorem batched_broadcast (receivers : List OpenItem) (firing : SignalFiring) (intent : BroadcastIntent) (leave : Signal) : Batched (broadcast receivers firing intent leave) := by
  refine ⟨fun c other s => ?_, fun s s' run => ?_⟩
  · have one := queue_agree other (receivers.map fun item : OpenItem => .fire item.id (.signal firing)) s
    refine Cell.Agree.trans one ?_
    unfold broadcast
    refine Cell.Agree.trans (t := { queue (receivers.map fun item : OpenItem => .fire item.id (.signal firing)) s with batchIntents := s.batchIntents ++ [intent] }) ?_ (signal_agree c _ leave other)
    cases c <;> first | exact (other rfl).elim | rfl
  · have one := queue_running (receivers.map fun item : OpenItem => .fire item.id (.signal firing)) run
    unfold broadcast
    refine signal_running ?_
    simp only [Cell.Agree, runningOf, Prod.mk.injEq] at one run ⊢
    exact ⟨one.1, one.2.1, one.2.2.1, one.2.2.2.1, by rw [run.2.2.2.2.1], one.2.2.2.2.2.1, one.2.2.2.2.2.2⟩

/-! ## What it touches -/

/-- What a Signal throw reads: the names its begin reads around where it runs, and around each item that waits for its address. -/
inductive BroadcastReads (ctx : Ctx) (v : UnitKey) (owner : Element) (record : SignalThrow) (occurrence : Occurrence) (s : State) : Cell → Prop where
  | picked {c} : PickReads v (fun _ => False) occurrence.scope (Laws.IL.Holds (beginReads ctx.program owner)) c → BroadcastReads ctx v owner record occurrence s c
  | receivers {address c} : thrownAddress ctx (s.evalContext ctx.program (s.ownScope occurrence.id occurrence.scope)) record = .ok address →
      ReceiverReads address s c → BroadcastReads ctx v owner record occurrence s c
  | instanceId : BroadcastReads ctx v owner record occurrence s .instanceId

/-- The effect a bound Message throw opens. -/
def thrownEffect (ctx : Ctx) (binding : EffectBinding) : OpenKind := .effect { protocol := binding.protocol, operation := binding.operation, issuer := ctx.issuer }

def throwCells (ctx : Ctx) (v : UnitKey) (owner : Element) (thrown : Throw) (occurrence : Occurrence) (s : State) : Kernel.Proofs.Concurrency.Equal.Footprint :=
  match thrown with
  | .terminate => ⟨ClearReads occurrence.scope s, Clears occurrence.scope s⟩
  | .signal record => ⟨BroadcastReads ctx v owner record occurrence s, (· = .running)⟩
  | .message record => match record.binding with
    | none => ⟨(· = .running), (· = .running)⟩
    | some binding => ⟨ReaderReads v occurrence.scope {} s, ItemWrites v occurrence (· = thrownEffect ctx binding)⟩
  | _ => ⟨(· = .running), (· = .running)⟩

/-- What a state a throw begins in holds: its occurrence stands, waits for nothing and owns no frame but its own entry's; and where it
terminates, what stands inside its scope occurrence is what stood there. -/
structure Throwing (ctx : Ctx) (v : UnitKey) (thrown : Throw) (occurrence : Occurrence) (s u : State) : Prop where
  begun : Begun occurrence v u
  framing : Framing occurrence v u
  unwaiting : ∀ index, u.openItems[(⟨occurrence.id, .wait, .fresh v index⟩ : ItemKey)]? = none
  clearing : thrown = .terminate → Interruptible ctx occurrence.scope s u

theorem broadcasting_seen (wired : Wired ctx) {payload : EventPayload} {record : SignalThrow} {origin : Origin} {occurrence : Occurrence} {owner : Element} {thrown : Throw}
    (own : Of v occurrence.id.ordinal) (lies : origin.scope = occurrence.scope)
    (reads : throwReads owner = (valuesRead record.name.toList).union ((copyReads record.payload).union ((record.businessKey.map expressionReads).getD {})))
    (at_ : Throwing ctx v thrown occurrence s s) {s' : State} (agree : ∀ c, BroadcastReads ctx v owner record occurrence s c → c.Agree s s') :
    broadcasting ctx payload record origin occurrence s' = broadcasting ctx payload record origin occurrence s := by
  have picked := fun c (read : PickReads v (fun _ => False) occurrence.scope (Laws.IL.Holds (beginReads ctx.program owner)) c) => agree c (.picked read)
  obtain ⟨same, inner⟩ := ownScope_framed (picked _ (.own (.owners own))) at_.framing fun c owned => picked c (.own owned)
  have held : ∀ name, Laws.IL.Holds (throwReads owner) name → Laws.IL.Holds (beginReads ctx.program owner) name := fun name held => by
    unfold beginReads
    exact Laws.IL.NameSet.union_holds (.inr (Laws.IL.NameSet.union_holds (.inr (Laws.IL.NameSet.union_holds (.inl held)))))
  obtain ⟨variables, inside, alike⟩ := evalContext_sameAt (program := ctx.program) (eval_reads inner held picked)
  rw [reads] at alike
  have named : SameAt (valuesRead record.name.toList) _ variables := alike.left
  have copied : SameAt (copyReads record.payload) _ variables := alike.right.left
  have keyed : ∀ expression, record.businessKey = some expression → SameAt (expressionReads expression) (s.evalContext ctx.program (s.ownScope occurrence.id occurrence.scope)).variables variables :=
    fun expression key => by have last := alike.right.right; rw [key] at last; exact last
  have thrower : throwerRef s' origin = throwerRef s origin := by
    unfold throwerRef
    rw [instanceOf_seen (fun c seen => by cases seen with | scope above => exact picked _ (.scope (lies ▸ above))) (agree _ .instanceId)]
  unfold broadcasting
  dsimp only
  rw [same, inside, thrower]
  dsimp only
  rw [Laws.Hooks.evaluateBusinessKey_reads wired.declared keyed, Laws.Propagation.signalPayload_reads wired.declared copied, Laws.Propagation.thrownAddress_reads wired.declared named]
  cases ctx.evaluateBusinessKey (s.evalContext ctx.program (s.ownScope occurrence.id occurrence.scope)) "signal-business-key-type" record.businessKey with
  | error => rfl
  | ok => 
    cases signalPayload ctx (s.evalContext ctx.program (s.ownScope occurrence.id occurrence.scope)) (s.evalContext ctx.program (s.ownScope occurrence.id occurrence.scope)).variables record with
    | error => rfl
    | ok =>
      cases addressed : thrownAddress ctx (s.evalContext ctx.program (s.ownScope occurrence.id occurrence.scope)) record with
      | error => rfl
      | ok address =>
        have receivers := ownReceivers_congr wired.stage.invariant fun c read => agree c (.receivers addressed read)
        simp only [bind, Except.bind, receivers]

theorem throwSignal_picks (wired : Wired ctx) (payload : EventPayload) (record : SignalThrow) (origin : Origin) (occurrence : Occurrence) (u : State) :
    throwSignal ctx payload record origin occurrence u = (broadcasting ctx payload record origin occurrence u).bind fun g => .ok (g u) := by
  unfold throwSignal broadcasting
  have recorded : ctx.recordedIssuer u record.asynchronous = .ok (if record.asynchronous then none else ctx.issuer) := issuer_recorded wired _ u
  rw [Laws.State.crossed_unmarked (unmarked wired), recorded]
  simp only [bind, Except.bind]
  cases ctx.evaluateBusinessKey (u.evalContext ctx.program (u.ownScope occurrence.id occurrence.scope)) "signal-business-key-type" record.businessKey with
  | error => rfl
  | ok =>
    dsimp only
    have visible : (u.evalContext ctx.program (u.ownScope occurrence.id occurrence.scope)).variables = u.visible ctx.program (u.ownScope occurrence.id occurrence.scope) := rfl
    rw [visible]
    cases signalPayload ctx (u.evalContext ctx.program (u.ownScope occurrence.id occurrence.scope)) (u.visible ctx.program (u.ownScope occurrence.id occurrence.scope)) record with
    | error => rfl
    | ok =>
      dsimp only
      cases thrownAddress ctx (u.evalContext ctx.program (u.ownScope occurrence.id occurrence.scope)) record with
      | error => rfl
      | ok address =>
        simp only [Bool.false_eq_true, ↓reduceIte, fold_queue]
        unfold broadcast
        simp only [queue_made]
        rfl

theorem broadcasting_batched {payload : EventPayload} {record : SignalThrow} {origin : Origin} {occurrence : Occurrence} {g : State → State}
    (picked : broadcasting ctx payload record origin occurrence s = .ok g) : Batched g := by
  unfold broadcasting at picked
  simp only [bind, Except.bind] at picked
  repeat' split at picked
  all_goals cases picked
  all_goals exact batched_broadcast ..

/-! ## The hook -/

theorem batched_run {Holds : State → Prop} {g : State → State} (batched : Batched g) : Runs Holds (lift fun u => .ok (g u)) ⟨(· = .running), (· = .running)⟩ s :=
  batched_runs (fun _ written _ => written) rfl rfl batched ()

/-- What a throw that queues alone does. -/
theorem posting_runs {Holds : State → Prop} {f : State → Outcome} {picked : Except Failure (List Signal)} (same : ∀ u, f u = picked.bind fun signals => .ok (queue signals u)) :
    Runs Holds (lift f) ⟨(· = .running), (· = .running)⟩ s := by
  cases picked with
  | error e =>
    have failed : ∀ u, lift f u = .error e := fun u => by unfold lift; rw [same]; rfl
    refine ⟨fun _ _ _ _ _ ran => ?_, fun u _ _ _ _ => ⟨e, failed u⟩⟩
    rw [failed] at ran; cases ran
  | ok signals =>
    have one := batched_run (Holds := Holds) (s := s) (batched_queue signals)
    have equal : lift f = lift fun u => .ok (queue signals u) := by funext u; unfold lift; rw [same]; rfl
    rw [equal]; exact one

theorem arriveThrow_runs (wired : Wired ctx) {header : Header} {payload : EventPayload} {thrown : Throw} {occurrence : Occurrence} {owner : Element}
    (typed : owner.event? = some (header, payload)) (throws : payload.throw? = some thrown) (calm : ∀ record, thrown ≠ .compensation record)
    (own : Of v occurrence.id.ordinal) (at_ : Throwing ctx v thrown occurrence s s) :
    Runs (Throwing ctx v thrown occurrence s) (lift (arriveThrow ctx header payload thrown occurrence)) (throwCells ctx v owner thrown occurrence s) s := by
  cases thrown with
  | none => exact posting_runs (picked := posting header payload .none occurrence) fun u => rfl
  | terminate =>
    have covers : ∀ c, Clears occurrence.scope s c → ¬ c.Scan → ClearReads occurrence.scope s c := fun _ written keyed => .cleared written keyed
    have ends : Batched (queue (.complete occurrence.id (.flows []) (.values []) .outward :: if ctx.endsInstance occurrence.scope then [.endInstance .terminated none] else [])) := batched_queue _
    have one : Runs (Throwing ctx v .terminate occurrence s) (fun u => .ok (u.clearInside ctx.positionLe occurrence.scope [occurrence.id], ())) ⟨ClearReads occurrence.scope s, Clears occurrence.scope s⟩ s :=
      ⟨(clear_local (at_.clearing rfl).clearable).weaken fun u held => (held.clearing rfl).clearable, fun _ _ _ _ failed => by cases failed⟩
    refine (Runs.next (Then := Any) (g := fun _ => lift fun u => .ok (queue (.complete occurrence.id (.flows []) (.values []) .outward ::
      if ctx.endsInstance occurrence.scope then [.endInstance .terminated none] else []) u)) covers one at_ (fun u _ _ => ?_) fun _ _ _ _ _ _ => trivial).map id fun u => ?_
    · exact (batched_run ends).widen (fun c same => same ▸ .cleared .running (fun h => h)) (fun c same => same ▸ .running) covers
    · unfold lift arriveThrow andThen
      dsimp only
      cases ctx.endsInstance occurrence.scope <;> rfl
  | error record =>
    refine posting_runs (picked := posting header payload (.error record) occurrence) fun u => ?_
    unfold arriveThrow posting; obtain ⟨code⟩ := record; cases code <;> rfl
  | escalation record =>
    refine posting_runs (picked := posting header payload (.escalation record) occurrence) fun u => ?_
    unfold arriveThrow posting; obtain ⟨code⟩ := record; cases code <;> rfl
  | message record =>
    obtain ⟨binding⟩ : ∃ binding, record.binding = binding := ⟨_, rfl⟩
    cases binding with
    | none =>
      have cells : throwCells ctx v owner (.message record) occurrence s = ⟨(· = .running), (· = .running)⟩ := by unfold throwCells; simp only [*]
      rw [cells]
      refine posting_runs (picked := posting header payload (.message record) occurrence) fun u => ?_
      unfold arriveThrow throwMessage posting; simp only [*]; rfl
    | some binding =>
      have cells : throwCells ctx v owner (.message record) occurrence s = ⟨ReaderReads v occurrence.scope {} s, ItemWrites v occurrence (· = thrownEffect ctx binding)⟩ := by
        unfold throwCells; simp only [*]
      rw [cells]
      have made : lift (arriveThrow ctx header payload (.message record) occurrence) = fun u => .ok (u.openItem (thrownEffect ctx binding) occurrence, ()) := by
        funext u
        unfold lift arriveThrow throwMessage
        simp only [*, issuer_recorded wired, bind, Except.bind]
        rfl
      rw [made]
      exact ⟨(openItem_at (s := s) (names := {}) own _ at_.begun (kinds := (· = thrownEffect ctx binding)) rfl at_.unwaiting).weaken fun _ held => held.begun, fun _ _ _ _ ran => by cases ran⟩
  | signal record =>
    have reads : throwReads owner = (valuesRead record.name.toList).union ((copyReads record.payload).union ((record.businessKey.map expressionReads).getD {})) := by
      unfold throwReads; simp only [typed, Option.bind_some, throws, throwView, Option.map_some, Option.getD_some]
    exact (runs_picked (g := fun g u => .ok (g u)) (F := fun _ => ⟨(· = .running), (· = .running)⟩) (R := BroadcastReads ctx v owner record occurrence s) at_
      (fun u _ => throwSignal_picks wired payload record (source header occurrence) occurrence u) (fun s' _ agree => broadcasting_seen (s' := s') wired own rfl reads at_ agree)
      (fun g picked => batched_run (g := g) (broadcasting_batched (ctx := ctx) (payload := payload) (record := record) (origin := source header occurrence) (occurrence := occurrence) (s := s) picked))).widen (G := throwCells ctx v owner (.signal record) occurrence s)
      (fun c read => read.elim id fun ⟨_, _, same⟩ => same ▸ .picked (.own .running)) (fun c ⟨_, _, same⟩ => same) fun c written _ => written ▸ .picked (.own .running)
  | compensation record => exact absurd rfl (calm record)
  | cancel => exact posting_runs (picked := posting header payload .cancel occurrence) fun u => rfl
  | unlisted => exact posting_runs (picked := .error (.semanticFailure .invariant "throw-unlisted")) fun u => rfl

/-! ## Its effect -/

/-- What a throw's begin does at `place`: it reads what the element reads as it begins; a bound Message throw opens what hangs on it; a Signal
throw uses every subscription it may resume and works where each item that hears it waits; and a Terminate End removes what stands inside
its scope occurrence, reading what the conditions there read. -/
def throwingEffect (ctx : Ctx) (owner : Element) (thrown : Throw) (occurrence : Occurrence) (element : OpenItem → ElementId) (s : State) : Effect where
  opens thing := thrown.effect?.isSome = true ∧ thing = .subscriptions owner.header.id
  uses used := used.takes = false ∧ used.named = false ∧ ∃ visit id, SignalCaught ctx.program owner visit ∧ Anchors ctx.program visit id ∧ used.thing = .subscriptions id
  ends _ := False
  reads cell := Laws.IL.Holds (beginReads ctx.program owner) cell.2 ∨
    (thrown = .terminate ∧ ∃ (key : ItemKey) (item : OpenItem), s.openItems[key]? = some item ∧ Above key.occurrence.scope occurrence.scope ∧ conditionReads ctx item.element cell.2)
  writes _ := False
  removes removed := thrown = .terminate ∧ removed = Inside s occurrence.scope
  places place := place = ⟨occurrence.scope, occurrence.element⟩ ∨
    ∃ (record : SignalThrow) (address : SignalAddress) (key : ItemKey) (item : OpenItem), thrown = .signal record ∧
      thrownAddress ctx (s.evalContext ctx.program (s.ownScope occurrence.id occurrence.scope)) record = .ok address ∧
      s.openItems[key]? = some item ∧ Waits address item = true ∧ place = ⟨item.scope, element item⟩

/-- An effect covers a throw's. -/
structure Covering (ctx : Ctx) (owner : Element) (thrown : Throw) (occurrence : Occurrence) (element : OpenItem → ElementId) (s : State) (effect : Effect) : Prop where
  opens : ∀ thing, (throwingEffect ctx owner thrown occurrence element s).opens thing → effect.opens thing
  uses : ∀ used, (throwingEffect ctx owner thrown occurrence element s).uses used → effect.uses used
  reads : ∀ cell, (throwingEffect ctx owner thrown occurrence element s).reads cell → effect.reads cell
  removes : ∀ removed, (throwingEffect ctx owner thrown occurrence element s).removes removed → effect.removes removed
  places : ∀ place, (throwingEffect ctx owner thrown occurrence element s).places place → effect.places place

/-- The subscription a Signal throw's item waits at is one the throw may resume. -/
theorem heard_caught {owner : Element} {record : SignalThrow} (thrown : Thrown owner (.signal record)) {context : EvalContext} {address : SignalAddress}
    (addressed : thrownAddress ctx context record = .ok address) {item : OpenItem} (waits : Waits address item = true) {at_ : Program → OpenItem → ElementId → Prop}
    (named : Addressed at_ ctx.program item) {id : ElementId} (stands : at_ ctx.program item id) : ∃ visit, SignalCaught ctx.program owner visit ∧ Anchors ctx.program visit id := by
  unfold Waits at waits
  obtain ⟨detail, waited, matched⟩ := (Option.any_eq_true _ _).mp waits
  obtain ⟨visit, signal, catching, same, anchors⟩ := named detail waited
  refine ⟨visit, ⟨_, { signalRef := record.signalRef, name := record.name }, thrown, by simp only [throwView], ?_⟩, anchors _ stands⟩
  obtain ⟨caught, member, catching⟩ := catching
  refine ⟨caught, member, ?_⟩
  have equal : address = detail.address := by simpa [SignalAddress.matches] using matched
  suffices hears : ctx.program.options.signalNames = .identifier → record.signalRef = signal.signalRef by
    cases catching with
    | caught typed catches found => exact .caught typed catches ⟨signal, found, hears⟩
    | attached enveloped listed found => exact .attached enveloped listed ⟨signal, found, hears⟩
    | started starts found => exact .started starts ⟨signal, found, hears⟩
  intro identified
  have same := same identified
  unfold thrownAddress at addressed
  rw [identified] at addressed
  cases ref : record.signalRef with
  | none => rw [ref] at addressed; cases record.name <;> simp at addressed
  | some name =>
    rw [ref] at addressed
    dsimp only at addressed
    cases addressed
    rw [← equal] at same
    cases caughtRef : signal.signalRef with
    | none => rw [caughtRef] at same; cases same
    | some other => rw [caughtRef] at same; cases same; rfl

theorem place_waiting {program : Program} (formed : WellFormed program s) {key : ItemKey} {item : OpenItem} (found : s.openItems[key]? = some item) : item.scope ∈ s.scopeMap := by
  exact scopeMap_of_ids formed.distinct (formed.owned.itemScopes _ (mem_itemList.mpr ⟨_, found⟩))

theorem throw_told (wired : Wired ctx) {header : Header} {payload : EventPayload} {thrown : Throw} {occurrence : Occurrence} {owner : Element} {element : OpenItem → ElementId}
    (declared : ctx.program.element? occurrence.element = some owner) (typed : owner.event? = some (header, payload)) (throws : payload.throw? = some thrown)
    (own : Of v occurrence.id.ordinal) (formed : WellFormed ctx.program s) (stands : occurrence.scope ∈ s.scopeMap) (at_ : Throwing ctx v thrown occurrence s s)
    (interior : ∀ entry, s.scopeMap[occurrence.scope]? = some entry → Interior ctx.program entry) {effect : Effect} (covers : Covering ctx owner thrown occurrence element s effect) :
    Told (conditionReads ctx) ctx.program v s effect (throwCells ctx v owner thrown occurrence s) := by
  have place := covers.places _ (.inl rfl)
  have issuing : s.issuing = v := at_.begun.issuing
  have named : occurrence.element = owner.header.id := (Laws.IL.element?_header declared).symm
  have quiet : ∀ {c}, c = .running → Wrote (conditionReads ctx) ctx.program v s effect c ∧ Read (conditionReads ctx) ctx.program v s effect c := fun same => same ▸ ⟨.own .running, .own .running⟩
  cases thrown with
  | none | error | escalation | compensation | cancel | unlisted => exact ⟨fun c written => (quiet written).1, fun c read => (quiet read).2⟩
  | terminate =>
    obtain ⟨entry, found⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp stands)
    have reaches : Reaches ctx.program s effect occurrence.scope := ⟨entry, _, found, interior _ found, covers.removes _ ⟨rfl, rfl⟩, fun place _ above apart => ⟨above, fun entry' found' => by rw [found] at found'; cases found'; exact apart⟩⟩
    have ends : Ends (conditionReads ctx) s effect occurrence.scope := fun key item found above name reads scope => covers.reads _ (.inr ⟨rfl, key, item, found, above, reads⟩)
    refine ⟨fun c clears => ?_, fun c read => ?_⟩
    · by_cases idled : c = .idled s.issuing
      · subst idled; rw [issuing]; exact .own .idled
      · by_cases reported : c = .parkedBy s.issuing
        · subst reported; rw [issuing]; exact .own .reported
        · exact .removed reaches ends idled reported clears
    · cases read with
      | cleared clears keyed =>
        by_cases idled : c = .idled s.issuing
        · subst idled; rw [issuing]; exact .own .idled
        · by_cases reported : c = .parkedBy s.issuing
          · subst reported; rw [issuing]; exact .own .reported
          · exact .removing reaches ends keyed idled reported clears
      | above above => exact .placed place stands (.scope above)
      | instanceId => exact .instanceId
  | message record =>
    unfold throwCells
    dsimp only
    cases binding : record.binding with
    | none => exact ⟨fun c written => (quiet written).1, fun c read => (quiet read).2⟩
    | some binding =>
      refine ⟨fun c written => ?_, fun c read => ?_⟩
      · cases written with
        | own owned => exact .own owned
        | @scanned p item anchored name site made hit =>
          obtain ⟨_, suspended, rfl, made⟩ := made
          refine .opened (.inl (by rw [anchored]; exact own)) (fun detail waits => ?_) ⟨_, .wait site, covers.opens _ ⟨?_, by rw [name, named]⟩⟩ (fun name' minds => ?_) hit
          · rw [made] at waits
            have := K5bHung.created_signal waits
            cases this
          · show (throwView (.message record)).effect.isSome = true
            simp only [throwView, binding]; rfl
          · obtain ⟨trigger, condition, _⟩ := minds
            have uncaught : payload.catch? = none := by
              unfold EventPayload.throw? at throws
              unfold EventPayload.catch?
              cases role : payload.role <;> rw [role] at throws <;> first | rfl | cases throws
            unfold conditionOf? Kernel.subscription? at condition
            rw [name, wired.admits.unbound _ (by rw [declared]; rfl)] at condition
            simp only [declared, Option.bind_some, typed, uncaught] at condition
            cases owner <;> simp_all [Element.start?, Element.event?]
      · cases read with
        | own owned => exact .own owned
        | placed placed => exact .placed place stands placed
        | suspension above => exact .placed place stands (.calls above)
        | source read =>
          cases read with
          | clock => exact .clock
          | seen read => cases read with
            | scope above => exact .placed place stands (.scope above)
            | binding _ held => simp [Laws.IL.Holds] at held
  | signal record =>
    refine ⟨fun c written => (quiet written).1, fun c read => ?_⟩
    cases read with
    | instanceId => exact .instanceId
    | picked read =>
      cases read with
      | own owned => exact .own owned
      | clock => exact .clock
      | scope above => exact .placed place stands (.scope above)
      | binding above held => exact .binding place stands above (covers.reads _ (.inl held))
      | host no => exact no.elim
    | @receivers address _ addressed read =>
      cases read with
      | instanceId => exact .instanceId
      | waiting =>
        refine .scanned (fun item waits => ?_) fun kind _ item waits addressable id hangs => ?_
        · unfold Waits at waits
          generalize item.kind = kind at waits ⊢
          cases kind with
          | timer | job => simp only [OpenKind.view] at waits; split at waits <;> cases waits
          | signal => exact ⟨rfl, rfl⟩
          | _ => cases waits
        · obtain ⟨visit, caught, anchors⟩ := heard_caught ⟨_, _, typed, throws⟩ addressed waits addressable hangs
          exact ⟨{ thing := .subscriptions id, takes := false }, covers.uses _ ⟨rfl, rfl, visit, id, caught, anchors, rfl⟩, rfl, rfl⟩
      | seen found waits seen =>
        cases seen with | scope above => exact .placed (covers.places _ (.inr ⟨record, address, _, _, rfl, addressed, found, waits, rfl⟩)) (place_waiting formed found) (.scope above)
      | suspension found waits above =>
        exact .placed (covers.places _ (.inr ⟨record, address, _, _, rfl, addressed, found, waits, rfl⟩)) (place_waiting formed found) (.calls above)

/-- **A throw is charged with what its begin does.** -/
theorem throwing_sound (wired : Wired ctx) {thrown : Throw} {occurrence : Occurrence} {owner : Element} {element : OpenItem → ElementId} (is : Thrown owner thrown)
    {bounded : Region → (Place → Prop) → Prop} {unit : WorkUnit} {chain : List ElementId} (walked : Walked ctx.program unit (.enters owner) chain) (acts : Acts ctx.program unit owner)
    (lies : thrown = .terminate → ∀ (key : ItemKey) item, s.openItems[key]? = some item → Above key.occurrence.scope occurrence.scope →
      ∃ id element subscription, Laws.Flow.MayRemove ctx.program ⟨owner.header.id, owner.header.parent, false, false⟩ id ∧ ctx.program.element? id = some element ∧
        Laws.Flow.Carries element subscription ∧ subscription? ctx item.element = some subscription)
    (within : thrown = .terminate → bounded ⟨owner.header.id, owner.header.parent, false, false⟩ (Inside s occurrence.scope)) :
    Kernel.Proofs.Concurrency.Bridge.Sound ctx.program bounded (unit.account ctx.program) (throwingEffect ctx owner thrown occurrence element s) where
  reads cell held := by
    rcases held with held | ⟨rfl, key, item, found, above, trigger, condition, holds⟩
    · exact (entering_sound (host := occurrence) (isInstance := false) (bounded := bounded) walked).reads cell held
    · obtain ⟨id, element, subscription, removed, declared, carries, named⟩ := lies rfl key item found above
      unfold conditionOf? at condition
      rw [named] at condition
      exact ⟨_, ⟨_, _, walked, .inr ⟨_, .inl (.removes (.inl ⟨.inr ⟨_, is, rfl⟩, rfl⟩) removed declared carries condition), rfl⟩⟩, by rw [wired.edge]; exact holds⟩
  writes _ written := written.elim
  opens _ opened := by obtain ⟨-, rfl⟩ := opened; exact ⟨owner, rfl, _, walked⟩
  uses used held := by
    obtain ⟨takes, unnamed, visit, id, caught, anchors, thing⟩ := held
    classical
    refine ⟨{ thing := .subscriptions id, takes := decide (Laws.Flow.TakesSubscription visit) }, .signals acts caught anchors (by simp), thing.symm, unnamed.symm, fun takes' => ?_⟩
    rw [takes] at takes'; cases takes'
  ends _ ended := ended.elim
  withdraws removed same := by
    obtain ⟨rfl, rfl⟩ := same
    exact ⟨_, ⟨_, _, walked, .inl ⟨.inr ⟨_, is, rfl⟩, rfl⟩⟩, within rfl⟩

/-- **The second half of Q3 for `arriveThrow`.** -/
theorem arriveThrow_held (wired : Wired ctx) {header : Header} {payload : EventPayload} {thrown : Throw} {occurrence : Occurrence} {owner : Element} {element : OpenItem → ElementId}
    (declared : ctx.program.element? occurrence.element = some owner) (typed : owner.event? = some (header, payload)) (throws : payload.throw? = some thrown)
    (own : Of v occurrence.id.ordinal) (formed : WellFormed ctx.program s) (stands : occurrence.scope ∈ s.scopeMap) (at_ : Throwing ctx v thrown occurrence s s)
    (interior : ∀ entry, s.scopeMap[occurrence.scope]? = some entry → Interior ctx.program entry) :
    Runs (Throwing ctx v thrown occurrence s) (lift (Registry.hooks.arriveThrow ctx header payload thrown occurrence)) (throwCells ctx v owner thrown occurrence s) s ∧
      ∀ effect, Covering ctx owner thrown occurrence element s effect → Told (conditionReads ctx) ctx.program v s effect (throwCells ctx v owner thrown occurrence s) := by
  refine ⟨?_, fun effect covers => throw_told wired declared typed throws own formed stands at_ interior covers⟩
  rw [Laws.Registry.hooks_arriveThrow]
  exact arriveThrow_runs wired typed throws (fun record same => wired.stage.uncompensated owner (Laws.IL.element?_mem declared) (.inl ⟨_, ⟨_, _, typed, same ▸ throws⟩, .inl ⟨record, rfl⟩⟩)) own at_

end K5bThrown

#print axioms K5bThrown.arriveThrow_held
#print axioms K5bThrown.throwing_sound
