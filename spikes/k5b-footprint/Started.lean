module

public import Interrupts
import all Kernel.State
import all Kernel.State.Items
import all Kernel.Hooks
import all Kernel.IL.Types
import all Kernel.IL.Reads
import all Kernel.IL.Footprint
import all Kernel.Laws.IL.Reads
import all Kernel.Feature.Scopes
import all Kernel.Feature.Subscriptions
import all Kernel.Feature.Subscriptions.Conditions

/-! Scratch (K5b Q3, second half): `enterSubProcess`, for an Event Sub-Process its start begins. -/

@[expose] public section

namespace K5bStarted

open Kernel Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bOffered K5bWaking K5bWrites K5bLeaves K5bOpens K5bHosted K5bJobs K5bBegins K5bEnters K5bDisarms K5bScoped K5bInterrupts
open Kernel.Laws.State hiding ordered HangsOn
open Kernel.Laws.Flow (WorkUnit Walked Visit VisitRun Acts Region)
open K5bAccuracy (Wired)
open Kernel.Feature.Subscriptions (conditionOf?)

local instance : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t : State} {v : UnitKey}

/-- Whether the begun Event Sub-Process interrupts here: its firing did already where it stands as a job. -/
def clears (ctx : Ctx) (header : Header) (interrupting : Bool) : Bool := interrupting && !ctx.program.standsParent header.id

/-- The state the handler enters in. -/
def left (ctx : Ctx) (header : Header) (occurrence : Occurrence) (entry : ScopeEntry) (interrupting : Bool) (u : State) : State :=
  if clears ctx header interrupting then ctx.interruptInside occurrence.scope (occurrence.id :: entry.inner.toList) entry.handled u else u

/-- What the entry touches: what its interruption does, and what entering or holding does after it. -/
def startedCells (ctx : Ctx) (header : Header) (occurrence : Occurrence) (names : NameSet) (v : UnitKey) (entry : ScopeEntry) (interrupting : Bool) (s : State) : Kernel.Proofs.Concurrency.Equal.Footprint where
  reads c := (clears ctx header interrupting = true ∧ (interruptCells occurrence.scope s (ctx.interruptionEndsInstance occurrence.scope)).reads c) ∨
    (entryCells header.id occurrence names v false (left ctx header occurrence entry interrupting s)).reads c
  writes c := (clears ctx header interrupting = true ∧ (interruptCells occurrence.scope s (ctx.interruptionEndsInstance occurrence.scope)).writes c) ∨
    (entryCells header.id occurrence names v false (left ctx header occurrence entry interrupting s)).writes c

theorem started_covers {header : Header} {occurrence : Occurrence} {names : NameSet} {entry : ScopeEntry} {interrupting : Bool} (c : Cell)
    (written : (startedCells ctx header occurrence names v entry interrupting s).writes c) (keyed : ¬ c.Scan) : (startedCells ctx header occurrence names v entry interrupting s).reads c :=
  written.imp (fun both => ⟨both.1, interrupt_covers c both.2 keyed⟩) fun entered => entry_covers c entered keyed

theorem left_entry {header : Header} {occurrence : Occurrence} (begun : occurrence.begun = true) {entry : ScopeEntry} {interrupting : Bool} {u : State}
    (at_ : Starts ctx v occurrence entry.inner s u) : Entry ctx v occurrence (left ctx header occurrence entry interrupting u) := by
  unfold left
  split
  · exact entry_after begun at_ entry.handled
  · exact at_.entry

/-- What the entry at a later state touches is told at the state the hook began in. -/
theorem entry_told_at {occurrence : Occurrence} {owner : Element} {effect : Effect} (at_ : Entry ctx v occurrence s) (declared : ctx.program.element? occurrence.element = some owner)
    (stands : occurrence.scope ∈ s.scopeMap) (covers : Entered ctx owner ⟨occurrence.scope, occurrence.element⟩ effect) (mine : Mine ctx.program v s effect occurrence.id) (name : ElementId)
    (formed : WellFormed ctx.program t) (issuing : t.issuing = v) :
    Told (conditionReads ctx) ctx.program v s effect (entryCells name occurrence (beginReads ctx.program owner) v false t) where
  writes c written := by
    rcases written with entered | kept | ⟨no, _⟩
    · exact (entered_mine formed issuing entered).elim .own fun same => same ▸ mine.wrote .owners
    · exact (keep_told at_ declared stands covers mine).writes c kept
    · cases no
  reads c read := by
    rcases read with frame | kept | own | ⟨no, _⟩
    · cases frame with
      | evaluated evaluated => exact (frame_told at_.formed at_.issuing stands covers mine name).reads c (.evaluated evaluated)
      | chain above => exact .placed covers.places stands (.scope above)
      | instanceId => exact .instanceId
      | entered written => exact (entered_mine formed issuing written).elim .own fun same => same ▸ mine.read .owners
    · exact (keep_told at_ declared stands covers mine).reads c kept
    · exact .own own
    · cases no

/-! ## Its effect -/

/-- The work inside `base`: all that stands within it but its own element. A scope occurrence that does not stand is none: no account bounds
a removal there (`Removal.RunRemoves` reads the standing chain). -/
def Inside (s : State) (base : ScopeOccurrenceId) (place : Place) : Prop :=
  place.scope ∈ s.scopeMap ∧ Above place.scope base ∧ ∀ entry, s.scopeMap[base]? = some entry → entry.element ≠ some place.element

/-- The law charges removing `region` with the subscription `item` stands for, where it stands for one: a User Task's item reads nothing. -/
def Removable (ctx : Ctx) (region : Region) (item : OpenItem) : Prop :=
  ∀ subscription, subscription? ctx item.element = some subscription →
    ∃ id element, Laws.Flow.MayRemove ctx.program region id ∧ ctx.program.element? id = some element ∧ Laws.Flow.Carries element subscription

/-- A visit that withdraws the region is charged with what the item's condition reads. -/
theorem Removable.lifetime {region : Region} {item : OpenItem} (lies : Removable ctx region item) {walk : Laws.Flow.Walk} {chain : List ElementId} {visit : Visit}
    (withdraws : Laws.Flow.VisitWithdraws ctx.program walk chain visit region) {trigger : ConditionTrigger} (condition : conditionOf? ctx item.element = some trigger) :
    Laws.Flow.Lifetime ctx.program walk chain visit (conditionNames ctx.program.options.conditionalRetrigger false trigger) := by
  unfold conditionOf? at condition
  obtain ⟨subscription, named, holds⟩ := Option.bind_eq_some_iff.mp condition
  obtain ⟨id, element, removed, declared, carries⟩ := lies subscription named
  exact .removes withdraws removed declared carries holds

/-- What a handler's begin does where it interrupts: it enters as any begin, ends the boundaries of `host`, the Sub-Process around it,
and removes what stands inside that, reading what the conditions there read. -/
def interruptingEffect (ctx : Ctx) (owner : Element) (occurrence : Occurrence) (host : Option (Occurrence × Element)) (s : State) : Effect where
  opens _ := False
  uses _ := False
  ends thing := ∃ o e, host = some (o, e) ∧ (completingEffect ctx e o).ends thing
  reads cell := Laws.IL.Holds (beginReads ctx.program owner) cell.2 ∨ (∃ o e, host = some (o, e) ∧ (completingEffect ctx e o).reads cell) ∨
    ∃ (key : ItemKey) (item : OpenItem), s.openItems[key]? = some item ∧ Above key.occurrence.scope occurrence.scope ∧ conditionReads ctx item.element cell.2
  writes _ := False
  removes := (· = Inside s occurrence.scope)
  places place := place = ⟨occurrence.scope, occurrence.element⟩ ∨ ∃ o e, host = some (o, e) ∧ place = ⟨o.scope, o.element⟩
  acts id := id = occurrence.id ∨ ∃ o e, host = some (o, e) ∧ id = o.id

theorem interrupting_entered {owner : Element} {occurrence : Occurrence} {host : Option (Occurrence × Element)} :
    Entered ctx owner ⟨occurrence.scope, occurrence.element⟩ (interruptingEffect ctx owner occurrence host s) := ⟨fun _ held _ => .inl held, .inl rfl⟩

theorem interrupting_completes {owner : Element} {occurrence o : Occurrence} {e : Element} : Completes ctx e o (interruptingEffect ctx owner occurrence (some (o, e)) s) :=
  ⟨.inr ⟨_, _, rfl, rfl⟩, .inr ⟨_, _, rfl, rfl⟩, fun held => ⟨_, _, rfl, rfl, held⟩, fun held condition _ holds _ => .inr (.inl ⟨_, _, rfl, _, _, held, condition, holds⟩)⟩

/-- What an interruption finds around the scope occurrence it clears. -/
structure Around (ctx : Ctx) (s : State) (base : ScopeOccurrenceId) (host : Option (Occurrence × Element)) : Prop where
  /-- The root holds no element (`Kernel.Laws.State.ScopePlaced.root`). -/
  bare : ∀ entry, s.scopeMap[State.root]? = some entry → entry.element = none
  interior : ∀ entry, s.scopeMap[base]? = some entry → Interior ctx.program entry
  /-- The owner whose boundaries go stands, and what hangs on it was armed there before. -/
  owned : ∀ h, hostAt s base = some h → ∃ o e, host = some (o, e) ∧ o.id = h ∧ s.occurrenceMap[o.id]? = some o ∧ o.scope ∈ s.scopeMap ∧ o.id.element = e.header.id ∧
    (∀ (key : ItemKey) item, s.openItems[key]? = some item → key.occurrence ≠ o.id) ∧ ∀ item, Hung o.id s item → Hanging ctx e o.id s item

/-- An interruption that ends the instance clears its root, inside which everything stands. -/
theorem whole_inside {base : ScopeOccurrenceId} (ends : ctx.interruptionEndsInstance base = true) (bare : ∀ entry, s.scopeMap[State.root]? = some entry → entry.element = none) {place : Place} (stands : place.scope ∈ s.scopeMap) :
    Inside s base place := by
  have root : base = State.root := by
    unfold Ctx.interruptionEndsInstance at ends
    simpa using (Bool.and_eq_true_iff.mp ends).2
  rw [root]
  exact ⟨stands, by unfold Above State.root; rw [ScopeOccurrenceId.ofSegments_segments]; exact List.nil_suffix, fun entry found => by rw [bare _ found]; simp⟩

theorem interrupting_does {owner : Element} {occurrence : Occurrence} {host : Option (Occurrence × Element)} (formed : WellFormed ctx.program s)
    (stands : occurrence.scope ∈ s.scopeMap) (around : Around ctx s occurrence.scope host) : Interrupting ctx v s (interruptingEffect ctx owner occurrence host s) occurrence.scope where
  placed := ⟨_, .inl rfl, rfl⟩
  reaches := by
    obtain ⟨entry, found⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp stands)
    exact ⟨entry, _, found, around.interior _ found, rfl, fun place stands' above apart => ⟨stands', above, fun entry' found' => by rw [found] at found'; cases found'; exact apart⟩⟩
  ends key item found above name reads scope := .inr (.inr ⟨key, item, found, above, reads⟩)
  hosted h at_ := by
    obtain ⟨o, e, rfl, rfl, record, standing, named, closed, armed⟩ := around.owned h at_
    have seat : o.id.scope = o.scope := formed.owned.occurrenceKeys _ (mem_occurrenceList.mpr ⟨_, record⟩)
    have covers : Completes ctx e o (interruptingEffect ctx owner occurrence (some (o, e)) s) := interrupting_completes
    have taken := fun item hung => (armed item hung).taken covers named formed seat hung
    refine ⟨.inr ⟨⟨_, record⟩, ⟨_, covers.places, seat.symm⟩, fun key item found hangs => ?_, .inl ⟨covers.acts, fun key item found same => absurd same (closed key item found)⟩⟩,
      ⟨_, covers.places, standing, seat.symm⟩, fun item hung => .inr (taken item hung)⟩
    have keyed := formed.distinct.items _ _ found
    exact (taken item ⟨by rw [keyed]; exact found, hangs⟩).choose_spec.spends
  whole ends := ⟨_, rfl, fun _ stands => whole_inside ends around.bare stands⟩

/-- **A visit that begins an interrupting Event Sub-Process is charged with all of it**: its removal is the region the walk charges, what the
conditions there read is that region's `Lifetime`, and the boundaries of the Sub-Process around it are ended by the walk's completion of that. -/
theorem interrupting_sound (edge : ctx.program.options.conditionalRetrigger = .edge) {owner : Element} {occurrence : Occurrence} {host : Option (Occurrence × Element)}
    {bounded : Region → (Place → Prop) → Prop} {unit : WorkUnit} {chain : List ElementId} (walked : Walked ctx.program unit (.enters owner) chain)
    (interrupts : Laws.Flow.Interrupts owner) (completes : ∀ o e, host = some (o, e) → Acts ctx.program unit e)
    (lies : ∀ (key : ItemKey) item, s.openItems[key]? = some item → Above key.occurrence.scope occurrence.scope →
      Removable ctx ⟨owner.header.id, owner.header.parent, false, false⟩ item)
    (within : bounded ⟨owner.header.id, owner.header.parent, false, false⟩ (Inside s occurrence.scope)) :
    Kernel.Proofs.Concurrency.Bridge.Sound ctx.program bounded (unit.account ctx.program) (interruptingEffect ctx owner occurrence host s) where
  reads cell held := by
    rcases held with held | ⟨o, e, same, held⟩ | ⟨key, item, found, above, trigger, condition, holds⟩
    · exact (entering_sound (host := occurrence) (isInstance := false) (bounded := bounded) walked).reads cell held
    · exact (completing_sound (bounded := bounded) edge (completes o e same)).reads cell held
    · exact ⟨_, ⟨_, _, walked, .inr ⟨_, .inl ((lies key item found above).lifetime (visit := .enters owner) (Or.inl ⟨.inl interrupts, rfl⟩) condition), rfl⟩⟩, by rw [edge]; exact holds⟩
  writes _ written := written.elim
  opens _ opened := opened.elim
  uses _ used := used.elim
  ends thing ended := by
    obtain ⟨o, e, same, ended⟩ := ended
    exact (completing_sound (bounded := bounded) edge (completes o e same)).ends thing ended
  withdraws removed same := ⟨_, ⟨_, _, walked, .inl ⟨.inl interrupts, rfl⟩⟩, by cases same; exact within⟩

/-! ## The hook -/

/-- What a state an Event Sub-Process begins in holds: the begin as it enters, and where it interrupts, all it clears. Where it does not,
other work goes on around it, so nothing is asked of what stands there. -/
structure Triggered (ctx : Ctx) (v : UnitKey) (header : Header) (occurrence : Occurrence) (inner : Option OccurrenceId) (interrupting : Bool) (s u : State) : Prop where
  entry : Entry ctx v occurrence u
  starts : clears ctx header interrupting = true → Starts ctx v occurrence inner s u

theorem Triggered.left {header : Header} {occurrence : Occurrence} (begun : occurrence.begun = true) {entry : ScopeEntry} {interrupting : Bool} {u : State}
    (at_ : Triggered ctx v header occurrence entry.inner interrupting s u) : Entry ctx v occurrence (left ctx header occurrence entry interrupting u) := by
  by_cases clearing : clears ctx header interrupting = true
  · exact left_entry begun (at_.starts clearing)
  · unfold K5bStarted.left; rw [ite_eq_right clearing]; exact at_.entry

theorem started_runs (wired : Wired ctx) {occurrence : Occurrence} (begun : occurrence.begun = true) {owner : Element} {header : Header} {payload : ScopePayload} {entry : ScopeEntry}
    {interrupting : Bool} (typed : owner.scope? = some (header, payload)) (at_ : Triggered ctx v header occurrence entry.inner interrupting s s) :
    Runs (Triggered ctx v header occurrence entry.inner interrupting s)
      (andThen (fun u => .ok (left ctx header occurrence entry interrupting u, ())) fun _ u =>
        Feature.Scopes.enter ctx header payload occurrence (.ok (Feature.Scopes.heldStart occurrence entry.inner u, none)) u)
      (startedCells ctx header occurrence (beginReads ctx.program owner) v entry interrupting s) s := by
  refine Runs.next (Then := Entry ctx v occurrence) started_covers ?_ at_ (fun t _ ran => ?_) fun u t _ held _ ran => ?_
  · by_cases clearing : clears ctx header interrupting = true
    · have one := ((interrupt_runs (at_.starts clearing).interruptible (occurrence.id :: entry.inner.toList) entry.handled).widen
        (G := startedCells ctx header occurrence (beginReads ctx.program owner) v entry interrupting s)
        (fun _ read => .inl ⟨clearing, read⟩) (fun _ written => .inl ⟨clearing, written⟩) started_covers)
      have same : ∀ u, left ctx header occurrence entry interrupting u = ctx.interruptInside occurrence.scope (occurrence.id :: entry.inner.toList) entry.handled u :=
        fun u => by unfold left; rw [ite_eq_left clearing]
      refine ⟨fun s' held agree => ?_, fun _ _ _ _ failed => by cases failed⟩
      simpa only [same] using one.located s' (held.starts clearing).interruptible agree
    · have same : ∀ u, left ctx header occurrence entry interrupting u = u := fun u => by unfold left; rw [ite_eq_right clearing]
      simp only [same]
      exact (runs_question (Holds := Triggered ctx v header occurrence entry.inner interrupting s) (pick := fun _ => .ok ()) started_covers fun _ _ _ => rfl)
  · cases ran
    exact (enter_runs wired entry.inner typed (at_.left begun)).widen (fun _ => .inr) (fun _ => .inr) started_covers
  · cases ran; exact held.left begun

/-- **The second half of Q3 for `enterSubProcess`, where a start begins an Event Sub-Process.** -/
theorem enterStarted_held (wired : Wired ctx) {occurrence : Occurrence} (begun : occurrence.begun = true) (unflowed : occurrence.incoming = none) {owner : Element} {header : Header}
    {payload : ScopePayload} {entry : ScopeEntry} {start : Subscription} {flag : Bool} {read : Subscription × Bool}
    (declared : ctx.program.element? occurrence.element = some owner) (typed : owner.scope? = some (header, payload)) (kind : payload.kind = .eventSubProcess start flag)
    (starts : ctx.eventStart payload = some read) (at_ : Triggered ctx v header occurrence entry.inner read.2 s s) (stands : occurrence.scope ∈ s.scopeMap) :
    Runs (Triggered ctx v header occurrence entry.inner read.2 s) (Registry.hooks.enterSubProcess ctx header payload occurrence entry)
        (startedCells ctx header occurrence (beginReads ctx.program owner) v entry read.2 s) s ∧
      (∀ effect, Entered ctx owner ⟨occurrence.scope, occurrence.element⟩ effect → Mine ctx.program v s effect occurrence.id →
        (clears ctx header read.2 = true → Interrupting ctx v s effect occurrence.scope) →
        Told (conditionReads ctx) ctx.program v s effect (startedCells ctx header occurrence (beginReads ctx.program owner) v entry read.2 s)) := by
  refine ⟨(started_runs wired begun typed at_).map id fun u => ?_, fun effect covers mine does => ?_⟩
  · rw [Laws.Registry.hooks_enterSubProcess]
    have same : Feature.Scopes.enterSubProcess ctx header payload occurrence entry u =
        Feature.Scopes.enter ctx header payload occurrence (.ok (Feature.Scopes.heldStart occurrence entry.inner (left ctx header occurrence entry read.2 u), none))
          (left ctx header occurrence entry read.2 u) := by
      unfold Feature.Scopes.enterSubProcess
      simp only [kind, unflowed, starts]
      rfl
    rw [same]
    show _ = (Feature.Scopes.enter ctx header payload occurrence (.ok (Feature.Scopes.heldStart occurrence entry.inner (left ctx header occurrence entry read.2 u), none))
          (left ctx header occurrence entry read.2 u)).map _
    cases Feature.Scopes.enter ctx header payload occurrence (.ok (Feature.Scopes.heldStart occurrence entry.inner (left ctx header occurrence entry read.2 u), none))
          (left ctx header occurrence entry read.2 u) <;> rfl
  · have after := at_.left (entry := entry) begun
    have entered := entry_told_at at_.entry declared stands covers mine header.id after.formed after.issuing
    refine ⟨fun c written => ?_, fun c read => ?_⟩
    · exact written.elim (fun both => (interrupt_told at_.entry.formed at_.entry.issuing stands (does both.1)).writes c both.2) (entered.writes c)
    · exact read.elim (fun both => (interrupt_told at_.entry.formed at_.entry.issuing stands (does both.1)).reads c both.2) (entered.reads c)

end K5bStarted

#print axioms K5bStarted.interrupting_does
#print axioms K5bStarted.interrupting_sound
#print axioms K5bStarted.enterStarted_held
