module

public import Kernel.State
public import Kernel.Laws.State
public import Kernel.Laws.State.Key
public import Kernel.Laws.State.Summarized
public import Kernel.Laws.State.Parts
import all Kernel.State
import all Kernel.State.Busy

/-! # Spike: a step that reads and writes keyed cells, and the one frame law

`Cell` names `State`'s content below the part (`Laws.State.Part`), with the indexes a hook reads by key. The indexes
that count or gather over many keys are no cells: they are functions of the content, so the frame law leaves them to one
uniqueness law each. `Local step footprint` is what one hook states, in its own vocabulary; it composes (`Local.bind`);
and `Local.square` is the frame law: two local steps whose footprints are apart run in either order to states that agree
on every cell. -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal

open Kernel Kernel.Laws.State

/-- A keyed cell of `State`. -/
inductive Cell where
  | record (id : OccurrenceId) | scope (id : ScopeOccurrenceId) | binding (scope : ScopeOccurrenceId) (name : String)
  /-- Whether a scope occurrence has a map of bindings at all, which a first write in it would change (`VarsBound`). -/
  | bound (scope : ScopeOccurrenceId)
  | item (key : ItemKey)
  /-- The open items of which `p` holds, what a hook that scans the items reads: whoever writes an item writes it for
  every `p` the item, before or after, satisfies. -/
  | itemsWhere (p : OpenItem → Bool)
  | itemOrdinal (id : OccurrenceId) | scopeOrdinal (slot : ScopeSlot) | occurrenceOrdinal (slot : ScopeSlot)
  | issued (issue : Issue) | activation (slot : ActivationSlot) | token (unit : UnitKey) | signal (unit : UnitKey)
  | outbox (unit : UnitKey) | transition (unit : UnitKey) | idled (unit : UnitKey) | parkedBy (unit : UnitKey)
  | owners (owner : OccurrenceId) | attached (host : OccurrenceId) | ref (key : OccurrenceKey) | parked (id : OccurrenceId)
  | held (id : OccurrenceId)
  /-- Whether an interrupting Event Sub-Process ended the work in a scope occurrence (`State.interrupted`). -/
  | interrupted (scope : ScopeOccurrenceId)
  /-- Whether an occurrence's end listeners raised (`State.endRaised`). -/
  | endRaised (id : OccurrenceId)
  /-- The held entries of which `p` holds, what a write's search for the occurrences it releases reads. -/
  | heldWhere (p : OccurrenceId → HeldEntry → Bool)
  /-- Which item of the Multi-Instance `body` runs in `scope` (`MultiInstanceRun.activeIndex`), all that naming the scope occurrence
  reads of the loop: another instance's end changes the loop's record, never this (probed 2026-12-23: a sibling's writer queued beside
  the end, 84 orders, one result). -/
  | seat (body : OccurrenceId) (scope : ScopeOccurrenceId)
  | body (id : OccurrenceId) | touchedBody (id : OccurrenceId) | calls (scope : ScopeOccurrenceId)
  | left (name : InstanceName)
  /-- The compensation registry's entries: its runs, its retained records and the marks of what the closure touched. -/
  | run (key : RunKey) | retained (issue : Issue)
  /-- Whether the run `key` is in the compensation runs' holder index at `context` (`Compensations.holders`), which a
  write's scope name reads; keyed by run, so removals of runs that lie apart write apart. -/
  | holder (context : ScopeOccurrenceId) (key : RunKey) | touchedRun (key : RunKey) | touchedRecord (issue : Issue)
  /-- The running micro-step's own parts: its issuer, its batches, its writes and its draft. -/
  | running
  | instanceId | status | clock | failure | handledError | completionBase | nextOrder | journal | intents | offerSeed
  /-- The closure's transient variables (`State.transients`), which no unit extends (`Writer.transients` is empty at every site). -/
  | transients

/-- The running micro-step's own parts. -/
def runningOf (s : State) := (s.issuing, s.issueNext, s.batchTokens, s.batchSignals, s.batchIntents, s.writes, s.draft)

/-- The item of the Multi-Instance `body` that runs in `scope`. -/
def seatIn (s : State) (body : OccurrenceId) (scope : ScopeOccurrenceId) : Option Nat :=
  (s.slots.multiInstanceMap[body]?).bind fun run => (run.asRun body).activeIndex scope

/-- `t` holds in the cell what `s` holds. -/
def Cell.Agree : Cell → State → State → Prop
  | .record id, s, t => t.occurrenceMap[id]? = s.occurrenceMap[id]?
  | .scope id, s, t => t.scopeMap[id]? = s.scopeMap[id]?
  | .binding at_ name, s, t => (t.variables[at_]?).bind (·[name]?) = (s.variables[at_]?).bind (·[name]?)
  | .bound at_, s, t => (t.variables[at_]?).isSome = (s.variables[at_]?).isSome
  | .item key, s, t => t.openItems[key]? = s.openItems[key]?
  | .itemsWhere p, s, t => (t.openItems.filter fun _ item => p item) = s.openItems.filter fun _ item => p item
  | .itemOrdinal id, s, t => t.itemOrdinals[id]? = s.itemOrdinals[id]?
  | .scopeOrdinal slot, s, t => t.scopeOrdinals[slot]? = s.scopeOrdinals[slot]?
  | .occurrenceOrdinal slot, s, t => t.occurrenceOrdinals[slot]? = s.occurrenceOrdinals[slot]?
  | .issued issue, s, t => t.issued[issue]? = s.issued[issue]?
  | .activation slot, s, t => t.activations[slot]? = s.activations[slot]?
  | .token unit, s, t => t.queuedTokens[unit]? = s.queuedTokens[unit]?
  | .signal unit, s, t => t.queuedSignals[unit]? = s.queuedSignals[unit]?
  | .outbox unit, s, t => t.outboxes[unit]? = s.outboxes[unit]?
  | .transition unit, s, t => t.transitions[unit]? = s.transitions[unit]?
  | .idled unit, s, t => t.idled[unit]? = s.idled[unit]?
  | .parkedBy unit, s, t => t.slots.parkedBy[unit]? = s.slots.parkedBy[unit]?
  | .owners owner, s, t => t.owners[owner]? = s.owners[owner]?
  | .attached host, s, t => t.attached[host]? = s.attached[host]?
  | .ref key, s, t => t.refs[key]? = s.refs[key]?
  | .parked id, s, t => t.slots.parkedMap[id]? = s.slots.parkedMap[id]?
  | .held id, s, t => t.slots.heldMap[id]? = s.slots.heldMap[id]?
  | .interrupted at_, s, t => t.interrupted[at_]? = s.interrupted[at_]?
  | .endRaised id, s, t => t.endRaised[id]? = s.endRaised[id]?
  | .heldWhere p, s, t => t.slots.heldMap.filter p = s.slots.heldMap.filter p
  | .seat owner at_, s, t => seatIn t owner at_ = seatIn s owner at_
  | .body id, s, t => t.slots.multiInstanceMap[id]? = s.slots.multiInstanceMap[id]?
  | .touchedBody id, s, t => t.slots.touchedBodies[id]? = s.slots.touchedBodies[id]?
  | .calls at_, s, t => t.slots.instances[at_]? = s.slots.instances[at_]?
  | .left name, s, t => t.leftInstances[name]? = s.leftInstances[name]?
  | .run key, s, t => t.slots.compensation.runMap[key]? = s.slots.compensation.runMap[key]?
  | .holder context key, s, t =>
    (t.slots.compensation.holders.getD context ∅).contains key = (s.slots.compensation.holders.getD context ∅).contains key
  | .retained issue, s, t => t.slots.compensation.retained[issue]? = s.slots.compensation.retained[issue]?
  | .touchedRun key, s, t => t.slots.compensation.touchedRuns[key]? = s.slots.compensation.touchedRuns[key]?
  | .touchedRecord issue, s, t => t.slots.compensation.touchedRetained[issue]? = s.slots.compensation.touchedRetained[issue]?
  | .running, s, t => runningOf t = runningOf s
  | .instanceId, s, t => t.instanceId = s.instanceId
  | .status, s, t => t.status = s.status
  | .clock, s, t => t.logicalTimeMs = s.logicalTimeMs
  | .failure, s, t => t.failure = s.failure
  | .handledError, s, t => t.handledError = s.handledError
  | .completionBase, s, t => t.completionBase = s.completionBase
  | .nextOrder, s, t => t.nextOrder = s.nextOrder
  | .journal, s, t => t.journal = s.journal
  | .intents, s, t => t.intents = s.intents
  | .offerSeed, s, t => t.offerSeed = s.offerSeed
  | .transients, s, t => t.transients = s.transients

theorem Cell.Agree.refl (c : Cell) (s : State) : c.Agree s s := by cases c <;> rfl

theorem Cell.Agree.symm {c : Cell} {s t : State} (agree : c.Agree s t) : c.Agree t s := by
  cases c <;> exact Eq.symm agree

theorem Cell.Agree.trans {c : Cell} {s t u : State} (one : c.Agree s t) (two : c.Agree t u) : c.Agree s u := by
  cases c <;> exact Eq.trans two one

/-- The parts no cell names: functions of the content, but the reach reports, which the closure empties after each unit. -/
structure Gathered (s t : State) : Prop where
  busyCount : t.busyCount = s.busyCount
  tokensIn : t.tokensIn = s.tokensIn
  elements : t.elements = s.elements
  reachIn : t.reachIn = s.reachIn
  calledIn : t.calledIn = s.calledIn
  offerRounds : t.offerRounds = s.offerRounds
  parkedIndex : t.slots.parkedIndex = s.slots.parkedIndex
  reporting : t.reporting = s.reporting
  holders : t.slots.compensation.holders = s.slots.compensation.holders
  resumes : t.slots.compensation.resumes = s.slots.compensation.resumes
  triggers : t.slots.compensation.triggers = s.slots.compensation.triggers
  retainedIn : t.slots.compensation.retainedIn = s.slots.compensation.retainedIn

/-- **The compensation registry is its entries**: two that hold the same, entry by entry, under the same indexes are one. -/
theorem registry_ext {a b : Compensations} (runs : ∀ k : RunKey, b.runMap[k]? = a.runMap[k]?) (retained : ∀ k : Issue, b.retained[k]? = a.retained[k]?)
    (touchedRuns : ∀ k : RunKey, b.touchedRuns[k]? = a.touchedRuns[k]?) (touchedRetained : ∀ k : Issue, b.touchedRetained[k]? = a.touchedRetained[k]?)
    (holders : b.holders = a.holders) (resumes : b.resumes = a.resumes) (triggers : b.triggers = a.triggers) (retainedIn : b.retainedIn = a.retainedIn) : b = a := by
  cases a; cases b
  simp only [Compensations.mk.injEq] at *
  exact ⟨Std.ExtTreeMap.ext_getElem? retained, Std.ExtTreeMap.ext_getElem? runs, holders, resumes, triggers, Std.ExtTreeMap.ext_getElem? touchedRuns,
    Std.ExtTreeMap.ext_getElem? touchedRetained, retainedIn⟩

theorem bindings_ext {s t : State} {scope : ScopeOccurrenceId} (bound : (Cell.bound scope).Agree s t)
    (agree : ∀ name, (Cell.binding scope name).Agree s t) :
    t.variables[scope]? = s.variables[scope]? := by
  have at_ := fun name => (agree name)
  simp only [Cell.Agree] at at_ bound
  cases one : t.variables[scope]? with
  | none =>
    cases two : s.variables[scope]? with
    | none => rfl
    | some _ => rw [one, two] at bound; cases bound
  | some a =>
    cases two : s.variables[scope]? with
    | none => rw [one, two] at bound; cases bound
    | some b =>
      congr 1
      refine Std.ExtTreeMap.ext_getElem? fun name => ?_
      have := at_ name
      rw [one, two] at this
      exact this

/-- States that agree on every cell and on the gathered parts are equal. -/
theorem Cell.ext {s t : State} (agree : ∀ c : Cell, c.Agree s t) (gathered : Gathered s t) : t = s := by
  have running := agree .running
  simp only [Cell.Agree, runningOf, Prod.mk.injEq] at running
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := running
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12⟩ := gathered
  refine Part.ext_of_agree fun p => ?_
  cases p
  case occurrenceMap => exact Std.ExtTreeMap.ext_getElem? fun k => agree (.record k)
  case scopeMap => exact Std.ExtTreeMap.ext_getElem? fun k => agree (.scope k)
  case variables => exact Std.ExtTreeMap.ext_getElem? fun k => bindings_ext (agree (.bound k)) fun name => agree (.binding k name)
  case openItems => exact Std.ExtTreeMap.ext_getElem? fun k => agree (.item k)
  case itemOrdinals => exact Std.ExtTreeMap.ext_getElem? fun k => agree (.itemOrdinal k)
  case scopeOrdinals => exact Std.ExtTreeMap.ext_getElem? fun k => agree (.scopeOrdinal k)
  case occurrenceOrdinals => exact Std.ExtTreeMap.ext_getElem? fun k => agree (.occurrenceOrdinal k)
  case issued => exact Std.ExtTreeMap.ext_getElem? fun k => agree (.issued k)
  case activations => exact Std.ExtTreeMap.ext_getElem? fun k => agree (.activation k)
  case queuedTokens => exact Std.ExtTreeMap.ext_getElem? fun k => agree (.token k)
  case queuedSignals => exact Std.ExtTreeMap.ext_getElem? fun k => agree (.signal k)
  case outboxes => exact Std.ExtTreeMap.ext_getElem? fun k => agree (.outbox k)
  case transitions => exact Std.ExtTreeMap.ext_getElem? fun k => agree (.transition k)
  case idled => exact Std.ExtTreeMap.ext_getElem? fun k => agree (.idled k)
  case parkedBy => exact Std.ExtTreeMap.ext_getElem? fun k => agree (.parkedBy k)
  case owners => exact Std.ExtTreeMap.ext_getElem? fun k => agree (.owners k)
  case attached => exact Std.ExtTreeMap.ext_getElem? fun k => agree (.attached k)
  case refs => exact Std.ExtTreeMap.ext_getElem? fun k => agree (.ref k)
  case parkedMap => exact Std.ExtTreeMap.ext_getElem? fun k => agree (.parked k)
  case heldMap => exact Std.ExtTreeMap.ext_getElem? fun k => agree (.held k)
  case multiInstanceMap => exact Std.ExtTreeMap.ext_getElem? fun k => agree (.body k)
  case touchedBodies => exact Std.ExtTreeMap.ext_getElem? fun k => agree (.touchedBody k)
  case instances => exact Std.ExtTreeMap.ext_getElem? fun k => agree (.calls k)
  case leftInstances => exact Std.ExtTreeMap.ext_getElem? fun k => agree (.left k)
  case compensation => exact registry_ext (fun k => agree (.run k)) (fun k => agree (.retained k)) (fun k => agree (.touchedRun k)) (fun k => agree (.touchedRecord k)) g9 g10 g11 g12
  case instanceId => exact agree .instanceId
  case status => exact agree .status
  case logicalTimeMs => exact agree .clock
  case failure => exact agree .failure
  case handledError => exact agree .handledError
  case completionBase => exact agree .completionBase
  case nextOrder => exact agree .nextOrder
  case journal => exact agree .journal
  case intents => exact agree .intents
  case offerSeed => exact agree .offerSeed
  case transients => exact agree .transients
  case interrupted => exact Std.ExtTreeMap.ext_getElem? fun k => agree (.interrupted k)
  case endRaised => exact Std.ExtTreeMap.ext_getElem? fun k => agree (.endRaised k)
  all_goals assumption

/-! ## Local steps -/

/-- The cells a step reads and the cells it writes. -/
structure Footprint where
  reads : Cell → Prop
  writes : Cell → Prop

/-- What a step does depends only on the cells it reads, and it changes only the cells it writes: from a state that holds
the same in the cells it reads, it fails where it failed, and where it ran it leaves the same in the cells it writes and
the rest alone, all of states of which `Holds`. The law one hook states of itself. -/
def Local {α : Type} (Holds : State → Prop) (step : State → Except Failure (State × α)) (footprint : State → Footprint) : Prop :=
  ∀ s s', Holds s → Holds s' → (∀ c, (footprint s).reads c → c.Agree s s') →
    (∀ e, step s = .error e → ∃ e', step s' = .error e') ∧
    ∀ t a, step s = .ok (t, a) → ∃ t', step s' = .ok (t', a) ∧
      ∀ c, ((footprint s).writes c → c.Agree t t') ∧ (¬ (footprint s).writes c → c.Agree s t ∧ c.Agree s' t')

/-- **The frame law.** Two local steps apart, neither writing a cell the other reads or writes, run in either order, and
the two ends agree on every cell. -/
theorem Local.square {α β : Type} {Holds : State → Prop} {f : State → Except Failure (State × α)} {g : State → Except Failure (State × β)}
    {F G : State → Footprint} (localF : Local Holds f F) (localG : Local Holds g G) {s t u : State} {a : α} {b : β}
    (atS : Holds s) (atT : Holds t) (atU : Holds u)
    (ranF : f s = .ok (t, a)) (ranG : g s = .ok (u, b))
    (apart : ∀ c, (F s).writes c → ¬ (G s).reads c ∧ ¬ (G s).writes c) (apart' : ∀ c, (G s).writes c → ¬ (F s).reads c) :
    ∃ x y, g t = .ok (x, b) ∧ f u = .ok (y, a) ∧ ∀ c : Cell, c.Agree x y := by
  obtain ⟨_, same, keptF⟩ := (localF s s atS atS fun c _ => .refl c s).2 t a ranF
  obtain ⟨_, same', keptG⟩ := (localG s s atS atS fun c _ => .refl c s).2 u b ranG
  obtain ⟨x, runs, atX⟩ := (localG s t atS atT fun c reads => ((keptF c).2 fun writes => (apart c writes).1 reads).1).2 u b ranG
  obtain ⟨y, runs', atY⟩ := (localF s u atS atU fun c reads => ((keptG c).2 fun writes => apart' c writes reads).1).2 t a ranF
  refine ⟨x, y, runs, runs', fun c => ?_⟩
  by_cases byF : (F s).writes c
  · have notG := (apart c byF).2
    exact ((atX c).2 notG).2.symm.trans ((atY c).1 byF)
  · by_cases byG : (G s).writes c
    · exact ((atX c).1 byG).symm.trans ((atY c).2 byF).2
    · exact ((atX c).2 byG).2.symm.trans (((atY c).2 byF).1.symm.trans (((atX c).2 byG).1.trans ((atY c).2 byF).2))

/-! ## Composition -/

/-- What `f` then `g` reads and writes: `g`'s cells in the state `f` leaves, but its reads of cells `f` wrote. -/
def Footprint.then {α : Type} (F : State → Footprint) (f : State → Except Failure (State × α)) (G : α → State → Footprint)
    (s : State) : Footprint where
  reads c := (F s).reads c ∨ ¬ (F s).writes c ∧ ∃ t a, f s = .ok (t, a) ∧ (G a t).reads c
  writes c := (F s).writes c ∨ ∃ t a, f s = .ok (t, a) ∧ (G a t).writes c

/-- `f`, then `g` on what it left. -/
def andThen {α β : Type} (f : State → Except Failure (State × α)) (g : α → State → Except Failure (State × β)) (s : State) :
    Except Failure (State × β) :=
  match f s with
  | .error e => .error e
  | .ok (t, a) => g a t

theorem Local.bind {α β : Type} {Holds Then : State → Prop} {f : State → Except Failure (State × α)} {g : α → State → Except Failure (State × β)}
    {F : State → Footprint} {G : α → State → Footprint} (localF : Local Holds f F) (localG : ∀ a, Local Then (g a) (G a))
    (keeps : ∀ s t a, Holds s → f s = .ok (t, a) → Then t) :
    Local Holds (andThen f g) (Footprint.then F f G) := by
  intro s s' atS atS' agree
  unfold andThen
  obtain ⟨failsF, runsF⟩ := localF s s' atS atS' fun c reads => agree c (.inl reads)
  cases ranF : f s with
  | error e =>
    obtain ⟨e', failed⟩ := failsF e ranF
    refine ⟨fun _ _ => ⟨e', by rw [failed]⟩, fun t a ran => ?_⟩
    cases ran
  | ok made =>
    obtain ⟨t, a⟩ := made
    obtain ⟨t', ranF', cells⟩ := runsF t a ranF
    obtain ⟨failsG, runsG⟩ := localG a t t' (keeps s t a atS ranF) (keeps s' t' a atS' ranF') fun c reads => by
      by_cases written : (F s).writes c
      · exact (cells c).1 written
      · have kept := (cells c).2 written
        exact kept.1.symm.trans ((agree c (.inr ⟨written, t, a, ranF, reads⟩)).trans kept.2)
    refine ⟨fun e failed => ?_, fun u b ran => ?_⟩
    · obtain ⟨e', failed'⟩ := failsG e failed
      exact ⟨e', by rw [ranF']; exact failed'⟩
    · obtain ⟨u', ran', cells'⟩ := runsG u b ran
      refine ⟨u', by rw [ranF']; exact ran', fun c => ⟨fun written => ?_, fun unwritten => ?_⟩⟩
      · by_cases byG : (G a t).writes c
        · exact (cells' c).1 byG
        · have kept := (cells' c).2 byG
          rcases written with byF | ⟨t₁, a₁, ran₁, byG'⟩
          · exact kept.1.symm.trans (((cells c).1 byF).trans kept.2)
          · rw [ranF] at ran₁; cases ran₁; exact absurd byG' byG
      · have notF : ¬ (F s).writes c := fun h => unwritten (.inl h)
        have notG : ¬ (G a t).writes c := fun h => unwritten (.inr ⟨t, a, ranF, h⟩)
        exact ⟨((cells c).2 notF).1.trans ((cells' c).2 notG).1, ((cells c).2 notF).2.trans ((cells' c).2 notG).2⟩

/-- A step that only reads: what it reads off the state depends on the cells `reads` alone. -/
theorem Local.read {α : Type} {Holds : State → Prop} {r : State → Except Failure α} {reads : State → Cell → Prop}
    (determined : ∀ s s', Holds s → Holds s' → (∀ c, reads s c → c.Agree s s') → r s' = r s) :
    Local Holds (fun s => (r s).map (s, ·)) fun s => ⟨reads s, fun _ => False⟩ := by
  intro s s' atS atS' agree
  have same := determined s s' atS atS' agree
  dsimp only
  rw [same]
  cases r s with
  | error e => exact ⟨fun _ _ => ⟨e, rfl⟩, fun _ _ ran => by cases ran⟩
  | ok a =>
    refine ⟨fun _ failed => (nomatch failed), fun t b ran => ?_⟩
    cases ran
    exact ⟨s', rfl, fun c => ⟨False.elim, fun _ => ⟨.refl c _, .refl c _⟩⟩⟩

/-- A step that never fails. -/
theorem Local.write {α : Type} {Holds : State → Prop} {w : State → State × α} {footprint : State → Footprint}
    (cells : ∀ s s', Holds s → Holds s' → (∀ c, (footprint s).reads c → c.Agree s s') → (w s').2 = (w s).2 ∧
      ∀ c, ((footprint s).writes c → c.Agree (w s).1 (w s').1) ∧ (¬ (footprint s).writes c → c.Agree s (w s).1 ∧ c.Agree s' (w s').1)) :
    Local Holds (fun s => .ok (w s)) footprint := fun s s' atS atS' agree =>
  ⟨fun _ failed => (nomatch failed), fun t a ran => by
    have made := Except.ok.inj ran
    obtain ⟨rfl, rfl⟩ : (w s).1 = t ∧ (w s).2 = a := ⟨congrArg Prod.fst made, congrArg Prod.snd made⟩
    exact ⟨(w s').1, by rw [← (cells s s' atS atS' agree).1], (cells s s' atS atS' agree).2⟩⟩

/-- A footprint may be widened by cells it reads, or read cells it writes. -/
theorem Local.widen {α : Type} {Holds : State → Prop} {f : State → Except Failure (State × α)} {F G : State → Footprint} (localF : Local Holds f F)
    (reads : ∀ s c, (F s).reads c → (G s).reads c) (writes : ∀ s c, (F s).writes c → (G s).writes c)
    (covered : ∀ s c, (G s).writes c → (F s).writes c ∨ (G s).reads c) : Local Holds f G := by
  intro s s' atS atS' agree
  obtain ⟨fails, runs⟩ := localF s s' atS atS' fun c inside => agree c (reads s c inside)
  refine ⟨fails, fun t a ran => ?_⟩
  obtain ⟨t', ran', cells⟩ := runs t a ran
  refine ⟨t', ran', fun c => ⟨fun written => ?_, fun unwritten => (cells c).2 fun h => unwritten (writes s c h)⟩⟩
  by_cases byF : (F s).writes c
  · exact (cells c).1 byF
  · have kept := (cells c).2 byF
    exact kept.1.symm.trans ((agree c ((covered s c written).resolve_left byF)).trans kept.2)

/-! ## What a scope occurrence sees -/

/-- `x` is `base` or a scope occurrence above it. -/
def Above (base x : ScopeOccurrenceId) : Prop := x.segments <:+ base.segments

/-- The cells an evaluation from `base` reads: its chain of scope occurrences and their variables. -/
inductive Seen (base : ScopeOccurrenceId) : Cell → Prop where
  | scope {x} : Above base x → Seen base (.scope x)
  | binding {x} (name) : Above base x → Seen base (.binding x name)

/-- The bindings a scope occurrence holds, an absent map read as an empty one: what every reader of variables reads. -/
theorem frame_ext {s t : State} {scope : ScopeOccurrenceId} (agree : ∀ name, (Cell.binding scope name).Agree s t) :
    t.variables.getD scope ∅ = s.variables.getD scope ∅ := by
  refine Std.ExtTreeMap.ext_getElem? fun name => ?_
  have at_ := agree name
  simp only [Cell.Agree] at at_
  simp only [Std.ExtTreeMap.getD_eq_getD_getElem?]
  cases one : t.variables[scope]? <;> cases two : s.variables[scope]? <;> rw [one, two] at at_ <;> simpa using at_

theorem visible_seen {program : Program} {base : ScopeOccurrenceId} {s s' : State} (agree : ∀ c, Seen base c → c.Agree s s') :
    s'.visible program base = s.visible program base := by
  have found : ∀ x, Above base x → s'.scopeOf? x = s.scopeOf? x := fun x above => by
    have := agree _ (.scope above)
    simp only [Cell.Agree] at this
    simp only [State.scopeOf?, this]
  have frame : ∀ x, Above base x → s'.frame program x = s.frame program x := fun x above => by
    have own : s'.ownVariables x = s.ownVariables x := by
      simp only [State.ownVariables]
      exact congrArg Std.ExtTreeMap.toList (frame_ext fun name => agree _ (.binding name above))
    simp only [State.frame, own, State.shows, found x above]
  have walk : ∀ segments (x : ScopeOccurrenceId) (same : x.segments = segments), Above base x →
      State.visible.go s' program segments x same = State.visible.go s program segments x same := by
    intro segments
    induction segments with
    | nil =>
      intro x same above
      have : x = State.root := ScopeOccurrenceId.ext (by simp [same, State.root, ScopeOccurrenceId.ofSegments_segments])
      subst this
      simp only [State.visible.go, frame _ above]
    | cons segment rest ih =>
      intro x same above
      have up : Above base (x.up same) := List.IsSuffix.trans ⟨[segment], by simp [same]⟩ above
      have next := ih (x.up same) rfl up
      simp only [State.visible.go, frame x above, State.calledRoot, State.stands, found x above]
      rw [next]
      rfl
  exact walk _ _ rfl (List.suffix_refl _)

/-- The chain of scope occurrences of `base`, without their variables: what names its process instance. -/
inductive Chain (base : ScopeOccurrenceId) : Cell → Prop where
  | scope {x} : Above base x → Chain base (.scope x)

/-- The process instance's root scope occurrence of `base` reads only `base`'s chain, and lies on it. -/
theorem instanceRoot_seen {base : ScopeOccurrenceId} {s s' : State} (agree : ∀ c, Chain base c → c.Agree s s') :
    s'.instanceRoot base = s.instanceRoot base ∧ Above base (s.instanceRoot base) ∧
      ∀ x, Above base x → s'.scopeOf? x = s.scopeOf? x := by
  have found : ∀ x, Above base x → s'.scopeOf? x = s.scopeOf? x := fun x above => by
    have := agree _ (.scope above)
    simp only [Cell.Agree] at this
    simp only [State.scopeOf?, this]
  have top : Above base State.root := by simp [Above, State.root, ScopeOccurrenceId.ofSegments_segments]
  have walk : ∀ segments (x : ScopeOccurrenceId) (same : x.segments = segments), Above base x →
      State.instanceRoot.go s' segments x same = State.instanceRoot.go s segments x same ∧
        Above base (State.instanceRoot.go s segments x same) := by
    intro segments
    induction segments with
    | nil => intro x same above; exact ⟨by simp only [State.instanceRoot.go], by simp only [State.instanceRoot.go]; exact top⟩
    | cons segment rest ih =>
      intro x same above
      have up : Above base (x.up same) := List.IsSuffix.trans ⟨[segment], by simp [same]⟩ above
      have next := ih (x.up same) rfl up
      simp only [State.instanceRoot.go, State.calledRoot, State.stands, found x above]
      rw [next.1]
      refine ⟨rfl, ?_⟩
      by_cases called : ((s.scopeOf? x).bind fun x => x.calledInstance).isSome = true
      · simp only [called, ite_true]; exact above
      · by_cases stands : (s.scopeOf? x).isSome = true
        · simp only [called, stands, ite_true, ite_false, Bool.false_eq_true]; exact next.2
        · simp only [called, stands, ite_false, Bool.false_eq_true]; exact top
  have at_ := walk _ base rfl (List.suffix_refl _)
  exact ⟨by simp only [State.instanceRoot, at_.1], by simp only [State.instanceRoot]; exact at_.2, found⟩

theorem instanceOf_seen {base : ScopeOccurrenceId} {s s' : State} (agree : ∀ c, Chain base c → c.Agree s s')
    (named : Cell.instanceId.Agree s s') : s'.instanceOf base = s.instanceOf base := by
  obtain ⟨root, above, found⟩ := instanceRoot_seen agree
  simp only [Cell.Agree] at named
  simp only [State.instanceOf, root, found _ above, named]

/-- Whether a job definition of `base`'s process instance is suspended reads its chain and its root's instance data. -/
theorem definitionSuspended_seen {base : ScopeOccurrenceId} {s s' : State} (agree : ∀ c, Chain base c → c.Agree s s')
    (data : ∀ x, Above base x → (Cell.calls x).Agree s s') (definition : JobDefinitionRef) :
    s'.definitionSuspended base definition = s.definitionSuspended base definition := by
  obtain ⟨root, above, _⟩ := instanceRoot_seen agree
  have at_ := data _ above
  simp only [Cell.Agree] at at_
  simp only [State.definitionSuspended, root, at_]

/-- Whether `base`'s process instance is suspended reads its chain and its root's instance data. -/
theorem instanceSuspended_seen {base : ScopeOccurrenceId} {s s' : State} (agree : ∀ c, Chain base c → c.Agree s s')
    (data : (Cell.calls (s.instanceRoot base)).Agree s s') : s'.instanceSuspended base = s.instanceSuspended base := by
  simp only [Cell.Agree] at data
  simp only [State.instanceSuspended, (instanceRoot_seen agree).1, data]

end Kernel.Proofs.Concurrency.Equal
