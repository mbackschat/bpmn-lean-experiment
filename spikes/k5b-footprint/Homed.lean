module

public import Looped
public import Kernel.Proofs.Former.LevelSteps
public import Kernel.Proofs.Step.Scopes

/-! # Spike (K5b, checkpoint 1, point 5): the inner start of a begin, carried by the begin's kind

An Event Sub-Process's firing reserves its start one level above the scope occurrence that start is begun in. That the reserved start is one of
the element begun is said by no record. It is a sentence about the queued request and the program alone, so nothing that runs between the firing
and the begin can end it: the firing proves it (`K5bInner.start_homes`), the begin's kind uses it here. -/

@[expose] public section

namespace K5bHomed

open Kernel Kernel.Step Kernel.Proofs.Former
open Kernel.Laws.State hiding ordered HangsOn Placed
open K5bInner (PlainHandler handled Homed room)
open K5bSignalled (Site taken act taken_formed)
open K5bLooped (Rest conclude_rests)
open K5bAccuracy (Wired)

local instance : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t w : State} {v : UnitKey} {sub start : ElementId} {scope : ScopeOccurrenceId} {header : Header} {payload : ScopePayload} {interrupting : Bool} {inner : Option OccurrenceId}

/-- The begin a start's firing queues: with no values and, unless the start stands as a job, with its reservation. -/
abbrev hands (sub : ElementId) (scope : ScopeOccurrenceId) (inner : Option OccurrenceId) : BeginRequest := { element := sub, scope, inner }

/-- What the lanes need of the state a handler enters in. -/
structure Ready (program : Program) (host : Occurrence) (s : State) : Prop where
  leveled : Leveled program s
  runless : s.slots.compensation.runs = []
  stands : host ∈ s.occurrences
  unowned : ∀ entry ∈ s.scopes, entry.occurrence ≠ some host.id

/-- An interrupting handler's clearing keeps them. -/
theorem Ready.handled (refs : Laws.IL.ReferencesPlaced ctx.program) {host : Occurrence} (begun : host.begun = true) (ready : Ready ctx.program host w)
    (claims : ∀ id ∈ inner.toList, Beginnable w host.scope id ∧ Unclaimed w id ∧ ∀ found ∈ w.occurrences, found.id = id → found.scope = host.scope) :
    Ready ctx.program host (handled ctx sub interrupting host inner w) := by
  unfold K5bInner.handled
  split
  rotate_left
  · exact ready
  have marked : ∀ u : State, Ready ctx.program host u → ∀ i h, Ready ctx.program host { u with interrupted := i, handledError := h } := fun u held i h =>
    ⟨⟨handling_wellFormed (interrupt_wellFormed held.leveled.1 i) h, held.leveled.2.1.queue rfl rfl rfl (.refl _) (fun _ inside => inside) rfl rfl fun _ inside => .inl inside,
      Rest.lane (s := u) ⟨rfl, rfl, rfl, fun _ => id, fun _ => id⟩ held.leveled.2.2⟩, held.runless, held.stands, held.unowned⟩
  have ops := Proofs.Step.scopesOps (program := ctx.program)
  obtain ⟨formed, stands, claims, _⟩ := Laws.Scopes.withdrawHost_keeps (scope := host.scope) ops ready.leveled.1 ready.stands begun claims
  have armed : Ready ctx.program host (w.withdrawHost host.scope) := by
    rcases withdrawHost_cases w host.scope with same | ⟨other, same⟩ <;> rw [same] at formed stands ⊢
    · exact ready
    · refine ⟨⟨formed, (placedStepAlongside ctx.program).disarm w other ready.leveled.1 (fun _ => ready.leveled.2.1) refs, ready.leveled.2.2.disarmed ready.leveled.1 other⟩, ?_, stands, ?_⟩
      · rw [disarm_def]; exact ready.runless
      · rw [disarm_def]; exact ready.unowned
  obtain ⟨formed', stands', _⟩ := ops.clear ctx.positionLe _ host inner formed stands begun claims
  have present := formed.owned.occurrenceScopes host stands
  have cleared := clearInside_cleared (le := ctx.positionLe) formed present (host.id :: inner.toList)
  have after : Ready ctx.program host ((w.withdrawHost host.scope).clearInside ctx.positionLe host.scope (host.id :: inner.toList)) := by
    refine ⟨⟨formed', armed.leveled.2.1.cleared formed present fun o inside keeps within => within.2 ?_, armed.leveled.2.2.cleared formed present⟩, ?_, stands', fun entry inside => armed.unowned entry ((cleared.scopes entry).mp inside).1⟩
    · rcases List.mem_cons.mp keeps with same | same
      · rw [nodup_map_eq formed.distinct.occurrences inside stands same]
      · exact (claims o.id same).2.2 o inside rfl
    · exact List.eq_nil_iff_forall_not_mem.mpr fun run inside => by have old := cleared.slots.runs run inside; rw [armed.runless] at old; cases old
  rw [Laws.Hooks.interruptInside_eq]
  dsimp only
  split <;> split <;> (try rw [handling_eq]) <;> (try rw [interrupt_eq]) <;> first | exact after | exact marked _ after _ _

/-- **The firing hands the sentence over**: whatever the firing of a start's item leaves queued was queued before or is `Homed`, so the begin's unit
finds it, whatever ran between. -/
theorem fired_homes (wired : Wired ctx) (refs : Laws.IL.ReferencesPlaced ctx.program) {item : OpenItem} {fired : Fired}
    (site : Site ctx v (.fire item.id fired) s) (stored : s.openItems[item.id]? = some item) (at_ : item.site = .start)
    (ran : act ctx v (.fire item.id fired) s = .ok t) : ∀ signal ∈ allSignals t, signal ∈ allSignals s ∨ Homed ctx.program signal := by
  have run := site.rest.running
  simp only [Kernel.Proofs.Concurrency.Equal.runningOf, Prod.mk.injEq] at run
  obtain ⟨_, _, _, batch, _, writes, _⟩ := run
  unfold K5bSignalled.act at ran
  cases stepped : runEnabled Registry.hooks ctx (.signal v (.fire item.id fired) v) s with
  | error e => rw [stepped] at ran; cases ran
  | ok made =>
  rw [stepped] at ran
  cases ran
  obtain ⟨_, _, next, absorbed, worked, absorbs, concluded⟩ := Laws.Step.microStep_ok (Laws.Step.runEnabled_signal stepped).2
  change dispatchSignal Registry.hooks ctx (.fire item.id fired) (taken v s) = .ok next at worked
  rw [Laws.Step.dispatchSignal_fire (state := taken v s) (item := item) stored] at worked
  have hands := K5bInner.start_homes refs (taken_formed site) (mem_itemList.mpr ⟨_, stored⟩) at_ (Laws.Step.mapError_ok.mp worked)
  have fresh : ∀ signal ∈ next.batchSignals, Homed ctx.program signal ∧ ∀ id leave writes rule, signal ≠ .complete id leave writes rule := fun signal inside =>
    (hands.signals signal inside).resolve_left fun old => by rw [show (taken v s).batchSignals = [] from batch] at old; cases old
  have same : absorbed = next := by
    rcases Laws.Step.absorb_ok absorbs with same | ⟨_, _, _, _, sole, _⟩
    · exact same
    · exact absurd rfl ((fresh _ (List.mem_of_mem_drop (by rw [sole]; exact List.mem_singleton_self _))).2 _ _ _ _)
  subst same
  have rest := conclude_rests (K5bSilent.silent wired.stage.admitted) (hands.writes.trans writes) concluded
  intro signal inside
  rcases List.mem_append.mp (rest.signals signal inside) with old | new
  · rw [hands.queued] at old
    exact .inl (allSignals_unqueue (s := s) _ (List.mem_append_left _ old))
  · exact .inr (fresh signal new).1

/-- **A begin that names an inner start keeps the level lane**: the whole unit, with the interruption, the entry and the start's begin in the scope
occurrence entered. `homed` is what its firing proved. -/
theorem handler_keeps (wired : Wired ctx) (refs : Laws.IL.ReferencesPlaced ctx.program) (plain : PlainHandler ctx sub header payload start interrupting)
    (site : Site ctx v (.begin (hands sub scope inner)) s) (runless : s.slots.compensation.runs = [])
    (homed : Homed ctx.program (.begin (hands sub scope inner))) (placed : PlacedLane ctx.program s) (lane : LevelLane ctx.program s)
    (ran : act ctx v (.begin (hands sub scope inner)) s = .ok t) : LevelLane ctx.program t := by
  have run := site.rest.running
  simp only [Kernel.Proofs.Concurrency.Equal.runningOf, Prod.mk.injEq] at run
  obtain ⟨_, _, _, batch, _, writes, draft⟩ := run
  have formedU : WellFormed ctx.program { s with issuing := v, issueNext := 0 } := enterUnit_wellFormed site.rest.formed site.unrun fun index => by
    cases found : s.issued[Issue.fresh s.issuing index]? with
    | none => rfl
    | some slot => have := site.rest.formed.issuer.below index slot found; omega
  have placedU : PlacedLane ctx.program { s with issuing := v, issueNext := 0 } := placed.queue rfl rfl rfl (.refl _) (fun _ inside => inside) rfl rfl fun _ inside => .inl inside
  have formed0 : WellFormed ctx.program (taken v s) := taken_formed site
  have placed0 : PlacedLane ctx.program (taken v s) := (placedStepAlongside ctx.program).unqueue _ v formedU (fun _ => placedU) refs
  have lane0 : LevelLane ctx.program (taken v s) := Rest.lane (s := s) ⟨rfl, rfl, rfl, fun _ => id, fun signal inside => allSignals_unqueue (s := s) _ inside⟩ lane
  have admitted : Laws.Step.Admitted (taken v s) (hands sub scope inner) := admitted_signal formedU (unit := v) site.queued
  have lies : BeginLies ctx.program (taken v s) (hands sub scope inner) := (lane.begins _ (.inl (mem_allSignals_of site.queued))).under fun _ inside _ => inside
  unfold K5bSignalled.act at ran
  cases stepped : runEnabled Registry.hooks ctx (.signal v (.begin (hands sub scope inner)) v) s with
  | error e => rw [stepped] at ran; cases ran
  | ok made =>
  rw [stepped] at ran
  cases ran
  obtain ⟨key, final⟩ := made
  obtain ⟨_, _, next, absorbed, worked, absorbs, concluded⟩ := Laws.Step.microStep_ok (Laws.Step.runEnabled_signal stepped).2
  change dispatchSignal Registry.hooks ctx (.begin (hands sub scope inner)) (taken v s) = .ok next at worked
  cases Laws.Step.dispatchSignal_ok worked with
  | onBegin began =>
  have stands : Laws.Step.ScopeStands (taken v s) scope := Laws.Step.begin_scope began
  obtain ⟨type_, begun, host, _, made, dispatched⟩ := Laws.Step.begin_ok began
  have unlooped : roleOf ctx.program (hands sub scope inner) ≠ .multiInstanceBody := fun body => by
    have loops := (Laws.Step.roleOf_body.mp body).1
    simp [plain.declared, Laws.IL.envelope?_scope, plain.single] at loops
  have formed1 := begin_wellFormed formed0 (hands sub scope inner) (roleOf ctx.program (hands sub scope inner)) type_ stands.mem admitted.2.1 (fun event => .inl (Laws.Step.roleOf_event event)) (fun body => absurd body unlooped) admitted.2.2.2.1
  have placed1 := placed0.begun (role := roleOf ctx.program (hands sub scope inner)) (sourceType := type_) refs formed0 stands admitted
    (.inr ⟨_, ⟨formedU, fun _ => placedU⟩, .inl ⟨v, site.queued, rfl⟩, fun _ _ no => by cases no⟩)
  have lane1 := lane0.begunAt (role := roleOf ctx.program (hands sub scope inner)) (sourceType := type_) formed0 stands admitted (fun body => absurd body unlooped) lies
  have unowned := begin_unowned formed0 (hands sub scope inner) (roleOf ctx.program (hands sub scope inner)) type_ stands.mem admitted.2.1
  have begins := beginOccurrence_begins (state := taken v s) (hands sub scope inner) (fun _ => formed0.distinct.occurrencesKeyed) (roleOf ctx.program (hands sub scope inner)) type_
  have claims := begins.entry formed0.issuer stands.mem admitted.1 admitted.2.1 admitted.2.2.1 admitted.2.2.2.2
  have mem := beginOccurrence_mem (taken v s) (hands sub scope inner) (roleOf ctx.program (hands sub scope inner)) type_
  have isBegun := begins.isBegun
  have shape : ((taken v s).beginOccurrence (hands sub scope inner) (roleOf ctx.program (hands sub scope inner)) type_).2.element = sub ∧
      ((taken v s).beginOccurrence (hands sub scope inner) (roleOf ctx.program (hands sub scope inner)) type_).2.scope = scope ∧
      ((taken v s).beginOccurrence (hands sub scope inner) (roleOf ctx.program (hands sub scope inner)) type_).2.incoming = none ∧
      ((taken v s).beginOccurrence (hands sub scope inner) (roleOf ctx.program (hands sub scope inner)) type_).1.writes = [] ∧
      ((taken v s).beginOccurrence (hands sub scope inner) (roleOf ctx.program (hands sub scope inner)) type_).1.draft.offered = 0 ∧
      ((taken v s).beginOccurrence (hands sub scope inner) (roleOf ctx.program (hands sub scope inner)) type_).1.batchSignals = [] ∧
      ((taken v s).beginOccurrence (hands sub scope inner) (roleOf ctx.program (hands sub scope inner)) type_).1.slots.compensation.runs = [] := by
    rw [beginOccurrence_eq rfl]
    exact ⟨rfl, rfl, rfl, writes, by simp [taken, draft], batch, runless⟩
  rw [made] at formed1 placed1 lane1 unowned claims mem isBegun shape
  dsimp only at formed1 placed1 lane1 unowned claims mem isBegun shape
  obtain ⟨element, at_, unflowed, quiet, offered, unbatched, uncompensated⟩ := shape
  have ready : Ready ctx.program host (handled ctx sub interrupting host inner begun) :=
    Ready.handled refs isBegun ⟨⟨formed1, placed1, lane1⟩, uncompensated, mem.1, unowned⟩ claims
  have entered := K5bInner.handler_dispatches wired plain element unflowed quiet offered dispatched
  have batched : (handled ctx sub interrupting host inner begun).batchSignals = [] ∧ (handled ctx sub interrupting host inner begun).writes = [] := by
    refine ⟨?_, (K5bInner.handled_quiet interrupting host inner begun).1.trans quiet⟩
    unfold K5bInner.handled
    split
    · exact (K5bInner.interrupt_quiet _ _ begun).2.2.1.trans unbatched
    · exact unbatched
  generalize handled ctx sub interrupting host inner begun = l at *
  have present := ready.leveled.1.owned.occurrenceScopes host ready.stands
  have formed2 : WellFormed ctx.program (l.enterScope sub host.scope [] (some host.id)).1 :=
    enterScope_wellFormed ready.leveled.1 sub present [] fun id named => by cases named; exact ⟨host, ready.stands, rfl, isBegun, rfl⟩
  have lane2 : LevelLane ctx.program (l.enterScope sub host.scope [] (some host.id)).1 :=
    ready.leveled.2.2.enteredScope ready.leveled.1 ready.leveled.2.1 ready.runless present (.inl ⟨host, ready.stands, rfl, isBegun, element, rfl, ready.unowned⟩) []
  have own : ∀ holder ∈ (l.enterScope sub host.scope [] (some host.id)).1.scopes, holder.id = room sub host l → holder.element = some sub ∧ holder.calledInstance = none := by
    intro holder inside named
    obtain ⟨entry, there, id_, facts⟩ : ∃ entry ∈ (l.enterScope sub host.scope [] (some host.id)).1.scopes, entry.id = room sub host l ∧ entry.element = some sub ∧ entry.calledInstance = none := by
      rw [enterScope_eq]
      exact ⟨_, by rw [scopes_eq]; exact mem_scopeList.mpr ⟨_, Std.ExtTreeMap.getElem?_insert_self⟩, rfl, rfl, rfl⟩
    rw [nodup_map_eq formed2.distinct.scopes inside there (named.trans id_.symm)]
    exact facts
  have near : ∀ id, ilParent ctx.program id = some sub → LiesAt ctx.program (l.enterScope sub host.scope [] (some host.id)).1 .flow id (room sub host l) := fun id parent =>
    OnLevel.lies fun holder inside named => .inl (by
      obtain ⟨element, uncalled⟩ := own holder inside named
      unfold OfLevel scopeLevel
      rw [parent, element, uncalled]; rfl)
  have kept : LevelLane ctx.program next := by
    rw [entered]
    refine lane2.signalled formed2 (.ofBegin ⟨near start ?_, fun id named => near id.element (homed _ rfl id named)⟩)
    obtain ⟨child, inside, same⟩ := Laws.Scopes.innerStart?_child plain.starts
    rw [← same, ilParent_member refs (Laws.IL.mem_children inside), Laws.IL.children_parent inside]
  have queued : next.batchSignals = [.begin { element := start, scope := room sub host l, reserved := inner }] ∧ next.writes = [] := by
    rw [entered, signal_eq, enterScope_eq]
    exact ⟨by rw [batched.1]; rfl, batched.2⟩
  have same : absorbed = next := by
    rcases Laws.Step.absorb_ok absorbs with same | ⟨_, _, _, _, sole, _⟩
    · exact same
    · have inside := List.mem_of_mem_drop (List.mem_of_mem_drop (i := 0) (by rw [List.drop_zero, sole]; exact List.mem_singleton_self _))
      rw [queued.1] at inside
      cases List.mem_singleton.mp inside
  subst same
  have rest := conclude_rests (K5bSilent.silent wired.stage.admitted) queued.2 concluded
  exact Rest.lane ⟨rest.scopes, rest.records, rest.runs, rest.tokens, rest.signals⟩ kept

end K5bHomed
