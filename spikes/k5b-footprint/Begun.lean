module

public import Removes
public import Works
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
import all Kernel.Feature.Work
import all Kernel.Laws.Step

/-! # Spike (K5b, repricing): a queued begin exchanges with the other stretch's pending firing

The unit an embedded Scope without a start Event queues for each of its children: it begins a User Task. The task is the plain one, without
boundaries, mappings, a frame of its own, timeouts or a loop. -/

@[expose] public section

namespace K5bBegun

open Kernel Kernel.Step Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bOffered K5bUnit K5bSignalled K5bStages K5bPlain K5bWaking K5bWipes K5bBreaks K5bFires K5bDisarms K5bInterrupts K5bFired K5bCarried
open Kernel.Laws.State hiding ordered HangsOn Fired
open Kernel.State (atOrBelow below)
open K5bAccuracy (Wired)
open K5bMixed (Mixed MixedStep)

local instance : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t u : State} {v w : UnitKey} {task : ElementId} {scope : ScopeOccurrenceId} {header : Header} {payload : ActivityPayload} {work : UserWork}
  {item : OpenItem} {fired : Fired} {host : OccurrenceId} {type_ : String}

/-- A User Task whose begin opens its item and nothing else. -/
structure PlainTask (ctx : Ctx) (task : ElementId) (header : Header) (payload : ActivityPayload) (work : UserWork) : Prop where
  declared : ctx.program.element? task = some (.activity header payload)
  user : payload.work = .user work
  unmapped : payload.envelope.inputs = []
  unframed : ctx.program.framesElement (.activity header payload) = false
  unbound : payload.envelope.boundaries = []
  single : payload.envelope.multiInstance = none
  untimed : work.timeouts = []

/-- What the Scope queues for its child. -/
abbrev asks (task : ElementId) (scope : ScopeOccurrenceId) : BeginRequest := { element := task, scope }

/-- The occurrence the begin makes. -/
abbrev made (v : UnitKey) (task : ElementId) (scope : ScopeOccurrenceId) : Occurrence :=
  ⟨⟨scope, task, .fresh v 0⟩, task, scope, .fresh v 1, .fresh v 0, .element, .flow, none, true, none⟩

/-- The state with it begun. -/
def begun (task : ElementId) (scope : ScopeOccurrenceId) (type_ : String) (u : State) : State := (u.beginOccurrence (asks task scope) .element type_).1

/-- What the unit starts from. -/
structure BeginStart (ctx : Ctx) (v : UnitKey) (task : ElementId) (scope : ScopeOccurrenceId) (s : State) : Prop where
  site : Site ctx v (.begin (asks task scope)) s
  stands : scope ∈ s.scopeMap
  bound : VarsBound s
  runless : s.slots.compensation.runMap = ∅

/-- What its body runs in: such a state, its signal taken. -/
def Opened (ctx : Ctx) (v : UnitKey) (task : ElementId) (scope : ScopeOccurrenceId) (t : State) : Prop := ∃ s, BeginStart ctx v task scope s ∧ t = taken v s

theorem begun_shape (issuing : t.issuing = v) (next : t.issueNext = 0) (absent : t.occurrenceMap[(⟨scope, task, .fresh v 0⟩ : OccurrenceId)]? = none) : begun task scope type_ t = { t with
    issued := (t.issued.insert (.fresh v 0) (.occurrence ⟨scope, task⟩)).insert (.fresh v 1) (.activation ⟨t.instanceOf scope, task, .element⟩)
    issueNext := 2, occurrenceMap := t.occurrenceMap.insert ⟨scope, task, .fresh v 0⟩ (made v task scope)
    busyCount := t.busyPut (made v task scope), idled := idleReport t.idled v [], reporting := t.reachReported [] [⟨scope, task, .fresh v 0⟩]
    refs := t.refs.insert ⟨t.instanceOf scope, task, .fresh v 1, .element⟩ ⟨scope, task, .fresh v 0⟩
    draft := { t.draft with started := t.draft.started ++ [{ occurrence := ⟨t.instanceOf scope, task, .fresh v 1, .element⟩, parent := t.parentKey scope, sourceType := type_ }] } } := by
  rw [begun, beginOccurrence_eq rfl]
  simp only [home?_flow, Option.getD_none, keyOf_eq, key, State.refsErase, State.idlePut, issuing, next, absent, Option.toList_none, List.flatMap_nil, Nat.zero_add]

theorem begun_occurrence (issuing : t.issuing = v) (next : t.issueNext = 0) : t.beginOccurrence (asks task scope) .element type_ = (begun task scope type_ t, made v task scope) := by
  rw [begun, beginOccurrence_eq rfl]; simp [issuing, next]

/-! ## The begin alone -/

theorem Opened.formed (at_ : Opened ctx v task scope t) : WellFormed ctx.program t := by obtain ⟨s, start, rfl⟩ := at_; exact taken_formed start.site

theorem BeginStart.untabled (unseeded : v ≠ .ofRoot .seed) (start : BeginStart ctx v task scope s) : Untabled v s := by
  have run := start.site.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  exact untabled_of start.site.rest.formed run.1 start.site.unrun unseeded

theorem Opened.absent (unseeded : v ≠ .ofRoot .seed) (at_ : Opened ctx v task scope t) : t.occurrenceMap[(⟨scope, task, .fresh v 0⟩ : OccurrenceId)]? = none := by
  obtain ⟨s, start, rfl⟩ := at_
  show s.occurrenceMap[(⟨scope, task, .fresh v 0⟩ : OccurrenceId)]? = none
  exact of_new start.site.rest.formed (start.untabled unseeded) ⟨0, rfl⟩

/-- **A begin is local**: it writes only what its unit owns. -/
theorem begun_local (unseeded : v ≠ .ofRoot .seed) (at_ : Opened ctx v task scope t) :
    Runs (Opened ctx v task scope) (fun u => .ok (begun task scope type_ u, ())) ⟨OpenReads v scope t, Owns v⟩ t := by
  refine Runs.mk (LocalAt.step (fun _ owned _ => .own owned) fun t' at' agree => ⟨rfl, fun c => ?_⟩) fun _ _ _ e ran => by cases ran
  have absent := at_.absent unseeded
  have absent' := at'.absent unseeded
  have run := agree _ (.own .running)
  simp only [Cell.Agree, runningOf, Prod.mk.injEq] at run
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := run
  have issuing : t.issuing = v ∧ t.issueNext = 0 := by obtain ⟨s, _, rfl⟩ := at_; exact ⟨rfl, rfl⟩
  have issuing' : t'.issuing = v ∧ t'.issueNext = 0 := by obtain ⟨s, _, rfl⟩ := at'; exact ⟨rfl, rfl⟩
  have report := agree _ (.own .idled)
  have place := instanceOf_seen (base := scope) (fun c seen => by cases seen with | scope above => exact agree _ (.placed (.scope above))) (agree _ (.placed .instanceId))
  have parent := parentKey_seen (base := scope) fun c placed => agree c (.placed placed)
  rw [begun_shape issuing.1 issuing.2 absent, begun_shape issuing'.1 issuing'.2 absent']
  simp only [place, parent]
  cases c
  case running => exact .inl ⟨.running, fun _ => by simp [Cell.Agree, runningOf, r1, r3, r4, r5, r6, r7]⟩
  case record id =>
    by_cases same : (⟨scope, task, .fresh v 0⟩ : OccurrenceId) = id
    · subst same; exact .inl ⟨.record ⟨0, rfl⟩, fun _ => by simp [Cell.Agree]⟩
    · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, Std.ExtTreeMap.getElem?_insert, same]
  case ref key =>
    by_cases same : (⟨t.instanceOf scope, task, .fresh v 1, .element⟩ : OccurrenceKey) = key
    · subst same; exact .inl ⟨.ref ⟨1, rfl⟩, fun _ => by simp [Cell.Agree]⟩
    · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, Std.ExtTreeMap.getElem?_insert, same]
  case issued issue =>
    by_cases one : Issue.fresh v 1 = issue
    · subst one; exact .inl ⟨.issued ⟨1, rfl⟩, fun _ => by simp [Cell.Agree]⟩
    · by_cases two : Issue.fresh v 0 = issue
      · subst two; exact .inl ⟨.issued ⟨0, rfl⟩, fun _ => by simp only [Cell.Agree, Std.ExtTreeMap.getElem?_insert, Std.ReflCmp.compare_self, ite_true]⟩
      · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, Std.ExtTreeMap.getElem?_insert, one, two]
  case idled key =>
    by_cases same : v = key
    · subst same; exact .inl ⟨.idled, fun _ => idleReport_congr _ report⟩
    · exact .inr ⟨idleReport_other _ _ same, idleReport_other _ _ same⟩
  all_goals exact .inr ⟨by simp [Cell.Agree, seatIn], by simp [Cell.Agree, seatIn]⟩

/-! ## What the task's behaviour finds -/

/-- The parts of the state the begin leaves alone. -/
theorem begun_same (issuing : t.issuing = v) (next : t.issueNext = 0) (absent : t.occurrenceMap[(⟨scope, task, .fresh v 0⟩ : OccurrenceId)]? = none) :
    (begun task scope type_ t).scopeMap = t.scopeMap ∧ (begun task scope type_ t).owners = t.owners ∧ (begun task scope type_ t).openItems = t.openItems ∧ (begun task scope type_ t).variables = t.variables ∧
      (begun task scope type_ t).slots = t.slots ∧ (begun task scope type_ t).queuedTokens = t.queuedTokens ∧ (begun task scope type_ t).batchSignals = t.batchSignals ∧
      (begun task scope type_ t).batchTokens = t.batchTokens ∧ (begun task scope type_ t).batchIntents = t.batchIntents ∧ (begun task scope type_ t).writes = t.writes ∧ (begun task scope type_ t).issuing = v ∧
      (begun task scope type_ t).draft.cancelled = t.draft.cancelled ∧ (begun task scope type_ t).occurrenceMap = t.occurrenceMap.insert ⟨scope, task, .fresh v 0⟩ (made v task scope) ∧
      (begun task scope type_ t).instanceId = t.instanceId := by
  rw [begun_shape issuing next absent]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, issuing, rfl, rfl, rfl⟩

theorem begun_formed (at_ : Opened ctx v task scope t) : WellFormed ctx.program (begun task scope type_ t) := by
  have formed := at_.formed
  refine begin_wellFormed formed (asks task scope) .element type_ ?_ (fun id inside => by cases inside) (fun _ => .inl rfl) (fun no => by cases no) ⟨?_, fun no => by cases no⟩
  · obtain ⟨s, start, rfl⟩ := at_
    obtain ⟨entry, found⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp start.stands)
    exact List.mem_map.mpr ⟨entry, by rw [scopes_eq]; exact mem_scopeList.mpr ⟨_, found⟩, formed.distinct.scopesKeyed _ _ found⟩
  · exact ⟨fun _ no => (by simp at no), fun _ no => (by simp at no)⟩

/-- What the behaviour runs in. -/
def Behaves (ctx : Ctx) (v : UnitKey) (task : ElementId) (scope : ScopeOccurrenceId) (type_ : String) (t : State) : Prop := ∃ u, Opened ctx v task scope u ∧ t = begun task scope type_ u

theorem Behaves.behaving (unseeded : v ≠ .ofRoot .seed) (at_ : Behaves ctx v task scope type_ t) : K5bWorks.Behaving v (made v task scope) t := by
  obtain ⟨_, ⟨s, start, rfl⟩, rfl⟩ := at_
  have opened : Opened ctx v task scope (taken v s) := ⟨s, start, rfl⟩
  have formed := start.site.rest.formed
  have run := start.site.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  have absent := opened.absent unseeded
  have gone : s.occurrenceMap[(⟨scope, task, .fresh v 0⟩ : OccurrenceId)]? = none := absent
  obtain ⟨scopes, owners, items, variables, slots, _, signals, _, intents, _, issuing, cancelled, records, _⟩ := begun_same (type_ := type_) rfl rfl absent
  have unowned : ∀ x, x ∉ (begun task scope type_ (taken v s)).owners.getD (made v task scope).id ∅ := fun x inside => by
    rw [owners] at inside
    have owner := (formed.owners.members _ _).mp inside
    unfold ownerIn at owner
    obtain ⟨entry, found, named⟩ := Option.bind_eq_some_iff.mp owner
    exact absurd named (Kernel.Proofs.Concurrency.ownerless formed gone entry (mem_scopeList.mpr ⟨_, found⟩))
  refine ⟨⟨⟨issuing, by rw [records]; exact Std.ExtTreeMap.getElem?_insert_self⟩, signals.trans run.2.2.2.1, intents.trans run.2.2.2.2.1, cancelled.trans (by show s.draft.cancelled = []; rw [run.2.2.2.2.2.2])⟩, fun x inside => absurd inside (unowned x), fun index => ?_,
    Sound.congr (Sound.of formed start.bound) scopes variables, fun no => by cases no⟩
  rw [items]
  show s.openItems[_]? = none
  cases found : s.openItems[(⟨(made v task scope).id, .wait, .fresh v index⟩ : ItemKey)]? with
  | none => rfl
  | some i => exact absurd ⟨index, rfl⟩ (item_old formed (start.untabled unseeded) found)

/-! ## The signal's work -/

/-- What the behaviour does: it opens the task's item. -/
def behaves (ctx : Ctx) (v : UnitKey) (task : ElementId) (scope : ScopeOccurrenceId) (header : Header) (payload : ActivityPayload) : State → Outcome :=
  Registry.hooks.behaveActivity ctx header payload (made v task scope) [] (State.initial "" [])

theorem dispatch_begin (wired : Wired ctx) (plain : PlainTask ctx task header payload work) (typed : ctx.program.sourceType? task = some type_) (at_ : Opened ctx v task scope u) :
    dispatchSignal Registry.hooks ctx (.begin (asks task scope)) u = (behaves ctx v task scope header payload (begun task scope type_ u)).mapError (locate (some task)) := by
  obtain ⟨s, start, rfl⟩ := at_
  have opened : Opened ctx v task scope (taken v s) := ⟨s, start, rfl⟩
  have formed := start.site.rest.formed
  have stands : (taken v s).scopeOf? scope ≠ none := by
    obtain ⟨entry, found⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp start.stands)
    have : (taken v s).scopeOf? scope = some entry := by simp [State.scopeOf?, taken, found, Option.filter, formed.distinct.scopesKeyed _ _ found]
    rw [this]; simp
  have standing : (taken v s).stands scope = true := by unfold State.stands; cases found : (taken v s).scopeOf? scope with | none => exact absurd found stands | some _ => rfl
  have role : roleOf ctx.program (asks task scope) = .element := by unfold roleOf; simp [plain.declared, Element.envelope?, plain.single, Continuation.body?]
  have loops : bodyLoop? (.activity header payload) (made v task scope) = none := by unfold bodyLoop?; simp
  have unlistened := K5bSilent.silent wired.stage.admitted
  have deferred_ := fun a b => Laws.Step.deferred_unmarked (K5bThrown.unmarked wired) a b
  have made_ := begun_occurrence (type_ := type_) (task := task) (scope := scope) (t := taken v s) (v := v) rfl rfl
  have run : begin Registry.hooks ctx (asks task scope) (taken v s) = behaves ctx v task scope header payload (begun task scope type_ (taken v s)) := by
    unfold begin
    simp only [typed, requireScope, standing, ite_true, role, made_, deferred_, bind, Except.bind]
    unfold dispatch runStages entryOf
    simp only [plain.declared, loops, List.isEmpty_nil, ite_true]
    have member : Element.activity header payload ∈ ctx.program.elements := List.mem_of_find?_eq_some plain.declared
    have bare : work.properties = [] := Laws.AdmissionRegistry.unpropertied_of_admit wired.stage.admitted member plain.user
    have picked : ∀ c, ctx.evaluateMappings c [] = .ok (some []) := fun _ => by
      unfold Ctx.evaluateMappings Ctx.evaluateMappingsWith
      simp only [bind, Except.bind, List.foldlM_nil, pure, Except.pure, ↓reduceIte, Except.ok.injEq, Option.some.injEq]
      exact List.eq_nil_of_length_eq_zero (by unfold lastWrites; rw [List.length_mergeSort]; rfl)
    have same : ∀ o : Occurrence, Feature.Work.enterLocal ctx.program header payload [] o (begun task scope type_ (taken v s)) = begun task scope type_ (taken v s) := fun o => by
      unfold Feature.Work.enterLocal
      rw [plain.unframed]; simp [Feature.Work.instanceFrames, plain.single, Laws.Work.enterInputs_eq]
    unfold activityEntry
    rw [Laws.Registry.hooks_enterActivity]
    unfold Feature.Work.enterActivity
    simp only [plain.user, Work.user?, Work.call?, Option.map_some, Option.getD_some, bare, List.isEmpty_nil, ite_true, plain.unmapped, picked, same, bind, Except.bind, Option.any_none, Bool.false_eq_true, ite_false]
    unfold afterEntry openStage opensBoundaries behaves
    simp only [plain.unbound, List.isEmpty_nil, Bool.not_true, Bool.false_and, Bool.not_false, Option.isNone_none, Bool.true_and, ite_true, unlistened.listen, Laws.Registry.hooks_openTimers, Feature.Work.openTimers, plain.user, Work.user?, Option.map_some, Option.getD_some, plain.untimed,
      List.foldlM_nil, pure, Except.pure, bind, Except.bind]
    rw [ite_eq_right (by decide +kernel), ite_eq_left (by decide +kernel), Laws.Registry.hooks_behaveActivity]
    unfold Feature.Work.behaveActivity
    simp only [plain.user]
  have unscoped : stale (taken v s) (signalWork Registry.hooks ctx (.begin (asks task scope))) = false := by simp [stale, signalWork, standing, beginActs, Continuation.body?]
  have ungone : gone (taken v s) (signalWork Registry.hooks ctx (.begin (asks task scope))) = none := by simp [gone, signalWork, beginActs, Continuation.body?]
  unfold dispatchSignal SignalWork.perform
  rw [unscoped, ungone]
  simp only [Bool.false_eq_true, ite_false]
  show (begin Registry.hooks ctx (asks task scope) (taken v s)).mapError (locate (some task)) = _
  rw [run]

/-- The behaviour opens an item for a User Task and nothing else. -/
theorem behaves_opens (plain : PlainTask ctx task header payload work) (ran : behaves ctx v task scope header payload u = .ok t) : ∃ detail, t = u.openItem (.userTask detail) (made v task scope) := by
  unfold behaves at ran
  rw [Laws.Registry.hooks_behaveActivity] at ran
  unfold Feature.Work.behaveActivity at ran
  simp only [plain.user, bind, Except.bind] at ran
  split at ran
  · cases ran
  · cases ran; exact ⟨_, rfl⟩

/-! ## Its cells -/

/-- What the begin reads: its own cells, the place it begins at, the names its fields read there. -/
inductive TaskReads (ctx : Ctx) (v : UnitKey) (owner : Element) (scope : ScopeOccurrenceId) (s : State) : Cell → Prop where
  | own {c} : Owns v c → TaskReads ctx v owner scope s c
  | clock : TaskReads ctx v owner scope s .clock
  | placed {c} : Placed s scope c → TaskReads ctx v owner scope s c
  | binding {x name} : Above scope x → Laws.IL.Holds (beginReads ctx.program owner) name → TaskReads ctx v owner scope s (.binding x name)

/-- What it writes: its own cells, and each scan its item enters. -/
inductive TaskWrites (v : UnitKey) (task : ElementId) (scope : ScopeOccurrenceId) : Cell → Prop where
  | own {c} : Owns v c → TaskWrites v task scope c
  | scanned {p} {item : OpenItem} : item.id.occurrence = ⟨scope, task, .fresh v 0⟩ → item.element = task → item.site = .wait →
      (∃ detail suspended, item.kind = (OpenKind.userTask detail).created suspended task) → p item = true → TaskWrites v task scope (.itemsWhere p)

def taskCells (ctx : Ctx) (v : UnitKey) (owner : Element) (task : ElementId) (scope : ScopeOccurrenceId) (s : State) : Foot := ⟨TaskReads ctx v owner scope s, TaskWrites v task scope⟩

theorem task_covers {owner : Element} (c : Cell) (written : (taskCells ctx v owner task scope s).writes c) (keyed : ¬ c.Scan) : (taskCells ctx v owner task scope s).reads c := by
  cases written with
  | own owned => exact .own owned
  | scanned => exact absurd trivial keyed

theorem Opened.numbered (at_ : Opened ctx v task scope t) : t.issuing = v ∧ t.issueNext = 0 := by obtain ⟨s, _, rfl⟩ := at_; exact ⟨rfl, rfl⟩

/-- The place names the same cells before the signal is taken and after the begin. -/
theorem placed_begun (unseeded : v ≠ .ofRoot .seed) (start : BeginStart ctx v task scope s) {c : Cell} (placed : Placed (begun task scope type_ (taken v s)) scope c) : Placed s scope c := by
  have opened : Opened ctx v task scope (taken v s) := ⟨s, start, rfl⟩
  obtain ⟨scopes, _, _, _, _, _, _, _, _, _, _, _, records, _⟩ := begun_same (t := taken v s) (v := v) (type_ := type_) rfl rfl (opened.absent unseeded)
  have gone : (taken v s).occurrenceMap[(⟨scope, task, .fresh v 0⟩ : OccurrenceId)]? = none := opened.absent unseeded
  refine placed.congr (s := s) scopes fun x entry o owner found owned stands => ?_
  rw [records, Std.ExtTreeMap.getElem?_insert] at stands
  split at stands
  · rename_i same
    rw [Std.LawfulEqCmp.eq_of_compare same] at gone
    exact absurd owned (Kernel.Proofs.Concurrency.ownerless start.site.rest.formed gone entry (mem_scopeList.mpr ⟨_, found⟩))
  · exact stands

/-- **The signal's work runs in the cells it names.** -/
theorem body_runs (wired : Wired ctx) (unseeded : v ≠ .ofRoot .seed) (plain : PlainTask ctx task header payload work) (typed : ctx.program.sourceType? task = some type_) (start : BeginStart ctx v task scope s) :
    Runs (Opened ctx v task scope) (lift (dispatchSignal Registry.hooks ctx (.begin (asks task scope)))) (taskCells ctx v (.activity header payload) task scope s) (taken v s) := by
  have opened : Opened ctx v task scope (taken v s) := ⟨s, start, rfl⟩
  refine Runs.relabel (g := andThen (fun u => .ok (begun task scope type_ u, ())) fun _ => lift (behaves ctx v task scope header payload)) ?_ opened fun u at_ => ⟨locate (some task), ?_⟩
  · refine Runs.next (Then := Behaves ctx v task scope type_) task_covers ((begun_local (type_ := type_) unseeded opened).widen (fun c read => ?_) (fun c => .own) task_covers) opened ?_ fun u t _ held _ ran => by cases ran; exact ⟨u, held, rfl⟩
    · cases read with
      | own owned => exact .own owned
      | placed placed => exact .placed (placed.congr (s := s) (t := taken v s) rfl fun _ _ _ _ _ _ found => found)
    · intro t _ ran
      cases ran
      have behaves_ : Behaves ctx v task scope type_ (begun task scope type_ (taken v s)) := ⟨_, opened, rfl⟩
      have runs := K5bWorks.behaveActivity_runs (owner := .activity header payload) wired rfl (by rw [plain.user]; rfl) [] (State.initial "" []) (behaves_.behaving unseeded)
      refine (runs.on behaves_ (fun _ held => held.behaving unseeded) fun _ _ => rfl).widen (fun c read => ?_) (fun c written => ?_) task_covers
      · rcases read with (read | rfl) | ⟨does, picked, read⟩
        · cases read with
          | own owned => exact .own owned
          | clock => exact .clock
          | scope above => exact .placed (.scope above)
          | binding above held => exact .binding above held
          | host hosted => subst hosted; exact .own (.owners ⟨0, rfl⟩)
        · exact .placed .instanceId
        · unfold K5bWorks.doing at picked
          simp only [plain.user] at picked
          cases detail : Feature.Work.userTaskDetail ctx (K5bWorks.inner ctx (made v task scope) (begun task scope type_ (taken v s))) work [] <;> rw [detail] at picked <;> cases picked
          cases read with
          | own owned => exact .own owned
          | placed placed => exact .placed (placed_begun unseeded start placed)
          | suspension above => exact .placed (.calls above)
          | source read =>
            cases read with
            | clock => exact .clock
            | seen read => cases read with
              | scope above => exact .placed (.scope above)
              | binding _ held => simp [Laws.IL.Holds] at held
      · obtain ⟨does, picked, written⟩ := written
        unfold K5bWorks.doing at picked
        simp only [plain.user] at picked
        cases detail : Feature.Work.userTaskDetail ctx (K5bWorks.inner ctx (made v task scope) (begun task scope type_ (taken v s))) work [] <;> rw [detail] at picked <;> cases picked
        cases written with
        | own owned => exact .own owned
        | scanned anchored name site made hit =>
          obtain ⟨_, suspended, rfl, made⟩ := made
          exact .scanned anchored name site ⟨_, suspended, made⟩ hit
  · unfold lift andThen
    dsimp only
    rw [dispatch_begin wired plain typed at_]
    cases behaves ctx v task scope header payload (begun task scope type_ u) <;> rfl

/-! ## The whole unit -/

theorem begin_works (wired : Wired ctx) (unseeded : v ≠ .ofRoot .seed) (plain : PlainTask ctx task header payload work) (typed : ctx.program.sourceType? task = some type_) :
    Works ctx v (.begin (asks task scope)) (Opened ctx v task scope) (fun _ => True) [] where
  leaves u t opened ran := by
    rw [dispatch_begin wired plain typed opened] at ran
    cases made : behaves ctx v task scope header payload (begun task scope type_ u) with
    | error e => rw [made] at ran; cases ran
    | ok t' =>
      rw [made] at ran; cases ran
      obtain ⟨detail, rfl⟩ := behaves_opens plain made
      obtain ⟨issuing, next⟩ := opened.numbered
      obtain ⟨_, _, _, _, _, _, signals, tokens, intents, writes, issued, _, _, _⟩ := begun_same (type_ := type_) issuing next (opened.absent unseeded)
      obtain ⟨s, start, rfl⟩ := opened
      have run := start.site.rest.running
      simp only [runningOf, Prod.mk.injEq] at run
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, trivial⟩
      all_goals simp only [openItem_eq, putItem_eq]
      · exact signals.trans run.2.2.2.1
      · exact tokens.trans run.2.2.1
      · exact intents.trans run.2.2.2.2.1
      · exact writes.trans run.2.2.2.2.2.1
      · exact issued
  lone t left := by unfold absorb; rw [left.signals]; rfl
  journals _ _ _ _ _ _ := trivial
  ungrouped := ⟨fun _ _ _ inside => (by cases inside), fun _ => rfl⟩

/-- The cells the begin's unit touches. -/
def beginCells (ctx : Ctx) (v : UnitKey) (owner : Element) (task : ElementId) (scope : ScopeOccurrenceId) (s : State) : Foot := around v (taskCells ctx v owner task scope s)

/-- **A queued begin, end to end.** -/
theorem begin_held (wired : Wired ctx) (unseeded : v ≠ .ofRoot .seed) (plain : PlainTask ctx task header payload work) (typed : ctx.program.sourceType? task = some type_) (start : BeginStart ctx v task scope s) :
    Runs (BeginStart ctx v task scope) (lift (act ctx v (.begin (asks task scope)))) (beginCells ctx v (.activity header payload) task scope s) s :=
  signal_unit wired unseeded task_covers (fun u start => ⟨start.site, u, start, rfl⟩) start (body_runs wired unseeded plain typed start) (begin_works wired unseeded plain typed)

/-! ## Apart from the pending firing -/

/-- What the begin does at its place: it reads the names the task's fields read, and opens what hangs on the task. -/
def beginEffect (ctx : Ctx) (owner : Element) (task : ElementId) (scope : ScopeOccurrenceId) : Effect where
  opens thing := thing = .subscriptions owner.header.id
  uses _ := False
  ends _ := False
  reads cell := Laws.IL.Holds (beginReads ctx.program owner) cell.2
  writes _ := False
  removes _ := False
  places := (· = ⟨scope, task⟩)

/-- What each of the two is known by at the state both are offered at. -/
structure Beside (ctx : Ctx) (v : UnitKey) (task : ElementId) (scope : ScopeOccurrenceId) (w : UnitKey) (item : OpenItem) (fired : Fired) (host : OccurrenceId) (s : State) : Prop where
  unseeded : v ≠ .ofRoot .seed
  start : BeginStart ctx v task scope s
  untokened : s.queuedTokens[v]? = none
  firing : Firing ctx w item fired host
  ready : Ready ctx w item fired host s
  /-- The child begins outside what the firing withdraws. -/
  outside : ∀ y ∈ s.owners.getD host ∅, ¬ Above scope y
  unrelated : Unrelated v w

theorem begin_told (wired : Wired ctx) (plain : PlainTask ctx task header payload work) (start : BeginStart ctx v task scope s) :
    Told (conditionReads ctx) ctx.program v s (beginEffect ctx (.activity header payload) task scope) (beginCells ctx v (.activity header payload) task scope s) := by
  have named : task = header.id := (Laws.IL.element?_header plain.declared).symm
  refine ⟨fun c written => ?_, fun c read => ?_⟩
  · rcases written with rim | written
    · exact .own rim.owns
    · cases written with
      | own owned => exact .own owned
      | @scanned p item anchored name site made hit =>
        obtain ⟨detail, suspended, made⟩ := made
        refine .opened (.inl (by rw [anchored]; exact ⟨0, rfl⟩)) (fun detail waits => ?_) ⟨_, .wait site, by rw [name, named]; rfl⟩ (fun name' minds => ?_) hit
        · rw [made] at waits
          have := K5bHung.created_signal waits
          cases this
        · obtain ⟨trigger, condition, _⟩ := minds
          unfold Feature.Subscriptions.conditionOf? Kernel.subscription? at condition
          rw [name, wired.admits.unbound _ (by rw [plain.declared]; rfl)] at condition
          simp only [plain.declared, Option.bind_some] at condition
          simp_all [Element.start?, Element.event?]
  · rcases read with rim | read
    · exact .own rim.owns
    · cases read with
      | own owned => exact .own owned
      | clock => exact .clock
      | placed placed => exact .placed (place := ⟨scope, task⟩) rfl start.stands placed
      | binding above held => exact .binding (place := ⟨scope, task⟩) rfl start.stands above held

theorem begin_reaches {owner : Element} {base : ScopeOccurrenceId} : ¬ Reaches ctx.program s (beginEffect ctx owner task scope) base := fun ⟨_, _, _, _, removes, _⟩ => removes

theorem Beside.cells (wired : Wired ctx) (plain : PlainTask ctx task header payload work) (at_ : Beside ctx v task scope w item fired host s) :
    (∀ c, (beginCells ctx v (.activity header payload) task scope s).writes c → c ≠ .running → ¬ (fireCells w item host s).reads c ∧ (¬ c.Scan → ¬ (fireCells w item host s).writes c)) ∧
      ∀ c, (fireCells w item host s).writes c → c ≠ .running → ¬ (beginCells ctx v (.activity header payload) task scope s).reads c := by
  obtain ⟨unseeded, start, untokened, firing, ready, outside, unrelated⟩ := at_
  have formed := start.site.rest.formed
  have run := start.site.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  let bears : ScopeOccurrenceId → ElementId := fun _ => host.element
  refine told_apart formed run.1 unrelated ⟨start.site.unrun, unseeded⟩ ⟨ready.start.site.unrun, firing.unseeded⟩ (own := beginEffect ctx (.activity header payload) task scope) (other := hostEffect ctx item.element host bears s)
    ⟨fun _ => ⟨fun no => no.1, fun no => no.1⟩, ⟨fun _ no => no.elim, fun _ no => no.elim⟩, fun _ _ => ⟨fun no => no.1.elim, fun ⟨⟨y, inside, same⟩, places, removed⟩ => ?_⟩⟩
    (begin_told wired plain start) (fire_told firing ready) (fun _ => ?_) (fun ⟨_, reaches⟩ => absurd reaches begin_reaches) (fun ⟨_, reaches⟩ => absurd reaches begin_reaches)
    ⟨fun _ no => no.elim, fun _ no => no.elim⟩ (fun _ both => both.1.elim) (fun _ _ => ⟨fun no => no.elim, fun no => no.elim⟩)
    (fun _ _ vacates => absurd vacates.ending.acts id) (fun _ _ vacates place places => ?_) (fun _ reaches => absurd reaches begin_reaches) (fire_rooted formed ready.interior)
  · subst same; rw [show _ = _ from places] at removed; exact outside y inside removed.2.1
  · refine ⟨fun place places => ?_, fun token found => ?_, fun x name stands reads => ?_, fun p key i reads => ?_, fun place places x entry reaches above => ?_, fun _ reaches => absurd reaches begin_reaches⟩
    · rw [show place = _ from places]; exact start.stands
    · rw [untokened] at found; cases found
    · rcases reads with (rim | read) | written
      · cases rim
      · cases read with
        | own owned => cases owned with | binding _ entered => exact absurd ⟨_, _, _, rfl, entered⟩ (unentered formed (start.untabled unseeded) stands)
        | placed placed => cases placed
        | binding above _ => exact .inl ⟨_, rfl, .inl above⟩
      · exact written.elim
    · rcases reads with rim | read
      · cases rim
      · cases read with
        | own owned => cases owned
        | placed placed => cases placed
    · rw [show place = _ from places] at above
      obtain ⟨y, inside, within⟩ := reaches_region formed reaches
      exact absurd (List.IsSuffix.trans within above) (outside y inside)
  · rw [show place = _ from places]; exact outside _ (vacates_region formed vacates)

/-! ## What each leaves for the other -/

/-- The begin adds its item and its record and touches nothing else that stands. -/
theorem begin_leaves (wired : Wired ctx) (unseeded : v ≠ .ofRoot .seed) (plain : PlainTask ctx task header payload work) (typed : ctx.program.sourceType? task = some type_) (start : BeginStart ctx v task scope s)
    (ran : act ctx v (.begin (asks task scope)) s = .ok t) :
    (∀ key : ItemKey, key.occurrence ≠ ⟨scope, task, .fresh v 0⟩ → t.openItems[key]? = s.openItems[key]?) ∧ t.slots = s.slots ∧ t.queuedTokens = s.queuedTokens ∧
      Compact t ∧ t.reporting = [] ∧ runningOf t = (.ofRoot .seed, 0, [], [], [], [], {}) := by
  have opened : Opened ctx v task scope (taken v s) := ⟨s, start, rfl⟩
  obtain ⟨left, dispatched, batched, rfl⟩ := act_ended wired unseeded (begin_works wired unseeded plain typed) start.site opened ran
  rw [dispatch_begin wired plain typed opened] at dispatched
  cases made_ : behaves ctx v task scope header payload (begun task scope type_ (taken v s)) with
  | error e => rw [made_] at dispatched; cases dispatched
  | ok t' =>
    rw [made_] at dispatched; cases dispatched
    obtain ⟨detail, rfl⟩ := behaves_opens plain made_
    have rest := start.site.rest.compact
    have began : Compact (taken v s) := ⟨rest.busyCount, rest.calledIn, rest.offerRounds, rest.tokensIn, rest.reachIn, rest.registry⟩
    have compact : Compact (begun task scope type_ (taken v s)) := beginOccurrence_compact began rfl _ _
    have after := openItem_compact compact (.userTask detail) (made v task scope)
    obtain ⟨_, _, items, _, slots, tokens, _⟩ := begun_same (t := taken v s) (v := v) (type_ := type_) rfl rfl (opened.absent unseeded)
    obtain ⟨_, _, _, items', _, slots', _⟩ := ended_same (v := v) (next := .begin (asks task scope)) (s := (begun task scope type_ (taken v s)).openItem (.userTask detail) (made v task scope))
    have tokens' := ended_tokens (v := v) (next := .begin (asks task scope)) batched.tokens
    refine ⟨fun key other => ?_, slots'.trans (.trans ?_ slots), tokens'.trans (.trans ?_ tokens), ended_compact after, rfl, ended_running⟩
    · rw [items', openItem_eq, putItem_eq]
      simp only [Std.ExtTreeMap.getElem?_insert]
      split
      · rename_i same
        cases Std.LawfulEqCmp.eq_of_compare same
        exact absurd rfl other
      · exact congrArg (·[key]?) items
    · rw [openItem_eq, putItem_eq]
    · rw [openItem_eq, putItem_eq]

/-- **The pending firing survives the begin.** -/
theorem Beside.firing_survives (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (plain : PlainTask ctx task header payload work) (typed : ctx.program.sourceType? task = some type_) (mixed : Mixed ctx s)
    (at_ : Beside ctx v task scope w item fired host s) (ran : act ctx v (.begin (asks task scope)) s = .ok t) : Start ctx w item fired host s t := by
  have cells := (at_.cells wired plain).1
  obtain ⟨items, slots, _, compact, quiet, running⟩ := begin_leaves wired at_.unseeded plain typed at_.start ran
  have kept := act_mixed wired asked mixed at_.untokened at_.start.site.queued ran
  obtain ⟨_, _, agree⟩ := (begin_held wired at_.unseeded plain typed at_.start).located s at_.start (fun c _ => .refl c s) t () (lift_ok.mpr ran)
  have same : ∀ c, (fireCells w item host s).reads c → c ≠ .running → c.Agree s t := fun c reads own => ((agree c).2 fun writes => (cells c writes own).1 reads).1
  have start := at_.ready.start
  have formed := start.site.rest.formed
  have absent : s.occurrenceMap[(⟨scope, task, .fresh v 0⟩ : OccurrenceId)]? = none := of_new formed (at_.start.untabled at_.unseeded) ⟨0, rfl⟩
  have away : ∀ key, (boundaryArea item host s).closes key → key.occurrence ≠ ⟨scope, task, .fresh v 0⟩ := fun key closes made_ => by
    rcases closes with (rfl | hosted) | ⟨y, inside, below⟩
    · exact absurd made_ (unwaited formed absent item (mem_itemList.mpr ⟨_, start.stands⟩)).1
    · obtain ⟨o, stood⟩ := at_.ready.seized.record
      rw [← show key.occurrence = host from hosted, made_, absent] at stood; cases stood
    · rw [made_] at below; exact at_.outside y inside (above_of below)
  refine ⟨⟨⟨kept.placed.1, compact, quiet, running⟩, ?_, ?_⟩, (items _ (away _ (.inl (.inl rfl)))).trans start.stands,
    ⟨kept.placed.1, by rw [slots]; exact start.alike.runless, fun key closes => items key (away key closes), fun _ _ _ _ => by rw [slots]⟩, by unfold Unlooped; rw [slots]; exact start.unlooped⟩
  · have := same (.signal w) (.inl .taking) nofun
    simp only [Cell.Agree] at this; exact this.trans start.site.queued
  · have := same (.transition w) (.inl .transition) nofun
    simp only [Cell.Agree] at this
    exact (Std.ExtTreeMap.contains_eq_isSome_getElem?.trans (this ▸ rfl)).trans (Std.ExtTreeMap.contains_eq_isSome_getElem?.symm.trans start.site.unrun)

/-- **The pending begin survives the firing**: a withdrawal takes no scope occurrence and no variable. -/
theorem Beside.begin_survives (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (plain : PlainTask ctx task header payload work) (mixed : Mixed ctx s)
    (at_ : Beside ctx v task scope w item fired host s) (ran : act ctx w (.fire item.id fired) s = .ok u) : BeginStart ctx v task scope u := by
  have cells := (at_.cells wired plain).2
  have start := at_.ready.start
  obtain ⟨fewer, ⟨compact, quiet, running⟩, runless, _, _⟩ := fire_leaves wired at_.firing start ran
  have kept := act_mixed wired asked mixed at_.ready.untokened start.site.queued ran
  obtain ⟨owner, boundary, found, interrupts⟩ := at_.firing.found
  obtain ⟨_, _, agree⟩ := (fire_held wired at_.firing.unseeded at_.firing.queued at_.firing.site at_.firing.hangs found interrupts at_.firing.evented start).located s start (fun c _ => .refl c s) u () (lift_ok.mpr ran)
  have same : ∀ c, (beginCells ctx v (.activity header payload) task scope s).reads c → c ≠ .running → c.Agree s u := fun c reads own => ((agree c).2 fun writes => cells c writes own reads).1
  have unbound : ∀ x, ¬ (fireCells w item host s).writes (.bound x) := fun x written => by
    rcases written with rim | written
    · cases rim
    · cases written with
      | hosted _ written => cases written
      | held _ written => cases written
  refine ⟨⟨⟨kept.placed.1, compact, quiet, running⟩, ?_, ?_⟩, by rw [fewer.scopes]; exact at_.start.stands, fun x stands => ?_, runless⟩
  · have := same (.signal v) (.inl .taking) nofun
    simp only [Cell.Agree] at this; exact this.trans at_.start.site.queued
  · have := same (.transition v) (.inl .transition) nofun
    simp only [Cell.Agree] at this
    exact (Std.ExtTreeMap.contains_eq_isSome_getElem?.trans (this ▸ rfl)).trans (Std.ExtTreeMap.contains_eq_isSome_getElem?.symm.trans at_.start.site.unrun)
  · rw [fewer.scopes] at stands
    have := ((agree (.bound x)).2 (unbound x)).1
    simp only [Cell.Agree] at this
    exact Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (this.trans (at_.start.bound.isSome stands))

/-! ## The exchange -/

/-- **A queued begin exchanges with the other stretch's pending firing**, whichever the reference ran first; every state on either way keeps the
invariant, accuracy included. -/
theorem begin_meets (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (plain : PlainTask ctx task header payload work) (typed : ctx.program.sourceType? task = some type_) (mixed : Mixed ctx s)
    (at_ : Beside ctx v task scope w item fired host s) {y : State} :
    (∀ t, act ctx v (.begin (asks task scope)) s = .ok t → act ctx w (.fire item.id fired) t = .ok y →
      ∃ u, act ctx w (.fire item.id fired) s = .ok u ∧ act ctx v (.begin (asks task scope)) u = .ok y ∧ Mixed ctx t ∧ Mixed ctx u ∧ Mixed ctx y) ∧
    ∀ u, act ctx w (.fire item.id fired) s = .ok u → act ctx v (.begin (asks task scope)) u = .ok y →
      ∃ t, act ctx v (.begin (asks task scope)) s = .ok t ∧ act ctx w (.fire item.id fired) t = .ok y ∧ Mixed ctx t ∧ Mixed ctx u ∧ Mixed ctx y := by
  obtain ⟨owner, boundary, found, interrupts⟩ := at_.firing.found
  obtain ⟨cells, cells'⟩ := at_.cells wired plain
  have start := at_.ready.start
  have begins := begin_held wired at_.unseeded plain typed at_.start
  have fires := fire_held wired at_.firing.unseeded at_.firing.queued at_.firing.site at_.firing.hangs found interrupts at_.firing.evented start
  have atT : ∀ t b, lift (act ctx v (.begin (asks task scope))) s = .ok (t, b) → Start ctx w item fired host s t := fun _ _ made => at_.firing_survives wired asked plain typed mixed (lift_ok.mp made)
  have atU : ∀ u b, lift (act ctx w (.fire item.id fired)) s = .ok (u, b) → BeginStart ctx v task scope u := fun _ _ made => at_.begin_survives wired asked plain mixed (lift_ok.mp made)
  have keptT : ∀ t, act ctx v (.begin (asks task scope)) s = .ok t → Mixed ctx t ∧ t.queuedTokens[w]? = none := fun t ran =>
    ⟨act_mixed wired asked mixed at_.untokened at_.start.site.queued ran, by rw [(begin_leaves wired at_.unseeded plain typed at_.start ran).2.2.1]; exact at_.ready.untokened⟩
  have keptU : ∀ u, act ctx w (.fire item.id fired) s = .ok u → Mixed ctx u ∧ u.queuedTokens[v]? = none := fun u ran =>
    ⟨act_mixed wired asked mixed at_.ready.untokened start.site.queued ran, by rw [(fire_leaves wired at_.firing start ran).2.2.2.2]; exact at_.untokened⟩
  have endT : ∀ t b y b', lift (act ctx v (.begin (asks task scope))) s = .ok (t, b) → lift (act ctx w (.fire item.id fired)) t = .ok (y, b') → Rested ctx.program y ∧ Mixed ctx y := fun t b y b' made then_ => by
    obtain ⟨kept, untokened⟩ := keptT t (lift_ok.mp made)
    have there := (atT t b made).self
    obtain ⟨_, ⟨compact, quiet, running⟩, _⟩ := fire_leaves wired at_.firing there (lift_ok.mp then_)
    have ends := act_mixed wired asked kept untokened there.site.queued (lift_ok.mp then_)
    exact ⟨⟨ends.placed.1, compact, quiet, running⟩, ends⟩
  have endU : ∀ u b y b', lift (act ctx w (.fire item.id fired)) s = .ok (u, b) → lift (act ctx v (.begin (asks task scope))) u = .ok (y, b') → Rested ctx.program y ∧ Mixed ctx y := fun u b y b' made then_ => by
    obtain ⟨kept, untokened⟩ := keptU u (lift_ok.mp made)
    have there := atU u b made
    obtain ⟨_, _, _, compact, quiet, running⟩ := begin_leaves wired at_.unseeded plain typed there (lift_ok.mp then_)
    have ends := act_mixed wired asked kept untokened there.site.queued (lift_ok.mp then_)
    exact ⟨⟨ends.placed.1, compact, quiet, running⟩, ends⟩
  refine ⟨fun t ran ran' => ?_, fun u ran ran' => ?_⟩
  · have one := (lift_ok (a := ())).mpr ran
    obtain ⟨u, first, second⟩ := units_meet (a := ()) (b := ()) one (lift_ok.mpr ran') begins fires at_.start start (atT t () one) atU
      at_.start.site.rest (atT t () one).site.rest (fun u b made => (atU u b made).site.rest) (fun y b made => (endT t () y b one made).1) (fun u b y b' made then_ => (endU u b y b' made then_).1) cells cells'
    exact ⟨u, lift_ok.mp first, lift_ok.mp second, (keptT t ran).1, (keptU u ((lift_ok (a := ())).mp first)).1, (endT t () y () one (lift_ok.mpr ran')).2⟩
  · have one := (lift_ok (a := ())).mpr ran
    obtain ⟨t, first, second⟩ := units_meet (a := ()) (b := ()) one (lift_ok.mpr ran') fires begins start at_.start (atU u () one) atT
      at_.start.site.rest (atU u () one).site.rest (fun t b made => (atT t b made).site.rest) (fun y b made => (endU u () y b one made).1) (fun t b y b' made then_ => (endT t b y b' made then_).1)
      (fun c written own => ⟨cells' c written own, fun keyed both => (cells c both own).2 keyed written⟩) (fun c written own => (cells c written own).1)
    exact ⟨t, lift_ok.mp first, lift_ok.mp second, (keptT t ((lift_ok (a := ())).mp first)).1, (keptU u ran).1, (endU u () y () one (lift_ok.mpr ran')).2⟩

#print axioms begin_meets

end K5bBegun
