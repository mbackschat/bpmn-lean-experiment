module

public import Kernel.Proofs.Concurrency.EqualClear
public import Kernel.Proofs.Concurrency.EqualConfined
public import Kernel.Proofs.Concurrency.EqualThrow
public import Kernel.Laws.Propagation
import all Kernel.IL.Types
import all Kernel.IL.Footprint
import all Kernel.State.Wait
import all Kernel.Laws.IL.Reads
import all Kernel.State
import all Kernel.State.Busy
import all Kernel.State.Removal
import all Kernel.State.Tree
import all Kernel.State.Reach
import all Kernel.State.Map
import all Kernel.Hooks
import all Kernel.Step
import all Kernel.Step.Begin
import all Kernel.Step.Jobs
import all Kernel.Step.Finish
import all Kernel.Step.Stale
import all Kernel.Step.Outputs
import all Kernel.State.Draft
import all Kernel.State.Summarized
import all Kernel.Feature.Propagation.Throws
import all Kernel.Feature.Subscriptions
import all Kernel.Feature.Flow
import all Kernel.Feature.Data
import all Kernel.Feature.Compensation

/-! # Spike: the unit of a token that begins a Terminate End

The unit clears the scope occurrence it stands in, keeping its own occurrence, and completes on no flow. -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal

variable {source source' : Option FlowSource}

open Kernel Kernel.Step Kernel.Laws.State Kernel.Laws.Step Kernel.Feature.Propagation
open Kernel.Laws.Hooks (Declared)
open Kernel.State (atOrBelow below)

variable {le : Issue → Issue → Bool}

/-- A token on `flow` reaches the Terminate End `element` in a scope occurrence whose abnormal end leaves the instance running. -/
structure PlainTerminate (ctx : Ctx) (flow : FlowId) (scope : ScopeOccurrenceId) (element : ElementId) (header : Header) (payload : EventPayload) : Prop where
  target : ctx.program.target? flow = some element
  found : ctx.program.element? element = some (.event header payload)
  role : payload.role = .throw .terminate
  before : (Element.event header payload).jobBefore = false
  unframed : payload.envelope.inputs = [] ∧ ctx.program.framesElement (.event header payload) = false
  after : (Element.event header payload).jobAfter = false
  outputs : (Element.event header payload).parameters.2 = []
  runsOn : ctx.endsInstance scope = false
  schedule : ctx.program.options.branchSchedule = .orderInvariant
  order : ctx.program.options.conditionOrder = .afterOutputs

/-! ## An occurrence that ends without a flow -/

/-- `occurrence` ended on no flow. -/
def endedTask (occurrence : Occurrence) (s : State) : State :=
  (s.withoutRecord occurrence.id).recordEnd (s.keyOf occurrence) .completed

theorem endedTask_local {occurrence : Occurrence} {u : UnitKey} {s : State} (own : Of u occurrence.id.ordinal)
    (activated : Of u occurrence.activation) (at_ : Standing occurrence u s) :
    LocalAt (Standing occurrence u) (fun s => .ok (endedTask occurrence s, ())) ⟨OpenReads u occurrence.scope s, Owns u⟩ s := by
  refine LocalAt.step (fun _ owned _ => .own owned) fun s' at' agree => ⟨rfl, fun c => ?_⟩
  have run := agree _ (.own .running)
  simp only [Cell.Agree, runningOf, Prod.mk.injEq] at run
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := run
  have report := agree _ (.own .idled)
  simp only [Cell.Agree] at report
  have place := instanceOf_seen (base := occurrence.scope) (fun c seen => by cases seen with | scope at_ => exact agree _ (.placed (.scope at_)))
    (agree _ (.placed .instanceId))
  have shape : ∀ t : State, Standing occurrence u t → endedTask occurrence t = { t with
      occurrenceMap := t.occurrenceMap.erase occurrence.id
      refs := t.refs.erase (key t occurrence)
      itemOrdinals := t.itemOrdinals.erase occurrence.id
      endRaised := t.endRaised.erase occurrence.id
      idled := idleReport t.idled u occurrence.busy
      busyCount := (endedTask occurrence t).busyCount, reachIn := (endedTask occurrence t).reachIn
      reporting := (endedTask occurrence t).reporting
      draft := { t.draft with ended := t.draft.ended ++ [(key t occurrence, .completed)] } } := by
    intro t at_
    simp only [endedTask, recordEnd_eq, withoutRecord_eq, State.refsErase, at_.stands, at_.issuing, keyOf_eq, Option.toList_some,
      List.flatMap_singleton]
  have keys : key s' occurrence = key s occurrence := by simp only [key, place]
  rw [shape s at_, shape s' at', keys]
  cases c
  case running => exact .inl ⟨.running, fun _ => by simp [Cell.Agree, runningOf, r1, r2, r3, r4, r5, r6, r7]⟩
  case record id =>
    by_cases same : occurrence.id = id
    · subst same; exact .inl ⟨.record own, fun _ => by simp [Cell.Agree]⟩
    · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, Std.ExtTreeMap.getElem?_erase, same]
  case itemOrdinal id =>
    by_cases same : occurrence.id = id
    · subst same; exact .inl ⟨.itemOrdinal own, fun _ => by simp [Cell.Agree]⟩
    · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, Std.ExtTreeMap.getElem?_erase, same]
  case endRaised id =>
    by_cases same : occurrence.id = id
    · subst same; exact .inl ⟨.endRaised own, fun _ => by simp [Cell.Agree]⟩
    · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, Std.ExtTreeMap.getElem?_erase, same]
  case ref ref =>
    by_cases same : key s occurrence = ref
    · subst same; exact .inl ⟨.ref activated, fun _ => by simp [Cell.Agree]⟩
    · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, Std.ExtTreeMap.getElem?_erase, same]
  case idled unit =>
    by_cases same : u = unit
    · subst same; exact .inl ⟨.idled, fun _ => idleReport_congr _ report⟩
    · exact .inr ⟨idleReport_other _ _ same, idleReport_other _ _ same⟩
  all_goals exact .inr ⟨by simp [Cell.Agree], by simp [Cell.Agree]⟩

/-! ## An occurrence nothing waits for or hangs on -/

/-- Nothing in `s` waits on, is attached to or belongs to the occurrence `id`. -/
structure Lone (id : OccurrenceId) (s : State) : Prop where
  keyed : KeyedBy s.openItems
  items : ∀ item ∈ itemList s.openItems, item.id.occurrence ≠ id ∧ item.attachedTo ≠ some id
  scopes : ∀ (x : ScopeOccurrenceId) (entry : ScopeOccurrence), s.scopeMap[x]? = some entry → entry.occurrence ≠ some id

theorem Lone.sub {id : OccurrenceId} {s t : State} (lone : Lone id s) (items : ItemsSub t.openItems s.openItems)
    (scopes : ∀ (x : ScopeOccurrenceId) (entry : ScopeOccurrence), t.scopeMap[x]? = some entry → s.scopeMap[x]? = some entry) : Lone id t where
  keyed k item found := lone.keyed k item (items k item found)
  items item inside := by
    obtain ⟨k, found⟩ := mem_itemList.mp inside
    exact lone.items item (mem_itemList.mpr ⟨k, items k item found⟩)
  scopes x entry found := lone.scopes x entry (scopes x entry found)

theorem Lone.closes {id : OccurrenceId} {t : State} (lone : Lone id t) : t.closeOwnItems id = t := by
  have none_ : (itemList t.openItems).filter (·.id.occurrence == id) = [] :=
    List.filter_eq_nil_iff.mpr fun item inside => by simpa using (lone.items item inside).1
  rw [closeOwnItems_eq _ _ lone.keyed, none_]
  have whole : (t.openItems.filter fun _ item => item.id.occurrence != id) = t.openItems :=
    Std.ExtTreeMap.ext_getElem? fun k => filter_kept fun item found => by
      simpa using (lone.items item (mem_itemList.mpr ⟨k, found⟩)).1
  simp [whole, reachReported_def]

theorem Lone.disarms {id : OccurrenceId} {t : State} (lone : Lone id t) : t.disarm id = t := by
  have none_ : t.attachedItems id = [] := List.filterMap_eq_nil_iff.mpr fun k _ => by
    cases found : t.openItems[k]? with
    | none => rfl
    | some item => simpa [Option.filter] using (lone.items item (mem_itemList.mpr ⟨k, found⟩)).2
  unfold State.disarm
  simp [none_, reachReported_def]

theorem Lone.owns {id : OccurrenceId} {t : State} (lone : Lone id t) : t.ownedBy id = [] :=
  List.filterMap_eq_nil_iff.mpr fun k _ => by
    cases found : t.scopeMap[k]? with
    | none => rfl
    | some entry => simpa [Option.filter] using lone.scopes k entry found

theorem complete_ended {ctx : Ctx} (unmarked : Unmarked ctx.program) (silent : Unlistened ctx) {u : UnitKey} {f : FlowId} {σ : ScopeOccurrenceId} {d : ElementId}
    {header : Header} {payload : EventPayload} (plain : PlainTerminate ctx f σ d header payload) {type_ : String}
    (typed : ctx.program.sourceType? d = some type_) {a : State}
    (found : a.occurrenceMap[(⟨σ, d, .fresh u 0⟩ : OccurrenceId)]? = some (begunTask u f d σ)) (lone : Lone ⟨σ, d, .fresh u 0⟩ a) :
    complete Registry.hooks ctx ⟨σ, d, .fresh u 0⟩ (.flows []) (.values []) .outward [] a = .ok (endedTask (begunTask u f d σ) a) := by
  have seen : a.occurrence? ⟨σ, d, .fresh u 0⟩ = some (begunTask u f d σ) := by simp [State.occurrence?, found]
  have landed : ∀ writer, Registry.hooks.writeOutputs ctx σ [] writer a = .ok a := fun _ => by rw [Laws.Registry.hooks_writeOutputs]; rfl
  have placed : Feature.Compensation.placement ctx (begunTask u f d σ) a = none ∨
      Feature.Compensation.placement ctx (begunTask u f d σ) a = some (none, σ) := by
    unfold Feature.Compensation.placement
    simp only [plain.found, Option.bind_some, Laws.IL.envelope?_event, Laws.IL.scope?_event, Option.bind_none,
      Option.isSome_none, Bool.false_eq_true, ite_false, Bool.false_and]
    split
    · exact .inl rfl
    · split
      · exact .inl rfl
      · split
        · exact .inl rfl
        · exact .inr rfl
  have kept : Feature.Compensation.completed ctx (begunTask u f d σ) a = .ok a := by
    unfold Feature.Compensation.completed
    rcases placed with none_ | some_
    · rw [none_]
    · rw [some_]
      simp [Feature.Compensation.ownedScope?, plain.found, Laws.IL.scope?_event]
  have left : ∀ t : State, Feature.Flow.outflow ctx (begunTask u f d σ) (.flows []) t = .ok t := by
    intro t
    have order : Feature.Flow.lastFirst (ctx.takeOrder t ⟨σ, d, .fresh u 0⟩) 0 = .ok false ∨
        Feature.Flow.lastFirst (ctx.takeOrder t ⟨σ, d, .fresh u 0⟩) 0 = .ok true := by
      cases ctx.takeOrder t ⟨σ, d, .fresh u 0⟩ <;> simp [Feature.Flow.lastFirst]
    have runs : Feature.Flow.endsByRerun ctx (begunTask u f d σ) t = false := by
      unfold Feature.Flow.endsByRerun Ctx.rerunsOutputs
      split <;> simp [plain.found, plain.outputs]
    have jobs : Feature.Flow.leavesByJobs ctx (begunTask u f d σ) = false := by
      simp [Feature.Flow.leavesByJobs, plain.found, plain.after]
    unfold Feature.Flow.outflow
    simp only [runs, Bool.and_false, Bool.false_eq_true, ite_false]
    unfold Feature.Flow.leaveBy
    have emitted : t.emit [] σ (Feature.Flow.leaveSource (begunTask u f d σ)) = t := by simp [State.emit, busyMark, reachMark, reachReported_def]
    rcases order with order | order <;>
      simp [order, jobs, Feature.Flow.queued, plain.schedule, bind, Except.bind, emitted]
  have removed : a.removeOccurrence ctx.positionLe ⟨σ, d, .fresh u 0⟩ = a.withoutRecord ⟨σ, d, .fresh u 0⟩ := by
    have owns : (a.withoutRecord ⟨σ, d, .fresh u 0⟩).ownedBy ⟨σ, d, .fresh u 0⟩ = [] :=
      (lone.sub (t := a.withoutRecord ⟨σ, d, .fresh u 0⟩) (by rw [withoutRecord_eq]; exact ItemsSub.refl _) (by rw [withoutRecord_eq]; exact fun _ _ h => h)).owns
    unfold State.removeOccurrence
    simp only [owns, List.mergeSort_nil, List.foldl_nil]
  have uninterrupted : a.interruptedIn ⟨σ, d, .fresh u 0⟩ = false := by
    simp [State.interruptedIn, State.localScope?, lone.owns]
  have through : listenEnd Registry.hooks ctx (begunTask u f d σ) (.flows []) a = .ok (a, true) :=
    Laws.Step.listenEnd_through (.inl (silent.listen _ _ _ _))
  unfold complete
  simp only [seen, typed, State.startReserved, ite_true, Laws.Step.offerCaught_nil, Laws.Registry.hooks_leave, Feature.Subscriptions.leave,
    lone.closes, lone.disarms, bind, Except.bind,
    Laws.Registry.hooks_select, Feature.Flow.select, plain.order, through, resolveOutputs, landed, uninterrupted,
    Laws.Registry.hooks_completed, kept, removed,
    continueAfter, Laws.Registry.hooks_outflow, left, deferred_unmarked unmarked, endedTask, Bool.false_eq_true, ite_false, Bool.not_true]

/-! ## Its end -/

/-- `conclude_ungrouped` for a unit that cancelled, of which the registry tells no feature. -/
theorem conclude_cancelled {ctx : Ctx} (unoffered : Unoffered Registry.hooks ctx) (silent : Unlistened ctx) {unit : UnitKey} {cause : Cause}
    {element : Option ElementId} {owner : ScopeOccurrenceId} {s : State} (unwritten : s.writes = []) (unbatched : s.batchSignals = []) :
    conclude Registry.hooks ctx unit cause element owner s = .ok (batchEnded unit cause element owner s) := by
  have quiet : ∀ (gone : List Occurrence) (t : State), ∃ frames,
      gone.foldlM (fun state occurrence => Registry.hooks.cancelled ctx occurrence state) t = .ok { t with draft := { t.draft with frames } } := by
    intro gone
    induction gone with
    | nil => intro t; exact ⟨t.draft.frames, rfl⟩
    | cons first rest ih =>
      intro t
      obtain ⟨frames, ran⟩ := silent.cancelled first t
      obtain ⟨frames', rest⟩ := ih { t with draft := { t.draft with frames } }
      exact ⟨frames', by rw [List.foldlM_cons, ran]; exact rest⟩
  obtain ⟨frames, removed⟩ := quiet s.draft.cancelled s
  have signals : (journalDraft unit cause element owner s).batchSignals = [] := by rw [journalDraft_eq]; exact unbatched
  have written : ∀ writes t, Registry.hooks.written ctx writes t = .ok t := unoffered
  have same : journalDraft unit cause element owner { s with draft := { s.draft with frames } } = journalDraft unit cause element owner s := by
    rw [journalDraft_eq, journalDraft_eq]; rfl
  unfold conclude
  simp only [removed, silent.processEnd, bind, Except.bind]
  rw [same]
  simp only [written, unwritten, queueReleases_nil, signals, List.mapM_nil, pure,
    Except.pure, groupsFresh_nil, batchEnded, Bool.not_true, Bool.false_eq_true, ite_false, List.getElem?_nil, Option.join_none,
    List.map_nil, writeAheadOfEnd]

/-! ## The unit is its stages -/

def termRun (ctx : Ctx) (u : UnitKey) (f : FlowId) (d : ElementId) (σ : ScopeOccurrenceId) (type_ : String) : State → Except Failure (State × Unit) :=
  andThen (fun s => .ok (openedTask u f d σ type_ s)) fun _ =>
  andThen (fun s => .ok (s.clearInside ctx.positionLe σ [⟨σ, d, .fresh u 0⟩], ())) fun _ =>
  andThen (fun s => .ok (endedTask (begunTask u f d σ) s, ())) fun _ =>
  andThen (fun s => .ok (batchEnded u (.arrive f) (some d) σ s, ())) fun _ =>
  fun s => .ok ({ s with reporting := [] }, ())

/-- What clearing around the occurrence `kept` keeps. -/
theorem clearInside_kept (s : State) (base : ScopeOccurrenceId) (kept : OccurrenceId) (ready : RangeKeyed s) :
    let t := s.clearInside le base [kept]
    t.occurrenceMap[kept]? = s.occurrenceMap[kept]? ∧ ItemsSub t.openItems s.openItems ∧
      (∀ (x : ScopeOccurrenceId) (entry : ScopeOccurrence), t.scopeMap[x]? = some entry → s.scopeMap[x]? = some entry) ∧
      t.scopeMap[base]? = s.scopeMap[base]? ∧ t.batchSignals = s.batchSignals ∧ t.batchIntents = s.batchIntents ∧ t.writes = s.writes ∧ t.issuing = s.issuing ∧
      (∀ body : OccurrenceId, t.slots.multiInstanceMap[body]? = none ∨ t.slots.multiInstanceMap[body]? = s.slots.multiInstanceMap[body]?) := by
  obtain ⟨draft, made⟩ := clearInside_eq (le := le) s base [kept]
  dsimp only
  rw [made]
  refine ⟨filter_kept fun o found => ?_, fun k item found => ?_, fun x entry found => ?_, filter_kept fun _ _ => ?_, rfl, rfl, rfl, rfl, fun body => ?_⟩
  · cases cut : (s.clearedOccurrences le base [kept]).any (·.id == kept) with
    | false => rfl
    | true =>
      obtain ⟨o, inside, named⟩ := List.any_eq_true.mp cut
      exact absurd (by simpa using named) ((mem_clearedOccurrences_iff ready base [kept] o).mp inside).2.2
  · dsimp only at found; rw [Std.ExtTreeMap.getElem?_filter'] at found; exact (Option.filter_eq_some_iff.mp found).1
  · dsimp only at found; rw [Std.ExtTreeMap.getElem?_filter'] at found; exact (Option.filter_eq_some_iff.mp found).1
  · cases inside : below base.segments base.segments with
    | false => rfl
    | true => exact absurd ((RangeScopes.below_iff _ _).mp inside).2 (Nat.lt_irrefl _)
  · dsimp only
    cases found : (clearRuns (fun body => (s.scopeOf? body).bind (·.occurrence)) s.slots.multiInstanceMap (s.subtree le base))[body]? with
    | none => exact .inl rfl
    | some run => exact .inr (clearRuns_sub _ found).symm

theorem opened_lone {program : Program} {s : State} (formed : WellFormed program s) {u : UnitKey} {f : FlowId} {d : ElementId} {σ : ScopeOccurrenceId}
    {type_ : String} (absent : s.occurrenceMap[(⟨σ, d, .fresh u 0⟩ : OccurrenceId)]? = none) : Lone ⟨σ, d, .fresh u 0⟩ (openedTask u f d σ type_ s).1 := by
  obtain ⟨scopes, _, _, _, items, _⟩ := openedTask_kept (u := u) (f := f) (d := d) (σ := σ) (type_ := type_) s
  refine ⟨items ▸ formed.distinct.items, fun item inside => unwaited formed absent item (items ▸ inside), fun x entry found => ?_⟩
  rw [scopes] at found
  exact ownerless formed absent entry (mem_scopeList.mpr ⟨_, found⟩)

/-- What a begin leaves keyed. -/
theorem opened_ready {program : Program} {s : State} (formed : WellFormed program s) {u : UnitKey} {f : FlowId} {d : ElementId} {σ : ScopeOccurrenceId}
    {type_ : String} : RangeKeyed (openedTask u f d σ type_ s).1 := by
  have ready := formed.rangeKeyed
  have shape := openedTask_kept (u := u) (f := f) (d := d) (σ := σ) (type_ := type_) s
  have records : (openedTask u f d σ type_ s).1.occurrenceMap = s.occurrenceMap.insert ⟨σ, d, .fresh u 0⟩ (begunTask u f d σ) := by
    simp [openedTask, beginOccurrence_eq, takeToken_eq]
  refine ⟨shape.1 ▸ ready.scopes, fun k o found => ?_, fun o inside => ?_, shape.2.2.2.2.1 ▸ ready.items, shape.2.2.2.2.1 ▸ ready.itemScopes, shape.2.2.2.2.2.2.2.2.2.2.2.1 ▸ ready.held⟩
  · rw [records, Std.ExtTreeMap.getElem?_insert] at found
    split at found
    · rename_i same
      cases found
      simpa using same
    · exact ready.occurrences k o found
  · rw [occurrences_eq] at inside
    obtain ⟨k, found⟩ := mem_occurrenceList.mp inside
    rw [records, Std.ExtTreeMap.getElem?_insert] at found
    split at found
    · cases found; rfl
    · exact ready.occurrenceScopes o (by rw [occurrences_eq]; exact mem_occurrenceList.mpr ⟨k, found⟩)

theorem tokenUnit_terminate {ctx : Ctx} {s : State} (at_ : Resting ctx.program s) (unmarked : Unmarked ctx.program)
    (unoffered : Unoffered Registry.hooks ctx) (silent : Unlistened ctx) {u : UnitKey} (unseeded : u ≠ .ofRoot .seed) (fresh : s.transitions.contains u = false) (absorbs : Absorbs ctx u)
    {f : FlowId} {σ : ScopeOccurrenceId} {d : ElementId} {header : Header} {payload : EventPayload}
    (plain : PlainTerminate ctx f σ d header payload) {type_ : String} (typed : ctx.program.sourceType? d = some type_)
    (stands : s.stands σ = true) {source : Option FlowSource} :
    lift (tokenUnit Registry.hooks ctx u (.flow f σ source)) s = termRun ctx u f d σ type_ s := by
  have run := at_.running
  simp only [runningOf, Prod.mk.injEq] at run
  obtain ⟨_, _, _, signals, intents, unwritten, draft⟩ := run
  have formed := at_.formed
  have issuing : s.issuing = .ofRoot .seed := congrArg Prod.fst at_.running
  have absent := unissued_occurrence formed issuing fresh unseeded σ d 0
  have bodiless := unissued_body formed issuing fresh unseeded σ d 0
  have role : roleOf ctx.program (request d σ f) = .element := by simp [roleOf, plain.found, Laws.IL.envelope?_event]
  have named := openedTask_eq u f d σ type_ s
  have lone := opened_lone (f := f) (type_ := type_) formed absent
  have ready := opened_ready (u := u) (f := f) (d := d) (σ := σ) (type_ := type_) formed
  obtain ⟨scopes, variables, clock, owners, items, attached, signals', intents', writes', cancelled, entered, slots, found⟩ :=
    openedTask_kept (u := u) (f := f) (d := d) (σ := σ) (type_ := type_) s
  have stood : ({ s.takeToken u with issuing := u, issueNext := 0 } : State).stands σ = true := by
    rw [← stands]; simp [State.stands, State.scopeOf?, takeToken_eq]
  generalize opened : openedTask u f d σ type_ s = begun at *
  obtain ⟨t, occurrence⟩ := begun
  dsimp only at scopes variables clock owners items attached signals' intents' writes' cancelled entered slots found named lone ready
  subst named
  have unbatched : t.batchSignals = [] := signals'.trans signals
  have ran : arrive Registry.hooks ctx f σ source { s.takeToken u with issuing := u, issueNext := 0 } =
      .ok ((t.clearInside ctx.positionLe σ [⟨σ, d, .fresh u 0⟩]).signal (.complete ⟨σ, d, .fresh u 0⟩ (.flows []) (.values []) .outward)) := by
    unfold arrive takeFlow
    simp only [plain.target, requireScope, stood, ite_true, silent.take, bind, Except.bind, pure, Except.pure,
      show (Listened.silent == Listened.raised) = false from rfl, show (Listened.silent == Listened.silent) = true from rfl,
      Bool.false_eq_true, ite_false, Bool.not_true, Bool.not_false]
    simp only [plain.found, Option.any_some, plain.before, Bool.false_eq_true, ite_false]
    unfold begin
    have opened' : ({ s.takeToken u with issuing := u, issueNext := 0 } : State).beginOccurrence (request d σ f) .element type_ =
        (t, begunTask u f d σ) := opened
    simp only [typed, requireScope, stood, ite_true, role, bind, Except.bind, opened', deferred_unmarked unmarked]
    simp only [dispatch, runStages, entryOf, plain.found, bodyLoop?, eventEntry, plain.role, Laws.Registry.hooks_enterEvent,
      Laws.Work.enterEvent_unframed plain.unframed, Laws.Registry.hooks_arriveThrow,
      bind, Except.bind, List.isEmpty_nil, ite_true, afterEntry, openStage, silent.listen, Option.isNone_none, Bool.not_false,
      Bool.and_self, show (Listened.silent == Listened.raised) = false from rfl,
      show (Listened.silent == Listened.silent) = true from rfl, Bool.false_eq_true, ite_false, Bool.true_and, pure, Except.pure]
    refine (Laws.Propagation.arriveThrow_terminate ctx header payload (begunTask u f d σ) t).trans ?_
    simp only [show (begunTask u f d σ).scope = σ from rfl, plain.runsOn, Bool.false_eq_true, ite_false]
  have seed : (u == UnitKey.ofRoot .seed) = false := by simpa using unseeded
  have unrun : (s.takeToken u).transitions.contains u = false := by rw [← fresh]; simp [takeToken_eq]
  have empty : (s.takeToken u).batchSignals.length = 0 := by simp [takeToken_eq, signals]
  obtain ⟨found', items', scopes', _, signals'', intents'', writes'', issuing'', bodies⟩ := clearInside_kept (le := ctx.positionLe) t σ ⟨σ, d, .fresh u 0⟩ ready
  generalize cleared : t.clearInside ctx.positionLe σ [⟨σ, d, .fresh u 0⟩] = a at *
  have lone' := lone.sub items' scopes'
  have none_ : a.slots.multiInstanceMap[(⟨σ, d, .fresh u 0⟩ : OccurrenceId)]? = none := by
    rcases bodies ⟨σ, d, .fresh u 0⟩ with none_ | same
    · exact none_
    · rw [same, slots]; exact bodiless
  have queued : a.batchSignals = [] := signals''.trans unbatched
  have off : ∀ b : State, b.issuing = a.issuing → offerFiring ctx b = false := fun _ same => absorbs _ (same.trans (issuing''.trans entered))
  have seen : a.occurrence? ⟨σ, d, .fresh u 0⟩ = some (begunTask u f d σ) := by simp [State.occurrence?, found', found]
  have absorbed : absorb Registry.hooks ctx 0 (a.signal (.complete ⟨σ, d, .fresh u 0⟩ (.flows []) (.values []) .outward)) = .ok (endedTask (begunTask u f d σ) a) := by
    have back : ({ a.signal (.complete ⟨σ, d, .fresh u 0⟩ (.flows []) (.values []) .outward) with batchSignals := [] } : State) = a := by
      rw [signal_eq, ← queued]
    have quiet : offerFiring ctx (a.signal (.complete ⟨σ, d, .fresh u 0⟩ (.flows []) (.values []) .outward)) = false := off _ (by rw [signal_eq])
    unfold absorb
    rw [signal_eq] at back quiet ⊢
    simp only [queued, List.nil_append, List.drop_zero, signalWork, finishOf?, plain.schedule, none_, Option.map_none,
      Option.isNone_none, Bool.true_and, List.take_zero] at back quiet ⊢
    simp only [quiet, Bool.not_false, ite_true]
    rw [back, Laws.Step.perform_run (by simp [stale]) (by simp [gone, seen])]
    dsimp only
    rw [complete_ended unmarked silent plain typed (found'.trans found) lone']
    rfl
  unfold lift tokenUnit moveToken microStep termRun
  simp only [unrun, seed, Bool.or_self, Bool.false_eq_true, ite_false, bind, Except.bind, deferred_unmarked unmarked, ran, andThen,
    opened, empty, absorbed, cleared, Except.mapError]
  rw [plain.target, conclude_cancelled unoffered silent (by simp [endedTask, recordEnd_eq, withoutRecord_eq, writes'', writes', unwritten])
    (by simp [endedTask, recordEnd_eq, withoutRecord_eq, queued])]
  rfl

/-! ## It is local -/

/-- What the unit clears of what stood before it: no report, which is its own. -/
def Cleared (base : ScopeOccurrenceId) (s : State) (c : Cell) : Prop := c ≠ .idled s.issuing ∧ c ≠ .parkedBy s.issuing ∧ Clears base s c

inductive TermReads (u : UnitKey) (σ : ScopeOccurrenceId) (s : State) : Cell → Prop where
  | own {c} : Owns u c → TermReads u σ s c
  | placed {c} : Placed s σ c → TermReads u σ s c
  | cleared {c} : Cleared σ s c → ¬ c.Scan → TermReads u σ s c

def TermWrites (u : UnitKey) (σ : ScopeOccurrenceId) (s : State) (c : Cell) : Prop := Owns u c ∨ Cleared σ s c

theorem term_covers {u : UnitKey} {σ : ScopeOccurrenceId} {s : State} (c : Cell) (writes : TermWrites u σ s c) (keyed : ¬ c.Scan) : TermReads u σ s c :=
  writes.elim .own fun cleared => .cleared cleared keyed

/-- What names a place in a state that holds fewer scope occurrences and no other owner of one. -/
theorem Placed.sub {s t : State} {base : ScopeOccurrenceId} {c : Cell}
    (scopes : ∀ (x : ScopeOccurrenceId) (entry : ScopeOccurrence), t.scopeMap[x]? = some entry → s.scopeMap[x]? = some entry)
    (records : ∀ (x : ScopeOccurrenceId) (entry : ScopeOccurrence) (o : OccurrenceId) (owner : Occurrence), s.scopeMap[x]? = some entry →
      entry.occurrence = some o → t.occurrenceMap[o]? = some owner → s.occurrenceMap[o]? = some owner)
    (placed : Placed t base c) : Placed s base c := by
  cases placed with
  | scope above => exact .scope above
  | owner above found owned => exact .owner above (scopes _ _ found) owned
  | home above found owned stands at_ => exact .home above (scopes _ _ found) owned (records _ _ _ _ (scopes _ _ found) owned stands) at_
  | instanceId => exact .instanceId
  | calls above => exact .calls above

/-- What clearing a scope occurrence reaches once the unit began its own occurrence there is its own, or stood before. -/
theorem opened_clears {program : Program} {s : State} (formed : WellFormed program s) (idle : s.issuing = .ofRoot .seed) {u : UnitKey} {f : FlowId}
    {d : ElementId} {σ : ScopeOccurrenceId} {type_ : String} {c : Cell} (clears : Clears σ (openedTask u f d σ type_ s).1 c) :
    TermWrites u σ s c := by
  obtain ⟨scopes, _, _, _, items, _, _, _, _, _, entered, slots, _⟩ := openedTask_kept (u := u) (f := f) (d := d) (σ := σ) (type_ := type_) s
  obtain ⟨records, tokens, _, instance_, _⟩ := openedTask_maps (u := u) (f := f) (d := d) (σ := σ) (type_ := type_) s
  have own : Of u (⟨σ, d, .fresh u 0⟩ : OccurrenceId).ordinal := ⟨0, rfl⟩
  have stood : ∀ {id : OccurrenceId} {o : Occurrence}, (openedTask u f d σ type_ s).1.occurrenceMap[id]? = some o →
      (id = ⟨σ, d, .fresh u 0⟩ ∧ o = begunTask u f d σ) ∨ s.occurrenceMap[id]? = some o := fun {id o} found => by
    rw [records, Std.ExtTreeMap.getElem?_insert] at found
    split at found
    · rename_i same
      exact .inl ⟨(Std.LawfulEqCmp.eq_of_compare same).symm, (Option.some.inj found).symm⟩
    · exact .inr found
  have keys : ∀ o : Occurrence, key (openedTask u f d σ type_ s).1 o = key s o := fun o => by
    have := instanceOf_seen (base := o.scope) (s := s) (s' := (openedTask u f d σ type_ s).1)
      (fun c seen => by cases seen with | scope _ => simp [Cell.Agree, scopes]) (by simp [Cell.Agree, instance_])
    simp only [key, this]
  cases clears with
  | running => exact .inl .running
  | idled => rw [entered]; exact .inl .idled
  | reported => rw [entered]; exact .inl .reported
  | run inside found => exact .inr ⟨nofun, nofun, .run inside (slots ▸ found)⟩
  | retained inside found => exact .inr ⟨nofun, nofun, .retained inside (slots ▸ found)⟩
  | scope inside found => exact .inr ⟨nofun, nofun, .scope inside (scopes ▸ found)⟩
  | scopeOrdinal inside found => exact .inr ⟨nofun, nofun, .scopeOrdinal inside (scopes ▸ found)⟩
  | occurrenceOrdinal inside found => exact .inr ⟨nofun, nofun, .occurrenceOrdinal inside (scopes ▸ found)⟩
  | binding name inside found => exact .inr ⟨nofun, nofun, .binding name inside (scopes ▸ found)⟩
  | bound inside found => exact .inr ⟨nofun, nofun, .bound inside (scopes ▸ found)⟩
  | calls inside found => exact .inr ⟨nofun, nofun, .calls inside (scopes ▸ found)⟩
  | owners inside found named => exact .inr ⟨nofun, nofun, .owners inside (scopes ▸ found) named⟩
  | left inside found named => exact .inr ⟨nofun, nofun, .left inside (scopes ▸ found) named⟩
  | body inside found => exact .inr ⟨nofun, nofun, .body inside (slots ▸ found)⟩
  | record inside found =>
    rcases stood found with ⟨rfl, _⟩ | before
    · exact .inl (.record own)
    · exact .inr ⟨nofun, nofun, .record inside before⟩
  | itemOrdinal inside found =>
    rcases stood found with ⟨rfl, _⟩ | before
    · exact .inl (.itemOrdinal own)
    · exact .inr ⟨nofun, nofun, .itemOrdinal inside before⟩
  | ref inside found =>
    rcases stood found with ⟨rfl, rfl⟩ | before
    · exact .inl (.ref ⟨1, rfl⟩)
    · rw [keys]; exact .inr ⟨nofun, nofun, .ref inside before⟩
  | item inside found => exact .inr ⟨nofun, nofun, .item inside (items ▸ found)⟩
  | itemsWhere inside found hit => exact .inr ⟨nofun, nofun, .itemsWhere inside (items ▸ found) hit⟩
  | attached inside found named => exact .inr ⟨nofun, nofun, .attached inside (items ▸ found) named⟩
  | token inside found =>
    rw [tokens, Std.ExtTreeMap.getElem?_erase] at found
    split at found
    · cases found
    · exact .inr ⟨nofun, nofun, .token inside found⟩
  | parked inside found => exact .inr ⟨nofun, nofun, .parked inside (slots ▸ found)⟩
  | held inside found => exact .inr ⟨nofun, nofun, .held inside (slots ▸ found)⟩
  | heldWhere inside found hit => exact .inr ⟨nofun, nofun, .heldWhere inside (slots ▸ found) hit⟩
  | interrupted inside found => exact .inr ⟨nofun, nofun, .interrupted inside (scopes ▸ found)⟩
  | endRaised inside found =>
    rcases stood found with ⟨rfl, _⟩ | before
    · exact .inl (.endRaised own)
    · exact .inr ⟨nofun, nofun, .endRaised inside before⟩
  | holder member inside => exact .inr ⟨nofun, nofun, .holder (slots ▸ member) inside⟩

/-- The begin leaves what a clearing runs in. -/
theorem opened_clearable {program : Program} {s s' : State} (formed : WellFormed program s') {u : UnitKey} {f : FlowId} {d : ElementId}
    {σ : ScopeOccurrenceId} {type_ : String} (stands : s'.scopeMap[σ]?.isSome = true) (same : SameInside σ s s') :
    Clearable σ (openedTask u f d σ type_ s).1 (openedTask u f d σ type_ s').1 where
  ready := opened_ready formed
  tokens := by
    have taken := takeToken_tokensIn formed.tokensIn u
    have index : (openedTask u f d σ type_ s').1.tokensIn = (s'.takeToken u).tokensIn := by simp [openedTask, beginOccurrence_eq]
    have queue : (openedTask u f d σ type_ s').1.queuedTokens = (s'.takeToken u).queuedTokens := by simp [openedTask, beginOccurrence_eq]
    unfold TokensIndexed
    rw [index, queue]
    exact taken
  records := by rw [(openedTask_kept (u := u) (f := f) (d := d) (σ := σ) (type_ := type_) s').2.2.2.2.2.2.2.2.2.2.2.1]; exact formed.retainedIn
  holders := by rw [(openedTask_kept (u := u) (f := f) (d := d) (σ := σ) (type_ := type_) s').2.2.2.2.2.2.2.2.2.2.2.1]; exact formed.holders
  standing := by rw [(openedTask_kept (u := u) (f := f) (d := d) (σ := σ) (type_ := type_) s').1]; exact stands
  same := openedTask_inside same

/-- **The whole unit of a token that begins a Terminate End is local**, at what it owns, where it stands and what stands in
the scope occurrence it clears. -/
theorem terminate_local {ctx : Ctx} (unmarked : Unmarked ctx.program) (unoffered : Unoffered Registry.hooks ctx) (silent : Unlistened ctx) {u : UnitKey}
    (unseeded : u ≠ .ofRoot .seed) (absorbs : Absorbs ctx u) {f : FlowId} {σ : ScopeOccurrenceId} {d : ElementId} {header : Header}
    {payload : EventPayload} (plain : PlainTerminate ctx f σ d header payload) {type_ : String} (typed : ctx.program.sourceType? d = some type_)
    {s : State} (at_ : Resting ctx.program s) (fresh : s.transitions.contains u = false) (stands : σ ∈ s.scopeMap) :
    LocalAt (fun t => Resting ctx.program t ∧ SameInside σ s t) (lift (tokenUnit Registry.hooks ctx u (.flow f σ source))) ⟨TermReads u σ s, TermWrites u σ s⟩ s := by
  have issuing : s.issuing = .ofRoot .seed := congrArg Prod.fst at_.running
  have absent := unissued_occurrence at_.formed issuing fresh unseeded σ d 0
  have covers := term_covers (u := u) (σ := σ) (s := s)
  have standing := Std.ExtTreeMap.mem_iff_isSome_getElem?.mp stands
  have whole : Resting ctx.program s ∧ SameInside σ s s := ⟨at_, .refl _ _⟩
  refine LocalAt.congr (f := termRun ctx u f d σ type_) ?_ whole fun s' at' agree => ?_
  · have kept := openedTask_kept (u := u) (f := f) (d := d) (σ := σ) (type_ := type_) s
    have maps := openedTask_maps (u := u) (f := f) (d := d) (σ := σ) (type_ := type_) s
    have clearable := opened_clearable (u := u) (f := f) (d := d) (type_ := type_) at_.formed standing (.refl σ s)
    have clears := fun c => opened_clears (c := c) (u := u) (f := f) (d := d) (σ := σ) (type_ := type_) at_.formed issuing
    have ready := opened_ready (u := u) (f := f) (d := d) (σ := σ) (type_ := type_) at_.formed
    unfold termRun
    refine LocalAt.next (Then := fun t => Clearable σ (openedTask u f d σ type_ s).1 t ∧ t.issuing = u) covers
      ((openedTask_local absent).widen (fun c reads => ?_) (fun c owned => .inl owned) fun c written keyed => .inr (covers c written keyed)) whole
      (fun t' o ran => ?_) fun s' t' o at' agree ran => ?_
    · cases reads with
      | own owned => exact .own owned
      | placed placed => exact .placed placed
    · obtain rfl : (openedTask u f d σ type_ s).1 = t' := congrArg Prod.fst (Except.ok.inj ran)
      have entered := kept.2.2.2.2.2.2.2.2.2.2.1
      have cleared := clearInside_kept (le := ctx.positionLe) (openedTask u f d σ type_ s).1 σ ⟨σ, d, .fresh u 0⟩ ready
      refine LocalAt.next (Then := Standing (begunTask u f d σ) u) covers
        (((clear_local clearable).weaken fun _ both => both.1).widen (fun c reads => ?_) (fun c written => clears c written)
          fun c written keyed => .inr (covers c written keyed)) ⟨clearable, entered⟩
        (fun a _ ran => ?_) fun s' a _ at' agree ran => ?_
      · cases reads with
        | cleared written keyed => exact covers c (clears c written) keyed
        | above above => exact .placed (.scope above)
        | instanceId => exact .placed .instanceId
      · cases ok_state ran
        have stands' : Standing (begunTask u f d σ) u ((openedTask u f d σ type_ s).1.clearInside ctx.positionLe σ [⟨σ, d, .fresh u 0⟩]) :=
          ⟨cleared.2.2.2.2.2.2.2.1.trans entered, cleared.1.trans kept.2.2.2.2.2.2.2.2.2.2.2.2⟩
        refine LocalAt.next (Then := fun s => s.issuing = u) covers
          ((endedTask_local ⟨0, rfl⟩ ⟨1, rfl⟩ stands').widen (fun c reads => ?_) (fun c owned => .inl owned)
            fun c written keyed => .inr (covers c written keyed)) stands'
          (fun e _ ran => ?_) fun s' e _ at' _ ran => ?_
        · cases reads with
          | own owned => exact .own owned
          | placed placed =>
            refine .placed (placed.sub (fun x entry found => kept.1 ▸ cleared.2.2.1 x entry found) fun x entry o owner found owned stood => ?_)
            obtain ⟨draft, made⟩ := clearInside_eq (le := ctx.positionLe) (openedTask u f d σ type_ s).1 σ [⟨σ, d, .fresh u 0⟩]
            rw [made] at stood
            dsimp only at stood
            rw [Std.ExtTreeMap.getElem?_filter'] at stood
            have before := (Option.filter_eq_some_iff.mp stood).1
            have other : (⟨σ, d, .fresh u 0⟩ : OccurrenceId) ≠ o := fun same =>
              ownerless at_.formed absent entry (mem_scopeList.mpr ⟨_, found⟩) (owned.trans (congrArg some same.symm))
            rw [maps.1, Std.ExtTreeMap.getElem?_insert] at before
            simpa [other] using before
        · have entered' : e.issuing = u := by
            cases ok_state ran
            simp [endedTask, recordEnd_eq, withoutRecord_eq, stands'.issuing]
          refine LocalAt.next (Then := fun _ => True) covers
            ((batchEnded_at (Holds := fun s => s.issuing = u) entered' entered').widen (fun c owned => .own owned) (fun c owned => .inl owned)
              fun c written keyed => .inr (covers c written keyed)) entered'
            (fun _ _ _ => reported_local.widen (fun _ h => h.elim) (fun _ h => h.elim) fun c written keyed => .inr (covers c written keyed))
            fun _ _ _ _ _ _ => trivial
        · cases ok_state ran
          simp [endedTask, recordEnd_eq, withoutRecord_eq, at'.issuing]
      · cases ok_state ran
        have cleared' := clearInside_kept (le := ctx.positionLe) s' σ ⟨σ, d, .fresh u 0⟩ at'.1.ready
        exact ⟨cleared'.2.2.2.2.2.2.2.1.trans at'.2, cleared'.1.trans ((at'.1.same.records ⟨σ, d, .fresh u 0⟩ (atOrBelow_suffix.mpr (List.suffix_refl _))).trans
          kept.2.2.2.2.2.2.2.2.2.2.2.2)⟩
    · cases ok_state ran
      exact ⟨opened_clearable at'.1.formed (by rw [at'.2.scopes σ (atOrBelow_suffix.mpr (List.suffix_refl _))]; exact standing) at'.2,
        (openedTask_kept (u := u) (f := f) (d := d) (σ := σ) (type_ := type_) s').2.2.2.2.2.2.2.2.2.2.1⟩
  · have ran := agree _ (.own .transition)
    simp only [Cell.Agree] at ran
    exact tokenUnit_terminate at'.1 unmarked unoffered silent unseeded
      (by rw [← fresh, Std.ExtTreeMap.contains_eq_isSome_getElem?, Std.ExtTreeMap.contains_eq_isSome_getElem?, ran]) absorbs plain typed
      (stands_of at'.1.formed (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [at'.2.scopes σ (atOrBelow_suffix.mpr (List.suffix_refl _))]; exact standing)))

/-! ## What it leaves -/

theorem NoEmpty.tokensTake (scopes : List ScopeOccurrenceId) : ∀ (taken : TokenIndex × List UnitKey × List ScopeOccurrenceId), NoEmpty taken.1 →
    NoEmpty (scopes.foldl tokensTakeOne taken).1 := by
  induction scopes with
  | nil => exact fun _ full => full
  | cons scope rest ih => exact fun taken full => ih _ (NoEmpty.erase full scope)

theorem clearInside_compact {s : State} (at_ : Compact s) (base : ScopeOccurrenceId) (keep : List OccurrenceId) : Compact (s.clearInside le base keep) := by
  obtain ⟨draft, made⟩ := clearInside_eq (le := le) s base keep
  rw [made]
  constructor <;> dsimp only
  · exact NoZero.unmark at_.busyCount
  · exact NoZero.unmark at_.calledIn
  · exact at_.offerRounds
  · exact NoEmpty.tokensTake _ _ at_.tokensIn
  · exact NoEmpty.reachUnmark at_.reachIn
  · have runs := dropScopes_compact at_.registry (s.subtree le base)
    exact ⟨runs.holders, runs.resumes, runs.triggers, dropRetained_compact at_.registry.retainedIn _⟩

/-- Clearing a scope occurrence leaves alone what one that lies apart of it holds. -/
theorem clear_confined {base other : ScopeOccurrenceId} {s : State} (at_ : Clearable base s s) (apart : ∀ {x}, Above x base → Above x other → False)
    (keep : List OccurrenceId) : SameInside other s (s.clearInside le base keep) := by
  obtain ⟨_, _, kept⟩ := clear_local (le := le) (keep := keep) at_ s at_ (fun c _ => .refl c s) _ () rfl
  have left : ∀ c, ¬ Clears base s c → c.Agree s (s.clearInside le base keep) := fun c unwritten => ((kept c).2 unwritten).1
  obtain ⟨draft, made⟩ := clearInside_eq (le := le) s base keep
  refine ⟨fun x h => left (.scope x) fun clears => ?_, fun x h => left (.record x) fun clears => ?_, fun x h => left (.item x) fun clears => ?_,
    fun unit token h => ⟨fun found => ?_, fun found => Eq.trans (left (.token unit) fun clears => ?_) found⟩, fun x h => left (.parked x) fun clears => ?_,
    fun x h => left (.held x) fun clears => ?_, fun x h => left (.run x) fun clears => ?_,
    fun issue record h => ⟨fun found => ?_, fun found => Eq.trans (left (.retained issue) fun clears => ?_) found⟩,
    fun id run h => ⟨fun found => ?_, fun found => Eq.trans (left (.body id) fun clears => ?_) found⟩⟩
  · cases clears with | scope inside _ => exact apart (above_of_below inside) (above_of h)
  · cases clears with | record inside _ => exact apart (above_of inside) (above_of h)
  · cases clears with | item inside _ => exact apart (above_of inside) (above_of h)
  · rw [made] at found
    dsimp only at found
    rw [Range.foldl_erase_getElem?] at found
    split at found
    · cases found
    · exact found
  · cases clears with | token inside stood => cases Option.some.inj (stood.symm.trans found); exact apart (above_of inside) (above_of h)
  · cases clears with | parked inside _ => exact apart (above_of inside) (above_of h)
  · cases clears with | held inside _ => exact apart (above_of inside) (above_of h)
  · cases clears with | run inside _ => exact apart (above_of inside) (above_of h)
  · rw [made] at found
    dsimp only at found
    rw [dropRetainedIn_retained at_.records, Std.ExtTreeMap.getElem?_filter'] at found
    exact (Option.filter_eq_some_iff.mp found).1
  · cases clears with | retained inside stood => cases Option.some.inj (stood.symm.trans found); exact apart (above_of_below inside) (above_of h)
  · rw [made] at found
    dsimp only at found
    rcases clearRuns_kept (owner := fun body => (s.scopeOf? body).bind (·.occurrence)) (k := id) (s.subtree le base) s.slots.multiInstanceMap with none_ | same
    · exact (nomatch found.symm.trans none_)
    · exact same.symm.trans found
  · cases clears with | body inside stood => cases Option.some.inj (stood.symm.trans found); exact apart (above_of inside) (above_of h)

/-- Ending the occurrence a unit began leaves alone what every scope occurrence it lies outside of holds. -/
theorem endedTask_confined {base : ScopeOccurrenceId} {occurrence : Occurrence} (outside : ¬ Above occurrence.id.scope base) (s : State) :
    SameInside base s (endedTask occurrence s) := by
  unfold endedTask
  rw [recordEnd_eq, withoutRecord_eq]
  refine ⟨fun _ _ => rfl, fun id inside => ?_, fun _ _ => rfl, fun _ _ _ => .rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => .rfl, fun _ _ _ => .rfl⟩
  have other : occurrence.id ≠ id := fun same => outside (atOrBelow_suffix.mp (by rw [← same] at inside; exact inside))
  simp [Std.ExtTreeMap.getElem?_erase, other]

theorem clearInside_signals (s : State) (base : ScopeOccurrenceId) (keep : List OccurrenceId) :
    (s.clearInside le base keep).queuedSignals = s.queuedSignals := by
  obtain ⟨draft, made⟩ := clearInside_eq (le := le) s base keep
  rw [made]

theorem termRun_indexes {ctx : Ctx} {u : UnitKey} {f : FlowId} {d : ElementId} {σ : ScopeOccurrenceId} {type_ : String} {s t : State}
    (at_ : Resting ctx.program s) (ran : termRun ctx u f d σ type_ s = .ok (t, ())) :
    Compact t ∧ VarsBound t ∧ runningOf t = (.ofRoot .seed, 0, [], [], [], [], {}) ∧ t.queuedSignals = s.queuedSignals := by
  obtain ⟨a, _, opened, ran⟩ := andThen_split ran
  obtain ⟨b, _, clears, ran⟩ := andThen_split ran
  obtain ⟨c, _, ends_, ran⟩ := andThen_split ran
  obtain ⟨e, _, ended, last⟩ := andThen_split ran
  obtain rfl := congrArg Prod.fst (Except.ok.inj opened)
  have clears := ok_state clears
  have ends_ := ok_state ends_
  have ended := ok_state ended
  have last := ok_state last
  dsimp only at clears ends_ ended last
  obtain ⟨scopes, variables, _, _, _, _, signals, _⟩ := openedTask_kept (u := u) (f := f) (d := d) (σ := σ) (type_ := type_) s
  have queue := (openedTask_maps (u := u) (f := f) (d := d) (σ := σ) (type_ := type_) s).2.2.2.2
  have openedBound : VarsBound (openedTask u f d σ type_ s).1 := at_.bound.frame scopes variables
  have compactB : Compact b := clears ▸ clearInside_compact (openedTask_compact at_.compact u f d σ type_) σ _
  have boundB : VarsBound b := clears ▸ clearInside_bound openedBound (scopes ▸ at_.formed.distinct.scopesKeyed) σ _
  have signalsB : b.queuedSignals = s.queuedSignals := by rw [clears, clearInside_signals, queue]
  have batchB : b.batchSignals = [] := by
    obtain ⟨draft, made⟩ := clearInside_eq (le := ctx.positionLe) (openedTask u f d σ type_ s).1 σ [⟨σ, d, .fresh u 0⟩]
    rw [clears, made]
    exact signals.trans (congrArg (·.2.2.2.1) at_.running)
  have compactC : Compact c := ends_ ▸ recordEnd_compact (withoutRecord_compact compactB _) _ _
  have boundC : VarsBound c := ends_ ▸ boundB.frame (by simp [endedTask, recordEnd_eq, withoutRecord_eq]) (by simp [endedTask, recordEnd_eq, withoutRecord_eq])
  have signalsC : c.queuedSignals = s.queuedSignals := by rw [ends_, ← signalsB]; simp [endedTask, recordEnd_eq, withoutRecord_eq]
  have batchC : c.batchSignals = [] := by rw [ends_, ← batchB]; simp [endedTask, recordEnd_eq, withoutRecord_eq]
  subst ended last
  have compact : Compact (batchEnded u (.arrive f) (some d) σ c) :=
    (queueBatch_compact (journalDraft_compact compactC u (.arrive f) (some d) σ) u fun _ => none).congr rfl rfl rfl rfl rfl
  have bound : VarsBound (batchEnded u (.arrive f) (some d) σ c) :=
    boundC.frame (by simp [batchEnded, queueBatch_grouped_eq, journalDraft_eq]) (by simp [batchEnded, queueBatch_grouped_eq, journalDraft_eq])
  exact ⟨compact.congr rfl rfl rfl rfl rfl, bound.frame rfl rfl, by simp [runningOf, batchEnded, queueBatch_grouped_eq, journalDraft_eq],
    by rw [← signalsC]; simp [batchEnded, queueBatch_grouped_eq, journalDraft_eq, batchC]⟩

/-- The unit leaves what it found between units. -/
theorem terminate_settled {ctx : Ctx} {s t : State} (unmarked : Unmarked ctx.program) (unoffered : Unoffered Registry.hooks ctx) (silent : Unlistened ctx) (at_ : Settled ctx.program s)
    {u : UnitKey} (absorbs : Absorbs ctx u) {f : FlowId} {σ : ScopeOccurrenceId}
    (queued : s.queuedTokens[u]? = some (.flow f σ source)) {d : ElementId} {header : Header} {payload : EventPayload}
    (plain : PlainTerminate ctx f σ d header payload) {type_ : String} (typed : ctx.program.sourceType? d = some type_)
    (ran : tokenUnit Registry.hooks ctx u (.flow f σ source) s = .ok t) : Settled ctx.program t := by
  obtain ⟨formed, between⟩ := tokenUnit_formed at_.formed at_.between queued ran
  obtain ⟨fresh, unseeded⟩ := ran_fresh ran
  have staged := tokenUnit_terminate (source := source) at_.toResting unmarked unoffered silent unseeded fresh absorbs plain typed
    (stands_of at_.formed (queued_stands at_.formed queued))
  obtain ⟨compact, bound, running, -⟩ := termRun_indexes at_.toResting (staged ▸ lift_ok.mpr ran)
  exact { formed, compact, quiet := tokenUnit_unreported ran, running, bound, between }

/-! ## What it owes the law -/

/-- What the unit does, in the law's vocabulary: it removes all that lies within the scope occurrence it stands in, but the
element that scope occurrence is an occurrence of. -/
def terminateEffect (σ : ScopeOccurrenceId) (d : ElementId) (entry : ScopeOccurrence) (s : State) : Bridge.Effect where
  opens _ := False
  uses _ := False
  ends _ := False
  reads _ := False
  writes _ := False
  removes removed := removed = fun place => Laws.State.Within s place.scope σ ∧ entry.element ≠ some place.element
  places place := place = ⟨σ, d⟩

/-- The region beginning the element removes. -/
def terminated (header : Header) : Laws.Flow.Region := { source := header.id, root := header.parent, inclusive := false }

theorem interior_of {program : Program} {region : Laws.Flow.Region} {entry : ScopeOccurrence} (anchors : Removal.Anchors program region entry)
    (exclusive : region.inclusive = false) : Interior program entry := fun id named => by
  cases anchors with
  | root _ here found level => rw [named] at here; cases here; exact ⟨_, found, .inl (level exclusive)⟩
  | level _ _ _ _ calls =>
    cases calls id named with
    | intro found active _ _ => exact ⟨_, found, .inr (by rw [active]; rfl)⟩

theorem within_of_above {program : Program} {s : State} (formed : WellFormed program s) {x base : ScopeOccurrenceId} (stands : x ∈ s.scopeMap)
    (base_ : base ∈ s.scopeMap) (above : Above x base) : Laws.State.Within s x base := by
  have ids : ∀ {y : ScopeOccurrenceId}, y ∈ s.scopeMap → ∃ entry ∈ s.scopes, entry.id = y := fun {y} inside => by
    obtain ⟨entry, found⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp inside)
    exact ⟨entry, by rw [scopes_eq]; exact mem_scopeList.mpr ⟨_, found⟩, formed.distinct.scopesKeyed _ _ found⟩
  refine (subtree_iff (le := fun _ _ => true) formed (List.mem_map.mpr (ids base_)) x).mp ((mem_subtree_scopes formed.distinct.scopesKeyed _ _ _).mpr ?_)
  by_cases same : x = base
  · exact .inl same
  · obtain ⟨entry, member, named⟩ := ids stands
    have inside := atOrBelow_suffix.mpr above
    rw [atOrBelow_def] at inside
    exact .inr ⟨entry, member, named, by simpa [same, Ne.symm same] using inside⟩

theorem above_of_within {program : Program} {s : State} (formed : WellFormed program s) {x base : ScopeOccurrenceId} (base_ : base ∈ scopeIds s)
    (within : Laws.State.Within s x base) : Above x base := by
  have inside := (mem_subtree_scopes formed.distinct.scopesKeyed _ _ _).mp ((subtree_iff (le := fun _ _ => true) formed base_ x).mpr within)
  rcases inside with rfl | ⟨_, _, _, below_⟩
  · exact List.suffix_refl _
  · exact above_of_below below_

theorem terminate_reaches {program : Program} {s : State} (formed : WellFormed program s) {σ : ScopeOccurrenceId} {d : ElementId} {entry : ScopeOccurrence}
    (found : s.scopeMap[σ]? = some entry) {header : Header} (anchors : Removal.Anchors program (terminated header) entry) :
    Reaches program s (terminateEffect σ d entry s) σ :=
  ⟨entry, _, found, interior_of anchors rfl, rfl, fun _ stands above other =>
    ⟨within_of_above formed stands (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl)) above, other⟩⟩

/-- **The unit stays within the account of any unit of work that reaches its element**: it removes what its region removes. -/
theorem terminate_sound {program : Program} {unit : Laws.Flow.WorkUnit} {header : Header} {payload : EventPayload}
    (role : payload.role = .throw .terminate) {chain : List ElementId}
    (walked : Laws.Flow.Walked program unit (.enters (.event header payload)) chain) {s : State} (formed : WellFormed program s) {σ : ScopeOccurrenceId}
    (d : ElementId) {entry : ScopeOccurrence} (found : s.scopeMap[σ]? = some entry) (anchors : Removal.Anchors program (terminated header) entry) :
    Bridge.Sound program (Removal.RunRemoves program s) (unit.account program) (terminateEffect σ d entry s) where
  reads _ read := read.elim
  writes _ written := written.elim
  opens _ opened := opened.elim
  uses _ used := used.elim
  ends _ ended := ended.elim
  withdraws removed removes := by
    cases removes
    refine ⟨terminated header, ⟨_, _, walked, .inl ⟨.inr ⟨.terminate, ⟨header, payload, Laws.IL.event?_event header payload,
      by simp only [EventPayload.throw?, role]⟩, by simp only [throwView]⟩, by rw [Laws.IL.header_event]; rfl⟩⟩, .inr fun place reached => .inr ⟨entry, ?_⟩⟩
    exact ⟨by rw [scopes_eq]; exact mem_scopeList.mpr ⟨_, found⟩, anchors, (formed.distinct.scopesKeyed _ _ found).symm ▸ reached.1,
      fun same => absurd same reached.2⟩

/-- What the unit reaches lies within the scope occurrence it stands in. -/
theorem terminate_within {program : Program} {s : State} (formed : WellFormed program s) {σ base : ScopeOccurrenceId} {d : ElementId} {entry : ScopeOccurrence}
    (found : s.scopeMap[σ]? = some entry) (reaches : Reaches program s (terminateEffect σ d entry s) base) : Above base σ := by
  obtain ⟨holder, _, stands, _, rfl, all⟩ := reaches
  have standing : ∀ {x : ScopeOccurrenceId} {e}, s.scopeMap[x]? = some e → x ∈ s.scopeMap := fun found =>
    Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl)
  have σ_ : σ ∈ scopeIds s := List.mem_map.mpr ⟨entry, by rw [scopes_eq]; exact mem_scopeList.mpr ⟨_, found⟩, formed.distinct.scopesKeyed _ _ found⟩
  by_cases blank : holder.element = some ⟨""⟩
  · exact above_of_within formed σ_ (all ⟨base, ⟨"x"⟩⟩ (standing stands) (List.suffix_refl _) (by rw [blank]; simp)).1
  · exact above_of_within formed σ_ (all ⟨base, ⟨""⟩⟩ (standing stands) (List.suffix_refl _) blank).1

/-- How the unit lies beside another removal: it runs where its token stands, and an Event is no scope occurrence's element. -/
theorem terminate_beside {ctx : Ctx} {u : UnitKey} {f : FlowId} {σ : ScopeOccurrenceId} {d : ElementId} {header : Header} {payload : EventPayload}
    (plain : PlainTerminate ctx f σ d header payload) {s : State} (formed : WellFormed ctx.program s) (queued : s.queuedTokens[u]? = some (.flow f σ source))
    {entry : ScopeOccurrence} (found : s.scopeMap[σ]? = some entry) (anchors : Removal.Anchors ctx.program (terminated header) entry) {W : Cell → Prop} :
    Beside ctx.program u s (terminateEffect σ d entry s) ⟨TermReads u σ s, W⟩ where
  stands _ places := by cases places; exact Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl)
  seat token seated := ⟨⟨σ, d⟩, rfl, by rw [queued] at seated; cases seated; exact (busyScope_flow f σ source).symm⟩
  named _ names := names.elim False.elim False.elim
  seen _ _ _ reads := by
    cases reads with
    | own owned => cases owned
    | placed placed => cases placed
    | cleared _ keyed => exact (keyed trivial).elim
  outside _ places _ _ _ _ interior named := by
    cases places
    obtain ⟨element, stands, level | active⟩ := interior d named
    · rw [plain.found] at stands; cases stands; rw [Laws.IL.scope?_event] at level; cases level
    · rw [plain.found] at stands; cases stands; rw [Laws.IL.activity?_event] at active; cases active
  rooted _ reaches := ⟨⟨σ, d⟩, rfl, terminate_reaches formed found anchors, terminate_within formed found reaches⟩

/-- The unit leaves alone what every scope occurrence that lies apart of the one it clears holds. -/
theorem terminate_confined {ctx : Ctx} (unmarked : Unmarked ctx.program) (unoffered : Unoffered Registry.hooks ctx) (silent : Unlistened ctx) {u : UnitKey} (absorbs : Absorbs ctx u)
    {f : FlowId} {σ : ScopeOccurrenceId} {d : ElementId} {header : Header} {payload : EventPayload} (plain : PlainTerminate ctx f σ d header payload)
    {type_ : String} (typed : ctx.program.sourceType? d = some type_) {s t : State} (at_ : Settled ctx.program s)
    (queued : s.queuedTokens[u]? = some (.flow f σ source)) (ran : tokenUnit Registry.hooks ctx u (.flow f σ source) s = .ok t) {base : ScopeOccurrenceId}
    (outside : ¬ Above σ base) (around : ¬ Above base σ) : SameInside base s t := by
  obtain ⟨fresh, unseeded⟩ := ran_fresh ran
  have stands := queued_stands at_.formed queued
  have ran' : termRun ctx u f d σ type_ s = .ok (t, ()) := tokenUnit_terminate at_.toResting unmarked unoffered silent unseeded fresh absorbs plain typed
    (stands_of at_.formed stands) ▸ lift_ok.mpr ran
  obtain ⟨a, _, opened, ran⟩ := andThen_split ran'
  obtain ⟨b, _, clears, ran⟩ := andThen_split ran
  obtain ⟨c, _, ends_, ran⟩ := andThen_split ran
  obtain ⟨e, _, ended, last⟩ := andThen_split ran
  obtain rfl := congrArg Prod.fst (Except.ok.inj opened)
  have clearable := opened_clearable (u := u) (f := f) (d := d) (type_ := type_) at_.formed (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp stands) (.refl σ s)
  have first := openedTask_confined (d := d) (type_ := type_) queued outside
  have second := clear_confined (le := ctx.positionLe) clearable (fun one two => (above_linear one two).elim outside around) [⟨σ, d, .fresh u 0⟩]
  have unbatched : c.batchTokens = [] := by
    obtain ⟨draft, made⟩ := clearInside_eq (le := ctx.positionLe) (openedTask u f d σ type_ s).1 σ [⟨σ, d, .fresh u 0⟩]
    rw [ok_state ends_, ok_state clears]
    simp [endedTask, recordEnd_eq, withoutRecord_eq, made, (openedTask_maps (u := u) (f := f) (d := d) (σ := σ) (type_ := type_) s).2.2.1,
      show s.batchTokens = [] from congrArg (·.2.2.1) at_.running]
  have third := endedTask_confined (base := base) (occurrence := begunTask u f d σ) outside b
  rw [ok_state last, ok_state ended]
  have clears := ok_state clears
  have ends_ := ok_state ends_
  dsimp only at clears ends_
  rw [← clears] at second
  rw [← ends_] at third
  exact (((first.trans second).trans third).trans (.of (by simp [batchEnded, queueBatch_grouped_eq, journalDraft_eq]) (by simp [batchEnded, queueBatch_grouped_eq, journalDraft_eq])
    (by simp [batchEnded, queueBatch_grouped_eq, journalDraft_eq]) (by simp [batchEnded, queueBatch_grouped_eq, journalDraft_eq, unbatched])
    (by simp [batchEnded, queueBatch_grouped_eq, journalDraft_eq]))).trans (.of rfl rfl rfl rfl rfl)

/-- What the Terminate End's unit owes, beside another removal or not. -/
theorem terminate_owed {ctx : Ctx} (unmarked : Unmarked ctx.program) (unoffered : Unoffered Registry.hooks ctx) (silent : Unlistened ctx) {u : UnitKey}
    (unseeded : u ≠ .ofRoot .seed) (absorbs : Absorbs ctx u) {f : FlowId} {σ : ScopeOccurrenceId} {d : ElementId} {header : Header}
    {payload : EventPayload} (plain : PlainTerminate ctx f σ d header payload) {type_ : String} (typed : ctx.program.sourceType? d = some type_)
    {s : State} (at_ : Settled ctx.program s) (fresh : s.transitions.contains u = false) {entry : ScopeOccurrence}
    (found : s.scopeMap[σ]? = some entry) (anchors : Removal.Anchors ctx.program (terminated header) entry) (queued : s.queuedTokens[u]? = some (.flow f σ source)) :
    Owed Registry.hooks ctx (.token u (.flow f σ source)) u s (terminateEffect σ d entry s) True := by
  refine token_owed ?_ (fun at_ queued ran => terminate_settled unmarked unoffered silent at_ absorbs queued plain typed ran)
    fun _ _ ran _ _ outside gone => terminate_confined unmarked unoffered silent absorbs plain typed at_ queued ran (outside _ rfl) (gone σ (terminate_reaches at_.formed found anchors))
  have reaches := terminate_reaches (d := d) at_.formed found anchors
  have stands : σ ∈ s.scopeMap := Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl)
  refine ⟨_, (terminate_local unmarked unoffered silent unseeded absorbs plain typed at_.toResting fresh stands).weaken
    fun _ keeping => ⟨keeping.1, keeping.2 σ reaches⟩, ⟨fun c writes => ?_, fun c reads => ?_⟩, .own .taken,
    fun _ => terminate_beside plain at_.formed queued found anchors⟩
  · exact writes.elim .own fun cleared => .removed reaches cleared.1 cleared.2.1 cleared.2.2
  · cases reads with
    | own owned => exact .own owned
    | placed placed => exact .placed (place := ⟨σ, d⟩) rfl stands placed
    | cleared cleared keyed => exact .removing reaches keyed cleared.1 cleared.2.1 cleared.2.2

end Kernel.Proofs.Concurrency.Equal
