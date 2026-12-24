module

public import Arrived
import all Arrived
import all Own
import all Offer
import all Offered
import all Carried
import all Hosted
import all Hung
import all Caught
import all Kernel.State.Summarized
import all Kernel.Laws.State.Summarized
import all Begun
import all Standing
import all Pair
import all Jobs
import all Opens
import all Leads
import all EqualTask
import all EqualBegin
import all EqualCompact
import all EqualSettled
import all EqualWrite
import all Kernel.Step.Release
import all Kernel.Step.Jobs
import all Kernel.Step.Finish
import all Kernel.Step.Commit
import all Kernel.Step.Order
import all Kernel.State.Token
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
import all Kernel.Feature.Flow
import all Kernel.Feature.Subscriptions
import all Kernel.Feature.Subscriptions.Conditions

/-! # Spike (K5b, second trial): a token that begins a User Task with boundaries

The token real stretches start with: it begins the task, opens its boundaries, evaluates their Conditions, and queues the firing of each that
holds; an interrupting one keeps the task's work from beginning. Every boundary here interrupts. Four hooks in one unit, and a batch the state
decides. -/

@[expose] public section

namespace K5bHosts

open Kernel Kernel.Step Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bOffered K5bUnit K5bStages K5bPlain K5bWaking K5bWipes K5bCarried K5bLeaves K5bOpens K5bSignalled K5bArrived K5bHung
open Kernel.Laws.State hiding ordered HangsOn Fired
open Kernel.Laws.Step (journalDraft_eq groupsFresh_nil queueReleases_eq)
open Kernel.Feature.Subscriptions
open K5bAccuracy (Wired)
open K5bHosted (begunRun hostRun boundaryOne openBegun_run openBegun_held)
open K5bBegins (Hosting begunItems begunRest awaited awaited_blind begunItems_woken begunItems_same begun_parts)
open K5bEvaluates (takes takes_seen)
open K5bQ3.Offer (chain contested finish fireAll_eq)
open K5bOwn (settled_kept settled_runs ownCells own_covers own_told evaluated evaluated_kept paired mem_paired)

local instance : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t u : State} {v : UnitKey} {flow : FlowId} {source : Option FlowSource} {task : ElementId} {scope : ScopeOccurrenceId} {header : Header} {payload : ActivityPayload}
  {work : UserWork} {type_ : String} {element : ElementId}

/-- A User Task whose begin opens its boundaries, each interrupting, evaluates them and opens its item. -/
structure HostTask (ctx : Ctx) (task : ElementId) (header : Header) (payload : ActivityPayload) (work : UserWork) : Prop where
  declared : ctx.program.element? task = some (.activity header payload)
  user : payload.work = .user work
  unmapped : payload.envelope.inputs = []
  unframed : ctx.program.framesElement (.activity header payload) = false
  bounded : payload.envelope.boundaries.isEmpty = false
  cuts : ∀ boundary ∈ payload.envelope.boundaries, ∃ owner found, ctx.program.boundary? boundary.id = some (owner, found) ∧ found.interrupting = true
  single : payload.envelope.multiInstance = none
  untimed : work.timeouts = []

/-! ## What the unit made so far -/

/-- A signal the unit queues: the firing of an item of its own. -/
def Fires (v : UnitKey) (scope : ScopeOccurrenceId) (signal : Signal) : Prop := ∃ key : ItemKey, signal = .fire key (.condition none) ∧ Of v key.occurrence.ordinal ∧ key.occurrence.scope = scope

/-- The state between two of its hooks, against the one it started from. -/
structure Trail (v : UnitKey) (flow : FlowId) (scope : ScopeOccurrenceId) (task : ElementId) (s t : State) : Prop where
  issuing : t.issuing = v
  scopes : t.scopeMap = s.scopeMap
  owners : t.owners = s.owners
  variables : t.variables = s.variables
  slots : t.slots = s.slots
  tokens : t.queuedTokens = s.queuedTokens.erase v
  queue : t.queuedSignals = s.queuedSignals
  signals : ∀ signal ∈ t.batchSignals, Fires v scope signal
  batch : t.batchTokens = []
  intents : t.batchIntents = []
  writes : t.writes = []
  cancelled : t.draft.cancelled = []
  offered : t.draft.offered = 0
  stands : t.occurrenceMap[(begunTask v flow task scope).id]? = some (begunTask v flow task scope)
  records : ∀ (id : OccurrenceId) o, t.occurrenceMap[id]? = some o → s.occurrenceMap[id]? = some o ∨ Of v id.ordinal ∧ id.scope = scope
  items : ∀ (key : ItemKey) i, t.openItems[key]? = some i → s.openItems[key]? = some i ∨
    Of v key.ordinal ∧ Of v key.occurrence.ordinal ∧ key.occurrence.scope = scope ∧ ∀ h, i.attachedTo = some h → h = (begunTask v flow task scope).id
  kept : ∀ (key : ItemKey) i, s.openItems[key]? = some i → t.openItems[key]? = some i
  compact : Compact t

/-- Nothing waits for the task itself yet. -/
def Unwaited (v : UnitKey) (flow : FlowId) (scope : ScopeOccurrenceId) (task : ElementId) (t : State) : Prop :=
  ∀ (key : ItemKey) i, t.openItems[key]? = some i → key.occurrence ≠ (begunTask v flow task scope).id

theorem trail_begins (unseeded : v ≠ .ofRoot .seed) (start : ArriveStart ctx v flow scope source s) :
    let t := (openedTask v flow task scope type_ s).1
    Trail v flow scope task s t ∧ Unwaited v flow scope task t ∧ t.batchSignals = [] ∧ (∀ (key : ItemKey) i, t.openItems[key]? = some i → i.attachedTo ≠ some (begunTask v flow task scope).id) := by
  intro t
  have run := start.site.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  have absent := start.absent (task := task) unseeded
  obtain ⟨scopes, variables, _, owners, items, _, signals, intents, writes, cancelled, issuing, slots, found⟩ := openedTask_kept (u := v) (f := flow) (d := task) (σ := scope) (type_ := type_) s
  obtain ⟨records, tokens, batch, _⟩ := opened_shape (flow := flow) (type_ := type_) absent
  have none_ := fun (key : ItemKey) i (at_ : t.openItems[key]? = some i) => unwaited start.site.rest.formed absent i (mem_itemList.mpr ⟨key, (show t.openItems = s.openItems from items) ▸ at_⟩)
  have keyed := fun (key : ItemKey) i (at_ : t.openItems[key]? = some i) => start.site.rest.formed.distinct.items _ _ ((show t.openItems = s.openItems from items) ▸ at_)
  refine ⟨{ queue := by simp [t, openedTask, beginOccurrence_eq, takeToken_eq], issuing, scopes, owners, variables, slots, tokens, signals := fun signal inside => ?_, batch := batch.trans run.2.2.1, intents := intents.trans run.2.2.2.2.1, writes := writes.trans run.2.2.2.2.2.1,
            cancelled := cancelled.trans (by rw [run.2.2.2.2.2.2]), offered := ?_, stands := found, records := fun id o at_ => ?_, items := fun key i at_ => .inl (items ▸ at_), kept := fun key i at_ => items ▸ at_,
            compact := openedTask_compact start.site.rest.compact v flow task scope type_ }, fun key i at_ => ?_, signals.trans run.2.2.2.1, fun key i at_ => (none_ key i at_).2⟩
  · rw [show t.batchSignals = [] from signals.trans run.2.2.2.1] at inside; cases inside
  · show (openedTask v flow task scope type_ s).1.draft.offered = 0
    rw [openedTask, beginOccurrence_eq rfl]; simp [takeToken_eq, run.2.2.2.2.2.2]
  · rw [records, Std.ExtTreeMap.getElem?_insert] at at_
    split at at_
    · rename_i same; cases Std.LawfulEqCmp.eq_of_compare same; exact .inr ⟨⟨0, rfl⟩, rfl⟩
    · exact .inl at_
  · rw [← keyed key i at_]; exact (none_ key i at_).1

/-- One opening on the task. -/
theorem Trail.open_ {one : Opened} (trail : Trail v flow scope task s t) (unwaited : Unwaited v flow scope task t) (at_ : Opening v t) (placed : one.scope = scope) (hosts : ∀ id, one.site.host? = some id → id = (begunTask v flow task scope).id)
    (ran : one.step t = .ok u) : Trail v flow scope task s u ∧ Unwaited v flow scope task u ∧ u.batchSignals = t.batchSignals := by
  have compact := (K5bPair.step_leaves ran).1 trail.compact
  have still := (step_keeps at_ ran).2
  unfold Opened.step at ran
  cases picked : one.pick t with
  | error => rw [picked] at ran; cases ran
  | ok found =>
    rw [picked] at ran
    cases found with
    | none => cases ran; exact ⟨trail, unwaited, rfl⟩
    | some made =>
      obtain ⟨kind, released⟩ := made
      cases ran
      obtain ⟨_, _, _, _, shape⟩ := opensAt_shape one.site.role .flow at_ kind one.element one.scope one.site released
      dsimp only at compact still ⊢
      rw [opens_subscription, shape] at compact still ⊢
      have unborn : (⟨one.scope, one.element, .fresh v t.issueNext⟩ : OccurrenceId) ≠ (begunTask v flow task scope).id := fun same => by
        have := at_.unheld (begunTask v flow task scope).id t.issueNext (Nat.le_refl _) (by rw [← same])
        rw [trail.stands] at this; cases this
      refine ⟨{ trail with compact, owners := still.owners.trans trail.owners, stands := ?_, records := fun id o found => ?_, items := fun key i found => ?_, kept := fun key i found => ?_ }, fun key i found => ?_, rfl⟩
      · dsimp only; rw [Std.ExtTreeMap.getElem?_insert, ite_eq_right (fun same => unborn (Std.LawfulEqCmp.eq_of_compare same))]; exact trail.stands
      · dsimp only at found; rw [Std.ExtTreeMap.getElem?_insert] at found
        split at found
        · rename_i same; cases Std.LawfulEqCmp.eq_of_compare same; exact .inr ⟨⟨_, rfl⟩, placed⟩
        · exact trail.records id o found
      · dsimp only at found; rw [Std.ExtTreeMap.getElem?_insert] at found
        split at found
        · rename_i same; cases Std.LawfulEqCmp.eq_of_compare same; cases found
          exact .inr ⟨⟨_, rfl⟩, ⟨_, rfl⟩, placed, fun h at_ => hosts h at_⟩
        · exact trail.items key i found
      · dsimp only; rw [Std.ExtTreeMap.getElem?_insert]
        split
        · rename_i same; cases Std.LawfulEqCmp.eq_of_compare same
          have := at_.unwaited _ t.issueNext (Nat.le_refl _) (show ((K5bOpens.hung v t.issueNext (kind.created (t.definitionSuspended one.scope) one.element) one.element one.scope one.site).id : ItemKey).occurrence.ordinal = .fresh v t.issueNext from rfl)
          rw [trail.kept _ i found] at this; cases this
        · exact trail.kept key i found
      · dsimp only at found; rw [Std.ExtTreeMap.getElem?_insert] at found
        split at found
        · rename_i same; cases Std.LawfulEqCmp.eq_of_compare same; exact unborn
        · exact unwaited key i found

theorem Trail.opens : ∀ {run : List Opened} {t u : State}, Trail v flow scope task s t → Unwaited v flow scope task t → Opening v t → (∀ one ∈ run, one.scope = scope ∧ ∀ id, one.site.host? = some id → id = (begunTask v flow task scope).id) →
    openAll run t = .ok u → Trail v flow scope task s u ∧ Unwaited v flow scope task u ∧ u.batchSignals = t.batchSignals
  | [], t, _, trail, unwaited, _, _, ran => by cases ran; exact ⟨trail, unwaited, rfl⟩
  | one :: rest, t, u, trail, unwaited, at_, each, ran => by
    rw [openAll, List.foldlM_cons] at ran
    cases first : one.step t with
    | error => rw [first] at ran; cases ran
    | ok mid =>
      rw [first] at ran
      obtain ⟨placed, hosts⟩ := each one (.head _)
      obtain ⟨trail', unwaited', same⟩ := trail.open_ unwaited at_ placed hosts first
      obtain ⟨trail'', unwaited'', same'⟩ := Trail.opens trail' unwaited' (step_keeps at_ first).1 (fun one inside => each one (.tail _ inside)) ran
      exact ⟨trail'', unwaited'', same'.trans same⟩

/-- One condition's evaluation is recorded on its item. -/
theorem Trail.rekind (trail : Trail v flow scope task s t) (unwaited : Unwaited v flow scope task t) {id : ItemKey} (new : s.openItems[id]? = none) (kind : OpenKind) :
    Trail v flow scope task s (t.rekindItem id kind) ∧ Unwaited v flow scope task (t.rekindItem id kind) ∧ (t.rekindItem id kind).batchSignals = t.batchSignals := by
  have back : ∀ (key : ItemKey) i, (t.rekindItem id kind).openItems[key]? = some i → ∃ i', t.openItems[key]? = some i' ∧ i'.attachedTo = i.attachedTo ∧ (key ≠ id → i' = i) := fun key i found => by
    rw [rekindItem_eq] at found; dsimp only at found
    rw [Std.ExtTreeMap.getElem?_modify] at found
    split at found
    · rename_i same
      obtain ⟨i', at_, rfl⟩ := Option.map_eq_some_iff.mp found
      have same := Std.LawfulEqCmp.eq_of_compare same
      exact ⟨i', same ▸ at_, rfl, fun no => absurd same.symm no⟩
    · exact ⟨i, found, rfl, fun _ => rfl⟩
  have compact : Compact (t.rekindItem id kind) := by have at_ := trail.compact; rw [rekindItem_eq]; compacts at_
  refine ⟨{ trail with compact, queue := by simpa [rekindItem_eq] using trail.queue, issuing := ?_, scopes := ?_, owners := ?_, variables := ?_, slots := ?_, tokens := ?_, signals := ?_, batch := ?_, intents := ?_, writes := ?_, cancelled := ?_, offered := ?_, stands := ?_, records := ?_, items := fun key i found => ?_, kept := fun key i found => ?_ }, fun key i found => ?_, ?_⟩
  rotate_right 4
  · obtain ⟨i', at_, hung, same⟩ := back key i found
    rcases trail.items key i' at_ with old | ⟨one, two, three, four⟩
    · exact .inl (same (fun no => by rw [no, new] at old; cases old) ▸ old)
    · exact .inr ⟨one, two, three, hung ▸ four⟩
  · rw [rekindItem_eq]; dsimp only
    rw [Std.ExtTreeMap.getElem?_modify, ite_eq_right fun same => by rw [Std.LawfulEqCmp.eq_of_compare same, found] at new; cases new]
    exact trail.kept key i found
  · obtain ⟨i', at_, _⟩ := back key i found; exact unwaited key i' at_
  · rw [rekindItem_eq]
  all_goals rw [rekindItem_eq]
  · exact trail.issuing
  · exact trail.scopes
  · exact trail.owners
  · exact trail.variables
  · exact trail.slots
  · exact trail.tokens
  · exact trail.signals
  · exact trail.batch
  · exact trail.intents
  · exact trail.writes
  · exact trail.cancelled
  · exact trail.offered
  · exact trail.stands
  · exact trail.records

theorem Trail.chains (edge : ctx.program.options.conditionalRetrigger = .edge) : ∀ {l : List (OpenItem × ConditionTrigger)} {fired : List OpenItem} {t u : State} {fires : List OpenItem}, Trail v flow scope task s t → Unwaited v flow scope task t → (∀ pair ∈ l, s.openItems[pair.1.id]? = none) →
    chain ctx fired l t = .ok (u, fires) → Trail v flow scope task s u ∧ Unwaited v flow scope task u ∧ u.batchSignals = t.batchSignals
  | [], _, _, _, _, trail, unwaited, _, ran => by simp only [chain] at ran; cases ran; exact ⟨trail, unwaited, rfl⟩
  | (item, trigger) :: rest, fired, t, u, fires, trail, unwaited, new, ran => by
    simp only [chain, andThen] at ran
    cases one : evaluateItem ctx item trigger t with
    | error => rw [one] at ran; cases ran
    | ok made =>
      obtain ⟨mid, does⟩ := made
      rw [one] at ran
      have step : Trail v flow scope task s mid ∧ Unwaited v flow scope task mid ∧ mid.batchSignals = t.batchSignals := by
        unfold evaluateItem at one
        cases conditional : item.kind.view.conditional with
        | none => simp only [conditional] at one; cases one; exact ⟨trail, unwaited, rfl⟩
        | some detail =>
          simp only [conditional, edge, bind, Except.bind] at one
          split at one
          · cases one
          · cases one; exact trail.rekind unwaited (new _ (.head _)) _
      obtain ⟨one, two, three⟩ := Trail.chains edge step.1 step.2.1 (fun pair inside => new pair (.tail _ inside)) ran
      exact ⟨one, two, three.trans step.2.2⟩

/-- **The evaluation queues the firings of what it found true**, and adds nothing else. -/
theorem Trail.settles (edge : ctx.program.options.conditionalRetrigger = .edge) {sel : State → List OpenItem} {fires : List OpenItem} (trail : Trail v flow scope task s t) (unwaited : Unwaited v flow scope task t) (quiet : t.batchSignals = [])
    (new : ∀ item ∈ sel t, (itemCondition? ctx item).isSome = true → s.openItems[item.id]? = none) (own : ∀ item ∈ fires, Of v item.id.occurrence.ordinal ∧ item.id.occurrence.scope = scope) (ran : K5bOwn.settled ctx sel t = .ok (u, fires)) :
    Trail v flow scope task s u ∧ Unwaited v flow scope task u ∧ (fires = [] → u.batchSignals = []) ∧ ∀ signal ∈ u.batchSignals, ∃ item ∈ fires, signal = .fire item.id (.condition none) := by
  unfold K5bOwn.settled andThen at ran
  cases first : evaluated ctx sel t with
  | error => simp only [first] at ran; cases ran
  | ok made =>
    obtain ⟨w, fired⟩ := made
    simp only [first] at ran
    obtain ⟨trail', unwaited', same⟩ := Trail.chains edge trail unwaited (fun pair inside => new _ (mem_paired inside).1 (by rw [(mem_paired inside).2]; rfl)) first
    unfold contested at ran
    cases resolved : resolveContests ctx w [] fired with
    | error => simp only [resolved] at ran; cases ran
    | ok r =>
      simp only [resolved, finish, List.nil_append, Except.ok.injEq, Prod.mk.injEq] at ran
      obtain ⟨rfl, rfl⟩ := ran
      rw [fireAll_eq]
      have batch : w.batchSignals = [] := same.trans quiet
      refine ⟨{ trail' with signals := fun signal inside => ?_, compact := ?_ }, unwaited', fun none_ => by simp [State.recordDropped, batch, none_], fun signal inside => by
        simp only [State.recordDropped, batch, List.nil_append] at inside
        obtain ⟨item, among, rfl⟩ := List.mem_map.mp inside; exact ⟨item, among, rfl⟩⟩
      · simp only [State.recordDropped, batch, List.nil_append] at inside
        obtain ⟨item, among, rfl⟩ := List.mem_map.mp inside
        exact ⟨item.id, rfl, (own item among).1, (own item among).2⟩
      · have at_ := trail'.compact; exact ⟨at_.busyCount, at_.calledIn, at_.offerRounds, at_.tokensIn, at_.reachIn, at_.registry⟩

/-- The task's item is the unit's own too. -/
theorem Trail.waits (trail : Trail v flow scope task s t) (at_ : Opening v t) (old : ∀ (key : ItemKey) i, s.openItems[key]? = some i → ¬ Of v key.ordinal) (kind : OpenKind) :
    Trail v flow scope task s (t.openItem kind (begunTask v flow task scope)) := by
  have compact := openItem_compact trail.compact kind (begunTask v flow task scope)
  have issuing := trail.issuing
  refine { trail with compact, queue := by simpa [openItem_eq, putItem_eq] using trail.queue, issuing := ?_, scopes := ?_, owners := ?_, variables := ?_, slots := ?_, tokens := ?_, signals := ?_, batch := ?_, intents := ?_, writes := ?_, cancelled := ?_, offered := ?_, stands := ?_, records := ?_, items := fun key i found => ?_, kept := fun key i found => ?_ }
  rotate_right 2
  · simp only [openItem_eq, putItem_eq] at found
    rw [Std.ExtTreeMap.getElem?_insert] at found
    split at found
    · rename_i same; cases Std.LawfulEqCmp.eq_of_compare same; cases found
      exact .inr ⟨by dsimp only; rw [issuing]; exact ⟨_, rfl⟩, ⟨0, rfl⟩, rfl, fun h no => by cases no⟩
    · exact trail.items key i found
  · simp only [openItem_eq, putItem_eq]
    rw [Std.ExtTreeMap.getElem?_insert]
    split
    · rename_i same; have same := Std.LawfulEqCmp.eq_of_compare same
      exact absurd (by rw [← same]; dsimp only; rw [issuing]; exact ⟨_, rfl⟩) (old key i found)
    · exact trail.kept key i found
  all_goals simp only [openItem_eq, putItem_eq]
  · exact trail.issuing
  · exact trail.scopes
  · exact trail.owners
  · exact trail.variables
  · exact trail.slots
  · exact trail.tokens
  · exact trail.signals
  · exact trail.batch
  · exact trail.intents
  · exact trail.writes
  · exact trail.cancelled
  · exact trail.offered
  · exact trail.stands
  · exact trail.records

/-! ## Its end -/

theorem fires_ungrouped (signals : ∀ signal ∈ t.batchSignals, Fires v scope signal) : Ungrouped ctx (fun _ => True) t.batchSignals where
  keys u _ signal inside := by
    obtain ⟨key, rfl, _⟩ := signals signal inside
    have none_ : finishOf? ctx u (signalWork Registry.hooks ctx (.fire key (.condition none))) = none := by unfold finishOf?; cases ctx.program.options.branchSchedule <;> rfl
    have ready : readyKey? u (signalWork Registry.hooks ctx (.fire key (.condition none))) = .ok none := rfl
    simp only [groupKey?, finishKey?, none_, ready, bind, Except.bind]
  ordered u := by
    generalize t.batchSignals = batch at signals
    induction batch with
    | nil => rfl
    | cons first rest ih =>
      obtain ⟨key, rfl, _⟩ := signals first (.head _)
      simp only [List.map_cons, writeAheadOfEnd, ih fun one inside => signals one (.tail _ inside), Bool.or_false]
      rfl

/-- How it ends: its transition, and its firings under its key. -/
def firesEnded (v : UnitKey) (flow : FlowId) (scope : ScopeOccurrenceId) (task : ElementId) (t : State) : State :=
  { (journalDraft v (.arrive flow) (some task) scope t).queueBatch v (fun _ => none) with issuing := .ofRoot .seed, issueNext := 0, reporting := [] }

theorem fires_conclude (unlistened : Unlistened ctx) {Asks : State → Prop} (journals : Journals Asks) {batch : List Signal} (ungrouped : Ungrouped ctx Asks batch)
    (signals : t.batchSignals = batch) (unwritten : t.writes = []) (asks : Asks t) :
    (conclude Registry.hooks ctx v (.arrive flow) (some task) scope t).map (fun u => { u with reporting := [] }) = .ok (firesEnded v flow scope task t) := by
  have quiet : Registry.hooks.written ctx [] (journalDraft v (.arrive flow) (some task) scope t) = .ok (journalDraft v (.arrive flow) (some task) scope t) := by
    rw [Laws.Registry.hooks_written]
    unfold Feature.Subscriptions.offerWrites Feature.Subscriptions.offerBeside
    rfl
  have none_ : ∀ u, queueReleases ctx ([] : List WriteEvent) u = u := fun u => by simp [queueReleases, releases]
  have queued : (journalDraft v (.arrive flow) (some task) scope t).batchSignals = batch := by simp [journalDraft_eq, signals]
  have grouped : batch.mapM (fun signal => groupKey? ctx (journalDraft v (.arrive flow) (some task) scope t) (signalWork Registry.hooks ctx signal)) = .ok (batch.map fun _ => none) := by
    have keys := ungrouped.keys _ (journals v (.arrive flow) (some task) scope t asks)
    clear quiet none_ queued signals ungrouped
    induction batch with
    | nil => rfl
    | cons first rest ih =>
      simp only [List.mapM_cons, keys first (.head _), ih fun s inside => keys s (.tail _ inside), bind, Except.bind, pure, Except.pure, List.map_cons]
  have fresh : ∀ (u : State) (l : List Signal), groupsFresh u (l.map fun _ => none) = true := fun u l => by
    induction l with
    | nil => rfl
    | cons _ _ ih => exact ih
  have keyless : (fun index : Nat => ((batch.map fun _ => (none : Option UnitKey))[index]?).join) = fun _ => none := by
    funext index; rw [List.getElem?_map]; cases batch[index]? <;> rfl
  have silent : ∀ (gone : List Occurrence) (u : State), ∃ frames, gone.foldlM (fun state occurrence => Registry.hooks.cancelled ctx occurrence state) u = .ok { u with draft := { u.draft with frames } } := fun gone => by
    clear quiet none_ queued grouped fresh keyless signals unwritten asks ungrouped
    induction gone with
    | nil => exact fun u => ⟨u.draft.frames, rfl⟩
    | cons o rest ih =>
      intro u
      obtain ⟨frames, one⟩ := unlistened.cancelled o u
      obtain ⟨frames', two⟩ := ih { u with draft := { u.draft with frames } }
      exact ⟨frames', by rw [List.foldlM_cons, one]; exact two⟩
  obtain ⟨u, silent, unframed, unwritten⟩ : ∃ u, t.draft.cancelled.foldlM (fun state occurrence => Registry.hooks.cancelled ctx occurrence state) t = .ok u ∧
      journalDraft v (.arrive flow) (some task) scope u = journalDraft v (.arrive flow) (some task) scope t ∧ u.writes = [] := by
    obtain ⟨frames, silent⟩ := silent t.draft.cancelled t
    exact ⟨_, silent, by simp only [journalDraft_eq, Draft.transition, State.offerCounted], unwritten⟩
  unfold conclude
  simp only [silent, unframed, pure, Except.pure, bind, Except.bind, unlistened.processEnd, unwritten, List.drop_nil, quiet, none_, queued, grouped, fresh, ungrouped.ordered, Bool.not_true, Bool.false_eq_true, ite_false, keyless]
  simp [Except.map, firesEnded]

theorem fires_end {batch : List Signal} (left : Batched batch t) (issuing : t.issuing = v) :
    Runs (fun u => Batched u.batchSignals u ∧ u.issuing = v) (fun u => .ok (firesEnded v flow scope task u, ())) ⟨Rim v, Rim v⟩ t := by
  refine ⟨fun t' held' agree u a ran => ?_, fun _ _ _ _ failed => by cases failed⟩
  cases ran
  obtain ⟨left', issuing'⟩ := held'
  have run := agree _ .running
  simp only [Cell.Agree, runningOf, Prod.mk.injEq] at run
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := run
  have left' : Batched batch t' := ⟨r4.trans left.signals, left'.tokens, left'.intents, left'.unwritten⟩
  have report := agree _ .idled
  refine ⟨_, rfl, fun c => ?_⟩
  simp only [firesEnded, queueBatch_grouped_eq, journalDraft_eq, left.signals, left'.signals, left.tokens, left'.tokens, left.intents, left'.intents, List.isEmpty_nil, ite_true, List.zipIdx_nil, List.foldl_nil]
  cases c
  case running => exact ⟨fun _ _ => rfl, fun h => absurd .running h⟩
  case transition key =>
    by_cases same : v = key
    · subst same; exact ⟨fun _ _ => by simp [Cell.Agree, r7], fun h => absurd .transition h⟩
    · exact ⟨fun h => (by cases h; exact absurd rfl same), fun _ => by simp [Cell.Agree, Std.ExtTreeMap.getElem?_insert, same]⟩
  case signal key =>
    refine ⟨fun h _ => (inserted_getElem? _ _ _).1 (agree _ h), fun unwritten => ?_⟩
    have apart : ∀ x ∈ batch.zipIdx, batchKey v (fun _ => none) x.2 ≠ key := fun x _ same => unwritten (same ▸ by rw [batchKey_none rfl]; exact .signal _)
    exact ⟨(inserted_getElem? (m' := t.queuedSignals) _ _ _).2 apart, (inserted_getElem? (m' := t'.queuedSignals) _ _ _).2 apart⟩
  case idled key =>
    by_cases same : v = key
    · subst same; exact ⟨fun _ _ => by simp only [Cell.Agree, issuing, issuing']; exact idleReport_congr _ report, fun h => absurd .idled h⟩
    · exact ⟨fun h => (by cases h; exact absurd rfl same), fun _ => by simp only [Cell.Agree, issuing, issuing']; exact ⟨idleReport_other _ _ same, idleReport_other _ _ same⟩⟩
  all_goals exact ⟨fun h _ => agree _ h, fun _ => ⟨rfl, rfl⟩⟩


end K5bHosts
