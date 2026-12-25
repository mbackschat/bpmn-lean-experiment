module

public import Begun
public import Standing
public import Kernel.Proofs.Concurrency.Tasks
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
import all Kernel.Laws.Step

/-! # Spike (K5b, second trial): a token that begins a User Task

The second kind of token, written from nothing to time what a kind of token costs: its whole unit, its cells, and what it leaves. The task is
`Begun`'s plain one. -/

@[expose] public section

namespace K5bArrivedOver

open Kernel Kernel.Step Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bOffered K5bUnit K5bStages K5bPlain K5bWaking K5bWipes K5bCarried K5bLeaves K5bOpens
open Kernel.Laws.State hiding ordered HangsOn Fired
open Kernel.Laws.Step (journalDraft_eq groupsFresh_nil queueReleases_eq)
open Kernel.Proofs.Concurrency (TaskHooks QuietHooks)
open K5bBegun (PlainTask beginEffect TaskReads TaskWrites taskCells task_covers)

variable {hooks : Hooks} {ctx : Ctx} {s t u : State} {v : UnitKey} {flow : FlowId} {source : Option FlowSource} {task : ElementId} {scope : ScopeOccurrenceId} {header : Header} {payload : ActivityPayload}
  {work : UserWork} {type_ : String} {element : ElementId}

/-- What the proofs take of the hooks and the context: the hooks' contracts, that no element stands
as a job, and that evaluation reads only the names a text declares. -/
structure Given (hooks : Hooks) (ctx : Ctx) : Prop where
  tasks : TaskHooks hooks ctx
  quiet : QuietHooks hooks ctx
  unmarked : Unmarked ctx.program
  declared : Laws.Hooks.Declared ctx

/-- What the unit starts from. -/
structure ArriveStart (ctx : Ctx) (v : UnitKey) (flow : FlowId) (scope : ScopeOccurrenceId) (source : Option FlowSource) (s : State) : Prop where
  site : K5bUnit.Site ctx v flow scope source s
  bound : VarsBound s
  runless : s.slots.compensation.runMap = ∅

/-- What a unit that wrote nothing ends from. -/
structure Quiet (v : UnitKey) (t : State) : Prop where
  issuing : t.issuing = v
  written : Written t
  unwritten : t.writes = []

theorem quiet_ends {t : State} (open_ : Quiet v t) : Runs (Quiet v) (fun t => .ok (ended ctx v flow scope element t, ())) ⟨Owns v, Owns v⟩ t := by
  refine ⟨fun t' open' agree u a ran => ?_, fun _ _ _ e ran => by cases ran⟩
  cases ran
  have issuing := open_.issuing
  have writes : ∀ c, EndWrites v t c → Owns v c := fun c wrote => by
    cases wrote with
    | running => exact .running
    | transition => exact .transition
    | release index => rw [Laws.State.batchKey_none rfl]; exact .signal _
    | token index => exact .token index
    | idled => rw [issuing]; exact .idled
  have none_ : ∀ id, releasableAt ctx t.writes id = false := fun id => by rw [open_.unwritten]; rfl
  obtain ⟨u', ran', cells⟩ := (writeEnded_local (ctx := ctx) (unit := v) (cause := .arrive flow) (element := some element) (owner := scope)).at open_.written t' open'.written (fun c read => by
    cases read with
    | own wrote => exact agree c (writes c wrote)
    | releases read =>
      cases read with
      | held => simp only [Cell.Agree]; ext id entry; simp [Std.ExtTreeMap.getElem?_filter, releasable, none_]
      | record _ may => rw [none_] at may; cases may
      | scope _ may => rw [none_] at may; cases may) _ _ rfl
  cases ran'
  have quiet : ∀ (c : Cell) (x y : State), c.Agree x y → c.Agree { x with reporting := [] } { y with reporting := [] } := fun c x y same => by cases c <;> exact same
  have left : ∀ (c : Cell) (x y : State), c.Agree x y → c.Agree x { y with reporting := [] } := fun c x y same => by cases c <;> exact same
  refine ⟨_, rfl, fun c => ⟨fun own scan => ?_, fun unwritten => ?_⟩⟩
  · by_cases wrote : EndWrites v t c
    · exact quiet c _ _ ((cells c).1 wrote scan)
    · have := (cells c).2 wrote
      exact quiet c _ _ (this.1.symm.trans ((agree c own).trans this.2))
  · have := (cells c).2 fun wrote => unwritten (writes c wrote)
    exact ⟨left c _ _ this.1, left c _ _ this.2⟩


theorem quiet_concludes (given : Given hooks ctx) {t : State} (open_ : Quiet v t) : conclude hooks ctx v (.arrive flow) (some element) scope t = .ok (writeEnded ctx v (.arrive flow) (some element) scope t) := by
  obtain ⟨signals, intents, cancelled⟩ := open_.written
  have quiet := given.quiet.written (journalDraft v (.arrive flow) (some element) scope t)
  have ends : ∀ w, processEnd hooks ctx w = .ok w := fun w => by unfold processEnd; split <;> first | rfl | exact given.quiet.process ..
  have none_ : ∀ u, releases ctx ([] : List WriteEvent) u = [] := fun u => by simp [releases]
  have batch : (journalDraft v (.arrive flow) (some element) scope t).batchSignals = [] := by simp [journalDraft_eq, signals]
  have fresh : ∀ u : State, groupsFresh u [] = true := groupsFresh_nil
  unfold conclude
  simp only [cancelled, List.foldlM_nil, pure, Except.pure, bind, Except.bind, ends, open_.unwritten, List.drop_nil, quiet, queueReleases_eq, none_, batch, List.map_nil,
    List.append_nil, List.mapM_nil, fresh, writeAheadOfEnd, writeEnded, Bool.not_true, Bool.false_eq_true, ite_false]
  have groups : (fun index : Nat => (([] : List (Option UnitKey))[index]?).join) = fun _ => none := by funext index; rfl
  simp only [groups]


theorem ArriveStart.untabled (unseeded : v ≠ .ofRoot .seed) (start : ArriveStart ctx v flow scope source s) : Untabled v s := by
  have run := start.site.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  exact untabled_of start.site.rest.formed run.1 start.site.unrun unseeded

theorem ArriveStart.absent (unseeded : v ≠ .ofRoot .seed) (start : ArriveStart ctx v flow scope source s) : s.occurrenceMap[(⟨scope, task, .fresh v 0⟩ : OccurrenceId)]? = none :=
  of_new start.site.rest.formed (start.untabled unseeded) ⟨0, rfl⟩

theorem opened_shape (absent : s.occurrenceMap[(⟨scope, task, .fresh v 0⟩ : OccurrenceId)]? = none) :
    (openedTask v flow task scope type_ s).1.occurrenceMap = s.occurrenceMap.insert ⟨scope, task, .fresh v 0⟩ (begunTask v flow task scope) ∧
      (openedTask v flow task scope type_ s).1.queuedTokens = s.queuedTokens.erase v ∧ (openedTask v flow task scope type_ s).1.batchTokens = s.batchTokens ∧
      (openedTask v flow task scope type_ s).1.instanceId = s.instanceId := by
  rw [openedTask, beginOccurrence_eq rfl]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [takeToken_eq]

/-- What the behaviour runs in. -/
def Arrives (ctx : Ctx) (v : UnitKey) (flow : FlowId) (scope : ScopeOccurrenceId) (source : Option FlowSource) (task : ElementId) (type_ : String) (t : State) : Prop :=
  ∃ s, ArriveStart ctx v flow scope source s ∧ t = (openedTask v flow task scope type_ s).1

theorem Arrives.behaving (unseeded : v ≠ .ofRoot .seed) (at_ : Arrives ctx v flow scope source task type_ t) : K5bWorks.Behaving v (begunTask v flow task scope) t := by
  obtain ⟨s, start, rfl⟩ := at_
  have formed := start.site.rest.formed
  have run := start.site.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  have gone := start.absent (task := task) unseeded
  obtain ⟨scopes, variables, _, owners, items, _, signals, intents, _, cancelled, issuing, slots, found⟩ := openedTask_kept (u := v) (f := flow) (d := task) (σ := scope) (type_ := type_) s
  have unowned : ∀ x, x ∉ (openedTask v flow task scope type_ s).1.owners.getD (begunTask v flow task scope).id ∅ := fun x inside => by
    rw [owners] at inside
    have owner := (formed.owners.members _ _).mp inside
    unfold ownerIn at owner
    obtain ⟨entry, found, named⟩ := Option.bind_eq_some_iff.mp owner
    exact absurd named (Kernel.Proofs.Concurrency.ownerless formed gone entry (mem_scopeList.mpr ⟨_, found⟩))
  refine ⟨⟨⟨issuing, found⟩, signals.trans run.2.2.2.1, intents.trans run.2.2.2.2.1, cancelled.trans (by rw [run.2.2.2.2.2.2])⟩, fun x inside => absurd inside (unowned x), fun index => ?_,
    Sound.congr (Sound.of formed start.bound) scopes variables, fun no => by cases no⟩
  rw [items]
  cases found : s.openItems[(⟨(begunTask v flow task scope).id, .wait, .fresh v index⟩ : ItemKey)]? with
  | none => rfl
  | some i => exact absurd ⟨index, rfl⟩ (item_old formed (start.untabled unseeded) found)

/-- What the behaviour does: it opens the task's item. -/
def behaves (hooks : Hooks) (ctx : Ctx) (v : UnitKey) (flow : FlowId) (task : ElementId) (scope : ScopeOccurrenceId) (header : Header) (payload : ActivityPayload) : State → Outcome :=
  hooks.behaveActivity ctx header payload (begunTask v flow task scope) [] (State.initial "" [])

theorem behaves_opens (given : Given hooks ctx) (plain : PlainTask ctx task header payload work) (ran : behaves hooks ctx v flow task scope header payload u = .ok t) :
    ∃ detail, t = u.openItem (.userTask detail) (begunTask v flow task scope) := by
  obtain ⟨detail, opens, _⟩ := given.tasks.behaves (header := header) plain.user (begunTask v flow task scope) []
  unfold behaves at ran
  rw [opens] at ran
  cases made : detail (u.evalContext ctx.program (u.ownScope (begunTask v flow task scope).id (begunTask v flow task scope).scope)) with
  | error => rw [made] at ran; cases ran
  | ok value => rw [made] at ran; cases ran; exact ⟨value, rfl⟩

theorem Arrives.quiet (given : Given hooks ctx) (plain : PlainTask ctx task header payload work) (at_ : Arrives ctx v flow scope source task type_ u) (ran : behaves hooks ctx v flow task scope header payload u = .ok t) : Quiet v t := by
  obtain ⟨s, start, rfl⟩ := at_
  have run := start.site.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  obtain ⟨_, _, _, _, _, _, signals, intents, writes, cancelled, issuing, _, _⟩ := openedTask_kept (u := v) (f := flow) (d := task) (σ := scope) (type_ := type_) s
  obtain ⟨detail, rfl⟩ := behaves_opens given plain ran
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_⟩
  all_goals simp only [openItem_eq, putItem_eq]
  · exact issuing
  · exact signals.trans run.2.2.2.1
  · exact intents.trans run.2.2.2.2.1
  · exact cancelled.trans (by rw [run.2.2.2.2.2.2])
  · exact writes.trans run.2.2.2.2.2.1

theorem arrive_begins (given : Given hooks ctx) (plain : PlainTask ctx task header payload work) (bare : work.properties = []) (typed : ctx.program.sourceType? task = some type_) (target : ctx.program.target? flow = some task)
    (unmarked : (ctx.program.element? task).any (·.jobBefore) = false) (unseeded : v ≠ .ofRoot .seed) (site : K5bUnit.Site ctx v flow scope source s) :
    arrive hooks ctx flow scope source (opened v s) = behaves hooks ctx v flow task scope header payload (openedTask v flow task scope type_ s).1 := by
  have open_ := opened_open unseeded site
  have standing : (opened v s).stands scope = true := by
    unfold State.stands State.scopeOf?
    obtain ⟨entry, found⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp open_.stands)
    rw [found]
    simp [Option.filter, (opened_formed unseeded site).distinct.scopesKeyed _ _ found]
  have role : roleOf ctx.program { element := task, scope, incoming := some flow } = .element := by unfold roleOf; simp [plain.declared, Element.envelope?, plain.single, Continuation.body?]
  have loops : bodyLoop? (.activity header payload) (begunTask v flow task scope) = none := by unfold bodyLoop?; simp
  have deferred_ := fun a b => Laws.Step.deferred_unmarked (given.unmarked) a b
  have made_ : (opened v s).beginOccurrence { element := task, scope, incoming := some flow } .element type_ = ((openedTask v flow task scope type_ s).1, begunTask v flow task scope) :=
    Prod.ext rfl (openedTask_eq v flow task scope type_ s)
  unfold arrive takeFlow
  simp only [target, requireScope, standing, ite_true, given.quiet.take, bind, Except.bind, pure, Except.pure, unmarked]
  simp only [reduceCtorEq, beq_iff_eq, ite_false, Bool.not_true, Bool.false_eq_true, ite_true, show ((Heard.silent == Heard.raised) = false) from rfl, show ((Heard.silent == Heard.silent) = true) from rfl]
  show begin hooks ctx { element := task, scope, incoming := some flow } (opened v s) = _
  unfold begin
  simp only [typed, requireScope, standing, ite_true, role, made_, deferred_, bind, Except.bind]
  unfold dispatch runStages entryOf
  simp only [plain.declared, loops, List.isEmpty_nil, ite_true]
  obtain ⟨detail, opens, _⟩ := given.tasks.behaves (header := header) plain.user (begunTask v flow task scope) []
  unfold activityEntry
  rw [given.tasks.enters plain.user bare plain.unmapped plain.single plain.unframed]
  simp only [Option.map_some, bind, Except.bind]
  unfold afterEntry openStage opensBoundaries behaves
  simp only [plain.unbound, List.isEmpty_nil, Bool.not_true, Bool.false_and, Bool.not_false, Option.isNone_none, Bool.true_and, ite_true, given.quiet.listen,
    given.tasks.timers plain.user plain.untimed, pure, Except.pure, bind, Except.bind]
  rw [ite_eq_right (by decide +kernel), ite_eq_left (by decide +kernel), opens, opens]

/-- **The unit is its three stages**: the begin, the behaviour, the quiet end. -/
theorem arrive_stages (given : Given hooks ctx) (plain : PlainTask ctx task header payload work) (bare : work.properties = []) (typed : ctx.program.sourceType? task = some type_) (target : ctx.program.target? flow = some task)
    (unmarked : (ctx.program.element? task).any (·.jobBefore) = false) (unseeded : v ≠ .ofRoot .seed) (s : State) (start : ArriveStart ctx v flow scope source s) :
    ∃ h : Failure → Failure, lift (tokenUnit hooks ctx v (.flow flow scope source)) s =
      (andThen (fun s => .ok ((openedTask v flow task scope type_ s).1, ())) (fun _ => andThen (lift (behaves hooks ctx v flow task scope header payload)) fun _ t => .ok (ended ctx v flow scope task t, ())) s).mapError h := by
  have site := start.site
  have run := site.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  have unrun : (s.takeToken v).transitions.contains v = false := by simpa [takeToken_eq] using site.unrun
  have before : (s.takeToken v).batchSignals.length = 0 := by simp [takeToken_eq, run.2.2.2.1]
  have body := arrive_begins given plain bare typed target unmarked unseeded site
  refine ⟨locate (some task <|> v.parent?.bind fun (parent, _) => (s.takeToken v).transitions[parent]?.bind (·.element)), ?_⟩
  unfold tokenUnit moveToken microStep
  simp only [target, unrun, beq_eq_false_iff_ne.mpr unseeded, Bool.or_false, Bool.false_eq_true, ite_false, Laws.Step.deferred_unmarked (given.unmarked), before]
  unfold lift
  dsimp only
  rw [if_neg (by rw [unrun]; exact Bool.false_ne_true)]
  change Except.map _ (Except.map _ (Except.mapError _ ((arrive hooks ctx flow scope source (opened v s)).bind _))) = _
  rw [body, List.length_eq_zero_iff.mp before]
  cases ran : behaves hooks ctx v flow task scope header payload (openedTask v flow task scope type_ s).1 with
  | error e => simp [andThen, ran, Except.bind, Except.map, Except.mapError]
  | ok t =>
    have after := Arrives.quiet given plain ⟨s, start, rfl⟩ ran
    have absorbed : absorb hooks ctx 0 t = .ok t := by unfold absorb; simp [after.written.signals]
    simp [andThen, ran, bind, Except.bind, Except.map, Except.mapError, absorbed, quiet_concludes given after, ended]

theorem placed_arrived (unseeded : v ≠ .ofRoot .seed) (start : ArriveStart ctx v flow scope source s) {c : Cell} (placed : Placed (openedTask v flow task scope type_ s).1 scope c) : Placed s scope c := by
  obtain ⟨scopes, _⟩ := openedTask_kept (u := v) (f := flow) (d := task) (σ := scope) (type_ := type_) s
  have gone := start.absent (task := task) unseeded
  refine placed.congr (s := s) scopes fun x entry o owner found owned stands => ?_
  rw [(opened_shape gone).1, Std.ExtTreeMap.getElem?_insert] at stands
  split at stands
  · rename_i same
    rw [Std.LawfulEqCmp.eq_of_compare same] at gone
    exact absurd owned (Kernel.Proofs.Concurrency.ownerless start.site.rest.formed gone entry (mem_scopeList.mpr ⟨_, found⟩))
  · exact stands

/-- The behaviour reads what its detail reads, and writes the one item. -/
theorem behaves_runs (given : Given hooks ctx) (plain : PlainTask ctx task header payload work) (at_ : K5bWorks.Behaving v (begunTask v flow task scope) s) :
    Runs (K5bWorks.Behaving v (begunTask v flow task scope)) (lift (behaves hooks ctx v flow task scope header payload))
      ⟨fun c => K5bHosted.PickReads v (· = (begunTask v flow task scope).id) scope (Laws.IL.Holds (beginReads ctx.program (.activity header payload))) c ∨
          Kernel.Proofs.Concurrency.Equal.ReaderReads v scope {} s c,
        ItemWrites v (begunTask v flow task scope) (∃ detail, · = .userTask detail)⟩ s := by
  obtain ⟨detail, opens, reads⟩ := given.tasks.behaves (header := header) plain.user (begunTask v flow task scope) []
  refine (K5bJobs.runs_picked (R := K5bHosted.PickReads v (· = (begunTask v flow task scope).id) scope (Laws.IL.Holds (beginReads ctx.program (.activity header payload))))
    (pick := fun u => detail (u.evalContext ctx.program (u.ownScope (begunTask v flow task scope).id scope)))
    (g := fun made u => .ok (u.openItem (.userTask made) (begunTask v flow task scope)))
    (F := fun _ => ⟨ReaderReads v scope {} s, ItemWrites v (begunTask v flow task scope) (∃ detail, · = .userTask detail)⟩) at_ (fun u _ => ?_) (fun s' _ agree => ?_) fun made _ => ?_).widen
    (fun c read => ?_) (fun c written => ?_) fun c written keyed => .inr (item_covers c written keyed)
  · unfold behaves
    rw [opens]
    cases detail (u.evalContext ctx.program (u.ownScope (begunTask v flow task scope).id (begunTask v flow task scope).scope)) <;> rfl
  · obtain ⟨same, within⟩ := ownScope_framed (agree _ (.host rfl)) at_.framing fun c owned => agree c (.own owned)
    obtain ⟨variables, inside, alike⟩ := evalContext_sameAt (program := ctx.program) (K5bHosted.eval_reads within (fun _ => id) agree)
    dsimp only
    rw [same, inside, reads _ _ (Laws.IL.userReads_begins (element := .activity header payload) rfl (by rw [plain.user]; rfl) alike)]
  · exact ⟨(openItem_at (s := s) (names := {}) (.userTask made) at_.begun (kinds := (∃ detail, · = .userTask detail)) ⟨made, rfl⟩ at_.unwaiting).weaken fun _ held => held.begun,
      fun _ _ _ _ failed => by cases failed⟩
  · rcases read with read | ⟨_, _, read⟩
    · exact .inl read
    · exact .inr read
  · obtain ⟨_, _, written⟩ := written
    exact written

/-- **A token that begins a User Task, end to end**, in `Begun`'s cells. -/
theorem arrive_held (given : Given hooks ctx) (plain : PlainTask ctx task header payload work) (bare : work.properties = []) (typed : ctx.program.sourceType? task = some type_) (target : ctx.program.target? flow = some task)
    (unmarked : (ctx.program.element? task).any (·.jobBefore) = false) (unseeded : v ≠ .ofRoot .seed) (start : ArriveStart ctx v flow scope source s) :
    Runs (ArriveStart ctx v flow scope source) (lift (tokenUnit hooks ctx v (.flow flow scope source))) (taskCells ctx v (.activity header payload) task scope s) s := by
  refine Runs.relabel ?_ start fun s' start' => arrive_stages given plain bare typed target unmarked unseeded s' start'
  refine Runs.next (Then := Arrives ctx v flow scope source task type_) task_covers (((Runs.mk (openedTask_local (start.absent unseeded)) (fun _ _ _ e ran => by cases ran) : Runs (ArriveStart ctx v flow scope source) (fun s => .ok (openedTask v flow task scope type_ s)) _ s).map (fun _ => ()) fun _ => rfl).widen (fun c read => ?_) (fun c => .own) task_covers) start ?_
    fun u t _ held _ ran => by cases ran; exact ⟨u, held, rfl⟩
  · cases read with
    | own owned => exact .own owned
    | placed placed => exact .placed placed
  intro t _ ran
  cases ran
  have arrives : Arrives ctx v flow scope source task type_ (openedTask v flow task scope type_ s).1 := ⟨_, start, rfl⟩
  have runs := behaves_runs given plain (arrives.behaving unseeded)
  refine Runs.next (Then := Quiet v) task_covers ((runs.on arrives (fun _ held => held.behaving unseeded) fun _ _ => rfl).widen (fun c read => ?_) (fun c written => ?_) task_covers) arrives ?_
    fun u t _ held _ ran => held.quiet given plain (lift_ok.mp ran)
  · rcases read with read | read
    · cases read with
      | own owned => exact .own owned
      | clock => exact .clock
      | scope above => exact .placed (.scope above)
      | binding above held => exact .binding above held
      | host hosted => subst hosted; exact .own (.owners ⟨0, rfl⟩)
    · cases read with
      | own owned => exact .own owned
      | placed placed => exact .placed (placed_arrived unseeded start placed)
      | suspension above => exact .placed (.calls above)
      | source read =>
        cases read with
        | clock => exact .clock
        | seen read => cases read with
          | scope above => exact .placed (.scope above)
          | binding _ held => simp [Laws.IL.Holds] at held
  · cases written with
    | own owned => exact .own owned
    | scanned anchored name site made hit =>
      obtain ⟨_, suspended, ⟨detail, rfl⟩, made⟩ := made
      exact .scanned anchored name site ⟨_, suspended, made⟩ hit
  · intro t a ran
    exact (quiet_ends (arrives.quiet given plain (lift_ok.mp ran))).widen (fun _ => .own) (fun _ => .own) task_covers

/-- What the unit leaves: its item and its record new, its token gone, all else that stands as it was. -/
theorem arrive_leaves (given : Given hooks ctx) (plain : PlainTask ctx task header payload work) (bare : work.properties = []) (typed : ctx.program.sourceType? task = some type_) (target : ctx.program.target? flow = some task)
    (unmarked : (ctx.program.element? task).any (·.jobBefore) = false) (unseeded : v ≠ .ofRoot .seed) (start : ArriveStart ctx v flow scope source s)
    (ran : tokenUnit hooks ctx v (.flow flow scope source) s = .ok t) :
    t.scopeMap = s.scopeMap ∧ t.slots = s.slots ∧ t.variables = s.variables ∧ t.queuedTokens = s.queuedTokens.erase v ∧
      (∃ item : OpenItem, item.id.occurrence = ⟨scope, task, .fresh v 0⟩ ∧ item.attachedTo = none ∧ t.openItems = s.openItems.insert item.id item) ∧
      t.occurrenceMap = s.occurrenceMap.insert ⟨scope, task, .fresh v 0⟩ (begunTask v flow task scope) ∧ Compact t ∧ t.reporting = [] ∧ runningOf t = (.ofRoot .seed, 0, [], [], [], [], {}) := by
  obtain ⟨_, stages⟩ := arrive_stages given plain bare typed target unmarked unseeded s start
  have whole : lift (tokenUnit hooks ctx v (.flow flow scope source)) s = .ok (t, ()) := lift_ok.mpr ran
  rw [stages] at whole
  cases made : behaves hooks ctx v flow task scope header payload (openedTask v flow task scope type_ s).1 with
  | error e => simp [andThen, lift, made, Except.map, Except.mapError] at whole
  | ok w =>
    have quiet := Arrives.quiet given plain ⟨s, start, rfl⟩ made
    simp only [andThen, lift, made, Except.map, Except.mapError, Except.ok.injEq, Prod.mk.injEq, and_true] at whole
    subst whole
    have run := start.site.rest.running
    simp only [runningOf, Prod.mk.injEq] at run
    obtain ⟨detail, shape⟩ := behaves_opens given plain made
    obtain ⟨scopes, variables, _, _, items, _, _, _, _, _, _, slots, _⟩ := openedTask_kept (u := v) (f := flow) (d := task) (σ := scope) (type_ := type_) s
    obtain ⟨records, tokens, batch, _⟩ := opened_shape (flow := flow) (type_ := type_) (start.absent (task := task) unseeded)
    have shape := shape.trans ((openItem_eq _ _ _).trans (putItem_eq _ _ _))
    have none_ : releases ctx w.writes w = [] := by rw [quiet.unwritten]; simp [releases]
    have drained : w.batchTokens = [] := by rw [shape]; exact batch.trans run.2.2.1
    have compact : Compact (ended ctx v flow scope task w) := by
      have grown : Compact w := by rw [(behaves_opens given plain made).choose_spec]; exact openItem_compact (openedTask_compact start.site.rest.compact v flow task scope type_) _ _
      have ends := writeEnded_compact grown ctx v (.arrive flow) (some task) scope
      exact ⟨ends.busyCount, ends.calledIn, ends.offerRounds, ends.tokensIn, ends.reachIn, ends.registry⟩
    have still : (ended ctx v flow scope task w).reporting = [] := rfl
    have running : runningOf (ended ctx v flow scope task w) = (.ofRoot .seed, 0, [], [], [], [], {}) := by
      have base := writeEnded_running (ctx := ctx) (unit := v) (cause := .arrive flow) (element := some task) (owner := scope) quiet.written
      simp only [runningOf] at base ⊢
      exact base
    have fields : (ended ctx v flow scope task w).scopeMap = w.scopeMap ∧ (ended ctx v flow scope task w).slots = w.slots ∧
        (ended ctx v flow scope task w).variables = w.variables ∧ (ended ctx v flow scope task w).queuedTokens = w.queuedTokens ∧ (ended ctx v flow scope task w).openItems = w.openItems ∧
        (ended ctx v flow scope task w).occurrenceMap = w.occurrenceMap := by
      simp [ended, writeEnded, none_, drained, queueBatch_grouped_eq, Laws.Step.journalDraft_eq]
    obtain ⟨f1, f2, f3, f4, f5, f6⟩ := fields
    have opened_ : ∃ item : OpenItem, item.id.occurrence = ⟨scope, task, .fresh v 0⟩ ∧ item.attachedTo = none ∧ w.openItems = s.openItems.insert item.id item := by
      rw [shape, ← items]; refine ⟨_, ?_, ?_, rfl⟩ <;> rfl
    obtain ⟨item, own, free, items_⟩ := opened_
    refine ⟨f1.trans (.trans ?_ scopes), f2.trans (.trans ?_ slots), f3.trans (.trans ?_ variables), f4.trans (.trans ?_ tokens), ⟨item, own, free, f5.trans items_⟩, f6.trans (.trans ?_ records), compact, still, running⟩
    all_goals rw [shape]

/-- What the unit does at its place is what a queued begin does. -/
theorem arrive_told {names : ElementId → String → Prop} (unread : ∀ name, ¬ names task name) (plain : PlainTask ctx task header payload work) (stands : scope ∈ s.scopeMap) :
    Told names ctx.program v s (beginEffect ctx (.activity header payload) task scope) (taskCells ctx v (.activity header payload) task scope s) := by
  have named : task = header.id := (Laws.IL.element?_header plain.declared).symm
  refine ⟨fun c written => ?_, fun c read => ?_⟩
  · cases written with
      | own owned => exact .own owned
      | @scanned p item anchored name site made hit =>
        obtain ⟨detail, suspended, made⟩ := made
        refine .opened (.inl (by rw [anchored]; exact ⟨0, rfl⟩)) (fun detail waits => ?_) ⟨_, .wait site, by rw [name, named]; rfl⟩ (fun name' minds => ?_) hit
        · rw [made] at waits
          have := K5bHung.created_signal waits
          cases this
        · exact absurd (name ▸ minds) (unread _)
  · cases read with
      | own owned => exact .own owned
      | clock => exact .clock
      | placed placed => exact .placed (place := ⟨scope, task⟩) rfl stands placed
      | binding above held => exact .binding (place := ⟨scope, task⟩) rfl stands above held

end K5bArrivedOver
