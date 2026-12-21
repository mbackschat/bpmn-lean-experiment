module

public import Kernel.Hooks
public import Kernel.Laws.Step.Contract
public import Kernel.Laws.Compensation.Rules
public import Kernel.Laws.State.SlotScopes
public import Kernel.Laws.State.Enter

/-! # Laws of compensation runs: what preserving an invariant needs

What `Kernel.Laws.Compensation` needs to show that beginning, advancing and releasing compensation runs keep an
invariant `inv` of the state, given which occurrences it calls settled, stated without reading
`Kernel.Feature.Compensation`: what a run must satisfy in the state holding it (`Fits`), the operations record its
hooks need (`RunsOps`), how the state evolves while runs begin and end (`Follows`), and what an advance, an ending and
a handler's begin keep (`Advanced`, `Ended`, `Begun`). Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.Compensation

variable {le : Issue → Issue → Bool}

open Kernel

/-! ## What a run needs

What beginning, advancing and releasing compensation runs keep of `inv`, given which occurrences it calls `settled`:
each run fits the state holding it (`Fits`), so the context a handler completed in stands directly in its run's scope
occurrence, which leaving the context keeps standing; and while a run's handlers begin, a group's nested run cannot end,
since no run holds its fresh context yet, so every scope occurrence that stood still does. -/

/-- A compensation run fits `state`: the occurrence it completes once it ends has settled, and each running handler's
context was issued and, while it stands, lies directly in the run's scope occurrence. -/
def Fits (settled : State → OccurrenceId → Prop) (state : State) (run : CompensationRun) : Prop :=
  (∀ occurrence leave, run.resume = some (.complete occurrence leave) → settled state occurrence) ∧
    ∀ context ∈ run.running.keys, Laws.State.ScopeIssued state context ∧
      ∀ entry ∈ state.scopes, entry.id = context → entry.parent = some run.scope

/-- A compensation run stands in `state` as `Laws.State.WellFormed` asks of every run (`Laws.State.RunsStanding`,
`Laws.State.ResumesIssued`, `Laws.State.RunTriggersCounted`, `Laws.State.ExitsOwned`): its scope occurrence stands,
where it resumes was issued, its trigger was counted, and an Error exit's re-raise finds the level's owner. -/
def Stands (state : State) (run : CompensationRun) : Prop :=
  run.scope ∈ Laws.State.scopeIds state ∧ Laws.State.ResumeIssued state run.resume ∧
    Laws.State.Counted state (Laws.State.triggerKey run.trigger) ∧ Laws.State.ExitsFrom state run.scope run.resume

/-- `resume` is the resume of a compensation queued in a state that kept `inv`, issued no more than `state`, with
`state`'s scope occurrences and instance entries: where a run a compensation starts resumes from (`StoredFrom`). -/
def ResumeQueued (inv : State → Prop) (state : State) (resume : Resume) : Prop :=
  ∃ queue, inv queue ∧ Laws.State.ScopeGrows queue state ∧ some resume ∈ Laws.Step.resumesOf (Laws.State.allSignals queue) ∧
    queue.scopes = state.scopes ∧ queue.slots.instances = state.slots.instances

/-- What compensation runs need of the state operations they apply, for an invariant `inv` of instances of `program`
and what it calls settled; each operation also keeps what has settled. -/
structure RunsOps (program : Program) (inv : State → Prop) (settled : State → OccurrenceId → Prop) : Prop where
  fits : ∀ state run, inv state → run ∈ state.slots.compensation.runs → Fits settled state run
  stands : ∀ state run, inv state → run ∈ state.slots.compensation.runs → Stands state run
  /-- A queued compensation's trigger was counted and the occurrence it leaves issued, which the run it starts keeps. -/
  triggered : ∀ state scope activity trigger leave resume, inv state →
    Signal.compensate scope activity trigger leave resume ∈ Laws.State.allSignals state →
    Laws.State.Counted state (Laws.State.triggerKey trigger) ∧ Laws.State.LeaveIssued state leave
  issued : ∀ state, inv state → ∀ entry ∈ state.scopes, Laws.State.ScopeIssued state entry.id
  /-- The records retained and claimed are tabled and the runs leave issued occurrences (`Laws.State.RecordsTabled`). -/
  tabled : ∀ state, inv state → Laws.State.RecordsTabled state state.slots.compensation
  /-- The retained-record index indexes the retained records (`CompensationOps.retainedIndexed`). -/
  retainedIndexed : ∀ state, inv state → Laws.State.RetainedIndexed state.slots.compensation
  /-- Every scope occurrence sits under its own key, so a context entered at a fresh key displaces none. -/
  keyed : ∀ state, inv state → Laws.State.ScopesKeyed state.scopeMap
  /-- Every scope occurrence a slot holds was issued (`Laws.State.SlotScope`), so no context entered later is one. -/
  slotScopesIssued : ∀ state, inv state → ∀ scope, Laws.State.SlotScope state scope → Laws.State.ScopeIssued state scope
  /-- The records and runs replaced, each run held before or fitting, and each context they hold running a running
  context before or held by no slot (`Laws.State.SlotScope`), so that an invariant keeping the slots apart is kept by
  storing them; a run that resumes by a reservation names one pending in a state that kept `inv`; and what they hold
  comes from `state`, a fresh resume from a queued compensation (`StoredFrom`). -/
  store : ∀ state compensation reporting, inv state →
    (∀ run ∈ compensation.runs, run ∈ state.slots.compensation.runs ∨ Fits settled state run ∧ Stands state run) →
    (∀ run ∈ compensation.runs, ∀ context ∈ run.running.keys,
      (∃ other ∈ state.slots.compensation.runs, context ∈ other.running.keys) ∨ ¬ Laws.State.SlotScope state context) →
    (∀ run ∈ compensation.runs, ∀ element at_ leave, run.resume = some (.occur element at_ leave) →
      Laws.Step.PendingIn inv element) → StoredFrom program state (ResumeQueued inv state) compensation →
    (Laws.State.HoldersIndexed state.slots.compensation → Laws.State.HoldersIndexed compensation) →
    (Laws.State.RetainedIndexed state.slots.compensation → Laws.State.RetainedIndexed compensation) →
    (Laws.State.ResumesCounted state.slots.compensation → Laws.State.ResumesCounted compensation) →
    (Laws.State.TriggersCounted state.slots.compensation → Laws.State.TriggersCounted compensation) →
    (Laws.State.RegistryCompact state.slots.compensation → Laws.State.RegistryCompact compensation) →
    Laws.State.RecordsTabled state compensation →
    (Laws.State.TouchedCommitted state.slots.compensation → Laws.State.TouchedCommitted compensation) →
    Laws.State.ResumesReported state compensation reporting →
    inv { state with slots := { state.slots with compensation }, reporting } ∧
      ∀ id, settled state id → settled { state with slots := { state.slots with compensation }, reporting } id
  /-- A context entered below a scope occurrence that stands, for a pending record's subject or handler there. -/
  enter : ∀ state element parent locals, inv state → parent ∈ state.scopes.map (·.id) →
    Laws.Flow.RecordAnchor state element parent →
    inv (state.enterScope element parent locals none).1 ∧
      ∀ id, settled state id → settled (state.enterScope element parent locals none).1 id
  /-- The journal facts of the snapshot a context was entered with. -/
  recordWrites : ∀ state facts, inv state → inv (state.recordWrites facts) ∧
    ∀ id, settled state id → settled (state.recordWrites facts) id
  entered : ∀ (state : State) element parent locals, (state.enterScope element parent locals none).2.parent? = some parent ∧
    (state.enterScope element parent locals none).1.occurrenceOrdinals = state.occurrenceOrdinals ∧
    (state.enterScope element parent locals none).1.scopeMap = state.scopeMap.insert (state.enterScope element parent locals none).2
      { id := (state.enterScope element parent locals none).2, element := some element,
        position := .fresh state.issuing (state.issueNext + 1), occurrence := none } ∧
    (state.enterScope element parent locals none).1.slots = state.slots
  /-- A context entered below a scope occurrence that stands takes a key never issued, which every history then holds,
  and the issue table keeps every entry (DC12). -/
  fresh : ∀ state element parent locals, inv state → parent ∈ state.scopes.map (·.id) →
    Laws.State.ScopeFresh state (state.enterScope element parent locals none).1 (state.enterScope element parent locals none).2 ∧
      Laws.State.TableGrows state (state.enterScope element parent locals none).1
  signalled : ∀ (state : State) signal, (state.signal signal).scopes = state.scopes ∧
    Laws.State.OccurrenceGrows state (state.signal signal) ∧ (state.signal signal).slots = state.slots
  signalGrows : ∀ (state : State) signal, Laws.State.ScopeGrows state (state.signal signal)
  cancel : ∀ state id, inv state → inv (state.signal (.cancel id)) ∧
    ∀ other, settled state other → settled (state.signal (.cancel id)) other
  /-- A run's readiness work queued as a unit of its own (DC30). -/
  ready : ∀ state scope trigger ordinal, inv state → inv (state.signal (.compensationReady scope trigger ordinal)) ∧
    ∀ other, settled state other → settled (state.signal (.compensationReady scope trigger ordinal)) other
  /-- The completion a run held in a state that kept `inv` resumes by. -/
  complete : ∀ state id leave writes rule, inv state → settled state id →
    (∃ held, inv held ∧ ∃ run ∈ held.slots.compensation.runs, run.resume = some (.complete id leave)) →
    inv (state.signal (.complete id leave writes rule)) ∧
      ∀ other, settled state other → settled (state.signal (.complete id leave writes rule)) other
  /-- An ended run's resume, pending in a state that kept `inv`, which held the run (`Laws.Flow.ResumedBy`). -/
  occur : ∀ state element scope leave writes rule, inv state → Laws.Step.PendingIn inv element →
    Laws.Flow.ResumedBy inv state element scope leave →
    inv (state.signal (.occur element scope leave writes rule [])) ∧
    ∀ other, settled state other → settled (state.signal (.occur element scope leave writes rule [])) other
  /-- An Error exit's run raising its Error again from the occurrence owning its scope occurrence (`State.exitOwner?`),
  which a standing scope occurrence's owner is, begun (`Laws.State.WellFormed.scopeOwners`). -/
  raise : ∀ state scope owner code message decided, inv state → state.exitOwner? scope = some owner →
    inv (state.signal (.raise (.error code message) (State.exitOrigin owner decided))) ∧
      ∀ other, settled state other →
        settled (state.signal (.raise (.error code message) (State.exitOrigin owner decided))) other
  /-- A handler's begin in its context, entered for it without calling an instance, published in a scope occurrence that
  stands (`State.publishedIn`). -/
  begin : ∀ state handler context home, inv state → context ∈ state.scopes.map (·.id) →
    (∃ entry ∈ state.scopes, entry.id = context ∧ entry.element = some handler ∧ entry.calledInstance = none) →
    home ∈ state.scopes.map (·.id) →
    inv (state.signal (.begin { element := handler, scope := context, continuation := .compensation home })) ∧
      ∀ other, settled state other →
        settled (state.signal (.begin { element := handler, scope := context, continuation := .compensation home })) other
  /-- A Compensation Event Sub-Process's `asyncBefore` job (R-07) stood in its handler's context in place of the
  handler's begin: the context entered for the handler without calling an instance, under the handler's child key of
  the run's scope occurrence. It issues no fewer occurrence and scope keys. -/
  stand : ∀ state handler context scope dueMs priority, inv state → context ∈ state.scopes.map (·.id) →
    (∃ entry ∈ state.scopes, entry.id = context ∧ entry.element = some handler ∧ entry.calledInstance = none) →
    (∃ ordinal, context = ScopeOccurrenceId.child scope handler ordinal) → program.standsHandler handler = true →
    inv (state.openHandlerJob dueMs priority handler context).1 ∧
      Laws.State.OccurrenceGrows state (state.openHandlerJob dueMs priority handler context).1 ∧
      Laws.State.ScopeGrows state (state.openHandlerJob dueMs priority handler context).1 ∧
      ∀ other, settled state other → settled (state.openHandlerJob dueMs priority handler context).1 other
  /-- A context left, which keeps its parent standing and adds to no other slot what it holds
  (`Laws.State.InstanceSlotWithin`); it is a running handler's context, so an invariant that keeps every other scope
  occurrence a hook does not own (one another slot holds) is kept by leaving it. -/
  leave : ∀ le state entry parent, inv state → entry ∈ state.scopes → entry.parent = some parent →
    (∃ run ∈ state.slots.compensation.runs, entry.id ∈ run.running.keys) →
    inv (state.leaveScope le entry.id) ∧ parent ∈ (state.leaveScope le entry.id).scopes.map (·.id) ∧
      Laws.State.OccurrenceGrows state (state.leaveScope le entry.id) ∧ Laws.State.ScopeGrows state (state.leaveScope le entry.id) ∧
      (∀ kept ∈ (state.leaveScope le entry.id).scopes, kept ∈ state.scopes) ∧
      Laws.State.InstanceSlotWithin state (state.leaveScope le entry.id) ∧
      ∀ id, settled state id → settled (state.leaveScope le entry.id) id

/-- `after` follows `before` while runs begin, advance and end: every occurrence key issued stays issued, each scope occurrence
of `after` stood in `before` or was issued since, what has settled stays settled, no other slot holds a scope
occurrence it did not (`Laws.State.InstanceSlotWithin`), and every scope key issued stays issued. -/
def Follows (settled : State → OccurrenceId → Prop) (before after : State) : Prop :=
  Laws.State.OccurrenceGrows before after ∧
    (∀ entry ∈ after.scopes, entry ∈ before.scopes ∨ ¬ Laws.State.ScopeIssued before entry.id) ∧
    (∀ id, settled before id → settled after id) ∧
    Laws.State.InstanceSlotWithin before after ∧ Laws.State.ScopeGrows before after

theorem Follows.grows {settled : State → OccurrenceId → Prop} {before after : State} (follows : Follows settled before after) :
    Laws.State.ScopeGrows before after :=
  follows.2.2.2.2

theorem Follows.refl {settled : State → OccurrenceId → Prop} (state : State) : Follows settled state state :=
  ⟨.refl _, fun _ member => .inl member, fun _ => id, .refl state, .refl _⟩

theorem Follows.trans {settled : State → OccurrenceId → Prop} {first second third : State} (one : Follows settled first second)
    (two : Follows settled second third) : Follows settled first third :=
  ⟨one.1.trans two.1, fun entry member => (two.2.1 entry member).elim (one.2.1 entry)
    fun fresh => .inr fun issued => fresh (one.grows.issued issued), fun id settled => two.2.2.1 id (one.2.2.1 id settled),
    one.2.2.2.1.trans two.2.2.2.1, one.grows.trans two.grows⟩

/-- A change that keeps the scope occurrences, the issued identities, what the other slots hold and what has settled is
followed. -/
theorem Follows.same {settled : State → OccurrenceId → Prop} {before after : State} (kept : ∀ id, settled before id → settled after id)
    (scopes : after.scopes = before.scopes) (issued : Laws.State.OccurrenceGrows before after)
    (within : Laws.State.InstanceSlotWithin before after) (grows : Laws.State.ScopeGrows before after) :
    Follows settled before after :=
  ⟨issued, fun _ member => .inl (scopes ▸ member), kept, within, grows⟩

/-- A context entered below a scope occurrence that stands issues no occurrence key and takes a fresh scope key, so
every occurrence key issued stays issued. -/
theorem RunsOps.enteredGrows {inv : State → Prop} {settled : State → OccurrenceId → Prop} {program : Program}
    (ops : RunsOps program inv settled) {state : State} (holds : inv state) {element : ElementId}
    {parent : ScopeOccurrenceId} (stands : parent ∈ state.scopes.map (·.id)) (locals : List (String × Value)) :
    Laws.State.OccurrenceGrows state (state.enterScope element parent locals none).1 := by
  obtain ⟨_, counters, scopesEq, _⟩ := ops.entered state element parent locals
  obtain ⟨⟨unissued, _, grows⟩, table⟩ := ops.fresh state element parent locals holds stands
  refine .enter grows (fun x standing => ?_) counters table
  change x ∈ (state.enterScope element parent locals none).1.scopes.map (·.id) at standing
  obtain ⟨entry, inside, rfl⟩ := List.mem_map.mp standing
  rw [Laws.State.scopes_eq, scopesEq] at inside
  rcases Laws.State.mem_scopeList_insert_cases inside with old | rfl
  · exact .inl (List.mem_map_of_mem old)
  · exact .inr unissued

/-- No run holds `context` as a running handler's. -/
def Unheld (state : State) (context : ScopeOccurrenceId) : Prop :=
  ∀ run ∈ state.slots.compensation.runs, context ∉ run.running.keys

/-- A property every step of a monadic left fold in `Except` keeps holds of its result. -/
theorem foldlM_keeps {α β ε : Type} (P : α → Prop) (f : α → β → Except ε α) :
    ∀ (l : List β) (a b : α), (∀ a x c, x ∈ l → P a → f a x = .ok c → P c) → P a → l.foldlM f a = .ok b → P b
  | [], _, _, _, holds, ran => by
    cases ran
    exact holds
  | x :: l, a, b, step, holds, ran => by
    simp only [List.foldlM_cons, bind, Except.bind] at ran
    split at ran
    · cases ran
    · rename_i c applied
      exact foldlM_keeps P f l c b (fun a' x' c' member => step a' x' c' (List.mem_cons_of_mem _ member))
        (step a x c (List.mem_cons_self ..) holds applied) ran

/-- What ending the run in `scope` leaves before it resumes: `inv`, what follows, every scope occurrence, only runs
held before, and every run of another scope occurrence. -/
def Ended (inv : State → Prop) (settled : State → OccurrenceId → Prop) (scope : ScopeOccurrenceId) (state ended : State) : Prop :=
  inv ended ∧ Follows settled state ended ∧ ended.scopes = state.scopes ∧
    (∀ run ∈ ended.slots.compensation.runs, run ∈ state.slots.compensation.runs) ∧
    ∀ run ∈ state.slots.compensation.runs, run.scope ≠ scope → run ∈ ended.slots.compensation.runs

/-- What an advance of the run in `scope` keeps from `state` to `after`: `inv`, what follows, and, while no run holds
`scope` as a handler's context, every scope occurrence and every run of another scope occurrence that stands. -/
def Advanced (inv : State → Prop) (settled : State → OccurrenceId → Prop) (scope : ScopeOccurrenceId) (state after : State) :
    Prop :=
  inv after ∧ Follows settled state after ∧ (Unheld state scope → (∀ entry ∈ state.scopes, entry ∈ after.scopes) ∧
    ∀ run ∈ state.slots.compensation.runs, run.scope ∈ state.scopes.map (·.id) → run.scope ≠ scope →
      run ∈ after.slots.compensation.runs)

/-- What a handler or group begun in `scope` keeps from `state` to `after`: `inv`, what follows, every scope
occurrence and every run whose scope occurrence stands, and the context it began in is issued at or after `state`'s
counter and lies directly in `scope`. -/
def Begun (inv : State → Prop) (settled : State → OccurrenceId → Prop) (scope : ScopeOccurrenceId) (state after : State)
    (context : ScopeOccurrenceId) : Prop :=
  inv after ∧ Follows settled state after ∧ (∀ entry ∈ state.scopes, entry ∈ after.scopes) ∧
    (¬ Laws.State.ScopeIssued state context ∧ Laws.State.ScopeIssued after context) ∧
    (∀ entry ∈ after.scopes, entry.id = context → entry.parent = some scope) ∧
    ∀ run ∈ state.slots.compensation.runs, run.scope ∈ state.scopes.map (·.id) → run ∈ after.slots.compensation.runs

/-- Recording the journal facts of the snapshot a context restored, once it began, keeps what beginning it kept. -/
theorem Begun.recorded {inv : State → Prop} {settled : State → OccurrenceId → Prop} {program : Program}
    (ops : RunsOps program inv settled) {scope context : ScopeOccurrenceId} {state after : State}
    (begun : Begun inv settled scope state after context) (facts : List WriteFact) :
    Begun inv settled scope state (after.recordWrites facts) context := by
  obtain ⟨holds, follows, rest⟩ := begun
  obtain ⟨kept, settles⟩ := ops.recordWrites after facts holds
  have same := Laws.State.recordWrites_eq after facts
  rw [same] at kept settles ⊢
  exact ⟨kept, follows.trans (.same settles rfl (.refl _) (.refl _) (.refl _)), rest⟩

/-- Every context the runs `held`, of `state`, hold running is a running context of `state`. -/
theorem held_running {state : State} {runs : List CompensationRun}
    (held : ∀ run ∈ runs, run ∈ state.slots.compensation.runs) :
    ∀ run ∈ runs, ∀ context ∈ run.running.keys,
      (∃ other ∈ state.slots.compensation.runs, context ∈ other.running.keys) ∨ ¬ Laws.State.SlotScope state context :=
  fun run member _ running => .inl ⟨run, held run member, running⟩

/-- A run `state` holds resumes only by a reservation pending in `state`, which keeps `inv`. -/
theorem held_pending {inv : State → Prop} {state : State} (holds : inv state) {run : CompensationRun}
    (member : run ∈ state.slots.compensation.runs) {element : ElementId} {at_ : ScopeOccurrenceId} {leave : Leave}
    (resumed : run.resume = some (.occur element at_ leave)) : Laws.Step.PendingIn inv element :=
  ⟨state, holds, .inr (.inr ⟨run, member, at_, leave, resumed⟩)⟩

/-- The runs `held`, of `state`, which keeps `inv`, resume only by reservations pending in a state that kept it. -/
theorem held_resumes {inv : State → Prop} {state : State} {runs : List CompensationRun} (holds : inv state)
    (held : ∀ run ∈ runs, run ∈ state.slots.compensation.runs) :
    ∀ run ∈ runs, ∀ element at_ leave, run.resume = some (.occur element at_ leave) →
      Laws.Step.PendingIn inv element :=
  fun run member _ _ _ resumed => held_pending holds (held run member) resumed

/-- Runs `state`, which keeps `inv`, held, followed by one whose resume, if a reservation, is pending, resume only by
pending reservations. -/
theorem put_resumes {inv : State → Prop} {state : State} {runs : RunMap} {run : CompensationRun}
    (holds : inv state) (held : ∀ other ∈ runList runs, other ∈ state.slots.compensation.runs)
    (pending : ∀ element at_ leave, run.resume = some (.occur element at_ leave) → Laws.Step.PendingIn inv element) :
    ∀ other ∈ runList (runs.put run), ∀ element at_ leave, other.resume = some (.occur element at_ leave) →
      Laws.Step.PendingIn inv element := fun other member element at_ leave resumed =>
  (Laws.State.mem_put_or member).elim (fun old => held_pending holds (held other old) resumed) fun new =>
    pending element at_ leave (new ▸ resumed)

/-- `put_resumes` read through `putRun`. -/
theorem putRun_pending {inv : State → Prop} {state : State} {c : Compensations} {run : CompensationRun}
    (holds : inv state) (held : ∀ other ∈ runList c.runMap, other ∈ state.slots.compensation.runs)
    (pending : ∀ element at_ leave, run.resume = some (.occur element at_ leave) → Laws.Step.PendingIn inv element) :
    ∀ other ∈ (c.putRun run).runs, ∀ element at_ leave, other.resume = some (.occur element at_ leave) →
      Laws.Step.PendingIn inv element := fun other member =>
  put_resumes holds held pending other (by rwa [Laws.State.putRun_runs] at member)

/-- A run that ends by queuing a completion or an occurrence keeps what `Compensation.advance` keeps. -/
theorem Ended.queue {inv : State → Prop} {settled : State → OccurrenceId → Prop} {program : Program} (ops : RunsOps program inv settled)
    {state ended : State} {scope : ScopeOccurrenceId} (done : Ended inv settled scope state ended) {signal : Signal}
    (queued : inv (ended.signal signal) ∧ ∀ id, settled ended id → settled (ended.signal signal) id) :
    Advanced inv settled scope state (ended.signal signal) :=
  have shape := ops.signalled ended signal
  ⟨queued.1, done.2.1.trans (.same queued.2 shape.1 shape.2.1 (.ofSlots shape.2.2)
    (ops.signalGrows ended signal)), fun _ =>
    ⟨fun entry member => by
      rw [shape.1, done.2.2.1]
      exact member, fun run member _ other => by
      rw [shape.2.2]
      exact done.2.2.2.2 run member other⟩⟩

/-- A run that ends without resuming anything keeps what `Compensation.advance` keeps. -/
theorem Ended.done {inv : State → Prop} {settled : State → OccurrenceId → Prop} {state ended : State}
    {scope : ScopeOccurrenceId} (done : Ended inv settled scope state ended) : Advanced inv settled scope state ended :=
  ⟨done.1, done.2.1, fun _ => ⟨fun _entry member => done.2.2.1 ▸ member,
    fun run member _ other => done.2.2.2.2 run member other⟩⟩

theorem Ended.complete {inv : State → Prop} {settled : State → OccurrenceId → Prop} {program : Program} (ops : RunsOps program inv settled)
    {state ended : State} {scope : ScopeOccurrenceId} (done : Ended inv settled scope state ended) {id : OccurrenceId}
    (completes : settled state id) (leave : Leave) (writes : Outputs) (rule : WriteRule)
    (resumed : ∃ held, inv held ∧ ∃ run ∈ held.slots.compensation.runs, run.resume = some (.complete id leave)) :
    Advanced inv settled scope state (ended.signal (.complete id leave writes rule)) :=
  done.queue ops (ops.complete _ _ _ _ _ done.1 (done.2.1.2.2.1 _ completes) resumed)

/-! ## Where stored records come from -/

/-- A record held in `state` names its own elements where it is held. -/
theorem RecordHeld.narrow {program : Program} {state : State} {elements others : List ElementId}
    {scope at_ : ScopeOccurrenceId} (held : RecordHeld program state elements scope)
    (fewer : ∀ element ∈ others, element ∈ elements)
    (linked : InstanceLinked program state scope at_) : RecordHeld program state others at_ := by
  obtain ⟨source, from_, holding, rest⟩ := held
  exact ⟨source, from_, holding, rest.1.trans linked, fun element named => rest.2 element (fewer element named)⟩

/-- A compensation that retains records `state` retains and whose runs are `state`'s, holding some of their pending
records, comes from `state`. -/
theorem StoredFrom.held {program : Program} {state : State} {resumed : Resume → Prop} {compensation : Compensations}
    (retained : ∀ record ∈ compensation.retained.values, record ∈ state.slots.compensation.retained.values)
    (runs : ∀ run ∈ compensation.runs, ∃ held ∈ state.slots.compensation.runs, held.scope = run.scope ∧
      held.resume = run.resume ∧ ∀ record ∈ run.pending.values, record ∈ held.pending.values) :
    StoredFrom program state resumed compensation := by
  refine ⟨fun record member => .inl ⟨record, _, .inl ⟨retained record member, rfl⟩, .refl _, fun _ => id⟩,
    fun run member => ?_⟩
  obtain ⟨held, inside, placedAt, rest⟩ := runs run member
  exact ⟨fun record pending => .inl ⟨record, run.scope, .inr ⟨held, inside, rest.2 record pending, placedAt⟩, .refl _,
    fun _ => id⟩, fun resume same => .inl ⟨held, inside, rest.1.trans same⟩⟩

/-- Provenance that admits fewer fresh resumes admits more. -/
theorem StoredFrom.mono {program : Program} {state : State} {resumed more : Resume → Prop}
    {compensation : Compensations} (stored : StoredFrom program state resumed compensation)
    (implies : ∀ resume, resumed resume → more resume) : StoredFrom program state more compensation :=
  ⟨stored.1, fun run member => ⟨(stored.2 run member).1, fun resume same =>
    ((stored.2 run member).2 resume same).imp_right (implies resume)⟩⟩

/-- A record `state` retains is held where it is retained. -/
theorem RecordHeld.retained {program : Program} {state : State} {record : Compensable}
    (member : record ∈ state.slots.compensation.retained.values) :
    RecordHeld program state (recordElements record) record.scope :=
  ⟨record, _, .inl ⟨member, rfl⟩, .refl _, fun _ => id⟩

/-- A record a run of `state` holds pending is held in the run's scope occurrence. -/
theorem RecordHeld.pending {program : Program} {state : State} {run : CompensationRun} {record : Compensable}
    (member : run ∈ state.slots.compensation.runs) (pending : record ∈ run.pending.values) :
    RecordHeld program state (recordElements record) run.scope :=
  ⟨record, _, .inr ⟨run, member, pending, rfl⟩, .refl _, fun _ => id⟩

/-- A run put into a compensation that comes from `state` keeps it coming from there, for records from there and a
resume `resumed` admits. -/
theorem StoredFrom.put {program : Program} {state : State} {resumed : Resume → Prop}
    {compensation : Compensations} {run : CompensationRun}
    (stored : StoredFrom program state resumed compensation)
    (pending : ∀ record ∈ run.pending.values, RecordFrom program state record run.scope)
    (resumes : ∀ resume, run.resume = some resume → resumed resume) :
    StoredFrom program state resumed (compensation.putRun run) := by
  refine ⟨by rw [Laws.State.putRun_retained]; exact stored.1, fun other member => ?_⟩
  rw [Laws.State.runs_eq, Laws.State.putRun_runMap] at member
  rcases Laws.State.mem_runList_put.mp member with rfl | ⟨old, _⟩
  · exact ⟨pending, fun resume same => .inr (resumes resume same)⟩
  · exact stored.2 other old

/-- `StoredFrom.put` as `State.startRun` writes the run: put, the retained records replaced by `kept`. -/
theorem StoredFrom.startRun {program : Program} {state : State} {resumed : Resume → Prop}
    {c : Compensations} {kept : Records Compensable} {touched : Records Unit} {index : RetainedIndex} {run : CompensationRun}
    (stored : StoredFrom program state resumed { c with retained := kept })
    (pending : ∀ record ∈ run.pending.values, RecordFrom program state record run.scope)
    (resumes : ∀ resume, run.resume = some resume → resumed resume) :
    StoredFrom program state resumed { c.putRun run with retained := kept, touchedRetained := touched, retainedIn := index } := by
  have put := stored.put pending resumes
  unfold StoredFrom at put ⊢
  simp only [Laws.State.runs_eq, Laws.State.putRun_runMap, Laws.State.putRun_retained] at put ⊢
  exact put

/-- Where a record comes from reads only the scope occurrences, the occurrences and the compensation slot. -/
theorem RecordHeld.congr {program : Program} {s t : State} {elements : List ElementId} {scope : ScopeOccurrenceId}
    (scopes : t.scopes = s.scopes) (occurrences : t.occurrences = s.occurrences)
    (slot : t.slots.compensation = s.slots.compensation) (held : RecordHeld program s elements scope) :
    RecordHeld program t elements scope := by
  obtain ⟨source, at_, holding, rest⟩ := held
  exact ⟨source, at_, by rw [slot]; exact holding, rest.1.congr scopes occurrences, rest.2⟩

theorem RecordFrom.congr {program : Program} {s t : State} {record : Compensable} {scope : ScopeOccurrenceId}
    (scopes : t.scopes = s.scopes) (occurrences : t.occurrences = s.occurrences)
    (slot : t.slots.compensation = s.slots.compensation) (from_ : RecordFrom program s record scope) :
    RecordFrom program t record scope :=
  from_.imp (.congr scopes occurrences slot) fun ⟨occurrence, member, rest⟩ => ⟨occurrence, occurrences ▸ member,
    rest.1, rest.2.1.congr scopes occurrences, rest.2.2.1, fun child inside => (rest.2.2.2 child inside).congr scopes
      occurrences slot⟩

theorem StoredFrom.congr {program : Program} {s t : State} {resumed : Resume → Prop} {compensation : Compensations}
    (scopes : t.scopes = s.scopes) (occurrences : t.occurrences = s.occurrences)
    (slot : t.slots.compensation = s.slots.compensation) (stored : StoredFrom program s resumed compensation) :
    StoredFrom program t resumed compensation :=
  ⟨fun record member => (stored.1 record member).congr scopes occurrences slot, fun run member =>
    ⟨fun record pending => ((stored.2 run member).1 record pending).congr scopes occurrences slot, fun resume same =>
      ((stored.2 run member).2 resume same).imp_left fun ⟨held, inside, resumes⟩ => ⟨held, slot ▸ inside, resumes⟩⟩⟩

/-- Provenance whose resumes were queued in states that kept `inv` holds of any weaker invariant. -/
theorem StoredFrom.weaken {program : Program} {state : State} {inv more : State → Prop} {compensation : Compensations}
    (stored : StoredFrom program state (ResumeQueued inv state) compensation) (implies : ∀ t, inv t → more t) :
    StoredFrom program state (ResumeQueued more state) compensation :=
  stored.mono fun _ ⟨queue, holds, rest⟩ => ⟨queue, implies queue holds, rest⟩

/-- Records naming only elements of a record a run of `state` holds pending, as the records it keeps do once they are
begun in a context entered for it below the run's scope occurrence, come from that record: the context calls no
instance. -/
theorem entered_children {inv : State → Prop} {settled : State → OccurrenceId → Prop} {program : Program}
    (ops : RunsOps program inv settled) {state : State} {run : CompensationRun} {scope : ScopeOccurrenceId}
    (member : run ∈ state.slots.compensation.runs) (own : run.scope = scope) {record : Compensable}
    (pending : record ∈ run.pending.values) (element : ElementId) (locals : List (String × Value)) {records : List Compensable}
    (kept : ∀ child ∈ records, ∀ named ∈ recordElements child, named ∈ recordElements record) :
    ∀ child ∈ records,
      RecordFrom program (state.enterScope element scope locals none).1 child (state.enterScope element scope locals none).2 := by
  subst own
  obtain ⟨link, -, scopesEq, slotsEq⟩ := ops.entered state element run.scope locals
  intro child inside
  have linked : InstanceLinked program (state.enterScope element run.scope locals none).1
      (state.enterScope element run.scope locals none).2 run.scope :=
    .parent { id := (state.enterScope element run.scope locals none).2, element := some element,
              position := .fresh state.issuing (state.issueNext + 1), occurrence := none }
      run.scope (by rw [Laws.State.scopes_eq, scopesEq]; exact Laws.State.mem_scopeList_insert_self) link (Or.inl rfl)
  exact .inl (RecordHeld.narrow (.pending (by rw [slotsEq]; exact member) pending) (kept child inside) linked.symm)

theorem ended_store {inv : State → Prop} {settled : State → OccurrenceId → Prop} {program : Program} (ops : RunsOps program inv settled) {state : State}
    (holds : inv state) (scope : ScopeOccurrenceId) (compensation : Compensations)
    (held : ∀ run ∈ compensation.runs, run ∈ state.slots.compensation.runs)
    (kept : ∀ run ∈ state.slots.compensation.runs, run.scope ≠ scope → run ∈ compensation.runs)
    (retained : compensation.retained = state.slots.compensation.retained)
    (retainedIn : compensation.retainedIn = state.slots.compensation.retainedIn)
    (indexed : Laws.State.HoldersIndexed state.slots.compensation → Laws.State.HoldersIndexed compensation)
    (counted : Laws.State.ResumesCounted state.slots.compensation → Laws.State.ResumesCounted compensation)
    (triggered : Laws.State.TriggersCounted state.slots.compensation → Laws.State.TriggersCounted compensation)
    (registry : Laws.State.RegistryCompact state.slots.compensation → Laws.State.RegistryCompact compensation)
    (committed : Laws.State.TouchedCommitted state.slots.compensation → Laws.State.TouchedCommitted compensation)
    (reporting : List ScopeOccurrenceId) (reported : Laws.State.ResumesReported state compensation reporting) :
    Ended inv settled scope state { state with slots := { state.slots with compensation }, reporting } :=
  have stored := ops.store state compensation reporting holds (fun run member => .inl (held run member)) (held_running held)
    (held_resumes holds held) (.held (fun _ member => retained ▸ member) fun run member =>
      ⟨run, held run member, rfl, rfl, fun _ => id⟩) indexed
    (fun formed => by unfold Laws.State.RetainedIndexed; rw [retained, retainedIn]; exact formed) counted triggered registry
    ((ops.tabled state holds).sub held fun _ _ found => retained ▸ found) committed reported
  ⟨stored.1, .same stored.2 rfl (.refl _) (.ofCompensation rfl) (.refl _), rfl, held, kept⟩

theorem ended_cancel {inv : State → Prop} {settled : State → OccurrenceId → Prop} {program : Program} (ops : RunsOps program inv settled) {state : State}
    (holds : inv state) (scope : ScopeOccurrenceId) (compensation : Compensations)
    (held : ∀ run ∈ compensation.runs, run ∈ state.slots.compensation.runs)
    (kept : ∀ run ∈ state.slots.compensation.runs, run.scope ≠ scope → run ∈ compensation.runs)
    (retained : compensation.retained = state.slots.compensation.retained)
    (retainedIn : compensation.retainedIn = state.slots.compensation.retainedIn)
    (indexed : Laws.State.HoldersIndexed state.slots.compensation → Laws.State.HoldersIndexed compensation)
    (counted : Laws.State.ResumesCounted state.slots.compensation → Laws.State.ResumesCounted compensation)
    (triggered : Laws.State.TriggersCounted state.slots.compensation → Laws.State.TriggersCounted compensation)
    (registry : Laws.State.RegistryCompact state.slots.compensation → Laws.State.RegistryCompact compensation)
    (committed : Laws.State.TouchedCommitted state.slots.compensation → Laws.State.TouchedCommitted compensation)
    (reporting : List ScopeOccurrenceId) (reported : Laws.State.ResumesReported state compensation reporting) (occurrence : OccurrenceId) :
    Ended inv settled scope state (({ state with slots := { state.slots with compensation }, reporting } : State).signal
      (.cancel occurrence)) :=
  have stored := ended_store ops holds scope compensation held kept retained retainedIn indexed counted triggered registry committed reporting
    reported
  have cancelled := ops.cancel _ occurrence stored.1
  have shape := ops.signalled { state with slots := { state.slots with compensation }, reporting } (.cancel occurrence)
  ⟨cancelled.1, stored.2.1.trans (.same cancelled.2 shape.1 shape.2.1 (.ofSlots shape.2.2)
    (ops.signalGrows _ _)),
    shape.1.trans stored.2.2.1, fun run member => by
      rw [shape.2.2] at member
      exact held run member, fun run member other => by
      rw [shape.2.2]
      exact kept run member other⟩

/-- A handler begun in a context entered below a scope occurrence that stands, by a last step `last` that keeps the
scope occurrences and the slots (the handler's begin, or its `asyncBefore` job, R-07), keeps what
`Compensation.beginHandler` keeps. -/
theorem entered_keeps {inv : State → Prop} {settled : State → OccurrenceId → Prop} {program : Program} (ops : RunsOps program inv settled) {state : State}
    (holds : inv state) {scope : ScopeOccurrenceId} (stands : scope ∈ state.scopes.map (·.id)) (handler : ElementId)
    (anchor : Laws.Flow.RecordAnchor state handler scope)
    {locals : List (String × Value)} (compensation : Compensations)
    (runs : compensation.runs = (state.enterScope handler scope locals none).1.slots.compensation.runs)
    (provenance : StoredFrom program (state.enterScope handler scope locals none).1
      (ResumeQueued inv (state.enterScope handler scope locals none).1) compensation)
    (indexed : Laws.State.HoldersIndexed (state.enterScope handler scope locals none).1.slots.compensation →
      Laws.State.HoldersIndexed compensation)
    (retainedIndexed : Laws.State.RetainedIndexed (state.enterScope handler scope locals none).1.slots.compensation →
      Laws.State.RetainedIndexed compensation)
    (counted : Laws.State.ResumesCounted (state.enterScope handler scope locals none).1.slots.compensation →
      Laws.State.ResumesCounted compensation)
    (triggered : Laws.State.TriggersCounted (state.enterScope handler scope locals none).1.slots.compensation →
      Laws.State.TriggersCounted compensation)
    (registry : Laws.State.RegistryCompact (state.enterScope handler scope locals none).1.slots.compensation →
      Laws.State.RegistryCompact compensation)
    (tabled : Laws.State.RecordsTabled (state.enterScope handler scope locals none).1 compensation)
    (committed : Laws.State.TouchedCommitted (state.enterScope handler scope locals none).1.slots.compensation →
      Laws.State.TouchedCommitted compensation) {reporting : List ScopeOccurrenceId}
    (reported : Laws.State.ResumesReported (state.enterScope handler scope locals none).1 compensation reporting)
    (last : State → State)
    (lastKeeps : ∀ s, inv s → (state.enterScope handler scope locals none).2 ∈ s.scopes.map (·.id) →
      (∃ entry ∈ s.scopes, entry.id = (state.enterScope handler scope locals none).2 ∧ entry.element = some handler ∧
        entry.calledInstance = none) → scope ∈ s.scopes.map (·.id) →
      inv (last s) ∧ (∀ other, settled s other → settled (last s) other) ∧ Laws.State.OccurrenceGrows s (last s) ∧
        Laws.State.ScopeGrows s (last s))
    (lastShape : ∀ s, (last s).scopes = s.scopes ∧ (last s).slots = s.slots) :
    Begun inv settled scope state (last { (state.enterScope handler scope locals none).1 with
      slots := { (state.enterScope handler scope locals none).1.slots with compensation }, reporting })
      (state.enterScope handler scope locals none).2 := by
  obtain ⟨link, issuedNext, scopesEq, slotsEq⟩ := ops.entered state handler scope locals
  obtain ⟨⟨unissued, issuedAfter, grows⟩, -⟩ := ops.fresh state handler scope locals holds stands
  have enter := ops.enter state handler scope locals holds stands anchor
  generalize entering : state.enterScope handler scope locals none = entered
    at link issuedNext scopesEq slotsEq unissued issuedAfter grows enter runs provenance indexed retainedIndexed counted triggered registry tabled committed
      reported lastKeeps
  have fresh : ∀ entry ∈ state.scopes, entry.id ≠ entered.2 := fun entry member same =>
    unissued (same ▸ ops.issued state holds entry member)
  have stored := ops.store entered.1 compensation reporting enter.1 (fun run member => .inl (runs ▸ member))
    (held_running fun run member => runs ▸ member) (held_resumes enter.1 fun run member => runs ▸ member) provenance indexed retainedIndexed counted triggered registry
    tabled committed reported
  have standsEntered : entered.2 ∈ ({ entered.1 with slots := { entered.1.slots with compensation }, reporting } : State).scopes.map (·.id) := by
    change _ ∈ entered.1.scopes.map _
    rw [Laws.State.scopes_eq, scopesEq]
    exact List.mem_map_of_mem Laws.State.mem_scopeList_insert_self
  have entry : ∃ entry ∈ ({ entered.1 with slots := { entered.1.slots with compensation }, reporting } : State).scopes, entry.id = entered.2 ∧
      entry.element = some handler ∧ entry.calledInstance = none := by
    change ∃ entry ∈ entered.1.scopes, _
    rw [Laws.State.scopes_eq, scopesEq]
    exact ⟨_, Laws.State.mem_scopeList_insert_self, rfl, rfl, rfl⟩
  have standsScope : scope ∈ ({ entered.1 with slots := { entered.1.slots with compensation }, reporting } : State).scopes.map (·.id) := by
    change _ ∈ entered.1.scopes.map _
    rw [Laws.State.scopes_eq, scopesEq]
    obtain ⟨old, inside, rfl⟩ := List.mem_map.mp stands
    exact List.mem_map_of_mem (Laws.State.mem_scopeList_insert_of (ops.keyed state holds) inside (fresh old inside))
  have begun := lastKeeps _ stored.1 standsEntered entry standsScope
  have shape := lastShape { entered.1 with slots := { entered.1.slots with compensation }, reporting }
  have scopesAfter : ∀ found, found ∈ (last ({ entered.1 with slots := { entered.1.slots with compensation }, reporting } : State)).scopes ↔
        found ∈ state.scopes ∨
          found = { id := entered.2, element := some handler, position := .fresh state.issuing (state.issueNext + 1),
                    occurrence := none } :=
    fun found => by
      rw [shape.1]
      change found ∈ entered.1.scopes ↔ _
      rw [Laws.State.scopes_eq, scopesEq]
      exact Laws.State.mem_scopeList_insert_fresh (ops.keyed state holds)
        (new := { id := entered.2, element := some handler, position := .fresh state.issuing (state.issueNext + 1),
                  occurrence := none }) fresh
  refine ⟨begun.1, ⟨?_, fun entry member => ?_, fun id settled => begun.2.1 id (stored.2 id (enter.2 id settled)),
    .ofCompensation (compensation := compensation) ?_, grows.trans begun.2.2.2⟩,
    fun entry member => (scopesAfter entry).mpr (.inl member),
    ⟨unissued, begun.2.2.2.issued issuedAfter⟩, fun entry member same => ?_, fun run member _ => ?_⟩
  · exact Laws.State.OccurrenceGrows.trans (t := entered.1) (entering ▸ ops.enteredGrows holds stands locals) begun.2.2.1
  · rcases (scopesAfter _).mp member with old | rfl
    · exact .inl old
    · exact .inr unissued
  · rw [shape.2]
    change { entered.1.slots with compensation } = _
    rw [slotsEq]
  · rcases (scopesAfter _).mp member with old | rfl
    · exact absurd same (fresh entry old)
    · exact link
  · rw [shape.2]
    change run ∈ compensation.runs
    rw [runs, slotsEq]
    exact member

/-- A handler begun in a context entered below a scope occurrence that stands keeps what `Compensation.beginHandler`
keeps: the handler's begin, or for a Compensation Event Sub-Process marked `asyncBefore` its job in the context (R-07). -/
theorem handler_keeps {inv : State → Prop} {settled : State → OccurrenceId → Prop} {program : Program} (ops : RunsOps program inv settled) {state : State}
    (holds : inv state) {scope : ScopeOccurrenceId} (stands : scope ∈ state.scopes.map (·.id)) (handler : ElementId)
    {priority : Option Int} (anchor : Laws.Flow.RecordAnchor state handler scope)
    {locals : List (String × Value)} (compensation : Compensations)
    (runs : compensation.runs = (state.enterScope handler scope locals none).1.slots.compensation.runs)
    (provenance : StoredFrom program (state.enterScope handler scope locals none).1
      (ResumeQueued inv (state.enterScope handler scope locals none).1) compensation)
    (indexed : Laws.State.HoldersIndexed (state.enterScope handler scope locals none).1.slots.compensation →
      Laws.State.HoldersIndexed compensation)
    (retainedIndexed : Laws.State.RetainedIndexed (state.enterScope handler scope locals none).1.slots.compensation →
      Laws.State.RetainedIndexed compensation)
    (counted : Laws.State.ResumesCounted (state.enterScope handler scope locals none).1.slots.compensation →
      Laws.State.ResumesCounted compensation)
    (triggered : Laws.State.TriggersCounted (state.enterScope handler scope locals none).1.slots.compensation →
      Laws.State.TriggersCounted compensation)
    (registry : Laws.State.RegistryCompact (state.enterScope handler scope locals none).1.slots.compensation →
      Laws.State.RegistryCompact compensation)
    (tabled : Laws.State.RecordsTabled (state.enterScope handler scope locals none).1 compensation)
    (committed : Laws.State.TouchedCommitted (state.enterScope handler scope locals none).1.slots.compensation →
      Laws.State.TouchedCommitted compensation) {reporting : List ScopeOccurrenceId}
    (reported : Laws.State.ResumesReported (state.enterScope handler scope locals none).1 compensation reporting) :
    Begun inv settled scope state (if program.standsHandler handler then
        ({ (state.enterScope handler scope locals none).1 with
        slots := { (state.enterScope handler scope locals none).1.slots with compensation }, reporting }.openHandlerJob
          { (state.enterScope handler scope locals none).1 with
        slots := { (state.enterScope handler scope locals none).1.slots with compensation }, reporting }.logicalTimeMs priority handler (state.enterScope handler scope locals none).2).1
      else { (state.enterScope handler scope locals none).1 with
        slots := { (state.enterScope handler scope locals none).1.slots with compensation }, reporting }.signal (.begin
        { element := handler, scope := (state.enterScope handler scope locals none).2
          continuation := .compensation (State.publishedIn { (state.enterScope handler scope locals none).1 with
            slots := { (state.enterScope handler scope locals none).1.slots with compensation }, reporting } program scope) }))
      (state.enterScope handler scope locals none).2 :=
  entered_keeps ops holds stands handler anchor compensation runs provenance indexed retainedIndexed counted triggered registry
    tabled committed reported (fun s => if program.standsHandler handler then
        (s.openHandlerJob s.logicalTimeMs priority handler (state.enterScope handler scope locals none).2).1
      else s.signal (.begin
        { element := handler, scope := (state.enterScope handler scope locals none).2
          continuation := .compensation (s.publishedIn program scope) }))
    (fun s held standsIn entry standsScope => by
      split
      · next stood =>
        have kept := ops.stand s handler _ scope s.logicalTimeMs priority held standsIn entry
          ⟨_, by rw [Laws.State.enterScope_eq]⟩ stood
        exact ⟨kept.1, kept.2.2.2, kept.2.1, kept.2.2.1⟩
      · have published : s.publishedIn program scope ∈ s.scopes.map (·.id) := by
          rcases Laws.State.publishedIn_from s program scope with same | stood
          · rw [same]; exact standsScope
          · exact List.mem_map.mpr (Laws.State.mem_of_stands stood)
        have begun := ops.begin s handler _ _ held standsIn entry published
        exact ⟨begun.1, begun.2, (ops.signalled s _).2.1, ops.signalGrows s _⟩)
    fun s => by
      split
      · exact Laws.State.openHandlerJob_shape s _ priority handler _
      · exact ⟨(ops.signalled s _).1, (ops.signalled s _).2.2⟩

/-- What a run whose handlers have completed queues to resume its thrower (`advance_spec`) triggers no compensation,
whichever way it resumes. -/
theorem resumed_untriggered {onEnd : RunEnd} {ended after : State}
    (completes : ∀ occurrence leave, onEnd = .resume (some (.complete occurrence leave)) →
      after = ended.signal (.complete occurrence leave (.values []) .outward))
    (occurs : ∀ element at_ leave, onEnd = .resume (some (.occur element at_ leave)) →
      after = ended.signal (.occur element at_ leave [] .outward []))
    (raises : ∀ code message decided, onEnd = .resume (some (.raise code message decided)) →
      ∃ origin, after = ended.signal (.raise (.error code message) origin))
    {resume : Resume} (resumed : onEnd = .resume (some resume)) :
    ∃ signal, Laws.State.Untriggered signal ∧ after = ended.signal signal := by
  cases resume with
  | complete occurrence leave => exact ⟨_, Laws.Step.untriggered_complete _ _ _ _, completes _ _ resumed⟩
  | occur element at_ leave => exact ⟨_, Laws.Step.untriggered_occur _ _ _ _ _ _, occurs _ _ _ resumed⟩
  | raise code message decided =>
    obtain ⟨origin, raised⟩ := raises _ _ _ resumed
    exact ⟨_, Laws.Step.untriggered_raiseError _ _ _, raised⟩

end Kernel.Laws.Compensation
