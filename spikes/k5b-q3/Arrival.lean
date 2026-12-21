module

public import Kernel.Proofs.Concurrency.EqualUnit
import all Kernel.Step
import all Kernel.Step.Begin
import all Kernel.Step.Stale
import all Kernel.State
import all Kernel.State.Busy
import all Kernel.Step.Commit
import all Kernel.Step.Release

/-! Scratch (K5b reprice Q3): the arrival unit of a flow token restated generically over its take listeners and the
offer folds it runs (D8), with no `Unoffered` or `Unlistened` premise. Each listener or offer hook the unit runs is a
premise in that hook's own vocabulary (`Clause`: `HookSound`'s `localAt`/`failsAt` half, with `HookContract`'s
preservation), whatever list the hook selects and whatever its writes fire. -/

@[expose] public section

namespace K5bQ3.Arrival

open Kernel Kernel.Step Kernel.Laws.State Kernel.Proofs.Concurrency Kernel.Proofs.Concurrency.Equal

/-- **One hook run's clause, as a unit consumes it**: from every state of `Inv`, the run is local at `F` (successes and
failures, `Local`), and it keeps `Inv` (K5a's `HookContract` field of that hook). -/
structure Clause {α : Type} (Inv : State → Prop) (step : State → Except Failure (State × α)) (F : State → Equal.Footprint) : Prop where
  local_ : Local Inv step F
  keeps : ∀ s t a, Inv s → step s = .ok (t, a) → Inv t

/-! ## The take stage -/

/-- The take's first guard: the token's scope occurrence stands. -/
def scopeCheck (scope : ScopeOccurrenceId) (s : State) : Except Failure (State × Unit) := (requireScope s scope).map (s, ·)

/-- The writes not offered yet, and how many writes there are. -/
def pending (s : State) : Except Failure (State × (List WriteEvent × Nat)) := .ok (s, (s.writes.drop s.draft.offered, s.writes.length))

/-- The writes up to `n` marked offered. -/
def markUpTo (n : Nat) (interrupted : Bool) (s : State) : Except Failure (State × Bool) :=
  .ok ({ s with draft := { s.draft with offered := n } }, !interrupted)

/-- What follows the take listeners, by how they ended. -/
def afterTake (hooks : Hooks) (ctx : Ctx) (scope : ScopeOccurrenceId) : Listened → State → Except Failure (State × Bool)
  | .raised => fun s => .ok (s, false)
  | .silent => fun s => .ok (s, true)
  | .ran => andThen pending fun p => andThen (hooks.evaluateTaken ctx scope p.1) fun interrupted => markUpTo p.2 interrupted

/-- **`takeFlow` is its stages**, for any take listeners and any offer. -/
theorem takeFlow_stages (hooks : Hooks) (ctx : Ctx) (flow : FlowId) (scope : ScopeOccurrenceId) (source : Option FlowSource) :
    takeFlow hooks ctx flow scope source =
      andThen (scopeCheck scope) fun _ => andThen (hooks.take ctx flow scope source) (afterTake hooks ctx scope) := by
  funext s
  unfold takeFlow andThen scopeCheck
  cases requireScope s scope with
  | error e => rfl
  | ok u =>
    simp only [bind, Except.bind, Except.map]
    cases hooks.take ctx flow scope source s with
    | error e => rfl
    | ok r =>
      obtain ⟨heard, listened⟩ := r
      cases listened with
      | raised => rfl
      | silent => rfl
      | ran =>
        simp only [afterTake, andThen, pending, markUpTo, markOffered]
        cases hooks.evaluateTaken ctx scope (heard.writes.drop heard.draft.offered) heard with
        | error e => rfl
        | ok r => rfl

/-- The scope check reads whether the scope occurrence stands. -/
theorem scopeCheck_local {Inv : State → Prop} (scope : ScopeOccurrenceId) :
    Local Inv (scopeCheck scope) fun _ => ⟨(· = .scope scope), fun _ => False⟩ :=
  Local.read fun s s' _ _ agree => by
    have same := agree _ rfl
    simp only [Cell.Agree] at same
    unfold requireScope State.stands State.scopeOf?
    rw [same]

theorem pending_local {Inv : State → Prop} : Local Inv pending fun _ => ⟨(· = .running), fun _ => False⟩ := by
  refine Local.write (w := fun s => (s, (s.writes.drop s.draft.offered, s.writes.length))) fun s s' _ _ agree => ?_
  have run := agree .running rfl
  simp only [Cell.Agree, runningOf, Prod.mk.injEq] at run
  obtain ⟨-, -, -, -, -, r6, r7⟩ := run
  exact ⟨by simp only [r6, r7], fun c => ⟨False.elim, fun _ => ⟨.refl c _, .refl c _⟩⟩⟩

theorem markUpTo_local {Inv : State → Prop} (n : Nat) (interrupted : Bool) :
    Local Inv (markUpTo n interrupted) fun _ => ⟨(· = .running), (· = .running)⟩ := by
  refine Local.write (w := fun s => ({ s with draft := { s.draft with offered := n } }, !interrupted)) fun s s' _ _ agree => ?_
  have run := agree .running rfl
  simp only [Cell.Agree, runningOf, Prod.mk.injEq] at run
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := run
  refine ⟨rfl, fun c => ⟨fun h => ?_, fun h => ?_⟩⟩
  · subst h; simp [Cell.Agree, runningOf, r1, r2, r3, r4, r5, r6, r7]
  · cases c <;> first | exact absurd rfl h | exact ⟨rfl, rfl⟩

/-- What the take stage reads and writes: the scope check, the take listeners' cells, and where they ran the offer's
cells and the running parts. -/
def takeCells (hooks : Hooks) (ctx : Ctx) (flow : FlowId) (scope : ScopeOccurrenceId) (source : Option FlowSource)
    (T : State → Equal.Footprint) (E : List WriteEvent → State → Equal.Footprint) : State → Equal.Footprint :=
  Equal.Footprint.then (fun _ => ⟨(· = .scope scope), fun _ => False⟩) (scopeCheck scope) fun _ =>
    Equal.Footprint.then T (hooks.take ctx flow scope source) fun
      | .raised => fun _ => ⟨fun _ => False, fun _ => False⟩
      | .silent => fun _ => ⟨fun _ => False, fun _ => False⟩
      | .ran => Equal.Footprint.then (fun _ => ⟨(· = .running), fun _ => False⟩) pending fun p =>
          Equal.Footprint.then (E p.1) (hooks.evaluateTaken ctx scope p.1) fun _ _ => ⟨(· = .running), (· = .running)⟩

theorem const_local {α : Type} {Inv : State → Prop} (a : α) :
    Local Inv (fun s => .ok (s, a)) fun _ => ⟨fun _ => False, fun _ => False⟩ :=
  Local.write (w := fun s => (s, a)) fun _ _ _ _ _ => ⟨rfl, fun c => ⟨False.elim, fun _ => ⟨.refl c _, .refl c _⟩⟩⟩

/-- **The take stage is local, whatever its listeners and their offer**: it is local where the take clause and the
evaluateTaken clause are, from any state of `Inv`, the invariant both keep. -/
theorem takeFlow_local {Inv : State → Prop} {hooks : Hooks} {ctx : Ctx} {flow : FlowId} {scope : ScopeOccurrenceId}
    {source : Option FlowSource} {T : State → Equal.Footprint} {E : List WriteEvent → State → Equal.Footprint}
    (take : Clause Inv (hooks.take ctx flow scope source) T)
    (evaluated : ∀ writes, Clause Inv (hooks.evaluateTaken ctx scope writes) (E writes)) :
    Local Inv (takeFlow hooks ctx flow scope source) (takeCells hooks ctx flow scope source T E) := by
  rw [takeFlow_stages]
  refine (scopeCheck_local scope).bind (fun _ => take.local_.bind (fun listened => ?_) take.keeps) fun s t _ inv ran => by
    unfold scopeCheck at ran
    cases required : requireScope s scope with
    | error e => rw [required] at ran; cases ran
    | ok u => rw [required] at ran; cases ran; exact inv
  cases listened with
  | raised => exact const_local false
  | silent => exact const_local true
  | ran =>
    refine pending_local.bind (fun p => (evaluated p.1).local_.bind (fun interrupted => markUpTo_local p.2 interrupted)
      (evaluated p.1).keeps) fun s t _ inv ran => by cases ran; exact inv

/-- The take stage keeps `Inv`. -/
theorem takeFlow_keeps {Inv : State → Prop} {hooks : Hooks} {ctx : Ctx} {flow : FlowId} {scope : ScopeOccurrenceId}
    {source : Option FlowSource} {T : State → Equal.Footprint} {E : List WriteEvent → State → Equal.Footprint}
    (take : Clause Inv (hooks.take ctx flow scope source) T)
    (evaluated : ∀ writes, Clause Inv (hooks.evaluateTaken ctx scope writes) (E writes))
    (marked : ∀ s n, Inv s → Inv { s with draft := { s.draft with offered := n } }) :
    ∀ s t goes, Inv s → takeFlow hooks ctx flow scope source s = .ok (t, goes) → Inv t := by
  intro s t goes inv ran
  rw [takeFlow_stages] at ran
  unfold andThen scopeCheck at ran
  cases required : requireScope s scope with
  | error e => rw [required] at ran; cases ran
  | ok u =>
    rw [required] at ran
    simp only [Except.map] at ran
    cases took : hooks.take ctx flow scope source s with
    | error e => rw [took] at ran; cases ran
    | ok r =>
      obtain ⟨heard, listened⟩ := r
      rw [took] at ran
      have heardInv := take.keeps _ _ _ inv took
      cases listened with
      | raised => cases ran; exact heardInv
      | silent => cases ran; exact heardInv
      | ran =>
        simp only [afterTake, andThen, pending] at ran
        cases ev : hooks.evaluateTaken ctx scope (heard.writes.drop heard.draft.offered) heard with
        | error e => rw [ev] at ran; cases ran
        | ok r =>
          rw [ev] at ran
          obtain ⟨evaluated', interrupted⟩ := r
          simp only [markUpTo] at ran
          cases ran
          exact marked _ _ ((evaluated _).keeps _ _ _ heardInv ev)

/-! ## The end of the micro-step, generic over the cancelled occurrences' listeners, the process end and the offer -/

/-- The cancelled occurrences told, one by one (`Hooks.cancelled`: their end listeners). -/
def cancelling (hooks : Hooks) (ctx : Ctx) : List Occurrence → State → Except Failure (State × Unit)
  | [] => fun s => .ok (s, ())
  | o :: rest => andThen (lift (hooks.cancelled ctx o)) fun _ => cancelling hooks ctx rest

def cancelCells (hooks : Hooks) (ctx : Ctx) (K : Occurrence → State → Equal.Footprint) : List Occurrence → State → Equal.Footprint
  | [] => fun _ => ⟨fun _ => False, fun _ => False⟩
  | o :: rest => Equal.Footprint.then (K o) (lift (hooks.cancelled ctx o)) fun _ => cancelCells hooks ctx K rest

theorem cancelling_eq (hooks : Hooks) (ctx : Ctx) : ∀ (gone : List Occurrence) (s : State),
    cancelling hooks ctx gone s = (gone.foldlM (fun state occurrence => hooks.cancelled ctx occurrence state) s).map (·, ())
  | [], s => rfl
  | o :: rest, s => by
    simp only [cancelling, andThen, lift, List.foldlM_cons, bind, Except.bind]
    cases hooks.cancelled ctx o s with
    | error e => rfl
    | ok t => exact cancelling_eq hooks ctx rest t

theorem cancelling_clause {Inv : State → Prop} {hooks : Hooks} {ctx : Ctx} {K : Occurrence → State → Equal.Footprint}
    (cancelled : ∀ o, Clause Inv (lift (hooks.cancelled ctx o)) (K o)) :
    ∀ gone, Clause Inv (cancelling hooks ctx gone) (cancelCells hooks ctx K gone)
  | [] => ⟨const_local (), fun _ _ _ inv ran => by cases ran; exact inv⟩
  | o :: rest =>
    have tail := cancelling_clause cancelled rest
    ⟨(cancelled o).local_.bind (fun _ => tail.local_) (cancelled o).keeps, fun s t a inv ran => by
      simp only [cancelling, andThen] at ran
      cases first : lift (hooks.cancelled ctx o) s with
      | error e => rw [first] at ran; cases ran
      | ok r => rw [first] at ran; exact tail.keeps _ _ _ ((cancelled o).keeps _ _ _ inv first) ran⟩

/-- What `conclude` does once the cancelled occurrences were told and the process end ran. -/
def concludeRest (hooks : Hooks) (ctx : Ctx) (unit : UnitKey) (cause : Cause) (element : Option ElementId)
    (owner : ScopeOccurrenceId) (state : State) : Outcome := do
  let journalled := journalDraft unit cause element owner state
  let offered ← hooks.written ctx (state.writes.drop state.draft.offered) journalled
  let written := queueReleases ctx state.writes offered
  let groups ← written.batchSignals.mapM fun signal => groupKey? ctx written (signalWork hooks ctx signal)
  if !groupsFresh written groups then .error (.semanticFailure .invariant "group-key-collision") else
  if writeAheadOfEnd written (written.batchSignals.map (signalWork hooks ctx)) then .error (.semanticFailure .invariant "queued-write-ahead-of-end") else
  .ok { written.queueBatch unit (fun index => groups[index]?.join) with issuing := .ofRoot .seed, issueNext := 0 }

/-- The cancelled occurrences the draft holds. -/
def readCancelled (s : State) : Except Failure (State × List Occurrence) := .ok (s, s.draft.cancelled)

theorem readCancelled_local {Inv : State → Prop} : Local Inv readCancelled fun _ => ⟨(· = .running), fun _ => False⟩ := by
  refine Local.write (w := fun s => (s, s.draft.cancelled)) fun s s' _ _ agree => ?_
  have run := agree .running rfl
  simp only [Cell.Agree, runningOf, Prod.mk.injEq] at run
  obtain ⟨-, -, -, -, -, -, r7⟩ := run
  exact ⟨by simp only [r7], fun c => ⟨False.elim, fun _ => ⟨.refl c _, .refl c _⟩⟩⟩

/-- **`conclude` is its stages**: the cancelled occurrences told, the process end, then the rest. -/
theorem conclude_stages (hooks : Hooks) (ctx : Ctx) (unit : UnitKey) (cause : Cause) (element : Option ElementId)
    (owner : ScopeOccurrenceId) :
    lift (conclude hooks ctx unit cause element owner) =
      andThen readCancelled fun gone => andThen (cancelling hooks ctx gone) fun _ =>
        andThen (lift (processEnd hooks ctx)) fun _ => lift (concludeRest hooks ctx unit cause element owner) := by
  funext s
  simp only [andThen, readCancelled, cancelling_eq, lift]
  unfold conclude
  simp only [bind, Except.bind]
  cases s.draft.cancelled.foldlM (fun state occurrence => hooks.cancelled ctx occurrence state) s with
  | error e => rfl
  | ok t =>
    simp only [Except.map]
    cases processEnd hooks ctx t with
    | error e => rfl
    | ok t' => rfl

def restCells (hooks : Hooks) (ctx : Ctx) (unit : UnitKey) (cause : Cause) (element : Option ElementId)
    (owner : ScopeOccurrenceId) (W : List WriteEvent → State → Equal.Footprint) (R : List WriteEvent → State → Cell → Prop)
    (G : State → Cell → Prop) : State → Equal.Footprint :=
  Equal.Footprint.then (journalCells unit) (journal unit cause element owner) fun draft =>
    Equal.Footprint.then (W (draft.1.drop draft.2.1)) (lift (hooks.written ctx (draft.1.drop draft.2.1))) fun _ =>
      Equal.Footprint.then (fun s => ⟨fun c => R draft.1 s c ∨ c = .running, (· = .running)⟩) (fun s => .ok (releasing ctx draft.1 s, ())) fun _ =>
        Equal.Footprint.then (fun s => ⟨G s, fun _ => False⟩) (fun s => (grouping hooks ctx s).map (s, ·)) fun groups =>
          Equal.Footprint.then (fun s => ⟨GuardReads s, fun _ => False⟩) (fun s => (guarding hooks ctx s).map (s, ·)) fun _ =>
            fun s => ⟨ClosingWrites unit groups s, ClosingWrites unit groups s⟩

theorem releasing_local {Holds : State → Prop} {ctx : Ctx} {R : List WriteEvent → State → Cell → Prop}
    (ofReleases : ∀ writes s s', (∀ c, R writes s c → c.Agree s s') → releases ctx writes s' = releases ctx writes s) (writes : List WriteEvent) :
    Local Holds (fun s => .ok (releasing ctx writes s, ())) fun s => ⟨fun c => R writes s c ∨ c = .running, (· = .running)⟩ := by
  refine Local.write fun s s' _ _ agree => ?_
  have run := agree .running (.inr rfl)
  simp only [Cell.Agree, runningOf, Prod.mk.injEq] at run
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := run
  have fold : ∀ (found : List Occurrence) (s : State), found.foldl (fun state occurrence => state.signal (.release occurrence.id)) s =
      { s with batchSignals := s.batchSignals ++ found.map fun occurrence => .release occurrence.id } := by
    intro found
    induction found with
    | nil => intro s; simp
    | cons first rest ih => intro s; rw [List.foldl_cons, ih, signal_eq]; simp only [List.map_cons, List.append_assoc, List.singleton_append]
  simp only [releasing, queueReleases, fold, ofReleases writes s s' fun c reads => agree c (.inl reads)]
  refine ⟨trivial, fun c => ?_⟩
  by_cases own : c = .running
  · subst own; exact ⟨fun _ => by simp [Cell.Agree, runningOf, r1, r2, r3, r4, r5, r6, r7], fun h => absurd rfl h⟩
  · refine ⟨fun h => absurd h own, fun _ => ?_⟩
    cases c <;> first | exact absurd rfl own | exact ⟨rfl, rfl⟩

/-- **The rest of `conclude` is local where the offer is**, from states of `Inv`, which the journal keeps: the offer
need not be local from every state, only from those the micro-step reaches (the registered offer reads the items through
the element index, which `WellFormed`'s compactness ties to the items). -/
theorem concludeRest_local {Inv : State → Prop} {hooks : Hooks} {ctx : Ctx} {unit : UnitKey} {cause : Cause} {element : Option ElementId}
    {owner : ScopeOccurrenceId} {W : List WriteEvent → State → Equal.Footprint} {R : List WriteEvent → State → Cell → Prop}
    {G : State → Cell → Prop}
    (journalled : ∀ s, Inv s → Inv (journalDraft unit cause element owner s))
    (ofWritten : ∀ writes, Clause Inv (lift (hooks.written ctx writes)) (W writes))
    (ofReleases : ∀ writes s s', (∀ c, R writes s c → c.Agree s s') → releases ctx writes s' = releases ctx writes s)
    (ofGroups : ∀ s s', (∀ c, G s c → c.Agree s s') → grouping hooks ctx s' = grouping hooks ctx s) :
    Local Inv (lift (concludeRest hooks ctx unit cause element owner)) (restCells hooks ctx unit cause element owner W R G) := by
  have same : lift (concludeRest hooks ctx unit cause element owner) =
      andThen (journal unit cause element owner) fun draft => andThen (lift (hooks.written ctx (draft.1.drop draft.2.1))) fun _ =>
        andThen (fun s => .ok (releasing ctx draft.1 s, ())) fun _ =>
          andThen (fun s => (grouping hooks ctx s).map (s, ·)) fun groups =>
            andThen (fun s => (guarding hooks ctx s).map (s, ·)) fun _ => fun s => .ok (closing unit groups s, ()) := by
    funext s
    simp only [lift, concludeRest, andThen, journal, bind, Except.bind]
    cases hooks.written ctx (s.writes.drop s.draft.offered) (journalDraft unit cause element owner s) with
    | error e => rfl
    | ok offered =>
      simp only [Except.map, grouping, releasing]
      cases List.mapM (fun signal => groupKey? ctx (queueReleases ctx s.writes offered)
        (signalWork hooks ctx signal)) (queueReleases ctx s.writes offered).batchSignals with
      | error e => rfl
      | ok groups =>
        by_cases fresh : groupsFresh (queueReleases ctx s.writes offered) groups = true
        · simp only [fresh, Bool.not_true, Bool.false_eq_true, ite_false, guarding]
          by_cases ahead : writeAheadOfEnd (queueReleases ctx s.writes offered)
              ((queueReleases ctx s.writes offered).batchSignals.map (signalWork hooks ctx)) = true
          · simp only [ahead, ite_true]
          · simp only [ahead, Bool.false_eq_true, ite_false]; rfl
        · simp only [fresh, Bool.not_false, ite_true]
  rw [same]
  refine (journal_local unit cause element owner).bind (fun draft => (ofWritten _).local_.bind (fun _ => local_bind (releasing_local ofReleases _) fun _ =>
    local_bind (Local.read fun s s' _ _ agree => ofGroups s s' agree) fun groups =>
      local_bind (Local.read fun s s' _ _ agree => guarding_read hooks ctx s s' agree) fun _ => closing_local unit groups)
      (ofWritten _).keeps) fun s t a inv ran => by cases ran; exact journalled s inv

def concludeCells' (hooks : Hooks) (ctx : Ctx) (unit : UnitKey) (cause : Cause) (element : Option ElementId)
    (owner : ScopeOccurrenceId) (K : Occurrence → State → Equal.Footprint) (P : State → Equal.Footprint)
    (W : List WriteEvent → State → Equal.Footprint) (R : List WriteEvent → State → Cell → Prop) (G : State → Cell → Prop) :
    State → Equal.Footprint :=
  Equal.Footprint.then (fun _ => ⟨(· = .running), fun _ => False⟩) readCancelled fun gone =>
    Equal.Footprint.then (cancelCells hooks ctx K gone) (cancelling hooks ctx gone) fun _ =>
      Equal.Footprint.then P (lift (processEnd hooks ctx)) fun _ => restCells hooks ctx unit cause element owner W R G

/-- **`conclude` is local where the hooks it runs are**, whatever the cancelled occurrences' end listeners, the process
end listeners and the offer of the micro-step's writes do: no `Unoffered`, no `Unlistened`. -/
theorem conclude_local' {Inv : State → Prop} {hooks : Hooks} {ctx : Ctx} {unit : UnitKey} {cause : Cause} {element : Option ElementId}
    {owner : ScopeOccurrenceId} {K : Occurrence → State → Equal.Footprint} {P : State → Equal.Footprint}
    {W : List WriteEvent → State → Equal.Footprint} {R : List WriteEvent → State → Cell → Prop} {G : State → Cell → Prop}
    (cancelled : ∀ o, Clause Inv (lift (hooks.cancelled ctx o)) (K o))
    (ended : Clause Inv (lift (processEnd hooks ctx)) P)
    (journalled : ∀ s, Inv s → Inv (journalDraft unit cause element owner s))
    (ofWritten : ∀ writes, Clause Inv (lift (hooks.written ctx writes)) (W writes))
    (ofReleases : ∀ writes s s', (∀ c, R writes s c → c.Agree s s') → releases ctx writes s' = releases ctx writes s)
    (ofGroups : ∀ s s', (∀ c, G s c → c.Agree s s') → grouping hooks ctx s' = grouping hooks ctx s) :
    Local Inv (lift (conclude hooks ctx unit cause element owner)) (concludeCells' hooks ctx unit cause element owner K P W R G) := by
  rw [conclude_stages]
  exact readCancelled_local.bind (fun gone => (cancelling_clause cancelled gone).local_.bind
    (fun _ => ended.local_.bind (fun _ => concludeRest_local journalled ofWritten ofReleases ofGroups) ended.keeps)
    (cancelling_clause cancelled gone).keeps) fun s t a inv ran => by cases ran; exact inv

/-! ## The arrival unit -/

/-- What an arrival that goes on does at the flow's target: stand its `asyncBefore` job, or begin it. -/
def arriveTarget (hooks : Hooks) (ctx : Ctx) (flow : FlowId) (scope : ScopeOccurrenceId) (element : ElementId) (state : State) :
    Outcome :=
  if (ctx.program.element? element).any (·.jobBefore) then do
    requireScope state scope
    hooks.standBefore ctx element (some flow) scope state
  else begin hooks ctx { element, scope, incoming := some flow } state

/-- **The arrival is the take, then the target**, for any take listeners and offer. -/
theorem arrive_stages (hooks : Hooks) (ctx : Ctx) {flow : FlowId} {element : ElementId} (target : ctx.program.target? flow = some element)
    (scope : ScopeOccurrenceId) (source : Option FlowSource) :
    lift (arrive hooks ctx flow scope source) =
      andThen (takeFlow hooks ctx flow scope source) fun goes => if goes then lift (arriveTarget hooks ctx flow scope element) else
        fun s => .ok (s, ()) := by
  funext s
  simp only [lift, arrive, target, andThen, bind, Except.bind]
  cases takeFlow hooks ctx flow scope source s with
  | error e => rfl
  | ok r =>
    obtain ⟨t, goes⟩ := r
    cases goes <;> rfl

/-- The token taken off its queue. -/
def taking (unit : UnitKey) (s : State) : Except Failure (State × Unit) := .ok (s.takeToken unit, ())

theorem taking_local {Inv : State → Prop} (unit : UnitKey) :
    Local Inv (taking unit) fun _ => ⟨fun c => c = .token unit ∨ c = .idled unit, fun c => c = .token unit ∨ c = .idled unit⟩ := by
  refine Local.write (w := fun s => (s.takeToken unit, ())) fun s s' _ _ agree => ?_
  have token := agree _ (.inl rfl)
  have report := agree _ (.inr rfl)
  simp only [Cell.Agree] at token report
  refine ⟨rfl, fun c => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rcases h with rfl | rfl
    · simp [Cell.Agree, takeToken_eq]
    · simp only [Cell.Agree, takeToken_eq, token]; exact idleReport_congr _ report
  · cases c
    case token key =>
      have : unit ≠ key := fun same => h (.inl (same ▸ rfl))
      exact ⟨by simp [Cell.Agree, takeToken_eq, Std.ExtTreeMap.getElem?_erase, this],
        by simp [Cell.Agree, takeToken_eq, Std.ExtTreeMap.getElem?_erase, this]⟩
    case idled key =>
      have : unit ≠ key := fun same => h (.inr (same ▸ rfl))
      exact ⟨by simp only [Cell.Agree, takeToken_eq]; exact (idleReport_other _ _ this).symm ▸ rfl,
        by simp only [Cell.Agree, takeToken_eq]; exact (idleReport_other _ _ this).symm ▸ rfl⟩
    all_goals exact ⟨by simp [Cell.Agree, runningOf, takeToken_eq], by simp [Cell.Agree, runningOf, takeToken_eq]⟩

/-- The reach reports emptied. -/
def unreporting (s : State) : Except Failure (State × Unit) := .ok ({ s with reporting := [] }, ())

theorem unreporting_local {Inv : State → Prop} : Local Inv unreporting fun _ => ⟨fun _ => False, fun _ => False⟩ :=
  Local.write (w := fun s => ({ s with reporting := [] }, ())) fun _ _ _ _ _ =>
    ⟨rfl, fun c => ⟨False.elim, fun _ => ⟨by cases c <;> rfl, by cases c <;> rfl⟩⟩⟩

/-- **A micro-step is local where its stages are, from the states of `Inv` they keep**: `EqualUnit.microStep_local` with
each stage local from `Inv` alone, as the registered offer is. -/
theorem microStep_local' {Inv : State → Prop} {hooks : Hooks} {ctx : Ctx} (unmarked : Unmarked ctx.program) {unit : UnitKey}
    {cause : Cause} {element : Option ElementId} {owner : ScopeOccurrenceId} {body : State → Outcome} {B C : State → Equal.Footprint}
    {A : Nat → State → Equal.Footprint} (opened : ∀ s, Inv s → Inv { s with issuing := unit, issueNext := 0 })
    (ofBody : Clause Inv (lift body) B) (ofAbsorb : ∀ before, Clause Inv (lift (absorb hooks ctx before)) (A before))
    (ofConclude : Local Inv (lift (conclude hooks ctx unit cause element owner)) C) :
    Local Inv (lift (microStep hooks ctx unit cause element owner body)) (unitCells hooks ctx unit body B A C) := by
  have same : lift (microStep hooks ctx unit cause element owner body) = fun s =>
      (andThen (opening unit) (fun before => andThen (lift body) fun _ => andThen (lift (absorb hooks ctx before)) fun _ =>
        lift (conclude hooks ctx unit cause element owner)) s).mapError
          (locate (element <|> unit.parent?.bind fun (parent, _) => s.transitions[parent]?.bind (·.element))) := by
    funext s
    simp only [lift, microStep, andThen, opening, Laws.Step.deferred_unmarked unmarked, bind, Except.bind]
    split
    · rfl
    · dsimp only
      cases body { s with issuing := unit, issueNext := 0 } with
      | error e => rfl
      | ok next =>
        simp only [Except.map]
        cases absorb hooks ctx s.batchSignals.length next with
        | error e => rfl
        | ok absorbed =>
          dsimp only
          cases conclude hooks ctx unit cause element owner absorbed <;> rfl
  rw [same]
  refine Local.mapErr _ ((opening_local unit).bind (fun before => ofBody.local_.bind (fun _ => (ofAbsorb before).local_.bind
    (fun _ => ofConclude) (ofAbsorb before).keeps) ofBody.keeps) fun s t a inv ran => ?_)
  unfold opening at ran
  split at ran
  · cases ran
  · cases ran; exact opened s inv

/-- **The arrival unit is its stages**: the token taken, the micro-step of the take and the target, the reports emptied. -/
theorem tokenUnit_flow (hooks : Hooks) (ctx : Ctx) (unit : UnitKey) (flow : FlowId) (scope : ScopeOccurrenceId)
    (source : Option FlowSource) :
    lift (tokenUnit hooks ctx unit (.flow flow scope source)) =
      andThen (taking unit) fun _ => andThen
        (lift (microStep hooks ctx unit (.arrive flow) (ctx.program.target? flow) scope (arrive hooks ctx flow scope source)))
        fun _ => unreporting := by
  funext s
  simp only [lift, tokenUnit, moveToken, andThen, taking, unreporting]
  cases microStep hooks ctx unit (.arrive flow) (ctx.program.target? flow) scope (arrive hooks ctx flow scope source) (s.takeToken unit) <;> rfl

/-- The arrival unit's cells, off its stages'. -/
def arrivalCells (hooks : Hooks) (ctx : Ctx) (unit : UnitKey) (flow : FlowId) (scope : ScopeOccurrenceId)
    (source : Option FlowSource) (element : ElementId) (T : State → Equal.Footprint) (E : List WriteEvent → State → Equal.Footprint)
    (B : State → Equal.Footprint) (A : Nat → State → Equal.Footprint) (C : State → Equal.Footprint) : State → Equal.Footprint :=
  Equal.Footprint.then (fun _ => ⟨fun c => c = .token unit ∨ c = .idled unit, fun c => c = .token unit ∨ c = .idled unit⟩) (taking unit)
    fun _ => Equal.Footprint.then (unitCells hooks ctx unit (arrive hooks ctx flow scope source)
      (Equal.Footprint.then (takeCells hooks ctx flow scope source T E) (takeFlow hooks ctx flow scope source) fun goes =>
        if goes then B else fun _ => ⟨fun _ => False, fun _ => False⟩) A C)
      (lift (microStep hooks ctx unit (.arrive flow) (ctx.program.target? flow) scope (arrive hooks ctx flow scope source)))
      fun _ _ => ⟨fun _ => False, fun _ => False⟩

/-- **The arrival unit of a flow token is local, generically over its take listeners and every offer it runs**: from any
state of `Inv`, at the cells its stages name, where the take listeners (`Hooks.take`), the offer of their writes
(`Hooks.evaluateTaken`), the target's begin or job (whatever its own listeners and offers do), the absorbed completion
and the micro-step's end are. No premise restricts the program to silent listeners or to no Conditional. -/
theorem arrivalUnit_local {Inv : State → Prop} {hooks : Hooks} {ctx : Ctx} (unmarked : Unmarked ctx.program) {unit : UnitKey}
    {flow : FlowId} {scope : ScopeOccurrenceId} {source : Option FlowSource} {element : ElementId}
    (target : ctx.program.target? flow = some element)
    {T : State → Equal.Footprint} {E : List WriteEvent → State → Equal.Footprint} {B : State → Equal.Footprint}
    {A : Nat → State → Equal.Footprint} {C : State → Equal.Footprint}
    (taken : ∀ s, Inv s → Inv (s.takeToken unit)) (opened : ∀ s, Inv s → Inv { s with issuing := unit, issueNext := 0 })
    (marked : ∀ s n, Inv s → Inv { s with draft := { s.draft with offered := n } })
    (take : Clause Inv (hooks.take ctx flow scope source) T)
    (evaluated : ∀ writes, Clause Inv (hooks.evaluateTaken ctx scope writes) (E writes))
    (ofTarget : Clause Inv (lift (arriveTarget hooks ctx flow scope element)) B)
    (ofAbsorb : ∀ before, Clause Inv (lift (absorb hooks ctx before)) (A before))
    (ofConclude : Local Inv (lift (conclude hooks ctx unit (.arrive flow) (ctx.program.target? flow) scope)) C) :
    Local Inv (lift (tokenUnit hooks ctx unit (.flow flow scope source)))
      (arrivalCells hooks ctx unit flow scope source element T E B A C) := by
  have body : Clause Inv (lift (arrive hooks ctx flow scope source))
      (Equal.Footprint.then (takeCells hooks ctx flow scope source T E) (takeFlow hooks ctx flow scope source) fun goes =>
        if goes then B else fun _ => ⟨fun _ => False, fun _ => False⟩) := by
    rw [arrive_stages hooks ctx target]
    have keepsTake := takeFlow_keeps take evaluated marked
    refine ⟨(takeFlow_local take evaluated).bind (fun goes => ?_) keepsTake, fun s t a inv ran => ?_⟩
    · cases goes
      · exact const_local ()
      · exact ofTarget.local_
    · simp only [andThen] at ran
      cases took : takeFlow hooks ctx flow scope source s with
      | error e => rw [took] at ran; cases ran
      | ok r =>
        obtain ⟨heard, goes⟩ := r
        rw [took] at ran
        have heardInv := keepsTake _ _ _ inv took
        cases goes
        · cases ran; exact heardInv
        · exact ofTarget.keeps _ _ _ heardInv ran
  rw [tokenUnit_flow]
  exact (taking_local unit).bind (fun _ => (microStep_local' unmarked opened body ofAbsorb ofConclude).bind (fun _ => unreporting_local)
    fun _ _ _ _ _ => trivial) fun s t _ inv ran => by cases ran; exact taken s inv

end K5bQ3.Arrival
