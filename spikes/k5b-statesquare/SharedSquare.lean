module

public import Kernel.Proofs.Concurrency.EqualThrow
public import Kernel.Laws.Compensation
public import Kernel.Laws.Registry
import all Kernel.State
import all Kernel.State.Summarized
import all Kernel.State.Slots
import all Kernel.Hooks
import all Kernel.Step
import all Kernel.Step.Finish
import all Kernel.Step.Stale
import all Kernel.Feature.Compensation

/-! # Spike (K5b StateSquare calibration): the frame law with one shared compensation run

`Proofs.Concurrency.Equal.units_commute_beside` closes a square of two units whose footprints lie apart. Gate 3's B8
pair is not apart: both units write the one compensation run `K` they advance (the cells `.run K`, `.touchedRun K` and
the holder index cells `.holder _ K`). `LocalShared` is `LocalAt` with those cells taken out of the agreement and
replaced by what the unit does to the run's record: a transformer `φ`, defined where the record satisfies `Q`, and the
touched mark set. `units_commute_shared` is `units_commute_beside` for two such units whose transformers commute on the
record found and keep each other's `Q`; the holder cells come back from `WellFormed`'s `HoldersIndexed`, so neither unit
states them. No premise names a feature. -/

@[expose] public section

namespace K5bStateSquare.Shared

open Kernel Kernel.Proofs.Concurrency.Equal

/-- The cells the run `K`'s two writers share: its record, its touched mark and its holder index entries. -/
def Shared (K : RunKey) (c : Cell) : Prop := c = .run K ∨ c = .touchedRun K ∨ ∃ context, c = .holder context K

/-- The run `K`'s record in `s`. -/
abbrev runOf (K : RunKey) (s : State) : Option RunRecord := s.slots.compensation.runMap[K]?

/-- **A step local but for one shared run**: from any state `s'` that holds, agrees with `s` on every cell it reads but
the run `K`'s shared ones, and holds `K` with a record satisfying `Q`, it runs as it ran from `s`, agrees on every
unshared cell it writes, leaves the unshared rest alone, maps `K`'s record by `φ` and marks `K` touched. -/
def LocalShared {α : Type} (K : RunKey) (Holds : State → Prop) (step : State → Except Failure (State × α)) (F : Kernel.Proofs.Concurrency.Equal.Footprint)
    (Q : RunRecord → Prop) (φ : RunRecord → RunRecord) (s : State) : Prop :=
  ∀ s', Holds s' → (∀ c, F.reads c → ¬ Shared K c → c.Agree s s') → (∃ r, runOf K s' = some r ∧ Q r) →
    ∀ t a, step s = .ok (t, a) → ∃ t', step s' = .ok (t', a) ∧
      (∀ c, ¬ Shared K c → (F.writes c → (c.Scan → c.Agree s s') → c.Agree t t') ∧ (¬ F.writes c → c.Agree s t ∧ c.Agree s' t')) ∧
      runOf K t' = (runOf K s').map φ ∧ t'.slots.compensation.touchedRuns[K]? = some ()

/-- In a well-formed state the holder index of `K` is `K`'s record's running contexts. -/
theorem holder_of_run {program program' : Program} {x y : State} (formedX : Laws.State.WellFormed program x)
    (formedY : Laws.State.WellFormed program' y) {K : RunKey} (same : runOf K x = runOf K y) (context : ScopeOccurrenceId) :
    (Cell.holder context K).Agree x y := by
  simp only [Cell.Agree]
  have a := formedX.holders context K
  have b := formedY.holders context K
  rw [runOf] at same
  rw [same] at a
  have iff : K ∈ x.slots.compensation.holders.getD context ∅ ↔ K ∈ y.slots.compensation.holders.getD context ∅ :=
    a.trans b.symm
  rw [Bool.eq_iff_iff, Std.ExtTreeMap.contains_iff_mem, Std.ExtTreeMap.contains_iff_mem]
  exact iff.symm

/-- **The frame law with one shared run**: two units local but for the run `K`, apart on every other cell, whose
transformers commute on the record found and keep each other's premise, run in either order to one state. -/
theorem units_commute_shared {α β : Type} {program : Program} {HoldsF HoldsG : State → Prop} {K : RunKey}
    {f : State → Except Failure (State × α)} {g : State → Except Failure (State × β)} {F G : Kernel.Proofs.Concurrency.Equal.Footprint} {s : State}
    {QF QG : RunRecord → Prop} {φF φG : RunRecord → RunRecord}
    (localF : LocalShared K HoldsF f F QF φF s) (localG : LocalShared K HoldsG g G QG φG s)
    {t u : State} {a : α} {b : β} (holdsF : HoldsF s) (holdsG : HoldsG s) (atT : HoldsG t) (atU : HoldsF u)
    (rest : Kernel.Proofs.Concurrency.Equal.Rested program s) (restT : Kernel.Proofs.Concurrency.Equal.Rested program t) (restU : Kernel.Proofs.Concurrency.Equal.Rested program u)
    (endsG : ∀ x b, g t = .ok (x, b) → Kernel.Proofs.Concurrency.Equal.Rested program x) (endsF : ∀ x a, f u = .ok (x, a) → Kernel.Proofs.Concurrency.Equal.Rested program x)
    (ranF : f s = .ok (t, a)) (ranG : g s = .ok (u, b))
    (apart : ∀ c, F.writes c → c ≠ .running → ¬ Shared K c → ¬ G.reads c ∧ (¬ c.Scan → ¬ G.writes c))
    (apart' : ∀ c, G.writes c → c ≠ .running → ¬ Shared K c → ¬ F.reads c)
    {r : RunRecord} (found : runOf K s = some r) (qF : QF r) (qG : QG r) (qF' : QF (φG r)) (qG' : QG (φF r))
    (comm : φG (φF r) = φF (φG r)) :
    ∃ x, g t = .ok (x, b) ∧ f u = .ok (x, a) := by
  have still : ∀ {s t : State}, Kernel.Proofs.Concurrency.Equal.Rested program s → Kernel.Proofs.Concurrency.Equal.Rested program t → Cell.running.Agree s t :=
    fun a b => b.running.trans a.running.symm
  obtain ⟨_, ranF', keptF, runT, _⟩ := localF s holdsF (fun c _ _ => .refl c s) ⟨r, found, qF⟩ t a ranF
  rw [ranF] at ranF'
  cases ranF'
  obtain ⟨_, ranG', keptG, runU, _⟩ := localG s holdsG (fun c _ _ => .refl c s) ⟨r, found, qG⟩ u b ranG
  rw [ranG] at ranG'
  cases ranG'
  rw [found, Option.map_some] at runT runU
  obtain ⟨x, runs, atX, runX, touchedX⟩ := localG t atT (fun c reads shared => by
    by_cases own : c = .running
    · subst own; exact still rest restT
    · exact ((keptF c shared).2 fun writes => (apart c writes own shared).1 reads).1) ⟨_, runT, qG'⟩ u b ranG
  obtain ⟨y, runs', atY, runY, touchedY⟩ := localF u atU (fun c reads shared => by
    by_cases own : c = .running
    · subst own; exact still rest restU
    · exact ((keptG c shared).2 fun writes => apart' c writes own shared reads).1) ⟨_, runU, qF'⟩ t a ranF
  have restX := endsG x b runs
  have restY := endsF y a runs'
  have runsAgree : runOf K x = runOf K y := by
    rw [runX, runY, runT, runU, Option.map_some, Option.map_some, comm]
  have agree : ∀ c : Cell, c.Agree x y := Cell.Agree.keyed fun c keyed => by
    by_cases own : c = .running
    · subst own; exact still restX restY
    by_cases shared : Shared K c
    · rcases shared with same | same | ⟨context, same⟩ <;> subst same
      · exact runsAgree.symm
      · simp only [Cell.Agree]; rw [touchedX, touchedY]
      · exact (holder_of_run restX.formed restY.formed runsAgree context)
    by_cases byF : F.writes c
    · have notG := (apart c byF own shared).2 keyed
      exact ((atX c shared).2 notG).2.symm.trans ((atY c shared).1 byF fun scan => absurd scan keyed)
    · by_cases byG : G.writes c
      · exact ((atX c shared).1 byG fun scan => absurd scan keyed).symm.trans ((atY c shared).2 byF).2
      · exact ((atX c shared).2 byG).2.symm.trans (((atY c shared).2 byF).1.symm.trans
          (((atX c shared).2 byG).1.trans ((atY c shared).2 byF).2))
  have same : y = x := Cell.ext agree
    (gathered_of restX.formed restY.formed restX.compact restY.compact agree restX.quiet restY.quiet)
  exact ⟨x, runs, same ▸ runs'⟩

end K5bStateSquare.Shared

/-! ## The readiness unit that begins a join's handler, as its stages

Gate 3's `y`: the signal unit of `Signal.compensationReady scope trigger ordinal` at an ordinal one of the run's joins
holds, where the join's handler is an Activity that stands no job. The whole unit on the registered hooks equals its
closed form `readyRun`: the unit's opening, `enterScope` of the context, `retain` of the record's children there, the
handler's begin queued, the snapshot's journal facts, the run stored with the join moved to running, and `conclude`
as `batchEnded`. Its `LocalShared` follows below. -/

namespace K5bStateSquare.ReadyUnit

open Kernel Kernel.Step Kernel.Laws.State Kernel.Proofs.Concurrency.Equal

/-- The join's handler begin `beginHandler` queues in the context `context`. -/
def handlerBegin (ctx : Ctx) (handler : ElementId) (scope context : ScopeOccurrenceId) (s : State) : Signal :=
  .begin { element := handler, scope := context, continuation := .compensation (s.publishedIn ctx.program scope) }

/-- The unit's body, as stages, from the opened state `e`. -/
def readyBody (ctx : Ctx) (scope : ScopeOccurrenceId) (owner : CompensationRun) (c : Issue) (record : Compensable)
    (handler : ElementId) (e : State) : State :=
  let (e1, context) := e.enterScope handler scope record.snapshot.toList none
  let e2 := e1.retain [] (Feature.Compensation.begunChildren record context)
  let e3 := e2.signal (handlerBegin ctx handler scope context e2)
  let e4 := e3.recordSnapshot record.occurrence record.snapshot
  e4.storeRun { owner with
    pending := owner.pending.erase c, running := owner.running.insert context record, readied := owner.readied.erase c }

/-- The whole unit. -/
def readyRun (ctx : Ctx) (u : UnitKey) (sig : Signal) (scope : ScopeOccurrenceId) (owner : CompensationRun) (c : Issue)
    (record : Compensable) (handler : ElementId) (s : State) : State :=
  { batchEnded u (.signal (signalName sig)) none State.root
      (readyBody ctx scope owner c record handler
        { s with queuedSignals := s.queuedSignals.erase u, issuing := u, issueNext := 0 }) with reporting := [] }

/-- What the run lookup, the join and its handler are at the unit's start: the join `c` at `ordinal` is pending,
readied and unblocked, and its handler an Activity that stands no job. -/
structure Joined (ctx : Ctx) (scope : ScopeOccurrenceId) (trigger : OccurrenceName) (ordinal : Nat) (s : State)
    (owner : CompensationRun) (c : Issue) (record : Compensable) (handler : ElementId) : Prop where
  found : (s.slots.compensation.runMap[({ scope, trigger } : RunKey)]?).map (·.toRun { scope, trigger }) = some owner
  joined : owner.joins.foldl (fun found completion at_ => if at_ == ordinal then some completion else found) none = some c
  pending : owner.pending[c]? = some record
  readied : owner.readied.contains c = true
  unblocked : (owner.pending.values ++ owner.running.values).any (Feature.Compensation.precedes ctx record ·) = false
  handled : record.handler = some handler
  activity : ∃ element, ctx.program.element? handler = some element ∧ (element.activity?.isSome ∨ element.scope?.isSome)
  unstood : ctx.program.standsHandler handler = false

theorem readyBody_ok {ctx : Ctx} {scope : ScopeOccurrenceId} {trigger : OccurrenceName} {ordinal : Nat} {e : State}
    {owner : CompensationRun} {c : Issue} {record : Compensable} {handler : ElementId}
    (joined : Joined ctx scope trigger ordinal e owner c record handler) :
    Feature.Compensation.ready ctx scope trigger ordinal e = .ok (readyBody ctx scope owner c record handler e) := by
  obtain ⟨found, at_, pending, readied, unblocked, handled, ⟨element, elem, activity⟩, unstood⟩ := joined
  have bound : ∃ n, Feature.Compensation.runBound ctx scope = n + 1 := ⟨_, rfl⟩
  obtain ⟨n, bound⟩ := bound
  unfold Feature.Compensation.ready
  rw [found]
  simp only [at_, pending, readied, unblocked, Bool.not_true, Bool.false_eq_true, ite_false, bound]
  unfold Feature.Compensation.beginHandler
  have notNone : ¬(element.activity?.isNone = true ∧ element.scope?.isNone = true) := by
    rintro ⟨h1, h2⟩
    rcases activity with a | a
    · rw [Option.isNone_iff_eq_none] at h1; rw [h1] at a; cases a
    · rw [Option.isNone_iff_eq_none] at h2; rw [h2] at a; cases a
  simp only [handled, elem, bind, Except.bind]
  rw [if_neg (by simpa [Bool.and_eq_true] using notNone)]
  simp only [Feature.Compensation.handlerPriority, unstood, Bool.false_eq_true, ite_false]
  rfl

/-- What `readyBody` keeps of the running parts: it appends the handler's begin to the batch and leaves the writes and
the cancellations alone. -/
theorem readyBody_parts (ctx : Ctx) (scope : ScopeOccurrenceId) (owner : CompensationRun) (c : Issue) (record : Compensable)
    (handler : ElementId) (e : State) :
    ∃ sig, (readyBody ctx scope owner c record handler e).batchSignals = e.batchSignals ++ [sig] ∧
      (∃ request, sig = .begin request) ∧
      (readyBody ctx scope owner c record handler e).writes = e.writes ∧
      (readyBody ctx scope owner c record handler e).draft.cancelled = e.draft.cancelled := by
  let entered := e.enterScope handler scope record.snapshot.toList none
  let kept := entered.1.retain [] (Feature.Compensation.begunChildren record entered.2)
  refine ⟨handlerBegin ctx handler scope entered.2 kept, ?_, ⟨_, rfl⟩, ?_, ?_⟩ <;>
    simp [readyBody, kept, entered, storeRun_eq, recordWrites_eq, signal_eq, retain_eq, enterScope_eq]

/-- **The readiness unit that begins a join's handler is its stages**, on the registered hooks, from a state at rest. -/
theorem unitRun_ready {ctx : Ctx} {s : State} (at_ : Rested ctx.program s) (unmarked : Unmarked ctx.program)
    (unoffered : Unoffered Registry.hooks ctx) (silent : Unlistened ctx) {u : UnitKey} (unseeded : u ≠ .ofRoot .seed)
    (fresh : s.transitions.contains u = false) {scope : ScopeOccurrenceId} {trigger : OccurrenceName} {ordinal : Nat}
    {owner : CompensationRun} {c : Issue} {record : Compensable} {handler : ElementId} (stands : s.stands scope = true)
    (joined : Joined ctx scope trigger ordinal s owner c record handler) (batch : UnitKey) :
    unitRun Registry.hooks ctx (.signal u (.compensationReady scope trigger ordinal) batch) s =
      .ok (readyRun ctx u (.compensationReady scope trigger ordinal) scope owner c record handler s) := by
  have run := at_.running
  simp only [runningOf, Prod.mk.injEq] at run
  obtain ⟨_, _, _, signals, _, unwritten, draft⟩ := run
  generalize entered : ({ s with queuedSignals := s.queuedSignals.erase u, issuing := u, issueNext := 0 } : State) = e
  have joined' : Joined ctx scope trigger ordinal e owner c record handler := by
    subst entered
    exact ⟨joined.found, joined.joined, joined.pending, joined.readied, joined.unblocked, joined.handled, joined.activity,
      joined.unstood⟩
  have stands' : e.stands scope = true := by subst entered; exact stands
  have body : dispatchSignal Registry.hooks ctx (.compensationReady scope trigger ordinal) e =
      .ok (readyBody ctx scope owner c record handler e) := by
    unfold dispatchSignal
    rw [Laws.Step.perform_run (by simp [stale, signalWork]) (by simp [gone, signalWork, stands'])]
    simp only [signalWork, Laws.Registry.hooks_compensationReady, readyBody_ok joined', Except.mapError]
  obtain ⟨sig, batched, ⟨request, begins⟩, writes, cancelled⟩ := readyBody_parts ctx scope owner c record handler e
  have eSignals : e.batchSignals = [] := by subst entered; exact signals
  have eWrites : e.writes = [] := by subst entered; exact unwritten
  have eDraft : e.draft = {} := by subst entered; exact draft
  have absorbed : absorb Registry.hooks ctx 0 (readyBody ctx scope owner c record handler e) =
      .ok (readyBody ctx scope owner c record handler e) := by
    unfold absorb
    rw [batched, eSignals, begins]
    simp [signalWork]
  have empty : s.batchSignals.length = 0 := by simp [signals]
  have seed : (u == UnitKey.ofRoot .seed) = false := by simpa using unseeded
  have concluded := conclude_batched (unit := u) (cause := .signal (signalName (.compensationReady scope trigger ordinal)))
    (element := none) (owner := State.root) unoffered silent (s := readyBody ctx scope owner c record handler e)
    (by rw [writes, eWrites]) (by rw [cancelled, eDraft])
    (by
      rw [batched, eSignals, begins]
      intro signal inside
      simp only [List.nil_append, List.mem_singleton] at inside
      subst inside
      cases h : ctx.program.options.branchSchedule <;>
        simp [h, groupKey?, finishKey?, finishOf?, readyKey?, signalWork, bind, Except.bind])
    (writeAheadOfEnd_unchanging (by
      rw [batched, eSignals, begins]
      intro work inside
      simp only [List.nil_append, List.map_cons, List.map_nil, List.mem_singleton] at inside
      subst inside
      rfl))
  unfold unitRun runEnabled microStep readyRun
  simp only [fresh, seed, Bool.or_self, Bool.false_eq_true, ite_false, bind, Except.bind, pure, Except.pure,
    Laws.Step.deferred_unmarked unmarked, empty]
  rw [entered, body]
  dsimp only
  rw [absorbed]
  dsimp only
  rw [concluded]
  rfl

/-! ### The unit as a store after a store-free run -/

/-- The run store alone, without its reach report, which the unit's end empties. -/
def storeOnly (run : CompensationRun) (s : State) : State :=
  { s with slots := { s.slots with compensation := s.slots.compensation.putRun run } }

/-- The unit's opening. -/
def opened (u : UnitKey) (s : State) : State := { s with queuedSignals := s.queuedSignals.erase u, issuing := u, issueNext := 0 }

/-- `readyBody` without its store. -/
def plainBody (ctx : Ctx) (scope : ScopeOccurrenceId) (record : Compensable) (handler : ElementId) (e : State) : State :=
  let (e1, context) := e.enterScope handler scope record.snapshot.toList none
  let e2 := e1.retain [] (Feature.Compensation.begunChildren record context)
  let e3 := e2.signal (handlerBegin ctx handler scope context e2)
  e3.recordSnapshot record.occurrence record.snapshot

/-- `readyRun` without its store. -/
def plainRun (ctx : Ctx) (u : UnitKey) (sig : Signal) (scope : ScopeOccurrenceId) (record : Compensable) (handler : ElementId)
    (s : State) : State :=
  { batchEnded u (.signal (signalName sig)) none State.root (plainBody ctx scope record handler (opened u s)) with reporting := [] }

/-- The context the unit enters: the first issue of its own key. -/
abbrev contextOf (u : UnitKey) (handler : ElementId) (scope : ScopeOccurrenceId) : ScopeOccurrenceId :=
  scope.child handler (.fresh u 0)

/-- The run the unit stores. -/
def readied (owner : CompensationRun) (c : Issue) (context : ScopeOccurrenceId) (record : Compensable) : CompensationRun :=
  { owner with pending := owner.pending.erase c, running := owner.running.insert context record, readied := owner.readied.erase c }

/-- **The unit is its store-free run, then the store**: nothing after the store reads or writes the registry, and the
unit's end empties the store's reach report. -/
theorem readyRun_split (ctx : Ctx) (u : UnitKey) (sig : Signal) (scope : ScopeOccurrenceId) (owner : CompensationRun) (c : Issue)
    (record : Compensable) (handler : ElementId) (s : State) :
    readyRun ctx u sig scope owner c record handler s =
      storeOnly (readied owner c (contextOf u handler scope) record) (plainRun ctx u sig scope record handler s) := by
  simp only [readyRun, plainRun, storeOnly, readyBody, plainBody, opened, batchEnded, storeRun_eq, enterScope_eq, retain_eq,
    signal_eq, recordWrites_eq, Laws.Step.journalDraft_eq, readied, contextOf]
  rfl

/-! ### The store touches only the run it stores -/

open K5bStateSquare.Shared in
theorem storeOnly_unshared (run : CompensationRun) (x : State) (c : Cell) (unshared : ¬ Shared run.key c) :
    c.Agree x (storeOnly run x) := by
  cases c with
  | run k =>
    have apart : compare run.key k ≠ .eq := fun h => unshared (.inl (by rw [Std.LawfulEqCmp.eq_of_compare h]))
    simp only [Cell.Agree, storeOnly, putRun_def, RunMap.put, Std.ExtTreeMap.getElem?_insert, apart, ite_false]
  | touchedRun k =>
    have apart : compare run.key k ≠ .eq := fun h => unshared (.inr (.inl (by rw [Std.LawfulEqCmp.eq_of_compare h])))
    simp only [Cell.Agree, storeOnly, putRun_def, Std.ExtTreeMap.getElem?_insert, apart, ite_false]
  | holder context k =>
    have apart : k ≠ run.key := fun h => unshared (.inr (.inr ⟨context, by rw [h]⟩))
    simp only [Cell.Agree, storeOnly, putRun_def]
    rw [Bool.eq_iff_iff, Std.ExtTreeMap.contains_iff_mem, Std.ExtTreeMap.contains_iff_mem, mem_holdersMark, mem_holdersUnmark]
    simp [apart]
  | _ => rfl

theorem storeOnly_run (run : CompensationRun) (x : State) :
    (storeOnly run x).slots.compensation.runMap[run.key]? = some run.toRecord ∧
      (storeOnly run x).slots.compensation.touchedRuns[run.key]? = some () := by
  simp [storeOnly, putRun_def, RunMap.put]

/-! ### The store-free run is local -/

theorem retain_nil (s : State) : s.retain [] [] = s := by
  simp only [retain_eq, without_nil]; rfl

/-- The handler's begin queued and the snapshot's journal facts. -/
def signalled (ctx : Ctx) (handler : ElementId) (scope : ScopeOccurrenceId) (u : UnitKey) (record : Compensable) (s : State) :
    State :=
  (s.signal (handlerBegin ctx handler scope (contextOf u handler scope) s)).recordSnapshot record.occurrence record.snapshot

/-- The store-free run as stages. -/
def plainSteps (ctx : Ctx) (u : UnitKey) (sig : Signal) (scope : ScopeOccurrenceId) (record : Compensable) (handler : ElementId) :
    State → Except Failure (State × Unit) :=
  andThen (andThen (andThen (andThen (fun s => .ok (opened u s, ()))
    fun _ s => .ok (s.enterScope handler scope record.snapshot.toList none))
    fun _ s => .ok (signalled ctx handler scope u record s, ()))
    fun _ s => .ok (batchEnded u (.signal (signalName sig)) none State.root s, ()))
    fun _ s => .ok ({ s with reporting := [] }, ())

theorem plainRun_steps {ctx : Ctx} {u : UnitKey} {sig : Signal} {scope : ScopeOccurrenceId} {record : Compensable}
    {handler : ElementId} (childless : Feature.Compensation.begunChildren record (contextOf u handler scope) = []) (s : State) :
    plainSteps ctx u sig scope record handler s = .ok (plainRun ctx u sig scope record handler s, ()) := by
  have entered : ((opened u s).enterScope handler scope record.snapshot.toList none).2 = contextOf u handler scope := by
    rw [enterScope_eq]; rfl
  simp only [plainSteps, andThen, plainRun, plainBody, signalled]
  generalize ((opened u s).enterScope handler scope record.snapshot.toList none) = E at entered ⊢
  obtain ⟨e1, Y⟩ := E
  simp only at entered
  subst entered
  simp only [childless, retain_nil]

theorem publishedIn_seen {program : Program} {base : ScopeOccurrenceId} {s s' : State} (agree : ∀ c, Placed s base c → c.Agree s s') :
    s'.publishedIn program base = s.publishedIn program base := by
  have seen : ∀ x, Above base x → s'.scopeOf? x = s.scopeOf? x := fun x above => by
    have := agree _ (.scope above)
    simp only [Cell.Agree] at this
    simp only [State.scopeOf?, this]
  have walk : ∀ segments (x : ScopeOccurrenceId) (same : x.segments = segments), Above base x →
      State.publishedIn.go s' program segments x same = State.publishedIn.go s program segments x same := by
    intro segments
    induction segments with
    | nil => intro x same above; simp only [State.publishedIn.go]
    | cons segment rest ih =>
      intro x same above
      have next := ih (x.up same) rfl (above_up same above)
      simp only [State.publishedIn.go, State.stands, seen x above, seen _ (above_up same above), next]
      try rfl
  exact walk _ _ rfl (List.suffix_refl _)

theorem opened_local {Holds : State → Prop} (u : UnitKey) (s : State) :
    LocalAt Holds (fun s => .ok (opened u s, ())) ⟨Owns u, Owns u⟩ s := by
  refine LocalAt.step (w := fun s => (opened u s, ())) (fun _ h _ => h) fun s' _ agree => ⟨rfl, fun c => ?_⟩
  have run := agree _ .running
  simp only [Cell.Agree, runningOf, Prod.mk.injEq] at run
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := run
  cases c
  case running => exact .inl ⟨.running, fun _ => by simp [Cell.Agree, runningOf, opened, r3, r4, r5, r6, r7]⟩
  case signal k =>
    by_cases same : u = k
    · subst same; exact .inl ⟨.taking, fun _ => by simp [Cell.Agree, opened]⟩
    · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, opened, Std.ExtTreeMap.getElem?_erase, same]
  all_goals exact .inr ⟨rfl, rfl⟩

theorem signalled_local {Holds : State → Prop} (ctx : Ctx) (handler : ElementId) (scope : ScopeOccurrenceId) (u : UnitKey)
    (record : Compensable) (s : State) :
    LocalAt Holds (fun s => .ok (signalled ctx handler scope u record s, ()))
      ⟨fun c => c = .running ∨ Placed s scope c, (· = .running)⟩ s := by
  refine LocalAt.step (w := fun s => (signalled ctx handler scope u record s, ())) (fun c h _ => .inl h)
    fun s' _ agree => ⟨rfl, fun c => ?_⟩
  have run := agree _ (.inl rfl)
  simp only [Cell.Agree, runningOf, Prod.mk.injEq] at run
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := run
  have published := publishedIn_seen (program := ctx.program) (base := scope) fun c placed => agree c (.inr placed)
  by_cases own : c = .running
  · subst own
    exact .inl ⟨rfl, fun _ => by
      simp [Cell.Agree, runningOf, signalled, handlerBegin, signal_eq, recordWrites_eq, published, r1, r2, r3, r4, r5, r6, r7]⟩
  · refine .inr ⟨?_, ?_⟩ <;> cases c <;> first | rfl | exact absurd rfl own

/-- What the store-free run reads and writes, at the state it starts in. -/
def plainFoot (u : UnitKey) (handler : ElementId) (scope : ScopeOccurrenceId) (record : Compensable) (s : State) :
    Kernel.Proofs.Concurrency.Equal.Footprint :=
  let e := opened u s
  let e1 := (e.enterScope handler scope record.snapshot.toList none).1
  let F := (((⟨Owns u, Owns u⟩ : Kernel.Proofs.Concurrency.Equal.Footprint).seq
      ⟨EnterWrites handler scope none e, EnterWrites handler scope none e⟩).seq
      ⟨fun c => c = .running ∨ Placed e1 scope c, (· = .running)⟩).seq ⟨Owns u, Owns u⟩
  let F := F.seq ⟨fun _ => False, fun _ => False⟩
  ⟨fun c => F.reads c ∨ c = .scope scope, F.writes⟩

theorem plain_local {ctx : Ctx} {u : UnitKey} {sig : Signal} {scope : ScopeOccurrenceId} {record : Compensable}
    {handler : ElementId} (s : State) :
    LocalAt Any (plainSteps ctx u sig scope record handler) (plainFoot u handler scope record s) s := by
  have issuing : ∀ x : State, (signalled ctx handler scope u record
      ((opened u x).enterScope handler scope record.snapshot.toList none).1).issuing = u := fun x => by
    simp [signalled, signal_eq, recordWrites_eq, enterScope_eq, opened]
  have one := (opened_local (Holds := Any) u s).bind (Then := Any) trivial
    (fun t _ ran => by
      cases ok_state ran
      exact (enterScope_local (Holds := Any) handler scope record.snapshot.toList none).at trivial)
    fun _ _ _ _ _ _ => trivial
  have two := one.bind (Then := Any) trivial
    (fun t _ ran => by
      simp only [andThen] at ran
      cases ok_state ran
      exact signalled_local ctx handler scope u record _)
    fun _ _ _ _ _ _ => trivial
  have three := two.bind (Then := fun t => t.issuing = u) trivial
    (fun t _ ran => by
      simp only [andThen] at ran
      cases ok_state ran
      exact batchEnded_at (cause := .signal (signalName sig)) (element := none) (owner := State.root) (issuing _) (issuing _))
    fun s' t _ _ _ ran => by
      simp only [andThen] at ran
      cases ok_state ran
      exact issuing _
  have four := three.bind (Then := fun _ => True) trivial
    (fun _ _ _ => reported_local) fun _ _ _ _ _ _ => trivial
  exact four.widen (fun c h => .inl h) (fun c h => h) fun c h _ => .inl h

/-! ### The readiness unit is local but for its run -/

/-- What the readiness unit needs of its run's record `r` under `K`: the join at `ordinal` is `c`, pending with `record`,
readied and unblocked. -/
structure ReadyQ (ctx : Ctx) (K : RunKey) (ordinal : Nat) (c : Issue) (record : Compensable) (r : RunRecord) : Prop where
  joined : (r.toRun K).joins.foldl (fun found completion at_ => if at_ == ordinal then some completion else found) none = some c
  pending : (r.toRun K).pending[c]? = some record
  readied : (r.toRun K).readied.contains c = true
  unblocked : ((r.toRun K).pending.values ++ (r.toRun K).running.values).any (Feature.Compensation.precedes ctx record ·) = false

/-- What the readiness unit does to its run's record. -/
def readyφ (K : RunKey) (c : Issue) (context : ScopeOccurrenceId) (record : Compensable) (r : RunRecord) : RunRecord :=
  (readied (r.toRun K) c context record).toRecord

open K5bStateSquare.Shared in
theorem plainFoot_unshared {u : UnitKey} {handler : ElementId} {scope : ScopeOccurrenceId} {record : Compensable} {s : State}
    {K : RunKey} (c : Cell) (reads : (plainFoot u handler scope record s).reads c) : ¬ Shared K c := by
  have o1 : ∀ k, ¬ Owns u (.run k) := fun _ h => nomatch h
  have o2 : ∀ k, ¬ Owns u (.touchedRun k) := fun _ h => nomatch h
  have o3 : ∀ x k, ¬ Owns u (.holder x k) := fun _ _ h => nomatch h
  have e1 : ∀ e k, ¬ EnterWrites handler scope none e (.run k) := fun _ _ h => nomatch h
  have e2 : ∀ e k, ¬ EnterWrites handler scope none e (.touchedRun k) := fun _ _ h => nomatch h
  have e3 : ∀ e x k, ¬ EnterWrites handler scope none e (.holder x k) := fun _ _ _ h => nomatch h
  have p1 : ∀ e k, ¬ Placed e scope (.run k) := fun _ _ h => nomatch h
  have p2 : ∀ e k, ¬ Placed e scope (.touchedRun k) := fun _ _ h => nomatch h
  have p3 : ∀ e x k, ¬ Placed e scope (.holder x k) := fun _ _ _ h => nomatch h
  rintro (rfl | rfl | ⟨x, rfl⟩) <;>
    simp [plainFoot, Kernel.Proofs.Concurrency.Equal.Footprint.seq, o1, o2, o3, e1, e2, e3, p1, p2, p3] at reads

open K5bStateSquare.Shared in
/-- **The readiness unit that begins a join's handler is local but for its run**: from any state at rest that agrees with
`s` on what its store-free run reads and holds the run with the join ready, it runs as from `s`, and it moves the join
from pending to running in the record it finds. -/
theorem ready_localShared {ctx : Ctx} (unmarked : Unmarked ctx.program) (unoffered : Unoffered Registry.hooks ctx)
    (silent : Unlistened ctx) {u : UnitKey} (unseeded : u ≠ .ofRoot .seed) {scope : ScopeOccurrenceId} {trigger : OccurrenceName}
    {ordinal : Nat} {c : Issue} {record : Compensable} {handler : ElementId} (handled : record.handler = some handler)
    (activity : ∃ element, ctx.program.element? handler = some element ∧ (element.activity?.isSome ∨ element.scope?.isSome))
    (unstood : ctx.program.standsHandler handler = false)
    (childless : Feature.Compensation.begunChildren record (contextOf u handler scope) = []) (batch : UnitKey) {s : State}
    (rest : Rested ctx.program s) (fresh : s.transitions.contains u = false) (stands : s.stands scope = true)
    {r : RunRecord} (found : runOf { scope, trigger } s = some r) (q : ReadyQ ctx { scope, trigger } ordinal c record r) :
    LocalShared { scope, trigger } (Rested ctx.program)
      (lift (unitRun Registry.hooks ctx (.signal u (.compensationReady scope trigger ordinal) batch)))
      (plainFoot u handler scope record s) (ReadyQ ctx { scope, trigger } ordinal c record)
      (readyφ { scope, trigger } c (contextOf u handler scope) record) s := by
  have joinedOf : ∀ {x : State} {r : RunRecord}, runOf { scope, trigger } x = some r → ReadyQ ctx { scope, trigger } ordinal c record r →
      ReadyUnit.Joined ctx scope trigger ordinal x (r.toRun { scope, trigger }) c record handler := fun found q =>
    ⟨by simp only [runOf] at found; simp [found], q.joined, q.pending, q.readied, q.unblocked, handled, activity, unstood⟩
  have runs : ∀ {x : State} {r : RunRecord}, Rested ctx.program x → x.transitions.contains u = false → x.stands scope = true →
      runOf { scope, trigger } x = some r → ReadyQ ctx { scope, trigger } ordinal c record r →
      lift (unitRun Registry.hooks ctx (.signal u (.compensationReady scope trigger ordinal) batch)) x =
        .ok (storeOnly (readied (r.toRun { scope, trigger }) c (contextOf u handler scope) record)
          (plainRun ctx u (.compensationReady scope trigger ordinal) scope record handler x), ()) := by
    intro x r at_ fresh stands found q
    rw [lift, unitRun_ready at_ unmarked unoffered silent unseeded fresh stands (joinedOf found q) batch, readyRun_split]
    rfl
  intro s' rest' agree ⟨r', found', q'⟩ t a ran
  have agree' : ∀ c, (plainFoot u handler scope record s).reads c → c.Agree s s' := fun c reads =>
    agree c reads (plainFoot_unshared c reads)
  have fresh' : s'.transitions.contains u = false := by
    have := agree' (.transition u) (.inl (.inl (.inl (.inl (.inl .transition)))))
    simp only [Cell.Agree] at this
    rw [← fresh, Std.ExtTreeMap.contains_eq_isSome_getElem?, Std.ExtTreeMap.contains_eq_isSome_getElem?, this]
  have stands' : s'.stands scope = true := by
    have := agree' (.scope scope) (.inr rfl)
    simp only [Cell.Agree] at this
    rw [← stands]
    simp only [State.stands, State.scopeOf?, this]
  rw [runs rest fresh stands found q] at ran
  cases ran
  obtain ⟨p', ran', cells⟩ := plain_local (ctx := ctx) (sig := .compensationReady scope trigger ordinal) s s' trivial agree' _ ()
    (plainRun_steps childless s)
  rw [plainRun_steps childless s'] at ran'
  cases ran'
  refine ⟨_, runs rest' fresh' stands' found' q', fun c unshared => ⟨fun written before => ?_, fun unwritten => ?_⟩, ?_, ?_⟩
  · exact (storeOnly_unshared _ _ c (by simpa [readied, CompensationRun.key] using unshared)).symm.trans
      (((cells c).1 written before).trans (storeOnly_unshared _ _ c (by simpa [readied, CompensationRun.key] using unshared)))
  · have kept := (cells c).2 unwritten
    exact ⟨kept.1.trans (storeOnly_unshared _ _ c (by simpa [readied, CompensationRun.key] using unshared)),
      kept.2.trans (storeOnly_unshared _ _ c (by simpa [readied, CompensationRun.key] using unshared))⟩
  · have := (storeOnly_run (readied (r'.toRun { scope, trigger }) c (contextOf u handler scope) record)
      (plainRun ctx u (.compensationReady scope trigger ordinal) scope record handler s')).1
    simp only [readied, CompensationRun.key, scope_toRun, trigger_toRun] at this
    rw [runOf, found', Option.map_some]
    simpa [readyφ, readied] using this
  · have := (storeOnly_run (readied (r'.toRun { scope, trigger }) c (contextOf u handler scope) record)
      (plainRun ctx u (.compensationReady scope trigger ordinal) scope record handler s')).2
    simpa [readied, CompensationRun.key] using this

end K5bStateSquare.ReadyUnit

#print axioms K5bStateSquare.Shared.units_commute_shared
#print axioms K5bStateSquare.ReadyUnit.unitRun_ready
#print axioms K5bStateSquare.ReadyUnit.ready_localShared
