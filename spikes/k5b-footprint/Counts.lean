module

public import Instances
public import EqualLeave
import all Kernel.State
import all Kernel.State.Items
import all Kernel.State.Slots
import all Kernel.State.Busy
import all Kernel.State.Tree
import all Kernel.State.Map
import all Kernel.State.Removal
import all Kernel.State.MultiInstanceRun
import all Kernel.Hooks
import all Kernel.Registry
import all Kernel.IL.Types
import all Kernel.IL.Types.Options
import all Kernel.IL.Footprint
import all Kernel.Laws.IL.Reads
import all Kernel.Laws.Admission.Profile
import all Kernel.Feature.MultiInstance
import Kernel.Laws.MultiInstance
import all Kernel.Feature.MultiInstance.Opening

/-! Scratch (K5b Q3, second half): an instance is counted. Its scope occurrence is left, the loop's record says it ended, and the loop
finishes, or enters its next instances. -/

@[expose] public section

namespace K5bCounts

open Kernel Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bOffered K5bWaking K5bQueues K5bLeaves K5bOpens K5bHosted K5bJobs K5bWrites K5bRaised K5bThrown K5bContests K5bCompleted K5bBegins K5bEnters K5bScoped K5bLoops K5bInstances
open Kernel.Laws.State hiding ordered HangsOn Placed
open Kernel.State (atOrBelow below)
open K5bAccuracy (Wired)
open Kernel.Feature.MultiInstance

local instance : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s : State} {v : UnitKey} {body : OccurrenceId} {x : ScopeOccurrenceId}

/-! ## Its scope occurrence is left -/

/-- The instance that ran in `x` is over: the scope occurrence stands with nothing in it. -/
structure Vacant (x : ScopeOccurrenceId) (s : State) : Prop where
  entry : ∃ entry, s.scopeMap[x]? = some entry ∧ entry.occurrence = none ∧ entry.calledInstance = none
  nested : ∀ (y : ScopeOccurrenceId) entry, s.scopeMap[y]? = some entry → ¬ below x.segments y.segments = true
  records : ∀ (id : OccurrenceId) occurrence, s.occurrenceMap[id]? = some occurrence → ¬ atOrBelow x id.scope = true
  items : ∀ (key : ItemKey) item, s.openItems[key]? = some item → ¬ atOrBelow x key.occurrence.scope = true
  tokens : ∀ (unit : UnitKey) (token : Token), s.queuedTokens[unit]? = some token → ¬ atOrBelow x token.busyScope = true
  parked : ∀ (id : OccurrenceId) flow, s.slots.parkedMap[id]? = some flow → ¬ atOrBelow x id.scope = true
  held : ∀ (id : OccurrenceId) entry, s.slots.heldMap[id]? = some entry → ¬ atOrBelow x id.scope = true
  retained : ∀ (issue : Issue) (record : Compensable), s.slots.compensation.retained[issue]? = some record → ¬ below x.segments record.scope.segments = true
  runs : ∀ (key : RunKey) record, s.slots.compensation.runMap[key]? = some record → ¬ atOrBelow x key.scope = true

/-- The unit's reports as it leaves the scope occurrence, which are its own. -/
def Reported (s : State) (c : Cell) : Prop := c = .running ∨ c = .idled s.issuing ∨ c = .parkedBy s.issuing

/-- No loop's body runs in the instance's scope occurrence or below it. -/
theorem Vacant.bodies (vacant : Vacant x s) (formed : WellFormed ctx.program s) {id : OccurrenceId} {run : MultiInstanceRecord} (found : s.slots.multiInstanceMap[id]? = some run) :
    ¬ atOrBelow x run.scope = true := fun inside => by
  obtain ⟨stands, owned⟩ := formed.covered.bodies _ _ found
  obtain ⟨entry, stood⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp (scopeMap_of_ids formed.distinct stands))
  have owns := (owned entry (by rw [scopes_eq]; exact mem_scopeList.mpr ⟨_, stood⟩) (formed.distinct.scopesKeyed _ _ stood)).2
  simp only [State.atOrBelow, Bool.or_eq_true, beq_iff_eq] at inside
  rcases inside with same | nested
  · obtain ⟨entry', found', bare, _⟩ := vacant.entry
    rw [same, found'] at stood; cases stood; cases bare.symm.trans owns
  · exact vacant.nested _ _ stood nested

/-- **Leaving a vacant instance touches what stands of the instance alone.** -/
theorem Vacant.leaves (vacant : Vacant x s) (formed : WellFormed ctx.program s) {c : Cell} (leaves : Leaves x s c) : Reported s c ∨ Counted s body x c := by
  cases leaves with
  | scope => exact .inr .scope
  | binding name => exact .inr (.binding name)
  | bound => exact .inr .bound
  | interrupted => exact .inr .interrupted
  | calls => exact .inr .calls
  | scopeOrdinal lies => exact .inr (.scopeOrdinal lies)
  | occurrenceOrdinal lies => exact .inr (.occurrenceOrdinal lies)
  | retained found lies => exact .inr (.retained found lies)
  | owners found owned => obtain ⟨_, found', bare, _⟩ := vacant.entry; cases found.symm.trans found'; cases bare.symm.trans owned
  | left found called => obtain ⟨_, found', _, bare⟩ := vacant.entry; cases found.symm.trans found'; cases bare.symm.trans called
  | cleared clears =>
    cases clears with
    | running => exact .inl (.inl rfl)
    | idled => exact .inl (.inr (.inl rfl))
    | reported => exact .inl (.inr (.inr rfl))
    | run inside found => exact absurd inside (vacant.runs _ _ found)
    | retained inside found => exact absurd inside (vacant.retained _ _ found)
    | scope inside found | scopeOrdinal inside found | occurrenceOrdinal inside found | binding _ inside found | bound inside found | calls inside found | owners inside found _
      | left inside found _ | interrupted inside found => exact absurd inside (vacant.nested _ _ found)
    | body inside found | seat inside found _ => exact absurd inside (vacant.bodies formed found)
    | record inside found | itemOrdinal inside found | ref inside found | endRaised inside found => exact absurd inside (vacant.records _ _ found)
    | item inside found | itemsWhere inside found _ | attached inside found _ => exact absurd inside (vacant.items _ _ found)
    | token inside found => exact absurd inside (vacant.tokens _ _ found)
    | parked inside found => exact absurd inside (vacant.parked _ _ found)
    | held inside found | heldWhere inside found _ => exact absurd inside (vacant.held _ _ found)
    | holder member inside =>
      obtain ⟨record, found, _⟩ := (formed.holders _ _).mp member
      exact absurd inside (vacant.runs _ _ found)

/-- What holds of the states the instance is counted in. -/
structure Ended (v : UnitKey) (x : ScopeOccurrenceId) (s u : State) : Prop where
  clearable : Clearable x s u
  sited : Sited v u

theorem Ended.of (formed : WellFormed ctx.program s) (vacant : Vacant x s) : Ended s.issuing x s s where
  clearable := ⟨formed.rangeKeyed, formed.tokensIn, formed.retainedIn, by obtain ⟨_, found, _⟩ := vacant.entry; rw [found]; rfl, .refl _ _, formed.holders⟩
  sited := .of formed

/-- Leaving a scope occurrence adds no scope occurrence, occurrence or item, and issues nothing. -/
structure Fewer (s t : State) : Prop where
  scopes : ∀ (y : ScopeOccurrenceId) entry, t.scopeMap[y]? = some entry → s.scopeMap[y]? = some entry
  records : ∀ (id : OccurrenceId) occurrence, t.occurrenceMap[id]? = some occurrence → s.occurrenceMap[id]? = some occurrence
  items : ∀ (key : ItemKey) item, t.openItems[key]? = some item → s.openItems[key]? = some item
  issuing : t.issuing = s.issuing
  next : t.issueNext = s.issueNext
  issued : t.issued = s.issued

theorem filtered {κ ν : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ] {m : TreeMap κ ν compare} {p : κ → ν → Bool} {k : κ} {w : ν} (found : (m.filter p)[k]? = some w) : m[k]? = some w := by
  rw [Std.ExtTreeMap.getElem?_filter'] at found; exact (Option.filter_eq_some_iff.mp found).1

theorem leave_fewer {le : Issue → Issue → Bool} (u : State) : Fewer u (u.leaveScope le x) := by
  rw [leave_erased]
  obtain ⟨_, made⟩ := clearInside_eq (le := le) u x []
  rw [made]
  refine ⟨fun y entry found => ?_, fun _ _ found => filtered found, fun _ _ found => filtered found, rfl, rfl, rfl⟩
  have found : ((u.scopeMap.filter fun key _ => !below x.segments key.segments).erase x)[y]? = some entry := found
  rw [Std.ExtTreeMap.getElem?_erase] at found
  split at found
  · cases found
  · exact filtered found

theorem sited_fewer {u t : State} (at_ : Sited v u) (fewer : Fewer u t) : Sited v t := by
  have none_ : ∀ {κ ν : Type} [Ord κ] [Std.TransOrd κ] {m m' : TreeMap κ ν compare} {k : κ}, (∀ w, m'[k]? = some w → m[k]? = some w) → m[k]? = none → m'[k]? = none := fun {_ _ _ _ _ m' k} sub gone => by
    cases found : m'[k]? with
    | none => rfl
    | some w => cases gone.symm.trans (sub w found)
  exact ⟨⟨fewer.issuing.trans at_.opening.issuing, fun id index above named => none_ (fewer.records id) (at_.opening.unheld id index (fewer.next ▸ above) named),
    fun key index above named => none_ (fewer.items key) (at_.opening.unwaited key index (fewer.next ▸ above) named),
    fun y entry o index above found owned => at_.opening.unowning y entry o index (fewer.next ▸ above) (fewer.scopes _ _ found) owned,
    fun index above => by rw [fewer.issued]; exact at_.opening.unissued index (fewer.next ▸ above)⟩,
    fun parent element index above => none_ (fewer.scopes _) (at_.unentered parent element index (fewer.next ▸ above))⟩

/-- What names a place still names it with more around. -/
theorem placed_fewer {t : State} {y : ScopeOccurrenceId} (above : Above x y) (scopes : ∀ (z : ScopeOccurrenceId) entry, t.scopeMap[z]? = some entry → s.scopeMap[z]? = some entry)
    (records : ∀ (id : OccurrenceId) occurrence, t.occurrenceMap[id]? = some occurrence → s.occurrenceMap[id]? = some occurrence) {c : Cell} (placed : Placed t y c) : Placed s x c := by
  have over : ∀ {z}, Above y z → Above x z := fun inner => List.IsSuffix.trans inner above
  cases placed with
  | instanceId => exact .instanceId
  | scope inner => exact .scope (over inner)
  | calls inner => exact .calls (over inner)
  | owner inner found names => exact .owner (over inner) (scopes _ _ found) names
  | home inner found names record outer => exact .home (over inner) (scopes _ _ found) names (records _ _ record) outer

theorem above_of_parent {y : ScopeOccurrenceId} (parent : x.parent? = some y) : Above x y := by
  obtain ⟨_, same⟩ := ScopeOccurrenceId.parent?_eq_some.mp parent
  show y.segments <:+ x.segments
  rw [same]; exact List.suffix_cons _ _

/-! ## The loop goes on -/

/-- What the count decides: nothing, the instance's own job, the loop's end, or its next instances. -/
inductive Plan where
  | rests
  | stands (run : MultiInstanceRun) (index : Nat) (kept : List (String × Value))
  | ends (loop : MultiInstance) (run : MultiInstanceRun)
  | begins (loop : MultiInstance) (items : Array Value) (run : MultiInstanceRun)

/-- What it does with that. -/
def act (ctx : Ctx) (x : ScopeOccurrenceId) : Plan → State → State
  | .rests, u => u
  | .stands run index kept, u => stand run index x kept none u
  | .ends loop run, u => finish ctx loop run (setRun (u.leaveScope ctx.positionLe x) run)
  | .begins loop items run, u =>
    let left := setRun (u.leaveScope ctx.positionLe x) run
    generate ctx loop items run [] (left.recordWrites (openingFacts ctx loop items run left))

/-- The run is the loop's, and seats what the loop's record seats but in `x`. -/
structure Follows (body : OccurrenceId) (x : ScopeOccurrenceId) (s : State) (run : MultiInstanceRun) : Prop where
  occurrence : run.occurrence = body
  under : x.parent? = some run.scope
  owned : ∃ entry, s.scopeMap[run.scope]? = some entry ∧ entry.occurrence = some body
  seats : ∀ y, y ≠ x → run.activeIndex y = seatIn s body y

def Plan.Fits (body : OccurrenceId) (x : ScopeOccurrenceId) (s : State) : Plan → Prop
  | .rests => True
  | .stands run _ _ => run.occurrence = body ∧ ∀ y, run.activeIndex y = seatIn s body y
  | .ends _ run => Follows body x s run
  | .begins _ _ run => Follows body x s run

/-- What counting the instance touches: what beginning instances does, what leaving its scope occurrence does, and which item runs there.
`E` is what it evaluates. -/
def countCells (v : UnitKey) (body : OccurrenceId) (x : ScopeOccurrenceId) (s : State) (E : Cell → Prop) : Kernel.Proofs.Concurrency.Equal.Footprint where
  reads c := (instanceCells v body fun c => E c ∨ Placed s x c).reads c ∨ LeaveReads x s c ∨ c = .seat body x
  writes c := (instanceCells v body fun c => E c ∨ Placed s x c).writes c ∨ Leaves x s c ∨ c = .seat body x

theorem count_covers {E : Cell → Prop} (c : Cell) (written : (countCells v body x s E).writes c) (keyed : ¬ c.Scan) : (countCells v body x s E).reads c := by
  rcases written with written | leaves | same
  · exact .inl (instance_covers c written keyed)
  · exact .inr (.inl (.left leaves keyed))
  · exact .inr (.inr same)

/-- Leaving the instance leaves the loop's record as it was. -/
theorem left_seats (at_ : Clearable x s s) {le : Issue → Issue → Bool} (outside : ∀ run : MultiInstanceRecord, s.slots.multiInstanceMap[body]? = some run → ¬ atOrBelow x run.scope = true) (y : ScopeOccurrenceId) :
    seatIn (s.leaveScope le x) body y = seatIn s body y := by
  have located := leaveScope_local (le := le) at_ (F := ⟨LeaveReads x s, Leaves x s⟩) (fun _ written keyed => .left written keyed) (fun _ => id) fun _ => id
  obtain ⟨_, _, cells⟩ := located s at_ (fun c _ => .refl c s) _ _ rfl
  refine ((cells (.seat body y)).2 fun written => ?_).1
  cases written with
  | cleared clears => cases clears with | seat inside found _ => exact outside _ found inside

theorem outside_of (formed : WellFormed ctx.program s) (vacant : Vacant x s) (run : MultiInstanceRecord) (found : s.slots.multiInstanceMap[body]? = some run) : ¬ atOrBelow x run.scope = true :=
  vacant.bodies formed found

theorem setRun_sited {u : State} (at_ : Sited v u) (run : MultiInstanceRun) : Sited v (setRun u run) :=
  ⟨⟨at_.opening.issuing, at_.opening.unheld, at_.opening.unwaited, at_.opening.unowning, at_.opening.unissued⟩, at_.unentered⟩

theorem record_sited {u : State} (at_ : Sited v u) (facts : List WriteFact) : Sited v (u.recordWrites facts) :=
  ⟨⟨at_.opening.issuing, at_.opening.unheld, at_.opening.unwaited, at_.opening.unowning, at_.opening.unissued⟩, at_.unentered⟩

theorem stand_opens (run : MultiInstanceRun) (index : Nat) (kept : List (String × Value)) (u : State) :
    stand run index x kept none u = opensAt .job (.multiInstance run.occurrence) (setRun u { run with awaiting := run.awaiting.insert index kept })
      (.job { phase := .counted, dueMs := u.logicalTimeMs, priority := none }) run.element x .job none := by rfl

theorem count_wide {E : Cell → Prop} {Holds : State → Prop} {f : State → Except Failure (State × Unit)} {t : State}
    (runs : Runs Holds f (instanceCells v body fun c => E c ∨ Placed s x c) t) : Runs Holds f (countCells v body x s E) t :=
  runs.widen (fun _ => .inl) (fun _ => .inl) count_covers

/-- Leaving the instance and recording that it ended. -/
theorem left_runs {le : Issue → Issue → Bool} (formed : WellFormed ctx.program s) (vacant : Vacant x s) (at_ : Ended v x s s) (E : Cell → Prop) {run : MultiInstanceRun} (follows : Follows body x s run) :
    Runs (Ended v x s) (fun u => .ok (setRun (u.leaveScope le x) run, ())) (countCells v body x s E) s := by
  refine (Runs.next (Then := Any) (g := fun _ u => .ok (setRun u run, ())) count_covers
    ⟨(leaveScope_local at_.clearable count_covers (fun _ read => .inr (.inl read)) fun _ written => .inr (.inl written)).weaken fun _ held => held.clearable, fun _ _ _ _ failed => by cases failed⟩ at_
    (fun t _ ran => ?_) fun _ _ _ _ _ _ => trivial).map id fun u => rfl
  cases ran
  refine record_runs run count_covers (follows.occurrence ▸ .inl (.inr (.inr (.inl rfl)))) (follows.occurrence ▸ .inl (.inr (.inr (.inr rfl)))) fun y => ?_
  rw [follows.occurrence]
  by_cases same : y = x
  · subst same; exact .inl (.inr (.inr rfl))
  · exact .inr ((follows.seats y same).trans (left_seats at_.clearable (outside_of formed vacant) y).symm)

/-- **Going on with the loop touches the instance, the loop's record and the unit's own cells**, whatever was decided. -/
theorem act_runs (ordered : ctx.program.options.branchSchedule = .orderInvariant) (formed : WellFormed ctx.program s) (vacant : Vacant x s) (at_ : Ended v x s s) (E : Cell → Prop)
    (plan : Plan) (fits : plan.Fits body x s) :
    Runs (Ended v x s) (lift fun u => .ok (act ctx x plan u)) (countCells v body x s E) s := by
  cases plan with
  | rests => exact runs_answer count_covers (q := fun _ => ()) fun _ _ _ => rfl
  | stands run index kept =>
    obtain ⟨named, seats⟩ := fits
    have recorded : Runs (Ended v x s) (fun u => .ok (setRun u { run with awaiting := run.awaiting.insert index kept }, ())) (countCells v body x s E) s :=
      record_runs _ count_covers (named ▸ .inl (.inr (.inr (.inl rfl)))) (named ▸ .inl (.inr (.inr (.inr rfl)))) fun y => .inr (by show run.activeIndex y = seatIn s run.occurrence y; rw [named]; exact seats y)
    have opens : Runs (Ended v x s) (fun u => .ok (opensAt .job (.multiInstance run.occurrence) (setRun u { run with awaiting := run.awaiting.insert index kept })
        (.job { phase := .counted, dueMs := s.logicalTimeMs, priority := none }) run.element x .job none, ())) (countCells v body x s E) s := by
      refine (Runs.next (Then := Opening v) (g := fun _ u => .ok (opensAt .job (.multiInstance run.occurrence) u (.job { phase := .counted, dueMs := s.logicalTimeMs, priority := none }) run.element x .job none, ()))
        count_covers recorded at_ (fun t _ ran => ?_) fun _ _ _ held _ ran => ?_).map id fun u => rfl
      · cases ran
        have open_ := (setRun_sited at_.sited { run with awaiting := run.awaiting.insert index kept }).opening
        refine (Runs.mk (opensAt_local .job (.multiInstance run.occurrence) (.job { phase := .counted, dueMs := s.logicalTimeMs, priority := none }) run.element x .job none open_)
          (fun _ _ _ _ failed => by cases failed)).widen (fun c read => ?_) (fun c written => ?_) count_covers
        · cases read with
          | own own => exact .inl (.inl own)
          | placed there => exact .inl (.inr (.inr (.inl (.inr (placed_same (s := s) (by rfl) (by rfl) there)))))
          | hosted hangs => cases hangs
        · cases written with
          | own own => exact .inl (.inl own)
          | hosted hangs => cases hangs
          | @scanned p item own _ _ _ made hit =>
            obtain ⟨suspended, made⟩ := made
            exact .inl (.inr (.inl ⟨item, p, own, by rw [made]; exact created_job, hit, rfl⟩))
      · cases ran; exact (setRun_sited held.sited _).opening
    refine ⟨opens.located.congr at_ fun u _ agree => ?_, fun _ _ _ _ failed => by cases failed⟩
    have clock := agree _ (.inl (.inr (.inl rfl)))
    simp only [Cell.Agree] at clock
    show Except.ok (stand run index x kept none u, ()) = _
    rw [stand_opens, clock]
  | ends loop run =>
    refine (Runs.next (Then := Any) (g := fun _ u => .ok (finish ctx loop run u, ())) count_covers (left_runs (le := ctx.positionLe) formed vacant at_ E fits) at_ (fun t _ _ => ?_) fun _ _ _ _ _ _ => trivial).map id fun u => rfl
    exact (batched_run (batched_queue [_])).widen (fun _ same => .inl (.inl (same ▸ .running))) (fun _ same => .inl (.inl (same ▸ .running))) count_covers
  | begins loop items run =>
    have follows : Follows body x s run := fits
    have keeps : ∀ {u : State}, Sited v u → Sited v (setRun (u.leaveScope ctx.positionLe x) run) := fun held => setRun_sited (sited_fewer held (leave_fewer _)) run
    have fewer : Fewer s (setRun (s.leaveScope ctx.positionLe x) run) := let left := leave_fewer (le := ctx.positionLe) (x := x) s; ⟨left.scopes, left.records, left.items, left.issuing, left.next, left.issued⟩
    have above : Above x run.scope := above_of_parent follows.under
    refine (Runs.next (Then := Sited v) (g := fun _ => andThen (fun u => .ok (u.recordWrites (openingFacts ctx loop items run u), ())) fun _ u => .ok (generate ctx loop items run [] u, ())) count_covers
      (left_runs (le := ctx.positionLe) formed vacant at_ E follows) at_ (fun t _ ran => ?_) fun _ _ _ held _ ran => ?_).map id fun u => rfl
    · cases ran
      obtain ⟨entry, stood, owns⟩ := follows.owned
      refine Runs.next (Then := Sited v) count_covers (recorded_runs count_covers (.inl (.inl .running)) (.inl (.inl .running)) fun s' agree => ?_) (keeps at_.sited) (fun t _ ran => ?_) fun _ _ _ held _ ran => ?_
      · have placed : ∀ {c}, Placed s x c → c.Agree (setRun (s.leaveScope ctx.positionLe x) run) s' := fun there => agree _ (.inl (.inr (.inr (.inl (.inr there)))))
        refine openingFacts_seen loop items run (placed (follows.occurrence ▸ .owner above stood owns)) (fun occurrence found c seen => ?_) (placed .instanceId)
        cases seen with | scope inner => exact placed (.home above stood owns (follows.occurrence ▸ fewer.records _ _ found) inner)
      · cases ran
        refine count_wide (follows.occurrence ▸ generate_runs ordered loop items run (record_sited (keeps at_.sited) _) (fun y => ?_) fun c there => .inr (placed_fewer above fewer.scopes fewer.records (placed_same (s := setRun (s.leaveScope ctx.positionLe x) run) (by rfl) (by rfl) there)))
        simp only [seatIn, State.recordWrites, setRun, Std.ExtTreeMap.getElem?_insert_self, Option.bind_some, run_record]
      · cases ran; exact record_sited held _
    · cases ran; exact keeps held.sited

/-! ## What is decided -/

/-- What an instance's completion must evaluate before it counts, and what the loop does then. -/
def counted (ctx : Ctx) (loop : MultiInstance) (run : MultiInstanceRun) (index : Nat) (x : ScopeOccurrenceId) (writes : List (String × Value)) (u : State) : Except Failure Plan :=
  (checkInstance ctx loop run index x writes (resultNames ctx loop run writes) u).bind fun output =>
    (if (run.fill index output).allEnded && !evaluatesFinalCondition ctx loop then .ok false
      else stops ctx loop (run.fill index output) index x (resultNames ctx loop run writes) u).bind fun stop =>
    let ended := { run.fill index output with
      results := if loop.mode == .sequential then ((run.fill index output).results ++ resultNames ctx loop run writes).eraseDups else [] }
    if stop || (run.fill index output).allEnded then .ok (.ends loop ended)
    else (nextItems ctx loop ended (index + 1) x (resultNames ctx loop run writes) u).bind fun items => .ok (.begins loop items ended)

def countedOr (ctx : Ctx) (loop : MultiInstance) (run : MultiInstanceRun) (index : Nat) (x : ScopeOccurrenceId) (writes : List (String × Value)) (completion : InstanceCompletion) (u : State) :
    Except Failure Plan :=
  match completion with
  | .counted => counted ctx loop run index x writes u
  | .interrupted => (checkInstance ctx loop run index x writes (resultNames ctx loop run writes) u).bind fun _ => .ok .rests

/-- The loop's run, the loop and which item the instance ran. -/
def located (ctx : Ctx) (body : OccurrenceId) (x : ScopeOccurrenceId) (u : State) : Except Failure (MultiInstanceRun × MultiInstance × Nat) :=
  match runOf? u body with
  | none => .error (.semanticFailure .invariant "instance-without-multi-instance")
  | some run =>
    match loopOf? ctx run with
    | none => .error (.semanticFailure .invariant "instance-without-loop")
    | some loop =>
      match run.activeIndex x with
      | none => .error (.semanticFailure .invariant "instance-without-slot")
      | some index => .ok (run, loop, index)

def completing (ctx : Ctx) (body : OccurrenceId) (occurrence : Occurrence) (writes : List (String × Value)) (completion : InstanceCompletion) (u : State) : Except Failure Plan :=
  (located ctx body occurrence.scope u).bind fun (run, loop, index) =>
    if occurrence.role.isJob then
      match run.awaiting[index]? with
      | none => .error (.semanticFailure .invariant "instance-anchor-not-awaiting")
      | some kept => countedOr ctx loop run index occurrence.scope kept completion u
    else if loop.asyncAfter then
      match completion with
      | .interrupted => .ok .rests
      | .counted => .ok (.stands run index writes)
    else countedOr ctx loop run index occurrence.scope writes completion u

/-- What an instance raised away leaves the loop to do. -/
def leaving (ctx : Ctx) (body : OccurrenceId) (x : ScopeOccurrenceId) (u : State) : Except Failure Plan :=
  (located ctx body x u).bind fun (run, loop, index) =>
    if (run.terminate index).allEnded then .ok (.ends loop (run.terminate index))
    else (nextItems ctx loop (run.terminate index) (index + 1) x [] u).bind fun items => .ok (.begins loop items (run.terminate index))

theorem begins_act (wired : Wired ctx) (loop : MultiInstance) (items : Array Value) (run : MultiInstanceRun) (u : State) :
    (do
      let recorded := (setRun (u.leaveScope ctx.positionLe x) run).recordWrites (openingFacts ctx loop items run (setRun (u.leaveScope ctx.positionLe x) run))
      let priorities ← instancePriorities ctx loop items run recorded
      .ok (generate ctx loop items run priorities recorded) : Outcome) = .ok (act ctx x (.begins loop items run) u) := by
  obtain ⟨priorities, ran, free⟩ := instances_unpriced wired loop items run
    ((setRun (u.leaveScope ctx.positionLe x) run).recordWrites (openingFacts ctx loop items run (setRun (u.leaveScope ctx.positionLe x) run)))
  simp only [bind, Except.bind, ran, generate_unpriced _ _ _ _ free, act]

theorem unread (wired : Wired ctx) (loop : MultiInstance) : rereadCollection ctx loop = none := by
  have entry : ctx.program.options.multiInstanceCollection = .entrySnapshot := by
    rw [Laws.AdmissionRegistry.standards_of_admit wired.stage.admitted wired.stage.invariant]; rfl
  simp only [rereadCollection, entry]

theorem nextItems_eq (wired : Wired ctx) (loop : MultiInstance) (run : MultiInstanceRun) (next : Nat) (results : List String) (u : State) : nextItems ctx loop run next x results u = .ok run.members := by
  simp only [nextItems, unread wired]

theorem countInstance_eq (wired : Wired ctx) (loop : MultiInstance) (run : MultiInstanceRun) (index : Nat) (writes : List (String × Value)) (u : State) :
    countInstance ctx loop run index x writes u = (counted ctx loop run index x writes u).bind fun plan => .ok (act ctx x plan u) := by
  unfold countInstance counted
  simp only [uncounted wired, bind, Except.bind]
  cases checkInstance ctx loop run index x writes (resultNames ctx loop run writes) u with
  | error => rfl
  | ok output =>
    simp only [nextItems_eq wired]
    generalize ({ run.fill index output with
      results := if loop.mode == .sequential then ((run.fill index output).results ++ resultNames ctx loop run writes).eraseDups else [] } : MultiInstanceRun) = after
    -- whatever the condition says, the loop ends or begins its next instances
    obtain ⟨priorities, ran, free⟩ := instances_unpriced wired loop (run.fill index output).members after
      ((setRun (u.leaveScope ctx.positionLe x) after).recordWrites (openingFacts ctx loop (run.fill index output).members after (setRun (u.leaveScope ctx.positionLe x) after)))
    simp only [ran, generate_unpriced _ _ _ _ free]
    split
    · dsimp only; split <;> rfl
    · cases stops ctx loop (run.fill index output) index x (resultNames ctx loop run writes) u with
      | error => rfl
      | ok stop => dsimp only; split <;> rfl

theorem countOrCheck_eq (wired : Wired ctx) (loop : MultiInstance) (run : MultiInstanceRun) (index : Nat) (writes : List (String × Value)) (completion : InstanceCompletion) (u : State) :
    countOrCheck ctx loop run index x writes completion u = (countedOr ctx loop run index x writes completion u).bind fun plan => .ok (act ctx x plan u) := by
  cases completion with
  | counted => exact countInstance_eq wired loop run index writes u
  | interrupted =>
    unfold countOrCheck countedOr
    dsimp only
    cases checkInstance ctx loop run index x writes (resultNames ctx loop run writes) u <;> rfl

theorem instanceCompleted_eq (wired : Wired ctx) (occurrence : Occurrence) (writes : List (String × Value)) (completion : InstanceCompletion) (u : State) :
    instanceCompleted ctx body occurrence writes completion u = (completing ctx body occurrence writes completion u).bind fun plan => .ok (act ctx occurrence.scope plan u) := by
  unfold instanceCompleted completing located
  cases runOf? u body with
  | none => rfl
  | some run =>
    dsimp only
    cases loopOf? ctx run with
    | none => rfl
    | some loop =>
      dsimp only
      cases run.activeIndex occurrence.scope with
      | none => rfl
      | some index =>
        simp only [Except.bind]
        split
        · cases run.awaiting[index]? with
          | none => rfl
          | some kept => exact countOrCheck_eq wired loop run index kept completion u
        · split
          · cases completion with
            | interrupted => rfl
            | counted => simp only [K5bPriced.unpriced wired.stage.admitted, jobPriority]; rfl
          · exact countOrCheck_eq wired loop run index writes completion u

theorem instanceEnded_eq (wired : Wired ctx) (occurrence : Occurrence) (u : State) :
    instanceEnded ctx body occurrence u = (leaving ctx body occurrence.scope u).bind fun plan => .ok (act ctx occurrence.scope plan u) := by
  unfold instanceEnded leaving located
  cases runOf? u body with
  | none => rfl
  | some run =>
    dsimp only
    cases loopOf? ctx run with
    | none => rfl
    | some loop =>
      dsimp only
      cases run.activeIndex occurrence.scope with
      | none => rfl
      | some index =>
        simp only [Except.bind]
        split
        · rfl
        · generalize nextItems ctx loop (run.terminate index) (index + 1) occurrence.scope [] u = items
          cases items with
          | error => rfl
          | ok items => exact begins_act wired loop items _ u

/-! ### It reads the loop's record and what its condition evaluates -/

theorem located_seen {s' : State} (record : (Cell.body body).Agree s s') : located ctx body x s' = located ctx body x s := by
  simp only [Cell.Agree] at record
  simp only [located, runOf?, record]

theorem checked_seen (wired : Wired ctx) (loop : MultiInstance) (run : MultiInstanceRun) (index : Nat) (writes : List (String × Value)) (results : List String) (s' : State) :
    checkInstance ctx loop run index x writes results s' = checkInstance ctx loop run index x writes results s := by
  simp only [checkInstance, holdsCounts, uncounted wired, List.all_nil]

theorem counted_seen (wired : Wired ctx) (loop : MultiInstance) (run : MultiInstanceRun) (index : Nat) (writes : List (String × Value)) {s' : State}
    (context : s'.evalContext ctx.program x = s.evalContext ctx.program x) (completion : InstanceCompletion) :
    countedOr ctx loop run index x writes completion s' = countedOr ctx loop run index x writes completion s := by
  cases completion <;> simp only [countedOr, counted, checked_seen wired (s := s) loop run index writes _ s', nextItems_eq wired, stops, conditionContext, context]

theorem completing_seen (wired : Wired ctx) (occurrence : Occurrence) (writes : List (String × Value)) (completion : InstanceCompletion) {s' : State} (record : (Cell.body body).Agree s s')
    (context : s'.evalContext ctx.program occurrence.scope = s.evalContext ctx.program occurrence.scope) :
    completing ctx body occurrence writes completion s' = completing ctx body occurrence writes completion s := by
  simp only [completing, located_seen record, counted_seen wired (s := s) _ _ _ _ context]

theorem leaving_seen (wired : Wired ctx) {s' : State} (record : (Cell.body body).Agree s s') : leaving ctx body x s' = leaving ctx body x s := by
  simp only [leaving, located_seen record, nextItems_eq wired]

/-! ### What it decides is the loop's -/

theorem bound {α β : Type} {found : Except Failure α} {next : α → Except Failure β} {b : β} (ran : found.bind next = .ok b) : ∃ a, found = .ok a ∧ next a = .ok b := by
  cases found with
  | error => cases ran
  | ok a => exact ⟨a, rfl, ran⟩

theorem endSlot_seats (run : MultiInstanceRun) (coherent : Coherent run) {index : Nat} (runs : run.activeIndex x = some index) (slot : Iteration) {y : ScopeOccurrenceId} (other : y ≠ x) :
    (run.endSlot index slot).activeIndex y = run.activeIndex y := by
  have apart : ¬ x = y := fun same => other same.symm
  have stood := coherent.held_of runs
  simp only [MultiInstanceRun.activeIndex, MultiInstanceRun.endSlot, stood, activeDrop_def, Std.ExtTreeMap.getD_eq_getD_getElem?]
  split <;> simp [Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getElem?_erase, apart]

theorem located_fits (formed : WellFormed ctx.program s) {run : MultiInstanceRun} {loop : MultiInstance} {index : Nat} (found : located ctx body x s = .ok (run, loop, index)) :
    Follows body x s run ∧ (∀ y, run.activeIndex y = seatIn s body y) ∧ Coherent run ∧ run.activeIndex x = some index := by
  unfold located at found
  split at found
  · cases found
  · rename_i run' stood
    split at found
    · cases found
    · split at found
      · cases found
      · rename_i index' seated
        cases found
        obtain ⟨record, stands, rfl⟩ := Option.map_eq_some_iff.mp (show (s.slots.multiInstanceMap[body]?).map (·.asRun body) = some run from stood)
        have member : record.asRun body ∈ s.slots.multiInstances := by
          rw [multiInstances_eq]; exact mem_multiInstanceList.mpr (by simpa only [run_occurrence, record_run] using stands)
        have coherent := formed.settled.coherent _ member
        have seats : ∀ y, (record.asRun body).activeIndex y = seatIn s body y := fun y => by simp only [seatIn, stands, Option.bind_some]
        obtain ⟨there, owned⟩ := formed.covered.bodies _ _ stands
        obtain ⟨entry, stood⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp (scopeMap_of_ids formed.distinct there))
        refine ⟨⟨rfl, ?_, ⟨entry, stood, (owned entry (by rw [scopes_eq]; exact mem_scopeList.mpr ⟨_, stood⟩) (formed.distinct.scopesKeyed _ _ stood)).2⟩, fun y _ => seats y⟩, seats, coherent, seated⟩
        exact coherent.under x index (Std.ExtTreeMap.minKey?_mem (by rwa [activeIndex_def] at seated))

theorem Follows.after {run after : MultiInstanceRun} (follows : Follows body x s run) (occurrence : after.occurrence = run.occurrence) (scope : after.scope = run.scope)
    (seats : ∀ y, y ≠ x → after.activeIndex y = run.activeIndex y) : Follows body x s after :=
  ⟨occurrence.trans follows.occurrence, scope ▸ follows.under, scope ▸ follows.owned, fun y other => (seats y other).trans (follows.seats y other)⟩

theorem counted_fits {loop : MultiInstance} {run : MultiInstanceRun} {index : Nat} {writes : List (String × Value)} {completion : InstanceCompletion} (follows : Follows body x s run) (coherent : Coherent run)
    (runs : run.activeIndex x = some index) {plan : Plan} (picked : countedOr ctx loop run index x writes completion s = .ok plan) : plan.Fits body x s := by
  have ended : ∀ output results, Follows body x s { run.fill index output with results } := fun output results =>
    follows.after rfl rfl fun y other => endSlot_seats run coherent runs (.completed output) other
  cases completion with
  | interrupted =>
    unfold countedOr at picked
    obtain ⟨_, _, made⟩ := bound picked
    cases made; trivial
  | counted =>
    unfold countedOr counted at picked
    obtain ⟨output, _, picked⟩ := bound picked
    obtain ⟨stop, _, picked⟩ := bound picked
    dsimp only at picked
    split at picked
    · cases picked; exact ended output _
    · obtain ⟨items, _, made⟩ := bound picked
      cases made; exact ended output _

theorem completing_fits (formed : WellFormed ctx.program s) {occurrence : Occurrence} {writes : List (String × Value)} {completion : InstanceCompletion} {plan : Plan}
    (picked : completing ctx body occurrence writes completion s = .ok plan) : plan.Fits body occurrence.scope s := by
  unfold completing at picked
  obtain ⟨⟨run, loop, index⟩, found, picked⟩ := bound picked
  obtain ⟨follows, seats, coherent, runs⟩ := located_fits formed found
  dsimp only at picked
  split at picked
  · split at picked
    · cases picked
    · exact counted_fits follows coherent runs picked
  · split at picked
    · cases completion with
      | interrupted => cases picked; trivial
      | counted => cases picked; exact ⟨follows.occurrence, seats⟩
    · exact counted_fits follows coherent runs picked

theorem leaving_fits (formed : WellFormed ctx.program s) {plan : Plan} (picked : leaving ctx body x s = .ok plan) : plan.Fits body x s := by
  unfold leaving at picked
  obtain ⟨⟨run, loop, index⟩, found, picked⟩ := bound picked
  obtain ⟨follows, _, coherent, runs⟩ := located_fits formed found
  have ended : Follows body x s (run.terminate index) := follows.after rfl rfl fun y other => endSlot_seats run coherent runs .terminated other
  dsimp only at picked
  split at picked
  · cases picked; exact ended
  · obtain ⟨items, _, made⟩ := bound picked
    cases made; exact ended

/-! ## What it does, told -/

/-- What counting the instance of `x` asks of its unit. -/
structure Counts (ctx : Ctx) (v : UnitKey) (s : State) (effect : Effect) (body : OccurrenceId) (x : ScopeOccurrenceId) : Prop where
  signals : BySignal v
  counting : Counting (conditionReads ctx) ctx.program s effect body x

theorem count_told (formed : WellFormed ctx.program s) (vacant : Vacant x s) (issuing : s.issuing = v) {effect : Effect} (does : Counts ctx v s effect body x) {E : Cell → Prop}
    (evaluated : ∀ c, E c → Kernel.Proofs.Concurrency.Equal.Read (conditionReads ctx) ctx.program v s effect c) : Told (conditionReads ctx) ctx.program v s effect (countCells v body x s E) := by
  obtain ⟨place, places, lies⟩ := does.counting.placed
  have stands : place.scope ∈ s.scopeMap := lies ▸ does.counting.stands
  have reported : ∀ {c}, Reported s c → Owns v c := fun reported => by
    rcases reported with rfl | rfl | rfl
    · exact .running
    · rw [issuing]; exact .idled
    · rw [issuing]; exact .reported
  refine ⟨fun c written => ?_, fun c read => ?_⟩
  · rcases written with (own | ⟨item, p, own, job, hit, rfl⟩ | rfl | rfl) | leaves | rfl
    · exact .own own
    · exact .stood own job hit
    · exact .counting does.counting does.signals .body
    · exact .counting does.counting does.signals .touchedBody
    · exact (vacant.leaves formed leaves).elim (fun own => .own (reported own)) (.counting does.counting does.signals)
    · exact .counting does.counting does.signals .seat
  · rcases read with (own | rfl | (read | placed) | rfl | rfl) | leaves | rfl
    · exact .own own
    · exact .clock
    · exact evaluated c read
    · exact .placed places stands (lies ▸ placed)
    · exact .counting does.counting does.signals .body
    · exact .counting does.counting does.signals .touchedBody
    · cases leaves with
      | left leaves _ => exact (vacant.leaves formed leaves).elim (fun own => .own (reported own)) (.counting does.counting does.signals)
      | above above => exact .placed places stands (lies ▸ .scope above)
      | instanceId => exact .instanceId
    · exact .counting does.counting does.signals .seat

/-- What counting an instance does: where it completed, it reads what the loop reads; it goes on with the body, alone in the instance's scope occurrence. -/
def countingEffect (ctx : Ctx) (owner : Element) (body : OccurrenceId) (x : ScopeOccurrenceId) (completed : Bool) : Effect where
  opens _ := False
  uses _ := False
  ends _ := False
  reads cell := completed = true ∧ Laws.IL.Holds (beginReads ctx.program owner) cell.2
  writes _ := False
  removes _ := False
  places := (· = ⟨x, owner.header.id⟩)
  acts := (· = body)
  sole := (· = x)

/-- **Every visit an instance completes at is charged with what the loop reads**; one that raises it away owes nothing. -/
theorem counting_sound {owner : Element} {bounded : Laws.Flow.Region → (Place → Prop) → Prop} {unit : Laws.Flow.WorkUnit} {chain : List ElementId} {completed : Bool}
    (walked : completed = true → Laws.Flow.Walked ctx.program unit (.completes owner) chain ∨ Laws.Flow.Walked ctx.program unit (.enters owner) chain) :
    Kernel.Proofs.Concurrency.Bridge.Sound ctx.program bounded (unit.account ctx.program) (countingEffect ctx owner body x completed) where
  reads cell held := by
    obtain ⟨done, held⟩ := held
    rcases walked done with walked | walked
    · refine ⟨_, ⟨_, _, walked, .inl rfl⟩, ?_⟩
      show Laws.IL.Holds (footprint ctx.program owner).reads cell.2
      unfold footprint
      exact Laws.IL.NameSet.union_holds (.inl (Laws.IL.NameSet.union_holds (.inl (Laws.IL.NameSet.union_holds (.inl held)))))
    · by_cases stops : Laws.Flow.Stops unit.walk owner
      · exact ⟨_, ⟨_, _, walked, .inl (.inl ⟨stops, rfl⟩)⟩, held⟩
      · refine ⟨_, ⟨_, _, walked, .inl (.inr ⟨stops, rfl⟩)⟩, ?_⟩
        show Laws.IL.Holds (footprint ctx.program owner).reads cell.2
        unfold footprint
        exact Laws.IL.NameSet.union_holds (.inl (Laws.IL.NameSet.union_holds (.inl (Laws.IL.NameSet.union_holds (.inl held)))))
  writes _ written := written.elim
  opens _ opened := opened.elim
  uses _ used := used.elim
  ends _ ended := ended.elim
  withdraws _ removed := removed.elim

/-- An effect that does what counting does counts, where the instance is over. -/
theorem counting_counts (vacant : Vacant x s) (signals : BySignal v) (runs : ∃ record, s.slots.multiInstanceMap[body]? = some record ∧ x.parent? = some record.scope)
    (owner : Element) (completed : Bool) : Counts ctx v s (countingEffect ctx owner body x completed) body x where
  signals := signals
  counting := by
    obtain ⟨entry, found, bare, _⟩ := vacant.entry
    exact ⟨rfl, rfl, ⟨_, rfl, rfl⟩, ⟨entry, found, bare⟩, runs, fun key item found above => absurd (atOrBelow_suffix.mpr above) (vacant.items _ _ found)⟩

/-- What a completed instance's condition reads. -/
abbrev Condition (ctx : Ctx) (owner : Element) (x : ScopeOccurrenceId) : Cell → Prop := EvalAt x (beginReads ctx.program owner)

/-- **The second half of Q3 for `instanceCompleted`.** -/
theorem instanceCompleted_held (wired : Wired ctx) {occurrence : Occurrence} {owner : Element} {loop : MultiInstance} (loops : (owner.envelope?).bind (·.multiInstance) = some loop)
    (formed : WellFormed ctx.program s) (issuing : s.issuing = v) (vacant : Vacant occurrence.scope s) (writes : List (String × Value)) (completion : InstanceCompletion) :
    Runs (Ended v occurrence.scope s) (lift (Registry.hooks.instanceCompleted ctx body occurrence writes completion)) (countCells v body occurrence.scope s (Condition ctx owner occurrence.scope)) s ∧
      (∀ effect, Counts ctx v s effect body occurrence.scope → (∀ name, Laws.IL.Holds (beginReads ctx.program owner) name → ∀ scope, effect.reads (scope, name)) →
        Told (conditionReads ctx) ctx.program v s effect (countCells v body occurrence.scope s (Condition ctx owner occurrence.scope))) ∧
      ∀ bounded unit chain, Laws.Flow.Walked ctx.program unit (.completes owner) chain ∨ Laws.Flow.Walked ctx.program unit (.enters owner) chain →
        Kernel.Proofs.Concurrency.Bridge.Sound ctx.program bounded (unit.account ctx.program) (countingEffect ctx owner body occurrence.scope true) := by
  have at_ : Ended v occurrence.scope s s := issuing ▸ .of formed vacant
  refine ⟨?_, fun effect does reads => count_told formed vacant issuing does fun c read => ?_, fun _ _ _ walked => counting_sound fun _ => walked⟩
  · rw [Laws.Registry.hooks_instanceCompleted]
    refine (runs_picked (pick := completing ctx body occurrence writes completion) (R := fun c => c = .body body ∨ Condition ctx owner occurrence.scope c) at_ (fun u _ => instanceCompleted_eq wired occurrence writes completion u)
      (fun s' _ agree => completing_seen wired occurrence writes completion (agree _ (.inl rfl)) (context_seen (begins_all loops) fun c read => agree c (.inr read)))
      fun plan picked => act_runs wired.stage.invariant formed vacant at_ (Condition ctx owner occurrence.scope) plan (completing_fits formed picked)).widen (fun c read => ?_) (fun c written => ?_) count_covers
    · rcases read with (rfl | read) | ⟨_, _, read⟩
      · exact .inl (.inr (.inr (.inr (.inl rfl))))
      · exact .inl (.inr (.inr (.inl (.inl read))))
      · exact read
    · obtain ⟨_, _, written⟩ := written; exact written
  · obtain ⟨place, places, lies⟩ := does.counting.placed
    have stands : place.scope ∈ s.scopeMap := lies ▸ does.counting.stands
    cases read with
    | clock => exact .clock
    | seen seen =>
      cases seen with
      | scope above => exact .placed places stands (lies ▸ .scope above)
      | binding above held => exact .binding places stands (lies ▸ above) (reads _ held _)

/-- **The second half of Q3 for `instanceEnded`.** An instance raised away has no condition evaluated. -/
theorem instanceEnded_held (wired : Wired ctx) {occurrence : Occurrence} (formed : WellFormed ctx.program s) (issuing : s.issuing = v) (vacant : Vacant occurrence.scope s) (owner : Element) :
    Runs (Ended v occurrence.scope s) (lift (Registry.hooks.instanceEnded ctx body occurrence)) (countCells v body occurrence.scope s fun _ => False) s ∧
      (∀ effect, Counts ctx v s effect body occurrence.scope → Told (conditionReads ctx) ctx.program v s effect (countCells v body occurrence.scope s fun _ => False)) ∧
      ∀ bounded (unit : Laws.Flow.WorkUnit), Kernel.Proofs.Concurrency.Bridge.Sound ctx.program bounded (unit.account ctx.program) (countingEffect ctx owner body occurrence.scope false) := by
  have at_ : Ended v occurrence.scope s s := issuing ▸ .of formed vacant
  refine ⟨?_, fun effect does => count_told formed vacant issuing does fun _ => False.elim, fun _ _ => counting_sound (chain := []) fun done => by cases done⟩
  rw [Laws.Registry.hooks_instanceEnded]
  refine (runs_picked (pick := leaving ctx body occurrence.scope) (R := fun c => c = .body body) at_ (fun u _ => instanceEnded_eq wired occurrence u)
    (fun s' _ agree => leaving_seen wired (agree _ rfl))
    fun plan picked => act_runs wired.stage.invariant formed vacant at_ (fun _ => False) plan (leaving_fits formed picked)).widen (fun c read => ?_) (fun c written => ?_) count_covers
  · rcases read with rfl | ⟨_, _, read⟩
    · exact .inl (.inr (.inr (.inr (.inl rfl))))
    · exact read
  · obtain ⟨_, _, written⟩ := written; exact written

end K5bCounts

#print axioms K5bCounts.instanceCompleted_held
#print axioms K5bCounts.instanceEnded_held
