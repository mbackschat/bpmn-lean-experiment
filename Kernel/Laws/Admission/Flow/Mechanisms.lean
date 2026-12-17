module

public import Kernel.Laws.Admission.Flow.Branches
import all Kernel.Admission.Flow.Concurrency

/-! # Laws of one element's fan-outs: the units an admitted program queues together are apart

One theorem per mechanism of `QueuingMechanism`, each from the mechanism's own check: the units the check compares cover the
accounts the law compares (`checkedWalk_covers`), so what `conflict` frees is apart (`conflict_free`), and so is a path
against a second occurrence of itself (`twin_free`). A check leaves a pair out where it finds a level that holds one token
at a time (`solitary_sound`), that runs once along one token's path (`runsOnce_sound`), or a thing that cannot be open
twice (`openTwice_of`); where admission excuses, the law does. -/

public section

namespace Kernel.Laws.Admission.Flow

open Kernel Kernel.Laws.IL
open Kernel.Admission.Flow (Reading Closure ancestors callers routing handler reaches mayRemove awaitsStimulus checkedWalk
  onwardVisits catchersChecked)
open Kernel.Admission.Flow.Concurrency (conflict sharedBy anchorOf branchesAgainst implicitFanOut escalationFanOut rejoinFanOut
  continuation inclusiveJoin offeredBeside signalFanOut writeFanOut compensationFanOut armingFanOut fanOutConflict
  concurrentLevel solitary runsOnce heldTwice openTwice meetsSibling againstHolders encompasses
  instanceClosure takenBy holders closedAt firstWithdrawals preempts withdrawsHostBoundary againstItself pairConflict
  joinBetween placeOf startedBy arrivesTwice contested holdsWriter recordsOnce
  resumption armedOn)
open Kernel.Admission.Flow.Level (entryBlock)

/-! ## One element's fan-outs -/

/-- What `fanOutConflict` finds nothing in, mechanism by mechanism. -/
structure FanOutsFree (reading : Reading) (program : Program) (element : Element) : Prop where
  signalled : signalFanOut reading program element = none
  escalated : escalationFanOut reading program element = none
  written : writeFanOut reading program element = none
  compensating : compensationFanOut reading program element = none
  entered : implicitFanOut reading program element = none
  armed : armingFanOut reading program element = none
  rejoined : rejoinFanOut reading program element = none

theorem fanOuts_free {reading : Reading} {program : Program} {element : Element}
    (scheduled : program.options.branchSchedule = .orderInvariant) (free : fanOutConflict reading program element = none) :
    FanOutsFree reading program element := by
  unfold Kernel.Admission.Flow.Concurrency.fanOutConflict at free
  rw [scheduled] at free
  have each := List.findSome?_eq_none_iff.mp free
  have queued : ∀ mechanism : QueuingMechanism, mechanism ≠ .split → mechanism ≠ .instances →
      Kernel.Admission.Flow.Concurrency.mechanismConflict mechanism reading program element = none := fun mechanism one two =>
    each mechanism (List.mem_filter.mpr ⟨Laws.Flow.mechanism_mem_all mechanism, beq_iff_eq.mpr (queuedAt_element one two)⟩)
  exact { signalled := queued .signalled nofun nofun, escalated := queued .escalated nofun nofun
          written := queued .writes nofun nofun, compensating := queued .compensating nofun nofun
          entered := queued .entered nofun nofun, armed := queued .armed nofun nofun, rejoined := queued .rejoined nofun nofun }

/-! ## The children a Scope's entry begins -/

/-- **The children a Scope's entry begins together are apart** where `implicitFanOut` frees them (BPMN 2.0.2 §13.3.4). -/
theorem entered_apart {reading : Reading} {program : Program} (ground : Grounded reading program)
    (admitted : Kernel.Admission.Flow.references program = []) {scope first second : Element} {header : Header}
    {payload : ScopePayload} (seated : scope ∈ program.elements) (has : scope.scope? = some (header, payload))
    (free : implicitFanOut reading program scope = none) (one : Laws.Flow.EnteredChildren program header.id first)
    (two : Laws.Flow.EnteredChildren program header.id second) (distinct : first.header.id ≠ second.header.id)
    {join : Option ElementId} (closing : Laws.Flow.EntryClosing program scope join) {left right : Laws.Flow.Account}
    (pair : Laws.Flow.PathPair program (Laws.Flow.enteredChild program header.id join first)
      (Laws.Flow.enteredChild program header.id join second) left right) : Freed program left right := by
  have same : scope.header = header := ground.headed scope seated header payload has
  unfold Kernel.Admission.Flow.Concurrency.implicitFanOut at free
  simp only [has, Option.bind_some] at free
  have ordered : ∀ {walk : Kernel.Admission.Flow.Walk} {closures : List Closure},
      Kernel.Admission.Flow.Concurrency.implicitFanOut.pairs reading program walk closures = none →
        closures.Pairwise fun own other => ∃ rest, other ∈ rest ∧ branchesAgainst reading program walk own rest = none := by
    intro walk closures
    induction closures with
    | nil => exact fun _ => .nil
    | cons own rest ih =>
      intro free
      unfold Kernel.Admission.Flow.Concurrency.implicitFanOut.pairs at free
      simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_none_iff] at free
      exact .cons (fun other inside => ⟨rest, inside, free.1⟩) (ih free.2)
  have pairs := either_of_pairwise (List.pairwise_map.mp (ordered free)) (enteredChildren_iff.mpr one) (enteredChildren_iff.mpr two)
    fun same => distinct (same ▸ rfl)
  have joins : ∀ id, (entryBlock program scope).map (·.1) = some id → join = some id := by
    intro id named
    obtain ⟨⟨_, regions⟩, found, rfl⟩ := Option.map_eq_some_iff.mp named
    cases join with
    | none => exact absurd (entryBlock_sound found) (closing _ _)
    | some closes =>
      obtain ⟨_, closes⟩ := closing
      exact congrArg some (entryBlock_unique admitted found closes)
  have missed : ∀ id, join = some id → (entryBlock program scope).map (·.1) = some id ∨
      ∃ gate ∈ program.elements, gate.header.id = id ∧ gate.gateway?.isSome = true := by
    rintro id rfl
    obtain ⟨_, _, closes⟩ := closing
    exact .inr (closesAt_gateway closes)
  have shares : ∀ id ∈ header.id :: sharedBy program (some scope) (some scope), Laws.Flow.AtOrAbove program header.id id := by
    intro id inside
    rcases List.mem_cons.mp inside with rfl | shared
    · exact .inl rfl
    · obtain ⟨element, named, encloses⟩ := (sharedBy_encloses ground.canonical ground.ended shared).1
      cases named
      exact .inr (same ▸ encloses seated)
  have follows : ∀ {child : Element}, child ∈ program.children (some header.id) →
      Follows program (Laws.Flow.enteredChild program header.id join child) _ [.enters child] := fun inside =>
    { within := stoppingAt_within (mayWait := fun _ => true) joins shares
      waits := fun _ _ _ => rfl
      started := by rintro _ rfl; exact ⟨mem_children inside, List.mem_cons_self⟩
      owned := fun _ held => List.mem_singleton.mp held ▸ .enters (mem_children inside) }
  have halts := stoppingAt_halts (reading := reading) (shared := header.id :: sharedBy program (some scope) (some scope))
    (apart := Laws.Flow.AtOrAbove program header.id) (mayWait := fun _ => true) ground.canonical ground.errors missed
  have within := stoppingAt_within (mayWait := fun _ => true) joins shares
  rcases pairs with ⟨rest, inside, free⟩ | ⟨rest, inside, free⟩
  · exact branchesAgainst_free ground free inside (follows one.1) (follows two.1) ⟨within, within⟩ (fun _ => rfl)
      ⟨halts, halts⟩ pair
  · refine (branchesAgainst_free ground free inside (follows two.1) (follows one.1) ⟨within, within⟩ (fun _ => rfl)
      ⟨halts, halts⟩ (left := right) (right := left) ?_).symm
    cases pair with
    | paths => exact .paths
    | wakes signal => exact .wakes signal

/-! ## An Escalation throw -/

/-- **An Escalation thrower's continuation and a catcher that does not interrupt it are apart** where `escalationFanOut`
frees them (BPMN 2.0.2 §10.5.1). -/
theorem escalated_apart {reading : Reading} {program : Program} (ground : Grounded reading program) {thrower : Element}
    (seated : thrower ∈ program.elements) (free : escalationFanOut reading program thrower = none)
    (escalates : Laws.Flow.Escalates thrower) {visit : Laws.Flow.Visit} (catcher : Laws.Flow.Catcher program thrower visit)
    (continues : Laws.Flow.NonInterrupting visit) :
    Freed program ((Laws.Flow.continuationOf program thrower).account program)
      ((Laws.Flow.pathOf program visit (Laws.Flow.Encloses program thrower.header.id)).account program) := by
  unfold Kernel.Admission.Flow.Concurrency.escalationFanOut at free
  simp only [ground.errors.escalates thrower escalates, Bool.not_true, Bool.false_eq_true, ite_false] at free
  split at free
  · cases free
  · rename_i caught checked
    refine conflict_free ground.canonical (List.findSome?_eq_none_iff.mp free (ofLaw visit) (List.mem_filter.mpr
      ⟨catchersChecked_sound ground.canonical ground.faithful seated checked catcher, ?_⟩)) (continuation_covers ground)
      (pathOf_covers ground (catcher_seated catcher seated) (fun _ none => none)
        (fun id element named around => Option.some.inj named ▸ around (Option.some.inj named ▸ seated)))
    cases visit with
    | fires boundary =>
      have continues : boundary.interrupting = false := continues
      simp only [ofLaw, continues, Bool.not_false]
    | enters started =>
      have quiet : reading.interrupts started = false :=
        Bool.eq_false_iff.mpr fun interrupting => continues (ground.errors.interrupts _ interrupting)
      simp only [ofLaw, quiet, Bool.not_false]
    | completes _ => exact continues.elim
    | passes _ => exact continues.elim
    | released _ => exact continues.elim

/-! ## Two joins one round fires -/

theorem inclusiveJoin_of {element : Element} (joins : Laws.Flow.InclusiveJoin element) : inclusiveJoin element = true := by
  obtain ⟨header, payload, candidates, ⟨default, gateway, kind, many⟩⟩ := joins
  simp only [Kernel.Admission.Flow.Concurrency.inclusiveJoin, gateway, Option.any_some, routing_inclusive kind,
    decide_eq_true many, Bool.and_self]

theorem offeredBeside_of {element : Element} (offered : Laws.Flow.InclusiveJoin element ∨ Laws.Flow.ParallelJoin element) :
    offeredBeside element = true := by
  unfold Kernel.Admission.Flow.Concurrency.offeredBeside
  rcases offered with inclusive | ⟨header, payload, gateway, ⟨kind, many⟩⟩
  · simp only [inclusiveJoin_of inclusive, Bool.true_or]
  · simp only [gateway, Option.any_some, routing_parallel kind, decide_eq_true many, Bool.and_self, Bool.or_true]

/-- **The continuations of two joins one round fires are apart** where `rejoinFanOut` frees them (BPMN 2.0.2 Table
13.3). -/
theorem rejoined_apart {reading : Reading} {program : Program} (ground : Grounded reading program) {first second : Element}
    (seated : second ∈ program.elements) (free : rejoinFanOut reading program first = none)
    (joins : Laws.Flow.InclusiveJoin first) (offered : Laws.Flow.InclusiveJoin second ∨ Laws.Flow.ParallelJoin second)
    (distinct : first.header.id ≠ second.header.id) :
    Freed program ((Laws.Flow.continuationOf program first).account program)
      ((Laws.Flow.continuationOf program second).account program) := by
  unfold Kernel.Admission.Flow.Concurrency.rejoinFanOut at free
  simp only [inclusiveJoin_of joins, Bool.not_true, Bool.false_eq_true, ite_false, Option.orElse_eq_orElse, Option.orElse_eq_or,
    Option.or_eq_none_iff] at free
  refine conflict_free ground.canonical (List.findSome?_eq_none_iff.mp free.1 second (List.mem_filter.mpr ⟨seated, ?_⟩))
    (continuation_covers ground) (continuation_covers ground)
  simp only [offeredBeside_of offered, Bool.true_and, bne_iff_ne, ne_eq]
  exact fun same => distinct same.symm

/-- **An Inclusive join's continuation and that of a second occurrence of the join are apart** where `rejoinFanOut` frees
them. -/
theorem rejoined_again {reading : Reading} {program : Program} (resolve : TargetsResolve program)
    (ground : Grounded reading program) {join : Element} (seated : join ∈ program.elements)
    (free : rejoinFanOut reading program join = none) (joins : Laws.Flow.InclusiveJoin join) {holder : ElementId}
    (holds : Laws.Flow.JoinHolder program join holder) :
    Freed program (Laws.Flow.joinAgain program join) (Laws.Flow.joinAgain program join) := by
  unfold Kernel.Admission.Flow.Concurrency.rejoinFanOut at free
  simp only [inclusiveJoin_of joins, Bool.not_true, Bool.false_eq_true, ite_false, Option.orElse_eq_orElse, Option.orElse_eq_or,
    Option.or_eq_none_iff] at free
  refine againstHolders_free resolve ground free.2 (pathOf_covers ground (visit := .completes join) seated (fun _ none => none)
    (fun id element named around => Option.some.inj named ▸ around (Option.some.inj named ▸ seated))) ?_ ⟨holder, holds⟩
  rintro holder ⟨around, lies, ⟨loops, rfl⟩⟩
  unfold Kernel.Admission.Flow.Concurrency.joinHolders
  have inProgram : around ∈ program.elements := by
    rcases lies with ⟨_, found⟩ | ⟨_, _, _, ⟨member, _⟩⟩
    · exact element?_mem found
    · exact member
  refine List.mem_map.mpr ⟨around, List.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
  · rcases lies with ⟨parent, found⟩ | ⟨parentless, process, located, ⟨member, calls⟩⟩
    · simp only [parent, found, Option.toList_some, List.mem_singleton]
    · simp only [parentless, located, Option.map_some, Option.getD_some]
      exact calls_callers member calls
  · refine Bool.or_eq_true_iff.mpr (loops.imp Option.isSome_iff_ne_none.mpr fun crowded => ?_)
    exact Bool.not_eq_true' _ ▸ Bool.eq_false_iff.mpr fun alone => crowded (solitary_sound ground inProgram alone)

/-! ## A parallel loop's instances -/

/-- Two instances of a body whose closure conflicts with no sibling of it are apart, where the completion condition ends
no body. -/
theorem instance_free {reading : Reading} {program : Program} (ground : Grounded reading program) {account : Laws.Flow.Account}
    {closure : Closure} {body : Element} {loop : MultiInstance} {ends : Prop}
    (quiet : (!closure.checked || closure.footprint.races closure.footprint || meetsSibling program body.header.id closure) = false)
    (covers : closure.checked = true → Covers program account closure)
    (lasts : ¬ (loop.completionCondition.isSome = true ∧ ends)) :
    Freed program (Laws.Flow.instances program body loop ends account) (Laws.Flow.instances program body loop ends account) := by
  obtain ⟨settled, meets⟩ := Bool.or_eq_false_iff.mp quiet
  obtain ⟨checked, races⟩ := Bool.or_eq_false_iff.mp settled
  have withdraws : (fun region => account.withdraws region ∨
      (loop.completionCondition.isSome = true ∧ ends ∧ region = Laws.Flow.bodyRegion body)) = account.withdraws :=
    funext fun _ => propext ⟨fun removed => removed.elim id fun ⟨conditioned, ended, _⟩ => absurd ⟨conditioned, ended⟩ lasts, .inl⟩
  have same : Laws.Flow.instances program body loop ends account =
      account.twin program (· = body.header.id) fun _ => True := by
    unfold Laws.Flow.instances
    rw [withdraws]
  rw [same]
  refine twin_free ground (covers (by simpa only [Bool.not_eq_false'] using checked)) races ?_ ?_
  · rintro _ rfl
    unfold Kernel.Admission.Flow.Concurrency.meetsSibling at meets
    exact (Bool.or_eq_false_iff.mp meets).1
  · rintro _ rfl _
    exact meets

/-- The walk of `instanceClosure`, below the Scopes and Calls around the body. -/
theorem body_within {reading : Reading} {program : Program} (ground : Grounded reading program) {body : Element}
    (seated : body ∈ program.elements) :
    WalkWithin (Laws.Flow.stoppingAt none (Laws.Flow.AtOrAbove program body.header.id))
        (Kernel.Admission.Flow.Concurrency.stoppingAt none (body.header.id :: sharedBy program (some body) (some body))) ∧
      HaltsWith reading program (Laws.Flow.stoppingAt none (Laws.Flow.AtOrAbove program body.header.id))
        (Kernel.Admission.Flow.Concurrency.stoppingAt none (body.header.id :: sharedBy program (some body) (some body))) := by
  refine ⟨stoppingAt_within (fun _ none => none) fun id inside => ?_,
    stoppingAt_halts ground.canonical ground.errors fun _ none => nomatch none⟩
  rcases List.mem_cons.mp inside with rfl | shared
  · exact .inl rfl
  · obtain ⟨element, named, encloses⟩ := (sharedBy_encloses ground.canonical ground.ended shared).1
    cases named
    exact .inr (encloses seated)

/-- The children a body's instance begins, as `instanceClosure` walks them. -/
theorem body_follows {reading : Reading} {program : Program} (ground : Grounded reading program) {body : Element}
    (seated : body ∈ program.elements) :
    Follows program (Laws.Flow.enteredFrom program body.header.id)
      (Kernel.Admission.Flow.Concurrency.stoppingAt none (body.header.id :: sharedBy program (some body) (some body)))
      ((program.enteredChildren body.header.id).map .enters) where
  within := (body_within ground seated).1
  waits _ _ _ := rfl
  started := by
    rintro _ ⟨child, entered, rfl⟩
    exact ⟨mem_children entered.1, List.mem_map.mpr ⟨child, enteredChildren_iff.mpr entered, rfl⟩⟩
  owned visit inside := by
    obtain ⟨child, held, rfl⟩ := List.mem_map.mp inside
    exact .enters (mem_children (enteredChildren_iff.mp held).1)

/-- What a broadcast of `signal` resumes of a unit, one batch of its checked closure's resumptions follows, and took no
more than the law says. -/
theorem broadcast_follows {reading : Reading} {program : Program} (ground : Grounded reading program)
    {unit : Laws.Flow.WorkUnit} {walk : Kernel.Admission.Flow.Walk} {begun : List Kernel.Admission.Flow.Visit}
    (follows : Follows program unit walk begun) (waits : ∀ element, walk.mayWait element = true)
    (halts : HaltsWith reading program unit.walk walk) (checked : (checkedWalk reading program walk begun).checked = true)
    {signal : SignalTrigger} (some_ : ¬ ∀ visit, ¬ (Laws.Flow.wake program unit signal).start visit) :
    ∃ batch ∈ Kernel.Admission.Flow.broadcasts program (checkedWalk reading program walk begun).wakes,
      Follows program (Laws.Flow.wake program unit signal) walk batch.2 ∧
        ∀ id ∈ takenBy reading program (some batch.1), Laws.Flow.Taken program signal (.subscriptions id) := by
  obtain ⟨one, woken, subscription, ⟨caught, _, signals, same⟩⟩ := Classical.not_forall_not.mp some_
  have listed := (wakes_listed ground follows checked halts woken).2
  obtain ⟨batch, batched, inside, alike⟩ := broadcasts_covers (program := program) listed ⟨subscription, caught, signals⟩
  have equal := Laws.Flow.sameSignal_equivalence program
  refine ⟨batch, batched, ⟨follows.within, fun element _ _ => waits element, ?_, fun visit inside =>
    checkedWalk_wakes follows.owned visit (broadcasts_within batched visit inside)⟩,
    fun _ => takenBy_taken (equal.trans alike (equal.symm same))⟩
  rintro visit ⟨woken', subscription', caught', ⟨_, signals', same'⟩⟩
  obtain ⟨seated, member⟩ := wakes_listed ground follows checked halts woken'
  exact ⟨seated, broadcasts_closed batched inside ⟨subscription, caught, signals⟩ member ⟨subscription', caught', signals'⟩
    (equal.trans (equal.symm same) same')⟩

/-- A unit a token of which may end, a closure the checker accepted says so. -/
theorem ended_of {reading : Reading} {program : Program} (ground : Grounded reading program) {unit : Laws.Flow.WorkUnit}
    {walk : Kernel.Admission.Flow.Walk} {begun : List Kernel.Admission.Flow.Visit} (follows : Follows program unit walk begun)
    (ends : Laws.Flow.Ends program unit) :
    (!(checkedWalk reading program walk begun).checked || (checkedWalk reading program walk begun).ends) = true := by
  cases checked : (checkedWalk reading program walk begun).checked with
  | false => rfl
  | true => exact checkedWalk_ends ground follows checked ends

/-- A Sub-Process instance that may complete in the closure beginning it, or in one a broadcast resumes it in,
`instanceClosure` says so. -/
theorem instance_completes {reading : Reading} {program : Program} (ground : Grounded reading program) {body : Element}
    (seated : body ∈ program.elements) {header : Header} {payload : ScopePayload} (typed : body.scope? = some (header, payload))
    (ends : Laws.Flow.Ends program (Laws.Flow.enteredFrom program header.id) ∨
      ∃ signal, Laws.Flow.Ends program (Laws.Flow.wake program (Laws.Flow.enteredFrom program header.id) signal)) :
    (instanceClosure reading program body).completes = true := by
  cases ground.headed body seated header payload typed
  have follows := body_follows ground seated
  unfold Kernel.Admission.Flow.Concurrency.instanceClosure
  simp only [typed]
  refine Bool.or_eq_true_iff.mpr ?_
  rcases ends with ends | ⟨signal, ends⟩
  · exact .inl (ended_of ground follows ends)
  · cases checked : (checkedWalk reading program (Kernel.Admission.Flow.Concurrency.stoppingAt none
        (body.header.id :: sharedBy program (some body) (some body)))
        ((program.enteredChildren body.header.id).map .enters)).checked with
    | false => exact .inl rfl
    | true =>
      have some_ : ¬ ∀ visit, ¬ (Laws.Flow.wake program (Laws.Flow.enteredFrom program body.header.id) signal).start visit :=
        fun idle => by
          obtain ⟨_, ⟨_, reached⟩, _⟩ := ends
          exact idle_still idle reached
      obtain ⟨batch, batched, follows', _⟩ := broadcast_follows ground follows (fun _ => rfl) (body_within ground seated).2 checked some_
      exact .inr (List.any_eq_true.mpr ⟨_, List.mem_map.mpr ⟨batch, batched, rfl⟩, ended_of ground follows' ends⟩)

/-- **A parallel body's instances are apart** where `instanceClosure` finds no race, in the closure that begins them and in
the one a broadcast resumes them in (BPMN 2.0.2 §13.3.7). -/
theorem instances_apart {reading : Reading} {program : Program} (ground : Grounded reading program) {body : Element}
    (seated : body ∈ program.elements) {loop : MultiInstance} (quiet : (instanceClosure reading program body).races = false)
    (lasts : ¬ (loop.completionCondition.isSome = true ∧ (instanceClosure reading program body).completes = true))
    {left right : Laws.Flow.Account} (pair : Laws.Flow.InstancePair program body loop left right) : Freed program left right := by
  have within := (body_within ground seated).1
  cases typed : body.scope? with
  | none =>
    unfold Kernel.Admission.Flow.Concurrency.instanceClosure at quiet lasts
    cases pair with
    | entered has => rw [typed] at has; cases has
    | woken has => rw [typed] at has; cases has
    | task _ runs =>
      have waits : awaitsStimulus body = false := Bool.eq_false_iff.mpr fun waits => runs (awaitsStimulus_iff.mp waits)
      simp only [typed, waits, Bool.false_eq_true, ite_false, and_true] at quiet lasts
      obtain ⟨settled, meets⟩ := Bool.or_eq_false_iff.mp quiet
      refine instance_free ground (closure := { checkedWalk reading program _ _ with
          footprint := (Kernel.Admission.Flow.contribution reading program body).footprint
          withdraws := (Kernel.Admission.Flow.contribution reading program body).withdraws ++ _ }) quiet (fun checked => ?_)
        fun ⟨conditioned, _⟩ => lasts conditioned
      have covers := checkedWalk_covers ground (unit := { walk := Laws.Flow.stoppingAt none (Laws.Flow.AtOrAbove program body.header.id)
                                                          start := fun visit => Laws.Flow.CalledEntry program body visit ∨
                                                            Laws.Flow.Beyond program body visit })
        { within, waits := fun _ _ _ => rfl
          started := fun visit begins => by
            rcases begins with entry | beside
            · exact ⟨calledEntry_seated entry, List.mem_append_left _ (calledEntry_mem entry)⟩
            · exact ⟨beyondAlong_seated (chain := []) seated (beside.imp (And.imp_right .blind) (⟨rfl, ·⟩)), List.mem_append_right _ (beyond_of ground seated beside)⟩
          owned := fun visit inside => (List.mem_append.mp inside).elim (calledEntry_own visit) (beyond_own seated visit) }
        checked
      exact {
        footprint := fun _ same => by cases same; rw [contribution_run ground.faithful]; exact ⟨.refl _, .refl _⟩
        withdraws := fun region removed => by
          rcases removed with unhandled | beside
          · obtain ⟨withdrawal, inside, same⟩ := unhandled_counted ground seated unhandled
            exact ⟨withdrawal, List.mem_append_left _ inside, same⟩
          · obtain ⟨withdrawal, inside, same⟩ := covers.withdraws region beside
            exact ⟨withdrawal, List.mem_append_right _ inside, same⟩
        exposed := covers.exposed
        uses := covers.uses
        opened := covers.opened
        recorded := covers.recorded
        ended := covers.ended
        kept := covers.kept }
  | some found =>
    obtain ⟨header, payload⟩ := found
    cases ground.headed body seated header payload typed
    have follows := body_follows ground seated
    have completes := instance_completes ground seated typed
    unfold Kernel.Admission.Flow.Concurrency.instanceClosure at quiet
    simp only [typed] at quiet
    obtain ⟨began, resumed⟩ := Bool.or_eq_false_iff.mp quiet
    cases pair with
    | task bare => rw [typed] at bare; cases bare
    | entered has made =>
      cases typed.symm.trans has
      rw [made]
      exact instance_free ground began (checkedWalk_covers ground follows) fun ⟨conditioned, ends⟩ =>
        lasts ⟨conditioned, completes (.inl ends)⟩
    | @woken _ _ signal unit _ has woken made =>
      cases typed.symm.trans has
      subst woken
      rw [made]
      have lasts' : ¬ (loop.completionCondition.isSome = true ∧
          Laws.Flow.Ends program (Laws.Flow.wake program (Laws.Flow.enteredFrom program body.header.id) signal)) :=
        fun ⟨conditioned, ends⟩ => lasts ⟨conditioned, completes (.inr ⟨signal, ends⟩)⟩
      by_cases idle : ∀ visit, ¬ (Laws.Flow.wake program (Laws.Flow.enteredFrom program body.header.id) signal).start visit
      · refine instance_free ground (closure := { checked := true }) ?_ (fun _ => idle_covers idle) lasts'
        simp only [Bool.not_true, empty_races, Kernel.Admission.Flow.Concurrency.meetsSibling, List.any_nil, Bool.or_self]
      obtain ⟨batch, batched, follows', took⟩ := broadcast_follows ground follows (fun _ => rfl) (body_within ground seated).2
        ((Bool.not_eq_false' _).mp (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp began).1).1) idle
      rw [List.any_map] at resumed
      exact instance_free ground (Bool.eq_false_iff.mpr (List.any_eq_false.mp resumed batch batched))
        (fun checked => startedBy_covers took (checkedWalk_covers ground follows' checked)) lasts'

/-! ## The handlers one throw begins -/

/-- What `flowReaches` finds, a path of the law leads to from one of its sources. -/
theorem flowReaches_path {program : Program} {sources : List ElementId} {target : ElementId}
    (found : flowReaches program sources target = true) : ∃ source ∈ sources, Laws.Flow.TransitPath program source target := by
  have steps : ∀ {id : ElementId} {flow : FlowId}, flow ∈ flowsFrom program id → Laws.Flow.StepsOn program id flow := by
    intro id flow leaves
    unfold flowsFrom at leaves
    cases located : program.element? id with
    | some element =>
      rw [located] at leaves
      exact .inl ⟨element, located, mem_onward_iff.mp leaves⟩
    | none =>
      rw [located] at leaves
      cases held : program.boundary? id with
      | none => rw [held] at leaves; cases leaves
      | some pair => rw [held] at leaves; exact .inr ⟨located, pair.1, pair.2, held, leaves⟩
  obtain ⟨_, _, ⟨source, listed, extends_⟩, ⟨leaves, leads⟩⟩ := flowReaches_from
    (reached := fun id => ∃ source ∈ sources, ∀ target, Laws.Flow.TransitPath program id target →
      Laws.Flow.TransitPath program source target)
    (fun source listed => ⟨source, listed, fun _ => id⟩)
    (fun _ _ _ ⟨source, listed, extends_⟩ leaves leads passes => ⟨source, listed, fun target path =>
      extends_ target (.through (steps leaves) leads (transits_element passes) path)⟩) found
  exact ⟨source, listed, extends_ target (.direct (steps leaves) leads)⟩

/-- A subject the law says may complete twice in one closure, `completesTwice` finds. -/
theorem completesTwice_of {reading : Reading} {program : Program} (resolve : TargetsResolve program)
    (ground : Grounded reading program) {subject : ElementId} (twice : Laws.Flow.CompletesTwice program subject) :
    (program.element? subject).any (Kernel.Admission.Flow.Concurrency.completesTwice reading program) = true := by
  obtain ⟨element, located, either⟩ := twice
  have seated := element?_mem located
  rw [located, Option.any_some]
  unfold Kernel.Admission.Flow.Concurrency.completesTwice
  refine Bool.or_eq_true_iff.mpr (either.imp (fun ⟨runs, crowded⟩ => ?_) fun ⟨header, payload, loop, ⟨typed, looped, ends⟩⟩ => ?_)
  · rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true']
    exact ⟨Bool.eq_false_iff.mpr fun waits => runs (awaitsStimulus_iff.mp waits),
      Bool.eq_false_iff.mpr fun once => crowded (runsOnce_sound resolve ground seated once)⟩
  · simp only [typed, looped, Option.isSome_some, Bool.true_and]
    exact instance_completes ground seated typed ends

/-- A unit and the run of one element beside it, that run's uses without those `outside` leaves to it: the closure that adds
the run's contribution covers both. -/
theorem ran_covers {reading : Reading} {program : Program} (ground : Grounded reading program) {unit : Laws.Flow.WorkUnit}
    {walk : Kernel.Admission.Flow.Walk} {begun : List Kernel.Admission.Flow.Visit} (follows : Follows program unit walk begun)
    (checked : (checkedWalk reading program walk begun).checked = true) {element : Element} (seated : element ∈ program.elements)
    {runs : Prop} {own : Laws.Flow.Use → Prop} {kept : Kernel.Admission.Flow.Use → Bool}
    (leaves : ∀ used use, (useOf use).thing = used.thing → own used → kept use = true)
    {account : Laws.Flow.Account} {closure : Closure}
    (made : account =
      { unit.account program with
        footprint := fun found => (unit.account program).footprint found ∨ (runs ∧ found = Laws.Flow.runFootprint program element)
        withdraws := fun region => (unit.account program).withdraws region ∨ (runs ∧ Laws.Flow.Unhandled program element region)
        opens := fun thing => (unit.account program).opens thing ∨
          (runs ∧ ∃ id, thing = .records id ∧ Laws.Flow.Records program element id)
        uses := fun used => Laws.Flow.Uses program (fun other => Laws.Flow.Acts program unit other ∨ (runs ∧ other = element))
          (fun names => Laws.Flow.Writing program unit names ∨
            (runs ∧ names = (Laws.Flow.runFootprint program element).writes)) used ∧ own used
        ends := fun thing => (unit.account program).ends thing ∨
          (runs ∧ thing = .subscriptions element.header.id ∧ element.envelope?.isSome = true)
        exposed := fun id => (∃ other, other.header.id = id ∧ Laws.Flow.Shared program unit (.enters other)) ∨
          ∃ used, (Laws.Flow.Uses program (fun other => Laws.Flow.Acts program unit other ∨ (runs ∧ other = element))
            (fun names => Laws.Flow.Writing program unit names ∨
              (runs ∧ names = (Laws.Flow.runFootprint program element).writes)) used ∧ own used) ∧ used.thing.host = id })
    (counted : closure =
      { checkedWalk reading program walk begun with
        footprint := (checkedWalk reading program walk begun).footprint.union
          (Kernel.Admission.Flow.contribution reading program element).footprint
        completed := element.header.id :: (checkedWalk reading program walk begun).completed
        withdraws := (Kernel.Admission.Flow.contribution reading program element).withdraws ++
          (checkedWalk reading program walk begun).withdraws
        uses := (Kernel.Admission.Flow.usesOf reading program
          (element.header.id :: (checkedWalk reading program walk begun).completed)
          ((checkedWalk reading program walk begun).footprint.union
            (Kernel.Admission.Flow.contribution reading program element).footprint).writes).filter kept }) :
    Covers program account closure := by
  subst made counted
  have covers := checkedWalk_covers ground follows checked
  have ran {other : Element} (act : Laws.Flow.Acts program unit other ∨ (runs ∧ other = element)) :
      other ∈ program.elements ∧
        other.header.id ∈ element.header.id :: (checkedWalk reading program walk begun).completed := by
    rcases act with act | ⟨_, rfl⟩
    · obtain ⟨inside, done⟩ := acts_counted ground follows checked act
      exact ⟨inside, List.mem_cons_of_mem _ done⟩
    · exact ⟨seated, List.mem_cons_self⟩
  have uses {used : Laws.Flow.Use} (uses : Laws.Flow.Uses program (fun other => Laws.Flow.Acts program unit other ∨ (runs ∧ other = element))
      (fun names => Laws.Flow.Writing program unit names ∨
        (runs ∧ names = (Laws.Flow.runFootprint program element).writes)) used) (owned : own used) :
      ∃ use ∈ (Kernel.Admission.Flow.usesOf reading program
          (element.header.id :: (checkedWalk reading program walk begun).completed)
          ((checkedWalk reading program walk begun).footprint.union
            (Kernel.Admission.Flow.contribution reading program element).footprint).writes).filter kept,
        (useOf use).thing = used.thing ∧ (useOf use).named = used.named ∧ (used.takes = true → use.takes = true) := by
    obtain ⟨use, listed, thing, rest⟩ := usesOf_sound ground.faithful routing_waits
      (completed := element.header.id :: (checkedWalk reading program walk begun).completed)
      (written := ((checkedWalk reading program walk begun).footprint.union
        (Kernel.Admission.Flow.contribution reading program element).footprint).writes)
      (fun other act => ⟨ground.canonical.element other (ran act).1, (ran act).2⟩)
      (by
        rintro names (⟨visit, chain, found, ⟨reached, account, rfl⟩⟩ | ⟨_, rfl⟩)
        · exact (footprint_covered ground follows checked reached account).2.trans (footprint_left _ _).2
        · rw [← contribution_run ground.faithful]
          exact (footprint_right _ _).2)
      (fun other found act _ handles => handlersOf_of ground (ran act).1 handles) uses
    exact ⟨use, List.mem_filter.mpr ⟨listed, leaves used use thing owned⟩, thing, rest⟩
  exact {
    footprint := fun found printed => by
      rcases printed with printed | ⟨_, rfl⟩
      · obtain ⟨reads, writes⟩ := covers.footprint found printed
        exact ⟨reads.trans (footprint_left _ _).1, writes.trans (footprint_left _ _).2⟩
      · rw [← contribution_run ground.faithful]
        exact footprint_right _ _
    withdraws := fun region removed => by
      rcases removed with removed | ⟨_, unhandled⟩
      · obtain ⟨withdrawal, inside, same⟩ := covers.withdraws region removed
        exact ⟨withdrawal, List.mem_append_right _ inside, same⟩
      · obtain ⟨withdrawal, inside, same⟩ := unhandled_counted ground seated unhandled
        exact ⟨withdrawal, List.mem_append_left _ inside, same⟩
    exposed := fun id exposed => by
      rcases exposed with ⟨other, rfl, shared⟩ | ⟨used, ⟨acted, owned⟩, rfl⟩
      · exact .inl (shared_counted ground follows checked shared)
      · obtain ⟨use, inside, thing, _⟩ := uses acted owned
        refine .inr ⟨use, inside, ?_⟩
        rw [← thing]
        simp only [useOf]
        split <;> rfl
    uses := fun _ ⟨acted, owned⟩ => uses acted owned
    opened := fun id opens => covers.opened id (opens.resolve_right fun ⟨_, _, same, _⟩ => nomatch same)
    recorded := fun id opens => by
      rcases opens with ⟨other, act, records⟩ | ⟨runs, _, same, records⟩
      · exact ⟨other.header.id, (ran (.inl act)).2, records⟩
      · cases same
        exact ⟨element.header.id, List.mem_cons_self, records⟩
    ended := fun id ends => by
      rcases ends with ends | ⟨_, same, hosts⟩
      · obtain ⟨done, hosts⟩ := covers.ended id ends
        exact ⟨List.mem_cons_of_mem _ done, hosts⟩
      · cases same
        exact ⟨List.mem_cons_self, by simp only [ground.canonical.element element seated, Option.any_some, hosts]⟩
    kept := fun id ends => ends.elim (covers.kept id) fun ⟨_, same, _⟩ => nomatch same }

/-- The run of one handler, `compensationFanOut`'s unit covers. -/
theorem handler_covers {reading : Reading} {program : Program} (ground : Grounded reading program) {element : Element}
    (seated : element ∈ program.elements) {begun : Closure}
    (made : begun = checkedWalk reading program (Kernel.Admission.Flow.Concurrency.stoppingAt (some element.header.id)
      (element.header.id :: sharedBy program (some element) (some element))) [.enters element])
    (checked : begun.checked = true) :
    Covers program (Laws.Flow.handlerAccount program element)
      (if awaitsStimulus element then begun
      else
        { begun with
          footprint := begun.footprint.union (Kernel.Admission.Flow.contribution reading program element).footprint
          completed := element.header.id :: begun.completed
          withdraws := (Kernel.Admission.Flow.contribution reading program element).withdraws ++ begun.withdraws
          uses := (Kernel.Admission.Flow.usesOf reading program (element.header.id :: begun.completed)
              (begun.footprint.union (Kernel.Admission.Flow.contribution reading program element).footprint).writes).filter fun use =>
            !(use.tag == .compensates && (Kernel.Admission.Flow.subjectsOf program element).any (encompasses program · use.id)) }) := by
  subst made
  have follows : Follows program { walk := Laws.Flow.stoppingAt (some element.header.id) (Laws.Flow.AtOrAbove program element.header.id)
                                   start := (· = .enters element) }
      (Kernel.Admission.Flow.Concurrency.stoppingAt (some element.header.id)
        (element.header.id :: sharedBy program (some element) (some element))) [.enters element] :=
    { within := stoppingAt_within (fun _ => id) fun id inside => by
        rcases List.mem_cons.mp inside with rfl | shared
        · exact .inl rfl
        · obtain ⟨other, named, encloses⟩ := (sharedBy_encloses ground.canonical ground.ended shared).1
          cases named
          exact .inr (encloses seated)
      waits := fun _ _ _ => rfl
      started := by rintro _ rfl; exact ⟨seated, List.mem_cons_self⟩
      owned := fun _ inside => List.mem_singleton.mp inside ▸ .enters seated }
  have covers := checkedWalk_covers ground follows checked
  split
  · rename_i waits
    have idle : ¬ ¬ Laws.Flow.AwaitsStimulus element := fun runs => runs (awaitsStimulus_iff.mp waits)
    have own : ∀ used, (Laws.Flow.handlerAccount program element).uses used →
        (Laws.Flow.WorkUnit.uses program { walk := Laws.Flow.stoppingAt (some element.header.id) (Laws.Flow.AtOrAbove program element.header.id)
                                           start := (· = .enters element) }) used := fun used ⟨uses, _⟩ => by
      cases uses with
      | signals act caught anchored takes => exact .signals (act.resolve_right fun runs => idle runs.1) caught anchored takes
      | writes wrote some_ caught truth anchored takes =>
        exact .writes (wrote.resolve_right fun runs => idle runs.1) some_ caught truth anchored takes
      | compensates act compensated => exact .compensates (act.resolve_right fun runs => idle runs.1) compensated
    exact {
      footprint := fun found printed => covers.footprint found (printed.resolve_right fun runs => idle runs.1)
      withdraws := fun region removed => covers.withdraws region (removed.resolve_right fun runs => idle runs.1)
      exposed := fun id exposed => covers.exposed id (exposed.imp (fun begins => begins) fun ⟨used, uses, same⟩ =>
        ⟨used, own used uses, same⟩)
      uses := fun used uses => covers.uses used (own used uses)
      opened := fun id opens => covers.opened id (opens.resolve_right fun runs => idle runs.1)
      recorded := fun id opens => covers.recorded id (opens.resolve_right fun runs => idle runs.1)
      ended := fun id ends => covers.ended id (ends.resolve_right fun runs => idle runs.1)
      kept := fun id ends => covers.kept id (ends.resolve_right fun runs => idle runs.1) }
  · refine ran_covers ground follows checked seated (runs := ¬ Laws.Flow.AwaitsStimulus element) ?_ rfl rfl
    intro used use thing outside
    refine Bool.not_eq_true' _ ▸ Bool.eq_false_iff.mpr fun kept => ?_
    obtain ⟨compensates, within⟩ := Bool.and_eq_true_iff.mp kept
    obtain ⟨subject, names, around⟩ := List.any_eq_true.mp within
    refine outside use.id subject ?_ (subjectsOf_subject names) (removes_of_may ground.canonical ground.ended around)
    rw [← thing]
    simp only [useOf, beq_iff_eq.mp compensates, ite_true]

/-- Two distinct subjects a handler names, or one that may complete twice, `handlesTwice` finds. -/
theorem handlesTwice_of {reading : Reading} {program : Program} (resolve : TargetsResolve program)
    (ground : Grounded reading program) {handler : Element}
    (twice : (∃ subject, Laws.Flow.SubjectOf program handler subject ∧ ∃ other, Laws.Flow.SubjectOf program handler other ∧ subject ≠ other) ∨
      ∃ subject, Laws.Flow.SubjectOf program handler subject ∧ Laws.Flow.CompletesTwice program subject) :
    Kernel.Admission.Flow.Concurrency.handlesTwice reading program handler = true := by
  unfold Kernel.Admission.Flow.Concurrency.handlesTwice
  rw [Bool.or_eq_true]
  rcases twice with ⟨subject, one, other, ⟨two, distinct⟩⟩ | ⟨subject, one, twice⟩
  · have first := List.mem_eraseDups.mpr (subjectsOf_mem one)
    have second := List.mem_eraseDups.mpr (subjectsOf_mem two)
    refine .inl (decide_eq_true ?_)
    cases listed : (Kernel.Admission.Flow.subjectsOf program handler).eraseDups with
    | nil => rw [listed] at first; cases first
    | cons head rest =>
      cases rest with
      | nil =>
        rw [listed] at first second
        exact absurd ((List.mem_singleton.mp first).trans (List.mem_singleton.mp second).symm) distinct
      | cons _ _ => simp only [List.length_cons]; omega
  · exact .inr (List.any_eq_true.mpr ⟨subject, subjectsOf_mem one, completesTwice_of resolve ground twice⟩)

/-- Two subjects `joined` orders, the law orders: from a boundary Event of the first, or because the second follows it. -/
theorem joined_ordered {reading : Reading} {program : Program} (resolve : TargetsResolve program)
    (ground : Grounded reading program) {first second : ElementId}
    (joined : (flowReaches program ((((program.element? first).bind (·.envelope?)).map (·.boundaries.map (·.id))).getD []) second ||
      (flowReaches program [first] second && (flowReaches program [second] first ||
        (!reaches program [second] first && (program.element? first).any (runsOnce reading program))))) = true) :
    Laws.Flow.BoundaryLeads program first second ∨ Laws.Flow.Follows program first second := by
  have from_ : ∀ {source target : ElementId}, flowReaches program [source] target = true → Laws.Flow.TransitPath program source target :=
    fun found => by
      obtain ⟨_, listed, path⟩ := flowReaches_path found
      exact List.mem_singleton.mp listed ▸ path
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at joined
  rcases joined with bounded | ⟨leads, back⟩
  · obtain ⟨source, listed, path⟩ := flowReaches_path bounded
    cases located : program.element? first with
    | none => rw [located] at listed; cases listed
    | some host =>
      cases has : host.envelope? with
      | none => simp only [located, Option.bind_some, has, Option.map_none, Option.getD_none] at listed; cases listed
      | some envelope =>
        simp only [located, Option.bind_some, has, Option.map_some, Option.getD_some] at listed
        obtain ⟨boundary, inside, rfl⟩ := List.mem_map.mp listed
        exact .inl ⟨host, envelope, boundary, located, has, inside, path⟩
  · refine .inr ⟨from_ leads, back.imp from_ fun ⟨never, once⟩ => ?_⟩
    obtain ⟨element, located, once⟩ := (Option.any_eq_true _ _).mp once
    have stays : ¬ Laws.Flow.Goes program second first := fun goes => by
      rw [reaches_of resolve List.mem_cons_self goes] at never
      cases never
    exact ⟨stays, element, located, runsOnce_sound resolve ground (element?_mem located) once⟩

/-- Two handlers whose subjects `compensationFanOut` orders, pair by pair, the law orders. -/
theorem handlers_ordered {reading : Reading} {program : Program} (resolve : TargetsResolve program)
    (ground : Grounded reading program) {left right : Element} {joined : ElementId → ElementId → Bool}
    (joins : ∀ first second, joined first second = true →
      Laws.Flow.BoundaryLeads program first second ∨ Laws.Flow.Follows program first second)
    (ordered : ((Kernel.Admission.Flow.subjectsOf program left).all fun first =>
      (Kernel.Admission.Flow.subjectsOf program right).all fun second =>
        (first == second && !(program.element? first).any (Kernel.Admission.Flow.Concurrency.completesTwice reading program)) ||
          joined first second || joined second first) = true) : Laws.Flow.Ordered program left right := by
  intro first second one two
  have each := List.all_eq_true.mp (List.all_eq_true.mp ordered first (subjectsOf_mem one)) second (subjectsOf_mem two)
  rcases Bool.or_eq_true_iff.mp each with each | back
  · rcases Bool.or_eq_true_iff.mp each with same | forth
    · obtain ⟨same, once⟩ := Bool.and_eq_true_iff.mp same
      exact .inl ⟨beq_iff_eq.mp same, fun twice => by rw [completesTwice_of resolve ground twice] at once; cases once⟩
    · exact .inr ((joins _ _ forth).elim .inl fun follows => .inr (.inr (.inl follows)))
  · exact .inr ((joins _ _ back).elim (fun leads => .inr (.inl leads)) fun follows => .inr (.inr (.inr follows)))

theorem ordered_symm {program : Program} {left right : Element} (ordered : Laws.Flow.Ordered program left right) :
    Laws.Flow.Ordered program right left := by
  intro first second one two
  rcases ordered second first two one with ⟨rfl, once⟩ | one | two | three | four
  · exact .inl ⟨rfl, once⟩
  · exact .inr (.inr (.inl one))
  · exact .inr (.inl two)
  · exact .inr (.inr (.inr (.inr three)))
  · exact .inr (.inr (.inr (.inl four)))

/-- What `compensationFanOut` compares: every two handlers of its list it leaves unordered, and each that runs twice and is
unordered against itself. -/
private theorem handlerPairs_free {reading : Reading} {program : Program} {unit : Element → Closure} {ordered : Element → Element → Bool} :
    ∀ {list : List Element}, Kernel.Admission.Flow.Concurrency.compensationFanOut.pairs reading program unit ordered list = none →
      (list.Pairwise fun own other => ordered own other = false → conflict program (unit own) (unit other) = none) ∧
        ∀ own ∈ list, Kernel.Admission.Flow.Concurrency.handlesTwice reading program own = true → ordered own own = false →
          conflict program (unit own) (unit own) = none
  | [], _ => ⟨.nil, fun _ inside => nomatch inside⟩
  | own :: rest, free => by
    unfold Kernel.Admission.Flow.Concurrency.compensationFanOut.pairs at free
    simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_none_iff, List.findSome?_eq_none_iff, List.mem_filter,
      List.mem_append, Bool.not_eq_true'] at free
    obtain ⟨against, later⟩ := free
    obtain ⟨between, itself⟩ := handlerPairs_free later
    refine ⟨.cons (fun other inside unordered => against other ⟨.inr inside, unordered⟩) between, fun other inside twice unordered => ?_⟩
    rcases List.mem_cons.mp inside with rfl | inside
    · exact against other ⟨.inl (by rw [ite_eq_left twice]; exact List.mem_cons_self), unordered⟩
    · exact itself other inside twice unordered

/-- **The handlers one Compensation throw or Cancel End begins together are apart** where `compensationFanOut` frees them
(BPMN 2.0.2 §13.5.5). -/
theorem compensating_apart {reading : Reading} {program : Program} (resolve : TargetsResolve program)
    (ground : Grounded reading program) {thrower first second : Element} (seated : thrower ∈ program.elements)
    (free : compensationFanOut reading program thrower = none) (compensates : Laws.Flow.Compensates thrower)
    (one : Laws.Flow.HandlersOf program thrower first) (two : Laws.Flow.HandlersOf program thrower second)
    (twice : Laws.Flow.TwoRuns program first second) (unordered : ¬ Laws.Flow.Ordered program first second) :
    Freed program (Laws.Flow.handlerAccount program first) (Laws.Flow.handlerAccount program second) := by
  unfold Kernel.Admission.Flow.Concurrency.compensationFanOut at free
  simp only [ground.faithful.compensates thrower compensates, Bool.not_true, Bool.false_eq_true, ite_false] at free
  obtain ⟨between, itself⟩ := handlerPairs_free free
  have listed : ∀ {handler : Element}, Laws.Flow.HandlersOf program thrower handler →
      handler ∈ Kernel.Admission.Flow.handlersOf reading program thrower := fun holds => handlersOf_of ground seated holds
  have joins := fun first second => joined_ordered resolve ground (first := first) (second := second)
  by_cases same : first.header.id = second.header.id
  · obtain ⟨rfl, again⟩ := twice.resolve_left fun distinct => distinct same
    have covers := handler_covers ground (handlersOf_seated one) rfl
    exact conflict_free ground.canonical (itself first (listed one) (handlesTwice_of resolve ground again)
      (Bool.eq_false_iff.mpr fun ordered => unordered (handlers_ordered resolve ground joins ordered)))
      (fun checked => covers (by split at checked <;> exact checked)) fun checked => covers (by split at checked <;> exact checked)
  · have ours := handler_covers ground (handlersOf_seated one) rfl
    have theirs := handler_covers ground (handlersOf_seated two) rfl
    rcases either_of_pairwise between (listed one) (listed two) fun equal => same (equal ▸ rfl) with free | free
    · exact conflict_free ground.canonical
        (free (Bool.eq_false_iff.mpr fun ordered => unordered (handlers_ordered resolve ground joins ordered)))
        (fun checked => ours (by split at checked <;> exact checked)) fun checked => theirs (by split at checked <;> exact checked)
    · exact (conflict_free ground.canonical
        (free (Bool.eq_false_iff.mpr fun ordered => unordered (ordered_symm (handlers_ordered resolve ground joins ordered))))
        (fun checked => theirs (by split at checked <;> exact checked))
        fun checked => ours (by split at checked <;> exact checked)).symm

/-! ## A Signal throw -/

/-- What admission says the throw of `thrower` took, the law does. -/
theorem thrown_took {reading : Reading} {program : Program} {thrower : Element} :
    ∀ id ∈ takenBy reading program (Kernel.Admission.Flow.thrownSignal thrower),
      Laws.Flow.TakenBy program thrower (.subscriptions id) := by
  intro id inside
  cases thrown : Kernel.Admission.Flow.thrownSignal thrower with
  | none => rw [thrown] at inside; cases inside
  | some signal =>
    rw [thrown] at inside
    obtain ⟨own, throws, signals⟩ := thrownSignal_iff.mp thrown
    exact ⟨own, signal, throws, signals, takenBy_taken ((Laws.Flow.sameSignal_equivalence program).refl signal) inside⟩

private theorem signalPairs_free {reading : Reading} {program : Program} {taken : List ElementId} :
    ∀ {wakes : List Kernel.Admission.Flow.Visit},
      Kernel.Admission.Flow.Concurrency.signalFanOut.pairs reading program taken wakes = none →
      wakes.Pairwise fun visit other => withdrawsHostBoundary reading program visit other = false ∧
        withdrawsHostBoundary reading program other visit = false ∧ pairConflict reading program visit other taken = none
  | [], _ => .nil
  | visit :: rest, free => by
    unfold Kernel.Admission.Flow.Concurrency.signalFanOut.pairs at free
    simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_none_iff] at free
    refine .cons (fun other inside => ?_) (signalPairs_free free.2)
    have each := List.findSome?_eq_none_iff.mp free.1 other inside
    split at each
    · cases each
    · rename_i quiet
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at quiet
      exact ⟨quiet.1, quiet.2, each⟩

/-- **The units one Signal throw starts are apart** where `signalFanOut` frees them, and none of its resumptions withdraws
a boundary another fires (BPMN 2.0.2 §10.5.1). -/
theorem signalled_apart {reading : Reading} {program : Program} (ground : Grounded reading program) (placed : Placed program)
    {thrower : Element} (seated : thrower ∈ program.elements) (free : signalFanOut reading program thrower = none) :
    (∀ {left right : Laws.Flow.Account}, Laws.Flow.SignalPair program thrower left right → Freed program left right) ∧
      ∀ visit other, Laws.Flow.SignalWake program thrower visit → Laws.Flow.SignalWake program thrower other →
        ¬ Laws.Flow.WithdrawsBoundary program visit other := by
  have listed : ∀ {visit : Laws.Flow.Visit}, Laws.Flow.SignalWake program thrower visit → Seated program visit ∧
      ofLaw visit ∈ (Kernel.Admission.Flow.signalsCaught program thrower).filter (!closedAt reading program thrower ·) := by
    intro visit wakes
    obtain ⟨caught, open_⟩ := wakes
    have seated' : Seated program visit := by
      obtain ⟨_, _, _, ⟨_, catching⟩⟩ := caught
      exact programCatching_seated catching
    exact ⟨seated', List.mem_filter.mpr ⟨signalsCaught_mem caught,
      Bool.not_eq_true' _ ▸ Bool.eq_false_iff.mpr fun closed => open_ (closedAt_sound ground seated seated' closed)⟩⟩
  unfold Kernel.Admission.Flow.Concurrency.signalFanOut at free
  dsimp only at free
  have clear : ∀ {visit : Laws.Flow.Visit}, Laws.Flow.SignalWake program thrower visit → _ := fun wakes => by
    have inside := (listed wakes).2
    split at free
    · rename_i empty
      rw [List.isEmpty_iff.mp empty] at inside
      cases inside
    · split at free
      · cases free
      · exact free
  have parts : ∀ {visit : Laws.Flow.Visit}, Laws.Flow.SignalWake program thrower visit → _ ∧ _ ∧ _ := fun wakes => by
    have all := clear wakes
    simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_none_iff] at all
    exact all
  have pairs : ∀ {visit other : Laws.Flow.Visit}, Laws.Flow.SignalWake program thrower visit →
      Laws.Flow.SignalWake program thrower other → visit ≠ other → _ := fun one two distinct =>
    either_of_pairwise (signalPairs_free (parts one).2.1) (listed one).2 (listed two).2 fun same => distinct (ofLaw_injective same)
  refine ⟨fun pair => ?_, fun visit other one two withdraws => ?_⟩
  · cases pair with
    | @continuation visit wakes continues =>
      have each := List.findSome?_eq_none_iff.mp (parts wakes).1 (ofLaw visit) (List.mem_filter.mpr ⟨(listed wakes).2,
        Bool.not_eq_true' _ ▸ Bool.eq_false_iff.mpr fun first => continues (preempts_sound ground first)⟩)
      exact conflict_free ground.canonical each (fun checked => startedBy_covers thrown_took (continuation_covers ground checked))
        (fun checked => startedBy_covers thrown_took (pathOf_covers ground (listed wakes).1 (fun _ none => none)
          (fun id element named around => Option.some.inj named ▸ around (Option.some.inj named ▸ seated)) checked))
    | resumed one two distinct parted =>
      rcases pairs one two distinct with ⟨_, _, free⟩ | ⟨_, _, free⟩
      · exact rivals_free ground placed (listed one).1 (listed two).1 thrown_took free parted
      · exact (rivals_free ground placed (listed two).1 (listed one).1 thrown_took free (parted_symm parted)).symm
    | @itself visit holder wakes holds =>
      exact (itself_free ground placed (listed wakes).1 thrown_took
        (List.findSome?_eq_none_iff.mp (parts wakes).2.2 (ofLaw visit) (listed wakes).2)).1 holder holds
    | @together visit wakes twice =>
      exact (itself_free ground placed (listed wakes).1 thrown_took
        (List.findSome?_eq_none_iff.mp (parts wakes).2.2 (ofLaw visit) (listed wakes).2)).2 twice
  · have found := withdrawsHostBoundary_of ground withdraws
    have distinct : visit ≠ other := by
      rintro rfl
      cases visit <;> exact withdraws.elim
    rcases pairs one two distinct with ⟨quiet, _⟩ | ⟨_, quiet, _⟩
    · rw [found] at quiet; cases quiet
    · rw [found] at quiet; cases quiet

/-! ## What one write wakes -/

/-- **What follows an element's completion, `resumption` covers**, with the tokens of its own way on or by signal alone:
the former covers the latter too. -/
theorem resumption_covers {reading : Reading} {program : Program} (resolve : TargetsResolve program)
    (ground : Grounded reading program) {element : Element} (seated : element ∈ program.elements) {alone signals : Bool}
    (wider : signals = true → alone = true) (checked : (resumption reading program element signals).checked = true) :
    Covers program ((Laws.Flow.resumptionOf program element alone).account program) (resumption reading program element signals) := by
  unfold Kernel.Admission.Flow.Concurrency.resumption at checked ⊢
  have queued : ∀ {visit : Laws.Flow.Visit}, Laws.Flow.QueuedBeside program element visit →
      Seated program visit ∧ ofLaw visit ∈ Kernel.Admission.Flow.queuedBeside reading program element := by
    intro visit queued
    rw [queuedBeside_eq]
    rcases queued with beyond | ⟨loops, rfl⟩
    · exact ⟨beyond.elim (fun raised => catcher_seated raised.2 seated) fun besides =>
        beyondAlong_seated (chain := []) (tag := []) seated (.inr ⟨rfl, besides⟩), List.mem_append_left _ (beyond_of ground seated beyond)⟩
    · refine ⟨seated, List.mem_append_right _ ?_⟩
      rw [ite_eq_left (Option.isSome_iff_ne_none.mpr loops)]
      exact List.mem_cons_self
  have onward : ∀ {law : Laws.Flow.Walk} {walk : Kernel.Admission.Flow.Walk}, WalkWithin law walk → ∀ {visit : Laws.Flow.Visit},
      Laws.Flow.OnwardVisit program law element visit →
        Seated program visit ∧ ofLaw visit ∈ onwardVisits reading program walk element := by
    intro law walk within visit goes
    refine ⟨onwardAlong_seated (.blind goes), onward_sound ground.faithful ?_⟩
    cases goes with
    | next continues => exact .next continues
    | parent ascends ends quiet named into found => exact .parent (within.ascends.symm.trans ascends) ends quiet named (within.into _ into) found
    | caller ascends ends quiet top located seated calls into =>
      exact .caller (within.ascends.symm.trans ascends) ends quiet top located seated calls (within.into _ into)
  have owned : ∀ {walk : Kernel.Admission.Flow.Walk}, ∀ visit ∈
      (if (signals && ((element.envelope?).bind (·.multiInstance)).isNone) = true then []
        else onwardVisits reading program walk element) ++ Kernel.Admission.Flow.queuedBeside reading program element,
        Owned program visit := by
    intro walk visit inside
    rcases List.mem_append.mp inside with tokens | signalled
    · split at tokens
      · cases tokens
      · exact onwardVisits_own visit tokens
    · rw [queuedBeside_eq] at signalled
      rcases List.mem_append.mp signalled with beyond | loop
      · exact beyond_own seated visit beyond
      · split at loop
        · exact List.mem_singleton.mp loop ▸ .enters seated
        · cases loop
  have covers : ∀ {walk : Kernel.Admission.Flow.Walk}, WalkWithin (Laws.Flow.resumptionOf program element alone).walk walk →
      (∀ element, walk.mayWait element = true) → ∀ {tokens : List Kernel.Admission.Flow.Visit},
      tokens = (if (signals && ((element.envelope?).bind (·.multiInstance)).isNone) = true then []
        else onwardVisits reading program walk element) →
      (checkedWalk reading program walk (tokens ++ Kernel.Admission.Flow.queuedBeside reading program element)).checked = true →
      Covers program ((Laws.Flow.resumptionOf program element alone).account program)
        (checkedWalk reading program walk (tokens ++ Kernel.Admission.Flow.queuedBeside reading program element)) := by
    rintro walk within waits _ rfl checked
    refine checkedWalk_covers ground ⟨within, fun element _ _ => waits element, fun visit begins => ?_, owned⟩ checked
    rcases begins with beside | ⟨goes, onwards⟩
    · exact ⟨(queued beside).1, List.mem_append_right _ (queued beside).2⟩
    · have listed := onward within onwards
      refine ⟨listed.1, List.mem_append_left _ ?_⟩
      rw [ite_eq_right fun both => ?_]
      · exact listed.2
      · obtain ⟨signalled, single⟩ := Bool.and_eq_true_iff.mp both
        rcases goes with off | loops
        · rw [wider signalled] at off; cases off
        · exact loops (Option.isNone_iff_eq_none.mp single)
  have sound := handlesOnce_sound resolve ground (element := element)
  dsimp only at checked sound ⊢
  generalize ((if handler reading element = true then (Kernel.Admission.Flow.subjectsOf program element).eraseDups
    else []).length == 1 && (if handler reading element = true then (Kernel.Admission.Flow.subjectsOf program element).eraseDups
    else []).all fun subject => (program.element? subject).any (recordsOnce reading program)) = once at checked sound ⊢
  cases once with
  | false =>
    exact covers ⟨fun _ stops => .inr (awaitsStimulus_iff.mp stops), rfl, fun _ _ => rfl⟩ (fun _ => rfl) rfl checked
  | true =>
    exact covers ⟨fun _ stops => (Bool.or_eq_true_iff.mp stops).imp (fun same => ⟨sound rfl, beq_iff_eq.mp same⟩)
      awaitsStimulus_iff.mp, rfl, fun _ into => bne_iff_ne.mpr (into (sound rfl))⟩ (fun _ => rfl) rfl checked

/-- **What one write wakes is apart** from what follows its writer, from each other and from itself, where `writeFanOut`
frees it (BPMN 2.0.2 Tables 10.89 and 10.90, §10.4.2). -/
theorem written_apart {reading : Reading} {program : Program} (ground : Grounded reading program) (placed : Placed program)
    {writer : Element} (seated : writer ∈ program.elements) (free : writeFanOut reading program writer = none)
    {left right : Laws.Flow.Account} (pair : Laws.Flow.WritePair program writer left right) : Freed program left right := by
  have resolve := references_resolve placed.admitted
  unfold Kernel.Admission.Flow.Concurrency.writeFanOut at free
  simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_none_iff, contribution_run ground.faithful] at free
  obtain ⟨own, fired, rivals⟩ := free
  have resumes : ∀ {written : NameSet} {visit : Laws.Flow.Visit}, Laws.Flow.WriteWakes program written visit →
      ¬ Laws.Flow.ClosedRelease program writer visit → Seated program visit ∧
        ofLaw visit ∈ (Kernel.Admission.Flow.writeWakes program written).filter fun visit => match visit with
          | .released held => !(closedAt reading program writer visit || holdsWriter reading program writer held)
          | _ => true := by
    intro written visit wakes open_
    obtain ⟨seated', listed⟩ := writeWakes_mem ground.canonical wakes
    refine ⟨seated', List.mem_filter.mpr ⟨listed, ?_⟩⟩
    cases visit with
    | released held =>
      exact Bool.not_eq_true' _ ▸ Bool.eq_false_iff.mpr fun closed => open_ (closedRelease_sound ground seated seated' closed)
    | enters _ => rfl
    | completes _ => rfl
    | fires _ => rfl
    | passes _ => rfl
  have path : ∀ {visit : Laws.Flow.Visit}, Seated program visit →
      (Kernel.Admission.Flow.Concurrency.pathOf reading program (ofLaw visit) (some writer)).checked = true →
      Covers program (Laws.Flow.wakePath program writer visit)
        (Kernel.Admission.Flow.Concurrency.pathOf reading program (ofLaw visit) (some writer)) := fun seated' =>
    pathOf_covers ground seated' (fun _ none => none)
      (fun id element named around => Option.some.inj named ▸ around (Option.some.inj named ▸ seated))
  have writes := fun {visit : Laws.Flow.Visit}
      (named : (Laws.Flow.Written program writer).names ≠ [] ∨ (Laws.Flow.Written program writer).all = true)
      (wakes : Laws.Flow.WriteWakes program (Laws.Flow.Written program writer) visit)
      (open_ : ¬ Laws.Flow.ClosedRelease program writer visit) =>
    List.findSome?_eq_none_iff.mp ((ite_eq_right (by
        simp only [Bool.and_eq_true, Bool.not_eq_true', not_and, Bool.not_eq_false, List.isEmpty_iff]
        exact fun empty => named.resolve_left fun some_ => some_ empty)).symm.trans own)
      _ (List.mem_map.mpr ⟨_, (resumes wakes open_).2, rfl⟩)
  cases pair with
  | @continuation visit named wakes open_ continues =>
    have free := writes named wakes open_
    split at free
    · rename_i first
      exact absurd (preempts_sound ground first) continues
    · exact conflict_free ground.canonical (Option.or_eq_none_iff.mp free).1
        (resumption_covers resolve ground seated fun off => nomatch off) (path (resumes wakes open_).1)
  | @signals visit named wakes open_ _ =>
    have free := writes named wakes open_
    split at free
    · exact conflict_free ground.canonical free (resumption_covers resolve ground seated id) (path (resumes wakes open_).1)
    · exact conflict_free ground.canonical (Option.or_eq_none_iff.mp free).1
        (resumption_covers resolve ground seated fun off => nomatch off) (path (resumes wakes open_).1)
  | @inside visit header payload subscription named wakes open_ continues has starts =>
    have free := writes named wakes open_
    have same : writer.header = header := ground.headed writer seated header payload has
    split at free
    · rename_i first
      exact absurd (preempts_sound ground first) continues
    · have free := (Option.or_eq_none_iff.mp free).2
      simp only [has, Option.bind_some, starts, Option.isSome_some, ite_true, Option.map_some, Option.getD_some, ← same] at free
      exact same ▸ conflict_free ground.canonical free (checkedWalk_covers ground (body_follows ground seated))
        (path (resumes wakes open_).1)
  | @fired envelope boundary visit has inside writes wakes open_ =>
    have free := List.findSome?_eq_none_iff.mp fired boundary (by simpa only [has, Option.map_some, Option.getD_some] using inside)
    rw [ground.faithful.boundaryWrites, ite_eq_right (by simpa only [List.isEmpty_iff] using writes)] at free
    have free := List.findSome?_eq_none_iff.mp free _ (List.mem_map.mpr ⟨_, (resumes wakes open_).2, rfl⟩)
    refine conflict_free ground.canonical free (checkedWalk_covers ground ⟨⟨fun _ stops => awaitsStimulus_iff.mp stops, rfl,
      fun _ _ => rfl⟩, fun _ _ _ => rfl, ?_, fun visit inside => ?_⟩) (path (resumes wakes open_).1)
    · rintro _ ⟨flow, target, out, ⟨targets, rfl⟩⟩
      exact ⟨targets_seated targets, List.mem_map.mpr ⟨target, targets_mem out targets, rfl⟩⟩
    · obtain ⟨target, listed, rfl⟩ := List.mem_map.mp inside
      exact .enters (flowTargets_own target listed)
  | @itself visit holder owns holds =>
    obtain ⟨seated', listed⟩ := owns_mem ground.canonical seated owns
    exact (itself_free ground placed seated' (held := []) (fun _ inside => nomatch inside)
      (Option.or_eq_none_iff.mp (List.findSome?_eq_none_iff.mp rivals _ listed)).1).1 holder holds
  | @together visit owns twice =>
    obtain ⟨seated', listed⟩ := owns_mem ground.canonical seated owns
    exact (itself_free ground placed seated' (held := []) (fun _ inside => nomatch inside)
      (Option.or_eq_none_iff.mp (List.findSome?_eq_none_iff.mp rivals _ listed)).1).2 twice
  | @rivals visit other join owns wakes together open_ parted =>
    obtain ⟨seated', listed⟩ := owns_mem ground.canonical seated owns
    obtain ⟨seated'', listed'⟩ := wakeable_mem ground.canonical wakes
    have free := List.findSome?_eq_none_iff.mp (Option.or_eq_none_iff.mp (List.findSome?_eq_none_iff.mp rivals _ listed)).2
      (ofLaw other) (List.mem_filter.mpr ⟨listed', ?_⟩)
    · have apart := rivals_free ground placed seated' seated'' (held := []) (taken := fun _ => False) (fun _ inside => nomatch inside) free parted
      rwa [startedBy_nothing, startedBy_nothing] at apart
    · simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq]
      refine ⟨⟨fun same => together.1 (ofLaw_injective (owned_unique ground.canonical ⟨visit, rfl, seated'⟩ seated'' same)),
        Bool.eq_false_iff.mpr fun contest => together.2 (contested_sound ground seated' seated'' contest)⟩,
        Bool.eq_false_iff.mpr fun apart => open_ (pendingApart_sound resolve ground seated' seated'' apart)⟩

/-! ## What one arming finds true -/

/-- The level an entry opens is a Scope's children or a Call's. -/
theorem opensLevel_cases {program : Program} {element : Element} {level : List Element}
    (opens : Laws.Flow.OpensLevel program element level) :
    (∃ header payload, element.scope? = some (header, payload) ∧ level = program.children (some header.id)) ∨
      (element.scope? = none ∧ Laws.Flow.CalledLevel program element level) := by
  rcases opens with scoped_ | ⟨header, payload, work, ⟨process, has, call, ⟨bound, rfl⟩⟩⟩
  · exact .inl scoped_
  · refine .inr ⟨?_, work, by simp only [has, Option.bind_some, call], process, bound, rfl⟩
    exact scope?_of_activity has

theorem calledLevel_opens {program : Program} {element : Element} {level : List Element}
    (called : Laws.Flow.CalledLevel program element level) : Laws.Flow.OpensLevel program element level := by
  obtain ⟨work, call, process, ⟨bound, rfl⟩⟩ := called
  obtain ⟨⟨header, payload⟩, has, call⟩ := Option.bind_eq_some_iff.mp call
  exact .inr ⟨header, payload, work, process, has, call, bound, rfl⟩

private theorem rootStart_iff {program : Program} {element : Element} :
    (element.start?.isSome && element.header.parent.isNone && !program.inCalledProcess element.header.id) = true ↔
      Laws.Flow.RootStart program element := by
  simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none, Laws.Flow.RootStart, and_assoc]

/-- What the law says an entry begins beside its arming, `armedOn` lists, and nothing else. -/
theorem opening_iff {program : Program} {element child : Element} : Laws.Flow.Opening program element child ↔ child ∈ (armedOn program element).2 := by
  unfold Kernel.Admission.Flow.Concurrency.armedOn
  constructor
  · intro opens
    cases opens with
    | child has entered => simpa only [has] using enteredChildren_iff.mpr entered
    | called opens inside starts plain =>
      rcases opensLevel_cases opens with ⟨header, payload, has, rfl⟩ | ⟨none, called⟩
      · simp only [has]
        exact enteredChildren_iff.mpr ⟨inside, .inl (Option.isSome_iff_exists.mpr ⟨_, starts⟩)⟩
      · have unrooted : ¬ Laws.Flow.RootStart program element := by
          rintro ⟨begins, _⟩
          obtain ⟨_, call, _⟩ := called
          rw [(activity?_of_start begins).1] at call
          cases call
        simp only [none, ite_eq_right (fun root => unrooted (rootStart_iff.mp root))]
        exact calledStarts_iff.mpr ⟨_, called, inside, _, _, starts, plain⟩
    | root root =>
      rw [scope?_of_start root.1]
      simp only [ite_eq_left (rootStart_iff.mpr root), List.mem_singleton]
  · intro inside
    split at inside
    · rename_i header payload has
      exact .child has (enteredChildren_iff.mp inside)
    · split at inside
      · rename_i root
        cases List.mem_singleton.mp inside
        exact .root (rootStart_iff.mp root)
      · obtain ⟨level, called, held, ⟨_, _, starts, plain⟩⟩ := calledStarts_iff.mp inside
        exact .called (calledLevel_opens called) held starts plain

theorem opening_seated {program : Program} {element child : Element} (seated : element ∈ program.elements)
    (opens : Laws.Flow.Opening program element child) : child ∈ program.elements := by
  cases opens with
  | child _ entered => exact mem_children entered.1
  | called opens inside _ _ =>
    rcases opens with ⟨_, _, _, rfl⟩ | ⟨_, _, _, ⟨_, _, _, ⟨_, rfl⟩⟩⟩
    · exact mem_children inside
    · exact mem_processChildren inside
  | root _ => exact seated

/-- A Conditional resumption the law says an entry arms, `armedOn` lists. -/
theorem armed_mem {program : Program} {element : Element} (seated : element ∈ program.elements) {visit : Laws.Flow.Visit}
    (armed : Laws.Flow.Armed program element visit) : Seated program visit ∧ ofLaw visit ∈ (armedOn program element).1 := by
  unfold Kernel.Admission.Flow.Concurrency.armedOn
  have listed : ∀ {envelope : Envelope} {boundary : Boundary}, element.envelope? = some envelope → boundary ∈ envelope.boundaries →
      Laws.Flow.Conditional boundary.subscription → ofLaw (.fires boundary) ∈
        (((element.envelope?.map (·.boundaries)).getD []).filter (Kernel.Admission.Flow.conditional ·.subscription)).map
          Kernel.Admission.Flow.Visit.fires := fun has inside picked =>
    List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨by simpa only [has, Option.map_some, Option.getD_some] using inside,
      conditional_of picked⟩, rfl⟩
  have starts : ∀ {level : List Element} {start : Element} {subscription : Subscription}, start ∈ level →
      Laws.Flow.EventSubProcessStart start subscription → Laws.Flow.Conditional subscription → ofLaw (.enters start) ∈
        (Kernel.Admission.Flow.startingSubProcesses level Kernel.Admission.Flow.conditional).map Kernel.Admission.Flow.Visit.enters :=
    fun inside starting picked => List.mem_map.mpr ⟨_, startingSubProcesses_mem inside starting (conditional_of picked), rfl⟩
  cases armed with
  | boundary has inside picked =>
    refine ⟨⟨element, seated, _, has, inside⟩, ?_⟩
    split
    · exact List.mem_append_left _ (listed has inside picked)
    · split
      · rename_i root
        rw [(activity?_of_start (rootStart_iff.mp root).1).2] at has
        cases has
      · exact List.mem_append_left _ (listed has inside picked)
  | start opens inside starting picked =>
    rcases opensLevel_cases opens with ⟨header, payload, has, rfl⟩ | ⟨none, called⟩
    · refine ⟨mem_children inside, ?_⟩
      rw [has]
      exact List.mem_append_right _ (starts inside starting picked)
    · have unrooted : ¬ Laws.Flow.RootStart program element := by
        rintro ⟨begins, _⟩
        obtain ⟨_, call, _⟩ := called
        rw [(activity?_of_start begins).1] at call
        cases call
      refine ⟨?_, ?_⟩
      · obtain ⟨_, _, _, ⟨_, rfl⟩⟩ := called
        exact mem_processChildren inside
      · simp only [none, ite_eq_right (fun root => unrooted (rootStart_iff.mp root))]
        exact List.mem_append_right _ (starts (calledLevel_mem called inside) starting picked)
  | root root inside starting picked =>
    refine ⟨mem_siblings inside, ?_⟩
    rw [scope?_of_start root.1]
    simp only [ite_eq_left (rootStart_iff.mpr root)]
    exact starts inside starting picked

private theorem armedRivals_free {reading : Reading} {program : Program} :
    ∀ {fired : List Kernel.Admission.Flow.Visit}, Kernel.Admission.Flow.Concurrency.armingFanOut.rivals reading program fired = none →
      fired.Pairwise fun visit other => contested reading program visit other = false →
        pairConflict reading program visit other [] = none
  | [], _ => .nil
  | visit :: rest, free => by
    unfold Kernel.Admission.Flow.Concurrency.armingFanOut.rivals at free
    simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_none_iff] at free
    exact .cons (fun other inside quiet => List.findSome?_eq_none_iff.mp free.1 other (List.mem_filter.mpr ⟨inside, by rw [quiet]; rfl⟩))
      (armedRivals_free free.2)

/-- **What one arming finds true is apart** from what the entry that armed it begins and from each other, where
`armingFanOut` frees it (BPMN 2.0.2 §13.4.4). -/
theorem armed_apart {reading : Reading} {program : Program} (ground : Grounded reading program) (placed : Placed program)
    {element : Element} (seated : element ∈ program.elements) (free : armingFanOut reading program element = none)
    {left right : Laws.Flow.Account} (pair : Laws.Flow.ArmPair program element left right) : Freed program left right := by
  unfold Kernel.Admission.Flow.Concurrency.armingFanOut at free
  dsimp only at free
  simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_none_iff] at free
  obtain ⟨entry, rivals⟩ := free
  cases pair with
  | @entry visit armed keeps =>
    obtain ⟨seated', listed⟩ := armed_mem seated armed
    have begins : (armedOn program element).2 = [] ↔ ∀ child, ¬ Laws.Flow.Opening program element child :=
      ⟨fun empty child opens => (by rw [opening_iff, empty] at opens; cases opens), fun none_ =>
        List.eq_nil_iff_forall_not_mem.mpr fun child inside => none_ child (opening_iff.mpr inside)⟩
    have opened : ∀ {child : Element}, Laws.Flow.Opening program element child → child ∈ program.elements ∧
        Kernel.Admission.Flow.Visit.enters child ∈ (armedOn program element).2.map Kernel.Admission.Flow.Visit.enters :=
      fun opens => ⟨opening_seated seated opens, List.mem_map.mpr ⟨_, opening_iff.mp opens, rfl⟩⟩
    have owned : ∀ visit ∈ (armedOn program element).2.map Kernel.Admission.Flow.Visit.enters, Owned program visit := by
      intro visit inside
      obtain ⟨child, held, rfl⟩ := List.mem_map.mp inside
      exact .enters (opening_seated seated (opening_iff.mpr held))
    have each := List.findSome?_eq_none_iff.mp entry (ofLaw visit) (List.mem_filter.mpr ⟨listed, ?_⟩)
    · cases visit with
      | fires boundary =>
        refine conflict_free ground.canonical each (pathOf_covers ground seated' (fun _ none => none)
          fun id found named around => Option.some.inj named ▸ around (Option.some.inj named ▸ seated)) ?_
        refine checkedWalk_covers ground ⟨stoppingAt_within (mayWait := fun _ => true) (fun _ none => none) fun id inside => ?_,
          fun _ _ _ => rfl, fun visit starts => ?_, fun visit inside => ?_⟩
        · obtain ⟨found, named, encloses⟩ := (sharedBy_encloses ground.canonical ground.ended inside).1
          exact Option.some.inj named ▸ encloses (Option.some.inj named ▸ seated)
        · rcases starts with ⟨child, opens, rfl⟩ | ⟨ends, rfl⟩
          · exact ⟨(opened opens).1, List.mem_append_left _ (opened opens).2⟩
          · refine ⟨seated, List.mem_append_right _ ?_⟩
            rw [ite_eq_left (Bool.or_eq_true_iff.mpr (ends.imp (runsThrough_of ground.faithful) fun ⟨runs, quiet⟩ => ?_))]
            · exact List.mem_cons_self
            · rw [begins.mpr quiet, List.isEmpty_nil, Bool.true_and, Bool.not_eq_true']
              exact Bool.eq_false_iff.mpr fun waits => runs (awaitsStimulus_iff.mp waits)
        · rcases List.mem_append.mp inside with begun | ends
          · exact owned visit begun
          · split at ends
            · exact List.mem_singleton.mp ends ▸ .completes seated
            · cases ends
      | enters start =>
        refine conflict_free ground.canonical each (pathOf_covers ground seated' (fun _ none => none) fun id found named around => ?_) ?_
        · cases listing : (armedOn program element).2 with
          | nil =>
            rw [listing] at named
            cases named
            exact .inr ⟨begins.mp listing, around seated⟩
          | cons child rest =>
            rw [listing] at named
            have opens : Laws.Flow.Opening program element child := opening_iff.mpr (listing ▸ List.mem_cons_self)
            cases named
            exact .inl ⟨child, opens, around (opened opens).1⟩
        · refine checkedWalk_covers ground ⟨(body_within ground seated).1, fun _ _ _ => rfl, ?_, owned⟩
          rintro _ ⟨child, opens, rfl⟩
          exact opened opens
      | completes _ => cases armed
      | passes _ => cases armed
      | released _ => cases armed
    · refine Bool.not_eq_true' _ ▸ Bool.eq_false_iff.mpr fun cleared => keeps ?_
      obtain ⟨withdrawal, listed, all⟩ := List.any_eq_true.mp cleared
      refine ⟨regionOf withdrawal, firstWithdrawals_sound ground listed, fun child opens => ?_, fun quiet => ?_⟩
      · rw [ite_eq_right (fun empty => begins.mp (List.isEmpty_iff.mp empty) child opens)] at all
        exact (firstRemoves_sound ground listed (List.all_eq_true.mp all _ (List.mem_map.mpr ⟨child, opening_iff.mp opens, rfl⟩))).2
      · rw [ite_eq_left (List.isEmpty_iff.mpr (begins.mpr quiet))] at all
        exact (firstRemoves_sound ground listed (List.all_eq_true.mp all _ List.mem_cons_self)).2
  | @rivals visit other join armed armed' distinct open_ parted =>
    obtain ⟨seated', listed⟩ := armed_mem seated armed
    obtain ⟨seated'', listed'⟩ := armed_mem seated armed'
    rcases either_of_pairwise (armedRivals_free rivals) listed listed' fun same => distinct (ofLaw_injective same) with free | free
    · have apart := rivals_free ground placed seated' seated'' (held := []) (taken := fun _ => False) (fun _ inside => nomatch inside)
        (free (Bool.eq_false_iff.mpr fun contest => open_ (contested_sound ground seated' seated'' contest))) parted
      rwa [startedBy_nothing, startedBy_nothing] at apart
    · have apart := rivals_free ground placed seated'' seated' (held := []) (taken := fun _ => False) (fun _ inside => nomatch inside)
        (free (Bool.eq_false_iff.mpr fun contest => open_ (contested_symm (contested_sound ground seated'' seated' contest))))
        (parted_symm parted)
      rw [startedBy_nothing, startedBy_nothing] at apart
      exact apart.symm

end Kernel.Laws.Admission.Flow
