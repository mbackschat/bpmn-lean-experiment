module

public import Kernel.Laws.Admission.Flow.Branches
public import Kernel.Laws.Admission.Flow.Crossing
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
  joinBetween placeOf startedBy arrivesTwice)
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

theorem Freed.symm {program : Program} {left right : Laws.Flow.Account} (freed : Freed program left right) :
    Freed program right left :=
  ⟨fun ⟨own, other, printed, ⟨printed', races⟩⟩ => freed.1 ⟨other, own, printed', printed, races_symm races⟩,
    freed.2.2, freed.2.1⟩

/-- Two distinct members of a list whose earlier members stand in a relation to its later ones stand in it one way. -/
theorem either_of_pairwise {α : Type} {related : α → α → Prop} :
    ∀ {list : List α}, list.Pairwise related → ∀ {first second : α}, first ∈ list → second ∈ list → first ≠ second →
      related first second ∨ related second first
  | [], _, _, _, inside, _, _ => absurd inside List.not_mem_nil
  | _ :: _, ordered, _, _, one, two, distinct => by
    obtain ⟨before, later⟩ := List.pairwise_cons.mp ordered
    rcases List.mem_cons.mp one with rfl | first <;> rcases List.mem_cons.mp two with rfl | second
    · exact absurd rfl distinct
    · exact .inl (before _ second)
    · exact .inr (before _ first)
    · exact either_of_pairwise later first second distinct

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

/-! ## What follows an element, and the path of one visit -/

/-- What a token leaving an element runs next, `continuation` covers. -/
theorem continuation_covers {reading : Reading} {program : Program} (ground : Grounded reading program) {element : Element}
    (checked : (continuation reading program element).checked = true) :
    Covers program ((Laws.Flow.continuationOf program element).account program) (continuation reading program element) := by
  refine checkedWalk_covers ground ?_ checked
  refine ⟨⟨fun _ stopped => awaitsStimulus_iff.mp stopped, rfl, fun _ _ => rfl⟩, fun _ _ _ => rfl, fun visit begins => ?_,
    fun visit inside => ?_⟩
  · refine ⟨onwardAlong_seated (.blind begins), onward_sound ground.faithful ?_⟩
    cases begins with
    | next continues => exact .next continues
    | parent ascends ends quiet named into found => exact .parent ascends ends quiet named rfl found
    | caller ascends ends quiet top located seated calls into => exact .caller ascends ends quiet top located seated calls rfl
  · exact onwardVisits_own visit inside

/-- What `anchorOf` finds, the law says the visit hangs on. -/
theorem anchorOf_anchor {program : Program} {visit : Laws.Flow.Visit} (seated : Seated program visit) {anchor : Element}
    (found : anchorOf program (ofLaw visit) = some anchor) :
    Laws.Flow.AnchorOf program visit anchor ∧ anchor ∈ program.elements := by
  cases visit with
  | completes caught => cases found; exact ⟨rfl, seated⟩
  | fires boundary =>
    obtain ⟨⟨host, record⟩, located, rfl⟩ := Option.map_eq_some_iff.mp found
    exact ⟨⟨record, located⟩, (boundary?_declared located).1⟩
  | enters started => cases found; exact ⟨rfl, seated⟩
  | passes _ => cases found
  | released held => cases found; exact ⟨rfl, seated⟩

/-- The path of one resumption beside a unit the elements `other` enclose, `pathOf` covers. -/
theorem pathOf_covers {reading : Reading} {program : Program} (ground : Grounded reading program) {visit : Laws.Flow.Visit}
    (seated : Seated program visit) {beside : Option Element} {other : ElementId → Prop} {join joined : Option ElementId}
    (joins : ∀ id, joined = some id → join = some id)
    (others : ∀ id element, beside = some element → (element ∈ program.elements → Laws.Flow.Encloses program element.header.id id) →
      other id)
    (checked : (Kernel.Admission.Flow.Concurrency.pathOf reading program (ofLaw visit) beside joined).checked = true) :
    Covers program ((Laws.Flow.pathOf program visit other join).account program)
      (Kernel.Admission.Flow.Concurrency.pathOf reading program (ofLaw visit) beside joined) := by
  refine checkedWalk_covers ground ⟨stoppingAt_within (mayWait := fun _ => true) joins fun id inside => ?_, fun _ _ _ => rfl, ?_, ?_⟩
    checked
  · obtain ⟨⟨anchor, found, encloses⟩, element, named, around⟩ := sharedBy_encloses ground.canonical ground.ended inside
    obtain ⟨anchored, held⟩ := anchorOf_anchor seated found
    exact ⟨⟨anchor, anchored, encloses held⟩, others id element named around⟩
  · rintro _ rfl
    exact ⟨seated, List.mem_cons_self⟩
  · exact fun _ inside => List.mem_singleton.mp inside ▸ ⟨visit, rfl, seated⟩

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

/-! ## A resumption beside its thrower, a rival and itself -/

theorem ofLaw_injective {visit other : Laws.Flow.Visit} (same : ofLaw visit = ofLaw other) : visit = other := by
  cases visit <;> cases other <;> cases same <;> rfl

theorem anchor_of {program : Program} {visit : Laws.Flow.Visit} {anchor : Element}
    (anchors : Laws.Flow.AnchorOf program visit anchor) : anchorOf program (ofLaw visit) = some anchor := by
  cases visit with
  | completes _ => exact congrArg some anchors.symm
  | fires boundary =>
    obtain ⟨record, located⟩ := anchors
    simp only [ofLaw, anchorOf, located, Option.map_some]
  | enters _ => exact congrArg some anchors.symm
  | passes _ => exact anchors.elim
  | released _ => exact congrArg some anchors.symm

/-- **Where admission finds a subscription closed while `thrower` runs, the law does.** -/
theorem closedAt_sound {reading : Reading} {program : Program} (ground : Grounded reading program) {thrower : Element}
    (seated : thrower ∈ program.elements) {visit : Laws.Flow.Visit} (seated' : Seated program visit)
    (closed : closedAt reading program thrower (ofLaw visit) = true) : Laws.Flow.ClosedAt program thrower visit := by
  unfold Kernel.Admission.Flow.Concurrency.closedAt at closed
  obtain ⟨held, found, holds⟩ := (Option.any_eq_true _ _).mp closed
  have kept : (∀ element, visit ≠ .enters element) ∧ anchorOf program (ofLaw visit) = some held := by
    split at found
    · cases found
    · rename_i entered
      exact ⟨fun element same => entered element (congrArg ofLaw same), found⟩
  obtain ⟨alone, along⟩ := Bool.and_eq_true_iff.mp holds
  obtain ⟨holder, inside, apart⟩ := List.any_eq_true.mp along
  simp only [Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq, bne_iff_ne, ne_eq] at apart
  obtain ⟨anchored, held'⟩ := anchorOf_anchor seated' kept.2
  refine ⟨kept.1, held, anchored, solitary_sound ground held' alone, holder, ?_, apart.1.1, ⟨apart.1.2, apart.2⟩⟩
  exact (List.mem_cons.mp inside).imp id fun around => ancestors_ancestor ground.canonical seated around

/-- What admission says a resumption's first visit removes, the law does. -/
theorem firstWithdrawals_sound {reading : Reading} {program : Program} (ground : Grounded reading program)
    {visit : Laws.Flow.Visit} {withdrawal : Kernel.Admission.Flow.Withdrawal}
    (listed : withdrawal ∈ firstWithdrawals reading program (ofLaw visit)) :
    Laws.Flow.FirstWithdrawal program visit (regionOf withdrawal) := by
  cases visit with
  | fires boundary => exact interruption_sound listed
  | enters started => exact removal_sound (ground.errors.interrupts _) listed
  | completes _ => cases listed
  | passes _ => cases listed
  | released _ => cases listed

/-- A first visit admission says surely removes an element, the law says removes it. -/
theorem firstRemoves_sound {reading : Reading} {program : Program} (ground : Grounded reading program)
    {visit : Laws.Flow.Visit} {withdrawal : Kernel.Admission.Flow.Withdrawal} {id : ElementId}
    (listed : withdrawal ∈ firstWithdrawals reading program (ofLaw visit))
    (removes : Kernel.Admission.Flow.surelyRemoves program withdrawal id = true) :
    Laws.Flow.FirstWithdrawal program visit (regionOf withdrawal) ∧ Laws.Flow.Removes program (regionOf withdrawal) id :=
  ⟨firstWithdrawals_sound ground listed, removes_of_may ground.canonical ground.ended (mayRemove_of_surely removes)⟩

theorem preempts_sound {reading : Reading} {program : Program} (ground : Grounded reading program) {visit : Laws.Flow.Visit}
    {element : Element} (preempted : preempts reading program (ofLaw visit) element = true) :
    Laws.Flow.Preempts program visit element := by
  obtain ⟨withdrawal, listed, removes⟩ := List.any_eq_true.mp preempted
  obtain ⟨elsewhere, removes⟩ := Bool.and_eq_true_iff.mp removes
  obtain ⟨first, removed⟩ := firstRemoves_sound ground listed removes
  have other : withdrawal.root ≠ some element.header.id := by simpa only [bne_iff_ne, ne_eq] using elsewhere
  exact ⟨regionOf withdrawal, first, other, removed⟩

/-- A boundary the law says a resumption withdraws, `withdrawsHostBoundary` finds. -/
theorem withdrawsHostBoundary_of {reading : Reading} {program : Program} (ground : Grounded reading program)
    {visit other : Laws.Flow.Visit} (withdraws : Laws.Flow.WithdrawsBoundary program visit other) :
    withdrawsHostBoundary reading program (ofLaw visit) (ofLaw other) = true := by
  cases visit <;> cases other <;> first | exact withdraws.elim | skip
  obtain ⟨takes, host, record, ⟨located, inside, single⟩⟩ := withdraws
  have entered := ground.faithful.interrupts _ takes
  simp only [ofLaw, withdrawsHostBoundary, entered, located, Option.any_some, inside,
    BEq.rfl, single, Option.isNone_none, Bool.and_self]

/-- The places admission compares, the law does. -/
theorem placeOf_place {program : Program} (canonical : Canonical program) {visit : Laws.Flow.Visit}
    (seated : Seated program visit) : ∀ id ∈ placeOf program (ofLaw visit), Laws.Flow.Place program visit id := by
  intro id inside
  unfold Kernel.Admission.Flow.Concurrency.placeOf at inside
  cases found : anchorOf program (ofLaw visit) with
  | none => simp only [found, Option.map_none, Option.getD_none, List.not_mem_nil] at inside
  | some anchor =>
    obtain ⟨anchored, held⟩ := anchorOf_anchor seated found
    simp only [found, Option.map_some, Option.getD_some] at inside
    rcases List.mem_cons.mp inside with rfl | above
    · exact ⟨anchor, anchored, .inl rfl⟩
    · obtain ⟨scope, listed, rfl⟩ := List.mem_map.mp above
      exact ⟨anchor, anchored, .inr (ancestors_ancestor canonical held listed).1⟩

theorem parted_symm {program : Program} {visit other : Laws.Flow.Visit} {join : Option ElementId}
    (parted : Laws.Flow.Parted program visit other join) : Laws.Flow.Parted program other visit join := by
  have turn : ∀ {visit other : Laws.Flow.Visit} {join : ElementId}, Laws.Flow.CrossRegion program visit other join →
      Laws.Flow.CrossRegion program other visit join :=
    fun ⟨regions, closes, first, ⟨second, distinct, one, two⟩⟩ => ⟨regions, closes, second, first, distinct.symm, two, one⟩
  cases join with
  | none => exact fun join crosses => parted join (turn crosses)
  | some join => exact turn parted

/-- What a pair of resumptions needs of the program besides `Grounded`: its references resolve and its levels name one
parent, on which the uniqueness of their join rests (`crossRegion_unique`). -/
structure Placed (program : Program) : Prop where
  admitted : Kernel.Admission.Flow.references program = []
  levelled : Levelled program

/-- **Two resumptions `pairConflict` frees are apart**, up to the join closing a block that parts them. -/
theorem rivals_free {reading : Reading} {program : Program} (ground : Grounded reading program) (placed : Placed program)
    {visit other : Laws.Flow.Visit} (seated : Seated program visit) (seated' : Seated program other)
    {held : List ElementId} {taken : Laws.Flow.Thing → Prop} (took : ∀ id ∈ held, taken (.subscriptions id))
    (free : pairConflict reading program (ofLaw visit) (ofLaw other) held = none) {join : Option ElementId}
    (parted : Laws.Flow.Parted program visit other join) :
    Freed program (((Laws.Flow.pathOf program visit (Laws.Flow.Around program other) join).account program).startedBy taken)
      (((Laws.Flow.pathOf program other (Laws.Flow.Around program visit) join).account program).startedBy taken) := by
  have joins : ∀ id, joinBetween program (ofLaw visit) (ofLaw other) = some id → join = some id := fun id found =>
    parted_join placed.admitted ground.ended placed.levelled parted found (placeOf_place ground.canonical seated)
      (placeOf_place ground.canonical seated')
  have around : ∀ {visit : Laws.Flow.Visit}, Seated program visit → ∀ id element, anchorOf program (ofLaw visit) = some element →
      (element ∈ program.elements → Laws.Flow.Encloses program element.header.id id) → Laws.Flow.Around program visit id :=
    fun seated id element found encloses =>
      let ⟨anchored, held⟩ := anchorOf_anchor seated found
      ⟨element, anchored, encloses held⟩
  exact conflict_free ground.canonical free
    (fun checked => startedBy_covers took (pathOf_covers ground seated joins (around seated') checked))
    (fun checked => startedBy_covers took (pathOf_covers ground seated' joins (around seated) checked))

/-- An element the law says holds two occurrences of a subscription apart, `holders` lists. -/
theorem holders_mem {reading : Reading} {program : Program} (ground : Grounded reading program) {visit : Laws.Flow.Visit}
    (seated : Seated program visit) {holder : ElementId} (holds : Laws.Flow.Holder program visit holder) :
    holder ∈ holders reading program (ofLaw visit) := by
  obtain ⟨anchor, anchored, open_, apart⟩ := holds
  have found := anchor_of anchored
  have quiet : solitary reading program anchor = false :=
    Bool.eq_false_iff.mpr fun alone => open_ (solitary_sound ground (anchorOf_anchor seated found).2 alone)
  unfold Kernel.Admission.Flow.Concurrency.holders
  simp only [found, Option.filter_some, quiet, Bool.not_false, ite_true, Option.map_some, Option.getD_some]
  rcases apart with named | ⟨parentless, process, call, ⟨called, inside, calls, rfl⟩⟩
  · simp only [named, List.mem_singleton]
  · simp only [parentless, called, Option.map_some, Option.getD_some]
    exact List.mem_map.mpr ⟨call, calls_callers inside calls, rfl⟩

/-- **A resumption `againstItself` frees is apart from a second open occurrence of itself**, in another occurrence of a
holder and at one anchor two tokens wait at. -/
theorem itself_free {reading : Reading} {program : Program} (ground : Grounded reading program) (placed : Placed program)
    {visit : Laws.Flow.Visit} (seated : Seated program visit) {held : List ElementId} {taken : Laws.Flow.Thing → Prop}
    (took : ∀ id ∈ held, taken (.subscriptions id)) (free : againstItself reading program (ofLaw visit) held = none) :
    (∀ holder, Laws.Flow.Holder program visit holder →
      Freed program (Laws.Flow.itselfAt program taken visit) (Laws.Flow.itselfAt program taken visit)) ∧
    (Laws.Flow.TwiceThere program visit →
      Freed program (Laws.Flow.itselfPath program taken visit) (Laws.Flow.itselfPath program taken visit)) := by
  have resolve := references_resolve placed.admitted
  unfold Kernel.Admission.Flow.Concurrency.againstItself at free
  simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_none_iff] at free
  have covers : ∀ checked, Covers program (Laws.Flow.itselfPath program taken visit) _ := fun checked =>
    startedBy_covers took (checkedWalk_covers ground (walk := Kernel.Admission.Flow.Concurrency.stoppingAt none
      ((sharedBy program (anchorOf program (ofLaw visit)) (anchorOf program (ofLaw visit))).filter (!openTwice reading program ·)))
      (begun := [ofLaw visit]) ⟨stoppingAt_within (mayWait := fun _ => true) (fun _ none => none) fun id inside => ?_,
        fun _ _ _ => rfl, ?_, ?_⟩ checked)
  · refine ⟨fun holder holds => againstHolders_free resolve ground free.2 covers (fun _ => holders_mem ground seated) ⟨holder, holds⟩,
      fun ⟨waits, anchor, anchored, twice⟩ => ?_⟩
    have free := free.1
    split at free
    · rename_i entered
      cases visit <;> first | exact absurd rfl (waits _) | cases entered
    · split at free
      · exact conflict_free (ours := startedBy held _) (theirs := startedBy held _) ground.canonical free covers covers
      · rename_i single
        refine absurd ?_ single
        rw [anchor_of anchored, Option.any_some, waitsTwice_of resolve twice]
        rfl
  · obtain ⟨shared, once⟩ := List.mem_filter.mp inside
    obtain ⟨⟨anchor, found, encloses⟩, _⟩ := sharedBy_encloses ground.canonical ground.ended shared
    obtain ⟨anchored, held⟩ := anchorOf_anchor seated found
    refine ⟨⟨anchor, anchored, encloses held⟩, fun twice => ?_⟩
    rw [openTwice_of resolve ground twice] at once
    cases once
  · rintro _ rfl
    exact ⟨seated, List.mem_cons_self⟩
  · exact fun _ inside => List.mem_singleton.mp inside ▸ ⟨visit, rfl, seated⟩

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

end Kernel.Laws.Admission.Flow
