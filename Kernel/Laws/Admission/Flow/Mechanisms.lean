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
  instanceClosure)
open Kernel.Admission.Flow.Level (entryBlock)

/-! ## Levels that hold one token at a time -/

/-- A level the law says may hold two tokens at once, `concurrentLevel` finds. -/
theorem concurrentLevel_of {reading : Reading} {program : Program} (faithful : Faithful reading program)
    (errors : Exact reading program) {alongFlows : Bool} {level : List Element}
    (concurrent : Laws.Flow.ConcurrentLevel alongFlows level) : concurrentLevel reading alongFlows level = true := by
  unfold Kernel.Admission.Flow.Concurrency.concurrentLevel
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true']
  rcases concurrent with starts | ⟨none, implicit⟩ | ⟨element, inside, holds⟩
  · exact .inl (.inl starts)
  · exact .inl (.inr ⟨none, implicit⟩)
  · refine .inr (List.any_eq_true.mpr ⟨element, inside, ?_⟩)
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    rcases holds with compensated | ⟨header, payload, gateway, ⟨forks, many⟩⟩ | ⟨none, many⟩ |
      ⟨envelope, boundary, has, ⟨listed, leaves⟩⟩ | ⟨⟨subscription, header, payload, ⟨has, starts⟩⟩, notInterrupts, flows⟩
    · exact .inl (.inl (.inl (.inl compensated)))
    · refine .inl (.inl (.inl (.inr ?_)))
      simp only [gateway, Option.any_some, concurrent_of_forking forks, decide_eq_true many, Bool.and_self]
    · exact .inl (.inl (.inr ⟨by rw [none]; rfl, many⟩))
    · refine .inl (.inr ?_)
      simp only [has, Option.map_some, Option.getD_some]
      refine List.any_eq_true.mpr ⟨boundary, listed, ?_⟩
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
      refine leaves.imp (fun ⟨quiet, flows⟩ => ⟨quiet, Bool.eq_false_iff.mpr fun both => ?_⟩) id
      obtain ⟨along, empty⟩ := Bool.and_eq_true_iff.mp both
      exact flows ⟨along, List.isEmpty_iff.mp empty⟩
    · refine .inr ⟨⟨?_, Bool.eq_false_iff.mpr fun interrupting => notInterrupts (errors.interrupts _ interrupting)⟩,
        Bool.eq_false_iff.mpr fun both => ?_⟩
      · simp only [has, Option.bind_some, starts, Option.isSome_some]
      · obtain ⟨along, handles⟩ := Bool.and_eq_true_iff.mp both
        exact flows ⟨along, handler_sound faithful handles⟩

/-- An element's Scopes, as the searches of the excuses walk them. -/
theorem ancestors_of {program : Program} (canonical : Canonical program) (ended : ChainsEnd program) {element scope : Element}
    (seated : element ∈ program.elements) (around : Laws.Flow.Ancestor program element scope) :
    scope ∈ ancestors program program.elements.length element.header.parent := by
  obtain ⟨chain, chained⟩ := Option.isSome_iff_exists.mp (chainOf_settled ended seated)
  exact (chainOf_eq chained).1 ▸ ancestor_chain canonical seated chained around

/-- **Where admission finds a level solitary, the law does.** -/
theorem solitary_sound {reading : Reading} {program : Program} (ground : Grounded reading program) {element : Element}
    (seated : element ∈ program.elements) (alone : solitary reading program element = true) :
    Laws.Flow.Solitary program element := by
  unfold Kernel.Admission.Flow.Concurrency.solitary at alone
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at alone
  obtain ⟨⟨root, level⟩, scopes⟩ := alone
  refine ⟨_, ancestors_top ground.canonical ground.ended seated, root, fun concurrent => ?_, fun scope around => ?_⟩
  · rw [concurrentLevel_of ground.faithful ground.errors concurrent] at level
    cases level
  · have holds := List.all_eq_true.mp scopes scope (ancestors_of ground.canonical ground.ended seated around)
    simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at holds
    refine ⟨holds.1, fun concurrent => ?_⟩
    rw [concurrentLevel_of ground.faithful ground.errors concurrent] at holds
    cases holds.2

/-- **Where admission finds an element runs once along one token's path, the law does.** -/
theorem runsOnce_sound {reading : Reading} {program : Program} (resolve : TargetsResolve program)
    (ground : Grounded reading program) {element : Element} (seated : element ∈ program.elements)
    (once : runsOnce reading program element = true) : Laws.Flow.RunsOnce program element := by
  unfold Kernel.Admission.Flow.Concurrency.runsOnce at once
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at once
  obtain ⟨⟨root, level⟩, scopes⟩ := once
  refine ⟨_, ancestors_top ground.canonical ground.ended seated, root, fun concurrent => ?_, fun scope around => ?_⟩
  · rw [concurrentLevel_of ground.faithful ground.errors concurrent] at level
    cases level
  · have holds := List.all_eq_true.mp scopes scope (ancestors_of ground.canonical ground.ended seated around)
    simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at holds
    obtain ⟨⟨⟨loopless, notHandler⟩, left⟩, quiet⟩ := holds
    refine ⟨loopless, fun handles => ?_, ⟨fun goes => ?_, fun envelope boundary has listed goes => ?_, fun concurrent => ?_⟩⟩
    · rw [handler_of ground.faithful handles] at notHandler; cases notHandler
    · rw [reaches_of resolve List.mem_cons_self goes] at left; cases left
    · rw [reaches_of resolve (List.mem_cons_of_mem _ (by
        simp only [has, Option.map_some, Option.getD_some]
        exact List.mem_map.mpr ⟨boundary, listed, rfl⟩)) goes] at left
      cases left
    · rw [concurrentLevel_of ground.faithful ground.errors concurrent] at quiet; cases quiet

/-! ## What may be open twice, and a path against a second occurrence of itself -/

/-- A Scope or Call the law says may be open twice, `openTwice` finds. -/
theorem openTwice_of {reading : Reading} {program : Program} (resolve : TargetsResolve program)
    (ground : Grounded reading program) {id : ElementId} (twice : Laws.Flow.HeldTwice program id) :
    openTwice reading program id = true := by
  obtain ⟨holder, located, either⟩ := twice
  unfold Kernel.Admission.Flow.Concurrency.openTwice Kernel.Admission.Flow.Concurrency.heldTwice
  rw [located, Option.any_some]
  refine Bool.or_eq_true_iff.mpr (either.imp (fun twice => runsTwice_of resolve ground.faithful ground.errors twice _) ?_)
  rintro ⟨process, calls, first, ⟨seated, second, seated', ⟨distinct, one, two⟩⟩⟩
  obtain ⟨header, payload, work, ⟨has, isCall, bound, ⟨boundIn, same⟩⟩⟩ := calls
  simp only [has, Option.bind_some, isCall, Option.map_some, Option.getD_some]
  refine List.any_eq_true.mpr ⟨bound, boundIn, decide_eq_true ?_⟩
  have alike : ∀ {call : Element}, Laws.Flow.Calls program call process → Laws.Flow.Calls program call bound :=
    fun ⟨header, payload, work, ⟨has, isCall, other, ⟨otherIn, equal⟩⟩⟩ =>
      ⟨header, payload, work, ⟨has, isCall, other, ⟨otherIn, equal.trans same.symm⟩⟩⟩
  exact two_le_length (calls_callers seated (alike one)) (calls_callers seated' (alike two)) fun same => distinct (same ▸ rfl)

/-- **A path and a second occurrence of it are apart** where no write of it races itself, it removes no holder, and at a
holder open twice it meets no sibling. -/
theorem twin_free {reading : Reading} {program : Program} (ground : Grounded reading program) {account : Laws.Flow.Account}
    {closure : Closure} (covers : Covers program account closure) {held apart : ElementId → Prop}
    (quiet : closure.footprint.races closure.footprint = false)
    (stays : ∀ holder, held holder → closure.withdraws.any (mayRemove program · holder) = false)
    (meets : ∀ holder, held holder → apart holder → meetsSibling program holder closure = false) :
    Freed program (account.twin program held apart) (account.twin program held apart) := by
  have keeps : ¬ Laws.Flow.Interferes program (account.twin program held apart) (account.twin program held apart) := by
    rintro (⟨region, id, withdraws, ⟨holds, removes⟩⟩ | ⟨used, ⟨uses, holder, holds, ⟨twice, outside⟩⟩, contends⟩)
    · obtain ⟨withdrawal, inside, rfl⟩ := covers.withdraws region withdraws
      have removed : closure.withdraws.any (mayRemove program · id) = true :=
        List.any_eq_true.mpr ⟨withdrawal, inside, mayRemove_of_removes ground.canonical removes⟩
      rw [stays id holds] at removed
      cases removed
    · obtain ⟨use, inside, thing, ⟨named, takes⟩⟩ := covers.uses used uses
      have conflicts := contends_sound ground.canonical covers thing named takes
        (contends.mono (own := (account.twin program held apart).toHandling) (other := account.toHandling) rfl rfl id
          (fun _ => id) (fun _ => id) fun found twin => ⟨found, twin.1, rfl, id⟩)
      have clear := meets holder holds twice
      unfold Kernel.Admission.Flow.Concurrency.meetsSibling at clear
      refine absurd (List.any_eq_true.mpr ⟨use, inside, Bool.and_eq_true_iff.mpr ⟨?_, conflicts⟩⟩)
        (Bool.eq_false_iff.mp (Bool.or_eq_false_iff.mp clear).2)
      refine Bool.not_eq_true' _ ▸ Bool.eq_false_iff.mpr fun own => ?_
      obtain ⟨compensates, within⟩ := Bool.and_eq_true_iff.mp own
      refine outside use.id ?_ (removes_of_may ground.canonical ground.ended within)
      rw [← thing]
      simp only [useOf, beq_iff_eq.mp compensates, ite_true]
  refine ⟨fun races => ?_, keeps, keeps⟩
  have clash := races_sound covers covers races
  rw [quiet] at clash
  cases clash

/-- `twin_free` from the check `againstHolders`, whose holders hold the law's. -/
theorem againstHolders_free {reading : Reading} {program : Program} (resolve : TargetsResolve program)
    (ground : Grounded reading program) {account : Laws.Flow.Account} {closure : Closure} {holders : List ElementId}
    (free : againstHolders program holders (openTwice reading program) closure = none)
    (covers : closure.checked = true → Covers program account closure) {held : ElementId → Prop}
    (listed : ∀ holder, held holder → holder ∈ holders) (some_ : ∃ holder, held holder) :
    Freed program (account.twin program held (Laws.Flow.HeldTwice program))
      (account.twin program held (Laws.Flow.HeldTwice program)) := by
  unfold Kernel.Admission.Flow.Concurrency.againstHolders at free
  split at free
  · rename_i empty
    obtain ⟨holder, holds⟩ := some_
    rw [List.isEmpty_iff.mp empty] at listed
    cases listed holder holds
  · split at free
    · cases free
    · rename_i checked
      split at free
      · cases free
      · rename_i quiet
        split at free
        · cases free
        · rename_i apart
          simp only [Bool.or_eq_true, not_or] at apart
          refine twin_free ground (covers (by simpa only [Bool.not_eq_true', Bool.not_eq_false] using checked))
            (Bool.eq_false_iff.mpr quiet) (fun holder holds => Bool.eq_false_iff.mpr fun removed => apart.1 ?_)
            (fun holder holds twice => Bool.eq_false_iff.mpr fun meets => apart.2 ?_)
          · obtain ⟨withdrawal, inside, may⟩ := List.any_eq_true.mp removed
            exact List.any_eq_true.mpr ⟨withdrawal, inside, List.any_eq_true.mpr ⟨holder, listed holder holds, may⟩⟩
          · exact List.any_eq_true.mpr ⟨holder, listed holder holds,
              Bool.and_eq_true_iff.mpr ⟨openTwice_of resolve ground twice, meets⟩⟩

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

/-- **A parallel body's instances are apart** where `instanceClosure` finds no race, in the closure that begins them and in
the one a broadcast resumes them in (BPMN 2.0.2 §13.3.7). -/
theorem instances_apart {reading : Reading} {program : Program} (ground : Grounded reading program) {body : Element}
    (seated : body ∈ program.elements) {loop : MultiInstance} (quiet : (instanceClosure reading program body).races = false)
    (lasts : ¬ (loop.completionCondition.isSome = true ∧ (instanceClosure reading program body).completes = true))
    {left right : Laws.Flow.Account} (pair : Laws.Flow.InstancePair program body loop left right) : Freed program left right := by
  have within : WalkWithin (Laws.Flow.stoppingAt none (Laws.Flow.AtOrAbove program body.header.id))
      (Kernel.Admission.Flow.Concurrency.stoppingAt none (body.header.id :: sharedBy program (some body) (some body))) :=
    stoppingAt_within (fun _ none => none) fun id inside => by
      rcases List.mem_cons.mp inside with rfl | shared
      · exact .inl rfl
      · obtain ⟨element, named, encloses⟩ := (sharedBy_encloses ground.canonical ground.ended shared).1
        cases named
        exact .inr (encloses seated)
  have halts : HaltsWith reading program (Laws.Flow.stoppingAt none (Laws.Flow.AtOrAbove program body.header.id))
      (Kernel.Admission.Flow.Concurrency.stoppingAt none (body.header.id :: sharedBy program (some body) (some body))) :=
    stoppingAt_halts ground.canonical ground.errors fun _ none => nomatch none
  unfold Kernel.Admission.Flow.Concurrency.instanceClosure at quiet lasts
  cases typed : body.scope? with
  | none =>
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
    simp only [typed] at quiet lasts
    obtain ⟨began, resumed⟩ := Bool.or_eq_false_iff.mp quiet
    have follows : Follows program (Laws.Flow.enteredFrom program body.header.id) _ ((program.enteredChildren body.header.id).map .enters) :=
      { within := within, waits := fun _ _ _ => rfl
        started := by
          rintro _ ⟨child, entered, rfl⟩
          exact ⟨mem_children entered.1, List.mem_map.mpr ⟨child, enteredChildren_iff.mpr entered, rfl⟩⟩
        owned := fun visit inside => by
          obtain ⟨child, held, rfl⟩ := List.mem_map.mp inside
          exact .enters (mem_children (enteredChildren_iff.mp held).1) }
    have ended : ∀ {unit : Laws.Flow.WorkUnit} {walk : Kernel.Admission.Flow.Walk} {begun : List Kernel.Admission.Flow.Visit},
        Follows program unit walk begun → Laws.Flow.Ends program unit →
          (!(checkedWalk reading program walk begun).checked || (checkedWalk reading program walk begun).ends) = true := by
      intro unit walk begun follows ends
      cases checked : (checkedWalk reading program walk begun).checked with
      | false => rfl
      | true => exact checkedWalk_ends ground follows checked ends
    cases pair with
    | task bare => rw [typed] at bare; cases bare
    | entered has made =>
      cases typed.symm.trans has
      rw [made]
      exact instance_free ground began (checkedWalk_covers ground follows) fun ⟨conditioned, ends⟩ =>
        lasts ⟨conditioned, Bool.or_eq_true_iff.mpr (.inl (ended follows ends))⟩
    | @woken _ _ signal unit _ has woken made =>
      cases typed.symm.trans has
      subst woken
      rw [made]
      have opens : (checkedWalk reading program _ _).checked = true :=
        (Bool.not_eq_false' _).mp (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp began).1).1
      by_cases idle : ∀ visit, ¬ (Laws.Flow.wake program (Laws.Flow.enteredFrom program body.header.id) signal).start visit
      · refine instance_free ground (closure := { checked := true }) ?_ (fun _ => idle_covers idle) fun ⟨_, ends⟩ => ?_
        · simp only [Bool.not_true, empty_races, Kernel.Admission.Flow.Concurrency.meetsSibling, List.any_nil, Bool.or_self]
        · obtain ⟨_, ⟨_, reached⟩, _⟩ := ends
          exact idle_still idle reached
      obtain ⟨one, woken, subscription, ⟨caught, _, signals, same'⟩⟩ := Classical.not_forall_not.mp idle
      have listed := (wakes_listed ground follows opens halts woken).2
      obtain ⟨batch, batched, inside, alike⟩ := broadcasts_covers (program := program) listed ⟨subscription, caught, signals⟩
      have equal := Laws.Flow.sameSignal_equivalence program
      have follows' : Follows program (Laws.Flow.wake program (Laws.Flow.enteredFrom program body.header.id) signal) _ batch.2 :=
        { within := within, waits := fun _ _ _ => rfl
          started := by
            rintro visit ⟨woken', subscription', caught', ⟨_, signals', same''⟩⟩
            obtain ⟨seated, member⟩ := wakes_listed ground follows opens halts woken'
            exact ⟨seated, broadcasts_closed batched inside ⟨subscription, caught, signals⟩ member
              ⟨subscription', caught', signals'⟩ (equal.trans (equal.symm same') same'')⟩
          owned := fun visit inside => checkedWalk_wakes follows.owned visit (broadcasts_within batched visit inside) }
      rw [List.any_map] at resumed
      refine instance_free ground (Bool.eq_false_iff.mpr (List.any_eq_false.mp resumed batch batched))
        (fun checked => startedBy_covers (fun _ => takenBy_taken (equal.trans alike (equal.symm same')))
          (checkedWalk_covers ground follows' checked)) fun ⟨conditioned, ends⟩ => ?_
      exact lasts ⟨conditioned, Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr
        ⟨_, List.mem_map.mpr ⟨batch, batched, rfl⟩, ended follows' ends⟩))⟩

end Kernel.Laws.Admission.Flow
