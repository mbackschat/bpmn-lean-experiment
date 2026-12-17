module

public import Kernel.Admission.Flow.Closure
public import Kernel.Laws.Admission.Flow
public import Kernel.Laws.Flow.Concurrent
public import Kernel.Laws.IL.Reads
import Kernel.Laws.IL.Types.Work
import all Kernel.Admission.Flow.Closure

-- guard-exception(10): guard 5: only this module may open `Admission.Flow.Closure`'s bodies, which these laws read;
-- 2026-12-17: 3,043 nonblank lines, and of 172 theorems 120 open a body and 38 more serve those. A split needs the search
-- and its readings in two executable modules.

/-! # Laws of the closure walk's searches: what `Kernel.Admission.Flow.Closure`'s readings mean

KD4: the walk checker (`Kernel.Laws.Admission.Flow.Check`) reads the closure walk's helpers without opening their bodies; this
module, which alone sees them (guard 5), states what each means. The parent chain (`chainOf`, `ancestor_chain`), the
origin set of a raise or removal (`originsOf_sound`) and a region's removal (`removesChecked_sound`, the Call-recursion
account of `Removes.called`) are each a closed set the law's derivations land in; the readings of the IL a walk step
makes (`continuing_eq`, `onwardVisits_eq`, `entering_eq`) are stated as equations, since they read `Admission.Flow`'s
flow targets and Gateway routing, whose bodies only `Kernel.Laws.Admission.Flow` sees. The fuel searches the order
checks read bare, `ancestors`, `declaredIn` and `reaches`, never run out on an admitted program (`ancestors_admitted`,
`declaredIn_admitted`, `reaches_settled`).

What the search took, its account counts (`closureWalk_counts`, `Counted`): each visit's names, removals, openings and
completions, so nothing is taken and left out of the account; and it takes the program's own visits alone
(`closureWalk_owns`). The readings that free a pair, a broadcast's takings, a removal, an Error's catcher, say no more than
the law does (`removes_of_checked`, `caughtWithin_sound`, `escapesAlong_of`). `Kernel.Laws.Admission.Flow.Check` reads all of it
into `checkedWalk_covers`.

The statements assume admission's well-formed IL, as `Laws.Flow.Walk` does: every program element and boundary is the
one its identifier looks up (`Canonical`, unique identifiers, `il.reference`). What the walk reads of other owners'
guarded types enters as `Faithful`, one field per reading the law states as a constructor hypothesis; that the
registry's reading satisfies it is each owner's bridge.
-/

public section

namespace Kernel.Laws.Admission.Flow

open Kernel Kernel.Laws.IL
open Kernel.Admission.Flow (Closure Reading Taken Withdrawal ancestors around beneath calledEntry calledLevel callerClosure
  callers callersOf catching caughtWithin chainOf closureWalk conditional conditionalCatches continuing contribution
  contributionAlong declaredIn earlyEnd endedBy entering escapesAlong firedAlong flowTargets handler handlersEnded heldSubscriptions
  holdsId interruption leavingOn mayRemove onwardVisits opened originsOf raisedCodes regionHolds removal
  removesChecked routing runsThrough signalled startingSubProcesses subscriptionNames visitKey wokenReads)

/-! ## Statement -/

/-- A law visit as the admission walk's visit of the same element or boundary. -/
@[expose] def ofLaw : Laws.Flow.Visit → Kernel.Admission.Flow.Visit
  | .enters element => .enters element
  | .completes element => .completes element
  | .fires boundary => .fires boundary
  | .passes element => .passes element
  | .released element => .released element

/-- The law's reading of an admission walk: it stops, ascends and ascends into exactly where the walk does. -/
@[expose] def lawWalk (walk : Kernel.Admission.Flow.Walk) : Laws.Flow.Walk where
  stop element := walk.stop element = true
  ascends := walk.ascends
  ascendsInto id := walk.ascendsInto id = true

/-- A visit of one of the program's elements, or of a boundary one of them declares. -/
@[expose] def Seated (program : Program) : Laws.Flow.Visit → Prop
  | .enters element => element ∈ program.elements
  | .completes element => element ∈ program.elements
  | .passes element => element ∈ program.elements
  | .released element => element ∈ program.elements
  | .fires boundary => ∃ host ∈ program.elements, ∃ envelope, host.envelope? = some envelope ∧ boundary ∈ envelope.boundaries

/-- What the walk reads beyond the IL (`Reading`) states what the law states of each guarded type: the bridges from
`Kernel.AdmissionRegistry.reading` to `Laws.Flow.Walk`'s constructor hypotheses. -/
structure Faithful (reading : Reading) (program : Program) : Prop where
  raises : ∀ element, Laws.Flow.Raises element → reading.raises element = true
  catchesRaise : ∀ subscription, Laws.Flow.CatchesRaise subscription → reading.catchesRaise subscription = true
  compensates : ∀ element, Laws.Flow.Compensates element → reading.compensates element = true
  compensationStart : ∀ subscription, reading.compensationStart subscription = true ↔ subscription.trigger = .compensation
  mayRunNone : ∀ element, Laws.Flow.MayRunNone element → reading.mayRunNone element = true
  nextInstance : ∀ element, Laws.Flow.NextInstance program element → reading.nextInstance element = true
  interrupts : ∀ element, Laws.Flow.Interrupts element → reading.interrupts element = true
  writes : ∀ element, reading.writes element = Kernel.writes element
  boundaryWrites : ∀ boundary, reading.fires boundary = catchWrites boundary.subscription
  begins : reading.begins = Kernel.Admission.Flow.handlersBegun reading program

/-- `Reading.begins` holds every handler the law says a Compensation throw or Cancel End may begin, as it does on an
admitted program (`Check.lean`'s `begins_handlers`). -/
@[expose] def BeginsHandlers (reading : Reading) (program : Program) : Prop :=
  ∀ thrower ∈ program.elements, Laws.Flow.Compensates thrower →
    ∃ handlers, (thrower.header.id, handlers) ∈ reading.begins ∧
      ∀ handler, Laws.Flow.HandlersOf program thrower handler → handler.header.id ∈ handlers

/-- The table of who begins which handler reads nothing of the table itself. -/
theorem handlersBegun_begins (reading : Reading) (program : Program) (begins : List (ElementId × List ElementId)) :
    Kernel.Admission.Flow.handlersBegun { reading with begins } program =
      Kernel.Admission.Flow.handlersBegun reading program := by rfl

theorem handlersBegun_mem {reading : Reading} {program : Program} {thrower : Element} (seated : thrower ∈ program.elements)
    (compensates : reading.compensates thrower = true) :
    (thrower.header.id, (Kernel.Admission.Flow.handlersOf reading program thrower).map (·.header.id)) ∈
      Kernel.Admission.Flow.handlersBegun reading program := by
  unfold Kernel.Admission.Flow.handlersBegun
  exact List.mem_map.mpr ⟨thrower, List.mem_filter.mpr ⟨seated, compensates⟩, rfl⟩

/-! ## Identifiers -/

theorem unique {program : Program} (canonical : Canonical program) {first second : Element}
    (inFirst : first ∈ program.elements) (inSecond : second ∈ program.elements)
    (same : first.header.id = second.header.id) : first = second := by
  have found := canonical.element first inFirst
  rw [same, canonical.element second inSecond] at found
  exact Option.some.inj found.symm

theorem holdsId_mem {program : Program} (canonical : Canonical program) {found : List Element} {element : Element}
    (inside : ∀ member ∈ found, member ∈ program.elements) (member : element ∈ program.elements)
    (holds : holdsId found element = true) : element ∈ found := by
  obtain ⟨other, inFound, same⟩ := List.any_eq_true.mp holds
  rw [← unique canonical (inside other inFound) member (by simpa only [beq_iff_eq] using same)]
  exact inFound

theorem holdsId_of_mem {found : List Element} {element : Element} (member : element ∈ found) :
    holdsId found element = true :=
  List.any_eq_true.mpr ⟨element, member, by simp only [BEq.rfl]⟩

/-- `holdsId` reads only the identifier. -/
theorem holdsId_congr {found : List Element} {first second : Element} (same : first.header.id = second.header.id) :
    holdsId found first = holdsId found second := by
  simp only [Kernel.Admission.Flow.holdsId, same]

theorem visitKey_enters (element : Element) : visitKey (.enters element) = (0, element.header.id) := by
  simp only [Kernel.Admission.Flow.visitKey]

theorem visitKey_completes (element : Element) : visitKey (.completes element) = (1, element.header.id) := by
  simp only [Kernel.Admission.Flow.visitKey]

theorem visitKey_fires (boundary : Boundary) : visitKey (.fires boundary) = (2, boundary.id) := by
  simp only [Kernel.Admission.Flow.visitKey]

theorem visitKey_passes (element : Element) : visitKey (.passes element) = (3, element.header.id) := by
  simp only [Kernel.Admission.Flow.visitKey]

theorem visitKey_released (element : Element) : visitKey (.released element) = (4, element.header.id) := by
  simp only [Kernel.Admission.Flow.visitKey]

/-! ## Enclosing Scopes -/

theorem ancestors_none {program : Program} : ∀ {fuel : Nat}, ancestors program fuel none = []
  | 0 => rfl
  | _ + 1 => rfl

theorem ancestors_eq_cons {program : Program} {fuel : Nat} {parent : Option ElementId} {first : Element}
    {rest : List Element} (made : ancestors program fuel parent = first :: rest) :
    ∃ smaller id, fuel = smaller + 1 ∧ parent = some id ∧ program.element? id = some first ∧
      rest = ancestors program smaller first.header.parent := by
  cases fuel with
  | zero => simp [ancestors] at made
  | succ smaller =>
    cases parent with
    | none => simp [ancestors] at made
    | some id =>
      cases found : program.element? id with
      | none => simp [ancestors, found] at made
      | some element =>
        simp only [ancestors, found, List.cons.injEq] at made
        obtain ⟨same, rest⟩ := made
        subst same
        exact ⟨smaller, id, rfl, rfl, found, rest.symm⟩

/-- Every member of an `ancestors` list is what `Program.element?` finds under its own identifier. -/
theorem ancestors_found {program : Program} :
    ∀ {fuel : Nat} {parent : Option ElementId} {member : Element}, member ∈ ancestors program fuel parent →
      program.element? member.header.id = some member := by
  intro fuel parent member inside
  obtain ⟨before, after, split⟩ := List.mem_iff_append.mp inside
  induction before generalizing fuel parent with
  | nil =>
    obtain ⟨_, _, ⟨_, _, found, _⟩⟩ := ancestors_eq_cons split
    exact element?_self found
  | cons first rest ih =>
    obtain ⟨_, _, ⟨_, _, _, tail⟩⟩ := ancestors_eq_cons split
    exact ih (tail ▸ List.mem_append_right _ (List.mem_cons_self ..)) tail.symm

/-- What follows a member of an `ancestors` list is the `ancestors` list of its parent. -/
theorem ancestors_suffix {program : Program} :
    ∀ {before : List Element} {fuel : Nat} {parent : Option ElementId} {member : Element} {after : List Element},
      ancestors program fuel parent = before ++ member :: after →
        ∃ smaller, after = ancestors program smaller member.header.parent := by
  intro before
  induction before with
  | nil =>
    intro _ _ _ _ made
    obtain ⟨smaller, _, ⟨_, _, _, tail⟩⟩ := ancestors_eq_cons made
    exact ⟨smaller, tail⟩
  | cons _ _ rest =>
    intro _ _ _ _ made
    obtain ⟨_, _, ⟨_, _, _, tail⟩⟩ := ancestors_eq_cons made
    exact rest tail.symm

/-- A member of the `ancestors` list of `element`'s parent encloses it. -/
theorem ancestors_within {program : Program} :
    ∀ {fuel : Nat} {element member : Element} {parent : ElementId},
      program.element? element.header.id = some element → element.header.parent = some parent →
        member ∈ ancestors program fuel (some parent) → Laws.Flow.Within program element.header.id member.header.id := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ inside; simp [ancestors] at inside
  | succ smaller ih =>
    intro element member parent found named inside
    cases located : program.element? parent with
    | none => simp [ancestors, located] at inside
    | some next =>
      simp only [ancestors, located, List.mem_cons] at inside
      have step : Laws.Flow.Within program element.header.id next.header.id := by
        rw [element?_header located]
        exact .parent found named
      rcases inside with same | later
      · exact same ▸ step
      · cases above : next.header.parent with
        | none => simp [above, ancestors_none] at later
        | some grand => exact .trans step (ih (element?_self located) above (above ▸ later))

/-- A `Within` step starts at an element the program holds. -/
theorem within_found {program : Program} {inner outer : ElementId} (within : Laws.Flow.Within program inner outer) :
    (program.element? inner).isSome := by
  induction within with
  | parent found _ => simp [found]
  | trans _ _ first _ => exact first

theorem chainOf_eq {program : Program} {element : Element} {chain : List Element}
    (checked : chainOf program element = some chain) :
    chain = ancestors program program.elements.length element.header.parent ∧
      ∀ member ∈ element :: chain, ∀ parent, member.header.parent = some parent →
        (∃ other ∈ chain, other.header.id = parent) ∨ program.element? parent = none := by
  simp only [chainOf] at checked
  split at checked
  · rename_i closed
    simp only [Option.some.injEq] at checked
    subst checked
    refine ⟨rfl, fun member inside parent named => ?_⟩
    have holds := List.all_eq_true.mp closed member inside
    rw [named] at holds
    simpa only [Option.all_some, Bool.or_eq_true, List.any_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] using holds
  · simp at checked

/-- Every member of a closed chain is an element the program holds under its own identifier. -/
theorem chain_found {program : Program} (canonical : Canonical program) {element : Element}
    (seated : element ∈ program.elements) {chain : List Element} (checked : chainOf program element = some chain) :
    ∀ member ∈ element :: chain, program.element? member.header.id = some member := by
  intro member inside
  rcases List.mem_cons.mp inside with same | later
  · exact same ▸ canonical.element element seated
  · exact ancestors_found ((chainOf_eq checked).1 ▸ later)

/-- A closed chain holds every element enclosing `element`: a `Within` step from a member leads to a member. -/
theorem ancestor_chain {program : Program} (canonical : Canonical program) {element : Element}
    (seated : element ∈ program.elements) {chain : List Element} (checked : chainOf program element = some chain)
    {ancestor : Element} (encloses : Laws.Flow.Ancestor program element ancestor) : ancestor ∈ chain := by
  have closed := (chainOf_eq checked).2
  have found := chain_found canonical seated checked
  have step : ∀ {inner outer : ElementId}, Laws.Flow.Within program inner outer →
      (∃ member ∈ element :: chain, member.header.id = inner) → (program.element? outer).isSome →
        ∃ other ∈ chain, other.header.id = outer := by
    intro inner outer within
    induction within with
    | @parent inner outer stepped located named =>
      intro ⟨member, inside, same⟩ held
      have looked : program.element? inner = some member := same ▸ found member inside
      have equal : stepped = member := Option.some.inj (located.symm.trans looked)
      rcases closed member inside outer (equal ▸ named) with ok | missing
      · exact ok
      · simp only [missing, Option.isSome_none, Bool.false_eq_true] at held
    | trans _ second first rest =>
      intro start held
      obtain ⟨other, inside, same⟩ := first start (within_found second)
      exact rest ⟨other, List.mem_cons_of_mem _ inside, same⟩ held
  obtain ⟨within, located⟩ := encloses
  obtain ⟨other, inside, same⟩ := step within ⟨element, List.mem_cons_self, rfl⟩
    (by simp only [located, Option.isSome_some])
  have looked := found other (List.mem_cons_of_mem _ inside)
  rw [same, located] at looked
  cases Option.some.inj looked
  exact inside

/-- Every member of a closed chain encloses `element`. -/
theorem chain_ancestor {program : Program} (canonical : Canonical program) {element : Element}
    (seated : element ∈ program.elements) {chain : List Element} (checked : chainOf program element = some chain)
    {member : Element} (inside : member ∈ chain) : Laws.Flow.Ancestor program element member := by
  have made := (chainOf_eq checked).1
  refine ⟨?_, ancestors_found (made ▸ inside)⟩
  cases named : element.header.parent with
  | none => rw [made, named, ancestors_none] at inside; cases inside
  | some parent =>
    rw [made, named] at inside
    exact ancestors_within (canonical.element element seated) named inside

/-- The process-level element `element` lies in is the last of its closed chain, or `element` itself. -/
theorem top_last {program : Program} (canonical : Canonical program) {element : Element}
    (seated : element ∈ program.elements) {chain : List Element} (checked : chainOf program element = some chain)
    {top : Element} (isTop : Laws.Flow.Top program element top) : (chain.getLast?).getD element = top := by
  have made := (chainOf_eq checked).1
  rcases isTop with ⟨parentless, same⟩ | ⟨encloses, parentless⟩
  · rw [made, parentless, ancestors_none, same]
    rfl
  · obtain ⟨before, after, split⟩ := List.mem_iff_append.mp (ancestor_chain canonical seated checked encloses)
    obtain ⟨_, rest⟩ := ancestors_suffix (made.symm.trans split)
    rw [split, rest, parentless, ancestors_none, List.getLast?_append]
    rfl

/-! ## Readings of the IL -/

theorem eventSubProcess_iff {element : Element} :
    Laws.Flow.EventSubProcess element ↔ ((element.scope?).bind fun (_, payload) => payload.kind.start?).isSome = true := by
  constructor
  · rintro ⟨_, header, payload, ⟨has, start⟩⟩
    simp only [has, Option.bind_some, start, Option.isSome_some]
  · intro holds
    obtain ⟨subscription, found⟩ := Option.isSome_iff_exists.mp holds
    obtain ⟨⟨header, payload⟩, has, start⟩ := Option.bind_eq_some_iff.mp found
    exact ⟨subscription, header, payload, ⟨has, start⟩⟩

theorem handler_of {reading : Reading} {program : Program} (faithful : Faithful reading program) {element : Element}
    (holds : Laws.Flow.Handler element) : handler reading element = true := by
  unfold Kernel.Admission.Flow.handler
  rcases holds with activity | ⟨subscription, ⟨header, payload, has, start⟩, compensation⟩
  · simp only [activity, Bool.true_or]
  · simp only [has, Option.bind_some, start, Option.any_some, (faithful.compensationStart subscription).mpr compensation,
      Bool.or_true]

theorem handler_sound {reading : Reading} {program : Program} (faithful : Faithful reading program) {element : Element}
    (holds : handler reading element = true) : Laws.Flow.Handler element := by
  unfold Kernel.Admission.Flow.handler at holds
  simp only [Bool.or_eq_true] at holds
  rcases holds with activity | started
  · exact .inl activity
  · obtain ⟨subscription, found, takes⟩ := (Option.any_eq_true _ _).mp started
    obtain ⟨⟨header, payload⟩, has, start⟩ := Option.bind_eq_some_iff.mp found
    exact .inr ⟨subscription, ⟨header, payload, has, start⟩, (faithful.compensationStart subscription).mp takes⟩

/-- The handlers the walk's bare search finds, as the checker's search filters them (`handlersChecked`). -/
theorem handlersOf_eq {reading : Reading} {program : Program} {thrower : Element} :
    Kernel.Admission.Flow.handlersOf reading program thrower =
      let chain := ancestors program program.elements.length thrower.header.parent
      let scope := chain.find? fun scope => !((scope.scope?).bind fun (_, payload) => payload.kind.start?).isSome
      (declaredIn program program.elements.length (match scope with
        | some scope => program.children (some scope.header.id)
        | none => program.siblings ((chain.getLast?).getD thrower).header)).filter fun element =>
        handler reading element && Kernel.Admission.Flow.handedTo program (scope.map (·.header.id)) element := by
  unfold Kernel.Admission.Flow.handlersOf
  rfl

/-- A subject the law gives a handler is among those `subjectsOf` lists. -/
theorem subjectsOf_mem {program : Program} {found : Element} {id : ElementId} (subject : Laws.Flow.SubjectOf program found id) :
    id ∈ Kernel.Admission.Flow.subjectsOf program found := by
  unfold Kernel.Admission.Flow.subjectsOf
  rcases subject with ⟨element, member, named, rfl⟩ | ⟨plain, parent⟩
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨element, List.mem_filter.mpr ⟨member, List.contains_iff_mem.mpr named⟩, rfl⟩)
  · refine List.mem_append_right _ ?_
    simp only [plain, parent, Bool.false_eq_true, ite_false, Option.toList_some, List.mem_singleton]

/-- `subjectsOf` lists only the law's subjects. -/
theorem subjectsOf_subject {program : Program} {found : Element} {id : ElementId}
    (inside : id ∈ Kernel.Admission.Flow.subjectsOf program found) : Laws.Flow.SubjectOf program found id := by
  unfold Kernel.Admission.Flow.subjectsOf at inside
  rcases List.mem_append.mp inside with named | around
  · obtain ⟨element, kept, rfl⟩ := List.mem_map.mp named
    obtain ⟨member, names⟩ := List.mem_filter.mp kept
    exact .inl ⟨element, member, List.contains_iff_mem.mp names, rfl⟩
  · split at around
    · cases around
    · rename_i plain
      exact .inr ⟨Bool.eq_false_iff.mpr plain, Option.mem_toList.mp around⟩

theorem handedUp_of {program : Program} {level parent : Option ElementId} (handed : Laws.Flow.HandedUp program level parent) :
    ∀ fuel, Kernel.Admission.Flow.handedUp program level fuel parent = true := by
  induction handed with
  | here => intro fuel; cases fuel <;> simp [Kernel.Admission.Flow.handedUp]
  | up located unhandled _ ih =>
    intro fuel
    cases fuel with
    | zero => rfl
    | succ fuel => simp only [Kernel.Admission.Flow.handedUp, Option.bind_some, located, unhandled, List.isEmpty_nil, ih fuel,
        Bool.and_self, Bool.or_true]

/-- A handler whose subject's record the law hands up to `level`, `handedTo` finds there. -/
theorem handedTo_of {program : Program} {level : Option ElementId} {found subject : Element} {id : ElementId}
    (names : Laws.Flow.SubjectOf program found id) (located : program.element? id = some subject)
    (handed : Laws.Flow.HandedUp program level subject.header.parent) :
    Kernel.Admission.Flow.handedTo program level found = true := by
  unfold Kernel.Admission.Flow.handedTo
  exact List.any_eq_true.mpr ⟨id, subjectsOf_mem names, by simp only [located, Option.any_some, handedUp_of handed]⟩

theorem runsThrough_of {reading : Reading} {program : Program} (faithful : Faithful reading program) {element : Element}
    (holds : Laws.Flow.RunsThrough element) : runsThrough reading element = true := by
  unfold Kernel.Admission.Flow.runsThrough
  rcases holds with empty | ⟨header, payload, subscription, ⟨has, caught, picked⟩⟩
  · simp only [faithful.mayRunNone element empty, Bool.true_or]
  · have picked : subscription.trigger.condition?.isSome = true := picked
    simp only [has, Option.bind_some, caught, Option.any_some, Kernel.Admission.Flow.conditional, picked, Bool.or_true]

/-- What the walk runs through, the law does, where the reading's empty loops are the law's. -/
theorem of_runsThrough {reading : Reading} {element : Element}
    (empty : reading.mayRunNone element = true → Laws.Flow.MayRunNone element) (through : runsThrough reading element = true) :
    Laws.Flow.RunsThrough element := by
  unfold Kernel.Admission.Flow.runsThrough at through
  rcases Bool.or_eq_true_iff.mp through with none | listens
  · exact .inl (empty none)
  · obtain ⟨subscription, listens, conditioned⟩ := (Option.any_eq_true _ _).mp listens
    obtain ⟨⟨header, payload⟩, has, listens⟩ := Option.bind_eq_some_iff.mp listens
    exact .inr ⟨header, payload, subscription, has, listens, conditioned⟩

/-- Where the law's walk does not stop at `element`, admission's does not either. -/
theorem stop_false {reading : Reading} {program : Program} (faithful : Faithful reading program)
    {walk : Kernel.Admission.Flow.Walk} {element : Element} (going : ¬ Laws.Flow.Stops (lawWalk walk) element) :
    (walk.stop element && !runsThrough reading element) = false := by
  cases stopping : walk.stop element
  · rfl
  · cases through : runsThrough reading element
    · exact absurd ⟨stopping, fun runs => by rw [runsThrough_of faithful runs] at through; cases through⟩ going
    · rfl

theorem startingSubProcesses_mem {level : List Element} {starts : Subscription → Bool} {start : Element}
    {subscription : Subscription} (member : start ∈ level) (starting : Laws.Flow.EventSubProcessStart start subscription)
    (takes : starts subscription = true) : start ∈ startingSubProcesses level starts := by
  obtain ⟨header, payload, has, begins⟩ := starting
  unfold Kernel.Admission.Flow.startingSubProcesses
  exact List.mem_filter.mpr ⟨member, by simp only [has, Option.bind_some, begins, Option.any_some, takes]⟩

theorem calls_callers {program : Program} {call : Element} {process : CalledProcess} (member : call ∈ program.elements)
    (calls : Laws.Flow.Calls program call process) : call ∈ callers program process := by
  obtain ⟨header, payload, work, ⟨has, isCall, bound, ⟨boundIn, same⟩⟩⟩ := calls
  unfold Kernel.Admission.Flow.callers
  refine List.mem_filter.mpr ⟨member, ?_⟩
  simp only [has, Option.bind_some, isCall, Option.any_some]
  exact List.any_eq_true.mpr ⟨bound, boundIn, by simp only [same, BEq.rfl]⟩

theorem catching_mem {picks : Subscription → Bool} {element : Element} {visit : Laws.Flow.Visit}
    (holds : Laws.Flow.Catching (fun subscription => picks subscription = true) element visit) :
    ofLaw visit ∈ catching picks element := by
  unfold Kernel.Admission.Flow.catching
  cases holds with
  | caught has caught takes =>
    refine List.mem_append_left _ (List.mem_append_left _ ?_)
    simp only [has, Option.bind_some, caught, Option.filter_some, takes, ite_true, Option.map_some, Option.toList_some,
      List.mem_singleton, ofLaw]
  | attached has inside takes =>
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    simp only [has, Option.map_some, Option.getD_some, ofLaw]
    exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨inside, takes⟩, rfl⟩
  | started starting takes =>
    obtain ⟨header, payload, has, begins⟩ := starting
    refine List.mem_append_right _ ?_
    simp only [has, Option.bind_some, begins, Option.filter_some, takes, ite_true, Option.map_some, Option.toList_some,
      List.mem_singleton, ofLaw]

theorem programCatching_mem {picks : Subscription → Bool} {program : Program} {visit : Laws.Flow.Visit}
    (holds : Laws.Flow.ProgramCatching program (fun subscription => picks subscription = true) visit) :
    ofLaw visit ∈ program.elements.flatMap (catching picks) := by
  obtain ⟨element, member, caught⟩ := holds
  exact List.mem_flatMap.mpr ⟨element, member, catching_mem caught⟩

/-- Two Signals the law gives one broadcast have one address. -/
theorem sameSignal_of {program : Program} {left right : SignalTrigger} (same : Laws.Flow.SameSignal program left right) :
    Kernel.Admission.Flow.sameSignal program left right = true := by
  unfold Kernel.Admission.Flow.sameSignal
  split
  · rename_i named
    rw [same named, beq_self_eq_true]
  · rfl

theorem of_sameSignal {program : Program} {left right : SignalTrigger}
    (same : Kernel.Admission.Flow.sameSignal program left right = true) : Laws.Flow.SameSignal program left right := by
  intro named
  unfold Kernel.Admission.Flow.sameSignal at same
  split at same
  · exact beq_iff_eq.mp same
  · rename_i every
    rw [every] at named
    cases named

/-- The Signal `visit` waits for. -/
@[expose] def Catches (visit : Laws.Flow.Visit) (signal : SignalTrigger) : Prop :=
  ∃ subscription, Laws.Flow.visitSubscription visit = some subscription ∧ (triggerView subscription.trigger).signal = some signal

theorem catches_eq {visit : Laws.Flow.Visit} {signal : SignalTrigger} (catches : Catches visit signal) :
    ((Kernel.Admission.Flow.visitSubscription (ofLaw visit)).bind fun subscription =>
      (triggerView subscription.trigger).signal) = some signal := by
  obtain ⟨subscription, has, signals⟩ := catches
  have same : Kernel.Admission.Flow.visitSubscription (ofLaw visit) = some subscription := by cases visit <;> exact has
  rw [same]
  exact signals

/-- **Each resumption of a Signal subscription is in a batch**, `broadcasts` leaving none out. -/
theorem broadcasts_covers {program : Program} {wakes : List Kernel.Admission.Flow.Visit} {visit : Laws.Flow.Visit}
    {signal : SignalTrigger} (member : ofLaw visit ∈ wakes) (waits : Catches visit signal) :
    ∃ batch ∈ Kernel.Admission.Flow.broadcasts program wakes,
      ofLaw visit ∈ batch.2 ∧ Laws.Flow.SameSignal program batch.1 signal := by
  have covers : ∀ {signals : List SignalTrigger} {signal : SignalTrigger}, signal ∈ signals →
      ∃ first ∈ Kernel.Admission.Flow.broadcasts.distinct program signals, Laws.Flow.SameSignal program first signal := by
    intro signals
    induction signals with
    | nil => intro _ member; cases member
    | cons head rest ih =>
      intro signal member
      unfold Kernel.Admission.Flow.broadcasts.distinct
      by_cases same : Kernel.Admission.Flow.sameSignal program head signal = true
      · exact ⟨head, List.mem_cons_self, of_sameSignal same⟩
      · rcases List.mem_cons.mp member with rfl | later
        · exact absurd (sameSignal_of ((Laws.Flow.sameSignal_equivalence program).refl _)) same
        · obtain ⟨first, inside, near⟩ := ih later
          refine ⟨first, List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨inside, ?_⟩), near⟩
          simp only [Bool.not_eq_eq_eq_not, Bool.not_true]
          exact Bool.eq_false_iff.mpr fun reached =>
            same (sameSignal_of ((Laws.Flow.sameSignal_equivalence program).trans (of_sameSignal reached) near))
  unfold Kernel.Admission.Flow.broadcasts
  obtain ⟨first, inside, same⟩ := covers (List.mem_filterMap (f := fun visit =>
    (Kernel.Admission.Flow.visitSubscription visit).bind fun subscription => (triggerView subscription.trigger).signal).mpr
      ⟨_, member, catches_eq waits⟩)
  refine ⟨_, List.mem_map.mpr ⟨first, inside, rfl⟩, List.mem_filter.mpr ⟨member, ?_⟩, same⟩
  simp only [catches_eq waits, Option.any_some, sameSignal_of same]

/-- **A batch holds every resumption of its Signal**: one whose Signal is another member's is in it, by
`sameSignal_equivalence` and not by what admission refuses elsewhere. -/
theorem broadcasts_closed {program : Program} {wakes : List Kernel.Admission.Flow.Visit}
    {batch : SignalTrigger × List Kernel.Admission.Flow.Visit}
    (made : batch ∈ Kernel.Admission.Flow.broadcasts program wakes) {visit other : Laws.Flow.Visit}
    {signal signal' : SignalTrigger} (inside : ofLaw visit ∈ batch.2) (waits : Catches visit signal)
    (member : ofLaw other ∈ wakes) (waits' : Catches other signal') (same : Laws.Flow.SameSignal program signal signal') :
    ofLaw other ∈ batch.2 := by
  unfold Kernel.Admission.Flow.broadcasts at made
  obtain ⟨first, _, rfl⟩ := List.mem_map.mp made
  have held := (List.mem_filter.mp inside).2
  simp only [catches_eq waits, Option.any_some] at held
  refine List.mem_filter.mpr ⟨member, ?_⟩
  simp only [catches_eq waits', Option.any_some,
    sameSignal_of ((Laws.Flow.sameSignal_equivalence program).trans (of_sameSignal held) same)]

/-- A batch holds only the resumptions `broadcasts` was given. -/
theorem broadcasts_within {program : Program} {wakes : List Kernel.Admission.Flow.Visit}
    {batch : SignalTrigger × List Kernel.Admission.Flow.Visit}
    (made : batch ∈ Kernel.Admission.Flow.broadcasts program wakes) : ∀ visit ∈ batch.2, visit ∈ wakes := by
  unfold Kernel.Admission.Flow.broadcasts at made
  obtain ⟨first, _, rfl⟩ := List.mem_map.mp made
  exact fun _ inside => (List.mem_filter.mp inside).1

/-- Every Signal subscription the law says a throw may resume is among those `signalsCaught` lists. -/
theorem signalsCaught_mem {program : Program} {element : Element} {visit : Laws.Flow.Visit}
    (caught : Laws.Flow.SignalCaught program element visit) : ofLaw visit ∈ Kernel.Admission.Flow.signalsCaught program element := by
  obtain ⟨thrown, signal, ⟨header, payload, has, throwing⟩, ⟨signals, host, member, holds⟩⟩ := caught
  unfold Kernel.Admission.Flow.signalsCaught Kernel.Admission.Flow.thrownSignal
  simp only [has, Option.bind_some, throwing, signals]
  refine List.mem_flatMap.mpr ⟨host, member, ?_⟩
  have hears {subscription : Subscription} (hears : Laws.Flow.Hears program signal subscription) :
      (triggerView subscription.trigger).signal.any (Kernel.Admission.Flow.sameSignal program signal) = true := by
    obtain ⟨other, has, same⟩ := hears
    simp only [has, Option.any_some, sameSignal_of same]
  refine catching_mem ?_
  cases holds with
  | caught has caught takes => exact .caught has caught (hears takes)
  | attached has inside takes => exact .attached has inside (hears takes)
  | started starting takes => exact .started starting (hears takes)

/-- Every Conditional catch, boundary and Event Sub-Process start of the program is among those a write arms. -/
theorem conditionalCatches_mem {program : Program} {visit : Laws.Flow.Visit}
    (holds : Laws.Flow.ProgramCatching program Laws.Flow.Conditional visit) : ofLaw visit ∈ conditionalCatches program :=
  programCatching_mem (picks := conditional) holds

/-! ## Where a token goes next -/

/-- A token leaving an element goes on along its onward flows. -/
theorem leavingOn_eq {program : Program} {id : ElementId} {element : Element} (located : program.element? id = some element) :
    leavingOn program id = onward program element := by
  unfold Kernel.Admission.Flow.leavingOn
  rw [located]

/-- A token leaving a boundary Event goes on along the boundary's own flows. -/
theorem leavingOn_boundary {program : Program} {id : ElementId} {host : Element} {boundary : Boundary}
    (none : program.element? id = none) (found : program.boundary? id = some (host, boundary)) :
    leavingOn program id = boundary.outgoing := by
  unfold Kernel.Admission.Flow.leavingOn
  rw [none, found]
  rfl

/-- Nothing leaves an identifier that names neither an element nor a boundary. -/
theorem leavingOn_absent {program : Program} {id : ElementId} (none : program.element? id = none)
    (absent : program.boundary? id = .none) : leavingOn program id = [] := by
  unfold Kernel.Admission.Flow.leavingOn
  rw [none, absent]
  rfl

/-- A fired boundary's tokens enter the targets of its flows. -/
theorem firedAlong_eq {program : Program} {boundary : Boundary} {chain : List ElementId} :
    firedAlong program boundary chain = (flowTargets program boundary.outgoing).map (.enters ·, chain) := by
  unfold Kernel.Admission.Flow.firedAlong
  rfl

/-- Besides what it leaves on, a token at an element may leave on the flows of its boundary Events. -/
theorem around_eq {program : Program} {id : ElementId} :
    around program id = leavingOn program id ++
      ((((program.element? id).bind (·.envelope?)).map (·.boundaries)).getD []).flatMap (·.outgoing) := by
  unfold Kernel.Admission.Flow.around
  rfl

/-! ## Releases -/

/-- A name `instanceItems` installs is a loop item by the law (`Laws.Flow.LoopItem`). -/
theorem loopItem_of_instanceItems {program : Program} {element : Element} {name : String}
    (installed : name ∈ Kernel.Admission.Flow.instanceItems program element) : Laws.Flow.LoopItem program element name := by
  unfold Kernel.Admission.Flow.instanceItems at installed
  split at installed
  · cases installed
  · rename_i refused
    obtain ⟨listed, kept⟩ := List.mem_filter.mp installed
    obtain ⟨loop, has, item⟩ := Option.bind_eq_some_iff.mp (Option.mem_toList.mp listed)
    simp only [Kernel.Admission.Flow.redeclared, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.or_eq_false_iff,
      List.any_eq_false, List.contains_iff_mem, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at kept
    refine ⟨refused, loop, has, item, fun inside => ?_, fun process held inside => ?_, kept.2⟩
    · have absent := kept.1.1
      rw [List.contains_iff_mem.mpr inside] at absent
      cases absent
    · exact kept.1.2 process held inside

/-- A Data Input Association the law says may be unavailable, `holdsInput` counts. -/
theorem holdsInput_of {program : Program} (canonical : Canonical program) {element : Element}
    (seated : element ∈ program.elements) (reads : Laws.Flow.Associated program element) :
    Kernel.Admission.Flow.holdsInput program element = true := by
  obtain ⟨mapping, listed, dialect, every | ⟨name, named, uninstalled⟩⟩ := reads
  · refine List.any_eq_true.mpr ⟨mapping, List.mem_append.mpr listed, ?_⟩
    simp only [dialect, every, decide_true, Bool.true_or, Bool.and_self]
  · refine List.any_eq_true.mpr ⟨mapping, List.mem_append.mpr listed, ?_⟩
    simp only [dialect, decide_true, Bool.true_and, Bool.or_eq_true, List.any_eq_true]
    refine .inr ⟨name, named, ?_⟩
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, Bool.eq_false_iff, ne_eq, List.contains_iff_mem]
    intro provided
    obtain ⟨scope, inside, installed⟩ := List.mem_flatMap.mp provided
    refine uninstalled scope ?_ (loopItem_of_instanceItems installed)
    rcases List.mem_cons.mp inside with same | above
    · exact .inl same
    · refine .inr ⟨?_, ancestors_found above⟩
      cases parent : element.header.parent with
      | none => rw [parent, ancestors_none] at above; cases above
      | some id => exact ancestors_within (canonical.element element seated) parent (parent ▸ above)

/-- An element the law says may hold, `mayHold` does. -/
theorem mayHold_of {program : Program} (canonical : Canonical program) {element : Element}
    (seated : element ∈ program.elements) (holds : Laws.Flow.MayHold program element) :
    Kernel.Admission.Flow.mayHold program element = true := by
  obtain ⟨plain, enveloped, reads⟩ := holds
  have unstarted : ((element.scope?).bind fun (_, payload) => payload.kind.start?).isSome = false :=
    Bool.eq_false_iff.mpr fun started => plain (eventSubProcess_iff.mpr started)
  simp only [Kernel.Admission.Flow.mayHold, unstarted, enveloped, Bool.not_false, Bool.true_and, Bool.or_eq_true]
  rcases reads with associated | every | named
  · exact .inl (.inl (holdsInput_of canonical seated associated))
  · exact .inl (.inr every)
  · refine .inr ?_
    cases names : (heldLoopReads program element).names with
    | nil => exact absurd names named
    | cons _ _ => rfl

/-- A release the law makes of a write is among those `releasedBy` lists for it. -/
theorem releasedBy_mem {program : Program} (canonical : Canonical program) {written : NameSet} {element : Element}
    {mayWait : Element → Bool} (seated : element ∈ program.elements) (holds : Laws.Flow.MayHold program element)
    (reads : (Laws.Flow.ReleaseReads program element).meets written = true) (waits : mayWait element = true) :
    ofLaw (.released element) ∈ Kernel.Admission.Flow.releasedBy program written mayWait := by
  unfold Kernel.Admission.Flow.releasedBy
  refine List.mem_map.mpr ⟨element, List.mem_filter.mpr ⟨seated, ?_⟩, rfl⟩
  have same : releaseReads program element = Laws.Flow.ReleaseReads program element := by
    rw [Laws.IL.releaseReads_eq, Laws.Flow.ReleaseReads]
  simp only [mayHold_of canonical seated holds, same, reads, waits, Bool.and_self]

/-- The elements a token leaving `element` goes on to are the targets of its onward flows. -/
theorem continuing_eq {program : Program} {element : Element} :
    continuing program element = flowTargets program (onward program element) := by
  simp only [Kernel.Admission.Flow.continuing]

theorem continuing_mem {program : Program} {element target : Element}
    (continues : Laws.Flow.Continuing program element target) : target ∈ continuing program element := by
  obtain ⟨flow, onward, targets⟩ := continues
  rw [continuing_eq]
  exact targets_mem (mem_onward_iff.mpr onward) targets

theorem continuing_nil {program : Program} {element : Element}
    (nowhere : ∀ target, ¬ Laws.Flow.Continuing program element target) : continuing program element = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun target member => nowhere target ?_
  rw [continuing_eq] at member
  obtain ⟨flow, onward, targets⟩ := targets_iff.mp member
  exact ⟨flow, mem_onward_iff.mp onward, targets⟩

/-- What an element's run writes, by `contribution`: its footprint's writes and the reading's. -/
theorem contribution_writes {reading : Reading} {program : Program} {element : Element} :
    (contribution reading program element).footprint.writes =
      (footprint program element).writes.union (reading.writes element) := by
  simp only [Kernel.Admission.Flow.contribution]

theorem declaredIn_mem {program : Program} :
    ∀ {fuel : Nat} {level : List Element}, (∀ element ∈ level, element ∈ program.elements) →
      ∀ member ∈ declaredIn program fuel level, member ∈ program.elements := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ inside; simp only [Kernel.Admission.Flow.declaredIn, List.not_mem_nil] at inside
  | succ _ deeperMem =>
    intro _ atLevel member inside
    simp only [Kernel.Admission.Flow.declaredIn, List.mem_flatMap, List.mem_cons] at inside
    obtain ⟨element, held, here | deeper⟩ := inside
    · exact here ▸ atLevel element held
    · cases has : element.scope? with
      | none => simp only [has, Option.map_none, Option.getD_none, List.not_mem_nil] at deeper
      | some pair =>
        simp only [has, Option.map_some, Option.getD_some] at deeper
        exact deeperMem (fun _ child => mem_children child) member deeper

/-! ## Catchers: the Call-recursion account of `Catcher.outward` -/

/-- The Calls of the called process an element belongs to. -/
theorem callersOf_of {program : Program} {element : Element} {process : CalledProcess}
    (processed : program.processOf element.header = some process) : callersOf program element = callers program process := by
  simp only [Kernel.Admission.Flow.callersOf, processed, Option.map_some, Option.getD_some]

/-- An element of the root process has no caller. -/
theorem callersOf_root {program : Program} {element : Element} (root : program.processOf element.header = none) :
    callersOf program element = [] := by
  simp only [Kernel.Admission.Flow.callersOf, root, Option.map_none, Option.getD_none]

theorem callersOf_mem {program : Program} {element member : Element} (inside : member ∈ callersOf program element) :
    member ∈ program.elements := by
  unfold Kernel.Admission.Flow.callersOf at inside
  cases located : program.processOf element.header with
  | none => simp only [located, Option.map_none, Option.getD_none, List.not_mem_nil] at inside
  | some process =>
    simp only [located, Option.map_some, Option.getD_some] at inside
    unfold Kernel.Admission.Flow.callers at inside
    exact (List.mem_filter.mp inside).1

theorem callerClosure_keeps {program : Program} :
    ∀ {fuel : Nat} {found : List Element} {element : Element}, element ∈ found →
      element ∈ callerClosure program fuel found := by
  intro fuel
  induction fuel with
  | zero => exact fun member => member
  | succ _ kept =>
    intro _ _ member
    simp only [Kernel.Admission.Flow.callerClosure]
    split
    · exact member
    · exact kept (List.mem_append_left _ member)

theorem callerClosure_mem {program : Program} :
    ∀ {fuel : Nat} {found : List Element}, (∀ element ∈ found, element ∈ program.elements) →
      ∀ member ∈ callerClosure program fuel found, member ∈ program.elements := by
  intro fuel
  induction fuel with
  | zero => exact fun inside member held => inside member held
  | succ _ grownMem =>
    intro _ inside member held
    simp only [Kernel.Admission.Flow.callerClosure] at held
    split at held
    · exact inside member held
    · refine grownMem (fun element grown => ?_) member held
      rcases List.mem_append.mp grown with old | fresh
      · exact inside element old
      · obtain ⟨_, _, called⟩ := List.mem_flatMap.mp (List.mem_filter.mp fresh).1
        exact callersOf_mem called

theorem originsOf_sound {program : Program} {element : Element} (seated : element ∈ program.elements)
    {origins : List Element} (checked : originsOf program element = some origins) :
    element ∈ origins ∧ (∀ member ∈ origins, member ∈ program.elements) ∧
      ∀ member ∈ origins, ∀ call ∈ callersOf program member, holdsId origins call = true := by
  simp only [Kernel.Admission.Flow.originsOf] at checked
  split at checked
  · rename_i closed
    simp only [Option.some.injEq] at checked
    subst checked
    refine ⟨callerClosure_keeps List.mem_cons_self, callerClosure_mem (fun held member => ?_), fun member inside => ?_⟩
    · rw [List.mem_singleton.mp member]
      exact seated
    · exact List.all_eq_true.mp (List.all_eq_true.mp closed member inside)
  · cases checked

/-! ## Removal: the Call-recursion account of `Removes.called` -/

/-- A withdrawal as the law's region. -/
@[expose] def regionOf (withdrawal : Kernel.Admission.Flow.Withdrawal) : Laws.Flow.Region where
  source := withdrawal.source
  root := withdrawal.root
  inclusive := withdrawal.inclusive
  everything := withdrawal.everything

theorem removes_found {program : Program} {region : Laws.Flow.Region} {id : ElementId}
    (removes : Laws.Flow.Removes program region id) :
    region.everything = true ∨ ∃ element, program.element? id = some element := by
  cases removes with
  | everything every => exact .inl every
  | host _ _ located => exact .inr ⟨_, located⟩
  | inside _ located => exact .inr ⟨_, located⟩
  | level _ _ located => exact .inr ⟨_, located⟩
  | called located => exact .inr ⟨_, located⟩

/-- An element a partial region removes by the law, one of a closed origin set whose chains are closed, is held by the
region at one of the origins: the step through a Call (`Removes.called`) moves to that Call, which closure puts in the
set. -/
theorem removes_held {program : Program} (canonical : Canonical program) {withdrawal : Kernel.Admission.Flow.Withdrawal}
    (bounded : withdrawal.everything = false) {origins : List Element}
    (inside : ∀ member ∈ origins, member ∈ program.elements)
    (closed : ∀ member ∈ origins, ∀ call ∈ callersOf program member, holdsId origins call = true)
    (chained : ∀ member ∈ origins, (chainOf program member).isSome = true)
    {id : ElementId} (removes : Laws.Flow.Removes program (regionOf withdrawal) id) :
    (∃ member ∈ origins, member.header.id = id) →
      ∃ member ∈ origins, ∃ chain, chainOf program member = some chain ∧
        regionHolds program withdrawal member chain = true := by
  have own : ∀ {member element : Element} {id : ElementId}, member ∈ origins → member.header.id = id →
      program.element? id = some element → element = member := fun held same located =>
    Option.some.inj (located.symm.trans (same ▸ canonical.element _ (inside _ held)))
  induction removes with
  | everything every =>
    have every : withdrawal.everything = true := every
    rw [bounded] at every
    cases every
  | @host id element rooted including located =>
    rintro ⟨member, held, same⟩
    obtain ⟨chain, chainEq⟩ := Option.isSome_iff_exists.mp (chained member held)
    refine ⟨member, held, chain, ⟨chainEq, ?_⟩⟩
    have rooted : withdrawal.root = some id := rooted
    have including : withdrawal.inclusive = true := including
    simp only [Kernel.Admission.Flow.regionHolds, rooted, including, same, beq_self_eq_true, Bool.true_and,
      Bool.true_or]
  | @inside id root element scope rooted located rootLocated enclosed =>
    rintro ⟨member, held, same⟩
    obtain ⟨chain, chainEq⟩ := Option.isSome_iff_exists.mp (chained member held)
    have encloses : Laws.Flow.Ancestor program member scope := by
      refine ⟨?_, element?_self rootLocated⟩
      rw [same, element?_header rootLocated]
      exact enclosed
    have inChain := ancestor_chain canonical (inside member held) chainEq encloses
    refine ⟨member, held, chain, ⟨chainEq, ?_⟩⟩
    have rooted : withdrawal.root = some root := rooted
    simp only [Kernel.Admission.Flow.regionHolds, rooted, Bool.or_eq_true]
    exact .inr (List.any_eq_true.mpr ⟨scope, inChain, by simp only [element?_header rootLocated, beq_self_eq_true]⟩)
  | @level id element source rootless sourceLocated located sameProcess =>
    rintro ⟨member, held, same⟩
    obtain ⟨chain, chainEq⟩ := Option.isSome_iff_exists.mp (chained member held)
    cases own held same located
    refine ⟨element, held, chain, ⟨chainEq, ?_⟩⟩
    have rootless : withdrawal.root = none := rootless
    have sourceLocated : program.element? withdrawal.source = some source := sourceLocated
    simp only [Kernel.Admission.Flow.regionHolds, rootless, sourceLocated, Option.any_some, sameProcess,
      beq_self_eq_true]
  | @called id element call process located processed member calls _ outer =>
    rintro ⟨origin, held, same⟩
    cases own held same located
    have isCaller : call ∈ callersOf program element := by
      unfold Kernel.Admission.Flow.callersOf
      rw [processed, Option.map_some, Option.getD_some]
      exact calls_callers member calls
    obtain ⟨other, otherHeld, otherSame⟩ := List.any_eq_true.mp (closed element held call isCaller)
    exact outer ⟨other, otherHeld, beq_iff_eq.mp otherSame⟩

/-- `removesChecked` is sound: where it settles whether a region removes an element the law's region removes, it answers
that it does. -/
theorem removesChecked_sound {program : Program} (canonical : Canonical program)
    {withdrawal : Kernel.Admission.Flow.Withdrawal} {id : ElementId}
    (removes : Laws.Flow.Removes program (regionOf withdrawal) id) {answer : Bool}
    (checked : removesChecked program withdrawal id = some answer) : answer = true := by
  unfold Kernel.Admission.Flow.removesChecked at checked
  cases every : withdrawal.everything
  · simp only [every, Bool.false_eq_true, ite_false] at checked
    rcases removes_found removes with all | ⟨element, located⟩
    · have all : withdrawal.everything = true := all
      rw [every] at all
      cases all
    simp only [located] at checked
    obtain ⟨origins, made, rest⟩ := Option.bind_eq_some_iff.mp checked
    split at rest
    · rename_i allSettled
      simp only [Option.some.injEq] at rest
      subst rest
      obtain ⟨start, inside, closed⟩ := originsOf_sound (element?_mem located) made
      have chained : ∀ member ∈ origins, (chainOf program member).isSome = true := fun member held => by
        have settled := List.all_eq_true.mp allSettled _ (List.mem_map.mpr ⟨member, held, rfl⟩)
        simpa only [Option.isSome_map] using settled
      obtain ⟨member, held, ⟨chain, chainEq, holds⟩⟩ :=
        removes_held canonical every inside closed chained removes ⟨element, start, element?_header located⟩
      exact List.any_eq_true.mpr ⟨_, List.mem_map.mpr ⟨member, held, rfl⟩,
        by simp only [chainEq, Option.map_some, Option.getD_some, holds]⟩
    · cases rest
  · simp only [every, ite_true, Option.some.injEq] at checked
    exact checked.symm

/-- `removesChecked` answers that a region removes an element the law's region removes, or settles nothing. -/
theorem removesChecked_of {program : Program} (canonical : Canonical program)
    {withdrawal : Kernel.Admission.Flow.Withdrawal} {id : ElementId}
    (removes : Laws.Flow.Removes program (regionOf withdrawal) id) :
    (removesChecked program withdrawal id).getD true = true := by
  cases checked : removesChecked program withdrawal id with
  | none => rfl
  | some answer => exact removesChecked_sound canonical removes checked

/-! ## Standing things -/

/-- An admission use as the law's use of a standing thing. -/
@[expose] def useOf (use : Kernel.Admission.Flow.Use) : Laws.Flow.Use where
  thing := if use.tag = .compensates then .records use.id else .subscriptions use.id
  takes := use.takes
  named := decide (use.tag = .writes)

/-- An element the law anchors a subscription at, `anchors` lists. -/
theorem anchors_mem {program : Program} {visit : Laws.Flow.Visit} {id : ElementId}
    (waits : ∀ {element : Element}, Laws.Flow.WaitsGateway element →
      element.gateway?.any (fun (_, payload) => (routing payload).waits) = true)
    (anchored : Laws.Flow.Anchors program visit id) : id ∈ Kernel.Admission.Flow.anchors program (ofLaw visit) := by
  cases visit with
  | completes caught =>
    simp only [ofLaw, Kernel.Admission.Flow.anchors]
    rcases anchored with rfl | ⟨flow, member, target, ⟨rfl, gateway, located, waiting⟩⟩
    · exact List.mem_cons_self
    · refine List.mem_cons_of_mem _ (List.mem_filterMap.mpr ⟨flow, List.mem_filter.mpr ⟨member, beq_iff_eq.mpr target⟩, ?_⟩)
      simp only [located, Option.any_some, waits waiting, ite_true]
  | fires boundary =>
    obtain ⟨host, record, located, rfl⟩ := anchored
    simp only [ofLaw, Kernel.Admission.Flow.anchors, located, Option.map_some, Option.toList_some, List.mem_singleton]
  | enters started =>
    simp only [ofLaw, Kernel.Admission.Flow.anchors]
    rcases anchored with parent | ⟨parent, process, call, ⟨located, member, calls, rfl⟩⟩
    · simp only [parent, List.mem_singleton]
    · simp only [parent, located, Option.map_some, Option.getD_some]
      exact List.mem_map.mpr ⟨call, calls_callers member calls, rfl⟩
  | passes _ => cases anchored
  | released _ => cases anchored

/-- A boundary takes its subscription where it interrupts its host. -/
theorem takesSubscription_fires {reading : Reading} {boundary : Boundary} :
    Kernel.Admission.Flow.takesSubscription reading (.fires boundary) = boundary.interrupting := by
  simp only [Kernel.Admission.Flow.takesSubscription]

/-- A resumption the law says takes its subscription, admission's does. -/
theorem takesSubscription_of {reading : Reading} {program : Program} (faithful : Faithful reading program)
    {visit : Laws.Flow.Visit} (takes : Laws.Flow.TakesSubscription visit) :
    Kernel.Admission.Flow.takesSubscription reading (ofLaw visit) = true := by
  cases visit with
  | completes _ => rfl
  | fires _ => exact takes
  | enters started => exact faithful.interrupts started takes
  | passes _ => cases takes
  | released _ => cases takes

/-- A name set that names only what `more` names makes true only what a write of `more` may. -/
theorem mayMakeTrue_of {program : Program} {written more : NameSet} {visit : Laws.Flow.Visit}
    (wider : ∀ name, (written.all = true ∨ name ∈ written.names) → more.all = true ∨ name ∈ more.names)
    (every : written.all = true → more.all = true) (holds : Laws.Flow.MayMakeTrue program written visit) :
    Kernel.Admission.Flow.mayMakeTrue program more (ofLaw visit) = true := by
  obtain ⟨subscription, trigger, has, ⟨conditioned, filtered, reads⟩⟩ := holds
  have same : Kernel.Admission.Flow.visitSubscription (ofLaw visit) = some subscription := by cases visit <;> exact has
  have retriggers : (program.options.conditionalRetrigger == .eachWrite || (expressionReads trigger.condition).meets more) = true := by
    rcases reads with each | meets
    · rw [each]; rfl
    · exact Bool.or_eq_true_iff.mpr (.inr (Laws.IL.NameSet.meets_mono every wider meets))
  simp only [Kernel.Admission.Flow.mayMakeTrue, same, Option.any_some, conditioned, retriggers, Bool.and_true]
  cases filter : trigger.variableName with
  | none => rfl
  | some name =>
    simp only [Option.all_some, Bool.or_eq_true, List.contains_iff_mem]
    exact wider name (filtered name filter)

/-- **`usesOf` holds every use of the law** (`Laws.Flow.Uses`), for the elements `completed` lists and the names `written`
holds: each use the law makes is listed for the same thing, taking it where the law takes it. `handles` is what
`handlersChecked` settles of the handlers a throw may begin (`Kernel.Laws.Admission.Flow.handlersOf_sound`). -/
theorem usesOf_sound {reading : Reading} {program : Program} (faithful : Faithful reading program)
    (waits : ∀ {element : Element}, Laws.Flow.WaitsGateway element →
      element.gateway?.any (fun (_, payload) => (routing payload).waits) = true)
    {acts : Element → Prop} {names : NameSet → Prop} {completed : List ElementId} {written : NameSet}
    (ran : ∀ element, acts element → program.element? element.header.id = some element ∧ element.header.id ∈ completed)
    (wrote : ∀ found, names found → (found.all = true → written.all = true) ∧
      ∀ name, (found.all = true ∨ name ∈ found.names) → written.all = true ∨ name ∈ written.names)
    (handles : ∀ element found, acts element → Laws.Flow.Compensates element → Laws.Flow.HandlersOf program element found →
      found ∈ Kernel.Admission.Flow.handlersOf reading program element)
    {used : Laws.Flow.Use} (uses : Laws.Flow.Uses program acts names used) :
    ∃ use ∈ Kernel.Admission.Flow.usesOf reading program completed written,
      (useOf use).thing = used.thing ∧ (useOf use).named = used.named ∧ (used.takes = true → use.takes = true) := by
  have listed {element : Element} (act : acts element) : element ∈ completed.eraseDups.filterMap program.element? :=
    let ⟨located, done⟩ := ran element act
    List.mem_filterMap.mpr ⟨_, List.mem_eraseDups.mpr done, located⟩
  unfold Kernel.Admission.Flow.usesOf
  cases uses with
  | signals act caught anchored takes =>
    refine ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨_, List.mem_flatMap.mpr ⟨_, listed act, signalsCaught_mem caught⟩, List.mem_map.mpr ⟨_, anchors_mem waits anchored, rfl⟩⟩)),
      rfl, rfl, fun taken => takesSubscription_of faithful (takes.mp taken)⟩
  | @writes found visit _ _ holds some_ caught truth anchored takes =>
    obtain ⟨every, wider⟩ := wrote _ holds
    have wrote : (written.all || !written.names.isEmpty) = true := by
      rcases some_ with named | all
      · cases held : found.names with
        | nil => exact absurd held named
        | cons name _ =>
          rcases wider name (.inr (held ▸ List.mem_cons_self)) with all | named
          · simp only [all, Bool.true_or]
          · cases held : written.names with
            | nil => rw [held] at named; cases named
            | cons _ _ => simp only [List.isEmpty_cons, Bool.not_false, Bool.or_true]
      · simp only [every all, Bool.true_or]
    simp only [wrote, ite_true]
    refine ⟨_, List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨_, List.mem_filter.mpr ⟨conditionalCatches_mem caught, mayMakeTrue_of wider every truth⟩,
        List.mem_map.mpr ⟨_, anchors_mem waits anchored, rfl⟩⟩)),
      rfl, rfl, fun taken => takesSubscription_of faithful (takes.mp taken)⟩
  | @compensates element id act compensated =>
    obtain ⟨compensates, handler, handled, subject⟩ := compensated
    refine ⟨{ tag := .compensates, id, takes := true }, List.mem_append_right _ (List.mem_map.mpr
      ⟨id, List.mem_flatMap.mpr ⟨_, listed act, ?_⟩, rfl⟩), rfl, rfl, fun _ => rfl⟩
    unfold Kernel.Admission.Flow.compensated
    simp only [faithful.compensates _ compensates, ite_true]
    exact List.mem_flatMap.mpr ⟨handler, handles _ _ act compensates handled, subjectsOf_mem subject⟩

/-! ## One step of the walk -/

/-- A visit the law's walk makes on its own way from `element` is among `onwardVisits`, given what `continuing` reads of
`element`'s onward flows' targets (`Kernel.Laws.Admission.Flow.continuing_mem`, `continuing_nil`). -/
theorem onwardVisits_mem {reading : Reading} {program : Program} (faithful : Faithful reading program)
    {walk : Kernel.Admission.Flow.Walk} {element : Element}
    (listed : ∀ {target}, Laws.Flow.Continuing program element target → target ∈ continuing program element)
    (empty : (∀ target, ¬ Laws.Flow.Continuing program element target) → continuing program element = [])
    {visit : Laws.Flow.Visit} (onward : Laws.Flow.OnwardVisit program (lawWalk walk) element visit) :
    ofLaw visit ∈ onwardVisits reading program walk element := by
  simp only [Kernel.Admission.Flow.onwardVisits]
  have quietOf : ¬ Laws.Flow.Handler element → handler reading element = false := fun notHandler =>
    Bool.eq_false_iff.mpr fun holds => notHandler (handler_sound faithful holds)
  cases onward with
  | next continues => exact List.mem_append_left _ (List.mem_map.mpr ⟨_, listed continues, rfl⟩)
  | @parent parent scope ascends nowhere notHandler named into located =>
    have ascends : walk.ascends = true := ascends
    have into : walk.ascendsInto parent = true := into
    refine List.mem_append_right _ ?_
    simp only [ascends, empty nowhere, List.map_nil, List.isEmpty_nil, quietOf notHandler, Bool.not_false,
      Bool.and_self, ite_true, named, into, located, Option.map_some, Option.toList_some, List.mem_singleton, ofLaw]
  | @caller process call ascends nowhere notHandler parentless processed member calls into =>
    have ascends : walk.ascends = true := ascends
    have into : walk.ascendsInto call.header.id = true := into
    refine List.mem_append_right _ ?_
    simp only [ascends, empty nowhere, List.map_nil, List.isEmpty_nil, quietOf notHandler, Bool.not_false,
      Bool.and_self, ite_true, parentless, processed, Option.map_some, Option.getD_some]
    exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨calls_callers member calls, into⟩, rfl⟩

/-- A visit the law's walk makes as it begins `element` is among `entering`, given that an Event-Based Gateway waits
(`Kernel.Laws.Admission.Flow.routing_waits`) and what `flowTargets` reads (`Kernel.Laws.Admission.Flow.targets_mem`). -/
theorem entering_mem {reading : Reading} {program : Program} (faithful : Faithful reading program) {element : Element}
    (routed : Laws.Flow.WaitsGateway element → (element.gateway?.any fun (_, payload) => (routing payload).waits) = true)
    (leads : ∀ {flows : List FlowId} {flow : FlowId} {target : Element}, flow ∈ flows → Laws.Flow.Targets program flow target →
      target ∈ flowTargets program flows)
    {visit : Laws.Flow.Visit} (entered : Laws.Flow.Entering program element visit) :
    ofLaw visit ∈ entering reading program element := by
  simp only [Kernel.Admission.Flow.entering]
  cases entered with
  | condition has inside picked =>
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_))
    simp only [has, Option.map_some, Option.getD_some]
    exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨inside, picked⟩, rfl⟩
  | @arm flow arm header payload subscription waits outgoing targets has caught picked =>
    have picked : subscription.trigger.condition?.isSome = true := picked
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
    simp only [routed waits, ite_true]
    refine List.mem_flatMap.mpr ⟨_, leads outgoing targets, ?_⟩
    simp only [has, Option.bind_some, caught, Option.any_some, Kernel.Admission.Flow.conditional, picked, ite_true,
      List.mem_singleton, ofLaw]
  | child has entered =>
    obtain ⟨member, begins⟩ := entered
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    simp only [has, Option.map_some, Option.getD_some]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨_, mem_enteredChildren member begins, rfl⟩)
  | start has child starting picked =>
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    simp only [has, Option.map_some, Option.getD_some]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨_, startingSubProcesses_mem child starting picked, rfl⟩)
  | empty runsNone =>
    refine List.mem_append_right _ ?_
    simp only [faithful.mayRunNone _ runsNone, ite_true, List.mem_singleton, ofLaw]

theorem calledLevel_mem {program : Program} {element : Element} {level : List Element}
    (called : Laws.Flow.CalledLevel program element level) {child : Element} (inside : child ∈ level) :
    child ∈ calledLevel program element := by
  obtain ⟨work, call, ⟨process, bound, rfl⟩⟩ := called
  simp only [Kernel.Admission.Flow.calledLevel, call, Option.map_some, Option.getD_some]
  exact List.mem_flatMap.mpr ⟨process, bound, inside⟩

theorem calledEntry_mem {program : Program} {element : Element} {visit : Laws.Flow.Visit}
    (entered : Laws.Flow.CalledEntry program element visit) : ofLaw visit ∈ calledEntry program element := by
  simp only [Kernel.Admission.Flow.calledEntry]
  cases entered with
  | start level child has none =>
    refine List.mem_append_left _ (List.mem_map.mpr ⟨_, ?_, rfl⟩)
    simp only [Kernel.Admission.Flow.calledStarts]
    exact List.mem_filter.mpr ⟨calledLevel_mem level child, by simp only [has, Option.any_some, none, Option.isNone_none]⟩
  | conditional level start starting picked =>
    exact List.mem_append_right _
      (List.mem_map.mpr ⟨_, startingSubProcesses_mem (calledLevel_mem level start) starting picked, rfl⟩)

/-- The chain a Call's entry gives its called instance, as the law states it (`Laws.Flow.Walked.enters`). -/
theorem calledChain_eq {id : ElementId} {chain : List ElementId} :
    Kernel.Admission.Flow.calledChain id chain = if id ∈ chain then [] else id :: chain := by
  simp only [Kernel.Admission.Flow.calledChain, List.contains_iff_mem]

/-- A visit the law's walk makes on its own way from `element`, lying in the called instances `chain` names, is among
`onwardAlong` with its chain, given what `continuing` reads (`onwardVisits_mem`). -/
theorem onwardAlong_mem {reading : Reading} {program : Program} (faithful : Faithful reading program)
    {walk : Kernel.Admission.Flow.Walk} {element : Element}
    (listed : ∀ {target}, Laws.Flow.Continuing program element target → target ∈ continuing program element)
    (empty : (∀ target, ¬ Laws.Flow.Continuing program element target) → continuing program element = [])
    {chain tag : List ElementId} {visit : Laws.Flow.Visit}
    (onward : Laws.Flow.OnwardAlong program (lawWalk walk) chain element visit tag) :
    (ofLaw visit, tag) ∈ Kernel.Admission.Flow.onwardAlong reading program walk element chain := by
  have quietOf : ¬ Laws.Flow.Handler element → handler reading element = false := fun notHandler =>
    Bool.eq_false_iff.mpr fun holds => notHandler (handler_sound faithful holds)
  cases onward with
  | blind onward =>
    simp only [Kernel.Admission.Flow.onwardAlong]
    exact List.mem_map.mpr ⟨_, onwardVisits_mem faithful listed empty onward, rfl⟩
  | next continues =>
    simp only [Kernel.Admission.Flow.onwardAlong]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨_, listed continues, rfl⟩)
  | parent ascends nowhere notHandler named into located =>
    have ascends : walk.ascends = true := ascends
    have into : _ = true := into
    simp only [Kernel.Admission.Flow.onwardAlong]
    refine List.mem_append_right _ ?_
    simp only [ascends, empty nowhere, List.map_nil, List.isEmpty_nil, quietOf notHandler, Bool.not_false,
      Bool.and_self, ite_true, named, into, located, Option.map_some, Option.toList_some, List.mem_singleton, ofLaw]
  | starter ascends nowhere notHandler parentless into located =>
    have ascends : walk.ascends = true := ascends
    have into : _ = true := into
    simp only [Kernel.Admission.Flow.onwardAlong]
    refine List.mem_append_right _ ?_
    simp only [ascends, empty nowhere, List.map_nil, List.isEmpty_nil, quietOf notHandler, Bool.not_false,
      Bool.and_self, ite_true, parentless, into, located, Option.map_some, Option.toList_some, List.mem_singleton, ofLaw]

/-! ## Fuel the order checks read

The order checks read the fuel searches `ancestors`, `declaredIn` and `reaches` bare, with no checker. On an admitted
program none runs out: every parent chain ends within fewer elements than the program holds (`Laws.Flow.ChainEnds`,
`Kernel.Laws.Admission.Scopes.membership_chainEnds`), which bounds both parent-chain searches, and every flow's target is
an element (`references_resolve`), which bounds the rounds of a flow search by the element count. Each answer is
therefore the same at every larger fuel. -/

/-- `ancestors` from a chain that ends within `fuel` Scopes is the same at any larger fuel. -/
theorem ancestors_settled {program : Program} {fuel : Nat} {parent : Option ElementId}
    (ends : Laws.Flow.ChainEnds program fuel parent) : ∀ {more : Nat}, fuel ≤ more →
      ancestors program more parent = ancestors program fuel parent := by
  induction ends with
  | top => intro _ _; rw [ancestors_none, ancestors_none]
  | @up smaller id element found _ ih =>
    intro more bound
    obtain ⟨fewer, rfl⟩ : ∃ fewer, more = fewer + 1 := ⟨more - 1, by omega⟩
    simp only [ancestors, found]
    rw [ih (more := fewer) (by omega)]

/-- On a program whose parent chains all end within fewer elements than it holds, as admission's
(`Kernel.Laws.Admission.Scopes.membership_chainEnds`), the `ancestors` of an element's parent at the element count, the
fuel every order check gives it, are those at any larger fuel. -/
theorem ancestors_admitted {program : Program}
    (ended : ∀ element ∈ program.elements, Laws.Flow.ChainEnds program (program.elements.length - 1) element.header.parent)
    {element : Element} (seated : element ∈ program.elements) {more : Nat} (bound : program.elements.length ≤ more) :
    ancestors program more element.header.parent = ancestors program program.elements.length element.header.parent := by
  rw [ancestors_settled (ended element seated) (more := more) (by omega),
    ancestors_settled (ended element seated) (more := program.elements.length) (by omega)]

/-- A Scope's typed view carries its element's own header, which `Kernel.Laws.Step.scope?_header` proves as `Element`'s
dispatch owner. That module is at guard 15's limit of five direct importers, so neither this module nor
`Kernel.Laws.AdmissionRegistry` imports it, and a statement that needs the fact takes it as this premise, which every
program meets. A cross-cone premise (guard 15), composed with its discharge in `scripts/kernel-compositions.lean`. -/
@[expose] def ScopesHeaded (program : Program) : Prop :=
  ∀ element ∈ program.elements, ∀ header payload, element.scope? = some (header, payload) → element.header = header

/-- `declaredIn` one round further down is the same, where every element of the level lies at least `depth` Scopes deep
and every parent chain ends within `bound < fuel + depth`: an element the further round would add would lie `bound + 1`
Scopes deep. -/
theorem declaredIn_step {program : Program} (canonical : Canonical program) (headed : ScopesHeaded program)
    {bound : Nat} (ended : ∀ element ∈ program.elements, Laws.Flow.ChainEnds program bound element.header.parent) :
    ∀ {fuel depth : Nat} {level : List Element}, bound < fuel + depth →
      (∀ element ∈ level, element ∈ program.elements ∧
        ∀ below < depth, ¬ Laws.Flow.ChainEnds program below element.header.parent) →
      declaredIn program (fuel + 1) level = declaredIn program fuel level := by
  intro fuel
  induction fuel with
  | zero =>
    intro depth level bounded deep
    cases level with
    | nil => rfl
    | cons first _ =>
      obtain ⟨seated, below⟩ := deep first List.mem_cons_self
      exact absurd (ended first seated) (below bound (by omega))
  | succ smaller ih =>
    intro depth level bounded deep
    unfold declaredIn
    refine flatMap_congr fun element held => ?_
    obtain ⟨seated, below⟩ := deep element held
    cases has : element.scope? with
    | none => rfl
    | some pair =>
      obtain ⟨header, payload⟩ := pair
      simp only [Option.map_some, Option.getD_some]
      have same := (headed element seated header payload has).symm
      refine congrArg (element :: ·) (ih (depth := depth + 1) (by omega) fun child inside => ⟨mem_children inside, ?_⟩)
      intro deeper less ends
      rw [children_parent inside, same] at ends
      cases ends with
      | @up shallower _ found_element found rest =>
        rw [canonical.element element seated] at found
        cases found
        exact below shallower (by omega) rest

/-- On a program whose parent chains all end within fewer elements than it holds, `declaredIn` of a level of its
elements at the element count, the fuel every order check gives it, is the same at any larger fuel. -/
theorem declaredIn_admitted {program : Program} (canonical : Canonical program) (headed : ScopesHeaded program)
    (ended : ∀ element ∈ program.elements, Laws.Flow.ChainEnds program (program.elements.length - 1) element.header.parent)
    {level : List Element} (seated : ∀ element ∈ level, element ∈ program.elements) :
    ∀ {more : Nat}, program.elements.length ≤ more →
      declaredIn program more level = declaredIn program program.elements.length level := by
  intro more bound
  induction more with
  | zero =>
    have empty : program.elements.length = 0 := by omega
    rw [empty]
  | succ fewer ih =>
    rcases Nat.lt_or_ge fewer program.elements.length with short | long
    · have equal : program.elements.length = fewer + 1 := by omega
      rw [equal]
    · rw [← ih long]
      cases level with
      | nil => cases fewer <;> rfl
      | cons first _ =>
        have positive : 0 < program.elements.length := List.length_pos_of_mem (seated first List.mem_cons_self)
        exact declaredIn_step canonical headed ended (depth := 0) (by omega)
          fun element held => ⟨seated element held, fun _ none => absurd none (Nat.not_lt_zero _)⟩

/-- An identifier `Program.target?` reads is one of the program's elements. -/
theorem target?_resolves {program : Program} (resolve : TargetsResolve program) {flow : FlowId} {id : ElementId}
    (read : program.target? flow = some id) : ∃ element ∈ program.elements, element.header.id = id := by
  obtain ⟨declared, member, named⟩ := target?_mem read
  obtain ⟨element, looked⟩ := Option.isSome_iff_exists.mp (resolve declared member)
  exact ⟨element, element?_mem looked, named ▸ element?_header looked⟩

/-- A count of the members a weaker test passes is below the count a stronger one passes, when one member passes
only the stronger. -/
theorem countP_lt {α : Type} {weaker stronger : α → Bool} :
    ∀ {list : List α}, (∀ item ∈ list, weaker item = true → stronger item = true) → ∀ {item : α}, item ∈ list →
      stronger item = true → weaker item = false → list.countP weaker < list.countP stronger
  | [], _, _, member, _, _ => absurd member List.not_mem_nil
  | head :: tail, mono, item, member, kept, dropped => by
    simp only [List.countP_cons]
    have le := List.countP_mono_left (l := tail) fun other inside held => mono other (List.mem_cons_of_mem _ inside) held
    rcases List.mem_cons.mp member with same | later
    · subst same
      simp only [kept, dropped, Bool.false_eq_true, ite_false, ite_true]
      omega
    · have lt := countP_lt (fun other inside => mono other (List.mem_cons_of_mem _ inside)) later kept dropped
      cases weak : weaker head
      · cases strong : stronger head <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega
      · simp only [mono head List.mem_cons_self weak, ite_true]
        omega

/-- `raisedCodes`' fuel cut, read as an Error of any code, never answers: each step into a called process adds a
definition `seen` lacks, and `calledProcessFor` picks only the program's processes, so the search is settled once its
fuel exceeds the processes whose definitions `seen` lacks. `escapes` gives it one more than the process count from an
empty `seen` (`raisedCodes_escapes`). -/
theorem raisedCodes_settled {reading : Reading} {program : Program} :
    ∀ {fuel : Nat} {seen : List DefinitionRef} {element : Element},
      program.processes.countP (fun process => !seen.contains process.definition) < fuel →
      Kernel.Admission.Flow.raisedCodes reading program (fuel + 1) seen element =
        Kernel.Admission.Flow.raisedCodes reading program fuel seen element := by
  intro fuel
  induction fuel with
  | zero => intro _ _ short; omega
  | succ smaller ih =>
    intro seen element short
    rw [Kernel.Admission.Flow.raisedCodes, Kernel.Admission.Flow.raisedCodes]
    split
    · rename_i work _
      simp only [List.flatMap_def]
      congr 1
      refine List.map_congr_left fun process kept => ?_
      congr 1
      refine List.map_congr_left fun inner _ => ?_
      obtain ⟨picked, fresh⟩ := List.mem_filter.mp kept
      have seated : process ∈ program.processes := calledProcessFor_mem picked
      have lt := countP_lt (list := program.processes)
        (weaker := fun other => !(process.definition :: seen).contains other.definition)
        (stronger := fun other => !seen.contains other.definition)
        (fun other _ held => by simp_all) seated fresh (by simp)
      rw [ih (by omega)]
    · rfl

/-- `escapes` reads `raisedCodes` at a fuel its cut never answers at (`raisedCodes_settled`): the same at any larger
fuel. -/
theorem raisedCodes_escapes {reading : Reading} {program : Program} {element : Element} :
    ∀ {more : Nat}, program.processes.length + 1 ≤ more →
      Kernel.Admission.Flow.raisedCodes reading program more [] element =
        Kernel.Admission.Flow.raisedCodes reading program (program.processes.length + 1) [] element := by
  intro more bound
  induction more with
  | zero => omega
  | succ fewer ih =>
    rcases Nat.lt_or_ge fewer (program.processes.length + 1) with short | long
    · have equal : program.processes.length + 1 = fewer + 1 := by omega
      rw [equal]
    · rw [← ih long]
      refine raisedCodes_settled ?_
      simp only [List.contains_nil, Bool.not_false, List.countP_true]
      omega

/-! ## What one visit leaves in the answer -/

/-- Whether the admission walk stops at `element`. -/
@[expose] def stopsAt (reading : Reading) (walk : Kernel.Admission.Flow.Walk) (element : Element) : Bool :=
  walk.stop element && !runsThrough reading element

/-- What a visit's run reads and writes, by the walk's account. -/
@[expose] def ranNames (reading : Reading) (program : Program) (walk : Kernel.Admission.Flow.Walk) :
    Kernel.Admission.Flow.Visit → Footprint
  | .fires boundary => { writes := { names := reading.fires boundary } }
  | .passes element => (contribution reading program element).footprint
  | .completes element => (contribution reading program element).footprint
  | .released _ => {}
  | .enters element =>
    if stopsAt reading walk element then { reads := beginReads program element }
    else (contribution reading program element).footprint

/-- The regions a visit removes, by the walk's account. -/
@[expose] def removedBy (reading : Reading) (program : Program) (walk : Kernel.Admission.Flow.Walk) (chain : List ElementId) :
    Kernel.Admission.Flow.Visit → List Withdrawal
  | .fires boundary => interruption program boundary
  | .passes _ => []
  | .released _ => []
  | .completes element => earlyEnd reading element ++ (contributionAlong reading program element chain).withdraws
  | .enters element =>
    (if stopsAt reading walk element then [] else (contributionAlong reading program element chain).withdraws) ++
      removal reading element

/-- The names of the subscriptions a visit opens or ends by beginning or completing its element. -/
@[expose] def lifetimeNames (reading : Reading) (program : Program) (walk : Kernel.Admission.Flow.Walk) :
    Kernel.Admission.Flow.Visit → NameSet
  | .enters element => (subscriptionNames program true (heldSubscriptions program true element)).union
      (if stopsAt reading walk element then {} else subscriptionNames program false (heldSubscriptions program false element))
  | .completes element => subscriptionNames program false (heldSubscriptions program false element)
  | .fires _ => {}
  | .passes _ => {}
  | .released _ => {}

/-- Whether a token that runs through `element` may end there: it goes on nowhere and, a Scope, begins nothing. -/
@[expose] def endsHere (program : Program) (element : Element) : Bool :=
  (Kernel.Admission.Flow.continuing program element ++
    ((element.scope?).map fun (header, _) => program.enteredChildren header.id).getD []).isEmpty

/-- The answer `found` holds everything the visit `visit` does: what its run reads and writes, the regions it removes, the
names of what it opens or ends, and the elements it begins and runs. -/
structure Counted (reading : Reading) (program : Program) (walk : Kernel.Admission.Flow.Walk) (found : Closure)
    (visit : Kernel.Admission.Flow.Visit) (chain : List ElementId) : Prop where
  reads : NamesWithin (ranNames reading program walk visit).reads found.footprint.reads
  writes : NamesWithin (ranNames reading program walk visit).writes found.footprint.writes
  lifetime : NamesWithin (lifetimeNames reading program walk visit) found.footprint.reads
  removed : ∀ withdrawal ∈ removedBy reading program walk chain visit, withdrawal ∈ found.withdraws
  ended : NamesWithin (endedBy reading program (removedBy reading program walk chain visit)) found.footprint.reads
  begun : ∀ element, visit = .enters element → element.header.id ∈ found.begun ∧
    ∀ wakes ∈ opened program element (stopsAt reading walk element), wakes ∈ found.wakes
  completed : ∀ element, (visit = .completes element ∨ (visit = .enters element ∧ stopsAt reading walk element = false)) →
    element.header.id ∈ found.completed
  ends : ∀ element, visit = .enters element → stopsAt reading walk element = false → endsHere program element = true →
    found.ends = true

/-- `after` holds what `before` does. -/
structure Keeps (before after : Closure) : Prop where
  reads : NamesWithin before.footprint.reads after.footprint.reads
  writes : NamesWithin before.footprint.writes after.footprint.writes
  withdraws : ∀ withdrawal ∈ before.withdraws, withdrawal ∈ after.withdraws
  begun : ∀ id ∈ before.begun, id ∈ after.begun
  completed : ∀ id ∈ before.completed, id ∈ after.completed
  wakes : ∀ visit ∈ before.wakes, visit ∈ after.wakes
  ends : before.ends = true → after.ends = true

theorem Counted.keep {reading : Reading} {program : Program} {walk : Kernel.Admission.Flow.Walk} {before after : Closure}
    {visit : Kernel.Admission.Flow.Visit} {chain : List ElementId} (counted : Counted reading program walk before visit chain)
    (keeps : Keeps before after) : Counted reading program walk after visit chain where
  reads := counted.reads.trans keeps.reads
  writes := counted.writes.trans keeps.writes
  lifetime := counted.lifetime.trans keeps.reads
  removed withdrawal inside := keeps.withdraws _ (counted.removed withdrawal inside)
  ended := counted.ended.trans keeps.reads
  begun element same := ⟨keeps.begun _ (counted.begun element same).1, fun wakes inside =>
    keeps.wakes _ ((counted.begun element same).2 wakes inside)⟩
  completed element ran := keeps.completed _ (counted.completed element ran)
  ends element same goes nowhere := keeps.ends (counted.ends element same goes nowhere)

/-- Every visit `found` took is counted in it. -/
@[expose] def Counts (reading : Reading) (program : Program) (walk : Kernel.Admission.Flow.Walk) (found : Closure) : Prop :=
  ∀ taken ∈ found.taken, Counted reading program walk found taken.1 taken.2

theorem Counts.step {reading : Reading} {program : Program} {walk : Kernel.Admission.Flow.Walk} {before after : Closure}
    (counts : Counts reading program walk before) {visit : Kernel.Admission.Flow.Visit} {chain : List ElementId}
    (took : after.taken = (visit, chain) :: before.taken) (keeps : Keeps before after)
    (counted : Counted reading program walk after visit chain) : Counts reading program walk after := by
  intro taken inside
  rw [took] at inside
  rcases List.mem_cons.mp inside with rfl | earlier
  · exact counted
  · exact (counts taken earlier).keep keeps

/-- The answer the walk gives for `found`: what its writes evaluate is read. -/
@[expose] def Woken (program : Program) (found : Closure) : Prop :=
  NamesWithin (wokenReads program found.footprint.writes) found.footprint.reads

private theorem finished {reading : Reading} {program : Program} {walk : Kernel.Admission.Flow.Walk} {found : Closure}
    (counts : Counts reading program walk found) {answer : Closure}
    (made : answer = { found with footprint := found.footprint.union { reads := wokenReads program found.footprint.writes } }) :
    Counts reading program walk answer ∧ Woken program answer := by
  subst made
  have same := footprint_reads found.footprint (wokenReads program found.footprint.writes)
  refine ⟨fun taken inside => (counts taken inside).keep ⟨(footprint_left _ _).1, ?_,
    fun _ => id, fun _ => id, fun _ => id, fun _ => id, id⟩, ?_⟩
  · show NamesWithin _ (found.footprint.union _).writes
    rw [same]
    exact NamesWithin.refl _
  · show NamesWithin (wokenReads program (found.footprint.union _).writes) _
    rw [same]
    exact (footprint_right found.footprint { reads := wokenReads program found.footprint.writes }).1

private theorem take_new {α : Type} (new old : List α) : (new ++ old).take ((new ++ old).length - old.length) = new := by
  rw [List.length_append, Nat.add_sub_cancel, List.take_left]

/-- One more visit counts in the answer, whose footprint is `base`, which holds the earlier one and the visit's run, with the
names its subscriptions' openings and endings read. -/
private theorem visit_counts {reading : Reading} {program : Program} {walk : Kernel.Admission.Flow.Walk}
    {found after : Closure} (counts : Counts reading program walk found) {visit : Kernel.Admission.Flow.Visit}
    {chain : List ElementId} (took : after.taken = (visit, chain) :: found.taken) (base : Footprint)
    (foot : after.footprint = base.union
      { reads := (lifetimeNames reading program walk visit).union (endedBy reading program (removedBy reading program walk chain visit)) })
    (kept : NamesWithin found.footprint.reads base.reads ∧ NamesWithin found.footprint.writes base.writes)
    (ran : NamesWithin (ranNames reading program walk visit).reads base.reads ∧
      NamesWithin (ranNames reading program walk visit).writes base.writes)
    (removed : after.withdraws = removedBy reading program walk chain visit ++ found.withdraws)
    (begun : (∀ id ∈ found.begun, id ∈ after.begun) ∧ ∀ element, visit = .enters element → element.header.id ∈ after.begun)
    (opens : (∀ wakes ∈ found.wakes, wakes ∈ after.wakes) ∧ ∀ element, visit = .enters element →
      ∀ wakes ∈ opened program element (stopsAt reading walk element), wakes ∈ after.wakes)
    (completed : (∀ id ∈ found.completed, id ∈ after.completed) ∧ ∀ element,
      (visit = .completes element ∨ (visit = .enters element ∧ stopsAt reading walk element = false)) →
        element.header.id ∈ after.completed)
    (ends : (found.ends = true → after.ends = true) ∧ ∀ element, visit = .enters element →
      stopsAt reading walk element = false → endsHere program element = true → after.ends = true) :
    Counts reading program walk after := by
  have reads : ∀ {names : NameSet}, NamesWithin names base.reads → NamesWithin names after.footprint.reads :=
    fun within => foot ▸ within.trans (footprint_left _ _).1
  have writes : ∀ {names : NameSet}, NamesWithin names base.writes → NamesWithin names after.footprint.writes :=
    fun within => foot ▸ within.trans (footprint_left _ _).2
  have added : NamesWithin ((lifetimeNames reading program walk visit).union
      (endedBy reading program (removedBy reading program walk chain visit))) after.footprint.reads :=
    foot ▸ (footprint_right base { reads := _ }).1
  refine counts.step took
    ⟨reads kept.1, writes kept.2, fun _ inside => removed ▸ List.mem_append_right _ inside, begun.1, completed.1, opens.1, ends.1⟩
    ⟨reads ran.1, writes ran.2, (NamesWithin.refl _).left.trans added, fun _ inside => removed ▸ List.mem_append_left _ inside,
      (NamesWithin.refl _).right.trans added, fun element same => ⟨begun.2 element same, opens.2 element same⟩, completed.2, ends.2⟩

private theorem search_counts {reading : Reading} {program : Program} {walk : Kernel.Admission.Flow.Walk} :
    ∀ (fuel : Nat) (frontier : List Taken) (seen : List ((Nat × ElementId) × List ElementId)) (found : Closure)
      (armed : Bool), Counts reading program walk found →
        Counts reading program walk (Kernel.Admission.Flow.closureWalk.go reading program walk fuel frontier seen found armed) ∧
          Woken program (Kernel.Admission.Flow.closureWalk.go reading program walk fuel frontier seen found armed) := by
  intro fuel
  induction fuel with
  | zero => intro frontier _ found _ counts; cases frontier <;> exact finished counts rfl
  | succ fuel ih =>
    intro frontier seen found armed counts
    cases frontier with
    | nil => exact finished counts rfl
    | cons head rest =>
      obtain ⟨visit, chain⟩ := head
      rw [Kernel.Admission.Flow.closureWalk.go]
      split
      · exact ih _ _ _ _ counts
      · cases visit with
        | fires boundary =>
          refine ih _ _ _ _ (visit_counts counts (visit := .fires boundary) (chain := chain) rfl (found.footprint.union { writes := { names := reading.fires boundary } })
            (by dsimp only [lifetimeNames, removedBy]; rw [take_new])
            (footprint_left _ _) (footprint_right _ _) rfl ⟨fun _ => id, fun _ same => (nomatch same)⟩ ⟨fun _ => id, fun _ same => (nomatch same)⟩
            ⟨fun _ => id, fun _ same => same.elim (fun same => (nomatch same)) fun same => (nomatch same.1)⟩
            ⟨id, fun _ same => (nomatch same)⟩)
        | passes element =>
          refine ih _ _ _ _ (visit_counts counts (visit := .passes element) (chain := chain) rfl (found.footprint.union (contribution reading program element).footprint)
            (by dsimp only [lifetimeNames, removedBy]; rw [take_new]; rfl)
            (footprint_left _ _) (footprint_right _ _) rfl ⟨fun _ => id, fun _ same => (nomatch same)⟩ ⟨fun _ => id, fun _ same => (nomatch same)⟩
            ⟨fun _ => id, fun _ same => same.elim (fun same => (nomatch same)) fun same => (nomatch same.1)⟩
            ⟨id, fun _ same => (nomatch same)⟩)
        | released element =>
          refine ih _ _ _ _ (visit_counts counts (visit := .released element) (chain := chain) rfl (found.footprint)
            (by dsimp only [lifetimeNames, removedBy]; rw [Nat.sub_self, List.take_zero])
            ⟨NamesWithin.refl _, NamesWithin.refl _⟩ ⟨NamesWithin.empty _, NamesWithin.empty _⟩ rfl ⟨fun _ => id, fun _ same => (nomatch same)⟩ ⟨fun _ => id, fun _ same => (nomatch same)⟩
            ⟨fun _ => id, fun _ same => same.elim (fun same => (nomatch same)) fun same => (nomatch same.1)⟩
            ⟨id, fun _ same => (nomatch same)⟩)
        | completes element =>
          refine ih _ _ _ _ (visit_counts counts (visit := .completes element) (chain := chain) rfl
            (found.footprint.union (contribution reading program element).footprint)
            (by dsimp only [lifetimeNames, removedBy]; rw [← List.append_assoc, take_new]; rfl)
            (footprint_left _ _) (footprint_right _ _) (List.append_assoc ..).symm ⟨fun _ => id, fun _ same => (nomatch same)⟩
            ⟨fun _ => id, fun _ same => (nomatch same)⟩
            ⟨fun _ => List.mem_cons_of_mem _, fun _ same => ?_⟩ ⟨id, fun _ same => (nomatch same)⟩)
          rcases same with same | same
          · cases same; exact List.mem_cons_self
          · cases same.1
        | enters element =>
          have begins : ∀ other : Element, Kernel.Admission.Flow.Visit.enters element = .enters other →
              other.header.id ∈ element.header.id :: found.begun := fun _ same => by cases same; exact List.mem_cons_self
          have opens : ∀ other : Element, Kernel.Admission.Flow.Visit.enters element = .enters other →
              ∀ wakes ∈ opened program other (stopsAt reading walk other),
                wakes ∈ found.wakes ++ opened program element (stopsAt reading walk element) := fun _ same wakes inside => by
            cases same; exact List.mem_append_right _ inside
          cases halted : stopsAt reading walk element with
          | true =>
            have halted' : (walk.stop element && !runsThrough reading element) = true := halted
            simp only [halted', ite_true]
            refine ih _ _ _ _ (visit_counts counts (visit := .enters element) (chain := chain) rfl
              (found.footprint.union { reads := beginReads program element })
              (by dsimp only [lifetimeNames, removedBy]; rw [take_new, halted]; rfl)
              (footprint_left _ _) ?_
              (by dsimp only [removedBy]; rw [halted]; rfl) ⟨fun _ => List.mem_cons_of_mem _, begins⟩
              ⟨fun _ => List.mem_append_left _, halted ▸ opens⟩ ⟨fun _ => id, fun _ same => ?_⟩
              ⟨id, fun _ same goes => by cases same; rw [halted] at goes; cases goes⟩)
            · simp only [ranNames, halted, ite_true]
              exact footprint_right found.footprint { reads := beginReads program element }
            · rcases same with same | ⟨same, runs⟩
              · cases same
              · cases same; rw [halted] at runs; cases runs
          | false =>
            have halted' : (walk.stop element && !runsThrough reading element) = false := halted
            simp only [halted', Bool.false_eq_true, ite_false]
            refine ih _ _ _ _ (visit_counts counts (visit := .enters element) (chain := chain) rfl
              (found.footprint.union (contribution reading program element).footprint)
              (by dsimp only [lifetimeNames, removedBy]; rw [← List.append_assoc, take_new, halted]; rfl)
              (footprint_left _ _) ?_
              (by dsimp only [removedBy]; rw [halted]; exact (List.append_assoc ..).symm) ⟨fun _ => List.mem_cons_of_mem _, begins⟩
              ⟨fun _ => List.mem_append_left _, halted ▸ opens⟩ ⟨fun _ => List.mem_cons_of_mem _, fun _ same => ?_⟩
              ⟨fun ended => Bool.or_eq_true_iff.mpr (.inl ended), fun _ same _ nowhere => by
                cases same; exact Bool.or_eq_true_iff.mpr (.inr nowhere)⟩)
            · simp only [ranNames, halted, Bool.false_eq_true, ite_false]
              exact footprint_right _ _
            · rcases same with same | ⟨same, _⟩
              · cases same
              · cases same; exact List.mem_cons_self

theorem closureWalk_counts {reading : Reading} {program : Program} {walk : Kernel.Admission.Flow.Walk}
    {begun : List Kernel.Admission.Flow.Visit} :
    Counts reading program walk (closureWalk reading program walk begun) ∧
      Woken program (closureWalk reading program walk begun) := by
  unfold closureWalk
  exact search_counts _ _ _ _ _ fun _ inside => (nomatch inside)

/-! ## The search takes only the program's own visits -/

/-- `visit` visits an element of the program, or a boundary one of them declares. -/
@[expose] def Owned (program : Program) (visit : Kernel.Admission.Flow.Visit) : Prop :=
  ∃ own, ofLaw own = visit ∧ Seated program own

theorem Owned.enters {program : Program} {element : Element} (member : element ∈ program.elements) :
    Owned program (.enters element) := ⟨.enters element, rfl, member⟩

theorem Owned.completes {program : Program} {element : Element} (member : element ∈ program.elements) :
    Owned program (.completes element) := ⟨.completes element, rfl, member⟩

theorem Owned.passes {program : Program} {element : Element} (member : element ∈ program.elements) :
    Owned program (.passes element) := ⟨.passes element, rfl, member⟩

theorem Owned.released {program : Program} {element : Element} (member : element ∈ program.elements) :
    Owned program (.released element) := ⟨.released element, rfl, member⟩

theorem Owned.fires {program : Program} {host : Element} {boundary : Boundary} (member : host ∈ program.elements)
    (inside : boundary ∈ (host.envelope?.map (·.boundaries)).getD []) : Owned program (.fires boundary) := by
  cases has : host.envelope? with
  | none => rw [has] at inside; cases inside
  | some envelope => rw [has] at inside; exact ⟨.fires boundary, rfl, host, member, envelope, has, inside⟩

theorem Owned.element {program : Program} {element : Element} {visit : Kernel.Admission.Flow.Visit}
    (owned : Owned program visit) (same : visit = .enters element ∨ visit = .completes element ∨ visit = .released element ∨
      visit = .passes element) : element ∈ program.elements := by
  obtain ⟨own, rfl, seated⟩ := owned
  cases own <;> simp_all [ofLaw, Seated]

theorem flowTargets_own {program : Program} {flows : List FlowId} :
    ∀ target ∈ Kernel.Admission.Flow.flowTargets program flows, target ∈ program.elements := fun _ inside => by
  obtain ⟨_, _, _, ⟨_, located⟩⟩ := targets_iff.mp inside
  exact element?_mem located

private theorem starting_own {level : List Element} {starts : Subscription → Bool} :
    ∀ start ∈ Kernel.Admission.Flow.startingSubProcesses level starts, start ∈ level := fun _ inside => by
  unfold Kernel.Admission.Flow.startingSubProcesses at inside
  exact (List.mem_filter.mp inside).1

private theorem ancestors_own {program : Program} {fuel : Nat} {parent : Option ElementId} :
    ∀ member ∈ Kernel.Admission.Flow.ancestors program fuel parent, member ∈ program.elements := fun _ inside =>
  element?_mem (ancestors_found inside)

private theorem calledLevel_own {program : Program} {element : Element} :
    ∀ child ∈ Kernel.Admission.Flow.calledLevel program element, child ∈ program.elements := fun _ inside => by
  unfold Kernel.Admission.Flow.calledLevel at inside
  cases called : element.activity?.bind fun (_, payload) => payload.work.call? with
  | none => simp only [called, Option.map_none, Option.getD_none, List.not_mem_nil] at inside
  | some work =>
    simp only [called, Option.map_some, Option.getD_some] at inside
    obtain ⟨_, _, child⟩ := List.mem_flatMap.mp inside
    exact mem_processChildren child

private theorem callers_own {program : Program} {process : CalledProcess} :
    ∀ call ∈ Kernel.Admission.Flow.callers program process, call ∈ program.elements := fun _ inside => by
  unfold Kernel.Admission.Flow.callers at inside
  exact (List.mem_filter.mp inside).1

private theorem handlersOf_own {reading : Reading} {program : Program} {thrower : Element} :
    ∀ handler ∈ Kernel.Admission.Flow.handlersOf reading program thrower, handler ∈ program.elements := fun _ inside => by
  unfold Kernel.Admission.Flow.handlersOf at inside
  refine declaredIn_mem ?_ _ (List.mem_filter.mp inside).1
  intro member held
  split at held
  · exact mem_children held
  · exact mem_siblings held

private theorem catching_own {program : Program} {picks : Subscription → Bool} :
    ∀ visit ∈ program.elements.flatMap (Kernel.Admission.Flow.catching picks), Owned program visit := fun visit inside => by
  obtain ⟨element, member, caught⟩ := List.mem_flatMap.mp inside
  unfold Kernel.Admission.Flow.catching at caught
  simp only [List.mem_append, Option.mem_toList, Option.map_eq_some_iff, List.mem_map, List.mem_filter] at caught
  rcases caught with (⟨_, _, rfl⟩ | ⟨boundary, ⟨held, _⟩, rfl⟩) | ⟨_, _, rfl⟩
  · exact .completes member
  · exact .fires member held
  · exact .enters member

theorem conditionalCatches_own {program : Program} :
    ∀ visit ∈ Kernel.Admission.Flow.conditionalCatches program, Owned program visit := fun visit inside => by
  unfold Kernel.Admission.Flow.conditionalCatches at inside
  exact catching_own visit inside

private theorem signalsCaught_own {program : Program} {element : Element} :
    ∀ visit ∈ Kernel.Admission.Flow.signalsCaught program element, Owned program visit := fun visit inside => by
  unfold Kernel.Admission.Flow.signalsCaught at inside
  split at inside
  · exact catching_own visit inside
  · cases inside

private theorem levelCatchers_own {reading : Reading} {program : Program} {element : Element} (member : element ∈ program.elements) :
    ∀ visit ∈ Kernel.Admission.Flow.catchers.levelCatchers reading program element, Owned program visit := fun visit inside => by
  unfold Kernel.Admission.Flow.catchers.levelCatchers at inside
  have chained : ∀ host ∈ (if element.envelope?.isSome then [element] else []) ++
      Kernel.Admission.Flow.ancestors program program.elements.length element.header.parent, host ∈ program.elements := by
    intro host held
    rcases List.mem_append.mp held with own | above
    · split at own
      · exact List.mem_singleton.mp own ▸ member
      · cases own
    · exact ancestors_own host above
  rcases List.mem_append.mp inside with atHost | level
  · obtain ⟨host, held, caught⟩ := List.mem_flatMap.mp atHost
    rcases List.mem_append.mp caught with boundary | start
    · obtain ⟨boundary, kept, same⟩ := List.mem_flatMap.mp boundary
      simp only [List.mem_cons, List.not_mem_nil, or_false] at same
      rcases same with rfl | rfl
      · exact .fires (chained host held) (List.mem_filter.mp kept).1
      · exact .passes (chained host held)
    · cases has : host.scope? with
      | none => simp only [has, Option.map_none, Option.getD_none, List.not_mem_nil] at start
      | some pair =>
        simp only [has, Option.map_some, Option.getD_some] at start
        obtain ⟨started, starting, rfl⟩ := List.mem_map.mp start
        exact .enters (mem_children (starting_own _ starting))
  · obtain ⟨started, starting, rfl⟩ := List.mem_map.mp level
    exact .enters (mem_siblings (starting_own _ starting))

private theorem catchers_own {reading : Reading} {program : Program} : ∀ {fuel : Nat} {element : Element},
    element ∈ program.elements → ∀ visit ∈ Kernel.Admission.Flow.catchers reading program element fuel, Owned program visit := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ inside; simp only [Kernel.Admission.Flow.catchers, List.not_mem_nil] at inside
  | succ fuel ih =>
    intro element member visit inside
    simp only [Kernel.Admission.Flow.catchers] at inside
    rcases List.mem_append.mp inside with own | outward
    · exact levelCatchers_own member visit own
    · revert outward
      cases Kernel.Program.processOf _ _ with
      | none => intro outward; cases outward
      | some process =>
        intro outward
        obtain ⟨call, calling, either⟩ := List.mem_flatMap.mp outward
        have called := callers_own call calling
        rcases List.mem_cons.mp either with rfl | further
        · exact .passes called
        · exact ih called visit further

private theorem catchersAlong_own {reading : Reading} {program : Program} : ∀ {chain : List ElementId} {element : Element},
    element ∈ program.elements → ∀ taken ∈ Kernel.Admission.Flow.catchersAlong reading program element chain,
      Owned program taken.1 := by
  intro chain
  induction chain with
  | nil =>
    intro element member taken inside
    simp only [Kernel.Admission.Flow.catchersAlong] at inside
    obtain ⟨visit, caught, rfl⟩ := List.mem_map.mp inside
    exact catchers_own member visit caught
  | cons id rest ih =>
    intro element member taken inside
    simp only [Kernel.Admission.Flow.catchersAlong] at inside
    rcases List.mem_append.mp inside with own | outward
    · obtain ⟨visit, caught, rfl⟩ := List.mem_map.mp own
      exact levelCatchers_own member visit caught
    · split at outward
      · rename_i call located
        rcases List.mem_cons.mp outward with rfl | further
        · exact .passes (element?_mem located)
        · exact ih (element?_mem located) taken further
      · cases outward

private theorem besides_own {reading : Reading} {program : Program} {element : Element} {completes : Bool} :
    ∀ visit ∈ Kernel.Admission.Flow.beyond.besides reading program element completes, Owned program visit := fun visit inside => by
  unfold Kernel.Admission.Flow.beyond.besides at inside
  rcases List.mem_append.mp inside with handled | caught
  · rcases List.mem_append.mp handled with compensated | continued
    · split at compensated
      · obtain ⟨handler, held, rfl⟩ := List.mem_map.mp compensated
        exact .enters (handlersOf_own handler held)
      · cases compensated
    · split at continued
      · obtain ⟨thrower, throws, either⟩ := List.mem_flatMap.mp continued
        rcases List.mem_append.mp either with fellow | trigger
        · obtain ⟨handler, held, rfl⟩ := List.mem_map.mp fellow
          exact .enters (handlersOf_own handler held)
        · exact List.mem_singleton.mp trigger ▸ .completes (List.mem_filter.mp throws).1
      · cases continued
  · exact signalsCaught_own visit caught

theorem beyondAlong_own {reading : Reading} {program : Program} {element : Element} {chain : List ElementId}
    (member : element ∈ program.elements) :
    ∀ taken ∈ Kernel.Admission.Flow.beyondAlong reading program element chain, Owned program taken.1 := fun taken inside => by
  unfold Kernel.Admission.Flow.beyondAlong at inside
  rcases List.mem_append.mp inside with raised | besides
  · split at raised
    · exact catchersAlong_own member taken raised
    · cases raised
  · obtain ⟨visit, made, rfl⟩ := List.mem_map.mp besides
    exact besides_own visit made

theorem beyond_own {reading : Reading} {program : Program} {element : Element} (member : element ∈ program.elements)
    {completes : Bool} : ∀ visit ∈ Kernel.Admission.Flow.beyond reading program element completes, Owned program visit :=
  fun visit inside => by
    unfold Kernel.Admission.Flow.beyond at inside
    rcases List.mem_append.mp inside with raised | besides
    · split at raised
      · exact catchers_own member visit raised
      · cases raised
    · exact besides_own visit besides

theorem onwardAlong_own {reading : Reading} {program : Program} {walk : Kernel.Admission.Flow.Walk} {element : Element}
    {chain : List ElementId} :
    ∀ taken ∈ Kernel.Admission.Flow.onwardAlong reading program walk element chain, Owned program taken.1 := fun taken inside => by
  have next : ∀ target ∈ Kernel.Admission.Flow.continuing program element, target ∈ program.elements := fun target held => by
    unfold Kernel.Admission.Flow.continuing at held
    exact flowTargets_own target held
  unfold Kernel.Admission.Flow.onwardAlong at inside
  split at inside
  · obtain ⟨visit, made, rfl⟩ := List.mem_map.mp inside
    unfold Kernel.Admission.Flow.onwardVisits at made
    rcases List.mem_append.mp made with onward | ascent
    · obtain ⟨target, held, rfl⟩ := List.mem_map.mp onward
      exact .enters (next target held)
    · split at ascent
      · split at ascent
        · split at ascent
          · obtain ⟨scope, located, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp ascent)
            exact .completes (element?_mem located)
          · cases ascent
        · revert ascent
          cases Kernel.Program.processOf _ _ with
          | none => intro ascent; cases ascent
          | some process =>
            intro ascent
            obtain ⟨call, calling, rfl⟩ := List.mem_map.mp ascent
            exact .completes (callers_own call (List.mem_filter.mp calling).1)
      · cases ascent
  · rcases List.mem_append.mp inside with onward | ascent
    · obtain ⟨target, held, rfl⟩ := List.mem_map.mp onward
      exact .enters (next target held)
    · split at ascent
      · split at ascent
        · split at ascent
          · obtain ⟨scope, located, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp ascent)
            exact .completes (element?_mem located)
          · cases ascent
        · split at ascent
          · obtain ⟨scope, located, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp ascent)
            exact .completes (element?_mem located)
          · cases ascent
      · cases ascent

theorem onwardVisits_own {reading : Reading} {program : Program} {walk : Kernel.Admission.Flow.Walk} {element : Element} :
    ∀ visit ∈ Kernel.Admission.Flow.onwardVisits reading program walk element, Owned program visit := fun visit inside =>
  onwardAlong_own (chain := []) (visit, []) (by
    unfold Kernel.Admission.Flow.onwardAlong
    exact List.mem_map.mpr ⟨visit, inside, rfl⟩)

theorem firedAlong_own {program : Program} {boundary : Boundary} {chain : List ElementId} :
    ∀ taken ∈ Kernel.Admission.Flow.firedAlong program boundary chain, Owned program taken.1 := fun taken inside => by
  unfold Kernel.Admission.Flow.firedAlong at inside
  obtain ⟨target, held, rfl⟩ := List.mem_map.mp inside
  exact .enters (flowTargets_own target held)

theorem calledEntry_own {program : Program} {element : Element} :
    ∀ visit ∈ Kernel.Admission.Flow.calledEntry program element, Owned program visit := fun visit inside => by
  unfold Kernel.Admission.Flow.calledEntry at inside
  rcases List.mem_append.mp inside with starts | conditions
  · obtain ⟨child, held, rfl⟩ := List.mem_map.mp starts
    unfold Kernel.Admission.Flow.calledStarts at held
    exact .enters (calledLevel_own child (List.mem_filter.mp held).1)
  · obtain ⟨child, held, rfl⟩ := List.mem_map.mp conditions
    exact .enters (calledLevel_own child (starting_own child held))

theorem entering_own {reading : Reading} {program : Program} {element : Element} (member : element ∈ program.elements) :
    ∀ visit ∈ Kernel.Admission.Flow.entering reading program element, Owned program visit := fun visit inside => by
  unfold Kernel.Admission.Flow.entering at inside
  rcases List.mem_append.mp inside with made | empty
  · rcases List.mem_append.mp made with made | nested
    · rcases List.mem_append.mp made with conditions | arms
      · obtain ⟨boundary, held, rfl⟩ := List.mem_map.mp conditions
        exact .fires member (List.mem_filter.mp held).1
      · split at arms
        · obtain ⟨arm, held, made⟩ := List.mem_flatMap.mp arms
          split at made
          · exact List.mem_singleton.mp made ▸ .completes (flowTargets_own arm held)
          · cases made
        · cases arms
    · cases has : element.scope? with
      | none => simp only [has, Option.map_none, Option.getD_none, List.not_mem_nil] at nested
      | some pair =>
        obtain ⟨header, _⟩ := pair
        simp only [has, Option.map_some, Option.getD_some] at nested
        rcases List.mem_append.mp nested with children | starts
        · obtain ⟨child, held, rfl⟩ := List.mem_map.mp children
          rw [enteredChildren_eq] at held
          exact .enters (mem_children (List.mem_filter.mp held).1)
        · obtain ⟨child, held, rfl⟩ := List.mem_map.mp starts
          exact .enters (mem_children (starting_own child held))
  · split at empty
    · exact List.mem_singleton.mp empty ▸ .completes member
    · cases empty

theorem releasedBy_own {program : Program} {written : NameSet} {mayWait : Element → Bool} :
    ∀ visit ∈ Kernel.Admission.Flow.releasedBy program written mayWait, Owned program visit := fun visit inside => by
  unfold Kernel.Admission.Flow.releasedBy at inside
  obtain ⟨element, held, rfl⟩ := List.mem_map.mp inside
  exact .released (List.mem_filter.mp held).1

/-- Every resumption `opened` lists is the program's own. -/
theorem opened_own {program : Program} {element : Element} (member : element ∈ program.elements) {halts : Bool} :
    ∀ visit ∈ opened program element halts, Owned program visit := fun visit inside => by
  unfold Kernel.Admission.Flow.opened at inside
  simp only [List.mem_append] at inside
  rcases inside with (((caught | attached) | arms) | started) | called
  · split at caught
    · exact List.mem_singleton.mp caught ▸ .completes member
    · cases caught
  · split at attached
    · obtain ⟨boundary, held, rfl⟩ := List.mem_map.mp attached
      exact .fires member (List.mem_filter.mp held).1
    · cases attached
  · split at arms
    · obtain ⟨arm, held, rfl⟩ := List.mem_map.mp arms
      exact .completes (flowTargets_own arm (List.mem_filter.mp held).1)
    · cases arms
  · cases has : element.scope? with
    | none => simp only [has, Option.map_none, Option.getD_none, List.not_mem_nil] at started
    | some pair =>
      simp only [has, Option.map_some, Option.getD_some] at started
      obtain ⟨start, held, rfl⟩ := List.mem_map.mp started
      exact .enters (mem_children (starting_own start held))
  · obtain ⟨start, held, rfl⟩ := List.mem_map.mp called
    exact .enters (calledLevel_own start (starting_own start held))

/-- Every visit `found` took is the program's own. -/
@[expose] def OwnsAll (program : Program) (list : List Taken) : Prop := ∀ taken ∈ list, Owned program taken.1

private theorem search_owns {reading : Reading} {program : Program} {walk : Kernel.Admission.Flow.Walk} :
    ∀ (fuel : Nat) (frontier : List Taken) (seen : List ((Nat × ElementId) × List ElementId)) (found : Closure)
      (armed : Bool), OwnsAll program found.taken → (∀ visit ∈ found.wakes, Owned program visit) → OwnsAll program frontier →
        OwnsAll program (Kernel.Admission.Flow.closureWalk.go reading program walk fuel frontier seen found armed).taken ∧
          ∀ visit ∈ (Kernel.Admission.Flow.closureWalk.go reading program walk fuel frontier seen found armed).wakes,
            Owned program visit := by
  intro fuel
  induction fuel with
  | zero => intro frontier _ found _ took woken _; cases frontier <;> exact ⟨took, woken⟩
  | succ fuel ih =>
    intro frontier seen found armed took woken waiting
    cases frontier with
    | nil => exact ⟨took, woken⟩
    | cons head rest =>
      obtain ⟨visit, chain⟩ := head
      have own : Owned program visit := waiting _ List.mem_cons_self
      have later : OwnsAll program rest := fun taken inside => waiting taken (List.mem_cons_of_mem _ inside)
      have grown : OwnsAll program ((visit, chain) :: found.taken) := fun taken inside => by
        rcases List.mem_cons.mp inside with rfl | earlier
        · exact own
        · exact took taken earlier
      have extends_ : ∀ {next released : List Taken} {arms : Bool}, OwnsAll program next → OwnsAll program released →
          OwnsAll program (rest ++ if arms = true then
            next ++ released ++ (Kernel.Admission.Flow.conditionalCatches program).map (·, []) else next ++ released) := by
        intro next released arms ownNext ownReleased taken inside
        rcases List.mem_append.mp inside with earlier | made
        · exact later taken earlier
        · have either : ∀ taken ∈ next ++ released, Owned program taken.1 := fun taken held =>
            (List.mem_append.mp held).elim (ownNext taken) (ownReleased taken)
          split at made
          · rcases List.mem_append.mp made with made | armed
            · exact either taken made
            · obtain ⟨caught, held, rfl⟩ := List.mem_map.mp armed
              exact conditionalCatches_own caught held
          · exact either taken made
      have releases : ∀ {written : NameSet} {mayWait : Element → Bool} {fresh : Kernel.Admission.Flow.Visit → Bool},
          OwnsAll program (((Kernel.Admission.Flow.releasedBy program written mayWait).filter fresh).map (·, [])) := by
        intro _ _ _ taken inside
        obtain ⟨released, held, rfl⟩ := List.mem_map.mp inside
        exact releasedBy_own released (List.mem_filter.mp held).1
      have along : ∀ {visits : List Kernel.Admission.Flow.Visit} {tag : List ElementId}, (∀ visit ∈ visits, Owned program visit) →
          OwnsAll program (visits.map (·, tag)) := fun owns taken inside => by
        obtain ⟨visit, held, rfl⟩ := List.mem_map.mp inside
        exact owns visit held
      have both : ∀ {first second : List Taken}, OwnsAll program first → OwnsAll program second →
          OwnsAll program (first ++ second) := fun one two taken inside => (List.mem_append.mp inside).elim (one taken) (two taken)
      rw [Kernel.Admission.Flow.closureWalk.go]
      split
      · exact ih _ _ _ _ took woken later
      · cases visit with
        | fires boundary => exact ih _ _ _ _ grown woken (extends_ firedAlong_own releases)
        | passes element => exact ih _ _ _ _ grown woken (extends_ (fun _ inside => (nomatch inside)) releases)
        | released element =>
          exact ih _ _ _ _ grown woken (extends_ (fun _ inside => List.mem_singleton.mp inside ▸
            .enters (own.element (.inr (.inr (.inl rfl))))) releases)
        | completes element =>
          have member := own.element (.inr (.inl rfl))
          refine ih _ _ _ _ grown woken (extends_ (both (both onwardAlong_own (beyondAlong_own member)) fun taken inside => ?_) releases)
          split at inside
          · exact List.mem_singleton.mp inside ▸ .enters member
          · cases inside
        | enters element =>
          have member := own.element (.inl rfl)
          have entry := both (along (tag := chain) (entering_own (reading := reading) member))
            (along (tag := Kernel.Admission.Flow.calledChain element.header.id chain) (calledEntry_own (element := element)))
          have opens : ∀ (halts : Bool), ∀ visit ∈ found.wakes ++ opened program element halts, Owned program visit :=
            fun _ visit inside => (List.mem_append.mp inside).elim (woken visit) (opened_own member visit)
          dsimp only
          split
          · exact ih _ _ _ _ grown (opens _) (extends_ entry releases)
          · exact ih _ _ _ _ grown (opens _) (extends_ (both entry (both onwardAlong_own (beyondAlong_own member))) releases)

/-- **The search takes only the program's own visits** and leaves only its own resumptions open, from starts that are. -/
theorem closureWalk_owns {reading : Reading} {program : Program} {walk : Kernel.Admission.Flow.Walk}
    {begun : List Kernel.Admission.Flow.Visit} (starts : ∀ visit ∈ begun, Owned program visit) :
    OwnsAll program (Kernel.Admission.Flow.closureWalk reading program walk begun).taken ∧
      ∀ visit ∈ (Kernel.Admission.Flow.closureWalk reading program walk begun).wakes, Owned program visit := by
  unfold Kernel.Admission.Flow.closureWalk
  refine search_owns _ _ _ _ _ (fun _ inside => (nomatch inside)) (fun _ inside => (nomatch inside)) fun taken inside => ?_
  obtain ⟨visit, held, rfl⟩ := List.mem_map.mp inside
  exact starts visit held

/-! ## What the walk's readings find, both ways

The pairs of a mechanism read these where a reading that says more than the law would free a pair: what a broadcast took,
which Scopes two units share. -/

theorem catching_of {picks : Subscription → Bool} {element : Element} {visit : Kernel.Admission.Flow.Visit}
    (inside : visit ∈ Kernel.Admission.Flow.catching picks element) :
    ∃ own, ofLaw own = visit ∧ Laws.Flow.Catching (fun subscription => picks subscription = true) element own := by
  unfold Kernel.Admission.Flow.catching at inside
  simp only [List.mem_append, Option.mem_toList, Option.map_eq_some_iff, List.mem_map, List.mem_filter,
    Option.filter_eq_some_iff, Option.bind_eq_some_iff] at inside
  rcases inside with (⟨subscription, ⟨⟨⟨header, payload⟩, has, caught⟩, picked⟩, rfl⟩ | ⟨boundary, ⟨held, picked⟩, rfl⟩) |
    ⟨subscription, ⟨⟨⟨header, payload⟩, has, caught⟩, picked⟩, rfl⟩
  · exact ⟨.completes element, rfl, .caught has caught picked⟩
  · cases has : element.envelope? with
    | none => rw [has] at held; cases held
    | some envelope => exact ⟨.fires boundary, rfl, .attached has (by simpa only [has, Option.map_some, Option.getD_some] using held) picked⟩
  · exact ⟨.enters element, rfl, .started ⟨header, payload, has, caught⟩ picked⟩

theorem callers_calls {program : Program} {call : Element} {process : CalledProcess} (inside : call ∈ callers program process) :
    call ∈ program.elements ∧ Laws.Flow.Calls program call process := by
  unfold Kernel.Admission.Flow.callers at inside
  obtain ⟨member, calls⟩ := List.mem_filter.mp inside
  obtain ⟨work, isCall, bound⟩ := (Option.any_eq_true _ _).mp calls
  obtain ⟨⟨header, payload⟩, has, isCall⟩ := Option.bind_eq_some_iff.mp isCall
  obtain ⟨found, boundIn, same⟩ := List.any_eq_true.mp bound
  exact ⟨member, header, payload, work, has, isCall, found, boundIn, beq_iff_eq.mp same⟩

/-- What `anchors` lists of a visit, the law says it hangs on. -/
theorem anchors_of {program : Program} {visit : Laws.Flow.Visit} {id : ElementId}
    (inside : id ∈ Kernel.Admission.Flow.anchors program (ofLaw visit)) : Laws.Flow.Anchors program visit id := by
  cases visit with
  | completes caught =>
    simp only [ofLaw, Kernel.Admission.Flow.anchors] at inside
    rcases List.mem_cons.mp inside with rfl | armed
    · exact .inl rfl
    · obtain ⟨flow, held, found⟩ := List.mem_filterMap.mp armed
      obtain ⟨member, target⟩ := List.mem_filter.mp held
      split at found
      · rename_i waits
        cases found
        obtain ⟨gateway, located, waits⟩ := (Option.any_eq_true _ _).mp waits
        exact .inr ⟨flow, member, beq_iff_eq.mp target, rfl, gateway, located, waits_of_routing waits⟩
      · cases found
  | fires boundary =>
    simp only [ofLaw, Kernel.Admission.Flow.anchors, Option.mem_toList, Option.map_eq_some_iff] at inside
    obtain ⟨⟨host, record⟩, located, rfl⟩ := inside
    exact ⟨host, record, located, rfl⟩
  | enters started =>
    simp only [ofLaw, Kernel.Admission.Flow.anchors] at inside
    split at inside
    · rename_i parent named
      exact .inl (by rw [named, List.mem_singleton.mp inside])
    · rename_i named
      cases located : program.processOf started.header with
      | none => rw [located] at inside; cases inside
      | some process =>
        simp only [located, Option.map_some, Option.getD_some] at inside
        obtain ⟨call, held, rfl⟩ := List.mem_map.mp inside
        obtain ⟨member, calls⟩ := callers_calls held
        exact .inr ⟨named, process, call, located, member, calls, rfl⟩
  | passes _ => cases inside
  | released _ => cases inside

/-- Every resumption an element the law's walk reaches leaves open, `opened` lists. -/
theorem opened_mem {program : Program} {element : Element} {stops : Prop} {halts : Bool} {visit : Laws.Flow.Visit}
    (halted : stops → halts = true ∨ (element.event? = none ∧ element.envelope? = none))
    (opens : Laws.Flow.Opened program element stops visit) : ofLaw visit ∈ opened program element halts := by
  unfold Kernel.Admission.Flow.opened
  cases opens with
  | caught stopped has listens signals =>
    rcases halted stopped with halts | ⟨none, _⟩
    · refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_)))
      have signals : Kernel.Admission.Flow.signalled _ = true := signals
      simp only [halts, has, Option.bind_some, listens, Option.any_some, signals, Bool.and_self, ite_true, ofLaw,
        List.mem_singleton]
    · rw [none] at has; cases has
  | attached stopped has inside signals =>
    rcases halted stopped with halts | ⟨_, none⟩
    · refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_)))
      simp only [halts, ite_true, has, Option.map_some, Option.getD_some, ofLaw]
      exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨inside, signals⟩, rfl⟩
    · rw [none] at has; cases has
  | arm waits outgoing targets has listens signals =>
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
    have signals : Kernel.Admission.Flow.signalled _ = true := signals
    simp only [routing_waits waits, ite_true, ofLaw]
    exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨targets_mem outgoing targets, by
      simp only [has, Option.bind_some, listens, Option.any_some, signals]⟩, rfl⟩
  | start has inside starting signals =>
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    simp only [has, Option.map_some, Option.getD_some, ofLaw]
    exact List.mem_map.mpr ⟨_, startingSubProcesses_mem inside starting signals, rfl⟩
  | called level inside starting signals =>
    exact List.mem_append_right _ (List.mem_map.mpr ⟨_, startingSubProcesses_mem (calledLevel_mem level inside) starting signals, rfl⟩)

/-- Every element `originsOf` gives is the element or a Call around it (`Laws.Flow.Encloses`). -/
theorem originsOf_encloses {program : Program} (canonical : Canonical program)
    (tops : ∀ member ∈ program.elements, ∀ process, program.processOf member.header = some process →
      ∃ top, Laws.Flow.Top program member top ∧ program.processOf top.header = some process)
    {element : Element} (seated : element ∈ program.elements) {origins : List Element}
    (checked : originsOf program element = some origins) :
    ∀ member ∈ origins, member = element ∨ Laws.Flow.Encloses program element.header.id member.header.id := by
  have upward : ∀ {member call : Element}, member ∈ program.elements → call ∈ callersOf program member →
      call ∈ program.elements ∧ Laws.Flow.Encloses program member.header.id call.header.id := by
    intro member call inside calls
    cases located : program.processOf member.header with
    | none => simp only [Kernel.Admission.Flow.callersOf, located, Option.map_none, Option.getD_none, List.not_mem_nil] at calls
    | some process =>
      rw [callersOf_of located] at calls
      obtain ⟨seated, calls⟩ := callers_calls calls
      obtain ⟨_, top, same⟩ := tops member inside process located
      exact ⟨seated, .call (canonical.element member inside) top same seated calls⟩
  simp only [Kernel.Admission.Flow.originsOf] at checked
  split at checked
  · cases checked
    suffices grows : ∀ {fuel : Nat} {found : List Element},
        (∀ member ∈ found, member ∈ program.elements ∧
          (member = element ∨ Laws.Flow.Encloses program element.header.id member.header.id)) →
        ∀ member ∈ callerClosure program fuel found, member = element ∨
          Laws.Flow.Encloses program element.header.id member.header.id from
      grows fun member inside => by rw [List.mem_singleton.mp inside]; exact ⟨seated, .inl rfl⟩
    intro fuel
    induction fuel with
    | zero => exact fun held member inside => (held member inside).2
    | succ _ ih =>
      intro found held member inside
      simp only [Kernel.Admission.Flow.callerClosure] at inside
      split at inside
      · exact (held member inside).2
      · refine ih (fun other grown => ?_) member inside
        rcases List.mem_append.mp grown with old | fresh
        · exact held other old
        · obtain ⟨base, baseIn, calls⟩ := List.mem_flatMap.mp (List.mem_filter.mp fresh).1
          obtain ⟨baseSeated, around⟩ := held base baseIn
          obtain ⟨callSeated, encloses⟩ := upward baseSeated calls
          refine ⟨callSeated, .inr ?_⟩
          rcases around with rfl | around
          · exact encloses
          · exact .trans around encloses
  · cases checked

/-! ## `reaches` finds every way a token may go -/

theorem stepsOn_mem {program : Program} {id : ElementId} {flow : FlowId}
    (steps : Laws.Flow.StepsOn program id flow) : flow ∈ leavingOn program id := by
  rcases steps with ⟨element, found, onward⟩ | ⟨none, host, ⟨boundary, found, outgoing⟩⟩
  · rw [leavingOn_eq found]
    exact mem_onward_iff.mpr onward
  · rw [leavingOn_boundary none found]
    exact outgoing

theorem stepsAround_mem {program : Program} {id : ElementId} {flow : FlowId}
    (steps : Laws.Flow.StepsAround program id flow) : flow ∈ around program id := by
  rw [around_eq]
  rcases steps with steps | ⟨element, envelope, boundary, ⟨found, has, inside, outgoing⟩⟩
  · exact List.mem_append_left _ (stepsOn_mem steps)
  · simp only [found, has, Option.bind_some, Option.map_some, Option.getD_some]
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨boundary, inside, outgoing⟩)

/-- `reaches` at a given fuel: its search from the same start along the same flows, the law's handle on the fuel the
executable search keeps inside (`reaches_eq`). -/
def reachesAt (program : Program) (fuel : Nat) (sources : List ElementId) (target : ElementId) : Bool :=
  Kernel.Admission.Flow.reaches.go program target fuel [] ((sources.flatMap (leavingOn program)).filterMap program.target?)

theorem reaches_eq {program : Program} {sources : List ElementId} {target : ElementId} :
    Kernel.Admission.Flow.reaches program sources target =
      reachesAt program (program.elements.length + 1) sources target := by
  unfold Kernel.Admission.Flow.reaches reachesAt
  rfl

private theorem reachesGo_step {program : Program} (resolve : TargetsResolve program) {target : ElementId} :
    ∀ {fuel : Nat} {seen next : List ElementId}, (∀ id ∈ next, ∃ element ∈ program.elements, element.header.id = id) →
      program.elements.countP (fun element => !seen.contains element.header.id) < fuel →
      Kernel.Admission.Flow.reaches.go program target (fuel + 1) seen next =
        Kernel.Admission.Flow.reaches.go program target fuel seen next := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ short; omega
  | succ smaller ih =>
    intro seen next resolved short
    rw [Kernel.Admission.Flow.reaches.go, Kernel.Admission.Flow.reaches.go]
    congr 1
    cases empty : ((next.filter (!seen.contains ·)).eraseDups).isEmpty with
    | true => rfl
    | false =>
      simp only [Bool.not_false, Bool.true_and]
      obtain ⟨id, inside⟩ := List.exists_mem_of_ne_nil _ (List.isEmpty_eq_false_iff.mp empty)
      have kept := List.mem_filter.mp (List.mem_eraseDups.mp inside)
      obtain ⟨element, seated, named⟩ := resolved id kept.1
      refine ih (fun read held => ?_) ?_
      · obtain ⟨_, _, located⟩ := List.mem_filterMap.mp held
        exact target?_resolves resolve located
      · have unseen : seen.contains element.header.id = false := by
          simpa only [named, Bool.not_eq_eq_eq_not, Bool.not_true] using kept.2
        have lt := countP_lt (list := program.elements)
          (weaker := fun other => !(seen ++ (next.filter (!seen.contains ·)).eraseDups).contains other.header.id)
          (stronger := fun other => !seen.contains other.header.id)
          (fun other _ held => by simp_all) seated (by simp only [unseen, Bool.not_false])
          (by simp only [List.contains_append, named, List.contains_iff_mem.mpr inside, Bool.or_true, Bool.not_true])
        omega

/-- On a program whose flows' targets resolve, `reaches`' search gives at every fuel above the element count the
answer `reaches` gives (`reaches_eq`): the fuel it is given never cuts the search short. -/
theorem reaches_settled {program : Program} (resolve : TargetsResolve program) {sources : List ElementId}
    {target : ElementId} :
    ∀ {more : Nat}, program.elements.length + 1 ≤ more →
      reachesAt program more sources target = Kernel.Admission.Flow.reaches program sources target := by
  intro more bound
  rw [reaches_eq]
  induction more with
  | zero => omega
  | succ fewer ih =>
    rcases Nat.lt_or_ge fewer (program.elements.length + 1) with short | long
    · have equal : program.elements.length + 1 = fewer + 1 := by omega
      rw [equal]
    · rw [← ih long]
      refine reachesGo_step resolve (fun id held => ?_) ?_
      · obtain ⟨_, _, located⟩ := List.mem_filterMap.mp held
        exact target?_resolves resolve located
      · simp only [List.contains_nil, Bool.not_false, List.countP_true]
        omega

/-- A way of `length` steps around from an element to `target` that enters none of `seen`. -/
private inductive Way (program : Program) (seen : List ElementId) (target : ElementId) : Nat → ElementId → Prop where
  | here : target ∉ seen → Way program seen target 0 target
  | step {id next : ElementId} {flow : FlowId} {length : Nat} : id ∉ seen → flow ∈ around program id →
      program.target? flow = some next → Way program seen target length next → Way program seen target (length + 1) id

/-- A way either avoids `fresh` too or has a last element in it, after which it does. -/
private theorem way_leaves {program : Program} {seen fresh : List ElementId} {target : ElementId} (outside : target ∉ fresh)
    {length : Nat} {id : ElementId} (way : Way program seen target length id) :
    Way program (seen ++ fresh) target length id ∨ ∃ last ∈ fresh, ∃ flow ∈ around program last, ∃ next,
      program.target? flow = some next ∧ ∃ shorter < length, Way program (seen ++ fresh) target shorter next := by
  have both {id : ElementId} (first : id ∉ seen) (second : id ∉ fresh) : id ∉ seen ++ fresh := fun held =>
    (List.mem_append.mp held).elim first second
  induction way with
  | here unseen => exact .inl (.here (both unseen outside))
  | @step id next flow length unseen around leads _ ih =>
    rcases ih with clear | ⟨last, held, flow', ⟨around', next', leads', ⟨shorter, fewer, rest⟩⟩⟩
    · by_cases inside : id ∈ fresh
      · exact .inr ⟨id, inside, flow, around, next, leads, length, Nat.lt_succ_self _, clear⟩
      · exact .inl (.step (both unseen inside) around leads clear)
    · exact .inr ⟨last, held, flow', around', next', leads', shorter, Nat.lt_succ_of_lt fewer, rest⟩

private theorem reachesGo_of {program : Program} {target : ElementId} :
    ∀ {fuel length : Nat} {seen next : List ElementId} {id : ElementId}, length < fuel → id ∈ next →
      Way program seen target length id → Kernel.Admission.Flow.reaches.go program target fuel seen next = true := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ short; omega
  | succ fuel ih =>
    intro length seen next id short start way
    simp only [Kernel.Admission.Flow.reaches.go]
    by_cases arrived : target ∈ next
    · simp only [List.contains_iff_mem.mpr arrived, Bool.true_or]
    · have unseen : id ∉ seen := by cases way <;> assumption
      have fresh : id ∈ (next.filter (!seen.contains ·)).eraseDups :=
        List.mem_eraseDups.mpr (List.mem_filter.mpr ⟨start, by simpa using unseen⟩)
      have outside : target ∉ (next.filter (!seen.contains ·)).eraseDups := fun held =>
        arrived (List.mem_filter.mp (List.mem_eraseDups.mp held)).1
      refine Bool.or_eq_true_iff.mpr (.inr ?_)
      simp only [List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem fresh), Bool.not_false, Bool.true_and]
      have onward : ∃ last ∈ (next.filter (!seen.contains ·)).eraseDups, ∃ flow ∈ around program last, ∃ next',
          program.target? flow = some next' ∧ ∃ shorter < length,
            Way program (seen ++ (next.filter (!seen.contains ·)).eraseDups) target shorter next' := by
        rcases way_leaves outside way with clear | leaves
        · have : id ∉ seen ++ (next.filter (!seen.contains ·)).eraseDups := by cases clear <;> assumption
          exact absurd (List.mem_append_right _ fresh) this
        · exact leaves
      obtain ⟨last, held, flow, ⟨around, next', leads, ⟨shorter, fewer, rest⟩⟩⟩ := onward
      exact ih (length := shorter) (by omega)
        (List.mem_filterMap.mpr ⟨flow, List.mem_flatMap.mpr ⟨last, held, around⟩, leads⟩) rest

/-- **`reaches` finds every way** along which a token leaving one of its sources may go (`Laws.Flow.Goes`). -/
theorem reaches_of {program : Program} (resolve : TargetsResolve program) {sources : List ElementId} {source target : ElementId}
    (listed : source ∈ sources) (goes : Laws.Flow.Goes program source target) :
    Kernel.Admission.Flow.reaches program sources target = true := by
  have way : ∃ first, first ∈ (sources.flatMap (leavingOn program)).filterMap program.target? ∧
      ∃ length, Way program [] target length first := by
    have extend : ∀ {length : Nat} {first middle next : ElementId} {flow : FlowId}, Way program [] middle length first →
        flow ∈ around program middle → program.target? flow = some next → Way program [] next (length + 1) first := by
      intro length first middle next flow way around leads
      induction way with
      | here _ => exact .step List.not_mem_nil around leads (.here List.not_mem_nil)
      | step unseen around' leads' _ ih => exact .step unseen around' leads' ih
    induction goes with
    | @first flow target stepped leads =>
      exact ⟨target, List.mem_filterMap.mpr ⟨flow, List.mem_flatMap.mpr ⟨source, listed, stepsOn_mem stepped⟩, leads⟩, 0,
        .here List.not_mem_nil⟩
    | next _ stepped leads ih =>
      obtain ⟨first, start, length, way⟩ := ih
      exact ⟨first, start, length + 1, extend way (stepsAround_mem stepped) leads⟩
  obtain ⟨first, start, length, way⟩ := way
  rw [← reaches_settled resolve (more := program.elements.length + 1 + length) (by omega)]
  unfold reachesAt
  exact reachesGo_of (length := length) (by omega) start way

/-! ## A removal admission lists, the law has -/

theorem interruption_sound {program : Program} {boundary : Boundary} {withdrawal : Kernel.Admission.Flow.Withdrawal}
    (listed : withdrawal ∈ Kernel.Admission.Flow.interruption program boundary) :
    Laws.Flow.Interruption program boundary (regionOf withdrawal) := by
  unfold Kernel.Admission.Flow.interruption at listed
  split at listed
  · rename_i interrupting
    obtain ⟨⟨host, record⟩, located, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp listed)
    exact ⟨interrupting, host, record, located, rfl⟩
  · cases listed

theorem removal_sound {reading : Reading} {element : Element}
    (interrupts : reading.interrupts element = true → Laws.Flow.Interrupts element)
    {withdrawal : Kernel.Admission.Flow.Withdrawal} (listed : withdrawal ∈ Kernel.Admission.Flow.removal reading element) :
    Laws.Flow.Removal element (regionOf withdrawal) := by
  unfold Kernel.Admission.Flow.removal at listed
  split at listed
  · rename_i either
    cases List.mem_singleton.mp listed
    refine ⟨(Bool.or_eq_true_iff.mp either).imp interrupts fun ends => ?_, rfl⟩
    obtain ⟨thrown, has, ends⟩ := (Option.any_eq_true _ _).mp ends
    obtain ⟨⟨header, payload⟩, typed, throws⟩ := Option.bind_eq_some_iff.mp has
    exact ⟨thrown, ⟨header, payload, typed, throws⟩, ends⟩
  · cases listed

/-- The Signal admission reads a throw throws is the law's. -/
theorem thrownSignal_iff {element : Element} {signal : SignalTrigger} :
    Kernel.Admission.Flow.thrownSignal element = some signal ↔
      ∃ thrown, Laws.Flow.Thrown element thrown ∧ (throwView thrown).signal = some signal := by
  unfold Kernel.Admission.Flow.thrownSignal
  constructor
  · intro found
    obtain ⟨thrown, has, signals⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨⟨header, payload⟩, typed, throws⟩ := Option.bind_eq_some_iff.mp has
    exact ⟨thrown, ⟨header, payload, typed, throws⟩, signals⟩
  · rintro ⟨thrown, ⟨header, payload, typed, throws⟩, signals⟩
    simp only [typed, Option.bind_some, throws, signals]

/-! ## What one write wakes, and what a completion queues -/

theorem queuedBeside_eq {reading : Reading} {program : Program} {element : Element} :
    Kernel.Admission.Flow.queuedBeside reading program element = Kernel.Admission.Flow.beyond reading program element true ++
      if ((element.envelope?).bind (·.multiInstance)).isSome then [.enters element] else [] := by
  unfold Kernel.Admission.Flow.queuedBeside
  rfl

/-- A wake the law says a write may cause, `writeWakes` lists. -/
theorem writeWakes_mem {program : Program} (canonical : Canonical program) {written : NameSet} {visit : Laws.Flow.Visit}
    (wakes : Laws.Flow.WriteWakes program written visit) : ofLaw visit ∈ Kernel.Admission.Flow.writeWakes program written := by
  unfold Kernel.Admission.Flow.writeWakes
  cases wakes with
  | conditional caught makes =>
    exact List.mem_append_left _ (List.mem_filter.mpr ⟨conditionalCatches_mem caught, mayMakeTrue_of (fun _ => id) id makes⟩)
  | release seated holds reads => exact List.mem_append_right _ (releasedBy_mem canonical seated holds reads rfl)

/-- A visit some write may wake is a Conditional resumption or the release of an element that may hold. -/
theorem wakeable_mem {program : Program} (canonical : Canonical program) {visit : Laws.Flow.Visit}
    (wakes : Laws.Flow.Wakeable program visit) :
    ofLaw visit ∈ Kernel.Admission.Flow.conditionalCatches program ++ Kernel.Admission.Flow.releasable program := by
  obtain ⟨written, wakes⟩ := wakes
  cases wakes with
  | conditional caught _ => exact List.mem_append_left _ (conditionalCatches_mem caught)
  | release seated holds _ =>
    exact List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨seated, mayHold_of canonical seated holds⟩, rfl⟩)

/-- A wake the law says `element` holds is a Conditional resumption of its own or its own release. -/
theorem owns_mem {program : Program} (canonical : Canonical program) {element : Element}
    (seated : element ∈ program.elements) {visit : Laws.Flow.Visit} (owns : Laws.Flow.Owns program element visit) :
    ofLaw visit ∈ Kernel.Admission.Flow.catching Kernel.Admission.Flow.conditional element ++
      if Kernel.Admission.Flow.mayHold program element then [.released element] else [] := by
  cases owns with
  | conditional caught => exact List.mem_append_left _ (catching_mem (picks := Kernel.Admission.Flow.conditional) caught)
  | release holds =>
    refine List.mem_append_right _ ?_
    rw [ite_eq_left (mayHold_of canonical seated holds)]
    exact List.mem_cons_self

theorem conditional_of {subscription : Subscription} (picked : Laws.Flow.Conditional subscription) :
    Kernel.Admission.Flow.conditional subscription = true := by
  unfold Kernel.Admission.Flow.conditional
  exact picked

/-- The none starts of the level a Call opens, as the law states its entry begins them. -/
theorem calledStarts_iff {program : Program} {element child : Element} :
    child ∈ Kernel.Admission.Flow.calledStarts program element ↔ ∃ level, Laws.Flow.CalledLevel program element level ∧
      child ∈ level ∧ ∃ header payload, child.start? = some (header, payload) ∧ payload.subscription = none := by
  unfold Kernel.Admission.Flow.calledStarts
  rw [List.mem_filter]
  constructor
  · rintro ⟨inside, starts⟩
    obtain ⟨⟨header, payload⟩, has, plain⟩ := (Option.any_eq_true _ _).mp starts
    unfold Kernel.Admission.Flow.calledLevel at inside
    cases called : element.activity?.bind fun (_, payload) => payload.work.call? with
    | none => simp only [called, Option.map_none, Option.getD_none, List.not_mem_nil] at inside
    | some work =>
      simp only [called, Option.map_some, Option.getD_some] at inside
      obtain ⟨process, bound, held⟩ := List.mem_flatMap.mp inside
      exact ⟨_, ⟨work, called, process, bound, rfl⟩, held, header, payload, has, Option.isNone_iff_eq_none.mp plain⟩
  · rintro ⟨level, called, inside, ⟨header, payload, has, plain⟩⟩
    exact ⟨calledLevel_mem called inside, by simp only [has, Option.any_some, plain, Option.isNone_none]⟩

/-! ## Parent chains that end -/

/-- A chain that ends within `fuel` Scopes holds its start and every member's parent, at any fuel that reaches its end. -/
theorem ancestors_closed {program : Program} {fuel : Nat} {parent : Option ElementId}
    (ends : Laws.Flow.ChainEnds program fuel parent) : ∀ {more : Nat}, fuel ≤ more →
      (∀ id, parent = some id → ∃ member ∈ ancestors program more parent, member.header.id = id) ∧
        ∀ member ∈ ancestors program more parent, ∀ id, member.header.parent = some id →
          ∃ other ∈ ancestors program more parent, other.header.id = id := by
  induction ends with
  | top => intro more _; exact ⟨fun _ none => (nomatch none), fun _ inside => by rw [ancestors_none] at inside; cases inside⟩
  | @up smaller id element found _ ih =>
    intro more bound
    obtain ⟨fewer, rfl⟩ : ∃ fewer, more = fewer + 1 := ⟨more - 1, by omega⟩
    obtain ⟨first, rest⟩ := ih (more := fewer) (by omega)
    simp only [ancestors, found]
    refine ⟨fun _ same => ?_, fun member inside parent named => ?_⟩
    · cases same; exact ⟨element, List.mem_cons_self, element?_header found⟩
    · rcases List.mem_cons.mp inside with rfl | later
      · obtain ⟨other, held, same⟩ := first parent named
        exact ⟨other, List.mem_cons_of_mem _ held, same⟩
      · obtain ⟨other, held, same⟩ := rest member later parent named
        exact ⟨other, List.mem_cons_of_mem _ held, same⟩

/-- The last of a chain that ends has no parent. -/
theorem ancestors_last {program : Program} {fuel : Nat} {parent : Option ElementId}
    (ends : Laws.Flow.ChainEnds program fuel parent) : ∀ {more : Nat}, fuel ≤ more →
      ∀ last, (ancestors program more parent).getLast? = some last → last.header.parent = none := by
  induction ends with
  | top => intro _ _ _ has; rw [ancestors_none] at has; cases has
  | @up smaller id element found deeper ih =>
    intro more bound last has
    obtain ⟨fewer, rfl⟩ : ∃ fewer, more = fewer + 1 := ⟨more - 1, by omega⟩
    simp only [ancestors, found] at has
    cases rest : ancestors program fewer element.header.parent with
    | nil =>
      rw [rest, List.getLast?_singleton] at has
      cases has
      cases parent : element.header.parent with
      | none => rfl
      | some above =>
        obtain ⟨_, held, _⟩ := (ancestors_closed deeper (more := fewer) (by omega)).1 above parent
        rw [rest] at held; cases held
    | cons first others =>
      rw [rest, List.getLast?_cons_cons] at has
      exact ih (more := fewer) (by omega) last (rest ▸ has)

/-- Admission's parent chains: each ends within fewer Scopes than the program has elements. -/
@[expose] def ChainsEnd (program : Program) : Prop :=
  ∀ element ∈ program.elements, Laws.Flow.ChainEnds program (program.elements.length - 1) element.header.parent

theorem ancestors_ancestor {program : Program} (canonical : Canonical program) {element member : Element}
    (seated : element ∈ program.elements)
    (inside : member ∈ ancestors program program.elements.length element.header.parent) :
    Laws.Flow.Ancestor program element member := by
  refine ⟨?_, ancestors_found inside⟩
  cases parent : element.header.parent with
  | none => rw [parent, ancestors_none] at inside; cases inside
  | some id => exact ancestors_within (canonical.element element seated) parent (parent ▸ inside)

theorem ancestors_top {program : Program} (canonical : Canonical program) (ended : ChainsEnd program) {element : Element}
    (seated : element ∈ program.elements) : Laws.Flow.Top program element
      (((ancestors program program.elements.length element.header.parent).getLast?).getD element) := by
  cases last : (ancestors program program.elements.length element.header.parent).getLast? with
  | none =>
    refine .inl ⟨?_, rfl⟩
    cases parent : element.header.parent with
    | none => rfl
    | some id =>
      obtain ⟨_, held, _⟩ := (ancestors_closed (ended element seated) (more := program.elements.length) (by omega)).1 id parent
      rw [List.getLast?_eq_none_iff.mp last] at held; cases held
  | some top =>
    exact .inr ⟨ancestors_ancestor canonical seated (List.mem_of_getLast? last),
      ancestors_last (ended element seated) (more := program.elements.length) (by omega) top last⟩

/-- An element's process is that of the top of its parent chain. -/
theorem top_process {program : Program} (canonical : Canonical program) (ended : ChainsEnd program) {element : Element}
    (seated : element ∈ program.elements) {process : CalledProcess} (located : program.processOf element.header = some process) :
    ∃ top, Laws.Flow.Top program element top ∧ program.processOf top.header = some process := by
  suffices climbs : ∀ {fuel : Nat} {parent : Option ElementId}, Laws.Flow.ChainEnds program fuel parent →
      ∀ {element : Element}, element ∈ program.elements → element.header.parent = parent →
        ∃ top ∈ program.elements, Laws.Flow.Top program element top ∧
          processAt program element.header.id = processAt program top.header.id by
    obtain ⟨top, inside, above, same⟩ := climbs (ended element seated) seated rfl
    rw [processAt_element (canonical.element element seated), processAt_element (canonical.element top inside)] at same
    exact ⟨top, above, same ▸ located⟩
  intro fuel parent ends
  induction ends with
  | top => exact fun {element} seated top => ⟨element, seated, .inl ⟨top, rfl⟩, rfl⟩
  | @up _ id scope found _ ih =>
    intro element seated named
    have inner : Laws.Flow.Within program element.header.id id := .parent (canonical.element element seated) named
    obtain ⟨top, inside, above, same⟩ := ih (element?_mem found) rfl
    refine ⟨top, inside, .inr ?_, (processAt_child canonical ended seated named).trans (element?_header found ▸ same)⟩
    rcases above with ⟨parentless, rfl⟩ | ⟨⟨within, located⟩, parentless⟩
    · exact ⟨⟨(element?_header found).symm ▸ inner, canonical.element _ inside⟩, parentless⟩
    · exact ⟨⟨.trans inner ((element?_header found) ▸ within), located⟩, parentless⟩

/-- The Calls around an element are the program's own. -/
theorem callersOf_own {program : Program} {member call : Element} (calls : call ∈ callersOf program member) :
    call ∈ program.elements := by
  cases located : program.processOf member.header with
  | none => rw [callersOf_root located] at calls; cases calls
  | some process =>
    rw [callersOf_of located] at calls
    exact (callers_calls calls).1

/-! ## What a removal settles -/

/-- Every chain of an admitted program is closed within the fuel `chainOf` gives it. -/
theorem chainOf_settled {program : Program} (ended : ChainsEnd program) {element : Element} (seated : element ∈ program.elements) :
    (chainOf program element).isSome = true := by
  obtain ⟨first, rest⟩ := ancestors_closed (ended element seated) (more := program.elements.length) (by omega)
  unfold Kernel.Admission.Flow.chainOf
  simp only
  split
  · rfl
  · rename_i open_
    refine absurd (List.all_eq_true.mpr fun member inside => ?_) open_
    cases parent : member.header.parent with
    | none => rfl
    | some id =>
      have held : ∃ other ∈ ancestors program program.elements.length element.header.parent, other.header.id = id := by
        rcases List.mem_cons.mp inside with rfl | inside
        · exact first id parent
        · exact rest member inside id parent
      obtain ⟨other, held, same⟩ := held
      simp only [Option.all_some, Bool.or_eq_true]
      exact .inl (List.any_eq_true.mpr ⟨other, held, beq_iff_eq.mpr same⟩)

/-- The Calls around an element are closed within the fuel `originsOf` gives them: each round finds an element not yet
held. -/
theorem originsOf_settled {program : Program} (element : Element) : (originsOf program element).isSome = true := by
  have closes : ∀ {fuel : Nat} {found : List Element},
      program.elements.countP (fun other => !holdsId found other) ≤ fuel →
      ∀ member ∈ callerClosure program fuel found, ∀ call ∈ callersOf program member,
        holdsId (callerClosure program fuel found) call = true := by
    intro fuel
    induction fuel with
    | zero =>
      intro found few member _ call calls
      have held := List.countP_eq_zero.mp (Nat.le_zero.mp few) call (callersOf_own calls)
      simpa only [Kernel.Admission.Flow.callerClosure, Bool.not_eq_true', Bool.not_eq_false] using held
    | succ fuel ih =>
      intro found few
      simp only [Kernel.Admission.Flow.callerClosure]
      split
      · rename_i none
        intro member inside call calls
        cases held : holdsId found call with
        | true => rfl
        | false =>
          have fresh : call ∈ (found.flatMap (callersOf program)).filter (!holdsId found ·) :=
            List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨member, inside, calls⟩, by simp only [held, Bool.not_false]⟩
          rw [List.isEmpty_iff.mp none] at fresh
          cases fresh
      · rename_i some_
        refine ih (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le ?_ few))
        obtain ⟨call, fresh⟩ := List.exists_mem_of_ne_nil _ fun empty => some_ (List.isEmpty_iff.mpr empty)
        obtain ⟨called, missing⟩ := List.mem_filter.mp fresh
        obtain ⟨member, _, calls⟩ := List.mem_flatMap.mp called
        refine countP_lt (fun other _ missed => ?_) (callersOf_own calls) missing ?_
        · simp only [Kernel.Admission.Flow.holdsId, List.any_append, Bool.not_or, Bool.and_eq_true] at missed ⊢
          exact missed.1
        · simp only [Kernel.Admission.Flow.holdsId, List.any_append, Bool.not_eq_false', Bool.or_eq_true]
          exact .inr (List.any_eq_true.mpr ⟨call, fresh, BEq.rfl⟩)
  unfold Kernel.Admission.Flow.originsOf
  simp only
  split
  · rfl
  · rename_i open_
    exact absurd (List.all_eq_true.mpr fun member inside => List.all_eq_true.mpr fun call calls =>
      closes List.countP_le_length member inside call calls) open_

/-- The handlers `handlersEnded` gives hold those of every throw it may remove with them: a round that adds none is such
a set, and so is the one of every handler. -/
theorem handlersEnded_closed {reading : Reading} {program : Program} {withdrawal : Kernel.Admission.Flow.Withdrawal}
    {thrower : ElementId} {handlers : List ElementId} (listed : (thrower, handlers) ∈ reading.begins)
    (may : mayRemove program withdrawal (handlersEnded reading program withdrawal) thrower = true) {handler : ElementId}
    (begun : handler ∈ handlers) : handler ∈ handlersEnded reading program withdrawal := by
  unfold Kernel.Admission.Flow.handlersEnded at may ⊢
  suffices closes : ∀ fuel found,
      mayRemove program withdrawal (Kernel.Admission.Flow.handlersEnded.go reading program withdrawal fuel found) thrower =
        true → handler ∈ Kernel.Admission.Flow.handlersEnded.go reading program withdrawal fuel found from closes _ _ may
  intro fuel
  induction fuel with
  | zero =>
    intro found _
    simp only [Kernel.Admission.Flow.handlersEnded.go]
    exact List.mem_flatMap.mpr ⟨_, listed, begun⟩
  | succ fuel ih =>
    intro found may
    simp only [Kernel.Admission.Flow.handlersEnded.go] at may ⊢
    split
    · rename_i none
      rw [ite_eq_left none] at may
      cases held : found.contains handler with
      | true => exact List.contains_iff_mem.mp held
      | false =>
        have fresh : handler ∈ ((reading.begins.filter (mayRemove program withdrawal found ·.1)).flatMap (·.2)).filter
            (!found.contains ·) :=
          List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨_, List.mem_filter.mpr ⟨listed, may⟩, begun⟩, by simp only [held, Bool.not_false]⟩
        rw [List.isEmpty_iff.mp none] at fresh
        cases fresh
    · rename_i some_
      rw [ite_eq_right some_] at may
      exact ih _ may

/-- An element that is a handler, or lies in one, is beneath the handlers. -/
theorem beneath_of {program : Program} (canonical : Canonical program) {handlers : List ElementId} {handler id : ElementId}
    {element : Element} (inside : handler ∈ handlers) (located : program.element? id = some element)
    (scope : ∃ scope, program.element? handler = some scope) (around : id = handler ∨ Laws.Flow.Within program id handler) :
    beneath program handlers id = true := by
  unfold Kernel.Admission.Flow.beneath
  simp only [Bool.and_eq_true, Bool.not_eq_true', located, Option.any_some]
  refine ⟨List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem inside), ?_⟩
  cases made : originsOf program element with
  | none => rfl
  | some origins =>
    obtain ⟨start, _, _⟩ := originsOf_sound (element?_mem located) made
    simp only [Option.map_some, Option.getD_some]
    refine List.any_eq_true.mpr ⟨element, start, ?_⟩
    cases chained : chainOf program element with
    | none => rfl
    | some chain =>
      simp only [Option.map_some, Option.getD_some]
      rcases around with rfl | within
      · exact List.any_eq_true.mpr ⟨element, List.mem_cons_self, by
          rw [element?_header located]; exact List.contains_iff_mem.mpr inside⟩
      · obtain ⟨scope, stands⟩ := scope
        have encloses : Laws.Flow.Ancestor program element scope := by
          refine ⟨?_, element?_self stands⟩
          rw [element?_header located, element?_header stands]
          exact within
        exact List.any_eq_true.mpr ⟨scope, List.mem_cons_of_mem _ (ancestor_chain canonical (element?_mem located) chained encloses),
          by rw [element?_header stands]; exact List.contains_iff_mem.mpr inside⟩

theorem handlersOf_seated {program : Program} {thrower found : Element}
    (holds : Laws.Flow.HandlersOf program thrower found) : found ∈ program.elements := by
  obtain ⟨_, _, held, ⟨atLevel, declared, _⟩⟩ := holds
  have levelHeld : ∀ element ∈ held, element ∈ program.elements := by
    rcases atLevel with ⟨_, _, _, ⟨_, _, made⟩⟩ | ⟨_, _, _, ⟨_, made⟩⟩
    · exact made ▸ fun _ child => mem_children child
    · exact made ▸ fun _ sibling => mem_siblings sibling
  induction declared with
  | here inside => exact levelHeld _ inside
  | inside _ _ child => exact mem_children child

/-- A closed set holds the Calls around its members. -/
theorem callerClosure_least {program : Program} (canonical : Canonical program) {origins : List Element}
    (inside : ∀ member ∈ origins, member ∈ program.elements)
    (closed : ∀ member ∈ origins, ∀ call ∈ callersOf program member, holdsId origins call = true) :
    ∀ {fuel : Nat} {found : List Element}, (∀ member ∈ found, member ∈ origins) →
      ∀ member ∈ callerClosure program fuel found, member ∈ origins := by
  intro fuel
  induction fuel with
  | zero => exact fun held member => held member
  | succ _ ih =>
    intro found held
    simp only [Kernel.Admission.Flow.callerClosure]
    split
    · exact held
    · refine ih fun member grown => ?_
      rcases List.mem_append.mp grown with old | fresh
      · exact held member old
      · obtain ⟨base, baseIn, calls⟩ := List.mem_flatMap.mp (List.mem_filter.mp fresh).1
        exact holdsId_mem canonical inside (callersOf_own calls) (closed base (held base baseIn) member calls)

/-- What lies in a called process a Call in a handler calls is beneath the handlers. -/
theorem beneath_called {program : Program} (canonical : Canonical program) {handlers : List ElementId} {id : ElementId}
    {element call : Element} {process : CalledProcess} (located : program.element? id = some element)
    (processed : program.processOf element.header = some process) (member : call ∈ program.elements)
    (calls : Laws.Flow.Calls program call process) (outer : beneath program handlers call.header.id = true) :
    beneath program handlers id = true := by
  unfold Kernel.Admission.Flow.beneath at outer ⊢
  simp only [Bool.and_eq_true, canonical.element call member, Option.any_some] at outer
  simp only [Bool.and_eq_true, located, Option.any_some]
  refine ⟨outer.1, ?_⟩
  obtain ⟨around, reached⟩ := Option.isSome_iff_exists.mp (originsOf_settled (program := program) call)
  obtain ⟨origins, made⟩ := Option.isSome_iff_exists.mp (originsOf_settled (program := program) element)
  obtain ⟨start, inside, closed⟩ := originsOf_sound (element?_mem located) made
  have held := outer.2
  simp only [reached, Option.map_some, Option.getD_some] at held
  simp only [made, Option.map_some, Option.getD_some]
  obtain ⟨origin, originIn, hits⟩ := List.any_eq_true.mp held
  refine List.any_eq_true.mpr ⟨origin, ?_, hits⟩
  have isCaller : call ∈ callersOf program element := by
    rw [callersOf_of processed]
    exact calls_callers member calls
  have callIn : call ∈ origins := holdsId_mem canonical inside member (closed element start call isCaller)
  unfold Kernel.Admission.Flow.originsOf at reached
  simp only at reached
  split at reached
  · cases reached
    exact callerClosure_least canonical inside closed (fun other only => List.mem_singleton.mp only ▸ callIn) origin originIn
  · cases reached

/-- A region that may remove an element by the law is one admission may remove (`mayRemove`), so an interference check
reading it refuses at least what the law's `Interferes` names. -/
theorem mayRemove_of {reading : Reading} {program : Program} (canonical : Canonical program) (begins : BeginsHandlers reading program)
    {withdrawal : Kernel.Admission.Flow.Withdrawal} {id : ElementId}
    (may : Laws.Flow.MayRemove program (regionOf withdrawal) id) :
    mayRemove program withdrawal (handlersEnded reading program withdrawal) id = true := by
  have answers : ∀ {id : ElementId}, Laws.Flow.Removes program (regionOf withdrawal) id ∨
      beneath program (handlersEnded reading program withdrawal) id = true →
      mayRemove program withdrawal (handlersEnded reading program withdrawal) id = true := fun either =>
    Bool.or_eq_true_iff.mpr (either.imp_left (removesChecked_of canonical))
  refine answers ?_
  induction may with
  | removes removes => exact .inl removes
  | begun seated compensates handles _ located around ih =>
    obtain ⟨handlers, listed, every⟩ := begins _ seated compensates
    exact .inr (beneath_of canonical (handlersEnded_closed listed (answers ih) (every _ handles)) located
      ⟨_, canonical.element _ (handlersOf_seated handles)⟩ around)
  | called located processed member calls _ ih =>
    exact ih.imp (.called located processed member calls) (beneath_called canonical located processed member calls)

/-- **A removal settles, and what it removes the law's region removes.** With `removesChecked_sound`, `removesChecked`
reads the law's `Removes` on an admitted program. -/
theorem removes_of_checked {program : Program} (canonical : Canonical program) (ended : ChainsEnd program)
    {withdrawal : Kernel.Admission.Flow.Withdrawal} {id : ElementId} (may : (removesChecked program withdrawal id).getD true = true) :
    Laws.Flow.Removes program (regionOf withdrawal) id := by
  unfold Kernel.Admission.Flow.removesChecked at may
  split at may
  · rename_i every
    exact .everything every
  · split at may
    · cases may
    · rename_i element located
      have seated := element?_mem located
      obtain ⟨origins, made⟩ := Option.isSome_iff_exists.mp (originsOf_settled (program := program) element)
      obtain ⟨_, owned, _⟩ := originsOf_sound seated made
      rw [made, Option.bind_some] at may
      simp only at may
      split at may
      · rw [Option.getD_some] at may
        obtain ⟨_, inside, holds⟩ := List.any_eq_true.mp may
        obtain ⟨origin, held, rfl⟩ := List.mem_map.mp inside
        obtain ⟨chain, chained⟩ := Option.isSome_iff_exists.mp (chainOf_settled ended (owned origin held))
        rw [chained, Option.map_some, Option.getD_some] at holds
        have removed : Laws.Flow.Removes program (regionOf withdrawal) origin.header.id := by
          have self := canonical.element origin (owned origin held)
          unfold Kernel.Admission.Flow.regionHolds at holds
          split at holds
          · rename_i root rooted
            rcases Bool.or_eq_true_iff.mp holds with own | within
            · obtain ⟨inclusive, same⟩ := Bool.and_eq_true_iff.mp own
              exact .host (rooted.trans (congrArg some (beq_iff_eq.mp same).symm)) inclusive self
            · obtain ⟨scope, listed, same⟩ := List.any_eq_true.mp within
              cases beq_iff_eq.mp same
              obtain ⟨around, found⟩ := chain_ancestor canonical (owned origin held) chained listed
              exact .inside rooted self found around
          · rename_i rootless
            obtain ⟨source, sourced, same⟩ : ∃ source, program.element? withdrawal.source = some source ∧
                (program.processOf source.header).map (·.definition) = (program.processOf origin.header).map (·.definition) := by
              cases sourced : program.element? withdrawal.source with
              | none => rw [sourced] at holds; cases holds
              | some source => rw [sourced] at holds; exact ⟨source, rfl, beq_iff_eq.mp holds⟩
            exact .level rootless sourced self same
        have outward : ∀ {around : List Element}, (∀ member ∈ around, member ∈ program.elements ∧
              (Laws.Flow.Removes program (regionOf withdrawal) member.header.id →
                Laws.Flow.Removes program (regionOf withdrawal) id)) → ∀ {fuel : Nat},
            ∀ member ∈ callerClosure program fuel around, Laws.Flow.Removes program (regionOf withdrawal) member.header.id →
              Laws.Flow.Removes program (regionOf withdrawal) id := by
          intro around starts fuel
          induction fuel generalizing around with
          | zero => exact fun member inside => (starts member inside).2
          | succ _ ih =>
            intro member inside
            simp only [Kernel.Admission.Flow.callerClosure] at inside
            split at inside
            · exact (starts member inside).2
            · refine ih (fun other grown => ?_) member inside
              rcases List.mem_append.mp grown with old | fresh
              · exact starts other old
              · obtain ⟨base, baseIn, calls⟩ := List.mem_flatMap.mp (List.mem_filter.mp fresh).1
                obtain ⟨baseSeated, goes⟩ := starts base baseIn
                cases process : program.processOf base.header with
                | none => rw [callersOf_root process] at calls; cases calls
                | some process =>
                  rw [callersOf_of process] at calls
                  obtain ⟨callSeated, calls⟩ := callers_calls calls
                  exact ⟨callSeated, fun removed =>
                    goes (.called (canonical.element base baseSeated) process callSeated calls removed)⟩
        simp only [Kernel.Admission.Flow.originsOf] at made
        split at made
        · cases made
          refine outward (fun member inside => ?_) origin held removed
          rw [List.mem_singleton.mp inside]
          exact ⟨seated, fun removed => element?_header located ▸ removed⟩
        · cases made
      · rename_i unsettled
        refine absurd (List.all_eq_true.mpr fun _ inside => ?_) unsettled
        obtain ⟨origin, held, rfl⟩ := List.mem_map.mp inside
        rw [Option.isSome_map]
        exact chainOf_settled ended (owned origin held)

theorem removes_of_surely {program : Program} (canonical : Canonical program) (ended : ChainsEnd program)
    {withdrawal : Kernel.Admission.Flow.Withdrawal} {id : ElementId}
    (surely : Kernel.Admission.Flow.surelyRemoves program withdrawal id = true) :
    Laws.Flow.Removes program (regionOf withdrawal) id := by
  refine removes_of_checked canonical ended ?_
  unfold Kernel.Admission.Flow.surelyRemoves at surely
  cases settled : removesChecked program withdrawal id with
  | none => rfl
  | some answer => simpa only [settled, Option.getD_some] using surely

/-! ## A catcher admission trusts, the law has -/

theorem caughtWithin_sound {reading : Reading} {program : Program} (canonical : Canonical program) (ended : ChainsEnd program)
    (catchesError : ∀ subscription code, reading.catchesError subscription code = true →
      Laws.Flow.CatchesError subscription code)
    {element : Element} (seated : element ∈ program.elements) {code : Option String}
    (caught : caughtWithin reading program element code = true) : Laws.Flow.CaughtWithin program element code := by
  unfold Kernel.Admission.Flow.caughtWithin at caught
  obtain ⟨visit, inside, takes⟩ := List.any_eq_true.mp caught
  obtain ⟨subscription, has, read⟩ := (Option.any_eq_true _ _).mp takes
  clear takes
  have takes := catchesError subscription code read
  have raise : Laws.Flow.CatchesRaise subscription := let ⟨trigger, same, _⟩ := takes; .inl ⟨trigger, same⟩
  simp only [Kernel.Admission.Flow.catchers] at inside
  rcases List.mem_append.mp inside with own | outward
  · unfold Kernel.Admission.Flow.catchers.levelCatchers at own
    have onChain : ∀ host ∈ (if element.envelope?.isSome then [element] else []) ++
        ancestors program program.elements.length element.header.parent, Laws.Flow.OnChain program element host := by
      intro host held
      rcases List.mem_append.mp held with own | above
      · split at own
        · rename_i is; exact .inl ⟨List.mem_singleton.mp own, is⟩
        · cases own
      · exact .inr (ancestors_ancestor canonical seated above)
    have starts : ∀ {level : List Element} {start : Element}, start ∈ Kernel.Admission.Flow.startingSubProcesses level
        reading.catchesRaise → visit = .enters start → start ∈ level ∧ Laws.Flow.EventSubProcessStart start subscription := by
      intro level start starting same
      unfold Kernel.Admission.Flow.startingSubProcesses at starting
      subst same
      refine ⟨(List.mem_filter.mp starting).1, ?_⟩
      obtain ⟨⟨header, payload⟩, isScope, started⟩ := Option.bind_eq_some_iff.mp has
      exact ⟨header, payload, isScope, started⟩
    rcases List.mem_append.mp own with atHost | level
    · obtain ⟨host, held, made⟩ := List.mem_flatMap.mp atHost
      rcases List.mem_append.mp made with attached | start
      · obtain ⟨boundary, kept, same⟩ := List.mem_flatMap.mp attached
        simp only [List.mem_cons, List.not_mem_nil, or_false] at same
        rcases same with rfl | rfl
        · have hosted := (List.mem_filter.mp kept).1
          cases hasEnvelope : host.envelope? with
          | none => rw [hasEnvelope] at hosted; cases hosted
          | some envelope =>
            rw [hasEnvelope] at hosted
            cases has
            exact ⟨.fires boundary, _, .boundary (onChain host held) hasEnvelope hosted raise, rfl, takes⟩
        · cases has
      · cases isScope : host.scope? with
        | none => rw [isScope] at start; cases start
        | some pair =>
          obtain ⟨header, payload⟩ := pair
          rw [isScope] at start
          obtain ⟨started, starting, same⟩ := List.mem_map.mp start
          obtain ⟨child, begins⟩ := starts starting same.symm
          subst same
          exact ⟨.enters started, _, .inner (onChain host held) isScope child begins raise, has, takes⟩
    · obtain ⟨started, starting, same⟩ := List.mem_map.mp level
      obtain ⟨child, begins⟩ := starts starting same.symm
      subst same
      refine ⟨.enters started, _, .level (ancestors_top canonical ended seated) ?_ begins raise, has, takes⟩
      have same : (((if element.envelope?.isSome then [element] else []) ++
          ancestors program program.elements.length element.header.parent).getLast?).getD element =
            ((ancestors program program.elements.length element.header.parent).getLast?).getD element := by
        rw [List.getLast?_append]
        cases (ancestors program program.elements.length element.header.parent).getLast? with
        | some _ => rfl
        | none => split <;> rfl
      exact same ▸ child
  · exfalso
    revert outward
    cases Kernel.Program.processOf _ _ with
    | none => intro outward; cases outward
    | some process =>
      intro outward
      obtain ⟨call, _, either⟩ := List.mem_flatMap.mp outward
      rcases List.mem_cons.mp either with rfl | none
      · cases has
      · cases none

/-! ## An Error the law says a run may raise, the search lists -/

/-- An element the law declares in a level or a Scope under it, `declaredIn` lists at the fuel the checks give it. -/
theorem declaredIn_of {program : Program} (canonical : Canonical program) (headed : ScopesHeaded program)
    (ended : ChainsEnd program) {level : List Element} (seated : ∀ element ∈ level, element ∈ program.elements)
    {element : Element} (declared : Laws.Flow.DeclaredIn program level element) :
    element ∈ declaredIn program program.elements.length level := by
  have deeper : ∀ {fuel : Nat} {level : List Element} {scope child : Element} {header : Header} {payload : ScopePayload},
      scope ∈ declaredIn program fuel level → scope.scope? = some (header, payload) →
        child ∈ program.children (some header.id) → child ∈ declaredIn program (fuel + 1) level := by
    intro fuel
    induction fuel with
    | zero => intro _ _ _ _ _ inside _ _; simp only [declaredIn, List.not_mem_nil] at inside
    | succ fuel ih =>
      intro level scope child header payload inside isScope held
      rw [declaredIn] at inside ⊢
      obtain ⟨first, atLevel, either⟩ := List.mem_flatMap.mp inside
      refine List.mem_flatMap.mpr ⟨first, atLevel, List.mem_cons_of_mem _ ?_⟩
      rcases List.mem_cons.mp either with rfl | further
      · simp only [isScope, Option.map_some, Option.getD_some, declaredIn]
        exact List.mem_flatMap.mpr ⟨child, held, List.mem_cons_self⟩
      · cases firstScope : first.scope? with
        | none => simp only [firstScope, Option.map_none, Option.getD_none, List.not_mem_nil] at further
        | some pair =>
          simp only [firstScope, Option.map_some, Option.getD_some] at further ⊢
          exact ih further isScope held
  induction declared with
  | @here element atLevel =>
    have positive : 0 < program.elements.length := List.length_pos_of_mem (seated element atLevel)
    obtain ⟨fewer, same⟩ : ∃ fewer, program.elements.length = fewer + 1 := ⟨program.elements.length - 1, by omega⟩
    rw [same, declaredIn]
    exact List.mem_flatMap.mpr ⟨element, atLevel, List.mem_cons_self⟩
  | inside _ isScope held ih =>
    rw [← declaredIn_admitted canonical headed ended seated (Nat.le_succ _)]
    exact deeper ih isScope held

theorem declared_seated {program : Program} {level : List Element} (seated : ∀ element ∈ level, element ∈ program.elements)
    {element : Element} (declared : Laws.Flow.DeclaredIn program level element) : element ∈ program.elements := by
  cases declared with
  | here inside => exact seated element inside
  | inside _ _ held => exact mem_children held

/-- A Call binds one process: two its selector picks are one (`work.call.ambiguous`). -/
@[expose] def CallsOne (program : Program) : Prop :=
  ∀ element ∈ program.elements, ∀ work, Laws.Flow.WorkOf element work → ∀ call, work.call? = some call →
    ∀ first ∈ program.calledProcessFor program.options.calledElementResolution (program.callerDeployment element.header) call,
      ∀ second ∈ program.calledProcessFor program.options.calledElementResolution (program.callerDeployment element.header) call,
        first = second

/-- What the walk reads of other owners' guarded types where a removal turns on what does not hold: the Errors a run may
raise, and the other direction of two readings `Faithful` states one way, a catch's and a loop's next instance. -/
structure Exact (reading : Reading) (program : Program) : Prop where
  thrown : ∀ element record, Laws.Flow.Thrown element (.error record) → reading.errorCode element = some record.code
  work : ∀ element work, Laws.Flow.WorkOf element work →
    ((∃ task, work = .service task) ∨ ∃ task, work = .send task) → reading.errorCode element = some none
  catches : ∀ subscription code, reading.catchesError subscription code = true → Laws.Flow.CatchesError subscription code
  next : ∀ element, reading.nextInstance element = true → Laws.Flow.NextInstance program element
  interrupts : ∀ element, reading.interrupts element = true → Laws.Flow.Interrupts element
  mayRunNone : ∀ element, reading.mayRunNone element = true → Laws.Flow.MayRunNone element
  escalates : ∀ element, Laws.Flow.Escalates element → reading.escalates element = true

/-- `Laws.Flow.RaisesError` through at most `depth` Calls. -/
private inductive RaisesWithin (program : Program) : Nat → Element → Option String → Prop where
  | own {depth : Nat} {element : Element} {code : Option String} :
      ((∃ record : ErrorThrow, Laws.Flow.Thrown element (.error record) ∧ code = record.code) ∨
        ∃ work, Laws.Flow.WorkOf element work ∧ ((∃ task, work = .service task) ∨ ∃ task, work = .send task) ∧ code = none) →
      RaisesWithin program depth element code
  | call {depth : Nat} {element inner : Element} {work : Work} {call : CallWork} {process : CalledProcess}
      {code : Option String} : Laws.Flow.WorkOf element work → work.call? = some call →
      process ∈ program.calledProcessFor program.options.calledElementResolution
        (program.callerDeployment element.header) call →
      Laws.Flow.DeclaredIn program (program.processChildren process) inner → RaisesWithin program depth inner code →
      ¬ Laws.Flow.CaughtWithin program inner code → RaisesWithin program (depth + 1) element code

private theorem raises_within {program : Program} {element : Element} {code : Option String}
    (raises : Laws.Flow.RaisesError program element code) : ∃ depth, RaisesWithin program depth element code := by
  induction raises with
  | thrown throws => exact ⟨0, .own (.inl ⟨_, throws, rfl⟩)⟩
  | work works kind => exact ⟨0, .own (.inr ⟨_, works, kind, rfl⟩)⟩
  | call works called bound declared _ uncaught ih =>
    obtain ⟨depth, inner⟩ := ih
    exact ⟨depth + 1, .call works called bound declared inner uncaught⟩

/-- An Error the law raises from `element` is among `raisedCodes`, or a process already on the path raises it with fewer
Calls in between: the search leaves a process on its path out, since its codes are only filtered further on the way back. -/
private theorem raisedCodes_holds {reading : Reading} {program : Program} (canonical : Canonical program)
    (headed : ScopesHeaded program) (ended : ChainsEnd program) (single : CallsOne program) (errors : Exact reading program) :
    ∀ depth : Nat, ∀ {element : Element} {code : Option String}, element ∈ program.elements →
      RaisesWithin program depth element code → ∀ {fuel : Nat} {seen : List DefinitionRef},
        program.processes.countP (fun process => !seen.contains process.definition) < fuel →
          code ∈ raisedCodes reading program fuel seen element ∨
            ∃ process ∈ program.processes, process.definition ∈ seen ∧ ∃ inner,
              Laws.Flow.DeclaredIn program (program.processChildren process) inner ∧
                ¬ Laws.Flow.CaughtWithin program inner code ∧ ∃ less < depth, RaisesWithin program less inner code := by
  intro depth
  induction depth using Nat.strongRecOn with
  | ind depth ih =>
    intro element code seated raises fuel seen short
    obtain ⟨fuel, rfl⟩ : ∃ fewer, fuel = fewer + 1 := ⟨fuel - 1, by omega⟩
    cases raises with
    | own raised =>
      left
      rw [raisedCodes]
      rcases raised with ⟨record, throws, rfl⟩ | ⟨work, works, kind, rfl⟩
      · obtain ⟨header, payload, isEvent, throwing⟩ := throws
        simp only [Laws.Step.event?_activity? (Option.isSome_iff_exists.mpr ⟨_, isEvent⟩), Option.bind_none, errors.thrown element record ⟨header, payload, isEvent, throwing⟩, Option.toList_some,
          List.mem_singleton]
      · have coded := errors.work element work works kind
        obtain ⟨header, payload, isActivity, rfl⟩ := works
        have none : element.activity?.bind (fun (_, payload) => payload.work.call?) = none := by
          rw [isActivity]
          rcases kind with ⟨task, same⟩ | ⟨task, same⟩ <;> simp only [Option.bind_some, same, call?_service, call?_send]
        simp only [none, coded, Option.toList_some, List.mem_singleton]
    | @call less _ inner work call process _ works called bound declared raised uncaught =>
      have inProgram : process ∈ program.processes := calledProcessFor_mem bound
      have level : ∀ child ∈ program.processChildren process, child ∈ program.elements := fun _ => mem_processChildren
      by_cases onPath : process.definition ∈ seen
      · exact .inr ⟨process, inProgram, onPath, inner, declared, uncaught, less, Nat.lt_succ_self _, raised⟩
      have lt := countP_lt (list := program.processes)
        (weaker := fun other => !(process.definition :: seen).contains other.definition)
        (stronger := fun other => !seen.contains other.definition) (fun other _ held => by simp_all) inProgram
        (by simpa using onPath) (by simp)
      suffices claim : ∀ within : Nat, within ≤ less → ∀ {inner : Element},
          Laws.Flow.DeclaredIn program (program.processChildren process) inner → RaisesWithin program within inner code →
            ¬ Laws.Flow.CaughtWithin program inner code →
              code ∈ raisedCodes reading program (fuel + 1) seen element ∨
                ∃ process ∈ program.processes, process.definition ∈ seen ∧ ∃ inner,
                  Laws.Flow.DeclaredIn program (program.processChildren process) inner ∧
                    ¬ Laws.Flow.CaughtWithin program inner code ∧ ∃ fewer < less + 1, RaisesWithin program fewer inner code from
        claim less (Nat.le_refl _) declared raised uncaught
      intro within
      induction within using Nat.strongRecOn with
      | ind within again =>
        intro bounded inner declared raised uncaught
        have innerSeated := declared_seated level declared
        rcases ih within (by omega) innerSeated raised (fuel := fuel) (seen := process.definition :: seen) (by omega) with
          listed | ⟨other, otherIn, path, ⟨deeper, deepDeclared, deepUncaught, ⟨fewer, less', deepRaised⟩⟩⟩
        · left
          obtain ⟨header, payload, isActivity, rfl⟩ := works
          rw [raisedCodes]
          simp only [isActivity, Option.bind_some, called]
          refine List.mem_flatMap.mpr ⟨process, List.mem_filter.mpr ⟨bound, by simpa using onPath⟩,
            List.mem_flatMap.mpr ⟨inner, declaredIn_of canonical headed ended level declared, List.mem_filter.mpr ⟨listed, ?_⟩⟩⟩
          simp only [Bool.not_eq_eq_eq_not, Bool.not_true]
          exact Bool.eq_false_iff.mpr fun caught =>
            uncaught (caughtWithin_sound canonical ended errors.catches innerSeated caught)
        · rcases List.mem_cons.mp path with same | earlier
          · have alike : other ∈ program.calledProcessFor program.options.calledElementResolution
                (program.callerDeployment element.header) call := by
              exact calledProcessFor_same bound otherIn same
            have one := single element seated work works call called other alike process bound
            subst one
            exact again fewer less' (by omega) deepDeclared deepRaised deepUncaught
          · exact .inr ⟨other, otherIn, earlier, deeper, deepDeclared, deepUncaught, fewer, by omega, deepRaised⟩

/-- **An Error the law says escapes along a chain, admission says escapes.** -/
theorem escapesAlong_of {reading : Reading} {program : Program} (canonical : Canonical program)
    (headed : ScopesHeaded program) (ended : ChainsEnd program) (single : CallsOne program) (errors : Exact reading program)
    {element : Element} (seated : element ∈ program.elements) {chain : List ElementId}
    (escapes : Laws.Flow.EscapesAlong program chain element) : escapesAlong reading program element chain = true := by
  obtain ⟨code, raises, uncaught, along⟩ := escapes
  obtain ⟨depth, raised⟩ := raises_within raises
  have listed : code ∈ raisedCodes reading program (program.processes.length + 1) [] element := by
    rcases raisedCodes_holds canonical headed ended single errors depth seated raised (fuel := program.processes.length + 1)
      (seen := []) (by simp only [List.contains_nil, Bool.not_false, List.countP_true]; omega) with listed | ⟨_, _, none, _⟩
    · exact listed
    · cases none
  unfold Kernel.Admission.Flow.escapesAlong
  refine List.any_eq_true.mpr ⟨code, listed, ?_⟩
  have missed : ∀ {element : Element}, element ∈ program.elements → ¬ Laws.Flow.CaughtWithin program element code →
      (!caughtWithin reading program element code) = true := fun seated uncaught => by
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true]
    exact Bool.eq_false_iff.mpr fun caught => uncaught (caughtWithin_sound canonical ended errors.catches seated caught)
  rw [missed seated uncaught, Bool.true_and]
  refine List.all_eq_true.mpr fun id inside => ?_
  cases located : program.element? id with
  | none => rfl
  | some call => exact missed (element?_mem located) (along id inside call located)

/-- `law` goes nowhere `walk` does not: it stops wherever `walk` does and ascends alike, `walk` into at least what `law`
does. It may stop at more, at a join closing a block admission's search missed (`Kernel.Admission.Flow.Level.closingJoin`). -/
structure WalkWithin (law : Laws.Flow.Walk) (walk : Kernel.Admission.Flow.Walk) : Prop where
  stop : ∀ element, walk.stop element = true → law.stop element
  ascends : law.ascends = walk.ascends
  into : ∀ id, law.ascendsInto id → walk.ascendsInto id = true

/-! ## The names of what opens and ends -/

/-- Opening or ending `subscription` among `subscriptions` reads what the law says it does. -/
theorem subscriptionNames_holds {program : Program} {opening : Bool} {subscriptions : List Subscription}
    {subscription : Subscription} (inside : subscription ∈ subscriptions) :
    (∀ trigger, subscription.trigger.condition? = some trigger →
      NamesWithin (conditionNames program.options.conditionalRetrigger opening trigger)
        (subscriptionNames program opening subscriptions)) ∧
    (opening = true → NamesWithin (armingReads subscription.trigger) (subscriptionNames program opening subscriptions)) := by
  unfold Kernel.Admission.Flow.subscriptionNames
  have held := NamesWithin.member (reads := fun subscription : Subscription =>
    (((subscription.trigger.condition?).map (conditionNames program.options.conditionalRetrigger opening)).getD {}).union
      (if opening then armingReads subscription.trigger else {})) inside
  refine ⟨fun trigger conditioned => .trans ?_ held, fun opens => .trans ?_ held⟩
  · simp only [conditioned, Option.map_some, Option.getD_some]
    exact (NamesWithin.refl _).left
  · simp only [opens, ite_true]
    exact (NamesWithin.refl _).right

theorem heldSubscriptions_mem {program : Program} {opening : Bool} {element : Element} {subscription : Subscription}
    (held : Laws.Flow.Held program opening element subscription) : subscription ∈ heldSubscriptions program opening element := by
  have starts : ∀ {level : List Element} {start : Element}, start ∈ level → Laws.Flow.EventSubProcessStart start subscription →
      subscription ∈ level.filterMap fun child => (child.scope?).bind fun (_, payload) => payload.kind.start? := by
    rintro level start inside ⟨header, payload, isScope, starting⟩
    exact List.mem_filterMap.mpr ⟨start, inside, by simp only [isScope, Option.bind_some, starting]⟩
  simp only [Kernel.Admission.Flow.heldSubscriptions]
  cases held with
  | boundary has inside =>
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_))
    simp only [has, Option.map_some, Option.getD_some]
    exact List.mem_map.mpr ⟨_, inside, rfl⟩
  | caught has listens =>
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
    simp only [has, Option.bind_some, listens, Option.toList_some, List.mem_singleton]
  | start opens inside starting =>
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    rcases opens with ⟨header, payload, isScope, rfl⟩ | ⟨header, payload, work, ⟨process, isActivity, called, ⟨bound, rfl⟩⟩⟩
    · simp only [isScope]
      exact starts inside starting
    · simp only [Laws.Step.activity?_scope? (Option.isSome_iff_exists.mpr ⟨_, isActivity⟩)]
      refine List.mem_append_left _ (starts (calledLevel_mem ⟨work, ?_, process, bound, rfl⟩ inside) starting)
      simp only [isActivity, Option.bind_some, called]
  | root opens rooted inside starting =>
    obtain ⟨starts', parentless, outside⟩ := rooted
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    simp only [(Laws.Step.start?_alone starts').2.1]
    refine List.mem_append_right _ ?_
    simp only [opens, starts', parentless, outside, Option.isNone_none, Bool.not_false, Bool.and_self, ite_true]
    exact starts inside starting
  | arm waits outgoing targets has listens =>
    refine List.mem_append_right _ ?_
    simp only [routing_waits waits, ite_true]
    exact List.mem_filterMap.mpr ⟨_, targets_mem outgoing targets, by simp only [has, Option.bind_some, listens]⟩

/-- Whether one of `withdrawals` may remove `id`, as `endedBy` asks it. -/
@[expose] def mayEnd (reading : Reading) (program : Program) (withdrawals : List Kernel.Admission.Flow.Withdrawal) (id : ElementId) : Bool :=
  (withdrawals.map fun withdrawal => (withdrawal, handlersEnded reading program withdrawal)).any
    fun (withdrawal, handlers) => mayRemove program withdrawal handlers id

/-- Removing an element one of `withdrawals` may remove reads the condition of every Conditional it carries. -/
theorem endedBy_holds {reading : Reading} {program : Program} (canonical : Canonical program)
    (begins : BeginsHandlers reading program) {withdrawals : List Kernel.Admission.Flow.Withdrawal}
    {withdrawal : Kernel.Admission.Flow.Withdrawal} (inside : withdrawal ∈ withdrawals) {id : ElementId} {element : Element}
    (removes : Laws.Flow.MayRemove program (regionOf withdrawal) id) (located : program.element? id = some element)
    {subscription : Subscription} (carries : Laws.Flow.Carries element subscription) {trigger : ConditionTrigger}
    (conditioned : subscription.trigger.condition? = some trigger) :
    NamesWithin (conditionNames program.options.conditionalRetrigger false trigger) (endedBy reading program withdrawals) := by
  have may : mayEnd reading program withdrawals element.header.id = true :=
    List.any_eq_true.mpr ⟨_, List.mem_map.mpr ⟨withdrawal, inside, rfl⟩, by
      rw [element?_header located]; exact mayRemove_of canonical begins removes⟩
  have some_ : withdrawals.isEmpty = false := List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem inside)
  have named : subscription ∈ (((element.envelope?.map (·.boundaries)).getD []).map (·.subscription) ++
      (element.event?.bind (·.2.catch?)).toList ++
        ((element.scope?).bind fun (_, payload) => payload.kind.start?).toList).filter Kernel.Admission.Flow.conditional := by
    refine List.mem_filter.mpr ⟨?_, by simp only [Kernel.Admission.Flow.conditional, conditioned, Option.isSome_some]⟩
    rcases carries with ⟨envelope, boundary, has, ⟨held, rfl⟩⟩ | ⟨header, payload, has, listens⟩ | ⟨header, payload, has, starts⟩
    · refine List.mem_append_left _ (List.mem_append_left _ ?_)
      simp only [has, Option.map_some, Option.getD_some]
      exact List.mem_map.mpr ⟨_, held, rfl⟩
    · refine List.mem_append_left _ (List.mem_append_right _ ?_)
      simp only [has, Option.bind_some, listens, Option.toList_some, List.mem_singleton]
    · refine List.mem_append_right _ ?_
      simp only [has, Option.bind_some, starts, Option.toList_some, List.mem_singleton]
  unfold Kernel.Admission.Flow.endedBy
  change NamesWithin _ (if withdrawals.isEmpty then {} else program.elements.foldl (fun found element =>
    if mayEnd reading program withdrawals element.header.id then _ else found) {})
  simp only [some_, Bool.false_eq_true, ite_false]
  refine ((subscriptionNames_holds named).1 trigger conditioned).trans ?_
  have folded := NamesWithin.member (member := element) (members := program.elements)
    (reads := fun element => if mayEnd reading program withdrawals element.header.id then
      subscriptionNames program false ((((element.envelope?.map (·.boundaries)).getD []).map (·.subscription) ++
        (element.event?.bind (·.2.catch?)).toList ++
          ((element.scope?).bind fun (_, payload) => payload.kind.start?).toList).filter Kernel.Admission.Flow.conditional)
      else {}) (element?_mem located)
  simp only [may, ite_true] at folded
  refine folded.trans ?_
  suffices same : ∀ (rest : List Element) (one two : NameSet), NamesWithin one two →
      NamesWithin (rest.foldl (fun found element => found.union
        (if mayEnd reading program withdrawals element.header.id then
          subscriptionNames program false ((((element.envelope?.map (·.boundaries)).getD []).map (·.subscription) ++
            (element.event?.bind (·.2.catch?)).toList ++
              ((element.scope?).bind fun (_, payload) => payload.kind.start?).toList).filter Kernel.Admission.Flow.conditional)
        else {})) one)
        (rest.foldl (fun found element =>
          if mayEnd reading program withdrawals element.header.id then
            found.union (subscriptionNames program false ((((element.envelope?.map (·.boundaries)).getD []).map (·.subscription) ++
              (element.event?.bind (·.2.catch?)).toList ++
                ((element.scope?).bind fun (_, payload) => payload.kind.start?).toList).filter Kernel.Admission.Flow.conditional))
          else found) two) from same _ _ _ (.refl _)
  intro rest
  induction rest with
  | nil => exact fun _ _ within => within
  | cons first rest ih =>
    intro one two within
    refine ih _ _ ?_
    dsimp only
    split
    · exact .union within.left (NamesWithin.refl _).right
    · exact .union within (.empty _)

/-- What a write may make true, admission evaluates (`wokenReads`). -/
theorem wokenReads_holds {program : Program} {written more : NameSet} (within : NamesWithin written more)
    {visit : Laws.Flow.Visit} (caught : Laws.Flow.ProgramCatching program Laws.Flow.Conditional visit)
    (truth : Laws.Flow.MayMakeTrue program written visit) {subscription : Subscription}
    (has : Laws.Flow.visitSubscription visit = some subscription) {trigger : ConditionTrigger}
    (conditioned : subscription.trigger.condition? = some trigger) :
    NamesWithin (expressionReads trigger.condition) (wokenReads program more) := by
  have same : Kernel.Admission.Flow.visitSubscription (ofLaw visit) = some subscription := by cases visit <;> exact has
  unfold Kernel.Admission.Flow.wokenReads
  have held := NamesWithin.member (reads := fun visit => ((((Kernel.Admission.Flow.visitSubscription visit).bind
      (·.trigger.condition?)).map fun trigger => expressionReads trigger.condition).getD {}))
    (List.mem_filter.mpr ⟨conditionalCatches_mem caught, mayMakeTrue_of within.2 within.1 truth⟩)
  simpa only [same, Option.bind_some, conditioned, Option.map_some, Option.getD_some] using held

/-! ## What a checked closure is compared with -/

/-- What admission establishes of a program that the walk's account reads: canonical identifiers, the owners' readings, the
parent chains' ends, Scopes' own headers and one process per Call. -/
structure Grounded (reading : Reading) (program : Program) : Prop where
  canonical : Canonical program
  faithful : Faithful reading program
  errors : Exact reading program
  headed : ScopesHeaded program
  ended : ChainsEnd program
  single : CallsOne program

/-- `unit` is what an admission walk from `begun` follows: within `walk`, releasing no more than it, from starts among
`begun`. -/
structure Follows (program : Program) (unit : Laws.Flow.WorkUnit) (walk : Kernel.Admission.Flow.Walk)
    (begun : List Kernel.Admission.Flow.Visit) : Prop where
  within : WalkWithin unit.walk walk
  waits : ∀ element ∈ program.elements, unit.mayWait element → walk.mayWait element = true
  started : ∀ visit, unit.start visit → Seated program visit ∧ ofLaw visit ∈ begun
  owned : ∀ visit ∈ begun, Owned program visit

/-- Every region a visit removes, the admission walk lists (`removedBy`). -/
theorem withdraws_removed {reading : Reading} {program : Program} (ground : Grounded reading program)
    {walk : Kernel.Admission.Flow.Walk} {visit : Laws.Flow.Visit} {chain : List ElementId} (seated : Seated program visit)
    {region : Laws.Flow.Region} (removed : Laws.Flow.VisitWithdraws program (lawWalk walk) chain visit region) :
    ∃ withdrawal ∈ removedBy reading program walk chain (ofLaw visit), regionOf withdrawal = region := by
  have unhandled : ∀ {element : Element}, element ∈ program.elements → Laws.Flow.UnhandledAlong program chain element region →
      ∃ withdrawal ∈ (Kernel.Admission.Flow.contributionAlong reading program element chain).withdraws,
        regionOf withdrawal = region := by
    rintro element seated ⟨fails, escapes, rfl⟩
    have escaping := escapesAlong_of ground.canonical ground.headed ground.ended ground.single ground.errors seated escapes
    refine ⟨{ source := element.header.id, root := none, inclusive := false, everything := true }, ?_, rfl⟩
    simp only [Kernel.Admission.Flow.contributionAlong, fails, escaping, BEq.rfl, Bool.and_self, ite_true, List.mem_singleton]
  cases visit with
  | fires boundary =>
    obtain ⟨interrupting, host, record, ⟨located, rfl⟩⟩ := removed
    refine ⟨{ source := host.header.id, root := some host.header.id, inclusive := true }, ?_, rfl⟩
    simp only [ofLaw, removedBy, Kernel.Admission.Flow.interruption, interrupting, ite_true, located, Option.map_some,
      Option.toList_some, List.mem_singleton]
  | passes _ => cases removed
  | released _ => cases removed
  | completes element =>
    simp only [ofLaw, removedBy]
    rcases removed with escapes | ⟨single, rfl, loop, ⟨loops, conditioned, waits⟩⟩
    · obtain ⟨withdrawal, inside, same⟩ := unhandled seated escapes
      exact ⟨withdrawal, List.mem_append_right _ inside, same⟩
    · refine ⟨{ source := element.header.id, root := some element.header.id, inclusive := true }, List.mem_append_left _ ?_, rfl⟩
      have quiet : reading.nextInstance element = false :=
        Bool.eq_false_iff.mpr fun next => single (ground.errors.next element next)
      have loops : (element.envelope?).bind (·.multiInstance) = some loop := loops
      simp only [Kernel.Admission.Flow.earlyEnd, quiet, loops, Option.any_some, conditioned, waits, Bool.not_false,
        Bool.and_self, ite_true, List.mem_singleton]
  | enters element =>
    simp only [ofLaw, removedBy]
    rcases removed with ⟨either, rfl⟩ | ⟨going, escapes⟩
    · refine ⟨{ source := element.header.id, root := element.header.parent, inclusive := false }, List.mem_append_right _ ?_, rfl⟩
      have holds : (reading.interrupts element || Kernel.Admission.Flow.terminates element) = true := by
        rcases either with interrupting | ⟨thrown, ⟨header, payload, has, throws⟩, terminates⟩
        · exact Bool.or_eq_true_iff.mpr (.inl (ground.faithful.interrupts element interrupting))
        · simp only [Kernel.Admission.Flow.terminates, has, Option.bind_some, throws, Option.any_some, terminates, Bool.or_true]
      simp only [Kernel.Admission.Flow.removal, holds, ite_true, List.mem_singleton]
    · obtain ⟨withdrawal, inside, same⟩ := unhandled seated escapes
      refine ⟨withdrawal, List.mem_append_left _ ?_, same⟩
      have goes : stopsAt reading walk element = false := stop_false ground.faithful going
      simpa only [goes, Bool.false_eq_true, ite_false] using inside

/-- What a visit's run reads and writes, the admission walk counts (`ranNames`): an element the law's walk stops at and
admission's runs through reads at least what it reads as it begins. -/
theorem run_counted {reading : Reading} {program : Program} (faithful : Faithful reading program)
    {walk : Kernel.Admission.Flow.Walk} {visit : Laws.Flow.Visit} {found : Footprint}
    (run : Laws.Flow.VisitRun program (lawWalk walk) visit found) :
    NamesWithin found.reads (ranNames reading program walk (ofLaw visit)).reads ∧
      NamesWithin found.writes (ranNames reading program walk (ofLaw visit)).writes := by
  have runs : ∀ element, (contribution reading program element).footprint = Laws.Flow.runFootprint program element := by
    intro element
    simp only [Kernel.Admission.Flow.contribution, faithful.writes, Laws.Flow.runFootprint]
  cases visit with
  | fires boundary =>
    have run : found = { writes := { names := catchWrites boundary.subscription } } := run
    subst run
    simp only [ofLaw, ranNames, faithful.boundaryWrites]
    exact ⟨.refl _, .refl _⟩
  | passes element => cases run; simp only [ofLaw, ranNames, runs]; exact ⟨.refl _, .refl _⟩
  | completes element => cases run; simp only [ofLaw, ranNames, runs]; exact ⟨.refl _, .refl _⟩
  | released _ => cases run
  | enters element =>
    simp only [ofLaw, ranNames]
    rcases run with ⟨_, rfl⟩ | ⟨going, rfl⟩
    · split
      · exact ⟨.refl _, .refl _⟩
      · rw [runs]; exact ⟨beginReads_within, .empty _⟩
    · have goes : stopsAt reading walk element = false := stop_false faithful going
      simp only [goes, Bool.false_eq_true, ite_false, runs]
      exact ⟨.refl _, .refl _⟩

/-! ## What a completion makes beside itself, listed before any walk checks it

A check begins a walk from what one completion makes (`beyond`), which the walk's checker does not hold to the law. On an
admitted program the searches it reads settle. -/

/-- An Error a run may raise and nothing catches, `contribution` counts as removing the whole instance. -/
theorem unhandled_counted {reading : Reading} {program : Program} (ground : Grounded reading program) {element : Element}
    (seated : element ∈ program.elements) {region : Laws.Flow.Region} (unhandled : Laws.Flow.Unhandled program element region) :
    ∃ withdrawal ∈ (contribution reading program element).withdraws, regionOf withdrawal = region := by
  obtain ⟨fails, ⟨code, raises, escapes⟩, rfl⟩ := unhandled
  have escaping := escapesAlong_of ground.canonical ground.headed ground.ended ground.single ground.errors seated
    (chain := []) ⟨code, raises, escapes, fun _ inside => nomatch inside⟩
  refine ⟨{ source := element.header.id, root := none, inclusive := false, everything := true }, ?_, rfl⟩
  unfold Kernel.Admission.Flow.escapesAlong at escaping
  simp only [List.all_nil, Bool.and_true] at escaping
  simp only [Kernel.Admission.Flow.contribution, Kernel.Admission.Flow.unhandled, Kernel.Admission.Flow.escapes, fails, escaping,
    BEq.rfl, Bool.and_self, ite_true, List.mem_singleton]

theorem contribution_run {reading : Reading} {program : Program} (faithful : Faithful reading program) (element : Element) :
    (contribution reading program element).footprint = Laws.Flow.runFootprint program element := by
  simp only [Kernel.Admission.Flow.contribution, faithful.writes, Laws.Flow.runFootprint]

/-- What the level of an origin of `element`'s raise catches and the Calls the raise passes there, `catchers` lists at the
fuel the walk gives it: the Calls around the raise are reached within as many rounds as the program has elements. -/
theorem catchers_around {reading : Reading} {program : Program} (ground : Grounded reading program) {element : Element}
    (seated : element ∈ program.elements) {origins : List Element} (made : originsOf program element = some origins)
    {origin : Element} (held : origin ∈ origins) {visit : Kernel.Admission.Flow.Visit}
    (listed : (∃ chain, chainOf program origin = some chain ∧
        visit ∈ ((if origin.envelope?.isSome then [origin] else []) ++ chain).flatMap (fun host =>
            (((host.envelope?.map (·.boundaries)).getD []).filter (reading.catchesRaise ·.subscription)).flatMap
                (fun boundary => [Kernel.Admission.Flow.Visit.fires boundary, Kernel.Admission.Flow.Visit.passes host]) ++
              ((host.scope?).map fun (header, _) => (Kernel.Admission.Flow.startingSubProcesses
                (program.children (some header.id)) reading.catchesRaise).map Kernel.Admission.Flow.Visit.enters).getD []) ++
          (Kernel.Admission.Flow.startingSubProcesses (program.siblings ((chain.getLast?).getD origin).header)
            reading.catchesRaise).map Kernel.Admission.Flow.Visit.enters) ∨
      ∃ call ∈ callersOf program origin, visit = .passes call) :
    visit ∈ Kernel.Admission.Flow.catchers reading program element (program.elements.length + 1) := by
  have step : ∀ {member call : Element}, member ∈ program.elements → call ∈ callersOf program member → ∀ fuel,
      ∀ visit ∈ Kernel.Admission.Flow.Visit.passes call :: Kernel.Admission.Flow.catchers reading program call fuel,
        visit ∈ Kernel.Admission.Flow.catchers reading program member (fuel + 1) := by
    intro member call inside calls fuel visit listed
    cases located : program.processOf member.header with
    | none => rw [callersOf_root located] at calls; cases calls
    | some process =>
      rw [callersOf_of located] at calls
      obtain ⟨top, above, same⟩ := top_process ground.canonical ground.ended inside located
      obtain ⟨chain, chained⟩ := Option.isSome_iff_exists.mp (chainOf_settled ground.ended inside)
      have last : (((if member.envelope?.isSome then [member] else []) ++
          ancestors program program.elements.length member.header.parent).getLast?).getD member = top := by
        rw [← (chainOf_eq chained).1, ← top_last ground.canonical inside chained above]
        split
        · rw [List.getLast?_append]; cases chain.getLast? <;> rfl
        · rfl
      rw [Kernel.Admission.Flow.catchers]
      simp only [last, same, Option.map_some, Option.getD_some]
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨call, calls, listed⟩)
  have grows : ∀ {fuel more : Nat} {member : Element}, fuel ≤ more → ∀ visit ∈ Kernel.Admission.Flow.catchers reading program member fuel,
      visit ∈ Kernel.Admission.Flow.catchers reading program member more := by
    intro fuel
    induction fuel with
    | zero => intro _ _ _ _ inside; simp only [Kernel.Admission.Flow.catchers, List.not_mem_nil] at inside
    | succ fuel ih =>
      intro more member bound visit inside
      obtain ⟨fewer, rfl⟩ : ∃ fewer, more = fewer + 1 := ⟨more - 1, by omega⟩
      rw [Kernel.Admission.Flow.catchers] at inside ⊢
      rcases List.mem_append.mp inside with own | outward
      · exact List.mem_append_left _ own
      · refine List.mem_append_right _ ?_
        revert outward
        cases Kernel.Program.processOf _ _ with
        | none => exact id
        | some process =>
          intro outward
          obtain ⟨call, calls, listed⟩ := List.mem_flatMap.mp outward
          refine List.mem_flatMap.mpr ⟨call, calls, ?_⟩
          rcases List.mem_cons.mp listed with rfl | further
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih (Nat.le_of_succ_le_succ bound) _ further)
  have rounds : ∀ {fuel depth : Nat} {found : List Element}, (∀ member ∈ found, member ∈ program.elements ∧ ∀ rest,
        ∀ visit ∈ Kernel.Admission.Flow.catchers reading program member rest,
          visit ∈ Kernel.Admission.Flow.catchers reading program element (depth + rest)) →
      ∀ member ∈ callerClosure program fuel found, ∀ rest, ∀ visit ∈ Kernel.Admission.Flow.catchers reading program member rest,
        visit ∈ Kernel.Admission.Flow.catchers reading program element (depth + fuel + rest) := by
    intro fuel
    induction fuel with
    | zero => exact fun held member inside => (held member inside).2
    | succ fuel ih =>
      intro depth found held member inside rest visit listed
      simp only [Kernel.Admission.Flow.callerClosure] at inside
      split at inside
      · exact grows (by omega) _ ((held member inside).2 rest visit listed)
      · rw [show depth + (fuel + 1) + rest = depth + 1 + fuel + rest by omega]
        refine ih (depth := depth + 1) (fun other grown => ?_) member inside rest visit listed
        rcases List.mem_append.mp grown with old | fresh
        · exact ⟨(held other old).1, fun rest visit listed => grows (by omega) _ ((held other old).2 rest visit listed)⟩
        · obtain ⟨base, baseIn, calls⟩ := List.mem_flatMap.mp (List.mem_filter.mp fresh).1
          obtain ⟨baseSeated, goes⟩ := held base baseIn
          refine ⟨callersOf_own calls, fun rest visit listed => ?_⟩
          rw [show depth + 1 + rest = depth + (rest + 1) by omega]
          exact goes _ _ (step baseSeated calls rest visit (List.mem_cons_of_mem _ listed))
  obtain ⟨_, owned, _⟩ := originsOf_sound seated made
  simp only [Kernel.Admission.Flow.originsOf] at made
  split at made
  · cases made
    have reached := rounds (fuel := program.elements.length) (depth := 0) (found := [element])
      (fun member inside => by rw [List.mem_singleton.mp inside]; exact ⟨seated, fun _ _ => by simp only [Nat.zero_add]; exact id⟩)
      origin held 1 visit
    rw [Nat.zero_add] at reached
    refine reached ?_
    rcases listed with ⟨chain, chained, own⟩ | ⟨call, calls, rfl⟩
    · rw [Kernel.Admission.Flow.catchers]
      refine List.mem_append_left _ ?_
      unfold Kernel.Admission.Flow.catchers.levelCatchers
      have last : (((if origin.envelope?.isSome then [origin] else []) ++ chain).getLast?).getD origin =
          (chain.getLast?).getD origin := by
        split
        · rw [List.getLast?_append]; cases chain.getLast? <;> rfl
        · rfl
      rw [← (chainOf_eq chained).1]
      simp only [last]
      exact own
    · exact step (owned origin held) calls 0 _ List.mem_cons_self
  · cases made

/-- What `declaredIn` finds under a level, the law says is declared there. -/
theorem declaredIn_sound {program : Program} : ∀ {fuel : Nat} {level : List Element} {element : Element},
    element ∈ declaredIn program fuel level → Laws.Flow.DeclaredIn program level element := by
  have nested : ∀ {level : List Element} {scope element : Element} {header : Header} {payload : ScopePayload},
      Laws.Flow.DeclaredIn program level scope → scope.scope? = some (header, payload) →
        Laws.Flow.DeclaredIn program (program.children (some header.id)) element → Laws.Flow.DeclaredIn program level element := by
    intro level scope element header payload around has inner
    induction inner with
    | here child => exact .inside around has child
    | inside _ has' child ih => exact .inside ih has' child
  intro fuel
  induction fuel with
  | zero => intro _ _ inside; simp only [declaredIn, List.not_mem_nil] at inside
  | succ _ ih =>
    intro level element inside
    rw [declaredIn] at inside
    obtain ⟨first, atLevel, either⟩ := List.mem_flatMap.mp inside
    rcases List.mem_cons.mp either with rfl | further
    · exact .here atLevel
    · cases has : first.scope? with
      | none => simp only [has, Option.map_none, Option.getD_none, List.not_mem_nil] at further
      | some pair =>
        simp only [has, Option.map_some, Option.getD_some] at further
        exact nested (.here atLevel) has (ih further)

/-- What the law says a completion makes beside its own way, `beyond` lists, where `catchers` and `handlersOf` list all
the law has (`catchers_of`, `handlersOf_of`). -/
theorem beyond_lists {reading : Reading} {program : Program} (ground : Grounded reading program) {element : Element}
    (seated : element ∈ program.elements) {visit : Laws.Flow.Visit}
    (caught : Laws.Flow.Catcher program element visit →
      ofLaw visit ∈ Kernel.Admission.Flow.catchers reading program element (program.elements.length + 1))
    (handled : ∀ {thrower found : Element}, thrower ∈ program.elements → Laws.Flow.HandlersOf program thrower found →
      found ∈ Kernel.Admission.Flow.handlersOf reading program thrower)
    (beyond : Laws.Flow.Beyond program element visit) :
    ofLaw visit ∈ Kernel.Admission.Flow.beyond reading program element true := by
  unfold Kernel.Admission.Flow.beyond
  rcases beyond with ⟨raises, catcher⟩ | besides
  · refine List.mem_append_left _ ?_
    rw [ite_eq_left (ground.faithful.raises _ raises)]
    exact caught catcher
  refine List.mem_append_right _ ?_
  unfold Kernel.Admission.Flow.beyond.besides
  have fellows : ∀ {thrower own : Element} {visit : Kernel.Admission.Flow.Visit}, Laws.Flow.Handler element →
      thrower ∈ program.elements → Laws.Flow.Compensates thrower → Laws.Flow.HandlersOf program thrower own →
      own.header.id = element.header.id →
      visit ∈ (Kernel.Admission.Flow.handlersOf reading program thrower).map Kernel.Admission.Flow.Visit.enters ++ [.completes thrower] →
      visit ∈ (program.elements.filter fun thrower => reading.compensates thrower &&
          (Kernel.Admission.Flow.handlersOf reading program thrower).any (·.header.id == element.header.id)).flatMap fun thrower =>
          (Kernel.Admission.Flow.handlersOf reading program thrower).map Kernel.Admission.Flow.Visit.enters ++ [.completes thrower] := by
    intro thrower own visit _ member compensates holds same listed
    refine List.mem_flatMap.mpr ⟨thrower, List.mem_filter.mpr ⟨member, ?_⟩, listed⟩
    rw [ground.faithful.compensates _ compensates, Bool.true_and]
    exact List.any_eq_true.mpr ⟨own, handled member holds, beq_iff_eq.mpr same⟩
  cases besides with
  | compensated compensates holds =>
    refine List.mem_append_left _ (List.mem_append_left _ ?_)
    rw [ite_eq_left (ground.faithful.compensates _ compensates)]
    exact List.mem_map.mpr ⟨_, handled seated holds, rfl⟩
  | fellow isHandler member compensates ownHolds same holds =>
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    simp only [handler_of ground.faithful isHandler, Bool.and_self, ite_true]
    exact fellows isHandler member compensates ownHolds same
      (List.mem_append_left _ (List.mem_map.mpr ⟨_, handled member holds, rfl⟩))
  | trigger isHandler member compensates ownHolds same =>
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    simp only [handler_of ground.faithful isHandler, Bool.and_self, ite_true]
    exact fellows isHandler member compensates ownHolds same (List.mem_append_right _ List.mem_cons_self)
  | signalled caught => exact List.mem_append_right _ (signalsCaught_mem caught)

end Kernel.Laws.Admission.Flow
