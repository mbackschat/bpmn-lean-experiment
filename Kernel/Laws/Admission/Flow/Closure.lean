module

public import Kernel.Admission.Flow.Check
public import Kernel.Admission.Flow.Closure
public import Kernel.Admission.Flow.Level
public import Kernel.Laws.Admission.Flow
public import Kernel.Laws.Flow.Concurrent
public import Kernel.Laws.IL.Reads
import Kernel.Laws.IL.Types.Work
import all Kernel.Admission.Flow.Closure

-- guard-exception(10): the laws read `Admission.Flow.Closure`'s bodies, which only this module may open (guard 5);
-- most of its theorems open one and the rest serve those (2026-12-17). A split needs the search and its readings in two
-- executable modules.

/-! # Laws of the closure walk's searches: what `Kernel.Admission.Flow.Closure`'s readings mean

KD4: the walk checker (`Kernel.Laws.Admission.Flow.Check`) reads the closure walk's helpers without opening their bodies; this
module, which alone sees them (guard 5), states what each means. The parent chain (`chainOf`, `ancestor_chain`), the
origin set of a raise or removal (`originsOf_sound`) and a region's removal (`removesChecked_sound`, the Call-recursion
account of `Removes.called`) are each a closed set the law's derivations land in; the readings of the IL a walk step
makes (`onwardVisits_eq`, `entering_eq`) are stated as equations, since they read `Admission.Flow`'s
flow targets and Gateway routing, whose bodies only `Kernel.Laws.Admission.Flow` sees. The fuel searches the order
checks read bare, `ancestors` and `declaredIn`, never run out on an admitted program (`ancestors_admitted`,
`declaredIn_admitted`).

What the search took, its account counts (`closureWalk_counts`, `Counted`): each visit's names, removals, openings and
completions, so nothing is taken and left out of the account; and it takes the program's own visits alone
(`closureWalk_owns`). The readings that free a pair, a broadcast's takings, a removal, an Error's catcher, say no more than
the law does (`removes_of_checked`, `caughtWithin_sound`, `escaped_of`). `Kernel.Laws.Admission.Flow.Check` reads all of it
into `checkedWalk_covers`.

The statements assume admission's well-formed IL, as `Laws.Flow.Walk` does: every program element and boundary is the
one its identifier looks up (`Canonical`, unique identifiers, `il.reference`). What the walk reads of other owners'
guarded types enters as `Faithful`, one field per reading the law states as a constructor hypothesis; that the
registry's reading satisfies it is each owner's bridge.
-/

public section

namespace Kernel.Laws.Admission.Flow

open Kernel Kernel.Laws.IL
open Kernel.Admission.Flow (Closure Reading Taken Withdrawal ancestors around calledEntry calledLevel callerClosure
  callers callersOf catching caughtWithin chainOf closureWalk conditional conditionalCatches continuing contribution
  callInteriors declaredIn earlyEnd endedBy entering escaped escaping escapingCodes flowTargets handler heldSubscriptions
  holdsId interruption leavingOn mayRemove onwardVisits opened originsOf outward outwardFrom raiseOffers raisersOf recurs regionHolds
  regionMeets removal removesChecked routing running runsThrough signalled standsIn startingSubProcesses stopsAt subscriptionNames tabled visitKey visiting
  withins wokenReads)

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
  compensates : ∀ element, Laws.Flow.Compensates program element → reading.compensates element = true
  exitCompensates : ∀ element, Laws.Flow.ExitCompensates program element → reading.exitCompensates element = true
  compensationStart : ∀ subscription, reading.compensationStart subscription = true ↔ subscription.trigger = .compensation
  mayRunNone : ∀ element, Laws.Flow.MayRunNone element → reading.mayRunNone element = true
  nextInstance : ∀ element, Laws.Flow.NextInstance program element → reading.nextInstance element = true
  interrupts : ∀ element, Laws.Flow.Interrupts element → reading.interrupts element = true
  writes : ∀ element, reading.writes element = Kernel.writes element
  boundaryWrites : ∀ boundary, reading.fires boundary = { names := catchWrites boundary.subscription }
  begins : reading.begins = Kernel.Admission.Flow.handlersBegun reading program
  releases : reading.releases = Kernel.Admission.Flow.Level.unblocks program

/-- `Reading.begins` lists, for every Compensation throw and Cancel End, every handler the law says it may begin, as it does on
an admitted program (`Check.lean`'s `begins_handlers`). -/
@[expose] def BeginsHandlers (reading : Reading) (program : Program) : Prop :=
  ∀ thrower ∈ program.elements, Laws.Flow.Compensates program thrower →
    ∃ handlers, Kernel.Admission.Flow.tabled reading thrower.header.id = some handlers ∧
      ∀ handler, Laws.Flow.HandlersOf program thrower handler → handler.header.id ∈ handlers

/-- Which elements are handlers reads nothing of the table. -/
theorem handler_begins (reading : Reading) (begins : List (ElementId × List ElementId)) :
    handler { reading with begins } = handler reading := by rfl

/-- What the table lists for a throw is an entry of `Reading.begins`. -/
theorem tabled_mem {reading : Reading} {thrower : ElementId} {handlers : List ElementId}
    (listed : Kernel.Admission.Flow.tabled reading thrower = some handlers) : (thrower, handlers) ∈ reading.begins := by
  unfold Kernel.Admission.Flow.tabled at listed
  obtain ⟨⟨id, _⟩, found, rfl⟩ := Option.map_eq_some_iff.mp listed
  have same : id = thrower := beq_iff_eq.mp (List.find?_some (p := fun entry : ElementId × List ElementId => entry.1 == thrower) found)
  exact same ▸ List.mem_of_find?_eq_some found

/-- A throw with an entry in `Reading.begins` has one the table lists. -/
theorem tabled_isSome {reading : Reading} {thrower : ElementId} {handlers : List ElementId}
    (listed : (thrower, handlers) ∈ reading.begins) : (Kernel.Admission.Flow.tabled reading thrower).isSome = true := by
  unfold Kernel.Admission.Flow.tabled
  rw [Option.isSome_map]
  exact List.find?_isSome.mpr ⟨_, listed, beq_iff_eq.mpr rfl⟩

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

/-- A handler the table lists for a throw is among the throw's. -/
theorem handlersOf_mem {reading : Reading} {program : Program} (canonical : Canonical program) {thrower found : Element}
    {handlers : List ElementId} (listed : Kernel.Admission.Flow.tabled reading thrower.header.id = some handlers)
    (seated : found ∈ program.elements) (inside : found.header.id ∈ handlers) :
    found ∈ Kernel.Admission.Flow.handlersOf reading program thrower := by
  unfold Kernel.Admission.Flow.handlersOf
  rw [listed, Option.getD_some]
  exact List.mem_filterMap.mpr ⟨_, inside, canonical.element found seated⟩

/-- A handler's completion begins again every handler a throw that may have begun it may begin, and goes on after that throw. -/
theorem fellows_mem {reading : Reading} {program : Program} {element : Element} {thrower : ElementId} {handlers : List ElementId}
    (listed : (thrower, handlers) ∈ reading.begins) (own : element.header.id ∈ handlers) :
    (∀ found ∈ program.elements, handler reading found = true → found.header.id ∈ handlers →
      .enters found ∈ Kernel.Admission.Flow.fellows reading program element) ∧
    ∀ found ∈ program.elements, reading.compensates found = true → found.header.id = thrower →
      .completes found ∈ Kernel.Admission.Flow.fellows reading program element := by
  have mine : (thrower, handlers) ∈ reading.begins.filter (·.2.contains element.header.id) :=
    List.mem_filter.mpr ⟨listed, List.contains_iff_mem.mpr own⟩
  unfold Kernel.Admission.Flow.fellows
  refine ⟨fun found seated handles inside => List.mem_append_left _ (List.mem_map.mpr ⟨found, List.mem_filter.mpr ⟨seated, ?_⟩, rfl⟩),
    fun found seated compensates same => List.mem_append_right _ (List.mem_map.mpr ⟨found, List.mem_filter.mpr ⟨seated, ?_⟩, rfl⟩)⟩
  · exact Bool.and_eq_true_iff.mpr ⟨handles, List.any_eq_true.mpr ⟨_, mine, List.contains_iff_mem.mpr inside⟩⟩
  · exact Bool.and_eq_true_iff.mpr ⟨compensates, List.any_eq_true.mpr ⟨_, mine, beq_iff_eq.mpr same.symm⟩⟩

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

/-- A Signal or Conditional subscription the law names, `catching`'s picks take. -/
theorem picks_of {subscription : Subscription} (either : Laws.Flow.Signalled subscription ∨ Laws.Flow.Conditional subscription) :
    (signalled subscription || conditional subscription) = true := Bool.or_eq_true_iff.mpr either

/-- Every Conditional catch, boundary and Event Sub-Process start of the program is among those a write arms. -/
theorem conditionalCatches_mem {program : Program} {visit : Laws.Flow.Visit}
    (holds : Laws.Flow.ProgramCatching program Laws.Flow.Conditional visit) : ofLaw visit ∈ conditionalCatches program :=
  programCatching_mem (picks := conditional) holds

/-- A fired boundary's tokens enter the targets of its flows. -/
theorem firedVisits_eq {program : Program} {boundary : Boundary} :
    Kernel.Admission.Flow.firedVisits program boundary = (flowTargets program boundary.outgoing).map .enters := by
  unfold Kernel.Admission.Flow.firedVisits
  rfl

/-! ## Releases -/

/-- A Data Input Association the law says may be unavailable, `holdsInput` counts. -/
theorem holdsInput_of {element : Element} (reads : Laws.Flow.Associated element) :
    Kernel.Admission.Flow.holdsInput element = true := by
  obtain ⟨mapping, listed, dialect, every | named⟩ := reads
  · refine List.any_eq_true.mpr ⟨mapping, List.mem_append.mpr listed, ?_⟩
    simp only [dialect, every, decide_true, Bool.true_or, Bool.and_self]
  · refine List.any_eq_true.mpr ⟨mapping, List.mem_append.mpr listed, ?_⟩
    have read : (sourceReads mapping.source).names.isEmpty = false := by
      cases names : (sourceReads mapping.source).names with
      | nil => exact absurd names named
      | cons _ _ => rfl
    simp only [dialect, read, decide_true, Bool.not_false, Bool.or_true, Bool.and_self]

/-- An element the law says may hold, `mayHold` does. -/
theorem mayHold_of {program : Program} {element : Element} (holds : Laws.Flow.MayHold program element) :
    Kernel.Admission.Flow.mayHold program element = true := by
  obtain ⟨enveloped, reads⟩ := holds
  simp only [Kernel.Admission.Flow.mayHold, enveloped, Bool.true_and, Bool.or_eq_true]
  rcases reads with associated | every | named
  · exact .inl (.inl (holdsInput_of associated))
  · exact .inl (.inr every)
  · refine .inr ?_
    cases names : (heldLoopReads program element).names with
    | nil => exact absurd names named
    | cons _ _ => rfl

/-- A release the law makes of a write is among those `releasedBy` lists for it. -/
theorem releasedBy_mem {program : Program} {written : NameSet} {element : Element}
    {mayWait : Element → Bool} (seated : element ∈ program.elements) (holds : Laws.Flow.MayHold program element)
    (reads : (Laws.Flow.ReleaseReads program element).meets written = true) (waits : mayWait element = true) :
    ofLaw (.released element) ∈ Kernel.Admission.Flow.releasedBy program (Kernel.Admission.Flow.holders program) written mayWait := by
  unfold Kernel.Admission.Flow.releasedBy Kernel.Admission.Flow.holders
  refine List.mem_map.mpr ⟨element, List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨seated, mayHold_of holds⟩, ?_⟩, rfl⟩
  have same : releaseReads program element = Laws.Flow.ReleaseReads program element := by
    rw [Laws.IL.releaseReads_eq, Laws.Flow.ReleaseReads]
  simp only [same, reads, waits, Bool.and_self]

/-- What an element's run writes, by `running`: its footprint's writes and the reading's. -/
theorem running_writes {reading : Reading} {program : Program} {element : Element} :
    (running reading program element).footprint.writes = (footprint program element).writes.union (reading.writes element) := by
  simp only [Kernel.Admission.Flow.running]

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

theorem outwardFrom_keeps {program : Program} {next : Element → List Element} :
    ∀ {fuel : Nat} {found : List Element} {element : Element}, element ∈ found →
      element ∈ outwardFrom program next fuel found := by
  intro fuel
  induction fuel with
  | zero => exact fun member => member
  | succ _ kept =>
    intro _ _ member
    simp only [Kernel.Admission.Flow.outwardFrom]
    split
    · exact member
    · exact kept (List.mem_append_left _ member)

theorem outwardFrom_mem {program : Program} {next : Element → List Element} :
    ∀ {fuel : Nat} {found : List Element}, (∀ element ∈ found, element ∈ program.elements) →
      ∀ member ∈ outwardFrom program next fuel found, member ∈ program.elements := by
  intro fuel
  induction fuel with
  | zero => exact fun inside member held => inside member held
  | succ _ grownMem =>
    intro _ inside member held
    simp only [Kernel.Admission.Flow.outwardFrom] at held
    split at held
    · exact inside member held
    · refine grownMem (fun element grown => ?_) member held
      exact (List.mem_append.mp grown).elim (inside element) fun fresh => (List.mem_filter.mp fresh).1

/-- What the starts have and each step outward hands on, every member of the outward search has. -/
theorem outwardFrom_each {program : Program} (canonical : Canonical program) {next : Element → List Element} {holds : Element → Prop}
    (step : ∀ member ∈ program.elements, holds member → ∀ other ∈ next member, other ∈ program.elements ∧ holds other) :
    ∀ {fuel : Nat} {found : List Element}, (∀ member ∈ found, member ∈ program.elements ∧ holds member) →
      ∀ member ∈ outwardFrom program next fuel found, member ∈ program.elements ∧ holds member := by
  intro fuel
  induction fuel with
  | zero => exact fun starts member held => starts member held
  | succ _ ih =>
    intro found starts member held
    simp only [Kernel.Admission.Flow.outwardFrom] at held
    split at held
    · exact starts member held
    · refine ih (fun other grown => ?_) member held
      rcases List.mem_append.mp grown with old | fresh
      · exact starts other old
      · obtain ⟨seated, listed⟩ := List.mem_filter.mp fresh
        have around : ∀ around ∈ found.flatMap next, around ∈ program.elements := fun around inside =>
          let ⟨base, baseIn, leads⟩ := List.mem_flatMap.mp inside
          (step base (starts base baseIn).1 (starts base baseIn).2 around leads).1
        obtain ⟨base, baseIn, leads⟩ := List.mem_flatMap.mp
          (holdsId_mem canonical around seated (Bool.and_eq_true_iff.mp listed).1)
        exact step base (starts base baseIn).1 (starts base baseIn).2 other leads

/-- A Call a round of `callerClosure` adds is a Call of the called process a member belongs to. -/
theorem fresh_caller {program : Program} (canonical : Canonical program) {found : List Element} {call : Element}
    (fresh : call ∈ program.elements.filter fun call => holdsId (found.flatMap (callersOf program)) call && !holdsId found call) :
    ∃ member ∈ found, call ∈ callersOf program member := by
  obtain ⟨seated, held⟩ := List.mem_filter.mp fresh
  exact List.mem_flatMap.mp (holdsId_mem canonical (fun _ inside =>
    let ⟨_, _, called⟩ := List.mem_flatMap.mp inside; callersOf_mem called) seated (Bool.and_eq_true_iff.mp held).1)

theorem originsOf_sound {program : Program} {element : Element} (seated : element ∈ program.elements)
    {origins : List Element} (checked : originsOf program element = some origins) :
    element ∈ origins ∧ (∀ member ∈ origins, member ∈ program.elements) ∧
      ∀ member ∈ origins, ∀ call ∈ callersOf program member, holdsId origins call = true := by
  simp only [Kernel.Admission.Flow.originsOf] at checked
  split at checked
  · rename_i closed
    simp only [Option.some.injEq] at checked
    subst checked
    refine ⟨outwardFrom_keeps List.mem_cons_self, outwardFrom_mem (fun held member => ?_), fun member inside => ?_⟩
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
`Reading.begins` lists of the handlers a throw may begin (`Kernel.Laws.Admission.Flow.handlersOf_of`). -/
theorem usesOf_sound {reading : Reading} {program : Program} (faithful : Faithful reading program)
    (waits : ∀ {element : Element}, Laws.Flow.WaitsGateway element →
      element.gateway?.any (fun (_, payload) => (routing payload).waits) = true)
    {acts : Element → Prop} {names : NameSet → Prop} {completed : List ElementId} {written : NameSet}
    (ran : ∀ element, acts element → program.element? element.header.id = some element ∧ element.header.id ∈ completed)
    (wrote : ∀ found, names found → (found.all = true → written.all = true) ∧
      ∀ name, (found.all = true ∨ name ∈ found.names) → written.all = true ∨ name ∈ written.names)
    (handles : ∀ element found, acts element → Laws.Flow.Compensates program element → Laws.Flow.HandlersOf program element found →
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

theorem calledLevel_mem {program : Program} {element : Element} {level : List Element}
    (called : Laws.Flow.CalledLevel program element level) {child : Element} (inside : child ∈ level) :
    child ∈ calledLevel program element := by
  obtain ⟨work, call, ⟨process, bound, rfl⟩⟩ := called
  simp only [Kernel.Admission.Flow.calledLevel, call, Option.map_some, Option.getD_some]
  exact List.mem_flatMap.mpr ⟨process, bound, inside⟩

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

/-- A Call is no Scope, so `levelEntry` reads the level it opens. -/
theorem calledLevel_alone {program : Program} {element : Element} {level : List Element}
    (called : Laws.Flow.CalledLevel program element level) : element.scope? = none := by
  obtain ⟨_, call, _⟩ := called
  obtain ⟨_, has, _⟩ := Option.bind_eq_some_iff.mp call
  exact Laws.Step.activity?_scope? (Option.isSome_iff_exists.mpr ⟨_, has⟩)

theorem levelEntry_scope {program : Program} {element : Element} {header : Header} {payload : ScopePayload}
    (has : element.scope? = some (header, payload)) :
    (Kernel.Admission.Flow.levelEntry program element).begun = program.enteredChildren header.id ∧
      (Kernel.Admission.Flow.levelEntry program element).fired =
        startingSubProcesses (program.children (some header.id)) conditional :=
  ⟨by simp only [Kernel.Admission.Flow.levelEntry, has], by simp only [Kernel.Admission.Flow.levelEntry, has]⟩

theorem levelEntry_call {program : Program} {element : Element} (none : element.scope? = none) :
    (Kernel.Admission.Flow.levelEntry program element).begun = Kernel.Admission.Flow.calledStarts program element ∧
      (Kernel.Admission.Flow.levelEntry program element).fired = startingSubProcesses (calledLevel program element) conditional :=
  ⟨by simp only [Kernel.Admission.Flow.levelEntry, none], by simp only [Kernel.Admission.Flow.levelEntry, none]⟩

/-- `levelEntry` lists what the law says begins with the level, and nothing else. -/
theorem levelBegins_iff {program : Program} {element child : Element} : Laws.Flow.LevelBegins program element child ↔
    child ∈ (Kernel.Admission.Flow.levelEntry program element).begun := by
  constructor
  · intro begins
    cases begins with
    | child has entered =>
      rw [(levelEntry_scope has).1]
      exact enteredChildren_iff.mpr entered
    | called level inside starts plain =>
      rw [(levelEntry_call (calledLevel_alone level)).1]
      exact calledStarts_iff.mpr ⟨_, level, inside, _, _, starts, plain⟩
  · intro inside
    cases has : element.scope? with
    | some pair =>
      obtain ⟨header, payload⟩ := pair
      rw [(levelEntry_scope has).1] at inside
      exact .child has (enteredChildren_iff.mp inside)
    | none =>
      rw [(levelEntry_call has).1] at inside
      obtain ⟨_, called, held, ⟨_, _, starts, plain⟩⟩ := calledStarts_iff.mp inside
      exact .called called held starts plain

/-- An Event Sub-Process the law says the entry fires, `levelEntry` lists. -/
theorem levelFires_mem {program : Program} {element start : Element} (fires : Laws.Flow.LevelFires program element start) :
    start ∈ (Kernel.Admission.Flow.levelEntry program element).fired := by
  obtain ⟨level, subscription, opens, ⟨inside, starting, picked⟩⟩ := fires
  have picked : subscription.trigger.condition?.isSome = true := picked
  rcases opens with ⟨header, payload, has, rfl⟩ | ⟨header, payload, work, ⟨process, has, call, ⟨bound, rfl⟩⟩⟩
  · rw [(levelEntry_scope has).2]
    exact startingSubProcesses_mem inside starting picked
  · have called : Laws.Flow.CalledLevel program element (program.processChildren process) :=
      ⟨work, by simp only [has, Option.bind_some, call], process, bound, rfl⟩
    rw [(levelEntry_call (calledLevel_alone called)).2]
    exact startingSubProcesses_mem (calledLevel_mem called inside) starting picked

/-- What the law says an entry begins in the level it opens, `enteredVisits` lists. -/
theorem levelEntry_mem {program : Program} {element : Element} {visit : Laws.Flow.Visit}
    (entered : Laws.Flow.LevelEntry program element visit) : ofLaw visit ∈ Kernel.Admission.Flow.enteredVisits program element := by
  obtain ⟨child, begins, rfl⟩ := entered
  unfold Kernel.Admission.Flow.enteredVisits
  exact List.mem_map.mpr ⟨child, List.mem_append.mpr (begins.imp levelBegins_iff.mp levelFires_mem), rfl⟩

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
  | level typed entered =>
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    rw [if_pos typed]
    exact levelEntry_mem entered
  | empty runsNone =>
    refine List.mem_append_right _ ?_
    simp only [faithful.mayRunNone _ runsNone, ite_true, List.mem_singleton, ofLaw]

theorem calledEntry_mem {program : Program} {element : Element} {visit : Laws.Flow.Visit}
    (entered : Laws.Flow.CalledEntry program element visit) : ofLaw visit ∈ calledEntry program element := by
  obtain ⟨none, entered⟩ := entered
  simp only [Kernel.Admission.Flow.calledEntry, none, Option.isSome_none, Bool.false_eq_true, ite_false]
  exact levelEntry_mem entered

/-! ## The instances around a visit

A walk keeps a visit's innermost Call alone (`Taken`); the chain of Calls the law gives it is a path along the walk's
entries. -/

/-- `chain` is a path along `entries`: each Call was entered from the instance the next one started, the last outside every
one. -/
@[expose] def Chained (entries : List Kernel.Admission.Flow.Entry) : List ElementId → Prop
  | [] => True
  | id :: rest => (id, rest.head?) ∈ entries ∧ Chained entries rest

theorem withins_mem {entries : List Kernel.Admission.Flow.Entry} {call : ElementId} {within : Option ElementId} :
    within ∈ withins entries call ↔ (call, within) ∈ entries := by
  unfold Kernel.Admission.Flow.withins
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨_, _⟩, inside, rfl⟩
    obtain ⟨held, same⟩ := List.mem_filter.mp inside
    exact beq_iff_eq.mp same ▸ held
  · exact fun inside => ⟨(call, within), List.mem_filter.mpr ⟨inside, BEq.rfl⟩, rfl⟩

theorem outward_keeps {entries : List Kernel.Admission.Flow.Entry} {passes : ElementId → Bool} :
    ∀ {fuel : Nat} {found : List (Option ElementId)} {top : Option ElementId}, top ∈ found →
      top ∈ outward entries passes fuel found := by
  intro fuel
  induction fuel with
  | zero => exact fun member => member
  | succ _ kept =>
    intro _ _ member
    simp only [Kernel.Admission.Flow.outward]
    split
    · exact member
    · exact kept (List.mem_append_left _ member)

/-- `outward` at one round per entry is closed: it holds every instance a Call `passes` admits was entered from. Each round
finds an entry whose instance was not yet held. -/
theorem outward_settled {entries : List Kernel.Admission.Flow.Entry} {passes : ElementId → Bool} :
    ∀ {fuel : Nat} {found : List (Option ElementId)}, entries.countP (fun entry => !found.contains entry.2) ≤ fuel →
      ∀ {id : ElementId}, some id ∈ outward entries passes fuel found → passes id = true →
        ∀ {within : Option ElementId}, (id, within) ∈ entries → within ∈ outward entries passes fuel found := by
  intro fuel
  induction fuel with
  | zero =>
    intro found few id _ _ within entered
    have held := List.countP_eq_zero.mp (Nat.le_zero.mp few) _ entered
    simpa only [Kernel.Admission.Flow.outward, Bool.not_eq_true', Bool.not_eq_false, List.contains_iff_mem] using held
  | succ fuel ih =>
    intro found few
    simp only [Kernel.Admission.Flow.outward]
    split
    · rename_i none
      intro id inside admits within entered
      cases held : found.contains within with
      | true => exact List.contains_iff_mem.mp held
      | false =>
        refine absurd (List.mem_eraseDups.mpr (List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨some id, inside, ?_⟩, ?_⟩))
          (List.eq_nil_iff_forall_not_mem.mp (List.isEmpty_iff.mp none) within)
        · simpa only [admits, ite_true] using withins_mem.mpr entered
        · rw [held]; rfl
    · rename_i some_
      refine ih (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le ?_ few))
      obtain ⟨within, fresh⟩ := List.exists_mem_of_ne_nil _ fun empty => some_ (List.isEmpty_iff.mpr empty)
      obtain ⟨around, missing⟩ := List.mem_filter.mp (List.mem_eraseDups.mp fresh)
      obtain ⟨top, _, entered⟩ := List.mem_flatMap.mp around
      obtain ⟨id, entered⟩ : ∃ id, (id, within) ∈ entries := by
        cases top with
        | none => cases entered
        | some id =>
          dsimp only at entered
          split at entered
          · exact ⟨id, withins_mem.mp entered⟩
          · cases entered
      refine countP_lt (fun other _ missed => ?_) entered missing ?_
      · simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, List.mem_append, not_or] at missed ⊢
        exact missed.1
      · simp only [Bool.not_eq_false', List.contains_iff_mem]
        exact List.mem_append_right _ fresh

/-- A Call on the chain around the instance an entry is made from starts a recursive instance. -/
theorem recurs_of {entries : List Kernel.Admission.Flow.Entry} {id : ElementId} {chain : List ElementId}
    (chained : Chained entries chain) (held : id ∈ chain) : recurs entries (id, chain.head?) = true := by
  unfold Kernel.Admission.Flow.recurs
  suffices climbs : ∀ {rest : List ElementId}, Chained entries rest → id ∈ rest →
      rest.head? ∈ outward entries (fun _ => true) entries.length [chain.head?] →
        some id ∈ outward entries (fun _ => true) entries.length [chain.head?] from
    List.contains_iff_mem.mpr (climbs chained held (outward_keeps List.mem_cons_self))
  intro rest
  induction rest with
  | nil => intro _ none; cases none
  | cons first rest ih =>
    intro along held inside
    rcases List.mem_cons.mp held with rfl | further
    · exact inside
    · exact ih along.2 further (outward_settled List.countP_le_length inside rfl along.1)

/-- What an ascent or a raise leaves of a chain is a chain. -/
theorem onward_chained {program : Program} {walk : Laws.Flow.Walk} {entries : List Kernel.Admission.Flow.Entry}
    {chain tag : List ElementId} {element : Element} {visit : Laws.Flow.Visit} (chained : Chained entries chain)
    (onward : Laws.Flow.OnwardAlong program walk chain element visit tag) : Chained entries tag := by
  cases onward with
  | blind => exact trivial
  | next => exact chained
  | parent => exact chained
  | starter => exact chained.2

theorem passed_eq {calls : List Kernel.Admission.Flow.Raise} :
    Kernel.Admission.Flow.passed calls = calls.flatMap fun call => [.visit (.passes call.1, call.2), .raise call] := by
  unfold Kernel.Admission.Flow.passed
  rfl

/-- Outside every called instance a raise passes any Call of the process it lies in. -/
theorem passing_blind {program : Program} {entries : List Kernel.Admission.Flow.Entry} {element call : Element}
    (calls : call ∈ callersOf program element) :
    (call, none) ∈ Kernel.Admission.Flow.passing program entries (element, none) := by
  simp only [Kernel.Admission.Flow.passing]
  exact List.mem_map.mpr ⟨call, calls, rfl⟩

/-- Inside a called instance a raise passes its Call, wherever that was entered from. -/
theorem passing_within {program : Program} {entries : List Kernel.Admission.Flow.Entry} {element call : Element} {id : ElementId}
    {within : Option ElementId} (located : program.element? id = some call) (entered : (id, within) ∈ entries) :
    (call, within) ∈ Kernel.Admission.Flow.passing program entries (element, some id) := by
  simp only [Kernel.Admission.Flow.passing, located]
  exact List.mem_map.mpr ⟨within, withins_mem.mpr entered, rfl⟩

theorem visiting_mem {visits : List Kernel.Admission.Flow.Visit} {visit : Kernel.Admission.Flow.Visit} {top : Option ElementId}
    (inside : visit ∈ visits) : Kernel.Admission.Flow.Task.visit (visit, top) ∈ visiting visits top := by
  unfold Kernel.Admission.Flow.visiting
  exact List.mem_map.mpr ⟨visit, inside, rfl⟩

/-- A visit the law's walk makes on its own way from `element`, lying in the called instances `chain` names, is among
`onwardAlong` with the innermost of its own, given what `continuing` reads (`onwardVisits_mem`). -/
theorem onwardAlong_mem {reading : Reading} {program : Program} (faithful : Faithful reading program)
    {walk : Kernel.Admission.Flow.Walk} {element : Element}
    (listed : ∀ {target}, Laws.Flow.Continuing program element target → target ∈ continuing program element)
    (empty : (∀ target, ¬ Laws.Flow.Continuing program element target) → continuing program element = [])
    {entries : List Kernel.Admission.Flow.Entry} {chain tag : List ElementId} {visit : Laws.Flow.Visit}
    (chained : Chained entries chain) (onward : Laws.Flow.OnwardAlong program (lawWalk walk) chain element visit tag) :
    Kernel.Admission.Flow.Task.visit (ofLaw visit, tag.head?) ∈
      Kernel.Admission.Flow.onwardAlong reading program walk entries element chain.head? := by
  have own : ∀ {visit : Laws.Flow.Visit}, Laws.Flow.OnwardVisit program (lawWalk walk) element visit →
      ofLaw visit ∈ onwardVisits reading program walk element := onwardVisits_mem faithful listed empty
  cases onward with
  | blind onward =>
    simp only [Kernel.Admission.Flow.onwardAlong, List.head?_nil]
    exact visiting_mem (own onward)
  | next continues =>
    simp only [Kernel.Admission.Flow.onwardAlong, List.head?_cons]
    split
    · exact visiting_mem (own (.next continues))
    · exact List.mem_append_left _ (visiting_mem (List.mem_map.mpr ⟨_, listed continues, rfl⟩))
  | parent ascends nowhere notHandler named into located =>
    simp only [Kernel.Admission.Flow.onwardAlong, List.head?_cons, named, Option.isSome_some, ite_true]
    exact visiting_mem (own (.parent ascends nowhere notHandler named into located))
  | starter ascends nowhere notHandler parentless into located =>
    have ascends : walk.ascends = true := ascends
    have into : _ = true := into
    have quiet : handler reading element = false := Bool.eq_false_iff.mpr fun holds => notHandler (handler_sound faithful holds)
    simp only [Kernel.Admission.Flow.onwardAlong, List.head?_cons, parentless, Option.isSome_none, Bool.false_eq_true, ite_false,
      located]
    refine List.mem_append_right _ ?_
    simp only [Kernel.Admission.Flow.returns, ascends, empty nowhere, List.isEmpty_nil, quiet, parentless, Option.isNone_none, into,
      Bool.not_false, Bool.and_self, ite_true]
    exact List.mem_map.mpr ⟨_, withins_mem.mpr chained.1, rfl⟩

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

/-! ## What one visit leaves in the answer -/

/-- Whether a walk stops at `element`, read through. -/
theorem stopsAt_eq {reading : Reading} {walk : Kernel.Admission.Flow.Walk} {element : Element} :
    stopsAt reading walk element = (walk.stop element && !runsThrough reading element) := by
  unfold Kernel.Admission.Flow.stopsAt
  rfl

/-- What a visit's run reads and writes, by the walk's account. -/
@[expose] def ranNames (reading : Reading) (program : Program) (walk : Kernel.Admission.Flow.Walk) :
    Kernel.Admission.Flow.Visit → Footprint
  | .fires boundary => { writes := reading.fires boundary }
  | .passes element => (running reading program element).footprint
  | .completes element => (running reading program element).footprint
  | .released _ => {}
  | .enters element =>
    if stopsAt reading walk element then { reads := beginReads program element }
    else (running reading program element).footprint

/-- The regions a visit removes, by the walk's account; the instance an escaping Error ends is read off the finished walk
(`escaped`). -/
@[expose] def removedBy (reading : Reading) (program : Program) : Kernel.Admission.Flow.Visit → List Withdrawal
  | .fires boundary => interruption program boundary
  | .passes _ => []
  | .released _ => []
  | .completes element => earlyEnd reading element
  | .enters element => removal reading element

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
  (Kernel.Admission.Flow.continuing program element ++ Kernel.Admission.Flow.begunInside program element).isEmpty

/-- The answer `found` holds everything the visit `visit` does: what its run reads and writes, the regions it removes, the
names of what it opens or ends, and the elements it begins and runs. -/
structure Counted (reading : Reading) (program : Program) (walk : Kernel.Admission.Flow.Walk) (found : Closure)
    (visit : Kernel.Admission.Flow.Visit) : Prop where
  reads : NamesWithin (ranNames reading program walk visit).reads found.footprint.reads
  writes : NamesWithin (ranNames reading program walk visit).writes found.footprint.writes
  lifetime : NamesWithin (lifetimeNames reading program walk visit) found.footprint.reads
  removed : ∀ withdrawal ∈ removedBy reading program visit, withdrawal ∈ found.withdraws
  ended : NamesWithin (endedBy reading program (removedBy reading program visit)) found.footprint.reads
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

theorem Keeps.same {before after : Closure} (footprint : after.footprint = before.footprint)
    (withdraws : after.withdraws = before.withdraws) (begun : after.begun = before.begun)
    (completed : after.completed = before.completed) (wakes : after.wakes = before.wakes) (ends : after.ends = before.ends) :
    Keeps before after where
  reads := footprint ▸ .refl _
  writes := footprint ▸ .refl _
  withdraws _ := withdraws ▸ id
  begun _ := begun ▸ id
  completed _ := completed ▸ id
  wakes _ := wakes ▸ id
  ends := ends ▸ id

theorem Counted.keep {reading : Reading} {program : Program} {walk : Kernel.Admission.Flow.Walk} {before after : Closure}
    {visit : Kernel.Admission.Flow.Visit} (counted : Counted reading program walk before visit)
    (keeps : Keeps before after) : Counted reading program walk after visit where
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
  ∀ taken ∈ found.taken, Counted reading program walk found taken.1

theorem Counts.step {reading : Reading} {program : Program} {walk : Kernel.Admission.Flow.Walk} {before after : Closure}
    (counts : Counts reading program walk before) {visit : Kernel.Admission.Flow.Visit} {top : Option ElementId}
    (took : after.taken = (visit, top) :: before.taken) (keeps : Keeps before after)
    (counted : Counted reading program walk after visit) : Counts reading program walk after := by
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
    (made : answer = Kernel.Admission.Flow.settledReads program found) :
    Counts reading program walk answer ∧ Woken program answer := by
  subst made
  unfold Kernel.Admission.Flow.settledReads
  have same := footprint_reads found.footprint (wokenReads program found.footprint.writes)
  refine ⟨fun taken inside => (counts taken inside).keep ⟨(footprint_left _ _).1, ?_,
    fun _ => id, fun _ => id, fun _ => id, fun _ => id, id⟩, ?_⟩
  · show NamesWithin _ (found.footprint.union _).writes
    rw [same]
    exact NamesWithin.refl _
  · show NamesWithin (wokenReads program (found.footprint.union _).writes) _
    rw [same]
    exact (footprint_right found.footprint { reads := wokenReads program found.footprint.writes }).1

private theorem running_removes {reading : Reading} {program : Program} {element : Element} :
    (running reading program element).withdraws = [] := rfl

private theorem take_new {α : Type} (new old : List α) : (new ++ old).take ((new ++ old).length - old.length) = new := by
  rw [List.length_append, Nat.add_sub_cancel, List.take_left]

/-- One more visit counts in the answer, whose footprint is `base`, which holds the earlier one and the visit's run, with the
names its subscriptions' openings and endings read. -/
private theorem visit_counts {reading : Reading} {program : Program} {walk : Kernel.Admission.Flow.Walk}
    {found after : Closure} (counts : Counts reading program walk found) {visit : Kernel.Admission.Flow.Visit}
    {top : Option ElementId} (took : after.taken = (visit, top) :: found.taken) (base : Footprint)
    (foot : after.footprint = base.union
      { reads := (lifetimeNames reading program walk visit).union (endedBy reading program (removedBy reading program visit)) })
    (kept : NamesWithin found.footprint.reads base.reads ∧ NamesWithin found.footprint.writes base.writes)
    (ran : NamesWithin (ranNames reading program walk visit).reads base.reads ∧
      NamesWithin (ranNames reading program walk visit).writes base.writes)
    (removed : after.withdraws = removedBy reading program visit ++ found.withdraws)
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
      (endedBy reading program (removedBy reading program visit))) after.footprint.reads :=
    foot ▸ (footprint_right base { reads := _ }).1
  refine counts.step took
    ⟨reads kept.1, writes kept.2, fun _ inside => removed ▸ List.mem_append_right _ inside, begun.1, completed.1, opens.1, ends.1⟩
    ⟨reads ran.1, writes ran.2, (NamesWithin.refl _).left.trans added, fun _ inside => removed ▸ List.mem_append_left _ inside,
      (NamesWithin.refl _).right.trans added, fun element same => ⟨begun.2 element same, opens.2 element same⟩, completed.2, ends.2⟩

private theorem search_counts {reading : Reading} {program : Program} {walk : Kernel.Admission.Flow.Walk} {held : List Element} :
    ∀ (fuel : Nat) (frontier : List Kernel.Admission.Flow.Task) (seen : List ((Nat × ElementId) × Option ElementId)) (found : Closure)
      (armed : Bool), Counts reading program walk found →
        Counts reading program walk (Kernel.Admission.Flow.closureWalk.go reading program walk held fuel frontier seen found armed) ∧
          Woken program (Kernel.Admission.Flow.closureWalk.go reading program walk held fuel frontier seen found armed) := by
  intro fuel
  induction fuel with
  | zero => intro frontier _ found _ counts; cases frontier <;> exact finished counts rfl
  | succ fuel ih =>
    intro frontier seen found armed counts
    cases frontier with
    | nil => exact finished counts rfl
    | cons head rest =>
      cases head with
      | entry entry =>
        rw [Kernel.Admission.Flow.closureWalk.go]
        split
        · exact ih _ _ _ _ counts
        · exact ih _ _ _ _ fun taken inside => (counts taken inside).keep (.same rfl rfl rfl rfl rfl rfl)
      | raise raise =>
        rw [Kernel.Admission.Flow.closureWalk.go]
        split
        · exact ih _ _ _ _ counts
        · exact ih _ _ _ _ fun taken inside => (counts taken inside).keep (.same rfl rfl rfl rfl rfl rfl)
      | visit taken =>
      obtain ⟨visit, top⟩ := taken
      rw [Kernel.Admission.Flow.closureWalk.go.eq_def]
      dsimp only
      split
      · exact ih _ _ _ _ counts
      · cases visit with
        | fires boundary =>
          refine ih _ _ _ _ (visit_counts counts (visit := .fires boundary) (top := top) rfl (found.footprint.union { writes := reading.fires boundary })
            (by dsimp only [lifetimeNames, removedBy]; rw [take_new])
            (footprint_left _ _) (footprint_right _ _) rfl ⟨fun _ => id, fun _ same => (nomatch same)⟩ ⟨fun _ => id, fun _ same => (nomatch same)⟩
            ⟨fun _ => id, fun _ same => same.elim (fun same => (nomatch same)) fun same => (nomatch same.1)⟩
            ⟨id, fun _ same => (nomatch same)⟩)
        | passes element =>
          refine ih _ _ _ _ (visit_counts counts (visit := .passes element) (top := top) rfl (found.footprint.union (running reading program element).footprint)
            (by dsimp only [lifetimeNames, removedBy]; rw [take_new]; rfl)
            (footprint_left _ _) (footprint_right _ _) rfl ⟨fun _ => id, fun _ same => (nomatch same)⟩ ⟨fun _ => id, fun _ same => (nomatch same)⟩
            ⟨fun _ => id, fun _ same => same.elim (fun same => (nomatch same)) fun same => (nomatch same.1)⟩
            ⟨id, fun _ same => (nomatch same)⟩)
        | released element =>
          refine ih _ _ _ _ (visit_counts counts (visit := .released element) (top := top) rfl (found.footprint)
            (by dsimp only [lifetimeNames, removedBy]; rw [Nat.sub_self, List.take_zero])
            ⟨NamesWithin.refl _, NamesWithin.refl _⟩ ⟨NamesWithin.empty _, NamesWithin.empty _⟩ rfl ⟨fun _ => id, fun _ same => (nomatch same)⟩ ⟨fun _ => id, fun _ same => (nomatch same)⟩
            ⟨fun _ => id, fun _ same => same.elim (fun same => (nomatch same)) fun same => (nomatch same.1)⟩
            ⟨id, fun _ same => (nomatch same)⟩)
        | completes element =>
          refine ih _ _ _ _ (visit_counts counts (visit := .completes element) (top := top) rfl
            (found.footprint.union (running reading program element).footprint)
            (by dsimp only [lifetimeNames, removedBy]; rw [running_removes, List.nil_append, take_new])
            (footprint_left _ _) (footprint_right _ _) rfl ⟨fun _ => id, fun _ same => (nomatch same)⟩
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
            simp only [halted, ite_true]
            refine ih _ _ _ _ (visit_counts counts (visit := .enters element) (top := top) rfl
              (found.footprint.union { reads := beginReads program element })
              (by dsimp only [lifetimeNames, removedBy]; rw [take_new, halted]; rfl)
              (footprint_left _ _) ?_
              rfl ⟨fun _ => List.mem_cons_of_mem _, begins⟩
              ⟨fun _ => List.mem_append_left _, halted ▸ opens⟩ ⟨fun _ => id, fun _ same => ?_⟩
              ⟨id, fun _ same goes => by cases same; rw [halted] at goes; cases goes⟩)
            · simp only [ranNames, halted, ite_true]
              exact footprint_right found.footprint { reads := beginReads program element }
            · rcases same with same | ⟨same, runs⟩
              · cases same
              · cases same; rw [halted] at runs; cases runs
          | false =>
            simp only [halted, Bool.false_eq_true, ite_false]
            refine ih _ _ _ _ (visit_counts counts (visit := .enters element) (top := top) rfl
              (found.footprint.union (running reading program element).footprint)
              (by dsimp only [lifetimeNames, removedBy]; rw [running_removes, List.nil_append, take_new, halted]; rfl)
              (footprint_left _ _) ?_
              rfl ⟨fun _ => List.mem_cons_of_mem _, begins⟩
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

theorem starting_own {level : List Element} {starts : Subscription → Bool} :
    ∀ start ∈ Kernel.Admission.Flow.startingSubProcesses level starts, start ∈ level := fun _ inside => by
  unfold Kernel.Admission.Flow.startingSubProcesses at inside
  exact (List.mem_filter.mp inside).1

private theorem ancestors_own {program : Program} {fuel : Nat} {parent : Option ElementId} :
    ∀ member ∈ Kernel.Admission.Flow.ancestors program fuel parent, member ∈ program.elements := fun _ inside =>
  element?_mem (ancestors_found inside)

theorem calledLevel_own {program : Program} {element : Element} :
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
  obtain ⟨_, _, found⟩ := List.mem_filterMap.mp inside
  exact element?_mem found

private theorem fellows_own {reading : Reading} {program : Program} {element : Element} :
    ∀ visit ∈ Kernel.Admission.Flow.fellows reading program element, Owned program visit := fun visit inside => by
  unfold Kernel.Admission.Flow.fellows at inside
  rcases List.mem_append.mp inside with fellow | trigger
  · obtain ⟨handler, held, rfl⟩ := List.mem_map.mp fellow
    exact .enters (List.mem_filter.mp held).1
  · obtain ⟨thrower, held, rfl⟩ := List.mem_map.mp trigger
    exact .completes (List.mem_filter.mp held).1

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
    ∀ visit ∈ Kernel.Admission.Flow.levelCatchers reading program element, Owned program visit := fun visit inside => by
  unfold Kernel.Admission.Flow.levelCatchers at inside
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

private theorem catchers_own {reading : Reading} {program : Program} {element : Element} (member : element ∈ program.elements) :
    ∀ visit ∈ Kernel.Admission.Flow.catchers reading program element, Owned program visit := fun visit inside => by
  unfold Kernel.Admission.Flow.catchers at inside
  obtain ⟨origin, held, either⟩ := List.mem_flatMap.mp inside
  rcases List.mem_append.mp either with own | passed
  · exact levelCatchers_own (outwardFrom_mem (fun _ at_ => List.mem_singleton.mp at_ ▸ member) origin held) visit own
  · obtain ⟨call, calls, rfl⟩ := List.mem_map.mp passed
    exact .passes (callersOf_mem calls)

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
      · exact fellows_own visit continued
      · cases continued
  · exact signalsCaught_own visit caught

theorem beyond_own {reading : Reading} {program : Program} {element : Element} (member : element ∈ program.elements)
    {completes : Bool} : ∀ visit ∈ Kernel.Admission.Flow.beyond reading program element completes, Owned program visit :=
  fun visit inside => by
    unfold Kernel.Admission.Flow.beyond at inside
    rcases List.mem_append.mp inside with raised | besides
    · split at raised
      · exact catchers_own member visit raised
      · cases raised
    · exact besides_own visit besides

theorem onwardVisits_own {reading : Reading} {program : Program} {walk : Kernel.Admission.Flow.Walk} {element : Element} :
    ∀ visit ∈ Kernel.Admission.Flow.onwardVisits reading program walk element, Owned program visit := fun visit inside => by
  unfold Kernel.Admission.Flow.onwardVisits at inside
  rcases List.mem_append.mp inside with onward | ascent
  · obtain ⟨target, held, rfl⟩ := List.mem_map.mp onward
    rw [continuing_eq] at held
    exact .enters (flowTargets_own target held)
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

theorem firedVisits_own {program : Program} {boundary : Boundary} :
    ∀ visit ∈ Kernel.Admission.Flow.firedVisits program boundary, Owned program visit := fun visit inside => by
  rw [firedVisits_eq] at inside
  obtain ⟨target, held, rfl⟩ := List.mem_map.mp inside
  exact .enters (flowTargets_own target held)

theorem enteredVisits_own {program : Program} {element : Element} :
    ∀ visit ∈ Kernel.Admission.Flow.enteredVisits program element, Owned program visit := fun visit inside => by
  unfold Kernel.Admission.Flow.enteredVisits at inside
  obtain ⟨child, held, rfl⟩ := List.mem_map.mp inside
  refine .enters ?_
  cases has : element.scope? with
  | some pair =>
    obtain ⟨header, payload⟩ := pair
    rw [(levelEntry_scope has).1, (levelEntry_scope has).2, enteredChildren_eq] at held
    exact (List.mem_append.mp held).elim (fun begun => mem_children (List.mem_filter.mp begun).1)
      fun fired => mem_children (starting_own child fired)
  | none =>
    rw [(levelEntry_call has).1, (levelEntry_call has).2] at held
    unfold Kernel.Admission.Flow.calledStarts at held
    exact (List.mem_append.mp held).elim (fun begun => calledLevel_own child (List.mem_filter.mp begun).1)
      fun fired => calledLevel_own child (starting_own child fired)

/-- An Event Sub-Process an entry fires is the program's own, for a module that does not see `enteredVisits`' body. -/
theorem levelFired_own {program : Program} {element start : Element}
    (fired : start ∈ (Kernel.Admission.Flow.levelEntry program element).fired) : Owned program (.enters start) := by
  refine enteredVisits_own (element := element) _ ?_
  unfold Kernel.Admission.Flow.enteredVisits
  exact List.mem_map.mpr ⟨start, List.mem_append_right _ fired, rfl⟩

theorem calledEntry_own {program : Program} {element : Element} :
    ∀ visit ∈ Kernel.Admission.Flow.calledEntry program element, Owned program visit := fun visit inside => by
  unfold Kernel.Admission.Flow.calledEntry at inside
  split at inside
  · cases inside
  · exact enteredVisits_own visit inside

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
    · split at nested
      · exact enteredVisits_own visit nested
      · cases nested
  · split at empty
    · exact List.mem_singleton.mp empty ▸ .completes member
    · cases empty

theorem releasedBy_own {program : Program} {held : List Element} (hosted : ∀ element ∈ held, element ∈ program.elements) {written : NameSet} {mayWait : Element → Bool} :
    ∀ visit ∈ Kernel.Admission.Flow.releasedBy program held written mayWait, Owned program visit := fun visit inside => by
  unfold Kernel.Admission.Flow.releasedBy at inside
  obtain ⟨element, listed, rfl⟩ := List.mem_map.mp inside
  exact .released (hosted _ (List.mem_filter.mp listed).1)

theorem writeWakes_own {program : Program} {written : NameSet} :
    ∀ visit ∈ Kernel.Admission.Flow.writeWakes program written, Owned program visit := fun visit inside => by
  unfold Kernel.Admission.Flow.writeWakes at inside
  rcases List.mem_append.mp inside with caught | released
  · exact conditionalCatches_own visit (List.mem_filter.mp caught).1
  · refine releasedBy_own (fun _ held => ?_) visit released
    unfold Kernel.Admission.Flow.holders at held
    exact (List.mem_filter.mp held).1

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

/-- What a walk has still to take is the program's own; an entry's Call is looked up when it is taken. -/
@[expose] def OwnsTask (program : Program) : Kernel.Admission.Flow.Task → Prop
  | .visit taken => Owned program taken.1
  | .entry _ => True
  | .raise raise => raise.1 ∈ program.elements

theorem visiting_own {program : Program} {visits : List Kernel.Admission.Flow.Visit} {top : Option ElementId}
    (owns : ∀ visit ∈ visits, Owned program visit) : ∀ task ∈ visiting visits top, OwnsTask program task := fun task inside => by
  unfold Kernel.Admission.Flow.visiting at inside
  obtain ⟨visit, held, rfl⟩ := List.mem_map.mp inside
  exact owns visit held

private theorem onwardAlong_own {reading : Reading} {program : Program} {walk : Kernel.Admission.Flow.Walk}
    {entries : List Kernel.Admission.Flow.Entry} {element : Element} {top : Option ElementId} :
    ∀ task ∈ Kernel.Admission.Flow.onwardAlong reading program walk entries element top, OwnsTask program task := fun task inside => by
  unfold Kernel.Admission.Flow.onwardAlong at inside
  split at inside
  · exact visiting_own onwardVisits_own task inside
  · split at inside
    · exact visiting_own onwardVisits_own task inside
    · rcases List.mem_append.mp inside with onward | ascent
      · refine visiting_own (fun visit held => ?_) task onward
        obtain ⟨target, continues, rfl⟩ := List.mem_map.mp held
        rw [continuing_eq] at continues
        exact .enters (flowTargets_own target continues)
      · split at ascent
        · rename_i call located
          split at ascent
          · obtain ⟨_, _, rfl⟩ := List.mem_map.mp ascent
            exact Owned.completes (element?_mem located)
          · cases ascent
        · cases ascent

private theorem passed_own {program : Program} {calls : List Kernel.Admission.Flow.Raise}
    (owns : ∀ call ∈ calls, call.1 ∈ program.elements) :
    ∀ task ∈ Kernel.Admission.Flow.passed calls, OwnsTask program task := fun task inside => by
  unfold Kernel.Admission.Flow.passed at inside
  obtain ⟨call, held, either⟩ := List.mem_flatMap.mp inside
  simp only [List.mem_cons, List.not_mem_nil, or_false] at either
  rcases either with rfl | rfl
  · exact Owned.passes (owns call held)
  · exact owns call held

private theorem passing_own {program : Program} {entries : List Kernel.Admission.Flow.Entry} {raise : Kernel.Admission.Flow.Raise} :
    ∀ call ∈ Kernel.Admission.Flow.passing program entries raise, call.1 ∈ program.elements := fun call inside => by
  unfold Kernel.Admission.Flow.passing at inside
  split at inside
  · obtain ⟨_, calls, rfl⟩ := List.mem_map.mp inside
    exact callersOf_mem calls
  · split at inside
    · rename_i located
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp inside
      exact element?_mem located
    · cases inside

private theorem entryTasks_own {reading : Reading} {program : Program} {walk : Kernel.Admission.Flow.Walk} {found : Closure}
    {entry : Kernel.Admission.Flow.Entry} :
    ∀ task ∈ Kernel.Admission.Flow.entryTasks reading program walk found entry, OwnsTask program task := fun task inside => by
  unfold Kernel.Admission.Flow.entryTasks at inside
  split at inside
  · cases inside
  · rename_i call located
    have seated := element?_mem located
    simp only [List.mem_append] at inside
    rcases inside with ((begun | again) | ended) | raised
    · exact visiting_own calledEntry_own task begun
    · refine visiting_own (fun visit held => ?_) task again
      obtain ⟨_, _, made⟩ := List.mem_flatMap.mp held
      exact calledEntry_own visit made
    · split at ended
      · exact List.mem_singleton.mp ended ▸ Owned.completes seated
      · cases ended
    · split at raised
      · exact passed_own (fun other held => List.mem_singleton.mp held ▸ seated) task raised
      · cases raised

private theorem search_owns {reading : Reading} {program : Program} {walk : Kernel.Admission.Flow.Walk} {held : List Element}
    (hosted : ∀ element ∈ held, element ∈ program.elements) :
    ∀ (fuel : Nat) (frontier : List Kernel.Admission.Flow.Task) (seen : List ((Nat × ElementId) × Option ElementId))
      (found : Closure) (armed : Bool), OwnsAll program found.taken → (∀ visit ∈ found.wakes, Owned program visit) →
        (∀ task ∈ frontier, OwnsTask program task) →
        OwnsAll program (Kernel.Admission.Flow.closureWalk.go reading program walk held fuel frontier seen found armed).taken ∧
          ∀ visit ∈ (Kernel.Admission.Flow.closureWalk.go reading program walk held fuel frontier seen found armed).wakes,
            Owned program visit := by
  intro fuel
  induction fuel with
  | zero => intro frontier _ found _ took woken _; cases frontier <;> exact ⟨took, woken⟩
  | succ fuel ih =>
    intro frontier seen found armed took woken waiting
    cases frontier with
    | nil => exact ⟨took, woken⟩
    | cons head rest =>
      have own := waiting _ List.mem_cons_self
      have later : ∀ task ∈ rest, OwnsTask program task := fun task inside => waiting task (List.mem_cons_of_mem _ inside)
      have both : ∀ {first second : List Kernel.Admission.Flow.Task}, (∀ task ∈ first, OwnsTask program task) →
          (∀ task ∈ second, OwnsTask program task) → ∀ task ∈ first ++ second, OwnsTask program task :=
        fun one two task inside => (List.mem_append.mp inside).elim (one task) (two task)
      cases head with
      | entry entry =>
        rw [Kernel.Admission.Flow.closureWalk.go]
        split
        · exact ih _ _ _ _ took woken later
        · exact ih _ _ _ _ took woken (both later entryTasks_own)
      | raise raise =>
        rw [Kernel.Admission.Flow.closureWalk.go]
        split
        · exact ih _ _ _ _ took woken later
        · exact ih _ _ _ _ took woken (both later (both (visiting_own (levelCatchers_own own)) (passed_own passing_own)))
      | visit taken =>
      obtain ⟨visit, top⟩ := taken
      have own : Owned program visit := own
      have grown : OwnsAll program ((visit, top) :: found.taken) := fun taken inside => by
        rcases List.mem_cons.mp inside with rfl | earlier
        · exact own
        · exact took taken earlier
      have extends_ : ∀ {next released : List Kernel.Admission.Flow.Task} {arms : Bool}, (∀ task ∈ next, OwnsTask program task) →
          (∀ task ∈ released, OwnsTask program task) → ∀ task ∈ rest ++ if arms = true then
            next ++ released ++ visiting (Kernel.Admission.Flow.conditionalCatches program) none else next ++ released,
              OwnsTask program task := by
        intro next released arms ownNext ownReleased
        refine both later ?_
        split
        · exact both (both ownNext ownReleased) (visiting_own conditionalCatches_own)
        · exact both ownNext ownReleased
      have releases : ∀ {written : NameSet} {mayWait : Element → Bool} {fresh : Kernel.Admission.Flow.Visit → Bool},
          ∀ task ∈ visiting ((Kernel.Admission.Flow.releasedBy program held written mayWait).filter fresh) none, OwnsTask program task :=
        visiting_own fun released inside => releasedBy_own hosted released (List.mem_filter.mp inside).1
      have following : ∀ {element : Element} {entries : List Kernel.Admission.Flow.Entry}, element ∈ program.elements →
          ∀ task ∈ Kernel.Admission.Flow.onwardAlong reading program walk entries element top ++
            ((if reading.raises element = true then [Kernel.Admission.Flow.Task.raise (element, top)] else []) ++
              visiting (Kernel.Admission.Flow.beyond.besides reading program element true) none), OwnsTask program task := by
        intro element entries member
        refine both onwardAlong_own (both (fun task inside => ?_) (visiting_own besides_own))
        split at inside
        · exact List.mem_singleton.mp inside ▸ member
        · cases inside
      have one : ∀ {visit : Kernel.Admission.Flow.Visit}, Owned program visit → ∀ task ∈ visiting [visit] top, OwnsTask program task :=
        fun owned => visiting_own fun _ inside => List.mem_singleton.mp inside ▸ owned
      rw [Kernel.Admission.Flow.closureWalk.go.eq_def]
      dsimp only
      split
      · exact ih _ _ _ _ took woken later
      · cases visit with
        | fires boundary => exact ih _ _ _ _ grown woken (extends_ (visiting_own firedVisits_own) releases)
        | passes element => exact ih _ _ _ _ grown woken (extends_ (fun _ inside => (nomatch inside)) releases)
        | released element =>
          exact ih _ _ _ _ grown woken (extends_ (one (.enters (own.element (.inr (.inr (.inl rfl)))))) releases)
        | completes element =>
          have member := own.element (.inr (.inl rfl))
          refine ih _ _ _ _ grown woken (extends_ (both (following member) fun task inside => ?_) releases)
          split at inside
          · exact one (.enters member) task inside
          · cases inside
        | enters element =>
          have member := own.element (.inl rfl)
          have entry : ∀ task ∈ visiting (entering reading program element) top ++
              (if (calledEntry program element).isEmpty = true then [] else [Kernel.Admission.Flow.Task.entry (element.header.id, top)]),
                OwnsTask program task := by
            refine both (visiting_own (entering_own member)) fun task inside => ?_
            split at inside
            · cases inside
            · exact List.mem_singleton.mp inside ▸ trivial
          have opens : ∀ (halts : Bool), ∀ visit ∈ found.wakes ++ opened program element halts, Owned program visit :=
            fun _ visit inside => (List.mem_append.mp inside).elim (woken visit) (opened_own member visit)
          dsimp only
          split
          · exact ih _ _ _ _ grown (opens _) (extends_ entry releases)
          · exact ih _ _ _ _ grown (opens _) (extends_ (both entry (following member)) releases)

/-- **The search takes only the program's own visits** and leaves only its own resumptions open, from starts that are. -/
theorem closureWalk_owns {reading : Reading} {program : Program} {walk : Kernel.Admission.Flow.Walk}
    {begun : List Kernel.Admission.Flow.Visit} (starts : ∀ visit ∈ begun, Owned program visit) :
    OwnsAll program (Kernel.Admission.Flow.closureWalk reading program walk begun).taken ∧
      ∀ visit ∈ (Kernel.Admission.Flow.closureWalk reading program walk begun).wakes, Owned program visit := by
  unfold Kernel.Admission.Flow.closureWalk
  exact search_owns (fun _ inside => (List.mem_filter.mp inside).1) _ _ _ _ _ (fun _ inside => (nomatch inside)) (fun _ inside => (nomatch inside)) (visiting_own starts)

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

/-- What follows a completion: its own way on, then what it makes beside it. -/
theorem after_eq {reading : Reading} {program : Program} {walk : Kernel.Admission.Flow.Walk} {element : Element} :
    Kernel.Admission.Flow.after reading program walk element =
      Kernel.Admission.Flow.onwardVisits reading program walk element ++ Kernel.Admission.Flow.beyond reading program element true := by
  rfl

theorem queuedBeside_eq {reading : Reading} {program : Program} {element : Element} :
    Kernel.Admission.Flow.queuedBeside reading program element = Kernel.Admission.Flow.beyond reading program element true ++
      if ((element.envelope?).bind (·.multiInstance)).isSome then [.enters element] else [] := by
  unfold Kernel.Admission.Flow.queuedBeside
  rfl

/-- A wake the law says a write may cause, `writeWakes` lists. -/
theorem writeWakes_mem {program : Program} {written : NameSet} {visit : Laws.Flow.Visit}
    (wakes : Laws.Flow.WriteWakes program written visit) : ofLaw visit ∈ Kernel.Admission.Flow.writeWakes program written := by
  unfold Kernel.Admission.Flow.writeWakes
  cases wakes with
  | conditional caught makes =>
    exact List.mem_append_left _ (List.mem_filter.mpr ⟨conditionalCatches_mem caught, mayMakeTrue_of (fun _ => id) id makes⟩)
  | release seated holds reads => exact List.mem_append_right _ (releasedBy_mem seated holds reads rfl)

/-- A visit some write may wake is a Conditional resumption or the release of an element that may hold. -/
theorem wakeable_mem {program : Program} {visit : Laws.Flow.Visit}
    (wakes : Laws.Flow.Wakeable program visit) :
    ofLaw visit ∈ Kernel.Admission.Flow.conditionalCatches program ++ Kernel.Admission.Flow.releasable program := by
  obtain ⟨written, wakes⟩ := wakes
  cases wakes with
  | conditional caught _ => exact List.mem_append_left _ (conditionalCatches_mem caught)
  | release seated holds _ =>
    exact List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨seated, mayHold_of holds⟩, rfl⟩)

/-- A wake the law says `element` holds is a Conditional resumption of its own or its own release. -/
theorem owns_mem {program : Program} {element : Element} {visit : Laws.Flow.Visit}
    (owns : Laws.Flow.Owns program element visit) :
    ofLaw visit ∈ Kernel.Admission.Flow.catching Kernel.Admission.Flow.conditional element ++
      if Kernel.Admission.Flow.mayHold program element then [.released element] else [] := by
  cases owns with
  | conditional caught => exact List.mem_append_left _ (catching_mem (picks := Kernel.Admission.Flow.conditional) caught)
  | release holds =>
    refine List.mem_append_right _ ?_
    rw [ite_eq_left (mayHold_of holds)]
    exact List.mem_cons_self

theorem conditional_of {subscription : Subscription} (picked : Laws.Flow.Conditional subscription) :
    Kernel.Admission.Flow.conditional subscription = true := by
  unfold Kernel.Admission.Flow.conditional
  exact picked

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
      simpa only [Kernel.Admission.Flow.callerClosure, Kernel.Admission.Flow.outwardFrom, Bool.not_eq_true', Bool.not_eq_false] using held
    | succ fuel ih =>
      intro found few
      simp only [Kernel.Admission.Flow.callerClosure, Kernel.Admission.Flow.outwardFrom]
      split
      · rename_i none
        intro member inside call calls
        cases held : holdsId found call with
        | true => rfl
        | false =>
          have fresh : call ∈ program.elements.filter fun call =>
              holdsId (found.flatMap (callersOf program)) call && !holdsId found call :=
            List.mem_filter.mpr ⟨callersOf_own calls, by
              rw [holdsId_of_mem (List.mem_flatMap.mpr ⟨member, inside, calls⟩), held]; rfl⟩
          rw [List.isEmpty_iff.mp none] at fresh
          cases fresh
      · rename_i some_
        refine ih (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le ?_ few))
        obtain ⟨call, fresh⟩ := List.exists_mem_of_ne_nil _ fun empty => some_ (List.isEmpty_iff.mpr empty)
        obtain ⟨seated, missing⟩ := List.mem_filter.mp fresh
        refine countP_lt (fun other _ missed => ?_) seated (Bool.and_eq_true_iff.mp missing).2 ?_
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

theorem handlersOf_seated {program : Program} {thrower found : Element}
    (holds : Laws.Flow.HandlersOf program thrower found) : found ∈ program.elements := by
  obtain ⟨_, ⟨_, held, ⟨atLevel, declared, _⟩⟩ | ⟨_, _, ⟨_, declared, _⟩⟩⟩ := holds
  rotate_left
  · induction declared with
    | here inside => exact mem_children inside
    | inside _ _ child => exact mem_children child
  have levelHeld : ∀ element ∈ held, element ∈ program.elements := by
    rcases atLevel with ⟨_, _, _, ⟨_, _, made⟩⟩ | ⟨_, _, _, ⟨_, made⟩⟩
    · exact made ▸ fun _ child => mem_children child
    · exact made ▸ fun _ sibling => mem_siblings sibling
  induction declared with
  | here inside => exact levelHeld _ inside
  | inside _ _ child => exact mem_children child

/-- An element that is no handler stands in the Scope that declares it. -/
theorem standsIn_scope {reading : Reading} {program : Program} {element : Element} (plain : handler reading element = false)
    {parent : ElementId} (named : element.header.parent = some parent) :
    standsIn reading program element = (program.element? parent).map ([·]) := by
  unfold Kernel.Admission.Flow.standsIn
  simp only [plain, Bool.false_eq_true, ite_false, named]

/-- An element of a process level that is no handler stands in the Calls of its process. -/
theorem standsIn_level {reading : Reading} {program : Program} {element : Element} (plain : handler reading element = false)
    (top : element.header.parent = none) :
    standsIn reading program element = (program.processOf element.header).map (callers program) := by
  unfold Kernel.Admission.Flow.standsIn
  simp only [plain, Bool.false_eq_true, ite_false, top]

/-- Where admission settles where a handler stands, it stands beside every throw the law says may begin it. -/
theorem standsIn_thrown {reading : Reading} {program : Program} (faithful : Faithful reading program) {element thrower : Element}
    (handles : Laws.Flow.Handler element) (seated : thrower ∈ program.elements) (compensates : Laws.Flow.Compensates program thrower)
    (lists : ∀ handlers, tabled reading thrower.header.id = some handlers → element.header.id ∈ handlers)
    {around : List Element} (stands : standsIn reading program element = some around) : thrower ∈ around := by
  have throws : thrower ∈ program.elements.filter reading.compensates :=
    List.mem_filter.mpr ⟨seated, faithful.compensates _ compensates⟩
  unfold Kernel.Admission.Flow.standsIn at stands
  simp only [handler_of faithful handles, ite_true] at stands
  split at stands
  · rename_i settled
    cases stands
    obtain ⟨handlers, listed⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp settled thrower throws)
    refine List.mem_filter.mpr ⟨throws, ?_⟩
    simp only [listed, Option.getD_some]
    exact List.contains_iff_mem.mpr (lists _ listed)
  · cases stands

/-- Ways outward none of which meets a region hold no element the law says the region may remove. -/
theorem unmet_kept {reading : Reading} {program : Program} (canonical : Canonical program) (faithful : Faithful reading program)
    (begins : BeginsHandlers reading program) {withdrawal : Kernel.Admission.Flow.Withdrawal} (part : withdrawal.everything = false)
    {found : List Element} (inside : ∀ member ∈ found, member ∈ program.elements)
    (unmet : ∀ member ∈ found, regionMeets reading program withdrawal found member = false) {id : ElementId}
    (may : Laws.Flow.MayRemove program (regionOf withdrawal) id) : ∀ member ∈ found, member.header.id ≠ id := by
  have one : ∀ {member other : Element} {id : ElementId}, member ∈ found → member.header.id = id →
      program.element? id = some other → member = other := by
    intro member other id held same located
    subst same
    exact Option.some.inj ((canonical.element member (inside member held)).symm.trans located)
  have plain : ∀ {member : Element}, ¬ Laws.Flow.Handler member → handler reading member = false := fun free =>
    Bool.eq_false_iff.mpr fun handles => free (handler_sound faithful handles)
  have leads : ∀ {member : Element}, member ∈ found → ∀ {around : List Element}, standsIn reading program member = some around →
      ∀ other ∈ around, other ∈ program.elements → other ∈ found := by
    intro member held around stands other listed seated
    have quiet := (Bool.or_eq_false_iff.mp (unmet member held)).2
    simp only [stands, Bool.not_eq_false'] at quiet
    exact holdsId_mem canonical inside seated (List.all_eq_true.mp quiet other listed)
  have settled : ∀ {member : Element}, member ∈ found → standsIn reading program member = none →
      handler reading member = false ∧ member.header.parent = none := by
    intro member held stands
    have quiet := (Bool.or_eq_false_iff.mp (unmet member held)).2
    simp only [stands, Bool.or_eq_false_iff, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at quiet
    exact quiet
  have rooted : ∀ {member : Element} {root : ElementId}, member ∈ found → withdrawal.root = some root →
      (withdrawal.inclusive && member.header.id == root) = false ∧
        (!handler reading member && member.header.parent == some root) = false := by
    intro member root held named
    have quiet := (Bool.or_eq_false_iff.mp (unmet member held)).1
    simp only [named] at quiet
    exact Bool.or_eq_false_iff.mp quiet
  induction may with
  | everything every => exact absurd (part.symm.trans every) Bool.false_ne_true
  | host named inclusive _ =>
    intro member held same
    have named : withdrawal.root = some _ := named
    have inclusive : withdrawal.inclusive = true := inclusive
    have quiet := (rooted held named).1
    simp only [inclusive, same, beq_self_eq_true, Bool.and_self, Bool.true_eq_false] at quiet
  | inside named located free parent =>
    intro member held same
    have named : withdrawal.root = some _ := named
    obtain rfl : member = _ := one held same located
    have quiet := (rooted held named).2
    simp only [plain free, parent, beq_self_eq_true, Bool.not_false, Bool.and_self, Bool.true_eq_false] at quiet
  | level rootless sourced located alike =>
    intro member held same
    have rootless : withdrawal.root = none := rootless
    have sourced : program.element? withdrawal.source = some _ := sourced
    obtain rfl : member = _ := one held same located
    have quiet := (Bool.or_eq_false_iff.mp (unmet member held)).1
    simp only [rootless, sourced, Option.any_some, alike, beq_self_eq_true, Bool.true_eq_false] at quiet
  | @scope id parent element located free named _ ih =>
    intro member held same
    obtain rfl : member = _ := one held same located
    have stands := standsIn_scope (program := program) (plain free) named
    cases above : program.element? parent with
    | none =>
      rw [above, Option.map_none] at stands
      rw [(settled held stands).2] at named
      cases named
    | some around =>
      rw [above, Option.map_some] at stands
      exact ih around (leads held stands around List.mem_cons_self (element?_mem above)) (element?_header above)
  | @called id element call process located free top processed seated calls _ ih =>
    intro member held same
    obtain rfl : member = _ := one held same located
    have stands := standsIn_level (program := program) (plain free) top
    rw [processed, Option.map_some] at stands
    exact ih call (leads held stands call (calls_callers seated calls) seated) rfl
  | @begun id handled thrower located handles seated compensates holds _ ih =>
    intro member held same
    obtain rfl : member = _ := one held same located
    cases stands : standsIn reading program member with
    | none =>
      have quiet := (settled held stands).1
      rw [handler_of faithful handles] at quiet
      cases quiet
    | some around =>
      refine ih thrower (leads held stands thrower (standsIn_thrown faithful handles seated compensates
        (fun handlers listed => ?_) stands) seated) rfl
      obtain ⟨_, named, every⟩ := begins thrower seated compensates
      cases named.symm.trans listed
      exact every _ holds

/-- What a region that does not end everything may remove, the program holds. -/
theorem mayRemove_found {program : Program} {region : Laws.Flow.Region} {id : ElementId}
    (may : Laws.Flow.MayRemove program region id) : region.everything = true ∨ ∃ element, program.element? id = some element := by
  cases may with
  | everything every => exact .inl every
  | host _ _ located | inside _ located _ _ | level _ _ located _ | scope located _ _ _ | called located _ _ _ _ _ _
  | begun located _ _ _ _ _ => exact .inr ⟨_, located⟩

/-- A region that may remove an element by the law is one admission may remove (`mayRemove`), so an interference check
reading it refuses at least what the law's `Interferes` names. -/
theorem mayRemove_of {reading : Reading} {program : Program} (canonical : Canonical program) (faithful : Faithful reading program)
    (begins : BeginsHandlers reading program) {withdrawal : Kernel.Admission.Flow.Withdrawal} {id : ElementId}
    (may : Laws.Flow.MayRemove program (regionOf withdrawal) id) : mayRemove reading program withdrawal id = true := by
  unfold Kernel.Admission.Flow.mayRemove
  cases part : withdrawal.everything with
  | true => rfl
  | false =>
    obtain every | ⟨element, located⟩ := mayRemove_found may
    · exact absurd (part.symm.trans every) Bool.false_ne_true
    simp only [located, Option.any_some, Bool.false_or]
    have starts : ∀ member ∈ [element], member ∈ program.elements := fun member held => by
      rw [List.mem_singleton.mp held]
      exact element?_mem located
    refine Decidable.byContradiction fun missed => ?_
    exact unmet_kept (found := outwardFrom program (fun member => (standsIn reading program member).getD []) program.elements.length [element])
      canonical faithful begins part (outwardFrom_mem starts)
      (fun member held => Bool.eq_false_iff.mpr fun met => missed (List.any_eq_true.mpr ⟨member, held, met⟩)) may element
      (outwardFrom_keeps List.mem_cons_self) (element?_header located)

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
            simp only [Kernel.Admission.Flow.callerClosure, Kernel.Admission.Flow.outwardFrom] at inside
            split at inside
            · exact (starts member inside).2
            · refine ih (fun other grown => ?_) member inside
              rcases List.mem_append.mp grown with old | fresh
              · exact starts other old
              · obtain ⟨base, baseIn, calls⟩ := fresh_caller canonical fresh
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

private theorem raiseOffers_step {reading : Reading} {program : Program} (faithful : Faithful reading program)
    {subscription : Subscription} {element : Element} {around : List Element}
    (further : subscription ∈ raiseOffers reading program around → ∃ scope, (∃ id, element.header.parent = some id ∧
      program.element? id = some scope) ∧ Laws.Flow.RaiseOffered program scope subscription)
    (inside : subscription ∈ raiseOffers reading program (element :: around)) :
    Laws.Flow.RaiseOffered program element subscription := by
  rw [Kernel.Admission.Flow.raiseOffers] at inside
  rcases List.mem_append.mp inside with own | past
  · obtain ⟨boundary, attached, rfl⟩ := List.mem_map.mp own
    cases has : element.envelope? with
    | none => simp only [has, Option.map_none, Option.getD_none, List.not_mem_nil] at attached
    | some envelope =>
      simp only [has, Option.map_some, Option.getD_some] at attached
      exact .boundary has attached
  · split at past
    · cases past
    · rename_i leaves
      have leaves : ¬ Laws.Flow.Handler element := fun holds => leaves (handler_of faithful holds)
      rcases List.mem_append.mp past with beside | outer
      · split at beside
        · cases beside
        · rename_i starts
          obtain ⟨start, sibling, made⟩ := List.mem_filterMap.mp beside
          split at made
          · cases made
          · rename_i other
            obtain ⟨⟨header, payload⟩, isScope, started⟩ := Option.bind_eq_some_iff.mp made
            exact .beside leaves (fun holds => starts (faithful.interrupts element holds)) sibling
              (fun same => other (beq_iff_eq.mpr same)) ⟨header, payload, isScope, started⟩
      · obtain ⟨scope, ⟨id, parent, located⟩, offers⟩ := further outer
        exact .outward leaves parent located offers

/-- What admission counts as offered along an element and those around it, the law offers a raise from that element. -/
theorem raiseOffers_sound {reading : Reading} {program : Program} (faithful : Faithful reading program)
    {subscription : Subscription} : ∀ {fuel : Nat} {element : Element},
      subscription ∈ raiseOffers reading program (element :: ancestors program fuel element.header.parent) →
        Laws.Flow.RaiseOffered program element subscription := by
  intro fuel
  induction fuel with
  | zero =>
    intro element inside
    exact raiseOffers_step faithful (fun further => by simp only [ancestors, raiseOffers, List.not_mem_nil] at further) inside
  | succ fuel ih =>
    intro element inside
    refine raiseOffers_step faithful (fun further => ?_) inside
    cases parent : element.header.parent with
    | none => simp only [parent, ancestors, raiseOffers, List.not_mem_nil] at further
    | some id =>
      cases located : program.element? id with
      | none => simp only [parent, ancestors, located, raiseOffers, List.not_mem_nil] at further
      | some scope =>
        simp only [parent, ancestors, located] at further
        exact ⟨scope, ⟨id, rfl, located⟩, ih further⟩

theorem caughtWithin_sound {reading : Reading} {program : Program} (faithful : Faithful reading program)
    (catchesError : ∀ subscription code, reading.catchesError subscription code = true →
      Laws.Flow.CatchesError subscription code)
    {element : Element} {code : Option String} (caught : caughtWithin reading program element code = true) :
    Laws.Flow.CaughtWithin program element code := by
  unfold Kernel.Admission.Flow.caughtWithin at caught
  obtain ⟨subscription, inside, takes⟩ := List.any_eq_true.mp caught
  exact ⟨subscription, raiseOffers_sound faithful inside, catchesError subscription code takes⟩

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

private theorem raisersOf_keeps {interiors : List (Element × List Element)} {passes : Element → Bool} :
    ∀ {fuel : Nat} {found : List Element} {element : Element}, element ∈ found →
      element ∈ raisersOf interiors passes fuel found := by
  intro fuel
  induction fuel with
  | zero => exact fun member => member
  | succ _ kept =>
    intro _ _ member
    simp only [Kernel.Admission.Flow.raisersOf]
    split
    · exact member
    · exact kept (List.mem_append_left _ member)

/-- `raisersOf` at one round per Call is closed: it holds every Call with a member inside that `passes` admits. Each round
finds a Call not yet held. -/
theorem raisersOf_settled {interiors : List (Element × List Element)} {passes : Element → Bool} :
    ∀ {fuel : Nat} {found : List Element}, interiors.countP (fun pair => !holdsId found pair.1) ≤ fuel →
      ∀ {call : Element} {inner : List Element}, (call, inner) ∈ interiors → ∀ {member : Element}, member ∈ inner →
        holdsId (raisersOf interiors passes fuel found) member = true → passes member = true →
          holdsId (raisersOf interiors passes fuel found) call = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro found few call inner listed _ _ _ _
    have held := List.countP_eq_zero.mp (Nat.le_zero.mp few) _ listed
    simpa only [Kernel.Admission.Flow.raisersOf, Bool.not_eq_true', Bool.not_eq_false] using held
  | succ fuel ih =>
    intro found few
    simp only [Kernel.Admission.Flow.raisersOf]
    split
    · rename_i none
      intro call inner listed member inside held admits
      cases missing : holdsId found call with
      | true => rfl
      | false =>
        have fresh : (call, inner) ∈ interiors.filter fun (call, inner) => !holdsId found call && inner.any fun member =>
            holdsId found member && passes member :=
          List.mem_filter.mpr ⟨listed, Bool.and_eq_true_iff.mpr ⟨by rw [missing]; rfl,
            List.any_eq_true.mpr ⟨member, inside, Bool.and_eq_true_iff.mpr ⟨held, admits⟩⟩⟩⟩
        rw [List.isEmpty_iff.mp none] at fresh
        cases fresh
    · rename_i some_
      refine ih (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le ?_ few))
      obtain ⟨pair, fresh⟩ := List.exists_mem_of_ne_nil _ fun empty => some_ (List.isEmpty_iff.mpr empty)
      obtain ⟨listed, missing⟩ := List.mem_filter.mp fresh
      refine countP_lt (fun other _ missed => ?_) listed (Bool.and_eq_true_iff.mp missing).1 ?_
      · simp only [Kernel.Admission.Flow.holdsId, List.any_append, Bool.not_or, Bool.and_eq_true] at missed ⊢
        exact missed.1
      · simp only [Kernel.Admission.Flow.holdsId, List.any_append, Bool.not_eq_false', Bool.or_eq_true]
        exact .inr (List.any_eq_true.mpr ⟨pair.1, List.mem_map.mpr ⟨pair, fresh, rfl⟩, BEq.rfl⟩)

/-- An Error the law raises from `element` is one `escaping` lists with `element` among its raisers: an own Error starts the
search, and a Call's lies in the closed set with the element of its called process that lets it escape. -/
private theorem escaping_holds {reading : Reading} {program : Program} (faithful : Faithful reading program)
    (canonical : Canonical program)
    (headed : ScopesHeaded program) (ended : ChainsEnd program) (errors : Exact reading program) {element : Element}
    {code : Option String} (raises : Laws.Flow.RaisesError program element code) : element ∈ program.elements →
      ∃ error ∈ escaping reading program, error.code = code ∧ holdsId error.raisers element = true := by
  have own : ∀ {element : Element} {code : Option String}, element ∈ program.elements →
      element.activity?.bind (fun (_, payload) => payload.work.call?) = none → reading.errorCode element = some code →
        ∃ error ∈ escaping reading program, error.code = code ∧ holdsId error.raisers element = true := by
    intro element code seated plain coded
    unfold Kernel.Admission.Flow.escaping
    refine ⟨_, List.mem_filterMap.mpr ⟨element, seated, by
      simp only [plain, Option.isSome_none, Bool.false_eq_true, ite_false, coded, Option.map_some]; rfl⟩, rfl, ?_⟩
    exact holdsId_of_mem (raisersOf_keeps List.mem_cons_self)
  induction raises with
  | @thrown element record throws =>
    intro seated
    refine own seated ?_ (errors.thrown element record throws)
    obtain ⟨header, payload, isEvent, _⟩ := throws
    simp only [Laws.Step.event?_activity? (Option.isSome_iff_exists.mpr ⟨_, isEvent⟩), Option.bind_none]
  | @work element work works kind =>
    intro seated
    refine own seated ?_ (errors.work element work works kind)
    obtain ⟨header, payload, isActivity, rfl⟩ := works
    rw [isActivity]
    rcases kind with ⟨task, same⟩ | ⟨task, same⟩ <;> simp only [Option.bind_some, same, call?_service, call?_send]
  | @call element inner work call process code works called bound declared _ uncaught ih =>
    intro seated
    have level : ∀ child ∈ program.processChildren process, child ∈ program.elements := fun _ => mem_processChildren
    have innerSeated := declared_seated level declared
    obtain ⟨error, listed, same, held⟩ := ih innerSeated
    refine ⟨error, listed, same, ?_⟩
    unfold Kernel.Admission.Flow.escaping at listed
    obtain ⟨source, _, made⟩ := List.mem_filterMap.mp listed
    split at made
    · cases made
    · obtain ⟨code', _, rfl⟩ := Option.map_eq_some_iff.mp made
      have same : code' = code := same
      subst same
      obtain ⟨header, payload, isActivity, rfl⟩ := works
      refine raisersOf_settled List.countP_le_length (inner := (program.calledProcessFor
        program.options.calledElementResolution (program.caller element.header) call).flatMap fun process =>
          declaredIn program program.elements.length (program.processChildren process)) ?_
        (List.mem_flatMap.mpr ⟨process, bound, declaredIn_of canonical headed ended level declared⟩) held ?_
      · unfold Kernel.Admission.Flow.callInteriors
        exact List.mem_filterMap.mpr ⟨element, seated, by simp only [isActivity, Option.bind_some, called, Option.map_some]⟩
      · simp only [Bool.not_eq_eq_eq_not, Bool.not_true]
        exact Bool.eq_false_iff.mpr fun caught =>
          uncaught (caughtWithin_sound faithful errors.catches caught)

/-- The code of an Error the law says escapes `element`'s own process level, `escapingCodes` lists. -/
private theorem escapingCodes_of {reading : Reading} {program : Program} (faithful : Faithful reading program)
    (canonical : Canonical program)
    (headed : ScopesHeaded program) (ended : ChainsEnd program) (errors : Exact reading program) {element : Element}
    (seated : element ∈ program.elements) {code : Option String} (raises : Laws.Flow.RaisesError program element code)
    (uncaught : ¬ Laws.Flow.CaughtWithin program element code) :
    code ∈ escapingCodes reading program (escaping reading program) element := by
  obtain ⟨error, listed, rfl, held⟩ := escaping_holds faithful canonical headed ended errors raises seated
  unfold Kernel.Admission.Flow.escapingCodes
  refine List.mem_map.mpr ⟨error, List.mem_filter.mpr ⟨listed, ?_⟩, rfl⟩
  simp only [held, Bool.true_and, Bool.not_eq_eq_eq_not, Bool.not_true]
  exact Bool.eq_false_iff.mpr fun caught => uncaught (caughtWithin_sound faithful errors.catches caught)

/-- **An Error the law says escapes along a chain, a path of the walk's entries, admission says ends the instance.** -/
theorem escaped_of {reading : Reading} {program : Program} (faithful : Faithful reading program)
    (canonical : Canonical program) (headed : ScopesHeaded program) (ended : ChainsEnd program) (errors : Exact reading program)
    {element : Element} (seated : element ∈ program.elements) {entries : List Kernel.Admission.Flow.Entry}
    {chain : List ElementId} (chained : Chained entries chain)
    {runs : List Kernel.Admission.Flow.Raise} (ran : (element, chain.head?) ∈ runs) {region : Laws.Flow.Region}
    (unhandled : Laws.Flow.UnhandledAlong program chain element region) :
    ∃ withdrawal ∈ escaped reading program entries runs, regionOf withdrawal = region := by
  obtain ⟨fails, ⟨code, raises, uncaught, along⟩, rfl⟩ := unhandled
  refine ⟨{ source := element.header.id, root := none, inclusive := false, everything := true }, ?_, rfl⟩
  simp only [Kernel.Admission.Flow.escaped, fails, BEq.rfl, ite_true]
  refine List.mem_map.mpr ⟨(element, chain.head?), List.mem_filter.mpr ⟨ran, List.any_eq_true.mpr
    ⟨code, escapingCodes_of faithful canonical headed ended errors seated raises uncaught,
      List.contains_iff_mem.mpr ?_⟩⟩, rfl⟩
  suffices climbs : ∀ {passes : ElementId → Bool}, (∀ id ∈ chain, passes id = true) → ∀ {rest : List ElementId},
      (∀ id ∈ rest, id ∈ chain) → Chained entries rest → rest.head? ∈ outward entries passes entries.length [chain.head?] →
        none ∈ outward entries passes entries.length [chain.head?] by
    refine climbs (fun id inside => ?_) (fun _ => id) chained (outward_keeps List.mem_cons_self)
    cases located : program.element? id with
    | none => rfl
    | some call =>
      simp only [Option.all_some, Bool.not_eq_eq_eq_not, Bool.not_true]
      exact Bool.eq_false_iff.mpr fun caught => along id inside call located
        (caughtWithin_sound faithful errors.catches caught)
  intro passes admits rest
  induction rest with
  | nil => exact fun _ _ inside => inside
  | cons id rest ih =>
    exact fun within along inside => ih (fun other held => within other (List.mem_cons_of_mem _ held)) along.2
      (outward_settled List.countP_le_length inside (admits id (within id List.mem_cons_self)) along.1)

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
  withdrawals.any (mayRemove reading program · id)

/-- Removing an element one of `withdrawals` may remove reads the condition of every Conditional it carries. -/
theorem endedBy_holds {reading : Reading} {program : Program} (canonical : Canonical program) (faithful : Faithful reading program)
    (begins : BeginsHandlers reading program) {withdrawals : List Kernel.Admission.Flow.Withdrawal}
    {withdrawal : Kernel.Admission.Flow.Withdrawal} (inside : withdrawal ∈ withdrawals) {id : ElementId} {element : Element}
    (removes : Laws.Flow.MayRemove program (regionOf withdrawal) id) (located : program.element? id = some element)
    {subscription : Subscription} (carries : Laws.Flow.Carries element subscription) {trigger : ConditionTrigger}
    (conditioned : subscription.trigger.condition? = some trigger) :
    NamesWithin (conditionNames program.options.conditionalRetrigger false trigger) (endedBy reading program withdrawals) := by
  have may : mayEnd reading program withdrawals element.header.id = true :=
    List.any_eq_true.mpr ⟨withdrawal, inside, by
      rw [element?_header located]; exact mayRemove_of canonical faithful begins removes⟩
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
parent chains' ends and Scopes' own headers. -/
structure Grounded (reading : Reading) (program : Program) : Prop where
  canonical : Canonical program
  faithful : Faithful reading program
  errors : Exact reading program
  headed : ScopesHeaded program
  ended : ChainsEnd program

/-- `unit` is what an admission walk from `begun` follows: within `walk`, releasing no more than it, from starts among
`begun`. -/
structure Follows (program : Program) (unit : Laws.Flow.WorkUnit) (walk : Kernel.Admission.Flow.Walk)
    (begun : List Kernel.Admission.Flow.Visit) : Prop where
  within : WalkWithin unit.walk walk
  waits : ∀ element ∈ program.elements, unit.mayWait element → walk.mayWait element = true
  started : ∀ visit, unit.start visit → Seated program visit ∧ ofLaw visit ∈ begun
  owned : ∀ visit ∈ begun, Owned program visit

/-- Every region a visit removes, a closure that counts the visit and adds what its run lets escape lists. -/
theorem withdraws_removed {reading : Reading} {program : Program} (ground : Grounded reading program)
    {walk : Kernel.Admission.Flow.Walk} {visit : Laws.Flow.Visit} {chain : List ElementId} (seated : Seated program visit)
    {entries : List Kernel.Admission.Flow.Entry} (chained : Chained entries chain) {taken : List Taken}
    (took : (ofLaw visit, chain.head?) ∈ taken) {region : Laws.Flow.Region}
    (removed : Laws.Flow.VisitWithdraws program (lawWalk walk) chain visit region) :
    ∃ withdrawal, (withdrawal ∈ removedBy reading program (ofLaw visit) ∨ withdrawal ∈ escaped reading program entries
      (taken.filterMap fun taken => (Kernel.Admission.Flow.ranElement reading walk taken.1).map (·, taken.2))) ∧
        regionOf withdrawal = region := by
  have unhandled : ∀ {element : Element}, element ∈ program.elements →
      Kernel.Admission.Flow.ranElement reading walk (ofLaw visit) = some element →
        Laws.Flow.UnhandledAlong program chain element region →
          ∃ withdrawal, (withdrawal ∈ removedBy reading program (ofLaw visit) ∨ withdrawal ∈ escaped reading program entries
            (taken.filterMap fun taken => (Kernel.Admission.Flow.ranElement reading walk taken.1).map (·, taken.2))) ∧
              regionOf withdrawal = region := by
    intro element seated runs unhandled
    have inside : (element, chain.head?) ∈ taken.filterMap fun taken =>
        (Kernel.Admission.Flow.ranElement reading walk taken.1).map (·, taken.2) :=
      List.mem_filterMap.mpr ⟨_, took, by simp only [runs, Option.map_some]⟩
    obtain ⟨withdrawal, inside, same⟩ := escaped_of ground.faithful ground.canonical ground.headed ground.ended
      ground.errors seated chained inside unhandled
    exact ⟨withdrawal, .inr inside, same⟩
  cases visit with
  | fires boundary =>
    obtain ⟨interrupting, host, record, ⟨located, rfl⟩⟩ := removed
    refine ⟨{ source := host.header.id, root := some host.header.id, inclusive := true }, .inl ?_, rfl⟩
    simp only [ofLaw, removedBy, Kernel.Admission.Flow.interruption, interrupting, ite_true, located, Option.map_some,
      Option.toList_some, List.mem_singleton]
  | passes _ => cases removed
  | released _ => cases removed
  | completes element =>
    rcases removed with escapes | ⟨single, rfl, loop, ⟨loops, conditioned, waits⟩⟩
    · exact unhandled seated rfl escapes
    · refine ⟨{ source := element.header.id, root := some element.header.id, inclusive := true }, .inl ?_, rfl⟩
      have quiet : reading.nextInstance element = false :=
        Bool.eq_false_iff.mpr fun next => single (ground.errors.next element next)
      have loops : (element.envelope?).bind (·.multiInstance) = some loop := loops
      simp only [ofLaw, removedBy, Kernel.Admission.Flow.earlyEnd, quiet, loops, Option.any_some, conditioned, waits, Bool.not_false,
        Bool.and_self, ite_true, List.mem_singleton]
  | enters element =>
    rcases removed with ⟨either, rfl⟩ | ⟨going, escapes⟩
    · refine ⟨{ source := element.header.id, root := element.header.parent, inclusive := false }, .inl ?_, rfl⟩
      have holds : (reading.interrupts element || Kernel.Admission.Flow.terminates element) = true := by
        rcases either with interrupting | ⟨thrown, ⟨header, payload, has, throws⟩, terminates⟩
        · exact Bool.or_eq_true_iff.mpr (.inl (ground.faithful.interrupts element interrupting))
        · simp only [Kernel.Admission.Flow.terminates, has, Option.bind_some, throws, Option.any_some, terminates, Bool.or_true]
      simp only [ofLaw, removedBy, Kernel.Admission.Flow.removal, holds, ite_true, List.mem_singleton]
    · refine unhandled seated ?_ escapes
      simp only [ofLaw, Kernel.Admission.Flow.ranElement, stopsAt_eq, stop_false ground.faithful going, Bool.false_eq_true, ite_false]

theorem running_footprint {reading : Reading} {program : Program} (faithful : Faithful reading program) {element : Element} :
    (running reading program element).footprint = Laws.Flow.runFootprint program element := by
  simp only [Kernel.Admission.Flow.running, faithful.writes, Laws.Flow.runFootprint]

/-- What a visit's run reads and writes, the admission walk counts (`ranNames`): an element the law's walk stops at and
admission's runs through reads at least what it reads as it begins. -/
theorem run_counted {reading : Reading} {program : Program} (faithful : Faithful reading program)
    {walk : Kernel.Admission.Flow.Walk} {visit : Laws.Flow.Visit} {found : Footprint}
    (run : Laws.Flow.VisitRun program (lawWalk walk) visit found) :
    NamesWithin found.reads (ranNames reading program walk (ofLaw visit)).reads ∧
      NamesWithin found.writes (ranNames reading program walk (ofLaw visit)).writes := by
  have runs : ∀ element, (running reading program element).footprint = Laws.Flow.runFootprint program element :=
    fun _ => running_footprint faithful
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
    · have goes : stopsAt reading walk element = false := stopsAt_eq ▸ stop_false faithful going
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
  have listed := escapingCodes_of ground.faithful ground.canonical ground.headed ground.ended ground.errors seated raises
    escapes
  have some_ : (escapingCodes reading program (escaping reading program) element).isEmpty = false :=
    Bool.eq_false_iff.mpr fun none => by rw [List.isEmpty_iff.mp none] at listed; cases listed
  refine ⟨{ source := element.header.id, root := none, inclusive := false, everything := true }, ?_, rfl⟩
  simp only [Kernel.Admission.Flow.contribution, Kernel.Admission.Flow.unhandled, fails, some_, Bool.not_false,
    BEq.rfl, Bool.and_self, ite_true, List.mem_singleton]

theorem contribution_run {reading : Reading} {program : Program} (faithful : Faithful reading program) (element : Element) :
    (contribution reading program element).footprint = Laws.Flow.runFootprint program element := by
  simp only [Kernel.Admission.Flow.contribution, Kernel.Admission.Flow.running, faithful.writes, Laws.Flow.runFootprint]

/-- What the level of an origin of `element`'s raise catches and the Calls the raise passes there, `catchers` lists. -/
theorem catchers_around {reading : Reading} {program : Program} {element : Element} {origins : List Element} (made : originsOf program element = some origins)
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
    visit ∈ Kernel.Admission.Flow.catchers reading program element := by
  simp only [Kernel.Admission.Flow.originsOf] at made
  split at made
  · cases made
    unfold Kernel.Admission.Flow.catchers
    refine List.mem_flatMap.mpr ⟨origin, held, ?_⟩
    rcases listed with ⟨chain, chained, own⟩ | ⟨call, calls, rfl⟩
    · refine List.mem_append_left _ ?_
      unfold Kernel.Admission.Flow.levelCatchers
      have last : (((if origin.envelope?.isSome then [origin] else []) ++ chain).getLast?).getD origin =
          (chain.getLast?).getD origin := by
        split
        · rw [List.getLast?_append]; cases chain.getLast? <;> rfl
        · rfl
      rw [← (chainOf_eq chained).1]
      simp only [last]
      exact own
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨call, calls, rfl⟩)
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

/-- What the law says a completion makes beside its own way, `beyond` lists, where `catchers` and `Reading.begins` list all
the law has (`catchers_of`, `begins_handlers`). -/
theorem beyond_lists {reading : Reading} {program : Program} (ground : Grounded reading program) {element : Element}
    (seated : element ∈ program.elements) {visit : Laws.Flow.Visit}
    (caught : Laws.Flow.Catcher program element visit →
      ofLaw visit ∈ Kernel.Admission.Flow.catchers reading program element)
    (begins : BeginsHandlers reading program) (beyond : Laws.Flow.Beyond program element visit) :
    ofLaw visit ∈ Kernel.Admission.Flow.beyond reading program element true := by
  unfold Kernel.Admission.Flow.beyond
  rcases beyond with ⟨raises, catcher⟩ | besides
  · refine List.mem_append_left _ ?_
    rw [ite_eq_left (ground.faithful.raises _ raises)]
    exact caught catcher
  refine List.mem_append_right _ ?_
  unfold Kernel.Admission.Flow.beyond.besides
  cases besides with
  | compensated compensates holds =>
    refine List.mem_append_left _ (List.mem_append_left _ ?_)
    rw [ite_eq_left (ground.faithful.compensates _ compensates)]
    obtain ⟨_, listed, lists⟩ := begins _ seated compensates
    exact List.mem_map.mpr ⟨_, handlersOf_mem ground.canonical listed (handlersOf_seated holds) (lists _ holds), rfl⟩
  | fellow isHandler member compensates ownHolds same holds =>
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    simp only [handler_of ground.faithful isHandler, Bool.and_self, ite_true]
    obtain ⟨_, listed, lists⟩ := begins _ member compensates
    exact (fellows_mem (tabled_mem listed) (same ▸ lists _ ownHolds)).1 _ (handlersOf_seated holds)
      (handler_of ground.faithful holds.1) (lists _ holds)
  | trigger isHandler member compensates ownHolds same =>
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    simp only [handler_of ground.faithful isHandler, Bool.and_self, ite_true]
    obtain ⟨_, listed, lists⟩ := begins _ member compensates
    exact (fellows_mem (tabled_mem listed) (same ▸ lists _ ownHolds)).2 _ member (ground.faithful.compensates _ compensates) rfl
  | signalled caught => exact List.mem_append_right _ (signalsCaught_mem caught)

end Kernel.Laws.Admission.Flow
