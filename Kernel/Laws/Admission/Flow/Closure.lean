module

public import Kernel.Admission.Flow.Closure
public import Kernel.Laws.Flow.Walk
public import Kernel.Laws.IL
import all Kernel.Admission.Flow.Closure

/-! # Laws of the closure walk's searches: what `Kernel.Admission.Flow.Closure`'s readings mean

KD4: the walk checker (`Kernel.Laws.Admission.Flow`) reads the closure walk's helpers without opening their bodies; this
module, which alone sees them (guard 5), states what each means. The parent chain (`chainOf`, `ancestor_chain`), the
origin set of a raise or removal (`originsOf_sound`) and a region's removal (`removesChecked_sound`, the Call-recursion
account of `Removes.called`) are each a closed set the law's derivations land in; the readings of the IL a walk step
makes (`continuing_eq`, `onwardVisits_eq`, `entering_eq`) are stated as equations, since they read `Admission.Flow`'s
flow targets and Gateway routing, whose bodies only `Kernel.Laws.Admission.Flow` sees. The fuel searches the order
checks read bare, `ancestors`, `declaredIn` and `reaches`, never run out on an admitted program (`ancestors_admitted`,
`declaredIn_admitted`, `reaches_settled`).

The statements assume admission's well-formed IL, as `Laws.Flow.Walk` does: every program element and boundary is the
one its identifier looks up (`Canonical`, unique identifiers, `il.reference`). What the walk reads of other owners'
guarded types enters as `Faithful`, one field per reading the law states as a constructor hypothesis; that the
registry's reading satisfies it is each owner's bridge.
-/

public section

namespace Kernel.Laws.Admission.Flow

open Kernel Kernel.Laws.IL
open Kernel.Admission.Flow (chainOf holdsId callersOf callerClosure originsOf ancestors declaredIn handler callers
  catching signalled conditional conditionalCatches startingSubProcesses onwardVisits entering calledEntry calledLevel
  runsThrough contribution
  visitKey continuing leavingOn around firedAlong flowTargets routing regionHolds removesChecked mayRemove Reading)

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

/-- Admission's well-formed IL: every element and boundary of the program is the one its identifier looks up. -/
structure Canonical (program : Program) : Prop where
  element : ∀ element ∈ program.elements, program.element? element.header.id = some element
  boundary : ∀ host ∈ program.elements, ∀ envelope, host.envelope? = some envelope → ∀ boundary ∈ envelope.boundaries,
    ∃ found, program.boundary? boundary.id = some (found, boundary)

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

/-- A region that removes an element by the law is one admission may remove (`mayRemove`), so an interference check
reading it refuses at least what the law's `Interferes` names. -/
theorem mayRemove_of_removes {program : Program} (canonical : Canonical program)
    {withdrawal : Kernel.Admission.Flow.Withdrawal} {id : ElementId}
    (removes : Laws.Flow.Removes program (regionOf withdrawal) id) : mayRemove program withdrawal id = true := by
  unfold Kernel.Admission.Flow.mayRemove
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

theorem flatMap_congr {α β : Type} {first second : α → List β} :
    ∀ {list : List α}, (∀ item ∈ list, first item = second item) → list.flatMap first = list.flatMap second
  | [], _ => rfl
  | head :: tail, same => by
    simp only [List.flatMap_cons, same head List.mem_cons_self,
      flatMap_congr fun item inside => same item (List.mem_cons_of_mem _ inside)]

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

/-- Every flow's target is one of the program's elements, as `il.reference` admits. -/
@[expose] def TargetsResolve (program : Program) : Prop := ∀ flow ∈ program.flows, (program.element? flow.target).isSome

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

end Kernel.Laws.Admission.Flow
