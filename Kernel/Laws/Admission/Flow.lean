module

public import Kernel.Admission.Flow.Check
public import Kernel.Laws.Admission.Flow.Closure
public import Kernel.Laws.Admission.Flow.Seated
import all Kernel.Admission.Flow
import all Kernel.Admission.Flow.Check

/-! # Laws of flow admission: the walk checker is sound for the declarative walk

KD4: admission's closure walk is an untrusted search, and `Kernel.Admission.Flow.walkChecked` accepts its answer only
when it is closed under the walk's rules. `walkChecked_sound` proves that an accepted answer holds every visit
`Kernel.Laws.Flow.Walked` reaches, with the called instances it lies in, by induction on `Walked`, with no fuel or
termination argument: a search cut short by its fuel fails the check. `checkedWalk_exposed_sound` reads `exposed` off
that answer. A raise inside a called instance is read along the Calls that started it (`catchersAlong_sound`). The
recursive rules are read from lists checked closed under one step: a parent chain (`ancestor_chain`), a declared set
(`declaredChecked_sound`) and the Calls a raise passes outward (`catchersChecked_sound`, the Call-recursion account of
`Catcher.outward`). The same closed sets settle a region's removal (`removesChecked_sound`,
the account of `Removes.called`). The order checks read the fuel searches `ancestors`, `declaredIn` and `reaches` bare;
on an admitted program their fuel never cuts them short (`ancestors_admitted`, `declaredIn_admitted`, `reaches_settled`).

What the closure walk's helpers mean is `Kernel.Laws.Admission.Flow.Closure`'s, which alone sees their bodies; this module
sees `Admission.Flow`'s and the checker's (`Flow.Check`), and reads the helpers through its lemmas. The statements assume
admission's well-formed IL (`Canonical`) and what the registry reads of other owners' guarded types (`Faithful`), both
stated there.
-/

public section

namespace Kernel.Laws.Admission.Flow

open Kernel Kernel.Laws.IL
open Kernel.Admission.Flow (canonicalVisit chainOf holdsId declaredChecked handlerLevel handlersChecked callersOf callerClosure
  originsOf localCatchers catchersChecked besidesChecked walkNext writesIn walkChecked checkedWalk ancestors declaredIn
  handler callers catching signalled conditional conditionalCatches startingSubProcesses onwardVisits entering
  runsThrough contribution visitKey flowTargets routing continuing regionHolds removesChecked mayRemove Reading)

/-- A member of the search's answer with a seated visit's identifier looks up that visit. -/
theorem canonicalVisit_of_key {program : Program} (canonical : Canonical program) {visit : Laws.Flow.Visit}
    (seated : Seated program visit) {member : Kernel.Admission.Flow.Visit}
    (same : visitKey member = visitKey (ofLaw visit)) : canonicalVisit program member = some (ofLaw visit) := by
  cases visit with
  | enters element =>
    cases member <;> simp only [visitKey_enters, visitKey_completes, visitKey_fires, visitKey_passes, visitKey_released, ofLaw,
      Prod.mk.injEq] at same <;> try omega
    simp only [Kernel.Admission.Flow.canonicalVisit, same.2, canonical.element element seated, Option.map_some, ofLaw]
  | completes element =>
    cases member <;> simp only [visitKey_enters, visitKey_completes, visitKey_fires, visitKey_passes, visitKey_released, ofLaw,
      Prod.mk.injEq] at same <;> try omega
    simp only [Kernel.Admission.Flow.canonicalVisit, same.2, canonical.element element seated, Option.map_some, ofLaw]
  | passes element =>
    cases member <;> simp only [visitKey_enters, visitKey_completes, visitKey_fires, visitKey_passes, visitKey_released, ofLaw,
      Prod.mk.injEq] at same <;> try omega
    simp only [Kernel.Admission.Flow.canonicalVisit, same.2, canonical.element element seated, Option.map_some, ofLaw]
  | released element =>
    cases member <;> simp only [visitKey_enters, visitKey_completes, visitKey_fires, visitKey_passes, visitKey_released, ofLaw,
      Prod.mk.injEq] at same <;> try omega
    simp only [Kernel.Admission.Flow.canonicalVisit, same.2, canonical.element element seated, Option.map_some, ofLaw]
  | fires boundary =>
    obtain ⟨host, inHost, envelope, ⟨has, inside⟩⟩ := seated
    obtain ⟨found, located⟩ := canonical.boundary host inHost envelope has boundary inside
    cases member <;> simp only [visitKey_enters, visitKey_completes, visitKey_fires, visitKey_passes, visitKey_released, ofLaw,
      Prod.mk.injEq] at same <;> try omega
    simp only [Kernel.Admission.Flow.canonicalVisit, same.2, located, Option.map_some, ofLaw]

theorem targets_mem {program : Program} {flows : List FlowId} {flow : FlowId} {target : Element} (member : flow ∈ flows)
    (targets : Laws.Flow.Targets program flow target) : target ∈ flowTargets program flows := by
  obtain ⟨id, leads, found⟩ := targets
  unfold Kernel.Admission.Flow.flowTargets
  exact List.mem_filterMap.mpr ⟨flow, member, by simp only [leads, Option.bind_some, found]⟩

theorem continuing_mem {program : Program} {element target : Element}
    (continues : Laws.Flow.Continuing program element target) : target ∈ continuing program element := by
  obtain ⟨flow, onward, targets⟩ := continues
  rw [continuing_eq]
  exact targets_mem (mem_onward_iff.mpr onward) targets

theorem continuing_nil {program : Program} {element : Element}
    (nowhere : ∀ target, ¬ Laws.Flow.Continuing program element target) : continuing program element = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun target member => nowhere target ?_
  rw [continuing_eq] at member
  unfold Kernel.Admission.Flow.flowTargets at member
  obtain ⟨flow, onward, found⟩ := List.mem_filterMap.mp member
  obtain ⟨id, leads, located⟩ := Option.bind_eq_some_iff.mp found
  exact ⟨flow, mem_onward_iff.mp onward, id, leads, located⟩

/-! ## Declared sets and handlers -/

theorem declaredChecked_sound {program : Program} (canonical : Canonical program) {level : List Element}
    (atLevel : ∀ element ∈ level, element ∈ program.elements) {declared : List Element}
    (checked : declaredChecked program level = some declared) {element : Element}
    (holds : Laws.Flow.DeclaredIn program level element) : element ∈ declared := by
  simp only [Kernel.Admission.Flow.declaredChecked] at checked
  split at checked
  · rename_i closed
    simp only [Option.some.injEq] at checked
    subst checked
    simp only [Bool.and_eq_true, List.all_eq_true] at closed
    obtain ⟨levelHeld, scopesClosed⟩ := closed
    have inside := declaredIn_mem (fuel := program.elements.length) atLevel
    induction holds with
    | here member => exact holdsId_mem canonical inside (atLevel _ member) (levelHeld _ member)
    | @inside scope element header payload _ has child held =>
      have closedScope := scopesClosed scope held
      rw [has] at closedScope
      simp only [Option.all_some, List.all_eq_true] at closedScope
      exact holdsId_mem canonical inside (mem_children child) (closedScope element child)
  · cases checked

theorem handlerLevel_mem {program : Program} {thrower : Element} {chain : List Element} :
    ∀ element ∈ handlerLevel program thrower chain, element ∈ program.elements := by
  intro element member
  unfold Kernel.Admission.Flow.handlerLevel at member
  split at member
  · exact mem_children member
  · exact mem_siblings member

/-- The level a closed chain gives is the law's `HandlerLevel`, and its Scope the one `handlersChecked` hands records up to:
the nearest enclosing Scope that is no Event Sub-Process is the first such of the chain. -/
theorem handlerLevel_eq {program : Program} (canonical : Canonical program) {thrower : Element}
    (seated : thrower ∈ program.elements) {chain : List Element} (checked : chainOf program thrower = some chain)
    {level : Option ElementId} {held : List Element} (holds : Laws.Flow.HandlerLevel program thrower level held) :
    held = handlerLevel program thrower chain ∧
      level = (chain.find? fun scope => !((scope.scope?).bind fun (_, payload) => payload.kind.start?).isSome).map (·.header.id) := by
  unfold Kernel.Admission.Flow.handlerLevel
  rcases holds with ⟨scope, encloses, ordinary, ⟨nearest, at_, made⟩⟩ | ⟨every, at_, top, ⟨isTop, made⟩⟩
  · have inside := ancestor_chain canonical seated checked encloses
    split
    · rename_i first found
      obtain ⟨firstOrdinary, before, after, ⟨split, earlier⟩⟩ := List.find?_eq_some_iff_append.mp found
      have firstNot : ¬ Laws.Flow.EventSubProcess first := fun sub => by
        rw [eventSubProcess_iff.mp sub] at firstOrdinary
        cases firstOrdinary
      suffices same : scope = first by rw [made, at_, found, same]; exact ⟨rfl, rfl⟩
      rw [split] at inside
      rcases List.mem_append.mp inside with early | late
      · have := earlier scope early
        rw [Bool.not_not] at this
        exact absurd (eventSubProcess_iff.mpr this) ordinary
      · rcases List.mem_cons.mp late with same | deeper
        · exact same
        · exfalso
          have chainFirst : first ∈ chain := split ▸ List.mem_append_right _ List.mem_cons_self
          obtain ⟨smaller, rest⟩ := ancestors_suffix ((chainOf_eq checked).1.symm.trans split)
          have located := ancestors_found ((chainOf_eq checked).1 ▸ chainFirst)
          cases named : first.header.parent with
          | none => rw [rest, named, ancestors_none] at deeper; cases deeper
          | some parent =>
            rw [rest, named] at deeper
            exact firstNot (nearest first (chain_ancestor canonical seated checked chainFirst)
              (ancestors_within located named deeper))
    · rename_i missing
      have := List.find?_eq_none.mp missing scope inside
      exact absurd (eventSubProcess_iff.mpr (by simpa only [Bool.not_eq_true', Bool.not_eq_false] using this)) ordinary
  · split
    · rename_i first found
      obtain ⟨firstOrdinary, before, _, ⟨split, _⟩⟩ := List.find?_eq_some_iff_append.mp found
      have chainFirst : first ∈ chain := split ▸ List.mem_append_right _ List.mem_cons_self
      have sub := eventSubProcess_iff.mp (every first (chain_ancestor canonical seated checked chainFirst))
      rw [sub] at firstOrdinary
      cases firstOrdinary
    · rename_i missing
      rw [made, at_, missing, top_last canonical seated checked isTop]
      exact ⟨rfl, rfl⟩

theorem handlersChecked_sound {reading : Reading} {program : Program} (canonical : Canonical program)
    (faithful : Faithful reading program) {thrower : Element} (seated : thrower ∈ program.elements)
    {handlers : List Element} (checked : handlersChecked reading program thrower = some handlers) {found : Element}
    (holds : Laws.Flow.HandlersOf program thrower found) : found ∈ handlers := by
  obtain ⟨isHandler, level, held, ⟨atLevel, declared, id, ⟨subject, names, located, handed⟩⟩⟩ := holds
  obtain ⟨chain, chained, rest⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨all, closed, made⟩ := Option.map_eq_some_iff.mp rest
  subst made
  obtain ⟨rfl, rfl⟩ := handlerLevel_eq canonical seated chained atLevel
  exact List.mem_filter.mpr ⟨declaredChecked_sound canonical handlerLevel_mem closed declared,
    by simp only [handler_of faithful isHandler, handedTo_of names located handed, Bool.and_self]⟩

/-- Where the checker settles the handlers a throw may begin, the walk's bare search found the same. -/
theorem handlersOf_sound {reading : Reading} {program : Program} (canonical : Canonical program)
    (faithful : Faithful reading program) {thrower : Element} (seated : thrower ∈ program.elements)
    {handlers : List Element} (checked : handlersChecked reading program thrower = some handlers) {found : Element}
    (holds : Laws.Flow.HandlersOf program thrower found) : found ∈ Kernel.Admission.Flow.handlersOf reading program thrower := by
  have inside := handlersChecked_sound canonical faithful seated checked holds
  obtain ⟨chain, chained, rest⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨all, closed, made⟩ := Option.map_eq_some_iff.mp rest
  subst made
  rw [(chainOf_eq chained).1] at closed inside
  simp only [Kernel.Admission.Flow.declaredChecked] at closed
  split at closed
  · cases closed
    rw [handlersOf_eq]
    exact inside
  · cases closed

theorem localCatchers_sound {reading : Reading} {program : Program} (canonical : Canonical program)
    (faithful : Faithful reading program) {element : Element} (seated : element ∈ program.elements)
    {found : List Kernel.Admission.Flow.Visit} (checked : localCatchers reading program element = some found)
    {visit : Laws.Flow.Visit} (catcher : Laws.Flow.LocalCatcher program element visit) : ofLaw visit ∈ found := by
  unfold Kernel.Admission.Flow.localCatchers at checked
  obtain ⟨chain, chained, made⟩ := Option.map_eq_some_iff.mp checked
  subst made
  have onChain : ∀ {host}, Laws.Flow.OnChain program element host →
      host ∈ (if element.envelope?.isSome then [element] else []) ++ chain := by
    rintro host (⟨same, has⟩ | encloses)
    · subst same
      simp only [has, ite_true, List.cons_append, List.nil_append, List.mem_cons_self]
    · exact List.mem_append_right _ (ancestor_chain canonical seated chained encloses)
  dsimp only
  cases catcher with
  | boundary chainHost has inside catches =>
    refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, onChain chainHost, ?_⟩)
    simp only [has, Option.map_some, Option.getD_some, ofLaw]
    exact List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨_, List.mem_filter.mpr ⟨inside, faithful.catchesRaise _ catches⟩, List.mem_cons_self⟩)
  | host chainHost has inside catches =>
    refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, onChain chainHost, ?_⟩)
    simp only [has, Option.map_some, Option.getD_some, ofLaw]
    exact List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨_, List.mem_filter.mpr ⟨inside, faithful.catchesRaise _ catches⟩, List.mem_cons_of_mem _ List.mem_cons_self⟩)
  | inner chainHost has child starting catches =>
    refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, onChain chainHost, ?_⟩)
    simp only [has, Option.map_some, Option.getD_some, ofLaw]
    exact List.mem_append_right _
      (List.mem_map.mpr ⟨_, startingSubProcesses_mem child starting (faithful.catchesRaise _ catches), rfl⟩)
  | level isTop sibling starting catches =>
    refine List.mem_append_right _ ?_
    rw [top_last canonical seated chained isTop]
    exact List.mem_map.mpr ⟨_, startingSubProcesses_mem sibling starting (faithful.catchesRaise _ catches), rfl⟩

/-- A raise's catchers are in the checked list: its own level's, and through every Call of the called process an origin
belongs to, which a closed origin set holds, that Call's (`Catcher.outward`). -/
theorem catchersChecked_sound {reading : Reading} {program : Program} (canonical : Canonical program)
    (faithful : Faithful reading program) {element : Element} (seated : element ∈ program.elements)
    {found : List Kernel.Admission.Flow.Visit} (checked : catchersChecked reading program element = some found)
    {visit : Laws.Flow.Visit} (catcher : Laws.Flow.Catcher program element visit) : ofLaw visit ∈ found := by
  unfold Kernel.Admission.Flow.catchersChecked at checked
  obtain ⟨origins, made, rest⟩ := Option.bind_eq_some_iff.mp checked
  split at rest
  · rename_i every
    simp only [Option.some.injEq] at rest
    subst rest
    obtain ⟨start, inside, closed⟩ := originsOf_sound seated made
    have key : ∀ {origin : Element} {visit : Laws.Flow.Visit}, Laws.Flow.Catcher program origin visit → origin ∈ origins →
        ∃ source ∈ origins, ofLaw visit ∈ (localCatchers reading program source).getD [] ++
          (callersOf program source).map Kernel.Admission.Flow.Visit.passes := by
      intro origin visit catcher
      induction catcher with
      | @here origin visit holds =>
        intro held
        refine ⟨_, held, List.mem_append_left _ ?_⟩
        obtain ⟨catchers, located⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp every _ held)
        rw [located, Option.getD_some]
        exact localCatchers_sound canonical faithful (inside _ held) located holds
      | @caller origin call process located member calls =>
        intro held
        refine ⟨_, held, List.mem_append_right _ (List.mem_map.mpr ⟨call, ?_, rfl⟩)⟩
        rw [callersOf_of located]
        exact calls_callers member calls
      | @outward origin call process visit located member calls _ outer =>
        intro held
        refine outer (holdsId_mem canonical inside member (closed origin held call ?_))
        rw [callersOf_of located]
        exact calls_callers member calls
    obtain ⟨source, held, listed⟩ := key catcher start
    exact List.mem_flatMap.mpr ⟨source, held, listed⟩
  · cases rest

/-! ## One step of the walk -/

theorem besides_sound {reading : Reading} {program : Program} (canonical : Canonical program)
    (faithful : Faithful reading program) {element : Element} (seated : element ∈ program.elements)
    {found : List Kernel.Admission.Flow.Visit} (checked : besidesChecked reading program element = some found)
    {visit : Laws.Flow.Visit} (besides : Laws.Flow.Besides program element visit) : ofLaw visit ∈ found := by
  simp only [Kernel.Admission.Flow.besidesChecked] at checked
  obtain ⟨compensated, compensatedMade, rest⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨continued, continuedMade, made⟩ := Option.map_eq_some_iff.mp rest
  subst made
  cases besides with
  | compensated compensates holds =>
    refine List.mem_append_left _ (List.mem_append_left _ ?_)
    split at compensatedMade
    · obtain ⟨handlers, located, made⟩ := Option.map_eq_some_iff.mp compensatedMade
      subst made
      exact List.mem_map.mpr ⟨_, handlersChecked_sound canonical faithful seated located holds, rfl⟩
    · rename_i quiet
      exact absurd (faithful.compensates _ compensates) quiet
  | @fellow thrower own begun isHandler member compensates ownHolds same holds =>
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    simp only [handler_of faithful isHandler, ite_true] at continuedMade
    split at continuedMade
    · rename_i allChecked
      simp only [Option.some.injEq] at continuedMade
      subst continuedMade
      have chosen : thrower ∈ program.elements.filter reading.compensates :=
        List.mem_filter.mpr ⟨member, faithful.compensates _ compensates⟩
      obtain ⟨handlers, located⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp allChecked _ chosen)
      have holdsOwn : holdsId handlers element = true := by
        have ownIn := holdsId_of_mem (handlersChecked_sound canonical faithful member located ownHolds)
        rwa [holdsId_congr same] at ownIn
      refine List.mem_flatMap.mpr ⟨_, chosen, ?_⟩
      simp only [located, Option.getD_some, holdsOwn, ite_true]
      exact List.mem_append_left _
        (List.mem_map.mpr ⟨_, handlersChecked_sound canonical faithful member located holds, rfl⟩)
    · cases continuedMade
  | @trigger thrower own isHandler member compensates ownHolds same =>
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    simp only [handler_of faithful isHandler, ite_true] at continuedMade
    split at continuedMade
    · rename_i allChecked
      simp only [Option.some.injEq] at continuedMade
      subst continuedMade
      have chosen : thrower ∈ program.elements.filter reading.compensates :=
        List.mem_filter.mpr ⟨member, faithful.compensates _ compensates⟩
      obtain ⟨handlers, located⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp allChecked _ chosen)
      have holdsOwn : holdsId handlers element = true := by
        have ownIn := holdsId_of_mem (handlersChecked_sound canonical faithful member located ownHolds)
        rwa [holdsId_congr same] at ownIn
      refine List.mem_flatMap.mpr ⟨_, chosen, ?_⟩
      simp only [located, Option.getD_some, holdsOwn, ite_true]
      exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
    · cases continuedMade
  | signalled caught => exact List.mem_append_right _ (signalsCaught_mem caught)

/-- A raise's catchers along the called instances `chain` names are in the checked list, each with its chain: its own
level's, the innermost instance's Call, passed, and that Call's along the rest (`CatcherAlong`). -/
theorem catchersAlong_sound {reading : Reading} {program : Program} (canonical : Canonical program)
    (faithful : Faithful reading program) {chain tag : List ElementId} {element : Element} {visit : Laws.Flow.Visit}
    (catcher : Laws.Flow.CatcherAlong program chain element visit tag) :
    element ∈ program.elements → ∀ {found : List Kernel.Admission.Flow.Taken},
      Kernel.Admission.Flow.catchersAlongChecked reading program element chain = some found → (ofLaw visit, tag) ∈ found := by
  induction catcher with
  | blind catcher =>
    intro seated found checked
    simp only [Kernel.Admission.Flow.catchersAlongChecked] at checked
    obtain ⟨catchers, located, made⟩ := Option.map_eq_some_iff.mp checked
    subst made
    exact List.mem_map.mpr ⟨_, catchersChecked_sound canonical faithful seated located catcher, rfl⟩
  | @here id rest element visit holds =>
    intro seated found checked
    simp only [Kernel.Admission.Flow.catchersAlongChecked] at checked
    obtain ⟨own, located, tail⟩ := Option.bind_eq_some_iff.mp checked
    have inner : (ofLaw visit, id :: rest) ∈ own.map (·, id :: rest) :=
      List.mem_map.mpr ⟨_, localCatchers_sound canonical faithful seated located holds, rfl⟩
    split at tail
    · obtain ⟨outer, _, made⟩ := Option.map_eq_some_iff.mp tail
      subst made
      exact List.mem_append_left _ inner
    · simp only [Option.some.injEq] at tail
      subst tail
      exact inner
  | @passes id rest element call located =>
    intro seated found checked
    simp only [Kernel.Admission.Flow.catchersAlongChecked, located] at checked
    obtain ⟨own, _, tail⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨outer, _, made⟩ := Option.map_eq_some_iff.mp tail
    subst made
    exact List.mem_append_right _ List.mem_cons_self
  | @outward id rest chain element call visit located _ outer =>
    intro seated found checked
    simp only [Kernel.Admission.Flow.catchersAlongChecked, located] at checked
    obtain ⟨own, _, tail⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨found', made', made⟩ := Option.map_eq_some_iff.mp tail
    subst made
    exact List.mem_append_right _ (List.mem_cons_of_mem _ (outer (element?_mem located) made'))

/-- What a completion makes beside its own way, along the called instances `chain` names, is in the checked list, each
visit with its chain (`BeyondAlong`). -/
theorem beyondAlong_sound {reading : Reading} {program : Program} (canonical : Canonical program)
    (faithful : Faithful reading program) {element : Element} (seated : element ∈ program.elements)
    {chain tag : List ElementId} {found : List Kernel.Admission.Flow.Taken}
    (checked : Kernel.Admission.Flow.beyondAlongChecked reading program element chain = some found)
    {visit : Laws.Flow.Visit} (beyond : Laws.Flow.BeyondAlong program chain element visit tag) :
    (ofLaw visit, tag) ∈ found := by
  simp only [Kernel.Admission.Flow.beyondAlongChecked] at checked
  obtain ⟨raised, raisedMade, rest⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨others, othersMade, made⟩ := Option.map_eq_some_iff.mp rest
  subst made
  rcases beyond with ⟨raises, catcher⟩ | ⟨rfl, besides⟩
  · refine List.mem_append_left _ ?_
    split at raisedMade
    · exact catchersAlong_sound canonical faithful catcher seated raisedMade
    · rename_i quiet
      exact absurd (faithful.raises _ raises) quiet
  · exact List.mem_append_right _
      (List.mem_map.mpr ⟨_, besides_sound canonical faithful seated othersMade besides, rfl⟩)

theorem onward_sound {reading : Reading} {program : Program} (faithful : Faithful reading program)
    {walk : Kernel.Admission.Flow.Walk} {element : Element} {visit : Laws.Flow.Visit}
    (onward : Laws.Flow.OnwardVisit program (lawWalk walk) element visit) :
    ofLaw visit ∈ onwardVisits reading program walk element :=
  onwardVisits_mem faithful continuing_mem continuing_nil onward

/-- An Event-Based Gateway waits, by `routing`. -/
theorem routing_waits {element : Element} (waits : Laws.Flow.WaitsGateway element) :
    (element.gateway?.any fun (_, payload) => (routing payload).waits) = true := by
  obtain ⟨header, payload, instantiation, ⟨gateway, kind⟩⟩ := waits
  simp only [gateway, Option.any_some, Kernel.Admission.Flow.routing, kind, Laws.IL.routes_eventBased]

/-- A Gateway `routing` reads as waiting is an Event-Based one. -/
theorem waits_of_routing {element : Element}
    (waits : (element.gateway?.any fun (_, payload) => (routing payload).waits) = true) : Laws.Flow.WaitsGateway element := by
  obtain ⟨⟨header, payload⟩, gateway, waits⟩ := (Option.any_eq_true _ _).mp waits
  unfold Kernel.Admission.Flow.routing at waits
  cases kind : payload.kind with
  | eventBased instantiation => exact ⟨header, payload, instantiation, gateway, kind⟩
  | exclusive candidates default => simp only [kind, Laws.IL.routes_exclusive, Bool.false_eq_true] at waits
  | inclusive candidates default => simp only [kind, Laws.IL.routes_inclusive, Bool.false_eq_true] at waits
  | parallel => simp only [kind, Laws.IL.routes_parallel, Bool.false_eq_true] at waits

/-- Admission's walk and the law's stop at the same elements for an input. -/
theorem awaitsStimulus_iff {element : Element} :
    Kernel.Admission.Flow.awaitsStimulus element = true ↔ Laws.Flow.AwaitsStimulus element := by
  unfold Kernel.Admission.Flow.awaitsStimulus Laws.Flow.AwaitsStimulus
  rw [Bool.or_eq_true, waitsForInput_iff, or_assoc]
  exact or_congr_right (or_congr_right ⟨waits_of_routing, routing_waits⟩)

theorem routing_parallel {payload : GatewayPayload} (parallel : payload.kind = .parallel) :
    (routing payload).concurrent = true ∧ (routing payload).conditional.isNone = true := by
  simp only [Kernel.Admission.Flow.routing, parallel, Laws.IL.routes_parallel, Option.isNone_none, and_self]

theorem routing_inclusive {payload : GatewayPayload} {candidates : List FlowId} {default : Option FlowId}
    (inclusive : payload.kind = .inclusive candidates default) :
    (routing payload).concurrent = true ∧ (routing payload).conditional.isSome = true := by
  simp only [Kernel.Admission.Flow.routing, inclusive, Laws.IL.routes_inclusive, Option.isSome_some, and_self]

/-- A Gateway `routing` reads as concurrent is a Parallel or Inclusive one. -/
theorem forking_of_concurrent {payload : GatewayPayload} (concurrent : (routing payload).concurrent = true) :
    Laws.Flow.Forking payload.kind := by
  unfold Kernel.Admission.Flow.routing at concurrent
  unfold Laws.Flow.Forking
  cases kind : payload.kind <;>
    simp_all [Laws.IL.routes_exclusive, Laws.IL.routes_inclusive, Laws.IL.routes_parallel, Laws.IL.routes_eventBased]

theorem concurrent_of_forking {payload : GatewayPayload} (forking : Laws.Flow.Forking payload.kind) :
    (routing payload).concurrent = true := by
  unfold Kernel.Admission.Flow.routing
  rcases forking with parallel | ⟨candidates, default, inclusive⟩
  · simp only [parallel, Laws.IL.routes_parallel]
  · simp only [inclusive, Laws.IL.routes_inclusive]

/-- A Gateway `routing` reads as concurrent and unconditioned is a Parallel one. -/
theorem parallel_of_routing {payload : GatewayPayload} (concurrent : (routing payload).concurrent = true)
    (unconditioned : (routing payload).conditional.isNone = true) : payload.kind = .parallel := by
  unfold Kernel.Admission.Flow.routing at concurrent unconditioned
  cases kind : payload.kind <;>
    simp_all [Laws.IL.routes_exclusive, Laws.IL.routes_inclusive, Laws.IL.routes_parallel, Laws.IL.routes_eventBased]

theorem entering_sound {reading : Reading} {program : Program} (faithful : Faithful reading program)
    {element : Element} {visit : Laws.Flow.Visit} (entered : Laws.Flow.Entering program element visit) :
    ofLaw visit ∈ entering reading program element :=
  entering_mem faithful routing_waits targets_mem entered

theorem written_of {set : NameSet} (holds : set.names ≠ [] ∨ set.all = true) : (!set.names.isEmpty || set.all) = true := by
  rcases holds with named | every
  · cases names : set.names with
    | nil => exact absurd names named
    | cons _ _ => simp only [List.isEmpty_cons, Bool.not_false, Bool.true_or]
  · simp only [every, Bool.or_true]

/-- What a visit writes by the law's account, admission's writes too (`writesIn`), and nothing else. -/
theorem writes_sound {reading : Reading} {program : Program} (faithful : Faithful reading program)
    {walk : Kernel.Admission.Flow.Walk} {chain : List ElementId} {written : Laws.Flow.Visit} {found : Footprint}
    (account : Laws.Flow.VisitFootprint program (lawWalk walk) chain written found)
    (writing : found.writes.names ≠ [] ∨ found.writes.all = true) :
    writesIn reading program walk (ofLaw written) = found.writes := by
  have runs : ∀ element, found = Laws.Flow.runFootprint program element →
      (contribution reading program element).footprint.writes = found.writes := by
    intro element made
    subst made
    rw [contribution_writes, faithful.writes]
    rfl
  rcases account with run | ⟨names, _, made⟩
  · cases written with
    | fires boundary =>
      have run : found = { writes := { names := catchWrites boundary.subscription } } := run
      subst run
      simp only [ofLaw, Kernel.Admission.Flow.writesIn, faithful.boundaryWrites]
    | passes element =>
      simp only [ofLaw, Kernel.Admission.Flow.writesIn]
      exact runs element run
    | completes element =>
      simp only [ofLaw, Kernel.Admission.Flow.writesIn]
      exact runs element run
    | released _ => exact run.elim
    | enters element =>
      rcases run with ⟨_, made⟩ | ⟨going, made⟩
      · subst made
        rcases writing with named | every
        · exact (named rfl).elim
        · cases every
      · simp only [ofLaw, Kernel.Admission.Flow.writesIn, stop_false faithful going, Bool.false_eq_true, ite_false]
        exact runs element made
  · subst made
    rcases writing with named | every
    · exact (named rfl).elim
    · cases every

/-! ## Soundness -/

/-- An answer `walkChecked` accepts holds, by identifier and chain, every visit the law's walk reaches from starts among
`begun`, in whatever called instance (`Laws.Flow.Walked`): by induction, each rule's visit is among the checked
successors (`walkNext`) of a member, or a Conditional or a release an accepted writing member wakes. `waits` says that
the admission walk may release whatever the law's unit may. -/
theorem walkChecked_sound {reading : Reading} {program : Program} (canonical : Canonical program)
    (faithful : Faithful reading program) {walk : Kernel.Admission.Flow.Walk}
    {begun : List Kernel.Admission.Flow.Visit} {taken : List Kernel.Admission.Flow.Taken}
    (checked : walkChecked reading program walk begun taken = true)
    {unit : Laws.Flow.WorkUnit} (walked : unit.walk = lawWalk walk)
    (waits : ∀ element ∈ program.elements, unit.mayWait element → walk.mayWait element = true)
    (started : ∀ visit, unit.start visit → Seated program visit ∧ ∃ first ∈ begun, visitKey first = visitKey (ofLaw visit))
    {visit : Laws.Flow.Visit} {chain : List ElementId} (reached : Laws.Flow.Walked program unit visit chain) :
    ∃ member ∈ taken, visitKey member.1 = visitKey (ofLaw visit) ∧ member.2 = chain := by
  simp only [Kernel.Admission.Flow.walkChecked, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at checked
  obtain ⟨⟨⟨beginsHeld, closed⟩, releasing⟩, arming⟩ := checked
  have held : ∀ {visit : Kernel.Admission.Flow.Taken},
      taken.any (fun found => visitKey found.1 == visitKey visit.1 && found.2 == visit.2) = true →
        ∃ member ∈ taken, visitKey member.1 = visitKey visit.1 ∧ member.2 = visit.2 := fun holds => by
    obtain ⟨member, inside, same⟩ := List.any_eq_true.mp holds
    simp only [Bool.and_eq_true, beq_iff_eq] at same
    exact ⟨member, inside, same⟩
  have seatedOf : ∀ {visit : Laws.Flow.Visit} {chain : List ElementId}, Laws.Flow.Walked program unit visit chain →
      Seated program visit :=
    walked_seated fun visit begins => (started visit begins).1
  have next : ∀ {visit : Laws.Flow.Visit} {chain : List ElementId}, Seated program visit →
      (∃ member ∈ taken, visitKey member.1 = visitKey (ofLaw visit) ∧ member.2 = chain) →
        ∃ following, walkNext reading program walk chain (ofLaw visit) = some following ∧
          ∀ successor ∈ following, ∃ member ∈ taken, visitKey member.1 = visitKey successor.1 ∧
            member.2 = successor.2 := by
    intro visit chain seated ⟨member, inside, same, tagged⟩
    have closing := closed member inside
    rw [canonicalVisit_of_key canonical seated same, Option.bind_some, tagged] at closing
    obtain ⟨following, located, every⟩ := (Option.any_eq_true _ _).mp closing
    exact ⟨following, located, fun successor listed => held (List.all_eq_true.mp every successor listed)⟩
  have release : ∀ {written : Laws.Flow.Visit} {chain : List ElementId} {found : Footprint} {element : Element},
      Seated program written → (∃ member ∈ taken, visitKey member.1 = visitKey (ofLaw written) ∧ member.2 = chain) →
        Laws.Flow.VisitFootprint program unit.walk chain written found → element ∈ program.elements →
          Laws.Flow.MayHold program element → (Laws.Flow.ReleaseReads program element).meets found.writes = true →
            (walk.mayWait element || taken.any fun found => Kernel.Admission.Flow.entered found.1 == some element.header.id) =
              true → ∃ member ∈ taken, visitKey member.1 = visitKey (ofLaw (.released element)) ∧ member.2 = [] := by
    intro written chain found element seated ⟨member, inside, same, _⟩ account hosted holds reads allowed
    have every := releasing member inside
    rw [canonicalVisit_of_key canonical seated same, Option.map_some, Option.getD_some,
      writes_sound faithful (walked ▸ account) (Laws.IL.NameSet.holds_of_meets reads)] at every
    exact held (visit := (ofLaw (.released element), []))
      (every _ (releasedBy_mem (mayWait := fun element => walk.mayWait element ||
        taken.any fun found => Kernel.Admission.Flow.entered found.1 == some element.header.id) canonical hosted holds reads allowed))
  induction reached with
  | start begins =>
    obtain ⟨_, first, inside, same⟩ := started _ begins
    obtain ⟨member, listed, key, tagged⟩ := held (visit := (first, [])) (beginsHeld first inside)
    exact ⟨member, listed, key.trans same, tagged⟩
  | @completes element chain visit tag earlier step reachedEarlier =>
    have seated : element ∈ program.elements := seatedOf earlier
    obtain ⟨following, located, every⟩ := next (visit := .completes element) seated reachedEarlier
    simp only [ofLaw, Kernel.Admission.Flow.walkNext] at located
    obtain ⟨beside, besideMade, made⟩ := Option.map_eq_some_iff.mp located
    subst made
    refine every (ofLaw visit, tag) ?_
    rw [walked] at step
    rcases step with onward | beyond | ⟨ascends, nextInstance, same, rfl⟩
    · exact List.mem_append_left _ (List.mem_append_left _ (onwardAlong_mem faithful continuing_mem continuing_nil onward))
    · exact List.mem_append_left _ (List.mem_append_right _ (beyondAlong_sound canonical faithful seated besideMade beyond))
    · subst same
      have ascends : walk.ascends = true := ascends
      refine List.mem_append_right _ ?_
      simp only [ascends, faithful.nextInstance _ nextInstance, Bool.and_self, ite_true, List.mem_singleton, ofLaw]
  | @enters element chain visit tag earlier step reachedEarlier =>
    have seated : element ∈ program.elements := seatedOf earlier
    obtain ⟨following, located, every⟩ := next (visit := .enters element) seated reachedEarlier
    refine every (ofLaw visit, tag) ?_
    simp only [ofLaw, Kernel.Admission.Flow.walkNext] at located
    rw [walked] at step
    rcases step with ⟨entered, same⟩ | ⟨called, same⟩ | ⟨going, onward | beyond⟩
    · rw [same]
      have member : (ofLaw visit, chain) ∈ (entering reading program element).map (·, chain) ++
          (Kernel.Admission.Flow.calledEntry program element).map (·, Kernel.Admission.Flow.calledChain element.header.id chain) :=
        List.mem_append_left _ (List.mem_map.mpr ⟨_, entering_sound faithful entered, rfl⟩)
      split at located
      · simp only [Option.some.injEq] at located
        subst located
        exact member
      · obtain ⟨beside, _, made⟩ := Option.map_eq_some_iff.mp located
        subst made
        exact List.mem_append_left _ (List.mem_append_left _ member)
    · rw [same, ← calledChain_eq]
      have member : (ofLaw visit, Kernel.Admission.Flow.calledChain element.header.id chain) ∈ (entering reading program element).map (·, chain) ++
          (Kernel.Admission.Flow.calledEntry program element).map (·, Kernel.Admission.Flow.calledChain element.header.id chain) :=
        List.mem_append_right _ (List.mem_map.mpr ⟨_, calledEntry_mem called, rfl⟩)
      split at located
      · simp only [Option.some.injEq] at located
        subst located
        exact member
      · obtain ⟨beside, _, made⟩ := Option.map_eq_some_iff.mp located
        subst made
        exact List.mem_append_left _ (List.mem_append_left _ member)
    · simp only [stop_false faithful going, Bool.false_eq_true, ite_false] at located
      obtain ⟨beside, besideMade, made⟩ := Option.map_eq_some_iff.mp located
      subst made
      exact List.mem_append_left _ (List.mem_append_right _ (onwardAlong_mem faithful continuing_mem continuing_nil onward))
    · simp only [stop_false faithful going, Bool.false_eq_true, ite_false] at located
      obtain ⟨beside, besideMade, made⟩ := Option.map_eq_some_iff.mp located
      subst made
      exact List.mem_append_right _ (beyondAlong_sound canonical faithful seated besideMade beyond)
  | @released element chain earlier reachedEarlier =>
    obtain ⟨following, located, every⟩ := next (visit := .released element) (seatedOf earlier) reachedEarlier
    simp only [ofLaw, Kernel.Admission.Flow.walkNext, Option.some.injEq] at located
    subst located
    exact every _ (List.mem_singleton.mpr rfl)
  | @fires boundary chain flow target earlier outgoing targets reachedEarlier =>
    obtain ⟨following, located, every⟩ := next (seatedOf earlier) reachedEarlier
    simp only [ofLaw, Kernel.Admission.Flow.walkNext, Option.some.injEq] at located
    subst located
    exact every _ (firedAlong_eq ▸ List.mem_map.mpr ⟨target, targets_mem outgoing targets, rfl⟩)
  | @arms written visit chain found earlier account writing caught reachedEarlier =>
    rcases arming with quiet | armed
    · exfalso
      obtain ⟨member, inside, same, _⟩ := reachedEarlier
      rw [walked] at account
      have writes := List.any_eq_false.mp (Bool.not_eq_eq_eq_not.mp quiet) member inside
      rw [canonicalVisit_of_key canonical (seatedOf earlier) same, Option.map_some, Option.getD_some,
        writes_sound faithful account writing] at writes
      exact writes (written_of writing)
    · exact held (visit := (ofLaw visit, [])) (armed _ (conditionalCatches_mem caught))
  | releases earlier account hosted holds reads beside reachedEarlier =>
    exact release (seatedOf earlier) reachedEarlier account hosted holds reads
      (Bool.or_eq_true_iff.mpr (.inl (waits _ hosted beside)))
  | @releasesOwn written chain tag found element earlier account hosted holds reads _ reachedEarlier own =>
    refine release (seatedOf earlier) reachedEarlier account hosted holds reads (Bool.or_eq_true_iff.mpr (.inr ?_))
    obtain ⟨member, inside, same, _⟩ := own
    refine List.any_eq_true.mpr ⟨member, inside, ?_⟩
    obtain ⟨visit, tag⟩ := member
    cases visit <;> simp_all [ofLaw, visitKey_enters, visitKey_completes, visitKey_fires, visitKey_passes,
      visitKey_released, Kernel.Admission.Flow.entered]

/-- `checkedWalk`'s answer, when checked, holds every visit the law's walk reaches from its starts. -/
theorem checkedWalk_sound {reading : Reading} {program : Program} (canonical : Canonical program)
    (faithful : Faithful reading program) {walk : Kernel.Admission.Flow.Walk} {begun : List Kernel.Admission.Flow.Visit}
    (checked : (checkedWalk reading program walk begun).checked = true) {unit : Laws.Flow.WorkUnit}
    (walked : unit.walk = lawWalk walk) (waits : ∀ element ∈ program.elements, unit.mayWait element → walk.mayWait element = true)
    (started : ∀ visit, unit.start visit → Seated program visit ∧ ∃ first ∈ begun, visitKey first = visitKey (ofLaw visit))
    {visit : Laws.Flow.Visit} (reached : Laws.Flow.Reaches program unit visit) :
    ∃ member ∈ (checkedWalk reading program walk begun).taken, visitKey member.1 = visitKey (ofLaw visit) :=
  let ⟨_, walkedTo⟩ := reached
  let ⟨member, inside, key, _⟩ := walkChecked_sound canonical faithful checked walked waits started walkedTo
  ⟨member, inside, key⟩

/-- `checkedWalk`'s `exposed`, when checked, holds every element the law's walk begins outside every called instance a
Call of the walk started (`Laws.Flow.Shared`). -/
theorem checkedWalk_exposed_sound {reading : Reading} {program : Program} (canonical : Canonical program)
    (faithful : Faithful reading program) {walk : Kernel.Admission.Flow.Walk} {begun : List Kernel.Admission.Flow.Visit}
    (checked : (checkedWalk reading program walk begun).checked = true) {unit : Laws.Flow.WorkUnit}
    (walked : unit.walk = lawWalk walk) (waits : ∀ element ∈ program.elements, unit.mayWait element → walk.mayWait element = true)
    (started : ∀ visit, unit.start visit → Seated program visit ∧ ∃ first ∈ begun, visitKey first = visitKey (ofLaw visit))
    {element : Element} (shared : Laws.Flow.Shared program unit (.enters element)) :
    element.header.id ∈ (checkedWalk reading program walk begun).exposed := by
  obtain ⟨member, inside, key, tagged⟩ := walkChecked_sound canonical faithful checked walked waits started shared
  simp only [Kernel.Admission.Flow.checkedWalk]
  refine List.mem_filterMap.mpr ⟨member, inside, ?_⟩
  obtain ⟨visit, chain⟩ := member
  simp only at key tagged
  subst tagged
  cases visit <;> simp_all [ofLaw, visitKey_enters, visitKey_completes, visitKey_fires, visitKey_passes, visitKey_released,
    Kernel.Admission.Flow.entered]

/-! ## Admission's well-formed IL -/

theorem nodup_of_distinct {α : Type} [DecidableEq α] {list : List α}
    (holds : Kernel.Admission.Flow.distinct list = true) : list.Nodup := by
  unfold Kernel.Admission.Flow.distinct at holds
  exact (eraseDups_sublist list).eq_of_length (beq_iff_eq.mp holds) ▸ eraseDups_nodup list

theorem unique_of_nodup_map {α β : Type} {key : α → β} :
    ∀ {list : List α}, (list.map key).Nodup → ∀ first ∈ list, ∀ second ∈ list, key first = key second → first = second
  | [], _ => by simp only [List.not_mem_nil, false_implies, implies_true]
  | head :: tail, distinct => by
    rw [List.map_cons, List.nodup_cons] at distinct
    intro first inFirst second inSecond same
    rcases List.mem_cons.mp inFirst with rfl | laterFirst <;> rcases List.mem_cons.mp inSecond with rfl | laterSecond
    · rfl
    · exact absurd (List.mem_map.mpr ⟨second, laterSecond, same.symm⟩) distinct.1
    · exact absurd (List.mem_map.mpr ⟨first, laterFirst, same⟩) distinct.1
    · exact unique_of_nodup_map distinct.2 first laterFirst second laterSecond same

/-- The identifiers `references` reads of the program's boundaries are those of its boundary list. -/
theorem boundaryIds_eq {program : Program} :
    (program.elements.flatMap fun element => (element.envelope?.map (·.boundaries.map (·.id))).getD []) =
      (program.elements.flatMap fun element => (element.envelope?.map (·.boundaries)).getD []).map (·.id) := by
  rw [List.map_flatMap]
  refine flatMap_congr fun element _ => ?_
  cases element.envelope? <;> rfl

/-- **The identifier bridge (KD4).** A program `references` admits is `Canonical`: its element and boundary
identifiers are distinct (`il.reference`), so each looks up its own element or boundary. -/
theorem canonical_of_references {program : Program} (admitted : Kernel.Admission.Flow.references program = []) :
    Canonical program := by
  unfold Kernel.Admission.Flow.references at admitted
  dsimp only at admitted
  split at admitted
  · rename_i holds
    simp only [Bool.and_eq_true] at holds
    have ids := List.nodup_append.mp (nodup_of_distinct holds.1.1.1.1.1)
    rw [boundaryIds_eq] at ids
    refine ⟨fun element member => element?_unique member rfl fun other inside named =>
      unique_of_nodup_map ids.1 other inside element member named, ?_⟩
    intro host hosted envelope has boundary inside
    have listed : boundary ∈ program.elements.flatMap fun element => (element.envelope?.map (·.boundaries)).getD [] :=
      List.mem_flatMap.mpr ⟨host, hosted, by simp only [has, Option.map_some, Option.getD_some]; exact inside⟩
    obtain ⟨⟨found, located⟩, looked⟩ := Option.isSome_iff_exists.mp (boundary?_isSome hosted has inside)
    obtain ⟨foundIn, foundEnvelope, declared⟩ := boundary?_declared looked
    obtain ⟨foundHas, foundInside, named⟩ := declared
    have foundListed : located ∈ program.elements.flatMap fun element =>
        (element.envelope?.map (·.boundaries)).getD [] :=
      List.mem_flatMap.mpr ⟨found, foundIn, by simp only [foundHas, Option.map_some, Option.getD_some]; exact foundInside⟩
    refine ⟨found, ?_⟩
    rw [looked, unique_of_nodup_map ids.2.1 located foundListed boundary listed named]
  · cases admitted

/-- `Program.enteredChildren` lists the children the law says a Scope's entry begins. -/
theorem enteredChildren_iff {program : Program} {id : ElementId} {child : Element} :
    child ∈ program.enteredChildren id ↔ Laws.Flow.EnteredChildren program id child := by
  rw [enteredChildren_eq, List.mem_filter]
  refine and_congr_right fun inside => ?_
  rw [siblings_child inside]
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true']

/-! ## Flow targets -/

/-- A program `references` admits resolves every flow's target, which bounds `reaches`' rounds (`reaches_settled`). -/
theorem references_resolve {program : Program} (admitted : Kernel.Admission.Flow.references program = []) :
    TargetsResolve program := by
  intro flow member
  unfold Kernel.Admission.Flow.references at admitted
  dsimp only at admitted
  split at admitted
  · rename_i holds
    simp only [Bool.and_eq_true, List.all_eq_true] at holds
    have joined := holds.1.1.1.2 flow member
    unfold Kernel.Admission.Flow.flowReference at joined
    split at joined
    · rename_i found
      simp only [found, Option.isSome_some]
    · cases joined
  · cases admitted

/-! ## References stay in one process

What `references` and Scope membership establish of where an element, boundary or flow lies, read in the process
vocabulary of `Laws.IL.processAt`, for `Kernel.Laws.IL.ReferencesPlaced`. A reference resolves where it is used
(`references_checks`), and an element's process follows its parent chain (`Laws.IL.processOf_parent`), which ends on an
admitted program (`Kernel.Laws.Admission.Scopes.membership_chainEnds`). -/

/-- What `references` checked of a program it admits: every flow joins two endpoints of one place, every element's flow
lists and its gateway's candidates resolve, and every compensation handler lies in its subject's place or below it. -/
theorem references_checks {program : Program} (admitted : Kernel.Admission.Flow.references program = []) :
    (∀ flow ∈ program.flows, Kernel.Admission.Flow.flowReference program flow = true) ∧
    (∀ element ∈ program.elements, Kernel.Admission.Flow.listReference program element = true) ∧
    (∀ element ∈ program.elements, ∀ header payload, element.gateway? = some (header, payload) →
      Kernel.Admission.Flow.gatewayReference payload = true) ∧
    (∀ element ∈ program.elements, Kernel.Admission.Flow.handlerReference program element = true) := by
  unfold Kernel.Admission.Flow.references at admitted
  dsimp only at admitted
  split at admitted
  · rename_i holds
    simp only [Bool.and_eq_true, List.all_eq_true] at holds
    refine ⟨holds.1.1.1.2, holds.1.1.2, fun element member header payload typed => ?_, ?_⟩
    · simpa only [typed, Option.all_some] using holds.2 element member
    · split at admitted
      · rename_i unscoped
        simp only [List.map_eq_nil_iff] at admitted
        simp only [admitted, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true] at unscoped
      · simp only [List.map_eq_nil_iff, List.filter_eq_nil_iff, Bool.not_eq_true'] at admitted
        intro element member
        simpa using admitted element member
  · cases admitted

/-- A program `references` admits declares its element identifiers once each, and no element under a boundary's. -/
theorem ids_of_references {program : Program} (admitted : Kernel.Admission.Flow.references program = []) :
    (program.elements.map (·.header.id)).Nodup ∧
      ((program.elements.flatMap fun element => (element.envelope?.map (·.boundaries)).getD []).map (·.id)).Nodup ∧
      ∀ host ∈ program.elements, ∀ envelope, host.envelope? = some envelope → ∀ boundary ∈ envelope.boundaries,
        program.element? boundary.id = none := by
  unfold Kernel.Admission.Flow.references at admitted
  dsimp only at admitted
  split at admitted
  · rename_i holds
    simp only [Bool.and_eq_true] at holds
    have ids := List.nodup_append.mp (nodup_of_distinct holds.1.1.1.1.1)
    rw [boundaryIds_eq] at ids
    refine ⟨ids.1, ids.2.1, fun host hosted envelope has boundary inside => ?_⟩
    have listed : boundary.id ∈ (program.elements.flatMap fun element =>
        (element.envelope?.map (·.boundaries)).getD []).map (·.id) :=
      List.mem_map.mpr ⟨boundary, List.mem_flatMap.mpr ⟨host, hosted, by
        simp only [has, Option.map_some, Option.getD_some]; exact inside⟩, rfl⟩
    cases found : program.element? boundary.id with
    | none => rfl
    | some element =>
      exact absurd (Laws.IL.element?_header found)
        (ids.2.2 _ (List.mem_map.mpr ⟨element, Laws.IL.element?_mem found, rfl⟩) _ listed)
  · cases admitted

theorem keyed_unique {α β γ : Type} {items : α → List β} {key : β → γ} :
    ∀ {list : List α}, ((list.flatMap items).map key).Nodup → ∀ first ∈ list, ∀ second ∈ list,
      ∀ item ∈ items first, ∀ item' ∈ items second, key item = key item' → first = second ∧ item = item'
  | [], _ => by simp only [List.not_mem_nil, false_implies, implies_true]
  | head :: tail, distinct => by
    rw [List.flatMap_cons, List.map_append, List.nodup_append] at distinct
    intro first inFirst second inSecond item inItem item' inItem' same
    have apart : ∀ {x y}, x ∈ items head → ∀ z ∈ tail, y ∈ items z → key x ≠ key y := fun inX z inZ inY =>
      distinct.2.2 _ (List.mem_map_of_mem inX) _ (List.mem_map_of_mem (List.mem_flatMap.mpr ⟨z, inZ, inY⟩))
    rcases List.mem_cons.mp inFirst with rfl | laterFirst <;> rcases List.mem_cons.mp inSecond with rfl | laterSecond
    · exact ⟨rfl, unique_of_nodup_map distinct.1 item inItem item' inItem' same⟩
    · exact absurd same (apart inItem second laterSecond inItem')
    · exact absurd same.symm (apart inItem' first laterFirst inItem)
    · exact keyed_unique distinct.2.1 first laterFirst second laterSecond item inItem item' inItem' same

/-- A program `references` admits declares each boundary identifier under one envelope. -/
theorem boundaryIds_of_references {program : Program} (admitted : Kernel.Admission.Flow.references program = []) :
    ∀ first ∈ program.elements, ∀ second ∈ program.elements, ∀ envelope envelope',
      first.envelope? = some envelope → second.envelope? = some envelope' → ∀ boundary ∈ envelope.boundaries,
      ∀ boundary' ∈ envelope'.boundaries, boundary.id = boundary'.id → first = second ∧ boundary = boundary' := by
  intro first inFirst second inSecond envelope envelope' has has' boundary inside boundary' inside' same
  refine keyed_unique (ids_of_references admitted).2.1 first inFirst second inSecond boundary ?_ boundary' ?_ same
  · simp only [has, Option.map_some, Option.getD_some]; exact inside
  · simp only [has', Option.map_some, Option.getD_some]; exact inside'

/-- Every flow an element lists as outgoing leaves it. -/
theorem outgoing_of_references {program : Program} (admitted : Kernel.Admission.Flow.references program = [])
    {id : ElementId} {element : Element} (found : program.element? id = some element) {flow : FlowId}
    (out : flow ∈ element.outgoing) : program.source? flow = some id := by
  have listed := (references_checks admitted).2.1 element (Laws.IL.element?_mem found)
  unfold Kernel.Admission.Flow.listReference at listed
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at listed
  rw [Laws.IL.source?_flow?, listed.1.2 flow out, Laws.IL.element?_header found]

/-- Every flow an element lists as incoming leads to it. -/
theorem incoming_of_references {program : Program} (admitted : Kernel.Admission.Flow.references program = [])
    {id : ElementId} {element : Element} (found : program.element? id = some element) {flow : FlowId}
    (enters : flow ∈ element.incoming) : program.target? flow = some id := by
  have listed := (references_checks admitted).2.1 element (Laws.IL.element?_mem found)
  unfold Kernel.Admission.Flow.listReference at listed
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at listed
  rw [Laws.IL.target?_flow?, listed.1.1.2 flow enters, Laws.IL.element?_header found]

/-- Every flow leaves its source by the source's own list. -/
theorem leaving_of_references {program : Program} (admitted : Kernel.Admission.Flow.references program = []) {flow : Flow}
    (member : flow ∈ program.flows) : flow.id ∈ Kernel.Admission.Flow.leaving program flow.source := by
  have joined := (references_checks admitted).1 flow member
  unfold Kernel.Admission.Flow.flowReference at joined
  split at joined
  · simp only [Bool.and_eq_true, List.contains_iff_mem] at joined
    exact joined.1.2
  · cases joined

/-- `leaving` lists an element's own flows or a boundary's (`Laws.Flow.Leaving`). -/
theorem leaving_iff {program : Program} {source : ElementId} {flow : FlowId} :
    flow ∈ Kernel.Admission.Flow.leaving program source ↔
      (∃ element, program.element? source = some element ∧ flow ∈ element.outgoing) ∨
        (program.element? source = none ∧
          ∃ host boundary, program.boundary? source = some (host, boundary) ∧ flow ∈ boundary.outgoing) := by
  unfold Kernel.Admission.Flow.leaving
  cases found : program.element? source with
  | some element => simp
  | none =>
    cases held : program.boundary? source with
    | some pair =>
      obtain ⟨host, boundary⟩ := pair
      simp only [Option.map_some, Option.getD_some, reduceCtorEq, false_and, exists_false, true_and, false_or,
        Option.some.injEq, Prod.mk.injEq]
      exact ⟨fun held => ⟨host, boundary, ⟨rfl, rfl⟩, held⟩, fun ⟨_, _, ⟨⟨rfl, rfl⟩, held⟩⟩ => held⟩
    | none => simp

/-- A Gateway is no Event and carries no boundary. -/
theorem bare_of_gateway {element : Element} (gateway : element.gateway?.isSome = true) :
    element.event? = none ∧ element.envelope? = none := by
  cases element <;> simp_all [Laws.IL.gateway?_activity, Laws.IL.gateway?_scope, Laws.IL.gateway?_event,
    Laws.IL.gateway?_start, Laws.IL.event?_gateway, Laws.IL.envelope?_gateway]

/-- A Gateway's incoming flows are its payload's. -/
theorem incoming_of_gateway {element : Element} {header : Header} {payload : GatewayPayload}
    (gateway : element.gateway? = some (header, payload)) : element.incoming = payload.incoming := by
  cases element <;> simp_all [Laws.IL.gateway?_gateway, Laws.IL.gateway?_activity, Laws.IL.gateway?_scope,
    Laws.IL.gateway?_event, Laws.IL.gateway?_start, Laws.IL.incoming_gateway]

/-- The default flow an element's envelope names is one of its outgoing flows (DC18). -/
theorem defaultFlow_of_references {program : Program} (admitted : Kernel.Admission.Flow.references program = [])
    {element : Element} (member : element ∈ program.elements) {envelope : Envelope}
    (has : element.envelope? = some envelope) {flow : FlowId} (named : envelope.defaultFlow = some flow) :
    flow ∈ element.outgoing := by
  have listed := (references_checks admitted).2.1 element member
  unfold Kernel.Admission.Flow.listReference at listed
  simp only [Bool.and_eq_true, has, Option.all_some, named, List.contains_iff_mem] at listed
  exact listed.2.1

/-- Every flow a boundary lists as outgoing leaves it. -/
theorem boundaryOutgoing_of_references {program : Program} (admitted : Kernel.Admission.Flow.references program = [])
    {id : ElementId} {host : Element} {boundary : Boundary} (found : program.boundary? id = some (host, boundary))
    {flow : FlowId} (out : flow ∈ boundary.outgoing) : program.source? flow = some id := by
  obtain ⟨hosted, envelope, declared⟩ := Laws.IL.boundary?_declared found
  obtain ⟨has, inside, named⟩ := declared
  have listed := (references_checks admitted).2.1 host hosted
  unfold Kernel.Admission.Flow.listReference at listed
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, has, Option.all_some] at listed
  rw [Laws.IL.source?_flow?, (listed.2.2 boundary inside).2 flow out, named]

/-- A conditional Gateway's candidates and default are among its outgoing flows. -/
theorem candidates_of_references {program : Program} (admitted : Kernel.Admission.Flow.references program = [])
    {element : Element} (member : element ∈ program.elements) {header : Header} {payload : GatewayPayload}
    (typed : element.gateway? = some (header, payload)) {candidates : List FlowId} {default : Option FlowId}
    (kind : payload.kind = .exclusive candidates default ∨ payload.kind = .inclusive candidates default) {flow : FlowId}
    (chosen : flow ∈ candidates ∨ default = some flow) : flow ∈ payload.outgoing := by
  have checked := (references_checks admitted).2.2.1 element member header payload typed
  have conditional : (Kernel.Admission.Flow.routing payload).conditional = some (candidates, default) := by
    unfold Kernel.Admission.Flow.routing
    rcases kind with kind | kind <;> simp only [kind, Laws.IL.routes_exclusive, Laws.IL.routes_inclusive]
  unfold Kernel.Admission.Flow.gatewayReference at checked
  simp only [conditional, Option.all_some, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at checked
  rcases chosen with candidate | rfl
  · exact checked.1.1 flow candidate
  · have fallback := checked.2
    simp only [Option.all_some, Bool.and_eq_true, List.contains_iff_mem] at fallback
    exact fallback.1

/-! ### Processes -/

/-- A parent chain that ends within `fuel` steps is a climb that does (`Laws.IL.Climbs`). -/
theorem climbs_of_chainEnds {program : Program} {fuel : Nat} {start : Option ElementId}
    (ended : Laws.Flow.ChainEnds program fuel start) : ∀ id, start = some id → Laws.IL.Climbs program fuel id := by
  induction ended with
  | top => intro _ named; cases named
  | @up fuel id element found rest ih =>
    intro _ named
    cases named
    simp only [Laws.IL.Climbs, found, Option.bind_some]
    cases parent : element.header.parent with
    | none => trivial
    | some next => exact ih next parent

/-- A parent chain that ends starts at an element. -/
theorem chainEnds_found {program : Program} {fuel : Nat} {id : ElementId}
    (ended : Laws.Flow.ChainEnds program fuel (some id)) : ∃ element, program.element? id = some element := by
  cases ended with
  | up found _ => exact ⟨_, found⟩

/-- An element whose chain ends belongs to the process of its parent. -/
theorem processAt_child {program : Program} (canonical : Canonical program)
    (ended : ∀ element ∈ program.elements, Laws.Flow.ChainEnds program (program.elements.length - 1) element.header.parent)
    {element : Element} (member : element ∈ program.elements) {parent : ElementId}
    (named : element.header.parent = some parent) :
    Laws.IL.processAt program element.header.id = Laws.IL.processAt program parent := by
  have chain := ended element member
  rw [named] at chain
  obtain ⟨scope, found⟩ := chainEnds_found chain
  rw [Laws.IL.processAt_element (canonical.element element member), Laws.IL.processAt_element found]
  exact Laws.IL.processOf_parent (by rw [canonical.element element member, Option.bind_some, named]) found
    (climbs_of_chainEnds chain parent rfl)

/-- A child of the root process level belongs to the root process. -/
theorem processAt_root {program : Program} (canonical : Canonical program) {element : Element}
    (member : element ∈ program.children none) : Laws.IL.processAt program element.header.id = none := by
  obtain ⟨parentless, unlisted⟩ := Laws.IL.children_none member
  rw [Laws.IL.processAt_element (canonical.element element (Laws.IL.mem_children member)),
    Laws.IL.processOf_top (by rw [canonical.element element (Laws.IL.mem_children member), Option.bind_some, parentless]),
    unlisted]

theorem find?_eq_of_findIdx? {α : Type} {first second : α → Bool} :
    ∀ {list : List α}, list.findIdx? first = list.findIdx? second → list.find? first = list.find? second
  | [], _ => rfl
  | head :: tail, same => by
    rw [List.findIdx?_cons, List.findIdx?_cons] at same
    rw [List.find?_cons, List.find?_cons]
    cases isFirst : first head <;> cases isSecond : second head <;>
      simp only [isFirst, isSecond, Bool.false_eq_true, ↓reduceIte] at same ⊢
    · exact find?_eq_of_findIdx? (Option.map_injective (fun _ _ same => Nat.succ.inj same) same)
    · simp only [Option.map_eq_some_iff, Nat.succ_ne_zero, and_false, exists_false] at same
    · have same := same.symm
      simp only [Option.map_eq_some_iff, Nat.succ_ne_zero, and_false, exists_false] at same

/-- The element `place` seats an identifier at: the identifier's own, or a boundary's host. -/
theorem place_seat {program : Program} {id : ElementId} {seat : Option ElementId × Option Nat}
    (placed : Kernel.Admission.Flow.place program id = some seat) :
    ∃ element ∈ program.elements, Laws.IL.processAt program id = program.processOf element.header ∧
      seat = (element.header.parent, if element.header.parent.isNone then
        program.processes.findIdx? (·.children.contains element.header.id) else none) := by
  unfold Kernel.Admission.Flow.place at placed
  dsimp only at placed
  cases found : program.element? id with
  | some element =>
    simp only [found, Option.some.injEq] at placed
    exact ⟨element, Laws.IL.element?_mem found, Laws.IL.processAt_element found, placed.symm⟩
  | none =>
    simp only [found] at placed
    obtain ⟨⟨host, boundary⟩, looked, made⟩ := Option.map_eq_some_iff.mp placed
    exact ⟨host, (Laws.IL.boundary?_declared looked).1, Laws.IL.processAt_boundary found looked, made.symm⟩

/-- An element's own identifier is placed. -/
theorem place_isSome {program : Program} (canonical : Canonical program) {element : Element}
    (member : element ∈ program.elements) : (Kernel.Admission.Flow.place program element.header.id).isSome := by
  unfold Kernel.Admission.Flow.place
  simp only [canonical.element element member, Option.isSome_some]

/-- Two identifiers `place` seats in one place belong to one process. -/
theorem processAt_of_place {program : Program} (canonical : Canonical program) {first second : ElementId}
    {seat : Option ElementId × Option Nat} (placed : Kernel.Admission.Flow.place program first = some seat)
    (placed' : Kernel.Admission.Flow.place program second = some seat) :
    Laws.IL.processAt program first = Laws.IL.processAt program second := by
  obtain ⟨element, member, atFirst, seated⟩ := place_seat placed
  obtain ⟨element', member', atSecond, seated'⟩ := place_seat placed'
  rw [atFirst, atSecond]
  obtain ⟨parents, indices⟩ := Prod.mk.inj (seated.symm.trans seated')
  have up : ∀ {element}, element ∈ program.elements →
      (program.element? element.header.id).bind (·.header.parent) = element.header.parent := fun member => by
    rw [canonical.element _ member, Option.bind_some]
  cases named : element.header.parent with
  | none =>
    have named' : element'.header.parent = none := parents.symm.trans named
    rw [Laws.IL.processOf_top ((up member).trans named), Laws.IL.processOf_top ((up member').trans named')]
    simp only [named, named', Option.isNone_none, ↓reduceIte] at indices
    exact find?_eq_of_findIdx? indices
  | some parent =>
    exact Laws.IL.processOf_sibling (List.length_pos_of_mem member) ((up member).trans named)
      ((up member').trans (parents.symm.trans named))

/-- A flow joins two endpoints of one level: its target's parent is its source's, or that of the boundary's host it
leaves. -/
theorem flowParents_of_references {program : Program} (admitted : Kernel.Admission.Flow.references program = [])
    {flow : Flow} (member : flow ∈ program.flows) {source target : Element}
    (leaves : program.element? flow.source = some source ∨
      (program.element? flow.source = none ∧ ∃ boundary, program.boundary? flow.source = some (source, boundary)))
    (enters : program.element? flow.target = some target) : target.header.parent = source.header.parent := by
  have joined := (references_checks admitted).1 flow member
  unfold Kernel.Admission.Flow.flowReference Kernel.Admission.Flow.place at joined
  rcases leaves with located | ⟨absent, boundary, found⟩
  · simp only [located, enters, Bool.and_eq_true, beq_iff_eq, Option.some.injEq, Prod.mk.injEq] at joined
    exact joined.1.1.1.1.symm
  · simp only [absent, found, enters, Option.map_some, Bool.and_eq_true, beq_iff_eq, Option.some.injEq, Prod.mk.injEq] at joined
    exact joined.1.1.1.1.symm

/-- A flow joins two endpoints of one process. -/
theorem flows_of_references {program : Program} (admitted : Kernel.Admission.Flow.references program = [])
    {flow : Flow} (member : flow ∈ program.flows) :
    Laws.IL.processAt program flow.target = Laws.IL.processAt program flow.source := by
  have joined := (references_checks admitted).1 flow member
  unfold Kernel.Admission.Flow.flowReference at joined
  cases placed : Kernel.Admission.Flow.place program flow.source with
  | none => simp only [placed, Bool.false_eq_true] at joined
  | some seat =>
    cases found : program.element? flow.target with
    | none => simp only [placed, found, Bool.false_eq_true] at joined
    | some target =>
      simp only [placed, found, Bool.and_eq_true, beq_iff_eq] at joined
      exact processAt_of_place (canonical_of_references admitted) joined.1.1.1.symm placed

/-- A boundary belongs to its host's process. -/
theorem boundaries_of_references {program : Program} (admitted : Kernel.Admission.Flow.references program = [])
    {id : ElementId} {host : Element} {boundary : Boundary} (found : program.boundary? id = some (host, boundary)) :
    Laws.IL.processAt program id = Laws.IL.processAt program host.header.id := by
  obtain ⟨hosted, envelope, declared⟩ := Laws.IL.boundary?_declared found
  obtain ⟨has, inside, named⟩ := declared
  have absent := (ids_of_references admitted).2.2 host hosted envelope has boundary inside
  rw [named] at absent
  rw [Laws.IL.processAt_boundary absent found,
    Laws.IL.processAt_element ((canonical_of_references admitted).element host hosted)]

/-- A compensation handler belongs to its subject's process. -/
theorem handlers_of_references {program : Program} (admitted : Kernel.Admission.Flow.references program = [])
    (ended : ∀ element ∈ program.elements, Laws.Flow.ChainEnds program (program.elements.length - 1) element.header.parent)
    {element : Element} (member : element ∈ program.elements) {envelope : Envelope}
    (has : element.envelope? = some envelope) {handler : ElementId} (listed : handler ∈ envelope.compensationHandlers) :
    Laws.IL.processAt program handler = Laws.IL.processAt program element.header.id := by
  have canonical := canonical_of_references admitted
  have placed := (references_checks admitted).2.2.2 element member
  unfold Kernel.Admission.Flow.handlerReference at placed
  simp only [has, Option.map_some, Option.getD_some, List.all_eq_true] at placed
  have resolved := placed handler listed
  cases found : program.element? handler with
  | none => simp only [found, Option.any_none, Bool.false_eq_true] at resolved
  | some target =>
    simp only [found, Option.any_some, Bool.or_eq_true, beq_iff_eq] at resolved
    rcases resolved with same | below
    · obtain ⟨seat, seated⟩ := Option.isSome_iff_exists.mp (place_isSome canonical member)
      exact processAt_of_place canonical (same.trans seated) seated
    · have child := processAt_child canonical ended (Laws.IL.element?_mem found) below
      rwa [Laws.IL.element?_header found] at child

end Kernel.Laws.Admission.Flow