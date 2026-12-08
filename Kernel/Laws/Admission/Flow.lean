module

public import Kernel.Admission.Flow.Check
public import Kernel.Laws.Admission.Flow.Closure
import all Kernel.Admission.Flow
import all Kernel.Admission.Flow.Check

/-! # Laws of flow admission: the walk checker is sound for the declarative walk

KD4: admission's closure walk is an untrusted search, and `Kernel.Admission.Flow.walkChecked` accepts its answer only
when it is closed under the walk's rules. `walkChecked_sound` proves that an accepted answer holds every visit
`Kernel.Laws.Flow.Reaches` reaches, by induction on `Reaches`, with no fuel or termination argument: a search cut short
by its fuel fails the check. The recursive rules are read from lists checked closed under one step: a parent chain
(`ancestor_chain`), a declared set (`declaredChecked_sound`) and the Calls a raise passes outward (`catchersChecked_sound`,
the Call-recursion account of `Catcher.outward`). The same closed sets settle a region's removal (`removesChecked_sound`,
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
  originsOf localCatchers catchersChecked beyondChecked walkNext writesIn walkChecked checkedWalk ancestors declaredIn
  handler callers catching signalled conditional conditionalCatches startingSubProcesses onwardVisits entering
  runsThrough contribution visitKey flowTargets routing continuing regionHolds removesChecked mayRemove Reading)

/-- A member of the search's answer with a seated visit's identifier looks up that visit. -/
theorem canonicalVisit_of_key {program : Program} (canonical : Canonical program) {visit : Laws.Flow.Visit}
    (seated : Seated program visit) {member : Kernel.Admission.Flow.Visit}
    (same : visitKey member = visitKey (ofLaw visit)) : canonicalVisit program member = some (ofLaw visit) := by
  cases visit with
  | enters element =>
    cases member <;> simp only [visitKey_enters, visitKey_completes, visitKey_fires, visitKey_passes, ofLaw,
      Prod.mk.injEq] at same <;> try omega
    simp only [Kernel.Admission.Flow.canonicalVisit, same.2, canonical.element element seated, Option.map_some, ofLaw]
  | completes element =>
    cases member <;> simp only [visitKey_enters, visitKey_completes, visitKey_fires, visitKey_passes, ofLaw,
      Prod.mk.injEq] at same <;> try omega
    simp only [Kernel.Admission.Flow.canonicalVisit, same.2, canonical.element element seated, Option.map_some, ofLaw]
  | passes element =>
    cases member <;> simp only [visitKey_enters, visitKey_completes, visitKey_fires, visitKey_passes, ofLaw,
      Prod.mk.injEq] at same <;> try omega
    simp only [Kernel.Admission.Flow.canonicalVisit, same.2, canonical.element element seated, Option.map_some, ofLaw]
  | fires boundary =>
    obtain ⟨host, inHost, envelope, ⟨has, inside⟩⟩ := seated
    obtain ⟨found, located⟩ := canonical.boundary host inHost envelope has boundary inside
    cases member <;> simp only [visitKey_enters, visitKey_completes, visitKey_fires, visitKey_passes, ofLaw,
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

/-- The level a closed chain gives is the law's `HandlerLevel`: the nearest enclosing Scope that is no Event
Sub-Process is the first such of the chain. -/
theorem handlerLevel_eq {program : Program} (canonical : Canonical program) {thrower : Element}
    (seated : thrower ∈ program.elements) {chain : List Element} (checked : chainOf program thrower = some chain)
    {level : List Element} (holds : Laws.Flow.HandlerLevel program thrower level) :
    level = handlerLevel program thrower chain := by
  unfold Kernel.Admission.Flow.handlerLevel
  rcases holds with ⟨scope, encloses, ordinary, ⟨nearest, made⟩⟩ | ⟨every, top, isTop, made⟩
  · have inside := ancestor_chain canonical seated checked encloses
    split
    · rename_i first found
      obtain ⟨firstOrdinary, before, after, ⟨split, earlier⟩⟩ := List.find?_eq_some_iff_append.mp found
      have firstNot : ¬ Laws.Flow.EventSubProcess first := fun sub => by
        rw [eventSubProcess_iff.mp sub] at firstOrdinary
        cases firstOrdinary
      suffices same : scope = first by rw [made, same]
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
    · rw [made, top_last canonical seated checked isTop]

theorem handlersChecked_sound {reading : Reading} {program : Program} (canonical : Canonical program)
    (faithful : Faithful reading program) {thrower : Element} (seated : thrower ∈ program.elements)
    {handlers : List Element} (checked : handlersChecked reading program thrower = some handlers) {found : Element}
    (holds : Laws.Flow.HandlersOf program thrower found) : found ∈ handlers := by
  obtain ⟨isHandler, level, atLevel, declared⟩ := holds
  obtain ⟨chain, chained, rest⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨all, closed, made⟩ := Option.map_eq_some_iff.mp rest
  subst made
  have same := handlerLevel_eq canonical seated chained atLevel
  subst same
  exact List.mem_filter.mpr ⟨declaredChecked_sound canonical handlerLevel_mem closed declared, handler_of faithful isHandler⟩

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

theorem beyond_sound {reading : Reading} {program : Program} (canonical : Canonical program)
    (faithful : Faithful reading program) {element : Element} (seated : element ∈ program.elements)
    {found : List Kernel.Admission.Flow.Visit} (checked : beyondChecked reading program element = some found)
    {visit : Laws.Flow.Visit} (beyond : Laws.Flow.Beyond program element visit) : ofLaw visit ∈ found := by
  simp only [Kernel.Admission.Flow.beyondChecked] at checked
  obtain ⟨raised, raisedMade, rest⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨compensated, compensatedMade, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨continued, continuedMade, made⟩ := Option.map_eq_some_iff.mp rest
  subst made
  cases beyond with
  | raised raises catcher =>
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_))
    split at raisedMade
    · exact catchersChecked_sound canonical faithful seated raisedMade catcher
    · rename_i quiet
      exact absurd (faithful.raises _ raises) quiet
  | compensated compensates holds =>
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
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
  | signalled signal caught =>
    refine List.mem_append_right _ ?_
    obtain ⟨thrown, ⟨header, payload, has, throwing⟩, signalling⟩ := signal
    simp only [has, Option.bind_some, throwing, Option.any_some, signalling, ite_true]
    exact signalCatches_mem caught

theorem onward_sound {reading : Reading} {program : Program} (faithful : Faithful reading program)
    {walk : Kernel.Admission.Flow.Walk} {element : Element} {visit : Laws.Flow.Visit}
    (onward : Laws.Flow.OnwardVisit program (lawWalk walk) element visit) :
    ofLaw visit ∈ onwardVisits reading program walk element :=
  onwardVisits_mem faithful continuing_mem continuing_nil onward

/-- An Event-Based Gateway waits, by `routing`. -/
theorem routing_waits {element : Element} (waits : Laws.Flow.WaitsGateway element) :
    (element.gateway?.any fun (_, payload) => (routing payload).waits) = true := by
  obtain ⟨header, payload, instantiation, ⟨gateway, kind⟩⟩ := waits
  simp only [gateway, Option.any_some, Kernel.Admission.Flow.routing, kind]

/-- A Gateway `routing` reads as concurrent is a Parallel or Inclusive one. -/
theorem forking_of_concurrent {payload : GatewayPayload} (concurrent : (routing payload).concurrent = true) :
    Laws.Flow.Forking payload.kind := by
  unfold Kernel.Admission.Flow.routing at concurrent
  unfold Laws.Flow.Forking
  cases kind : payload.kind <;> simp_all

theorem concurrent_of_forking {payload : GatewayPayload} (forking : Laws.Flow.Forking payload.kind) :
    (routing payload).concurrent = true := by
  unfold Kernel.Admission.Flow.routing
  rcases forking with parallel | ⟨candidates, default, inclusive⟩
  · simp only [parallel]
  · simp only [inclusive]

/-- A Gateway `routing` reads as concurrent and unconditioned is a Parallel one. -/
theorem parallel_of_routing {payload : GatewayPayload} (concurrent : (routing payload).concurrent = true)
    (unconditioned : (routing payload).conditional.isNone = true) : payload.kind = .parallel := by
  unfold Kernel.Admission.Flow.routing at concurrent unconditioned
  cases kind : payload.kind <;> simp_all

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

/-- A visit that writes by the law's account writes by admission's (`writesIn`), which arms every Conditional. -/
theorem writes_sound {reading : Reading} {program : Program} (faithful : Faithful reading program)
    {walk : Kernel.Admission.Flow.Walk} {written : Laws.Flow.Visit} {found : Footprint}
    (account : Laws.Flow.VisitFootprint program (lawWalk walk) written found)
    (writing : found.writes.names ≠ [] ∨ found.writes.all = true) :
    writesIn reading program walk (ofLaw written) = true := by
  have runs : ∀ element, found = Laws.Flow.runFootprint program element →
      Kernel.Admission.Flow.writesIn.runWrites reading program element = true := by
    intro element made
    subst made
    simp only [Kernel.Admission.Flow.writesIn.runWrites, contribution_writes, faithful.writes]
    exact written_of writing
  rcases account with run | ⟨names, _, made⟩
  · cases written with
    | fires boundary =>
      have run : found = { writes := { names := catchWrites boundary.subscription } } := run
      subst run
      simp only [ofLaw, Kernel.Admission.Flow.writesIn, faithful.boundaryWrites]
      simpa only [Bool.or_false] using written_of writing
    | passes element =>
      simp only [ofLaw, Kernel.Admission.Flow.writesIn]
      exact runs element run
    | completes element =>
      simp only [ofLaw, Kernel.Admission.Flow.writesIn]
      exact runs element run
    | enters element =>
      rcases run with ⟨_, made⟩ | ⟨going, made⟩
      · subst made
        rcases writing with named | every
        · exact (named rfl).elim
        · cases every
      · simp only [ofLaw, Kernel.Admission.Flow.writesIn, stop_false faithful going, Bool.not_false, Bool.true_and]
        exact runs element made
  · subst made
    rcases writing with named | every
    · exact (named rfl).elim
    · cases every

/-! ## Soundness -/

/-- An answer `walkChecked` accepts holds, by identifier, every visit the law's walk reaches from starts among `begun`:
by induction on `Reaches`, each rule's visit is among the checked successors (`walkNext`) of a member, or a Conditional
an accepted writing member arms. -/
theorem walkChecked_sound {reading : Reading} {program : Program} (canonical : Canonical program)
    (faithful : Faithful reading program) {walk : Kernel.Admission.Flow.Walk}
    {begun visits : List Kernel.Admission.Flow.Visit} (checked : walkChecked reading program walk begun visits = true)
    {unit : Laws.Flow.WorkUnit} (walked : unit.walk = lawWalk walk)
    (started : ∀ visit, unit.start visit → Seated program visit ∧ ∃ first ∈ begun, visitKey first = visitKey (ofLaw visit))
    {visit : Laws.Flow.Visit} (reached : Laws.Flow.Reaches program unit visit) :
    ∃ member ∈ visits, visitKey member = visitKey (ofLaw visit) := by
  simp only [Kernel.Admission.Flow.walkChecked, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at checked
  obtain ⟨⟨beginsHeld, closed⟩, arming⟩ := checked
  have held : ∀ {visit : Kernel.Admission.Flow.Visit}, visits.any (fun member => visitKey member == visitKey visit) = true →
      ∃ member ∈ visits, visitKey member = visitKey visit := fun holds => by
    obtain ⟨member, inside, same⟩ := List.any_eq_true.mp holds
    exact ⟨member, inside, beq_iff_eq.mp same⟩
  have seatedOf : ∀ {visit : Laws.Flow.Visit}, Laws.Flow.Reaches program unit visit → Seated program visit :=
    reaches_seated fun visit begins => (started visit begins).1
  have next : ∀ {visit : Laws.Flow.Visit}, Seated program visit →
      (∃ member ∈ visits, visitKey member = visitKey (ofLaw visit)) →
        ∃ following, walkNext reading program walk (ofLaw visit) = some following ∧
          ∀ successor ∈ following, ∃ member ∈ visits, visitKey member = visitKey successor := by
    intro visit seated ⟨member, inside, same⟩
    have closing := closed member inside
    rw [canonicalVisit_of_key canonical seated same, Option.bind_some] at closing
    obtain ⟨following, located, every⟩ := (Option.any_eq_true _ _).mp closing
    exact ⟨following, located, fun successor listed => held (List.all_eq_true.mp every successor listed)⟩
  induction reached with
  | start begins =>
    obtain ⟨_, first, inside, same⟩ := started _ begins
    obtain ⟨member, listed, key⟩ := held (beginsHeld first inside)
    exact ⟨member, listed, key.trans same⟩
  | @completes element visit earlier step reachedEarlier =>
    have seated : element ∈ program.elements := seatedOf earlier
    obtain ⟨following, located, every⟩ := next (visit := .completes element) seated reachedEarlier
    simp only [ofLaw, Kernel.Admission.Flow.walkNext] at located
    obtain ⟨beside, besideMade, made⟩ := Option.map_eq_some_iff.mp located
    subst made
    refine every _ ?_
    rw [walked] at step
    rcases step with (onward | beyond) | ⟨ascends, nextInstance, same⟩
    · exact List.mem_append_left _ (List.mem_append_left _ (onward_sound faithful onward))
    · exact List.mem_append_left _ (List.mem_append_right _ (beyond_sound canonical faithful seated besideMade beyond))
    · subst same
      have ascends : walk.ascends = true := ascends
      refine List.mem_append_right _ ?_
      simp only [ascends, faithful.nextInstance _ nextInstance, Bool.and_self, ite_true, List.mem_singleton, ofLaw]
  | @enters element visit earlier step reachedEarlier =>
    have seated : element ∈ program.elements := seatedOf earlier
    obtain ⟨following, located, every⟩ := next (visit := .enters element) seated reachedEarlier
    refine every _ ?_
    simp only [ofLaw, Kernel.Admission.Flow.walkNext] at located
    rw [walked] at step
    rcases step with entered | ⟨going, after⟩
    · split at located
      · simp only [Option.some.injEq] at located
        subst located
        exact entering_sound faithful entered
      · obtain ⟨beside, _, made⟩ := Option.map_eq_some_iff.mp located
        subst made
        exact List.mem_append_left _ (List.mem_append_left _ (entering_sound faithful entered))
    · simp only [stop_false faithful going, Bool.false_eq_true, ite_false] at located
      obtain ⟨beside, besideMade, made⟩ := Option.map_eq_some_iff.mp located
      subst made
      rcases after with onward | beyond
      · exact List.mem_append_left _ (List.mem_append_right _ (onward_sound faithful onward))
      · exact List.mem_append_right _ (beyond_sound canonical faithful seated besideMade beyond)
  | @fires boundary flow target earlier outgoing targets reachedEarlier =>
    obtain ⟨following, located, every⟩ := next (seatedOf earlier) reachedEarlier
    simp only [ofLaw, Kernel.Admission.Flow.walkNext, Option.some.injEq] at located
    subst located
    exact every _ (List.mem_map.mpr ⟨target, targets_mem outgoing targets, rfl⟩)
  | @arms written visit found earlier account writing caught reachedEarlier =>
    rcases arming with quiet | armed
    · exfalso
      obtain ⟨member, inside, same⟩ := reachedEarlier
      rw [walked] at account
      have writes : visits.any (fun visit => (Kernel.Admission.Flow.canonicalVisit program visit).any
          (writesIn reading program walk)) = true := by
        refine List.any_eq_true.mpr ⟨member, inside, ?_⟩
        rw [canonicalVisit_of_key canonical (seatedOf earlier) same, Option.any_some]
        exact writes_sound faithful account writing
      rw [writes] at quiet
      cases quiet
    · exact held (armed _ (conditionalCatches_mem caught))

/-- `checkedWalk`'s answer, when checked, holds every visit the law's walk reaches from its starts. -/
theorem checkedWalk_sound {reading : Reading} {program : Program} (canonical : Canonical program)
    (faithful : Faithful reading program) {walk : Kernel.Admission.Flow.Walk} {begun : List Kernel.Admission.Flow.Visit}
    (checked : (checkedWalk reading program walk begun).checked = true) {unit : Laws.Flow.WorkUnit}
    (walked : unit.walk = lawWalk walk)
    (started : ∀ visit, unit.start visit → Seated program visit ∧ ∃ first ∈ begun, visitKey first = visitKey (ofLaw visit))
    {visit : Laws.Flow.Visit} (reached : Laws.Flow.Reaches program unit visit) :
    ∃ member ∈ (checkedWalk reading program walk begun).visits, visitKey member = visitKey (ofLaw visit) :=
  walkChecked_sound canonical faithful checked walked started reached

/-! ## Admission's well-formed IL -/

/-- A list `eraseDups` keeps whole has no duplicate. -/
theorem eraseDups_nodup {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {bound : Nat} {list : List α}, list.length ≤ bound →
      list.eraseDups.length ≤ list.length ∧ (list.eraseDups.length = list.length → list.Nodup)
  | _, [], _ => ⟨by simp only [List.eraseDups_nil, List.length_nil, Nat.le_refl], fun _ => List.nodup_nil⟩
  | 0, _ :: _, short => absurd short (by simp only [List.length_cons, Nat.le_zero_eq, Nat.add_one_ne_zero,
      not_false_eq_true])
  | bound + 1, first :: rest, short => by
    have filtered := List.length_filter_le (fun other => !other == first) rest
    have inner := eraseDups_nodup (bound := bound) (list := rest.filter fun other => !other == first)
      (Nat.le_trans filtered (by simp only [List.length_cons] at short; omega))
    rw [List.eraseDups_cons, List.length_cons, List.length_cons]
    refine ⟨by omega, fun same => ?_⟩
    have whole : (rest.filter fun other => !other == first).length = rest.length := by omega
    have kept := List.length_filter_eq_length_iff.mp whole
    have restNodup := inner.2 (by omega)
    rw [List.filter_eq_self.mpr kept] at restNodup
    refine List.nodup_cons.mpr ⟨fun inside => ?_, restNodup⟩
    have clash := kept first inside
    simp only [BEq.rfl, Bool.not_true, Bool.false_eq_true] at clash

theorem nodup_of_distinct {α : Type} [DecidableEq α] {list : List α}
    (holds : Kernel.Admission.Flow.distinct list = true) : list.Nodup := by
  unfold Kernel.Admission.Flow.distinct at holds
  exact (eraseDups_nodup (Nat.le_refl _)).2 (beq_iff_eq.mp holds)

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

end Kernel.Laws.Admission.Flow