module

public import Kernel.Admission.Flow
public import Kernel.Laws.Flow.Concurrent
public import Kernel.Laws.Flow.Walk
public import Kernel.Laws.IL
public import Kernel.Laws.Step.Kinds
import all Kernel.Admission.Flow

/-! # Laws of flow admission: the IL it accepts

What `Kernel.Admission.Flow` settles of a program before any closure is searched: each identifier names one element or boundary
(`Canonical`), each reference finds what it names (`references_resolve`, `flows_of_references`), and how a Gateway routes
(`routing_waits`, `concurrent_of_forking`); and that its search of the ways a token may go misses
none (`reaches_of`) and never runs out (`reaches_settled`). The closure searches state what they read of the program through
these (`Kernel.Laws.Admission.Flow.Closure`). -/

public section

namespace Kernel.Laws.Admission.Flow

open Kernel Kernel.Laws.IL
open Kernel.Admission.Flow (around continuing flowTargets leavingOn routing)

/-! ## Statement -/

/-- Admission's well-formed IL: every element and boundary of the program is the one its identifier looks up. -/
structure Canonical (program : Program) : Prop where
  element : ∀ element ∈ program.elements, program.element? element.header.id = some element
  boundary : ∀ host ∈ program.elements, ∀ envelope, host.envelope? = some envelope → ∀ boundary ∈ envelope.boundaries,
    ∃ found, program.boundary? boundary.id = some (found, boundary)

theorem flatMap_congr {α β : Type} {first second : α → List β} :
    ∀ {list : List α}, (∀ item ∈ list, first item = second item) → list.flatMap first = list.flatMap second
  | [], _ => rfl
  | head :: tail, same => by
    simp only [List.flatMap_cons, same head List.mem_cons_self,
      flatMap_congr fun item inside => same item (List.mem_cons_of_mem _ inside)]

/-- Every flow's target is one of the program's elements, as `il.reference` admits. -/
@[expose] def TargetsResolve (program : Program) : Prop := ∀ flow ∈ program.flows, (program.element? flow.target).isSome

/-! ## Flow targets and Gateway routing -/

/-- The elements `flowTargets` finds are the flows' targets. -/
theorem targets_iff {program : Program} {flows : List FlowId} {target : Element} :
    target ∈ flowTargets program flows ↔ ∃ flow ∈ flows, Laws.Flow.Targets program flow target := by
  unfold Kernel.Admission.Flow.flowTargets
  rw [List.mem_filterMap]
  refine exists_congr fun flow => and_congr_right fun _ => ⟨fun found => ?_, fun ⟨id, leads, found⟩ => ?_⟩
  · obtain ⟨id, leads, located⟩ := Option.bind_eq_some_iff.mp found
    exact ⟨id, leads, located⟩
  · simp only [leads, Option.bind_some, found]

theorem targets_mem {program : Program} {flows : List FlowId} {flow : FlowId} {target : Element} (member : flow ∈ flows)
    (targets : Laws.Flow.Targets program flow target) : target ∈ flowTargets program flows :=
  targets_iff.mpr ⟨flow, member, targets⟩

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

/-! ## References find what they name -/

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
    rcases resolved with beside | below
    · have same := eq_of_beq (Bool.and_eq_true_iff.mp beside).1
      obtain ⟨seat, seated⟩ := Option.isSome_iff_exists.mp (place_isSome canonical member)
      exact processAt_of_place canonical (same.trans seated) seated
    · have child := processAt_child canonical ended (Laws.IL.element?_mem found) below
      rwa [Laws.IL.element?_header found] at child

/-! ## Where a token goes next -/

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

/-- An identifier `Program.target?` reads is one of the program's elements. -/
theorem target?_resolves {program : Program} (resolve : TargetsResolve program) {flow : FlowId} {id : ElementId}
    (read : program.target? flow = some id) : ∃ element ∈ program.elements, element.header.id = id := by
  obtain ⟨declared, member, named⟩ := target?_mem read
  obtain ⟨element, looked⟩ := Option.isSome_iff_exists.mp (resolve declared member)
  exact ⟨element, element?_mem looked, named ▸ element?_header looked⟩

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

/-- Besides what it leaves on, a token at an element may leave on the flows of its boundary Events. -/
theorem around_eq {program : Program} {id : ElementId} :
    around program id = leavingOn program id ++
      ((((program.element? id).bind (·.envelope?)).map (·.boundaries)).getD []).flatMap (·.outgoing) := by
  unfold Kernel.Admission.Flow.around
  rfl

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

/-- A token entering a Scope begins its entered children, inside any other element nothing. -/
theorem begunInside_eq {program : Program} {element : Element} :
    Kernel.Admission.Flow.begunInside program element =
      ((element.scope?).map fun (header, _) => program.enteredChildren header.id).getD [] := by
  unfold Kernel.Admission.Flow.begunInside
  rfl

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

end Kernel.Laws.Admission.Flow
