module

public import Kernel.AdmissionRegistry
public import Kernel.Laws.Admission.Flow.Concurrency
public import Kernel.Laws.Admission.Profile
public import Kernel.Laws.Admission.Subscriptions
public import Kernel.Laws.IL.Entered
public import Kernel.Laws.IL.Nested
public import Kernel.Laws.IL.Placed
public import Kernel.Laws.State.Crossing
import Kernel.Laws.Admission.Data
import Kernel.Laws.Admission.MultiInstance
import Kernel.Laws.Admission.Propagation
import Kernel.Laws.Admission.Scopes
import Kernel.Laws.Admission.Work
import all Kernel.AdmissionRegistry
import Kernel.Laws.Admission.Listeners

/-! # Laws of the admission registry

What every admitted program satisfies because admission refused the alternative, for the proofs that take it as a
premise rather than a guard over the profile catalog: a program carries its options as free IL data, so a forged option
set is caught here, whatever profile, if any, produced it.

KD4's bridges meet here: the closure walk's `reading` states what the law states of every guarded type it reads, each
field by its owner's bridge (`faithful`), and an admitted program's identifiers are its own (`canonical_of_admit`), so
the walk checker is sound on every admitted program with no other premise (`checkedWalk_sound_admitted`,
`checkedWalk_exposed_sound_admitted`).
-/

public section

namespace Kernel.Laws.AdmissionRegistry

open Kernel Kernel.AdmissionRegistry Kernel.Laws.Admission.Profile

/-- A report with no refusal ran every check, and each found nothing: no check is skipped unless one refused. -/
theorem findings_nil_of_runChecks {program : Program} :
    ∀ {checks : List Check}, (runChecks program checks []).refusals = [] → ∀ check ∈ checks, check.findings program = []
  | [], _ => by simp
  | check :: rest, empty => by
    have none : check.prerequisites.any ([] : List Check).contains = false := by simp
    simp only [runChecks, none, Bool.false_eq_true, ite_false] at empty
    cases found : check.findings program with
    | nil =>
      simp only [found, List.isEmpty_nil, ite_true, List.nil_append] at empty
      intro other member
      rcases List.mem_cons.mp member with same | later
      · exact same ▸ found
      · exact findings_nil_of_runChecks empty other later
    | cons first more => simp [found] at empty

/-- An admitted program passed every check (`admitAll`). -/
theorem findings_nil_of_admit {program : Program} (admitted : AdmissionRegistry.admit program = none) :
    ∀ check ∈ Check.sequence, check.findings program = [] := by
  apply findings_nil_of_runChecks
  simp only [AdmissionRegistry.admit, admitLocated, Option.map_eq_none_iff, List.head?_eq_none_iff] at admitted
  exact admitted

/-- **The order premise (DC28).** An admitted program whose options select `BranchSchedule.orderInvariant` selects the
standards reading of every option but `abnormalScopeEnd` and `interruptedScopeEnd`. -/
theorem standards_of_admit {program : Program} (admitted : AdmissionRegistry.admit program = none)
    (invariant : program.options.branchSchedule = .orderInvariant) : program.options = standards program.options := by
  let reach : Admission.Profile.Reach :=
    { terminatedScope := terminatedScope program, interruptedScope := interruptedScope program
      loops := loops program, errorExit := errorExit program
      loopedHandler := loopedHandler program
      defaultRetryCycleOutside := !program.options.defaultRetryCycle.all Admission.Subscriptions.retryCycleAdmitted }
  refine standards_of_options (reach := reach) ?_ invariant
  have passed := findings_nil_of_admit admitted .options (by simp [Check.sequence])
  cases found : Admission.Profile.options reach program.options with
  | none => trivial
  | some code => simp [Check.findings, unlocated, reach, found] at passed

/-! ## The walk checker on admitted programs (KD4) -/

/-- An admitted program passed `il.reference`. -/
theorem references_of_admit {program : Program} (admitted : AdmissionRegistry.admit program = none) :
    Admission.Flow.references program = [] := by
  have passed := findings_nil_of_admit admitted .references (by simp [Check.sequence])
  simpa only [Check.findings, List.map_eq_nil_iff] using passed

/-- An admitted program passed Scope membership. -/
theorem membership_of_admit {program : Program} (admitted : AdmissionRegistry.admit program = none) :
    Admission.Scopes.membership program = none := by
  have passed := findings_nil_of_admit admitted .membership (by simp [Check.sequence])
  refine Option.eq_none_iff_forall_ne_some.mpr fun code found => ?_
  simp [Check.findings, unlocated, found] at passed

/-- **D9's premise for admitted programs.** An admitted program declares no execution listener, on any element or
boundary, so the theorems that state a run only where every start listener is silent (`Proofs.Step.ExclusiveArrival`,
`Laws.Step.gatewayBegin_idle`'s `unheard`, through `Laws.Listeners.listen_silent`) hold for it with no open premise;
`takeSilent_of_admit` is the same for its flows' take listeners. -/
theorem silent_of_admit {program : Program} (admitted : AdmissionRegistry.admit program = none) :
    ∀ id, program.executionListeners id = [] := by
  have passed := findings_nil_of_admit admitted .listeners (by simp [Check.sequence])
  simp only [Check.findings, List.filterMap_eq_nil_iff, Option.map_eq_none_iff] at passed
  have holds : ∀ entry ∈ listenerHolders program, entry.2.2 = [] := fun _ member =>
    Laws.Admission.Listeners.siteRefusal_none (passed _ member)
  unfold listenerHolders at holds
  intro id
  rw [Laws.IL.executionListeners_eq]
  cases found : program.element? id with
  | some element =>
    refine holds (element.header.id.value, ?site, element.executionListeners) ?member
    case member =>
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨element, Laws.IL.element?_mem found, ?_⟩)
      exact List.mem_cons_self
  | none =>
    cases located : program.boundary? id with
    | none => simp only [Option.map_none, Option.getD_none]
    | some pair =>
      obtain ⟨host, boundary⟩ := pair
      obtain ⟨member, envelope, rest⟩ := Laws.IL.boundary?_declared located
      obtain ⟨has, declared, -⟩ := rest
      refine holds (boundary.id.value, {}, boundary.envelope.listeners) ?_
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨host, member, List.mem_cons_of_mem _ ?_⟩)
      simp only [has, Option.map_some, Option.getD_some]
      exact List.mem_map_of_mem declared

/-- **D9's premise for the take listeners of an admitted program.** An admitted program declares no take listener on
any Sequence Flow, so the theorems that state an arrival only where its take is silent (`Proofs.Step.ExclusiveArrival`,
through `Laws.Listeners.take_silent`) hold for it with no open premise. -/
theorem takeSilent_of_admit {program : Program} (admitted : AdmissionRegistry.admit program = none) :
    ∀ flow record, program.flow? flow = some record → record.listeners = [] := by
  have passed := findings_nil_of_admit admitted .listeners (by simp [Check.sequence])
  simp only [Check.findings, List.filterMap_eq_nil_iff, Option.map_eq_none_iff] at passed
  have holds : ∀ entry ∈ listenerHolders program, entry.2.2 = [] := fun _ member =>
    Laws.Admission.Listeners.siteRefusal_none (passed _ member)
  unfold listenerHolders at holds
  intro flow record found
  exact holds _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (Laws.IL.flow?_mem found))))

/-- **No process of an admitted program declares a listener** (`listener.execution.process`), the root's own included. -/
theorem unheard_of_admit {program : Program} (admitted : AdmissionRegistry.admit program = none) :
    program.listeners = [] ∧ ∀ process ∈ program.processes, process.listeners = [] := by
  have passed := findings_nil_of_admit admitted .listeners (by simp [Check.sequence])
  simp only [Check.findings, List.filterMap_eq_nil_iff, Option.map_eq_none_iff] at passed
  have holds : ∀ entry ∈ listenerHolders program, entry.2.2 = [] := fun _ member =>
    Laws.Admission.Listeners.siteRefusal_none (passed _ member)
  unfold listenerHolders at holds
  simp only [List.map_cons, List.map_map, List.cons_append, List.mem_cons, List.mem_append, List.mem_map, Function.comp_apply] at holds
  exact ⟨holds _ (.inl rfl), fun process member => holds _ (.inr (.inl (.inl ⟨process, member, rfl⟩)))⟩

/-- **D9's premise for the called processes of an admitted program.** An admitted program's called processes declare no
listener, as `listener.execution.process` refuses every process's, so the statements of a Call's begin and return that
hold only where its called process's start or end listeners are silent (`Proofs.Former.CallInstallsSnapshot`,
`Proofs.Former.ReturnContinuesCaller`, through `Laws.Listeners.calledStart_silent` and `calledEnd_silent`) hold for it
with no open premise. -/
theorem processSilent_of_admit {program : Program} (admitted : AdmissionRegistry.admit program = none) :
    ∀ name, ∀ process ∈ program.processes, ∀ listener ∈ process.listeners, listener.event ≠ some name :=
  fun _ process member listener declared => by rw [(unheard_of_admit admitted).2 process member] at declared; cases declared

/-- **The identifier bridge.** An admitted program's elements and boundaries are the ones their identifiers look up. -/
theorem canonical_of_admit {program : Program} (admitted : AdmissionRegistry.admit program = none) :
    Laws.Admission.Flow.Canonical program :=
  Laws.Admission.Flow.canonical_of_references (references_of_admit admitted)

/-- **An admitted program's incoming flows lead to the element that lists them**, the model premise of a join round's
turns (`Kernel.Proofs.Step.reaches_ready_in_turn`). -/
theorem incomingEnds_of_admit {program : Program} (admitted : AdmissionRegistry.admit program = none) :
    Laws.IL.IncomingEnds program := fun _ _ found _ =>
  Laws.Admission.Flow.incoming_of_references (references_of_admit admitted) found

/-- The closure walk's reading holds every Event Sub-Process the law says interrupts. -/
theorem interrupts_read {program : Program} {element : Element} (interrupts : Laws.Flow.Interrupts element) :
    (reading program).interrupts element = true := by
  obtain ⟨header, payload, start, ⟨declared, has, kind, ⟨interrupting, armed⟩⟩⟩ := interrupts
  have read := (Laws.Admission.Scopes.eventSubProcess?_eq_some (payload := payload)).mpr kind
  simp only [reading, has, Option.any_some, AdmissionRegistry.interruptingEventSubProcess,
    AdmissionRegistry.eventSubProcessReading?, read, Option.map_some]
  exact (Laws.Admission.Subscriptions.startInterrupts_iff).mpr ⟨interrupting, armed⟩

/-- The closure walk's reading holds every raise the law names: Work's and Propagation's. -/
theorem raises_read {program : Program} {element : Element} (raising : Laws.Flow.Raises element) :
    (reading program).raises element = true := by
  rcases raising with ⟨work, ⟨header, payload, has, rfl⟩, kind⟩ | ⟨thrown, ⟨header, payload, has, throwing⟩, kind⟩
  · simp only [reading, has, Option.map_some, Option.any_some, Laws.Admission.Work.traits_raises kind, Bool.true_or]
  · have raises := Laws.Admission.Propagation.throwReading_raises (options := program.options) (site := {})
      (cancelSite := .caught) ⟨Laws.IL.effect?_message, Laws.IL.effect?_none, Laws.IL.effect?_signal,
        Laws.IL.effect?_compensation, Laws.IL.effect?_terminate, Laws.IL.effect?_unlisted⟩ kind
    simp only [reading, has, Option.bind_some, throwing, Option.map_some, Option.any_some, raises, Bool.or_true]

/-- The closure walk's reading holds every raise the law says may compensate the Sub-Processes it leaves. -/
theorem exitCompensates_read {program : Program} {element : Element} (exits : Laws.Flow.ExitCompensates program element) :
    (reading program).exitCompensates element = true := by
  have read := raises_read (program := program) exits.2
  simp only [reading] at read ⊢
  simp only [exits.1, read, beq_self_eq_true, Bool.true_and]

/-- **The reading bridges.** The closure walk's `reading` states what the law states of every guarded type it reads, each
field by the bridge of the admission that owns it: Work's and Propagation's raises, Subscriptions' catches and
compensation starts, Propagation's compensating throws, Multi-Instance's empty and next instances; writes are
`Kernel.writes` and `catchWrites` themselves. It holds of every program, admitted or not. -/
theorem faithful (program : Program) : Laws.Admission.Flow.Faithful (reading program) program where
  raises _ raising := raises_read raising
  catchesRaise subscription catches := by
    simp only [reading]
    exact Laws.Admission.Subscriptions.catchView_raised catches
  compensates := by
    rintro element (⟨thrown, ⟨header, payload, has, throwing⟩, kind⟩ | exits)
    · simp only [reading, has, Option.bind_some, throwing, Option.map_some, Option.any_some,
        Laws.Admission.Propagation.throwReading_compensates kind, Bool.true_or]
    · have read := exitCompensates_read exits
      simp only [reading] at read ⊢
      simp only [read, Bool.or_true]
  exitCompensates _ exits := exitCompensates_read exits
  compensationStart subscription := by
    simp only [reading]
    exact Laws.Admission.Subscriptions.compensates_iff
  mayRunNone := by
    rintro element ⟨loop, looped, none⟩
    have looped : element.envelope?.bind (·.multiInstance) = some loop := looped
    simp only [reading, looped, Option.any_some]
    exact Laws.Admission.MultiInstance.mayRunNone_of none
  nextInstance := by
    rintro element ⟨loop, looped, next⟩
    have looped : element.envelope?.bind (·.multiInstance) = some loop := looped
    simp only [reading, looped, Option.any_some]
    exact Laws.Admission.MultiInstance.beginsNext_of next
  interrupts _ := interrupts_read
  writes element := by simp only [reading]
  boundaryWrites boundary := by simp only [reading]
  begins := by
    unfold reading
    exact (Laws.Admission.Flow.handlersBegun_begins _ program _).symm

/-- **KD4 on admitted programs.** The closure walk's answer, when the checker accepts it, holds every visit the law's
walk reaches from its starts, on every program admission admits: the checker's soundness
(`Kernel.Laws.Admission.Flow.checkedWalk_sound`) with its identifier and reading premises discharged. `walked`,
`waits` and `started` say which law unit the admission walk is, not what the program must satisfy. -/
theorem checkedWalk_sound_admitted {program : Program} (admitted : AdmissionRegistry.admit program = none)
    {walk : Admission.Flow.Walk} {begun : List Admission.Flow.Visit}
    (checked : (Admission.Flow.checkedWalk (reading program) program walk begun).checked = true)
    {unit : Laws.Flow.WorkUnit} (walked : unit.walk = Laws.Admission.Flow.lawWalk walk)
    (waits : ∀ element ∈ program.elements, unit.mayWait element → walk.mayWait element = true)
    (started : ∀ visit, unit.start visit → Laws.Admission.Flow.Seated program visit ∧
      ∃ first ∈ begun, Admission.Flow.visitKey first = Admission.Flow.visitKey (Laws.Admission.Flow.ofLaw visit))
    {visit : Laws.Flow.Visit} (reached : Laws.Flow.Reaches program unit visit) :
    ∃ member ∈ (Admission.Flow.checkedWalk (reading program) program walk begun).taken,
      Admission.Flow.visitKey member.1 = Admission.Flow.visitKey (Laws.Admission.Flow.ofLaw visit) :=
  Laws.Admission.Flow.checkedWalk_sound (canonical_of_admit admitted) (faithful program) checked walked waits started reached

/-- **KD4 on admitted programs, exposure.** The closure walk's `exposed`, when the checker accepts its answer, holds
every element the law's walk begins or completes outside every called instance a Call of it started
(`Laws.Flow.Exposes`), on every program admission admits (`Kernel.Laws.Admission.Flow.checkedWalk_exposed_sound`). -/
theorem checkedWalk_exposed_sound_admitted {program : Program} (admitted : AdmissionRegistry.admit program = none)
    {walk : Admission.Flow.Walk} {begun : List Admission.Flow.Visit}
    (checked : (Admission.Flow.checkedWalk (reading program) program walk begun).checked = true)
    {unit : Laws.Flow.WorkUnit} (walked : unit.walk = Laws.Admission.Flow.lawWalk walk)
    (waits : ∀ element ∈ program.elements, unit.mayWait element → walk.mayWait element = true)
    (owned : ∀ visit ∈ begun, Laws.Admission.Flow.Owned program visit)
    (started : ∀ visit, unit.start visit → Laws.Admission.Flow.Seated program visit ∧
      ∃ first ∈ begun, Admission.Flow.visitKey first = Admission.Flow.visitKey (Laws.Admission.Flow.ofLaw visit))
    {element : Element} (exposes : Laws.Flow.Exposes program unit element) :
    element.header.id ∈ (Admission.Flow.checkedWalk (reading program) program walk begun).exposed :=
  Laws.Admission.Flow.checkedWalk_exposed_sound (canonical_of_admit admitted) (faithful program) checked walked waits
    owned started exposes

/-- The order checks' bare `ancestors` search is settled on an admitted program: at the element count, the fuel they give
it, it answers what it answers at any larger fuel. -/
theorem ancestors_settled_of_admit {program : Program} (admitted : AdmissionRegistry.admit program = none)
    {element : Element} (seated : element ∈ program.elements) {more : Nat} (bound : program.elements.length ≤ more) :
    Admission.Flow.ancestors program more element.header.parent =
      Admission.Flow.ancestors program program.elements.length element.header.parent :=
  Laws.Admission.Flow.ancestors_admitted
    (Laws.Admission.Scopes.membership_chainEnds (membership_of_admit admitted)) seated bound

/-- The order checks' bare `reaches` search is settled on an admitted program, whose flows' targets all resolve. -/
theorem reaches_settled_of_admit {program : Program} (admitted : AdmissionRegistry.admit program = none)
    {sources : List ElementId} {target : ElementId} :
    ∀ {fuel : Nat}, program.elements.length + 1 ≤ fuel →
      Laws.Admission.Flow.reachesAt program fuel sources target = Admission.Flow.reaches program sources target :=
  Laws.Admission.Flow.reaches_settled (Laws.Admission.Flow.references_resolve (references_of_admit admitted))

/-! ## References stay in one process

Where `references` and Scope membership place an admitted program's elements, read in the process vocabulary of
`Laws.IL.processAt`; `Kernel.Proofs.Former.referencesPlaced_of_admit` assembles them, with the per-family facts of
`Kernel.Laws.Admission.Flow`, into the model premise `Laws.IL.ReferencesPlaced` (`referencesPlaced_of_admit`). -/

/-- An admitted program's parent chains all end. -/
theorem chainEnds_of_admit {program : Program} (admitted : AdmissionRegistry.admit program = none) :
    ∀ element ∈ program.elements, Laws.Flow.ChainEnds program (program.elements.length - 1) element.header.parent :=
  Laws.Admission.Scopes.membership_chainEnds (membership_of_admit admitted)

/-- An admitted program's element belongs to the process of its parent. -/
theorem children_of_admit {program : Program} (admitted : AdmissionRegistry.admit program = none) {parent : ElementId}
    {element : Element} (member : element ∈ program.children (some parent)) :
    Laws.IL.processAt program element.header.id = Laws.IL.processAt program parent :=
  Laws.Admission.Flow.processAt_child (canonical_of_admit admitted) (chainEnds_of_admit admitted)
    (Laws.IL.mem_children member) (Laws.IL.children_parent member)

/-- An admitted program's process-level elements of a called process belong to it: they name no parent, and no other
called process lists them. -/
theorem processChildren_of_admit {program : Program} (admitted : AdmissionRegistry.admit program = none)
    {process : CalledProcess} (listed : process ∈ program.processes) {element : Element}
    (member : element ∈ program.processChildren process) : Laws.IL.processAt program element.header.id = some process := by
  obtain ⟨child, inside, found⟩ := Laws.IL.mem_processChildren_found member
  have parentless := Laws.Admission.Scopes.membership_called (membership_of_admit admitted) listed inside found
  have named := Laws.IL.element?_header found
  rw [Laws.IL.processAt_element (Laws.IL.element?_self found),
    Laws.IL.processOf_top (by rw [Laws.IL.element?_self found, Option.bind_some, parentless]), named]
  exact Laws.Admission.Scopes.membership_unshared (membership_of_admit admitted) listed inside

/-- The elements on an admitted program's element's level (`Program.siblings`) belong to its process. -/
theorem siblings_of_admit {program : Program} (admitted : AdmissionRegistry.admit program = none) {element : Element}
    (member : element ∈ program.elements) {sibling : Element} (inside : sibling ∈ program.siblings element.header) :
    Laws.IL.processAt program sibling.header.id = Laws.IL.processAt program element.header.id := by
  have canonical := canonical_of_admit admitted
  have up : (program.element? element.header.id).bind (·.header.parent) = element.header.parent := by
    rw [canonical.element element member, Option.bind_some]
  rw [Laws.IL.processAt_element (canonical.element element member)]
  rcases Laws.IL.mem_siblings_cases inside with ⟨parentless, process, found, child⟩ | ⟨unlisted, child⟩
  · rw [processChildren_of_admit admitted (List.mem_of_find?_eq_some found) child,
      Laws.IL.processOf_top (up.trans parentless), found]
  · cases named : element.header.parent with
    | none =>
      rw [named] at child
      rw [Laws.Admission.Flow.processAt_root canonical child, Laws.IL.processOf_top (up.trans named), unlisted named]
    | some parent =>
      rw [named] at child
      rw [children_of_admit admitted child, ← Laws.IL.processAt_element (canonical.element element member),
        Laws.Admission.Flow.processAt_child canonical (chainEnds_of_admit admitted) member named]

/-- An admitted program's siblings name one parent: a called process's children name none. -/
theorem levelled_of_admit {program : Program} (admitted : AdmissionRegistry.admit program = none) :
    Laws.Admission.Flow.Levelled program := by
  intro element _ sibling inside
  rcases Laws.IL.mem_siblings_cases inside with ⟨parentless, process, found, child⟩ | ⟨_, child⟩
  · obtain ⟨_, listed, located⟩ := Laws.IL.mem_processChildren_found child
    exact (Laws.Admission.Scopes.membership_called (membership_of_admit admitted) (List.mem_of_find?_eq_some found) listed
      located).trans parentless.symm
  · exact Laws.IL.children_parent child

/-- **The reference premise on admitted programs.** Every program admission admits keeps its references in one
process and its identifiers unique (`Laws.IL.ReferencesPlaced`), the placement lane's model premise
(`Kernel.Proofs.Step.registered_placed`). -/
theorem referencesPlaced_of_admit {program : Program} (admitted : AdmissionRegistry.admit program = none) :
    Laws.IL.ReferencesPlaced program := by
  have references := references_of_admit admitted
  have canonical := canonical_of_admit admitted
  have ids := Laws.Admission.Flow.ids_of_references references
  exact
    { rootChildren := fun element member => by
        rw [Laws.IL.definitionAt_processAt, Laws.Admission.Flow.processAt_root canonical member, Option.map_none]
      processChildren := fun process listed element member => by
        rw [Laws.IL.definitionAt_processAt, processChildren_of_admit admitted listed member, Option.map_some]
      children := fun parent element member => by
        rw [Laws.IL.definitionAt_processAt, Laws.IL.definitionAt_processAt, children_of_admit admitted member]
      siblings := fun element member sibling inside => by
        rw [Laws.IL.definitionAt_processAt, Laws.IL.definitionAt_processAt, siblings_of_admit admitted member inside]
      boundaries := fun id host boundary found => by
        rw [Laws.IL.definitionAt_processAt, Laws.IL.definitionAt_processAt,
          Laws.Admission.Flow.boundaries_of_references references found]
      boundaryIds := Laws.Admission.Flow.boundaryIds_of_references references
      flows := fun flow member => by
        rw [Laws.IL.definitionAt_processAt, Laws.IL.definitionAt_processAt,
          Laws.Admission.Flow.flows_of_references references member]
      outgoing := fun _ _ found _ out => Laws.Admission.Flow.outgoing_of_references references found out
      boundaryOutgoing := fun _ _ _ found _ out =>
        Laws.Admission.Flow.boundaryOutgoing_of_references references found out
      defaults := fun _ _ _ _ found has named =>
        Laws.Admission.Flow.defaultFlow_of_references references (Laws.IL.element?_mem found) has named
      candidates := fun _ _ _ _ _ _ found typed kind _ chosen =>
        Laws.Admission.Flow.candidates_of_references references (Laws.IL.element?_mem found) typed kind chosen
      handlers := fun element member envelope has handler listed => by
        rw [Laws.IL.definitionAt_processAt, Laws.IL.definitionAt_processAt,
          Laws.Admission.Flow.handlers_of_references references (chainEnds_of_admit admitted) member has listed]
      ids := ⟨ids.1, ids.2.2⟩ }

/-! ## Elements nest in Scopes of their process -/

/-- **The nesting premise on admitted programs.** Every program admission admits nests each element in a Scope of the
element's process and places its top level in no called process (`Laws.IL.ILNested`), the removal bridge's model
premise (`Kernel.Proofs.Concurrency.Removal.removes_of_run`). `unscoped` holds of every element
(`Laws.Step.activity?_scope?`); it is a premise because this module may not case on `Element` (guard 1) and
`Laws.Step.Elements` holds guard 15's five importers. -/
theorem ilNested_of_admit {program : Program} (admitted : AdmissionRegistry.admit program = none)
    (unscoped : ∀ element : Element, element.activity?.isSome = true → element.scope? = none) :
    Laws.IL.ILNested program := by
  have canonical := canonical_of_admit admitted
  have ended := chainEnds_of_admit admitted
  exact
    { parentsScoped := fun _ member _ named =>
        Laws.Admission.Scopes.membership_parent (membership_of_admit admitted) member named
      processes := fun _ element parent _ found named parentFound => by
        rw [← Laws.IL.processAt_element (Laws.IL.element?_self found), ← Laws.IL.processAt_element parentFound]
        exact Laws.Admission.Flow.processAt_child canonical ended (Laws.IL.element?_mem found) named
      tops := fun top member _ found => by
        rw [← Laws.IL.processAt_element found]
        exact Laws.Admission.Flow.processAt_root canonical member
      activityUnscoped := unscoped }

/-! ## What an element's own check enforces

The premise `envelopes` of these laws holds of every element (`Laws.Step.envelope?_some`); it is a premise because this
module may not case on `Element` (guard 1) and `Laws.Step.Elements` holds guard 15's five importers. -/

/-- An admitted program passed every element's own check. -/
theorem element_of_admit {program : Program} (admitted : AdmissionRegistry.admit program = none) {element : Element}
    (member : element ∈ program.elements) :
    AdmissionRegistry.element program (program.elements.filter (reading program).compensates) element = none := by
  have passed := findings_nil_of_admit admitted .elements (by simp [Check.sequence])
  simp only [Check.findings, located, List.filterMap_eq_nil_iff, Option.map_eq_none_iff] at passed
  exact passed element member

/-- Every element of an admitted program passed its origin's check, which comes before its kind's. -/
theorem origin_of_admit {program : Program} (admitted : AdmissionRegistry.admit program = none) {element : Element}
    (member : element ∈ program.elements) : Admission.Data.origin program element.header = none := by
  have passed := element_of_admit admitted member
  simp only [AdmissionRegistry.element, Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_none_iff] at passed
  exact passed.1

/-- **The authored identifier premise on admitted programs.** Two elements of an admitted program, of processes with
one definition and with one authored identifier, are one element (`element.origin.sourceId`, with identifiers distinct,
`il.reference`): `Kernel.Proofs.Former.PublicIdsApart`, which `Kernel.Proofs.Former.CalledIdentityUnique` takes. -/
theorem publicIdsApart_of_admit {program : Program} (admitted : AdmissionRegistry.admit program = none) :
    ∀ first ∈ program.elements, ∀ second ∈ program.elements,
      (program.processOf first.header).map (·.definition) = (program.processOf second.header).map (·.definition) →
      first.header.origin.sourceId = second.header.origin.sourceId → first.header.id = second.header.id :=
  fun _ firstMember _ secondMember process source => Laws.Admission.Data.origin_apart
    (origin_of_admit admitted firstMember) (origin_of_admit admitted secondMember) process source

/-- An element that passed its own check passed its asynchronous continuations' (`Admission.Work.deferredContinuation`). -/
theorem deferred_of_element {program : Program} {throws : List Element} {element : Element}
    (passed : AdmissionRegistry.element program throws element = none) :
    Admission.Work.deferredContinuation program.options.branchSchedule (eventSite program element) element = none := by
  simp only [AdmissionRegistry.element, Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_none_iff] at passed
  exact passed.2.2.2.1

/-- How an Event's IL view reads its marks: no envelope, each mark a job, and begun without a flow exactly where none
arrives. `Laws.Step.marks_of_event` proves it; it splits an `Element`, which only `Kernel.Step`'s laws may, and guard 15
keeps this module from importing `Laws.Step.Elements`, so the admission laws below take it as a premise. -/
@[expose] def EventMarksRead : Prop :=
  ∀ {element : Element} {header : Header} {payload : EventPayload}, element.event? = some (header, payload) →
    element.envelope? = none ∧ element.jobBefore = payload.envelope.asyncBefore ∧
      element.jobAfter = payload.envelope.asyncAfter ∧ element.beginsImplicitly = element.incoming.isEmpty

/-- **Every Event mark stands a job, on admitted programs.** Under every profile no intermediate or End Event of an
admitted program carries a mark no job stands for (`Laws.State.EventsMarkedByJobs`): `Admission.Work.deferredPosition`
refuses every Event mark whose job cannot stand, an implicitly begun Event's `asyncBefore` among them. -/
theorem eventsMarkedByJobs_of_admit {program : Program} (admitted : AdmissionRegistry.admit program = none)
    (read : EventMarksRead) : Laws.State.EventsMarkedByJobs program := fun {_ element _ _} found evented => by
  have passed := deferred_of_element (element_of_admit admitted (Laws.IL.element?_mem found))
  obtain ⟨_, positioned⟩ := Laws.Admission.Work.deferredPosition_of_any passed
  exact Laws.Admission.Work.eventMarked_of_deferredPosition positioned evented (read evented)

/-- **The crossing premise on admitted programs** (root decision OD-1, 2026-12-09). Under `orderInvariant` an admitted
program carries no `asyncBefore` or `asyncAfter` mark no job stands for (DC8's positions, an effect host's `asyncBefore`
and a compensation handler's marks, `Admission.Work.deferredPosition`): `Laws.State.Unmarked`, so no input crosses a
transaction boundary (`Laws.State.crossed_unmarked`) and `Step.deferred` and `Ctx.recordedIssuer` read no run order
there (T53). -/
theorem unmarked_of_admit {program : Program} (admitted : AdmissionRegistry.admit program = none)
    (invariant : program.options.branchSchedule = .orderInvariant) (read : EventMarksRead) :
    Laws.State.Unmarked program := by
  refine ⟨fun {_ element _} found enveloped => ?_, eventsMarkedByJobs_of_admit admitted read⟩
  have passed := deferred_of_element (element_of_admit admitted (Laws.IL.element?_mem found))
  rw [invariant] at passed
  exact Laws.Admission.Work.unmarked_of_deferredPosition
    (Laws.Admission.Work.deferredPosition_of_continuation passed) enveloped

/-- **No crossed mark but an effect host's, on admitted programs** (root decision 2026-12-10, CIB-LIM-0139). Under every
profile an admitted program carries no mark no job stands for but an effect host's `asyncBefore`, its own or its loop's
(`Laws.State.EffectHostMarked`), so no key carries an `asyncAfter` mark and a key carrying an `asyncBefore` mark is an
effect host's occurrence (`Laws.State.boundaryMarks_effectHostMarked`): the input that crosses it runs only the effect's
wait past it, which stands for CIB's job (CIB-EXT-0001), and no crossed segment of other work exists to meet the rest of
the closure. The `declarationDepthFirst` analogue of `unmarked_of_admit`. -/
theorem effectHostMarked_of_admit {program : Program} (admitted : AdmissionRegistry.admit program = none)
    (read : EventMarksRead) : Laws.State.EffectHostMarked program := by
  refine ⟨fun {_ element _} found enveloped handler => ?_, eventsMarkedByJobs_of_admit admitted read⟩
  have passed := deferred_of_element (element_of_admit admitted (Laws.IL.element?_mem found))
  obtain ⟨_, positioned⟩ := Laws.Admission.Work.deferredPosition_of_any passed
  exact Laws.Admission.Work.effectHostMarked_of_deferredPosition positioned enveloped handler

/-! Each lemma below names one check of an element's own; it alone reads where the check sits among the others, so a
reordering breaks one lemma rather than every proof that reads the check. -/

/-- An Activity that passed its own check passed its work's (`Admission.Work.activity`). -/
theorem work_of_activity {program : Program} {throws : List Element} {header : Header} {payload : ActivityPayload}
    (passed : AdmissionRegistry.element program throws (.activity header payload) = none) :
    Admission.Work.activity program header payload (Admission.Data.loopAt (site program (some header.id))) = none := by
  simp only [AdmissionRegistry.element, AdmissionRegistry.kindChecks, Option.orElse_eq_orElse, Option.orElse_eq_or,
    Option.or_eq_none_iff] at passed
  simp only [passed]

/-- **An admitted Call begins its called process at a None Start Event.** The process a Call element's selector binds
holds the start `Feature.Work.Call.invoke` begins (`Program.calledStart?`), so its `called-process-without-none-start`
failure is unreachable from an admitted program's Call (`work.call.calledWithoutNoneStart`). -/
theorem calledStart_of_admit {program : Program} (admitted : AdmissionRegistry.admit program = none) {header : Header}
    {payload : ActivityPayload} (member : Element.activity header payload ∈ program.elements) {work : CallWork}
    (isCall : payload.work = .call work) {process : CalledProcess}
    (bound : program.calledProcessFor program.options.calledElementResolution (program.caller header) work = [process]) :
    (program.calledStart? process).isSome :=
  Laws.Admission.Work.calledStart_of_activity (work_of_activity (element_of_admit admitted member)) isCall bound

/-- An Activity that passed its own check passed its loop's (`Admission.MultiInstance.activityLoop`). -/
theorem loop_of_activity {program : Program} {throws : List Element} {header : Header} {payload : ActivityPayload}
    (passed : AdmissionRegistry.element program throws (.activity header payload) = none) :
    payload.envelope.multiInstance.bind
      (Admission.MultiInstance.activityLoop program.options Admission.Data.loopExpression Admission.Data.loopCardinality
        (Admission.Work.instanceBody payload.work) payload.envelope) = none := by
  simp only [AdmissionRegistry.element, AdmissionRegistry.kindChecks, Option.orElse_eq_orElse, Option.orElse_eq_or,
    Option.or_eq_none_iff] at passed
  simp only [passed]

/-- **A looping Activity of an admitted program has no input mapping of its own under `orderInvariant`**, whose one loop binding is
the standards one (`standards_of_admit`). -/
theorem loopInputs_of_admit {program : Program} (admitted : AdmissionRegistry.admit program = none)
    (invariant : program.options.branchSchedule = .orderInvariant) {header : Header} {payload : ActivityPayload}
    (member : .activity header payload ∈ program.elements) (loops : payload.envelope.multiInstance.isSome = true) :
    payload.envelope.inputs = [] := by
  obtain ⟨loop, has⟩ := Option.isSome_iff_exists.mp loops
  have passed := loop_of_activity (element_of_admit admitted member)
  rw [has, Option.bind_some] at passed
  exact Laws.Admission.MultiInstance.inputs_of_activityLoop passed
    (by rw [standards_of_admit admitted invariant]; exact standards_loopBinding _)

/-- An Activity that passed its own check passed its boundaries' (`Admission.Subscriptions.boundaries`), as a host that
is no Transaction. -/
theorem boundaries_of_activity {program : Program} {throws : List Element} {header : Header} {payload : ActivityPayload}
    (passed : AdmissionRegistry.element program throws (.activity header payload) = none) :
    Admission.Subscriptions.boundaries program.options (subscriptionReading program header.parent)
      { transaction := false, escalation := payload.work.isUser || payload.work.call?.isSome }
      payload.envelope.boundaries = none := by
  simp only [AdmissionRegistry.element, AdmissionRegistry.kindChecks, Option.orElse_eq_orElse, Option.orElse_eq_or,
    Option.or_eq_none_iff] at passed
  simp only [passed]

/-- A Scope that passed its own check passed its loop's, whose instance submits no output data item (PC-MI-10). -/
theorem loop_of_scope {program : Program} {throws : List Element} {header : Header} {payload : ScopePayload}
    (passed : AdmissionRegistry.element program throws (.scope header payload) = none) :
    payload.envelope.multiInstance.bind
      (Admission.MultiInstance.activityLoop program.options Admission.Data.loopExpression Admission.Data.loopCardinality
        (some false) payload.envelope) = none := by
  simp only [AdmissionRegistry.element, AdmissionRegistry.kindChecks, Option.orElse_eq_orElse, Option.orElse_eq_or,
    Option.or_eq_none_iff] at passed
  simp only [passed]

/-- **What a Data Input Association of an admitted Scope reads under `orderInvariant`**: a variable, or a source that needs none. -/
theorem scopeAssociation_of_admit {program : Program} (admitted : AdmissionRegistry.admit program = none)
    (invariant : program.options.branchSchedule = .orderInvariant) {header : Header} {payload : ScopePayload}
    (member : Element.scope header payload ∈ program.elements) {mapping : Mapping} (inside : mapping ∈ payload.envelope.inputs)
    (associates : mapping.dialect = .dataAssociation) : ∃ body, mapping.source = .expression body ∧
      ((∃ name, body = .variable name) ∨ (∃ condition, body = .simpleBoolean condition) ∨ ∃ value, body = .literal value) := by
  have passed := element_of_admit admitted member
  simp only [AdmissionRegistry.element, AdmissionRegistry.kindChecks, AdmissionRegistry.envelopeData, Option.orElse_eq_orElse,
    Option.orElse_eq_or, Option.or_eq_none_iff] at passed
  have simple : program.options.evaluator = .simpleBoolean := by rw [standards_of_admit admitted invariant]; exact standards_evaluator _
  exact Laws.Admission.Data.association_of_envelope simple passed.2.2.1.1.2 inside associates

/-- A Scope that passed its own check passed its boundaries', as a host that is a Transaction exactly when its kind
is. -/
theorem boundaries_of_scope {program : Program} {throws : List Element} {header : Header} {payload : ScopePayload}
    (passed : AdmissionRegistry.element program throws (.scope header payload) = none) :
    Admission.Subscriptions.boundaries program.options (subscriptionReading program header.parent)
      { transaction := Admission.Scopes.isTransaction payload, escalation := true } payload.envelope.boundaries = none := by
  simp only [AdmissionRegistry.element, AdmissionRegistry.kindChecks, Option.orElse_eq_orElse, Option.orElse_eq_or,
    Option.or_eq_none_iff] at passed
  simp only [passed]

/-- An Event Sub-Process that passed its own check passed the comparison of its kind's start with its start Events'. -/
theorem startEvent_of_scope {program : Program} {throws : List Element} {header : Header} {payload : ScopePayload}
    (passed : AdmissionRegistry.element program throws (.scope header payload) = none) {start : Subscription}
    {declared : Bool} (kind : payload.kind = .eventSubProcess start declared) :
    Admission.Subscriptions.eventSubProcessStartEvent (nestedStart program) start
      ((program.children (some header.id)).filterMap nestedStart?) = none := by
  have read := Laws.Admission.Scopes.eventSubProcess?_of_kind kind
  simp only [AdmissionRegistry.element, AdmissionRegistry.kindChecks, eventSubProcessReading?, read, Option.map_some,
    Option.bind_some, Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_none_iff] at passed
  simp only [passed]

/-- A start Event that passed its own check passed its trigger's. -/
theorem start_of_start {program : Program} {throws : List Element} {header : Header} {payload : StartPayload}
    (passed : AdmissionRegistry.element program throws (.start header payload) = none) {subscription : Subscription}
    (has : payload.subscription = some subscription) :
    Admission.Subscriptions.start program.options (subscriptionReading program (some header.id)) header.parent.isSome
      subscription = none := by
  simp only [AdmissionRegistry.element, AdmissionRegistry.kindChecks, has, Option.bind_some, Option.orElse_eq_orElse,
    Option.orElse_eq_or, Option.or_eq_none_iff] at passed
  simp only [passed]

/-- **What admission says of an Event Sub-Process's start Event it says of the copy its kind carries, which the run reads**
(`scope.eventSubProcess.startDiffers`). The premises hold of every element and kind (`Laws.Step.scope?_some`,
`Laws.Step.start?_some`, `Laws.Scopes.eventSubProcess_of_start?`); they are premises because this module may case on
neither (guard 1). -/
theorem start_of_kind {program : Program} (admitted : AdmissionRegistry.admit program = none)
    (scopes : ∀ {element : Element} {header : Header} {payload : ScopePayload},
      element.scope? = some (header, payload) → element = .scope header payload)
    (starts : ∀ {element : Element} {header : Header} {payload : StartPayload},
      element.start? = some (header, payload) → element = .start header payload)
    (kinds : ∀ {kind : ScopeKind} {start : Subscription}, kind.start? = some start →
      ∃ interrupting, kind = .eventSubProcess start interrupting) {element : Element} (member : element ∈ program.elements)
    {header : Header} {payload : ScopePayload} {start : Subscription} (typed : element.scope? = some (header, payload))
    (started : payload.kind.start? = some start) : ∃ id, nestedStart program id start = none := by
  have passed := element_of_admit admitted member
  rw [scopes typed] at passed
  obtain ⟨declared, kind⟩ := kinds started
  refine Laws.Admission.Subscriptions.start_of_eventSubProcessStartEvent (startEvent_of_scope passed kind) fun entry listed => ?_
  obtain ⟨child, inChildren, read⟩ := List.mem_filterMap.mp listed
  cases typedChild : child.start? with
  | none => simp [nestedStart?, typedChild] at read
  | some pair =>
    obtain ⟨childHeader, childPayload⟩ := pair
    simp only [nestedStart?, typedChild, Option.bind_some, Option.map_eq_some_iff] at read
    obtain ⟨subscription, has, rfl⟩ := read
    have childPassed := element_of_admit admitted (Laws.IL.mem_children inChildren)
    rw [starts typedChild] at childPassed
    have checked := start_of_start childPassed has
    have named := Laws.IL.children_parent inChildren
    rw [starts typedChild, Laws.IL.header_start] at named
    rw [named] at checked
    exact checked

/-- An admitted program's loop passed `Admission.MultiInstance.activityLoop` under the program's options, on its
element's envelope, for work an instance may do (`activity.multiInstanceBody`). -/
theorem loop_of_admit {program : Program} (admitted : AdmissionRegistry.admit program = none)
    (envelopes : ∀ {element : Element} {envelope : Envelope}, element.envelope? = some envelope →
      (∃ header payload, element = .activity header payload ∧ payload.envelope = envelope) ∨
        ∃ header payload, element = .scope header payload ∧ payload.envelope = envelope)
    {element : Element} (member : element ∈ program.elements) {envelope : Envelope}
    (has : element.envelope? = some envelope) {loop : MultiInstance} (looped : envelope.multiInstance = some loop) :
    ∃ juel cardinality submits,
      Admission.MultiInstance.activityLoop program.options juel cardinality (some submits) envelope loop = none := by
  have passed := element_of_admit admitted member
  rcases envelopes has with ⟨header, payload, same, enveloped⟩ | ⟨header, payload, same, enveloped⟩ <;>
    subst same enveloped
  · have checked := loop_of_activity passed
    simp only [looped, Option.bind_some] at checked
    obtain ⟨submits, body⟩ := Option.isSome_iff_exists.mp
      (Laws.Admission.Work.instanceBody_of_activity (work_of_activity passed) (Option.isSome_iff_exists.mpr ⟨_, looped⟩))
    rw [body] at checked
    exact ⟨_, _, _, checked⟩
  · have checked := loop_of_scope passed
    simp only [looped, Option.bind_some] at checked
    exact ⟨_, _, _, checked⟩

/-- **The item premise on admitted programs.** Under `MultiInstanceCounters.cibLocals` no loop of an admitted program
names an item `loopCounter` (`multiInstance.itemNamedLikeCounter`): `Kernel.Proofs.MultiInstance.ItemApart` of every
loop (`Laws.MultiInstance.LoopOf`), which `Kernel.Proofs.MultiInstance.CountersEntered` takes. -/
theorem itemApart_of_admit {program : Program} (admitted : AdmissionRegistry.admit program = none)
    (envelopes : ∀ {element : Element} {envelope : Envelope}, element.envelope? = some envelope →
      (∃ header payload, element = .activity header payload ∧ payload.envelope = envelope) ∨
        ∃ header payload, element = .scope header payload ∧ payload.envelope = envelope)
    (counters : program.options.multiInstanceCounters = .cibLocals) :
    ∀ element loop, ((program.element? element).bind (·.envelope?)).bind (·.multiInstance) = some loop →
      loop.inputDataItem ≠ some "loopCounter" ∧ loop.inputDataItemName ≠ some "loopCounter" ∧
        loop.elementVariable ≠ some "loopCounter" := by
  intro id loop looped
  cases found : program.element? id with
  | none => simp [found] at looped
  | some element =>
    cases has : element.envelope? with
    | none => simp [found, has] at looped
    | some envelope =>
      simp only [found, has, Option.bind_some] at looped
      obtain ⟨_, _, _, passed⟩ := loop_of_admit admitted envelopes (Laws.IL.element?_mem found) has looped
      exact Laws.Admission.MultiInstance.itemApart_of_activityLoop passed counters

/-- **The output premise on admitted programs.** Under `MultiInstanceOutputs.aggregates` every loop of an admitted program
with an output collection names its output data item (`multiInstance.outputDataItem`, `multiInstance.instanceResult`):
`Kernel.Proofs.MultiInstance.OutputsNamed` of every loop (`Laws.MultiInstance.LoopOf`), which
`Kernel.Proofs.MultiInstance.CollectsOnCompletion` takes. -/
theorem outputsNamed_of_admit {program : Program} (admitted : AdmissionRegistry.admit program = none)
    (envelopes : ∀ {element : Element} {envelope : Envelope}, element.envelope? = some envelope →
      (∃ header payload, element = .activity header payload ∧ payload.envelope = envelope) ∨
        ∃ header payload, element = .scope header payload ∧ payload.envelope = envelope) :
    ∀ element loop, ((program.element? element).bind (·.envelope?)).bind (·.multiInstance) = some loop →
      program.options.multiInstanceOutputs = .aggregates → loop.outputCollection.isSome → loop.outputDataItem.isSome := by
  intro id loop looped aggregates collection
  cases found : program.element? id with
  | none => simp [found] at looped
  | some element =>
    cases has : element.envelope? with
    | none => simp [found, has] at looped
    | some envelope =>
      simp only [found, has, Option.bind_some] at looped
      obtain ⟨_, _, _, passed⟩ := loop_of_admit admitted envelopes (Laws.IL.element?_mem found) has looped
      exact Laws.Admission.MultiInstance.outputsNamed_of_activityLoop passed aggregates collection

/-- Every Cancel boundary of an admitted program interrupts and hangs on a Transaction (`boundary.cancel.host`,
`boundary.cancel.nonInterrupting`): the boundary half of `Kernel.Proofs.Compensation.CancelCatchers`. -/
theorem cancelBoundaries_of_admit {program : Program} (admitted : AdmissionRegistry.admit program = none)
    (envelopes : ∀ {element : Element} {envelope : Envelope}, element.envelope? = some envelope →
      (∃ header payload, element = .activity header payload ∧ payload.envelope = envelope) ∨
        ∃ header payload, element = .scope header payload ∧ payload.envelope = envelope) :
    ∀ host ∈ program.elements, ∀ envelope, host.envelope? = some envelope → ∀ boundary ∈ envelope.boundaries,
      boundary.subscription.trigger = .cancel → boundary.interrupting = true ∧
        ∃ header payload transaction, host.scope? = some (header, payload) ∧ payload.kind = .transaction transaction := by
  intro host member envelope has boundary listed cancel
  have passed := element_of_admit admitted member
  rcases envelopes has with ⟨header, payload, same, enveloped⟩ | ⟨header, payload, same, enveloped⟩ <;>
    subst same enveloped
  · -- An Activity's boundaries hang on no Transaction.
    exact absurd (Laws.Admission.Subscriptions.cancel_of_boundaries (boundaries_of_activity passed) listed cancel).1
      Bool.false_ne_true
  · obtain ⟨transaction, interrupting⟩ :=
      Laws.Admission.Subscriptions.cancel_of_boundaries (boundaries_of_scope passed) listed cancel
    obtain ⟨record, kind⟩ := Laws.Admission.Scopes.transaction_of_isTransaction transaction
    exact ⟨interrupting, header, payload, record, Laws.IL.scope?_scope header payload, kind⟩

/-- No Event Sub-Process of an admitted program starts on Cancel: the start half of
`Kernel.Proofs.Compensation.CancelCatchers`. `start.cancel` refuses a Cancel on every start Event, and the kind's start,
which the run reads, is admitted as one of its start Events is (`start_of_kind`). The premises hold of every element and kind (`Laws.Step.scope?_some`,
`Laws.Step.start?_some`, `Laws.Scopes.eventSubProcess_of_start?`); they are premises because this module may case on
neither (guard 1). -/
theorem cancelStarts_of_admit {program : Program} (admitted : AdmissionRegistry.admit program = none)
    (scopes : ∀ {element : Element} {header : Header} {payload : ScopePayload},
      element.scope? = some (header, payload) → element = .scope header payload)
    (starts : ∀ {element : Element} {header : Header} {payload : StartPayload},
      element.start? = some (header, payload) → element = .start header payload)
    (kinds : ∀ {kind : ScopeKind} {start : Subscription}, kind.start? = some start →
      ∃ interrupting, kind = .eventSubProcess start interrupting) :
    ∀ element ∈ program.elements, ∀ header payload start, element.scope? = some (header, payload) →
      payload.kind.start? = some start → start.trigger ≠ .cancel := by
  intro element member header payload start typed started
  obtain ⟨_, passed⟩ := start_of_kind admitted scopes starts kinds member typed started
  exact Laws.Admission.Subscriptions.uncancelled_of_start passed

/-- A catch Event that passed its own check passed its subscription's. -/
theorem catch_of_event {program : Program} {throws : List Element} {header : Header} {payload : EventPayload}
    (passed : AdmissionRegistry.element program throws (.event header payload) = none) {subscription : Subscription}
    (role : payload.role = .catch subscription) : Admission.Subscriptions.catchEvent program.options
      (subscriptionReading program (some header.id)) subscription = none := by
  simp only [AdmissionRegistry.element, AdmissionRegistry.kindChecks, role, Option.orElse_eq_orElse, Option.orElse_eq_or,
    Option.or_eq_none_iff] at passed
  simp only [passed]

/-- **Every subscription the run reads is one admission read** (`Laws.Admission.Subscriptions.Read`): a boundary's, a catch
Event's and an Event Sub-Process start's, as the kind carries it. The premises are `cancelStarts_of_admit`'s and
`cancelBoundaries_of_admit`'s, and hold of every element and kind. -/
theorem read_of_admit {program : Program} (admitted : AdmissionRegistry.admit program = none)
    (envelopes : ∀ {element : Element} {envelope : Envelope}, element.envelope? = some envelope →
      (∃ header payload, element = .activity header payload ∧ payload.envelope = envelope) ∨
        ∃ header payload, element = .scope header payload ∧ payload.envelope = envelope)
    (events : ∀ {element : Element} {header : Header} {payload : EventPayload},
      element.event? = some (header, payload) → element = .event header payload)
    (catches : ∀ {payload : EventPayload} {subscription : Subscription}, payload.catch? = some subscription → payload.role = .catch subscription)
    (scopes : ∀ {element : Element} {header : Header} {payload : ScopePayload},
      element.scope? = some (header, payload) → element = .scope header payload)
    (starts : ∀ {element : Element} {header : Header} {payload : StartPayload},
      element.start? = some (header, payload) → element = .start header payload)
    (kinds : ∀ {kind : ScopeKind} {start : Subscription}, kind.start? = some start →
      ∃ interrupting, kind = .eventSubProcess start interrupting) {element : Element} (member : element ∈ program.elements) :
    (∀ envelope, element.envelope? = some envelope → ∀ boundary ∈ envelope.boundaries,
      Laws.Admission.Subscriptions.Read program.options boundary.subscription) ∧
    (∀ header payload subscription, element.event? = some (header, payload) → payload.catch? = some subscription →
      Laws.Admission.Subscriptions.Read program.options subscription) ∧
    ∀ header payload start, element.scope? = some (header, payload) → payload.kind.start? = some start →
      Laws.Admission.Subscriptions.Read program.options start := by
  have passed := element_of_admit admitted member
  refine ⟨fun envelope has boundary listed => ?_, fun header payload subscription typed caught => ?_, fun header payload start typed started => ?_⟩
  · rcases envelopes has with ⟨header, payload, same, enveloped⟩ | ⟨header, payload, same, enveloped⟩ <;> subst same enveloped
    · exact Laws.Admission.Subscriptions.read_of_boundaries (boundaries_of_activity passed) listed
    · exact Laws.Admission.Subscriptions.read_of_boundaries (boundaries_of_scope passed) listed
  · rw [events typed] at passed
    exact Laws.Admission.Subscriptions.read_of_catchEvent (catch_of_event passed (catches caught))
  · obtain ⟨_, checked⟩ := start_of_kind admitted scopes starts kinds member typed started
    exact Laws.Admission.Subscriptions.read_of_start checked

/-- **No boundary of an admitted program stands as its job** (`job.asynchronous.boundary`). -/
theorem boundaryMarks_of_admit {program : Program} (admitted : AdmissionRegistry.admit program = none) {element : Element}
    (member : element ∈ program.elements) {envelope : Envelope} (enveloped : element.envelope? = some envelope) :
    ∀ entry ∈ envelope.boundaries, entry.envelope.asyncBefore = false :=
  have ⟨_, positioned⟩ := Laws.Admission.Work.deferredPosition_of_any (deferred_of_element (element_of_admit admitted member))
  Laws.Admission.Work.boundaryMarks_of_deferredPosition positioned enveloped

/-- **No Terminate End of an admitted program stands behind its job** (`job.asynchronous.event`). -/
theorem unterminated_of_admit {program : Program} (admitted : AdmissionRegistry.admit program = none) (read : EventMarksRead)
    {element : Element} (member : element ∈ program.elements) (stands : element.jobBefore = true) {header : Header}
    {payload : EventPayload} (evented : element.event? = some (header, payload)) : payload.throw? ≠ some .terminate := fun ends => by
  obtain ⟨_, positioned⟩ := Laws.Admission.Work.deferredPosition_of_any (deferred_of_element (element_of_admit admitted member))
  have quiet := Laws.Admission.Work.unended_of_deferredPosition positioned evented ⟨(read evented).1, (read evented).2.1⟩ stands
  simp only [eventSite, evented, ends, Option.map_some, Option.any_some, Laws.Admission.Propagation.throwReading_terminate] at quiet
  cases quiet

/-- **No called process's start stands as its job** (`job.asynchronous.calledStart`). -/
theorem calledUnstood_of_admit {program : Program} (admitted : AdmissionRegistry.admit program = none) {process : CalledProcess}
    (listed : process ∈ program.processes) {header : Header} {payload : StartPayload}
    (member : Element.start header payload ∈ program.elements) (parentless : header.parent = none)
    (belongs : header.id ∈ process.children) : payload.envelope.asyncBefore = false := by
  have passed := element_of_admit admitted member
  have called := Laws.IL.inCalledProcess_of listed belongs
  simp only [AdmissionRegistry.element, AdmissionRegistry.kindChecks, parentless, called, Option.isNone_none, Bool.and_self,
    Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_none_iff] at passed
  obtain ⟨-, -, ⟨-, -, -, -, enveloped, -⟩, -⟩ := passed
  exact Laws.Admission.Work.unstood_of_eventEnvelope enveloped

/-- **No Activity of an admitted `orderInvariant` program does Script work, and no external task's error definition has an
expression** (`work.script`, `work.service.externalErrorDefinition.expression`). -/
theorem work_of_admit {program : Program} (admitted : AdmissionRegistry.admit program = none)
    (invariant : program.options.branchSchedule = .orderInvariant) {header : Header} {payload : ActivityPayload}
    (member : Element.activity header payload ∈ program.elements) :
    (∀ work, payload.work ≠ .script work) ∧ ∀ work, payload.work = .service work → ∀ declared, work.declared = some declared →
      ∀ definition ∈ declared.errorDefinitions, definition.expression = none :=
  have passed := work_of_activity (element_of_admit admitted member)
  ⟨Laws.Admission.Work.unscripted_of_activity passed (by rw [standards_of_admit admitted invariant]; exact standards_scriptTask _),
    fun _ isService _ has => Laws.Admission.Work.undefined_of_activity passed
      (by rw [standards_of_admit admitted invariant]; exact standards_evaluator _) isService has⟩

/-- **No User Task of an admitted program has properties** (`work.user.property`): an Activity's entry writes nothing. -/
theorem unpropertied_of_admit {program : Program} (admitted : AdmissionRegistry.admit program = none) {header : Header}
    {payload : ActivityPayload} (member : Element.activity header payload ∈ program.elements) {task : UserWork}
    (isUser : payload.work = .user task) : task.properties = [] :=
  Laws.Admission.Work.unpropertied_of_activity (work_of_activity (element_of_admit admitted member)) isUser

/-- `Laws.Flow.Interrupts` is admission's reading of an Event Sub-Process's interruption, through the flag's admission
owner (`Admission.Scopes.eventSubProcess?`) and `startInterrupts`. It lives here because only this module's cone holds
both admission modules: the raw-flag scan admits the law's restatement over the IL only while this bridge names that
owner (`scripts/kernel-effects.lean`, KD7). -/
theorem interrupts_iff_startInterrupts {element : Element} :
    Laws.Flow.Interrupts element ↔ ∃ header payload start declared, element.scope? = some (header, payload) ∧
      Admission.Scopes.eventSubProcess? payload = some (start, declared) ∧
      Admission.Subscriptions.startInterrupts start declared = true := by
  simp only [Laws.Flow.Interrupts, Laws.Admission.Subscriptions.startInterrupts_iff,
    Laws.Admission.Scopes.eventSubProcess?_eq_some]

/-- **Every admitted instance mark stands a job** (R-01). In an admitted program, whatever its schedule, an element whose
loop is marked `asyncBefore` stages its instances behind their own jobs (`Program.stagesInstances`) or hosts an effect,
whose wait stands for each instance's job (CIB-EXT-0001): admission's arm, the staging and `boundaryMarks` read the one
predicate `Element.instanceStanding`. -/
theorem stagesInstances_or_effectHost_of_admit {program : Program} (admitted : AdmissionRegistry.admit program = none)
    {id : ElementId} {element : Element} (found : program.element? id = some element)
    (looping : (element.envelope?.bind (·.multiInstance)).any (·.asyncBefore) = true) :
    program.stagesInstances id = true ∨ element.effectHost = true := by
  have passed := deferred_of_element (element_of_admit admitted (Laws.IL.element?_mem found))
  obtain ⟨_, positioned⟩ := Laws.Admission.Work.deferredPosition_of_any passed
  cases looped : element.envelope?.bind (·.multiInstance) with
  | none => simp [looped] at looping
  | some loop =>
    simp only [looped, Option.any_some] at looping
    rcases Laws.Admission.Work.instanceStanding_or_effectHost_of_deferredPosition positioned (by simp [looped, looping])
      with standing | host
    · exact Or.inl (by simp [Laws.IL.stagesInstances_of_loop found looped, standing, looping])
    · exact Or.inr host

/-- **No admitted instance `asyncAfter` keeps an Event Sub-Process waiting** (R-04). In an admitted program, whatever its
schedule, an element whose loop is marked `asyncAfter` holds no Event Sub-Process among its children: the instance's
job, not its completion, destroys CIB's scope execution with the Event Sub-Process's start subscriptions and Timer
jobs, which the kernel closes at the completion (`Admission.Work.deferredPosition`, `instanceEventSubProcess`). -/
theorem eventSubProcessesHeld_of_admit {program : Program} (admitted : AdmissionRegistry.admit program = none)
    {id : ElementId} {element : Element} (found : program.element? id = some element)
    (looping : (element.envelope?.bind (·.multiInstance)).any (·.asyncAfter) = true) :
    (eventSite program element).eventSubProcesses = false := by
  have passed := deferred_of_element (element_of_admit admitted (Laws.IL.element?_mem found))
  obtain ⟨_, positioned⟩ := Laws.Admission.Work.deferredPosition_of_any passed
  exact Laws.Admission.Work.eventSubProcessesHeld_of_deferredPosition positioned looping

/-! ## What a checked closure covers -/

/-- Admission's readings are exact where a removal turns on what does not hold (`Laws.Admission.Flow.Exact`): the Errors
a run raises, what a catch takes and which loops begin a next instance. -/
theorem exact (program : Program) : Laws.Admission.Flow.Exact (reading program) program where
  thrown := by
    rintro element record ⟨header, payload, has, throws⟩
    simp only [reading, has, Option.bind_some, throws, Option.map_some, Laws.Admission.Propagation.throwReading_errorCode,
      Option.orElse_eq_orElse, Option.orElse_eq_or, Option.some_or]
  work := by
    rintro element work ⟨header, payload, has, rfl⟩ kind
    have quiet : element.event? = none := by
      cases event : element.event? with
      | none => rfl
      | some _ => rw [Laws.Step.event?_activity? (Option.isSome_iff_exists.mpr ⟨_, event⟩)] at has; cases has
    have raises := Laws.Admission.Work.traits_raises (kind.imp id .inl)
    simp only [reading, quiet, Option.bind_none, has, Option.map_some, Option.any_some, raises, ite_true,
      Option.orElse_eq_orElse, Option.orElse_eq_or, Option.none_or]
  catches _ _ := Laws.Admission.Subscriptions.catchesError_of
  next := by
    intro element next
    obtain ⟨loop, looped, next⟩ := (Option.any_eq_true _ _).mp next
    exact ⟨loop, looped, Laws.Admission.MultiInstance.of_beginsNext next⟩
  interrupts := by
    intro element interrupting
    obtain ⟨⟨header, payload⟩, has, read⟩ := (Option.any_eq_true _ _).mp interrupting
    obtain ⟨_, made, read⟩ := (Option.any_eq_true _ _).mp read
    obtain ⟨⟨start, declared⟩, kind, rfl⟩ := Option.map_eq_some_iff.mp made
    exact interrupts_iff_startInterrupts.mpr ⟨header, payload, start, ⟨declared, has, kind, read⟩⟩
  mayRunNone := by
    intro element none
    obtain ⟨loop, looped, none⟩ := (Option.any_eq_true _ _).mp none
    exact ⟨loop, looped, Laws.Admission.MultiInstance.of_mayRunNone none⟩
  escalates := by
    rintro element ⟨record, header, payload, has, throws⟩
    simp only [reading, has, Option.bind_some, throws, Option.map_some, Option.any_some,
      Laws.Admission.Propagation.throwReading_escalates]

/-- **An admitted program gives the walk's account all it reads** (`Laws.Admission.Flow.Grounded`), so
`Laws.Admission.Flow.checkedWalk_covers` holds of every closure admission compares. `headed`
holds of every element (`Laws.Step.scope?_header`); it is a premise for the reason above. -/
theorem grounded_of_admit {program : Program} (admitted : AdmissionRegistry.admit program = none)
    (headed : Laws.Admission.Flow.ScopesHeaded program) :
    Laws.Admission.Flow.Grounded (reading program) program where
  canonical := canonical_of_admit admitted
  faithful := faithful program
  errors := exact program
  headed := headed
  ended := chainEnds_of_admit admitted

/-! ## Order invariance, by mechanism

Each clause of `Laws.Flow.Apart` an admitted program satisfies, under `BranchSchedule.orderInvariant`, the one schedule it
speaks of. -/

/-- An admitted program's flows passed `concurrentBranches`. -/
theorem branches_of_admit {program : Program} (admitted : AdmissionRegistry.admit program = none) {entry : Flow}
    (member : entry ∈ program.flows) :
    Admission.Flow.Concurrency.concurrentBranches (reading program) program entry = none := by
  have passed := findings_nil_of_admit admitted .flows (by simp [Check.sequence])
  have none := List.filterMap_eq_nil_iff.mp passed entry member
  simp only [Option.map_eq_none_iff] at none
  unfold AdmissionRegistry.flow at none
  simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_none_iff] at none
  exact none.2.2.2.2

/-- **The branches of every split of an admitted program are apart** (`Laws.Flow.Apart`, `QueuingMechanism.split`). -/
theorem split_of_admit {program : Program} (admitted : AdmissionRegistry.admit program = none)
    (grounded : Laws.Admission.Flow.Grounded (reading program) program)
    (scheduled : program.options.branchSchedule = .orderInvariant) {left right : Laws.Flow.Account}
    (concurrent : Laws.Flow.Concurrent program .split left right) : Laws.Admission.Flow.Freed program left right := by
  cases concurrent with
  | split member forks leaves distinct closing pair =>
    exact Laws.Admission.Flow.branches_apart grounded (references_of_admit admitted) scheduled
      (branches_of_admit admitted member) forks leaves distinct closing pair

/-- An admitted program's elements passed the check of every mechanism that queues at an element. -/
theorem fanOuts_of_admit {program : Program} (admitted : AdmissionRegistry.admit program = none)
    (scheduled : program.options.branchSchedule = .orderInvariant) {element : Element} (member : element ∈ program.elements) :
    Laws.Admission.Flow.FanOutsFree (reading program) program element := by
  have passed := findings_nil_of_admit admitted .fanOut (by simp [Check.sequence])
  simp only [Check.findings, located, List.filterMap_eq_nil_iff, Option.map_eq_none_iff] at passed
  exact Laws.Admission.Flow.fanOuts_free scheduled (passed element member)

/-- **The children every Scope of an admitted program begins together are apart** (`QueuingMechanism.entered`). -/
theorem entered_of_admit {program : Program} (admitted : AdmissionRegistry.admit program = none)
    (grounded : Laws.Admission.Flow.Grounded (reading program) program)
    (scheduled : program.options.branchSchedule = .orderInvariant) {left right : Laws.Flow.Account}
    (concurrent : Laws.Flow.Concurrent program .entered left right) : Laws.Admission.Flow.Freed program left right := by
  cases concurrent with
  | entered member has first second distinct closing pair =>
    exact Laws.Admission.Flow.entered_apart grounded (references_of_admit admitted) member has
      (fanOuts_of_admit admitted scheduled member).entered first second distinct closing pair

/-- What a pair of resumptions needs of an admitted program. -/
theorem placed_of_admit {program : Program} (admitted : AdmissionRegistry.admit program = none) :
    Laws.Admission.Flow.Placed program :=
  ⟨references_of_admit admitted, levelled_of_admit admitted⟩

/-- **The units every Signal throw of an admitted program starts are apart** (`QueuingMechanism.signalled`). -/
theorem signalled_of_admit {program : Program} (admitted : AdmissionRegistry.admit program = none)
    (grounded : Laws.Admission.Flow.Grounded (reading program) program)
    (scheduled : program.options.branchSchedule = .orderInvariant) {left right : Laws.Flow.Account}
    (concurrent : Laws.Flow.Concurrent program .signalled left right) : Laws.Admission.Flow.Freed program left right := by
  cases concurrent with
  | signalled member _ pair =>
    exact (Laws.Admission.Flow.signalled_apart grounded (placed_of_admit admitted) member
      (fanOuts_of_admit admitted scheduled member).signalled).1 pair

/-- **No Signal throw of an admitted program resumes an Event Sub-Process whose entry withdraws a boundary it fires too**:
the second clause of `Laws.Flow.Apart`. -/
theorem withdrawn_of_admit {program : Program} (admitted : AdmissionRegistry.admit program = none)
    (grounded : Laws.Admission.Flow.Grounded (reading program) program)
    (scheduled : program.options.branchSchedule = .orderInvariant) {thrower : Element} (member : thrower ∈ program.elements)
    (visit other : Laws.Flow.Visit) (wakes : Laws.Flow.SignalWake program thrower visit)
    (wakes' : Laws.Flow.SignalWake program thrower other) : ¬ Laws.Flow.WithdrawsBoundary program visit other :=
  (Laws.Admission.Flow.signalled_apart grounded (placed_of_admit admitted) member
    (fanOuts_of_admit admitted scheduled member).signalled).2 visit other wakes wakes'

/-- **What every write of an admitted program wakes is apart** (`QueuingMechanism.writes`). -/
theorem writes_of_admit {program : Program} (admitted : AdmissionRegistry.admit program = none)
    (grounded : Laws.Admission.Flow.Grounded (reading program) program)
    (scheduled : program.options.branchSchedule = .orderInvariant) {left right : Laws.Flow.Account}
    (concurrent : Laws.Flow.Concurrent program .writes left right) : Laws.Admission.Flow.Freed program left right := by
  cases concurrent with
  | writes member pair =>
    exact Laws.Admission.Flow.written_apart grounded (placed_of_admit admitted) member
      (fanOuts_of_admit admitted scheduled member).written pair

/-- **No completion write of an admitted program's loop fires a boundary the loop's finish disarms**: the third clause of
`Laws.Flow.Apart`. -/
theorem undisarmed_of_admit {program : Program} (admitted : AdmissionRegistry.admit program = none)
    (scheduled : program.options.branchSchedule = .orderInvariant) {writer : Element} (member : writer ∈ program.elements)
    (visit : Laws.Flow.Visit) (named : (Laws.Flow.Written program writer).names ≠ [] ∨ (Laws.Flow.Written program writer).all = true)
    (wakes : Laws.Flow.WriteWakes program (Laws.Flow.Written program writer) visit) : ¬ Laws.Flow.FinishDisarms writer visit :=
  Laws.Admission.Flow.written_undisarmed (faithful program) (fanOuts_of_admit admitted scheduled member).written named wakes

/-- **The instances of every parallel loop of an admitted program are apart** (`QueuingMechanism.instances`). -/
theorem instances_of_admit {program : Program} (admitted : AdmissionRegistry.admit program = none)
    (grounded : Laws.Admission.Flow.Grounded (reading program) program)
    (scheduled : program.options.branchSchedule = .orderInvariant) {left right : Laws.Flow.Account}
    (concurrent : Laws.Flow.Concurrent program .instances left right) : Laws.Admission.Flow.Freed program left right := by
  cases concurrent with
  | instances member looped parallel pair =>
    have passed := findings_nil_of_admit admitted .loopInstances (by simp [Check.sequence])
    simp only [Check.findings, located, List.filterMap_eq_nil_iff, Option.map_eq_none_iff] at passed
    have free := passed _ member
    unfold AdmissionRegistry.loopInstances at free
    rw [show _ = some _ from looped, Option.bind_some] at free
    obtain ⟨quiet, lasts⟩ := Laws.Admission.MultiInstance.instances_of_concurrentInstances free scheduled parallel
    exact Laws.Admission.Flow.instances_apart grounded member quiet lasts pair

/-- **Every Escalation throw of an admitted program goes on apart from what it starts beside itself**
(`QueuingMechanism.escalated`). -/
theorem escalated_of_admit {program : Program} (admitted : AdmissionRegistry.admit program = none)
    (grounded : Laws.Admission.Flow.Grounded (reading program) program)
    (scheduled : program.options.branchSchedule = .orderInvariant) {left right : Laws.Flow.Account}
    (concurrent : Laws.Flow.Concurrent program .escalated left right) : Laws.Admission.Flow.Freed program left right := by
  cases concurrent with
  | escalated member escalates catcher continues =>
    exact Laws.Admission.Flow.escalated_apart grounded member
      (fanOuts_of_admit admitted scheduled member).escalated escalates catcher continues

/-- **The handlers every Compensation throw of an admitted program begins together are apart**
(`QueuingMechanism.compensating`). -/
theorem compensating_of_admit {program : Program} (admitted : AdmissionRegistry.admit program = none)
    (grounded : Laws.Admission.Flow.Grounded (reading program) program)
    (scheduled : program.options.branchSchedule = .orderInvariant) {left right : Laws.Flow.Account}
    (concurrent : Laws.Flow.Concurrent program .compensating left right) : Laws.Admission.Flow.Freed program left right := by
  cases concurrent with
  | compensating member compensates one two twice unordered =>
    exact Laws.Admission.Flow.compensating_apart (Laws.Admission.Flow.references_resolve (references_of_admit admitted)) grounded member
      (fanOuts_of_admit admitted scheduled member).compensating compensates one two twice unordered

/-- **The joins one round of an admitted program fires go on apart** (`QueuingMechanism.rejoined`). -/
theorem rejoined_of_admit {program : Program} (admitted : AdmissionRegistry.admit program = none)
    (grounded : Laws.Admission.Flow.Grounded (reading program) program)
    (scheduled : program.options.branchSchedule = .orderInvariant) {left right : Laws.Flow.Account}
    (concurrent : Laws.Flow.Concurrent program .rejoined left right) : Laws.Admission.Flow.Freed program left right := by
  cases concurrent with
  | rejoined member other joins offered distinct =>
    exact Laws.Admission.Flow.rejoined_apart grounded other
      (fanOuts_of_admit admitted scheduled member).rejoined joins offered distinct
  | rejoinedItself member joins holds =>
    exact Laws.Admission.Flow.rejoined_again (Laws.Admission.Flow.references_resolve (references_of_admit admitted)) grounded member
      (fanOuts_of_admit admitted scheduled member).rejoined joins holds

/-- **What every arming of an admitted program finds true is apart** (`QueuingMechanism.armed`). -/
theorem armed_of_admit {program : Program} (admitted : AdmissionRegistry.admit program = none)
    (grounded : Laws.Admission.Flow.Grounded (reading program) program)
    (scheduled : program.options.branchSchedule = .orderInvariant) {left right : Laws.Flow.Account}
    (concurrent : Laws.Flow.Concurrent program .armed left right) : Laws.Admission.Flow.Freed program left right := by
  cases concurrent with
  | armed member pair =>
    exact Laws.Admission.Flow.armed_apart grounded (placed_of_admit admitted) member
      (fanOuts_of_admit admitted scheduled member).armed pair

/-- **No root start of an admitted program leaves a Conditional unevaluated behind its job**: the fourth clause of
`Laws.Flow.Apart`. -/
theorem unarmed_of_admit {program : Program} (admitted : AdmissionRegistry.admit program = none)
    (scheduled : program.options.branchSchedule = .orderInvariant) {start : Element} (member : start ∈ program.elements)
    (defers : Laws.Flow.DefersArming program start) (visit : Laws.Flow.Visit) : ¬ Laws.Flow.Armed program start visit :=
  Laws.Admission.Flow.deferred_unarmed member (fanOuts_of_admit admitted scheduled member).armed defers visit

/-- **An Event Sub-Process of an admitted program that may hold keeps no start values**: its start writes nothing. -/
theorem heldSilent_of_admit {program : Program} (admitted : AdmissionRegistry.admit program = none)
    (scheduled : program.options.branchSchedule = .orderInvariant) {element : Element} (member : element ∈ program.elements)
    (holds : Laws.Flow.MayHold program element) {header : Header} {payload : ScopePayload} {start : Subscription}
    (has : element.scope? = some (header, payload)) (starts : payload.kind.start? = some start) : catchWrites start = [] :=
  Laws.Admission.Flow.held_silent (fanOuts_of_admit admitted scheduled member).written holds has starts

/-- **An admitted program under `orderInvariant` has no pair a schedule could tell apart** (`Laws.Flow.Apart`): what
admission searches for one program at a time, the order-invariance theorems take as their premise. -/
theorem apart_of_admit {program : Program} (admitted : AdmissionRegistry.admit program = none)
    (grounded : Laws.Admission.Flow.Grounded (reading program) program)
    (scheduled : program.options.branchSchedule = .orderInvariant) : Laws.Flow.Apart program := by
  refine ⟨fun mechanism _ left right concurrent => ?_, fun _ member _ => withdrawn_of_admit admitted grounded scheduled member,
    fun _ member => undisarmed_of_admit admitted scheduled member, fun _ member => unarmed_of_admit admitted scheduled member⟩
  cases mechanism with
  | split => exact split_of_admit admitted grounded scheduled concurrent
  | entered => exact entered_of_admit admitted grounded scheduled concurrent
  | instances => exact instances_of_admit admitted grounded scheduled concurrent
  | signalled => exact signalled_of_admit admitted grounded scheduled concurrent
  | escalated => exact escalated_of_admit admitted grounded scheduled concurrent
  | writes => exact writes_of_admit admitted grounded scheduled concurrent
  | compensating => exact compensating_of_admit admitted grounded scheduled concurrent
  | armed => exact armed_of_admit admitted grounded scheduled concurrent
  | rejoined => exact rejoined_of_admit admitted grounded scheduled concurrent

/-- The programs of K5b's stage one: admitted under `orderInvariant`, no element compensating (`Laws.Flow.Compensates`): no
Compensation throw, no Cancel End, and no raise where the profile compensates on an Error exit. -/
structure StageOne (program : Program) : Prop where
  admitted : AdmissionRegistry.admit program = none
  invariant : program.options.branchSchedule = .orderInvariant
  uncompensated : ∀ element ∈ program.elements, ¬ Laws.Flow.Compensates program element

end Kernel.Laws.AdmissionRegistry
