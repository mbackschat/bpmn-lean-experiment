module

public import Kernel.Proofs.Concurrency.EqualComposed
public import Kernel.Laws.Admission.Flow.Seated
public import Kernel.Laws.Admission.Flow.Concurrency
public import Kernel.Laws.AdmissionRegistry
import all Kernel.IL.Types

/-! # Spike: what admission gives the composition of its program (`Lawful`)

A region a unit removes whole is a boundary's host or a looping body, so a Scope or an Activity, which the walk reaches in the program. -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal

open Kernel Kernel.Laws.Flow Kernel.Laws.IL Kernel.Laws.Admission.Flow

variable {program : Program}

theorem enveloped_whole (canonical : Canonical program) {element : Element} (member : element ∈ program.elements) (has : element.envelope?.isSome = true) :
    ¬ Leaf program element.header.id := fun leaf => by
  obtain ⟨scope, activity⟩ := leaf element (canonical.element element member)
  cases element <;> simp_all [Element.envelope?, Element.scope?, Element.activity?]

theorem looping_whole (canonical : Canonical program) {element : Element} (member : element ∈ program.elements) {loop : MultiInstance} (loops : Loop element loop) :
    ¬ Leaf program element.header.id :=
  enveloped_whole canonical member (by unfold Loop at loops; cases has : element.envelope? <;> simp_all)

theorem unit_whole (canonical : Canonical program) {unit : WorkUnit} (started : ∀ visit, unit.start visit → Seated program visit) : RootsWhole program (unit.account program) := by
  rintro region root ⟨visit, chain, walked, removes⟩ whole rooted
  have seated := walked_seated started walked
  cases visit with
  | fires boundary =>
    obtain ⟨_, host, record, found, rfl⟩ := removes
    cases rooted
    obtain ⟨member, _, has, _⟩ := boundary?_declared found
    exact enveloped_whole canonical member (by rw [has]; rfl)
  | passes | released => exact removes.elim
  | completes element =>
    rcases removes with ⟨_, _, rfl⟩ | ⟨_, rfl, _, loops, _⟩
    · cases whole
    · cases rooted
      exact looping_whole canonical seated loops
  | enters element =>
    rcases removes with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ <;> cases whole

theorem opened_seated {element : Element} (member : element ∈ program.elements) {stops : Prop} {visit : Visit} (opened : Opened program element stops visit) : Seated program visit := by
  cases opened with
  | caught => exact member
  | attached _ has inside => exact ⟨element, member, _, has, inside⟩
  | arm _ _ targets => exact targets_seated targets
  | start _ child => exact mem_children child
  | called level child =>
    obtain ⟨_, _, _, _, rfl⟩ := level
    exact mem_processChildren child

theorem wake_seated {unit : WorkUnit} (started : ∀ visit, unit.start visit → Seated program visit) (signal : SignalTrigger) :
    ∀ visit, (wake program unit signal).start visit → Seated program visit := fun _ ⟨⟨_, reached, opened⟩, _⟩ => opened_seated (reaches_seated started reached) opened

theorem onwardVisit_seated {walk : Walk} {element : Element} {visit : Visit} (onward : OnwardVisit program walk element visit) : Seated program visit :=
  onwardAlong_seated (chain := []) (tag := []) (.blind onward)

theorem beyond_seated {element : Element} (member : element ∈ program.elements) {visit : Visit} (beyond : Beyond program element visit) : Seated program visit :=
  beyondAlong_seated (chain := []) (tag := []) member (beyond.imp (fun both => ⟨both.1, .blind both.2⟩) fun besides => ⟨rfl, besides⟩)

theorem path_whole (canonical : Canonical program) {visit : Visit} (seated : Seated program visit) (other : ElementId → Prop) (join : Option ElementId) :
    RootsWhole program ((pathOf program visit other join).account program) := unit_whole canonical fun _ same => by cases same; exact seated

theorem itself_whole (canonical : Canonical program) {visit : Visit} (seated : Seated program visit) (taken : Thing → Prop) : RootsWhole program (itselfPath program taken visit) :=
  unit_whole (unit := { walk := _, start := (· = visit) }) canonical fun _ same => by cases same; exact seated

theorem pair_whole (canonical : Canonical program) {own other : WorkUnit} (started : ∀ visit, own.start visit → Seated program visit) (started' : ∀ visit, other.start visit → Seated program visit)
    {left right : Account} (pair : PathPair program own other left right) : RootsWhole program left ∧ RootsWhole program right := by
  cases pair with
  | paths => exact ⟨unit_whole canonical started, unit_whole canonical started'⟩
  | wakes signal => exact ⟨unit_whole canonical (wake_seated started signal), unit_whole canonical (wake_seated started' signal)⟩

theorem instances_whole (canonical : Canonical program) {body : Element} (member : body ∈ program.elements) {loop : MultiInstance} (loops : Loop body loop) {ends : Prop} {account : Account}
    (whole : RootsWhole program account) : RootsWhole program (instances program body loop ends account) := by
  rintro region root (removes | ⟨_, _, rfl⟩) inclusive rooted
  · exact whole region root removes inclusive rooted
  · cases rooted
    exact looping_whole canonical member loops

/-- **What a unit of work removes whole is a Scope or an Activity**, whatever queued it. -/
theorem concurrent_whole (canonical : Canonical program) {mechanism : QueuingMechanism} {left right : Account} (concurrent : Concurrent program mechanism left right) :
    RootsWhole program left ∧ RootsWhole program right := by
  have leaves : ∀ {source closing flow} visit, (branch program source closing flow).start visit → Seated program visit := fun _ ⟨_, targets, same⟩ => by cases same; exact targets_seated targets
  have goesOn : ∀ {element : Element} visit, (continuationOf program element).start visit → Seated program visit := fun _ onward => onwardVisit_seated onward
  have entry : ∀ {scope} visit, (enteredFrom program scope).start visit → Seated program visit := fun _ ⟨_, entered, same⟩ => by cases same; exact mem_children entered.1
  cases concurrent with
  | split _ _ _ _ _ pair => exact pair_whole canonical leaves leaves pair
  | entered _ _ first second _ _ pair =>
    exact pair_whole canonical (fun _ same => by cases same; exact mem_children first.1) (fun _ same => by cases same; exact mem_children second.1) pair
  | instances member loops _ pair =>
    cases pair with
    | entered _ same => subst same; exact ⟨instances_whole canonical member loops (unit_whole canonical entry), instances_whole canonical member loops (unit_whole canonical entry)⟩
    | woken _ unit same =>
      subst same unit
      exact ⟨instances_whole canonical member loops (unit_whole canonical (wake_seated entry _)), instances_whole canonical member loops (unit_whole canonical (wake_seated entry _))⟩
    | task =>
      have whole : RootsWhole program (taskInstances program _ _) := instances_whole canonical member loops (by
        rintro region root (⟨_, _, rfl⟩ | removes) inclusive rooted
        · cases inclusive
        · exact unit_whole (unit := { walk := _, start := _ }) canonical (fun _ begins => begins.elim calledEntry_seated (beyond_seated member)) region root removes inclusive rooted)
      exact ⟨whole, whole⟩
  | @signalled thrower _ _ member _ pair =>
    have caught : ∀ {thrower visit}, SignalWake program thrower visit → Seated program visit := fun ⟨⟨_, _, _, _, catching⟩, _⟩ => programCatching_seated catching
    cases pair with
    | continuation wakes => exact ⟨unit_whole canonical goesOn, path_whole canonical (caught wakes) _ _⟩
    | resumed wakes wakes' => exact ⟨path_whole canonical (caught wakes) _ _, path_whole canonical (caught wakes') _ _⟩
    | itself wakes | together wakes => exact ⟨itself_whole canonical (caught wakes) (TakenBy program thrower), itself_whole canonical (caught wakes) (TakenBy program thrower)⟩
  | escalated member _ catcher => exact ⟨unit_whole canonical goesOn, path_whole canonical (catcher_seated catcher member) _ _⟩
  | writes member pair =>
    have resumes : ∀ {writer signals}, writer ∈ program.elements → ∀ visit, (resumptionOf program writer signals).start visit → Seated program visit := fun member visit begins => by
      rcases begins with (beyond | ⟨_, same⟩) | ⟨_, onward⟩
      · exact beyond_seated member beyond
      · cases same; exact member
      · exact onwardVisit_seated onward
    cases pair with
    | continuation _ wakes | signals _ wakes => exact ⟨unit_whole canonical (resumes member), path_whole canonical (writeWakes_seated wakes) _ _⟩
    | inside _ wakes => exact ⟨unit_whole canonical entry, path_whole canonical (writeWakes_seated wakes) _ _⟩
    | fired _ _ _ wakes => exact ⟨unit_whole canonical fun _ ⟨_, _, _, targets, same⟩ => by cases same; exact targets_seated targets, path_whole canonical (writeWakes_seated wakes) _ _⟩
    | itself owns | together owns => exact ⟨itself_whole canonical (owns_seated member owns) fun _ => False, itself_whole canonical (owns_seated member owns) fun _ => False⟩
    | rivals owns wakes => exact ⟨path_whole canonical (owns_seated member owns) _ _, path_whole canonical (let ⟨_, wakes⟩ := wakes; writeWakes_seated wakes) _ _⟩
  | @compensating thrower _ _ _ _ first second =>
    have runs : ∀ {handler}, HandlersOf program thrower handler → RootsWhole program (handlerAccount program handler) := fun {handler} handles => by
      rintro region root (removes | ⟨_, _, _, rfl⟩) inclusive rooted
      · exact unit_whole (unit := { walk := _, start := (· = .enters handler) }) canonical (fun _ same => by cases same; exact handlersOf_seated handles) region root removes inclusive rooted
      · cases inclusive
    exact ⟨runs first, runs second⟩
  | armed member pair =>
    cases pair with
    | entry armed =>
      refine ⟨path_whole canonical (armed_mem member armed).1 _ _, unit_whole canonical fun visit begins => ?_⟩
      unfold armedBeside at begins
      split at begins
      · rcases begins with ⟨_, opens, rfl⟩ | ⟨_, rfl⟩
        · exact opening_seated member opens
        · exact member
      · obtain ⟨_, opens, rfl⟩ := begins
        exact opening_seated member opens
    | rivals armed armed' => exact ⟨path_whole canonical (armed_mem member armed).1 _ _, path_whole canonical (armed_mem member armed').1 _ _⟩
  | rejoined => exact ⟨unit_whole canonical goesOn, unit_whole canonical goesOn⟩
  | rejoinedItself member => exact ⟨path_whole (visit := .completes _) canonical member _ _, path_whole (visit := .completes _) canonical member _ _⟩

/-- **Admission gives the composition all it asks of the program.** -/
theorem lawful_of_admit (admitted : AdmissionRegistry.admit program = none) (apart : Laws.Flow.Apart program) : Lawful program where
  apart := apart
  nested := Laws.AdmissionRegistry.ilNested_of_admit admitted fun _ => Laws.Step.activity?_scope?
  whole := fun _ _ _ => concurrent_whole (Laws.AdmissionRegistry.canonical_of_admit admitted)

/-- **P6 of the admitted programs**: what is left is asked of a closure, not of a program. -/
theorem schedulesAgree_of_supplied (supplied : ∀ program input start, AdmissionRegistry.admit program = none → program.options.branchSchedule = .orderInvariant →
    Concurrency.OpensAttempt Registry.hooks program input start →
    Supplied (Laws.Step.inputCtx Registry.hooks program none input) (Step.RunLog.record {} (.ofRoot .input)) start) :
    SchedulesAgree (fun program => AdmissionRegistry.admit program = none) Registry.hooks := schedulesAgree_of (fun _ => lawful_of_admit) supplied

end Kernel.Proofs.Concurrency.Equal
