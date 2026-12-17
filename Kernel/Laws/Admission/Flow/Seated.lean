module

public import Kernel.Laws.Admission.Flow.Closure

/-! # A walk stays on the program's elements

Every visit the law's walk makes starts at one of the program's elements (`Seated`), so the checker's identifiers look up
the element each visit names. The module reads no admission body. -/

public section

namespace Kernel.Laws.Admission.Flow

open Kernel Kernel.Laws.IL

/-! ## Seated visits -/

theorem targets_seated {program : Program} {flow : FlowId} {target : Element}
    (targets : Laws.Flow.Targets program flow target) : Seated program (.enters target) :=
  let ⟨_, _, found⟩ := targets
  element?_mem found

theorem catching_seated {program : Program} {picks : Subscription → Prop} {element : Element} {visit : Laws.Flow.Visit}
    (member : element ∈ program.elements) (holds : Laws.Flow.Catching picks element visit) : Seated program visit := by
  cases holds with
  | caught => exact member
  | attached has inside => exact ⟨element, member, _, has, inside⟩
  | started => exact member

theorem programCatching_seated {program : Program} {picks : Subscription → Prop} {visit : Laws.Flow.Visit}
    (holds : Laws.Flow.ProgramCatching program picks visit) : Seated program visit :=
  let ⟨_, member, caught⟩ := holds
  catching_seated member caught

theorem onChain_seated {program : Program} {element host : Element} (member : element ∈ program.elements)
    (onChain : Laws.Flow.OnChain program element host) : host ∈ program.elements := by
  rcases onChain with ⟨same, _⟩ | ⟨_, located⟩
  · exact same ▸ member
  · exact element?_mem located

theorem catcher_seated {program : Program} {element : Element} {visit : Laws.Flow.Visit}
    (catcher : Laws.Flow.Catcher program element visit) : element ∈ program.elements → Seated program visit := by
  induction catcher with
  | here holds =>
    intro member
    cases holds with
    | boundary onChain has inside => exact ⟨_, onChain_seated member onChain, _, has, inside⟩
    | host onChain => exact onChain_seated member onChain
    | inner _ _ child => exact mem_children child
    | level _ sibling => exact mem_siblings sibling
  | caller _ member => exact fun _ => member
  | outward _ member _ _ outer => exact fun _ => outer member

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

theorem catcherAlong_seated {program : Program} {chain tag : List ElementId} {element : Element}
    {visit : Laws.Flow.Visit} (catcher : Laws.Flow.CatcherAlong program chain element visit tag) :
    element ∈ program.elements → Seated program visit := by
  induction catcher with
  | blind catcher => exact catcher_seated catcher
  | here holds => exact catcher_seated (.here holds)
  | passes located => exact fun _ => element?_mem located
  | outward located _ outer => exact fun _ => outer (element?_mem located)

theorem onwardAlong_seated {program : Program} {walk : Laws.Flow.Walk} {chain tag : List ElementId} {element : Element}
    {visit : Laws.Flow.Visit} (onward : Laws.Flow.OnwardAlong program walk chain element visit tag) :
    Seated program visit := by
  cases onward with
  | blind onward =>
    cases onward with
    | next continues => exact let ⟨_, _, targets⟩ := continues; targets_seated targets
    | parent _ _ _ _ _ located => exact element?_mem located
    | caller _ _ _ _ _ inCalls => exact inCalls
  | next continues => exact let ⟨_, _, targets⟩ := continues; targets_seated targets
  | parent _ _ _ _ _ located => exact element?_mem located
  | starter _ _ _ _ _ located => exact element?_mem located

theorem beyondAlong_seated {program : Program} {chain tag : List ElementId} {element : Element} {visit : Laws.Flow.Visit}
    (member : element ∈ program.elements) (beyond : Laws.Flow.BeyondAlong program chain element visit tag) :
    Seated program visit := by
  rcases beyond with ⟨_, catcher⟩ | ⟨_, besides⟩
  · exact catcherAlong_seated catcher member
  · cases besides with
    | compensated _ holds => exact handlersOf_seated holds
    | fellow _ _ _ _ _ holds => exact handlersOf_seated holds
    | trigger _ inThrowers => exact inThrowers
    | signalled caught => exact let ⟨_, _, _, ⟨_, catching⟩⟩ := caught; programCatching_seated catching

theorem entering_seated {program : Program} {element : Element} {visit : Laws.Flow.Visit}
    (member : element ∈ program.elements) (entered : Laws.Flow.Entering program element visit) : Seated program visit := by
  cases entered with
  | condition has inside => exact ⟨element, member, _, has, inside⟩
  | arm _ _ targets => exact targets_seated targets
  | child _ entered => exact mem_children entered.1
  | start _ child => exact mem_children child
  | empty => exact member

theorem calledEntry_seated {program : Program} {element : Element} {visit : Laws.Flow.Visit}
    (entered : Laws.Flow.CalledEntry program element visit) : Seated program visit := by
  cases entered with
  | start level child =>
    obtain ⟨_, _, ⟨_, _, rfl⟩⟩ := level
    exact Laws.IL.mem_processChildren child
  | conditional level start =>
    obtain ⟨_, _, ⟨_, _, rfl⟩⟩ := level
    exact Laws.IL.mem_processChildren start

/-- Every visit the law's walk reaches from seated starts is seated, in whatever called instance. -/
theorem walked_seated {program : Program} {unit : Laws.Flow.WorkUnit}
    (started : ∀ visit, unit.start visit → Seated program visit) {visit : Laws.Flow.Visit} {chain : List ElementId}
    (reached : Laws.Flow.Walked program unit visit chain) : Seated program visit := by
  induction reached with
  | start begins => exact started _ begins
  | completes _ step earlier =>
    rcases step with onward | beyond | ⟨_, _, same, _⟩
    · exact onwardAlong_seated onward
    · exact beyondAlong_seated earlier beyond
    · exact same ▸ earlier
  | enters _ step earlier =>
    rcases step with ⟨entered, _⟩ | ⟨called, _⟩ | ⟨_, onward | beyond⟩
    · exact entering_seated earlier entered
    · exact calledEntry_seated called
    · exact onwardAlong_seated onward
    · exact beyondAlong_seated earlier beyond
  | fires _ _ targets => exact targets_seated targets
  | released _ earlier => exact earlier
  | arms _ _ _ caught => exact programCatching_seated caught
  | releases _ _ member => exact member
  | releasesOwn _ _ member => exact member

/-- Every visit the law's walk reaches from seated starts is seated. -/
theorem reaches_seated {program : Program} {unit : Laws.Flow.WorkUnit}
    (started : ∀ visit, unit.start visit → Seated program visit) {visit : Laws.Flow.Visit}
    (reached : Laws.Flow.Reaches program unit visit) : Seated program visit :=
  let ⟨_, walked⟩ := reached
  walked_seated started walked

/-- What a write wakes lies in the program. -/
theorem writeWakes_seated {program : Program} {written : NameSet} {visit : Laws.Flow.Visit}
    (wakes : Laws.Flow.WriteWakes program written visit) : Seated program visit := by
  cases wakes with
  | conditional caught _ => exact programCatching_seated caught
  | release seated _ _ => exact seated

theorem owns_seated {program : Program} {element : Element} (seated : element ∈ program.elements) {visit : Laws.Flow.Visit}
    (owns : Laws.Flow.Owns program element visit) : Seated program visit := by
  cases owns with
  | conditional caught => exact catching_seated seated caught
  | release _ => exact seated

end Kernel.Laws.Admission.Flow
