module

public import Kernel.Laws.Admission.Flow.Escapes
public import Kernel.Laws.Admission.Flow
import all Kernel.Admission.Flow.Closure
import all Kernel.Admission.Flow.Check

public section

namespace Kernel.Laws.Admission.Flow

open Kernel Kernel.Laws.IL
open Kernel.Admission.Flow (besidesChecked Reading Closure checkedWalk closureWalk subscriptionNames heldSubscriptions endedBy wokenReads
  contribution)

/-! ## A law walk within an admission walk -/

/-- `law` goes nowhere `walk` does not: both stop at the same elements and ascend alike, `walk` into at least what `law`
does. -/
structure WalkWithin (law : Laws.Flow.Walk) (walk : Kernel.Admission.Flow.Walk) : Prop where
  stop : law.stop = (lawWalk walk).stop
  ascends : law.ascends = walk.ascends
  into : ∀ id, law.ascendsInto id → walk.ascendsInto id = true

theorem WalkWithin.refl (walk : Kernel.Admission.Flow.Walk) : WalkWithin (lawWalk walk) walk := ⟨rfl, rfl, fun _ => id⟩

private theorem stops_same {law : Laws.Flow.Walk} {walk : Kernel.Admission.Flow.Walk} (within : WalkWithin law walk) :
    Laws.Flow.Stops law = Laws.Flow.Stops (lawWalk walk) := by
  funext element
  unfold Laws.Flow.Stops
  rw [within.stop]

private theorem account_same {law : Laws.Flow.Walk} {walk : Kernel.Admission.Flow.Walk} (within : WalkWithin law walk)
    {program : Program} {chain : List ElementId} {visit : Laws.Flow.Visit} :
    (∀ {found : Footprint}, Laws.Flow.VisitFootprint program law chain visit found →
      Laws.Flow.VisitFootprint program (lawWalk walk) chain visit found) ∧
    ∀ {region : Laws.Flow.Region}, Laws.Flow.VisitWithdraws program law chain visit region →
      Laws.Flow.VisitWithdraws program (lawWalk walk) chain visit region := by
  have stops := stops_same within
  have withdraws : ∀ {region : Laws.Flow.Region}, Laws.Flow.VisitWithdraws program law chain visit region →
      Laws.Flow.VisitWithdraws program (lawWalk walk) chain visit region := fun removed => by
    unfold Laws.Flow.VisitWithdraws at removed ⊢
    rwa [stops] at removed
  have runs : ∀ {found : Footprint}, Laws.Flow.VisitRun program law visit found →
      Laws.Flow.VisitRun program (lawWalk walk) visit found := fun run => by
    unfold Laws.Flow.VisitRun at run ⊢
    rwa [stops] at run
  refine ⟨fun account => ?_, withdraws⟩
  rcases account with run | ⟨names, lifetime | ⟨run, caught, rest⟩, made⟩
  · exact .inl (runs run)
  · refine .inr ⟨names, .inl ?_, made⟩
    cases lifetime with
    | opens held conditioned => exact .opens held conditioned
    | evaluates held => exact .evaluates held
    | runsThrough going held conditioned => exact .runsThrough (stops ▸ going) held conditioned
    | completes held conditioned => exact .completes held conditioned
    | removes removed removes located carries conditioned =>
      exact .removes (withdraws removed) removes located carries conditioned
  · obtain ⟨subscription, trigger, ran, others⟩ := rest
    exact .inr ⟨names, .inr ⟨run, caught, subscription, trigger, runs ran, others⟩, made⟩

/-- A visit a unit reaches, the same unit with the admission walk's wider reading reaches too. -/
theorem walked_widen {program : Program} {unit : Laws.Flow.WorkUnit} {walk : Kernel.Admission.Flow.Walk}
    (within : WalkWithin unit.walk walk) {visit : Laws.Flow.Visit} {chain : List ElementId}
    (reached : Laws.Flow.Walked program unit visit chain) :
    Laws.Flow.Walked program { unit with walk := lawWalk walk } visit chain := by
  have stops := stops_same within
  have onward : ∀ {element : Element} {chain tag : List ElementId} {visit : Laws.Flow.Visit},
      Laws.Flow.OnwardAlong program unit.walk chain element visit tag →
        Laws.Flow.OnwardAlong program (lawWalk walk) chain element visit tag := by
    intro element chain tag visit step
    cases step with
    | blind step =>
      refine .blind ?_
      cases step with
      | next continues => exact .next continues
      | parent up nowhere quiet named into located =>
        exact .parent (within.ascends.symm.trans up) nowhere quiet named (within.into _ into) located
      | caller up nowhere quiet parentless processed member calls into =>
        exact .caller (within.ascends.symm.trans up) nowhere quiet parentless processed member calls (within.into _ into)
    | next continues => exact .next continues
    | parent up nowhere quiet named into located =>
      exact .parent (within.ascends.symm.trans up) nowhere quiet named (within.into _ into) located
    | starter up nowhere quiet parentless into located =>
      exact .starter (within.ascends.symm.trans up) nowhere quiet parentless (within.into _ into) located
  induction reached with
  | start begins => exact .start begins
  | completes _ step ih =>
    refine .completes ih ?_
    rcases step with step | beyond | ⟨up, rest⟩
    · exact .inl (onward step)
    · exact .inr (.inl beyond)
    · exact .inr (.inr ⟨within.ascends.symm.trans up, rest⟩)
  | enters _ step ih =>
    refine .enters ih ?_
    rcases step with entered | called | ⟨going, step⟩
    · exact .inl entered
    · exact .inr (.inl called)
    · exact .inr (.inr ⟨stops ▸ going, step.imp onward id⟩)
  | fires _ outgoing targets ih => exact .fires ih outgoing targets
  | released _ ih => exact .released ih
  | arms _ account writing caught ih => exact .arms ih ((account_same within).1 account) writing caught
  | releases _ account hosted holds reads beside ih =>
    exact .releases ih ((account_same within).1 account) hosted holds reads beside
  | releasesOwn _ account hosted holds reads _ ih own =>
    exact .releasesOwn ih ((account_same within).1 account) hosted holds reads own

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
  | caught has catches =>
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
    simp only [has, Option.bind_some, catches, Option.toList_some, List.mem_singleton]
  | start opens inside starting =>
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    rcases opens with ⟨header, payload, isScope, rfl⟩ | ⟨header, payload, work, process, isActivity, called, bound, rfl⟩
    · simp only [isScope]
      exact starts inside starting
    · simp only [scope?_of_activity isActivity]
      refine List.mem_append_left _ (starts (calledLevel_mem ⟨work, ?_, process, bound, rfl⟩ inside) starting)
      simp only [isActivity, Option.bind_some, called]
  | root opens rooted inside starting =>
    obtain ⟨starts', parentless, outside⟩ := rooted
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    simp only [scope?_of_start starts']
    refine List.mem_append_right _ ?_
    simp only [opens, starts', parentless, outside, Option.isNone_none, Bool.not_false, Bool.and_self, ite_true]
    exact starts inside starting
  | arm waits outgoing targets has catches =>
    refine List.mem_append_right _ ?_
    simp only [routing_waits waits, ite_true]
    exact List.mem_filterMap.mpr ⟨_, targets_mem outgoing targets, by simp only [has, Option.bind_some, catches]⟩

/-- Removing an element one of `withdrawals` may remove reads the condition of every Conditional it carries. -/
theorem endedBy_holds {program : Program} (canonical : Canonical program) {withdrawals : List Kernel.Admission.Flow.Withdrawal}
    {withdrawal : Kernel.Admission.Flow.Withdrawal} (inside : withdrawal ∈ withdrawals) {id : ElementId} {element : Element}
    (removes : Laws.Flow.Removes program (regionOf withdrawal) id) (located : program.element? id = some element)
    {subscription : Subscription} (carries : Laws.Flow.Carries element subscription) {trigger : ConditionTrigger}
    (conditioned : subscription.trigger.condition? = some trigger) :
    NamesWithin (conditionNames program.options.conditionalRetrigger false trigger) (endedBy program withdrawals) := by
  have may : withdrawals.any (Kernel.Admission.Flow.mayRemove program · element.header.id) = true :=
    List.any_eq_true.mpr ⟨withdrawal, inside, by rw [element?_header located]; exact mayRemove_of_removes canonical removes⟩
  have some_ : withdrawals.isEmpty = false := List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem inside)
  have named : subscription ∈ (((element.envelope?.map (·.boundaries)).getD []).map (·.subscription) ++
      (element.event?.bind (·.2.catch?)).toList ++
        ((element.scope?).bind fun (_, payload) => payload.kind.start?).toList).filter Kernel.Admission.Flow.conditional := by
    refine List.mem_filter.mpr ⟨?_, by simp only [Kernel.Admission.Flow.conditional, conditioned, Option.isSome_some]⟩
    rcases carries with ⟨envelope, boundary, has, held, rfl⟩ | ⟨header, payload, has, catches⟩ | ⟨header, payload, has, starts⟩
    · refine List.mem_append_left _ (List.mem_append_left _ ?_)
      simp only [has, Option.map_some, Option.getD_some]
      exact List.mem_map.mpr ⟨_, held, rfl⟩
    · refine List.mem_append_left _ (List.mem_append_right _ ?_)
      simp only [has, Option.bind_some, catches, Option.toList_some, List.mem_singleton]
    · refine List.mem_append_right _ ?_
      simp only [has, Option.bind_some, starts, Option.toList_some, List.mem_singleton]
  unfold Kernel.Admission.Flow.endedBy
  simp only [some_, Bool.false_eq_true, ite_false]
  refine ((subscriptionNames_holds named).1 trigger conditioned).trans ?_
  have folded := NamesWithin.member (member := element) (members := program.elements)
    (reads := fun element => if withdrawals.any (Kernel.Admission.Flow.mayRemove program · element.header.id) then
      subscriptionNames program false ((((element.envelope?.map (·.boundaries)).getD []).map (·.subscription) ++
        (element.event?.bind (·.2.catch?)).toList ++
          ((element.scope?).bind fun (_, payload) => payload.kind.start?).toList).filter Kernel.Admission.Flow.conditional)
      else {}) (element?_mem located)
  simp only [may, ite_true] at folded
  refine folded.trans ?_
  suffices same : ∀ (rest : List Element) (one two : NameSet), NamesWithin one two →
      NamesWithin (rest.foldl (fun found element => found.union
        (if withdrawals.any (Kernel.Admission.Flow.mayRemove program · element.header.id) then
          subscriptionNames program false ((((element.envelope?.map (·.boundaries)).getD []).map (·.subscription) ++
            (element.event?.bind (·.2.catch?)).toList ++
              ((element.scope?).bind fun (_, payload) => payload.kind.start?).toList).filter Kernel.Admission.Flow.conditional)
        else {})) one)
        (rest.foldl (fun found element =>
          if withdrawals.any (Kernel.Admission.Flow.mayRemove program · element.header.id) then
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

/-! ## A checked closure covers its unit -/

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
    obtain ⟨interrupts, host, record, located, rfl⟩ := removed
    refine ⟨{ source := host.header.id, root := some host.header.id, inclusive := true }, ?_, rfl⟩
    simp only [ofLaw, removedBy, Kernel.Admission.Flow.interruption, interrupts, ite_true, located, Option.map_some,
      Option.toList_some, List.mem_singleton]
  | passes _ => cases removed
  | released _ => cases removed
  | completes element =>
    simp only [ofLaw, removedBy]
    rcases removed with escapes | ⟨single, rfl, loop, loops, conditioned, waits⟩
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
        rcases either with interrupts | ⟨thrown, ⟨header, payload, has, throws⟩, terminates⟩
        · simp only [ground.faithful.interrupts element interrupts, Bool.true_or]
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

/-- What an element the checked walk runs makes beside its own way is settled: the checker refuses an answer where it is
not. -/
theorem besides_checked {reading : Reading} {program : Program} (ground : Grounded reading program)
    {walk : Kernel.Admission.Flow.Walk} {begun : List Kernel.Admission.Flow.Visit}
    (checked : (checkedWalk reading program walk begun).checked = true) {element : Element}
    (seated : element ∈ program.elements) {visit : Laws.Flow.Visit} {chain : List ElementId}
    (taken : (ofLaw visit, chain) ∈ (closureWalk reading program walk begun).taken)
    (ran : visit = .completes element ∨ (visit = .enters element ∧ stopsAt reading walk element = false)) :
    (besidesChecked reading program element).isSome = true := by
  have checked : Kernel.Admission.Flow.walkChecked reading program walk begun
    (closureWalk reading program walk begun).taken = true := checked
  simp only [Kernel.Admission.Flow.walkChecked, Bool.and_eq_true, List.all_eq_true] at checked
  have closing := checked.1.1.2 _ taken
  have beside : ∀ {beside : List Kernel.Admission.Flow.Taken},
      Kernel.Admission.Flow.beyondAlongChecked reading program element chain = some beside →
        (besidesChecked reading program element).isSome = true := fun made => by
    unfold Kernel.Admission.Flow.beyondAlongChecked at made
    obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp made
    obtain ⟨_, besides, _⟩ := Option.map_eq_some_iff.mp rest
    rw [besides]; rfl
  have own : Seated program visit := by rcases ran with rfl | ⟨rfl, _⟩ <;> exact seated
  simp only [canonicalVisit_of_key ground.canonical own rfl, Option.bind_some] at closing
  obtain ⟨following, next, _⟩ := (Option.any_eq_true _ _).mp closing
  rcases ran with rfl | ⟨rfl, goes⟩
  · simp only [ofLaw, Kernel.Admission.Flow.walkNext] at next
    obtain ⟨_, made, _⟩ := Option.map_eq_some_iff.mp next
    exact beside made
  · have goes : (walk.stop element && !Kernel.Admission.Flow.runsThrough reading element) = false := goes
    simp only [ofLaw, Kernel.Admission.Flow.walkNext, goes, Bool.false_eq_true, ite_false] at next
    obtain ⟨_, made, _⟩ := Option.map_eq_some_iff.mp next
    exact beside made

section
variable {reading : Reading} {program : Program} (ground : Grounded reading program) {unit : Laws.Flow.WorkUnit}
  {walk : Kernel.Admission.Flow.Walk} {begun : List Kernel.Admission.Flow.Visit} (follows : Follows program unit walk begun)
  (checked : (checkedWalk reading program walk begun).checked = true)
include ground follows checked

/-- Every visit the law's unit reaches, the checked walk took and counted, with its chain. -/
theorem walked_counted {visit : Laws.Flow.Visit} {chain : List ElementId}
    (reached : Laws.Flow.Walked program unit visit chain) :
    Seated program visit ∧ (ofLaw visit, chain) ∈ (closureWalk reading program walk begun).taken ∧
      Counted reading program walk (closureWalk reading program walk begun) (ofLaw visit) chain := by
  have wide := walked_widen follows.within reached
  have seated : Seated program visit := walked_seated (fun visit begins => (follows.started visit begins).1) reached
  obtain ⟨member, inside, key, tagged⟩ := walkChecked_sound ground.canonical ground.faithful checked
    (unit := { unit with walk := lawWalk walk }) rfl follows.waits
    (fun visit begins => ⟨(follows.started visit begins).1, _, (follows.started visit begins).2, rfl⟩) wide
  have same := owned_unique ground.canonical (closureWalk_owns follows.owned member inside) seated key
  have taken : (ofLaw visit, chain) ∈ (closureWalk reading program walk begun).taken := by
    obtain ⟨_, _⟩ := member
    cases same; cases tagged; exact inside
  exact ⟨seated, taken, closureWalk_counts.1 _ taken⟩

theorem footprint_covered {visit : Laws.Flow.Visit} {chain : List ElementId}
    (reached : Laws.Flow.Walked program unit visit chain) {found : Footprint}
    (account : Laws.Flow.VisitFootprint program unit.walk chain visit found) :
    NamesWithin found.reads (checkedWalk reading program walk begun).footprint.reads ∧
      NamesWithin found.writes (checkedWalk reading program walk begun).footprint.writes := by
  obtain ⟨seated, _, counted⟩ := walked_counted ground follows checked reached
  show NamesWithin _ (closureWalk reading program walk begun).footprint.reads ∧
    NamesWithin _ (closureWalk reading program walk begun).footprint.writes
  have runs : ∀ {run : Footprint}, Laws.Flow.VisitRun program (lawWalk walk) visit run →
      NamesWithin run.reads (closureWalk reading program walk begun).footprint.reads ∧
        NamesWithin run.writes (closureWalk reading program walk begun).footprint.writes := fun run =>
    let ⟨reads, writes⟩ := run_counted ground.faithful run
    ⟨reads.trans counted.reads, writes.trans counted.writes⟩
  rcases (account_same follows.within).1 account with run | ⟨names, read, rfl⟩
  · exact runs run
  refine ⟨?_, .empty _⟩
  rcases read with lifetime | ⟨run, wakes, subscription, trigger, ran, caught, others⟩
  · cases lifetime with
    | opens held conditioned =>
      exact (((subscriptionNames_holds (heldSubscriptions_mem held)).1 _ conditioned).left).trans counted.lifetime
    | evaluates held =>
      exact (((subscriptionNames_holds (heldSubscriptions_mem held)).2 rfl).left).trans counted.lifetime
    | @runsThrough element _ _ going held conditioned =>
      have goes : stopsAt reading walk element = false := stop_false ground.faithful going
      have lifetime := counted.lifetime
      simp only [ofLaw, lifetimeNames, goes, Bool.false_eq_true, ite_false] at lifetime
      exact (((subscriptionNames_holds (heldSubscriptions_mem held)).1 _ conditioned).right).trans lifetime
    | completes held conditioned =>
      exact ((subscriptionNames_holds (heldSubscriptions_mem held)).1 _ conditioned).trans counted.lifetime
    | removes removed removes located carries conditioned =>
      obtain ⟨withdrawal, inside, rfl⟩ := withdraws_removed ground seated removed
      exact (endedBy_holds ground.canonical inside removes located carries conditioned).trans counted.ended
  · obtain ⟨truth, has, conditioned, rfl⟩ := others
    exact (wokenReads_holds (runs ran).2 caught truth has conditioned).trans closureWalk_counts.2

/-- **A checked closure covers the account of its unit.** -/
theorem checkedWalk_covers : Covers program (unit.account program) (checkedWalk reading program walk begun) := by
  have acts : ∀ {element : Element}, Laws.Flow.Acts program unit element → element ∈ program.elements ∧
      element.header.id ∈ (closureWalk reading program walk begun).completed ∧
        (besidesChecked reading program element).isSome = true := by
    rintro element (⟨chain, reached⟩ | ⟨⟨chain, reached⟩, going⟩)
    · obtain ⟨seated, taken, counted⟩ := walked_counted ground follows checked reached
      exact ⟨seated, counted.completed element (.inl rfl), besides_checked ground checked seated taken (.inl rfl)⟩
    · obtain ⟨seated, taken, counted⟩ := walked_counted ground follows checked reached
      have goes : stopsAt reading walk element = false := stop_false ground.faithful (stops_same follows.within ▸ going)
      exact ⟨seated, counted.completed element (.inr ⟨rfl, goes⟩), besides_checked ground checked seated taken (.inr ⟨rfl, goes⟩)⟩
  have uses : ∀ used, unit.uses program used → ∃ use ∈ (checkedWalk reading program walk begun).uses,
      (useOf use).thing = used.thing ∧ (useOf use).named = used.named ∧ (used.takes = true → use.takes = true) := by
    intro used uses
    refine usesOf_sound ground.faithful routing_waits (acts := Laws.Flow.Acts program unit) (names := Laws.Flow.Writing program unit)
      (fun element act => ⟨ground.canonical.element element (acts act).1, (acts act).2.1⟩) ?_ ?_ uses
    · rintro names ⟨visit, chain, found, reached, account, rfl⟩
      exact (footprint_covered ground follows checked reached account).2
    · intro element found act compensates handles
      obtain ⟨seated, _, beside⟩ := acts act
      obtain ⟨_, made⟩ := Option.isSome_iff_exists.mp beside
      simp only [Kernel.Admission.Flow.besidesChecked, ground.faithful.compensates element compensates, ite_true] at made
      obtain ⟨_, handlers, _⟩ := Option.bind_eq_some_iff.mp made
      obtain ⟨_, checkedHandlers, _⟩ := Option.map_eq_some_iff.mp handlers
      exact handlersOf_sound ground.canonical ground.faithful seated checkedHandlers handles
  exact {
    footprint := fun found ⟨visit, chain, reached, account⟩ => footprint_covered ground follows checked reached account
    withdraws := fun region ⟨visit, chain, reached, removed⟩ => by
      obtain ⟨seated, _, counted⟩ := walked_counted ground follows checked reached
      obtain ⟨withdrawal, inside, same⟩ := withdraws_removed ground seated ((account_same follows.within).2 removed)
      exact ⟨withdrawal, counted.removed withdrawal inside, same⟩
    exposed := fun id exposed => by
      rcases exposed with ⟨element, rfl, shared⟩ | ⟨used, acted, rfl⟩
      · exact .inl (checkedWalk_exposed_sound ground.canonical ground.faithful checked
          (unit := { unit with walk := lawWalk walk }) rfl follows.waits
          (fun visit begins => ⟨(follows.started visit begins).1, _, (follows.started visit begins).2, rfl⟩)
          (walked_widen follows.within shared))
      · obtain ⟨use, inside, thing, _⟩ := uses used acted
        refine .inr ⟨use, inside, ?_⟩
        rw [← thing]
        simp only [useOf]
        split <;> rfl
    uses
    opened := fun id ⟨element, same, chain, reached⟩ => by
      obtain ⟨_, _, counted⟩ := walked_counted ground follows checked reached
      exact same ▸ (counted.begun element rfl).1
    recorded := fun id ⟨element, act, records⟩ => ⟨element.header.id, (acts act).2.1, records⟩
    ended := fun id ⟨element, same, hosts, act⟩ => by
      subst same
      exact ⟨(acts act).2.1, by simp only [ground.canonical.element element (acts act).1, Option.any_some, hosts]⟩
    kept := fun _ none => none }

end

end Kernel.Laws.Admission.Flow
