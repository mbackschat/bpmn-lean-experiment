module

public import Kernel.Admission.Flow.Concurrency
public import Kernel.Laws.Admission.Flow.Check
public import Kernel.Laws.Admission.Flow.Occurrences
public import Kernel.Laws.Admission.Flow.Crossing
import all Kernel.Admission.Flow.Concurrency

-- guard-exception(10): the laws read `Admission.Flow.Concurrency`'s bodies, which only this module may open (guard 5). A
-- further split needs each mechanism's check in an executable module of its own, as `Occurrences` has.

/-! # Laws of the concurrency checks: what an admitted program queues together is apart

A mechanism's check compares two closures by `conflict` and, where the units leave Signal subscriptions open, the two closures
a later broadcast starts. `races_sound` and `interferes_sound` read the first as the law's `Races` and `Interferes`
(`Kernel.Laws.Flow`) of any two accounts the closures cover (`Covers`), both ways in `conflict_free`, and `startedBy_covers`
the second, where the broadcast took no more than the law says.

One theorem per mechanism of `QueuingMechanism` follows, each from the mechanism's own check (`branches_apart`,
`entered_apart`, `signalled_apart` and their like), with a path against a second occurrence of itself (`twin_free`). A check
leaves a pair out where it finds a level that holds one token at a time (`solitary_sound`), that runs once along one token's
path (`runsOnce_sound`), or a thing that cannot be open twice (`openTwice_of`); where admission excuses, the law does. -/

public section

namespace Kernel.Laws.Admission.Flow

open Kernel Kernel.Laws.IL
open Kernel.Admission.Flow (Closure Reading ancestors awaitsStimulus callers callersOf catchersChecked chainOf
  checkedWalk closureWalk handler handlersEnded mayRemove onwardVisits opened originsOf reaches routing runsThrough)
open Kernel.Admission.Flow.Concurrency (againstHolders againstItself armedOn armingFanOut branchesAgainst
  compensationFanOut concurrentBranches conflict continuation disarmedByFinish encompasses escalationFanOut fanOutConflict
  Holding heldWalk holding implicitFanOut inclusiveJoin instanceClosure joinBetween meetsSibling pairConflict parallelJoin placeOf rejoinFanOut
  resumption signalFanOut startedBy surelyHeard takenBy wanders writeFanOut)
open Kernel.Admission.Flow.Occurrences (anchorOf arrivesTwice atOrAround closedAt concurrentLevel contested
  enclosingAcross excludes firstWithdrawals handlesOnce heldAgain heldBeside heldTwice holders holdsAlone holdsWriter
  lasting levelOnce openTwice pendingApart preempts prevents recordsOnce runsOnce runsTwice sharedBy solitary
  withdrawsHostBoundary)
open Kernel.Admission.Flow.Level (entryBlock)

/-! ## The table over standing things -/

/-- **Two units the law says race, the check refuses.** -/
theorem races_sound {program : Program} {own other : Laws.Flow.Account} {ours theirs : Kernel.Admission.Flow.Closure}
    (covered : Covers program own ours) (covers : Covers program other theirs) (races : Laws.Flow.Races own other) :
    ours.footprint.races theirs.footprint = true := by
  obtain ⟨one, two, mine, ⟨yours, races⟩⟩ := races
  obtain ⟨reads, writes⟩ := covered.footprint one mine
  obtain ⟨otherReads, otherWrites⟩ := covers.footprint two yours
  exact NamesWithin.races reads writes otherReads otherWrites races

theorem encompasses_of {program : Program} (canonical : Canonical program) {root id : ElementId}
    (inside : Laws.Flow.Encompasses program root id) : Kernel.Admission.Flow.Concurrency.encompasses program root id = true := by
  unfold Kernel.Admission.Flow.Concurrency.encompasses
  exact removesChecked_of canonical inside

/-- A use the law says conflicts with the other unit's acts on the thing, admission's table refuses. -/
theorem contends_sound {program : Program} (canonical : Canonical program) {other : Laws.Flow.Account}
    {closure : Kernel.Admission.Flow.Closure} (covers : Covers program other closure) {used : Laws.Flow.Use}
    {use : Kernel.Admission.Flow.Use} (thing : (useOf use).thing = used.thing) (named : (useOf use).named = used.named)
    (takes : used.takes = true → use.takes = true) (holds : Laws.Flow.Contends used other.toHandling) :
    Kernel.Admission.Flow.Concurrency.contends program use closure = true := by
  obtain ⟨tag, id, taking⟩ := use
  unfold Kernel.Admission.Flow.Concurrency.contends
  refine Bool.or_eq_true_iff.mpr ?_
  rcases holds with ⟨found, uses, same, either⟩ | ⟨unnamed, acted⟩
  · refine .inl ?_
    obtain ⟨⟨tag', id', taking'⟩, inside, thing', ⟨_, takes'⟩⟩ := covers.uses found uses
    refine List.any_eq_true.mpr ⟨_, inside, ?_⟩
    have alike := (thing'.trans same).trans thing.symm
    have taken : (taking' || taking) = true := Bool.or_eq_true_iff.mpr (either.imp takes' takes)
    clear thing thing'
    cases tag <;> cases tag' <;> simp_all [useOf] <;> decide +kernel
  · refine .inr ?_
    rw [← thing] at acted
    rw [← named] at unnamed
    cases tag with
    | writes => cases unnamed
    | signals =>
      rcases acted with opens | ends
      · simp only [List.contains_iff_mem.mpr (covers.opened id opens), Bool.true_or]
      · obtain ⟨inside, host⟩ := covers.ended id ends
        simp only [host, List.contains_iff_mem.mpr inside, Bool.and_self, Bool.or_true]
    | compensates =>
      rcases acted with opens | ends
      · obtain ⟨done, inside, same | around⟩ := covers.recorded id opens
        · exact List.any_eq_true.mpr ⟨done, inside, by simp only [same, BEq.rfl, Bool.true_or]⟩
        · exact List.any_eq_true.mpr ⟨done, inside, by simp only [encompasses_of canonical around, Bool.or_true]⟩
      · exact absurd ends (covers.kept id)

/-- **Two units the law says interfere, the check refuses.** -/
theorem interferes_sound {reading : Reading} {program : Program} (ground : Grounded reading program) {own other : Laws.Flow.Account}
    {ours theirs : Kernel.Admission.Flow.Closure} (covered : Covers program own ours) (covers : Covers program other theirs)
    (holds : Laws.Flow.Interferes program own other) :
    Kernel.Admission.Flow.Concurrency.interferes reading program ours theirs = true := by
  unfold Kernel.Admission.Flow.Concurrency.interferes
  refine Bool.or_eq_true_iff.mpr ?_
  rcases holds with ⟨region, id, withdraws, ⟨exposed, removes⟩⟩ | ⟨used, uses, contends⟩
  · refine .inl ?_
    obtain ⟨withdrawal, inside, rfl⟩ := covered.withdraws region withdraws
    have may := mayRemove_of ground.canonical (begins_handlers ground) removes
    refine List.any_eq_true.mpr ⟨withdrawal, inside, Bool.or_eq_true_iff.mpr ?_⟩
    rcases covers.exposed id exposed with reached | ⟨use, held, rfl⟩
    · exact .inl (List.any_eq_true.mpr ⟨id, reached, may⟩)
    · exact .inr (List.any_eq_true.mpr ⟨use, held, may⟩)
  · obtain ⟨use, inside, thing, ⟨named, takes⟩⟩ := covered.uses used uses
    exact .inr (List.any_eq_true.mpr ⟨use, inside, contends_sound ground.canonical covers thing named takes contends⟩)

/-! ## What each check searches under the order-invariant schedule -/

theorem concurrentBranches_scheduled {reading : Reading} {program : Program} {flow : Flow}
    (scheduled : program.options.branchSchedule = .orderInvariant) :
    Kernel.Admission.Flow.Concurrency.concurrentBranches reading program flow =
      if !((program.element? flow.source).bind (·.gateway?)).all fun (_, payload) =>
        (Kernel.Admission.Flow.routing payload).concurrent then none
      else
        let origin := program.element? flow.source <|> (program.boundary? flow.source).map (·.1)
        let unit := holding reading program origin (Kernel.Admission.Flow.Occurrences.sharedBy program origin origin)
          ((Kernel.Admission.Flow.Level.sourceBlock program flow.source).map (·.1))
        let branch (start : FlowId) : Kernel.Admission.Flow.Closure := heldWalk reading program
          { unit with walk := { unit.walk with mayWait := Kernel.Admission.Flow.Occurrences.heldBeside reading program flow.source } }
          ((Kernel.Admission.Flow.flowTargets program [start]).map Kernel.Admission.Flow.Visit.enters)
        Kernel.Admission.Flow.Concurrency.branchesAgainst reading program unit (branch flow.id)
          (((Kernel.Admission.Flow.leaving program flow.source).filter (· != flow.id)).map branch) := by
  unfold Kernel.Admission.Flow.Concurrency.concurrentBranches
  simp only [scheduled]

/-- The check that finds nothing at an element found nothing for any mechanism that queues there. -/
theorem fanOutConflict_scheduled {reading : Reading} {program : Program} {element : Element}
    (scheduled : program.options.branchSchedule = .orderInvariant)
    (free : Kernel.Admission.Flow.Concurrency.fanOutConflict reading program element = none) :
    ∀ mechanism ∈ QueuingMechanism.all.filter (·.queuedAt == .element),
      Kernel.Admission.Flow.Concurrency.mechanismConflict mechanism reading program element = none := by
  unfold Kernel.Admission.Flow.Concurrency.fanOutConflict at free
  rw [scheduled] at free
  exact List.findSome?_eq_none_iff.mp free

/-! ## Two closures `conflict` frees -/

/-- Neither of two units races with the other or acts on its work: what `Laws.Flow.Apart` says of each pair. -/
@[expose] def Freed (program : Program) (left right : Laws.Flow.Account) : Prop :=
  ¬ Laws.Flow.Races left right ∧ ¬ Laws.Flow.Interferes program left right ∧ ¬ Laws.Flow.Interferes program right left

/-- **Two units whose closures `conflict` frees are apart.** -/
theorem conflict_free {reading : Reading} {program : Program} (ground : Grounded reading program) {own other : Laws.Flow.Account} {ours theirs : Closure}
    (free : conflict reading program ours theirs = none) (covered : ours.checked = true → Covers program own ours)
    (covers : theirs.checked = true → Covers program other theirs) : Freed program own other := by
  unfold Kernel.Admission.Flow.Concurrency.conflict at free
  split at free
  · cases free
  · rename_i checked
    simp only [Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, not_or, Bool.not_eq_false] at checked
    split at free
    · cases free
    · rename_i quiet
      split at free
      · cases free
      · rename_i apart
        simp only [Bool.or_eq_true, not_or] at apart
        exact ⟨fun races => quiet (races_sound (covered checked.1) (covers checked.2) races),
          fun acts => apart.1 (interferes_sound ground (covered checked.1) (covers checked.2) acts),
          fun acts => apart.2 (interferes_sound ground (covers checked.2) (covered checked.1) acts)⟩

theorem idle_still {program : Program} {unit : Laws.Flow.WorkUnit} (idle : ∀ visit, ¬ unit.start visit)
    {visit : Laws.Flow.Visit} {chain : List ElementId} : ¬ Laws.Flow.Walked program unit visit chain := by
  intro walked
  induction walked with
  | start begins => exact idle _ begins
  | _ => assumption

/-- A unit that starts nowhere does nothing, so the empty closure covers it. -/
theorem idle_covers {program : Program} {unit : Laws.Flow.WorkUnit} (idle : ∀ visit, ¬ unit.start visit)
    {taken : Laws.Flow.Thing → Prop} : Covers program ((unit.account program).startedBy taken) { checked := true } := by
  have still : ∀ {visit chain}, ¬ Laws.Flow.Walked program unit visit chain := idle_still idle
  have quiet : ∀ element, ¬ Laws.Flow.Acts program unit element := by
    rintro element (⟨_, reached⟩ | ⟨⟨_, reached⟩, _⟩) <;> exact still reached
  have unused : ∀ used, ¬ unit.uses program used := by
    intro used uses
    cases uses with
    | signals acts => exact quiet _ acts
    | writes written =>
      obtain ⟨_, _, _, ⟨reached, _⟩⟩ := written
      exact still reached
    | compensates acts => exact quiet _ acts
  exact {
    footprint := fun _ ⟨_, _, reached, _⟩ => absurd reached still
    withdraws := fun _ ⟨_, _, reached, _⟩ => absurd reached still
    exposed := by
      rintro id (⟨_, _, reached | ⟨_, reached⟩⟩ | ⟨used, uses, _⟩)
      · exact absurd reached still
      · exact absurd reached still
      · exact absurd uses (unused used)
    uses := fun _ ⟨was, uses, _⟩ => absurd uses (unused was)
    opened := fun _ ⟨_, _, ⟨_, reached⟩⟩ => absurd reached still
    recorded := fun _ ⟨_, acts, _⟩ => absurd acts (quiet _)
    ended := fun _ ⟨_, _, ⟨_, acts⟩⟩ => absurd acts (quiet _)
    kept := fun _ ended => ended }

/-- What the empty closure covers is apart from everything. -/
theorem freed_of_idle {program : Program} {own other : Laws.Flow.Account} (idle : Covers program own { checked := true }) :
    Freed program own other ∧ Freed program other own := by
  have races : ¬ Laws.Flow.Races own other := by
    rintro ⟨found, with_, mine, ⟨_, races⟩⟩
    obtain ⟨reads, writes⟩ := idle.footprint found mine
    have clash := NamesWithin.races reads writes (.refl _) (.refl _) races
    rw [empty_races] at clash
    cases clash
  have acts : ¬ Laws.Flow.Interferes program own other := by
    rintro (⟨region, _, withdraws, _⟩ | ⟨used, uses, _⟩)
    · obtain ⟨_, inside, _⟩ := idle.withdraws region withdraws; cases inside
    · obtain ⟨_, inside, _⟩ := idle.uses used uses; cases inside
  have others : ¬ Laws.Flow.Interferes program other own := by
    rintro (⟨_, id, _, ⟨exposed, _⟩⟩ | ⟨⟨thing, _, _⟩, _, ⟨found, uses, _⟩ | ⟨_, acted⟩⟩)
    · rcases idle.exposed id exposed with inside | ⟨_, inside, _⟩ <;> cases inside
    · obtain ⟨_, inside, _⟩ := idle.uses found uses; cases inside
    · cases thing with
      | subscriptions id =>
        rcases acted with opens | ends
        · cases idle.opened id opens
        · cases (idle.ended id ends).1
      | records id =>
        rcases acted with opens | ends
        · obtain ⟨_, inside, _⟩ := idle.recorded id opens; cases inside
        · exact idle.kept id ends
  exact ⟨⟨races, acts, others⟩, ⟨fun ⟨one, two, mine, ⟨yours, clash⟩⟩ => races ⟨two, one, yours, mine, races_symm clash⟩,
    others, acts⟩⟩

/-! ## What a broadcast took -/

/-- What admission says a broadcast took, the law's broadcast of any Signal it is one with took. -/
theorem takenBy_taken {reading : Reading} {program : Program} {thrown signal : SignalTrigger}
    (same : Laws.Flow.SameSignal program thrown signal) {id : ElementId} (inside : id ∈ takenBy reading program (some thrown)) :
    Laws.Flow.Taken program signal (.subscriptions id) := by
  unfold Kernel.Admission.Flow.Concurrency.takenBy at inside
  obtain ⟨visit, held, anchored⟩ := List.mem_flatMap.mp inside
  obtain ⟨caught, takes⟩ := List.mem_filter.mp held
  obtain ⟨element, member, caught⟩ := List.mem_flatMap.mp caught
  obtain ⟨own, rfl, catching⟩ := catching_of caught
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at takes
  have hears : ∀ subscription : Subscription, (triggerView subscription.trigger).signal.any (surelyHeard program thrown) = true →
      Laws.Flow.SurelyHears program signal subscription := by
    intro subscription heard
    obtain ⟨caught, has, heard⟩ := (Option.any_eq_true _ _).mp heard
    unfold Kernel.Admission.Flow.Concurrency.surelyHeard at heard
    split at heard
    · rename_i named
      simp only [Bool.and_eq_true, beq_iff_eq] at heard
      obtain ⟨reference, named'⟩ := Option.isSome_iff_exists.mp heard.1
      exact ⟨named, caught, reference, has, (same named) ▸ named', heard.2 ▸ named'⟩
    · cases heard
  refine ⟨own, id, ⟨element, member, ?_⟩, fun started same => ?_, ?_, ⟨anchors_of anchored, rfl⟩⟩
  · cases catching with
    | caught has listens picked => exact .caught has listens (hears _ picked)
    | attached has inside picked => exact .attached has inside (hears _ picked)
    | started starting picked => exact .started starting (hears _ picked)
  · rw [same] at takes
    exact absurd takes.1 (by simp [ofLaw])
  · cases own with
    | completes _ => trivial
    | fires boundary => exact takesSubscription_fires.symm.trans takes.2
    | enters _ => exact absurd takes.1 (by simp [ofLaw])
    | passes _ => cases catching
    | released _ => cases catching

/-- A closure that covers a unit covers it as a broadcast starts it, where admission's broadcast took no more. -/
theorem startedBy_covers {program : Program} {account : Laws.Flow.Account} {closure : Closure} {held : List ElementId}
    {taken : Laws.Flow.Thing → Prop} (took : ∀ id ∈ held, taken (.subscriptions id)) (covers : Covers program account closure) :
    Covers program (account.startedBy taken) (startedBy held closure) := by
  have uses : ∀ used, (account.startedBy taken).uses used → ∃ use ∈ (startedBy held closure).uses,
      (useOf use).thing = used.thing ∧ (useOf use).named = used.named ∧ (used.takes = true → use.takes = true) := by
    rintro used ⟨was, inside, thing, ⟨named, takes⟩⟩
    obtain ⟨use, listed, thing', ⟨named', takes'⟩⟩ := covers.uses was inside
    refine ⟨_, List.mem_map.mpr ⟨use, listed, rfl⟩, ?_⟩
    split
    · rename_i cleared
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.contains_iff_mem] at cleared
      obtain ⟨tag, id, taking⟩ := use
      refine ⟨?_, ?_, fun takes'' => absurd ?_ (takes.mp takes'').2⟩
      · rw [thing, ← thing']; cases tag <;> rfl
      · rw [named, ← named']; cases tag <;> rfl
      · rw [← thing']
        have same : (useOf { tag, id, takes := taking }).thing = .subscriptions id := by
          cases tag
          · rfl
          · rfl
          · exact absurd rfl cleared.1
        rw [same]
        exact took id cleared.2
    · exact ⟨thing'.trans thing.symm, named'.trans named.symm, fun takes'' => takes' (takes.mp takes'').1⟩
  exact {
    footprint := covers.footprint
    withdraws := covers.withdraws
    exposed := fun id exposed => (covers.exposed id exposed).imp (fun begun => begun) fun ⟨use, listed, same⟩ =>
      ⟨_, List.mem_map.mpr ⟨use, listed, rfl⟩, by split <;> exact same⟩
    uses
    opened := covers.opened
    recorded := covers.recorded
    ended := covers.ended
    kept := covers.kept }

/-- A write's wakes hold nothing a broadcast took. -/
theorem startedBy_nothing (account : Laws.Flow.Account) : account.startedBy (fun _ => False) = account := by
  have same : (account.startedBy (fun _ => False)).uses = account.uses := by
    funext used
    refine propext ⟨?_, fun uses => ⟨used, uses, rfl, rfl, by simp only [not_false_eq_true, and_true]⟩⟩
    rintro ⟨was, uses, thing, ⟨named, takes⟩⟩
    simp only [not_false_eq_true, and_true] at takes
    have equal : used = was := by
      obtain ⟨_, _, _⟩ := used
      obtain ⟨_, _, _⟩ := was
      cases thing; cases named
      cases (Bool.eq_iff_iff.mpr takes : _ = _)
      rfl
    exact equal ▸ uses
  cases account
  simp only [Laws.Flow.Account.startedBy] at same ⊢
  rw [same]

/-! ## A unit's walk below the holders it shares -/

/-- `holding` is how admission walks `unit`: its sure holders stop the law's ascent too, and last. -/
@[expose] def Surely (unit : Laws.Flow.WorkUnit) (holding : Holding) : Prop :=
  ∀ id ∈ holding.sure, ¬ unit.walk.ascendsInto id ∧ unit.lasts id

/-- A unit that may go on in another occurrence of what holds its start, a checked closure that follows it says so. -/
theorem wanders_of {reading : Reading} {program : Program} (ground : Grounded reading program) {unit : Laws.Flow.WorkUnit}
    {walk : Kernel.Admission.Flow.Walk} {begun : List Kernel.Admission.Flow.Visit} (follows : Follows program unit walk begun)
    (checked : (checkedWalk reading program walk begun).checked = true) (wander : Laws.Flow.Wanders program unit) :
    wanders (checkedWalk reading program walk begun) = true := by
  unfold Kernel.Admission.Flow.Concurrency.wanders
  refine Bool.or_eq_true_iff.mpr ?_
  rcases wander with ⟨used, host, uses, same⟩ | ⟨element, chain, reached⟩
  · obtain ⟨⟨tag, id, takes⟩, inside, thing, _⟩ := (checkedWalk_covers ground follows checked).uses used uses
    refine .inl (List.any_eq_true.mpr ⟨_, inside, ?_⟩)
    rw [same] at thing
    cases tag with
    | signals => rfl
    | writes => rfl
    | compensates => cases thing
  · obtain ⟨_, _, taken, _⟩ := walked_counted ground follows checked reached
    exact .inr (List.any_eq_true.mpr ⟨_, checkedWalk_taken ▸ taken, rfl⟩)

section
variable {reading : Reading} {program : Program} (ground : Grounded reading program) {unit : Laws.Flow.WorkUnit} {holding : Holding}
  {begun : List Kernel.Admission.Flow.Visit} (follows : Follows program unit holding.walk begun) (surely : Surely unit holding)
  {before : Prop} {wandered : Bool} (earlier : before → wandered = true)
include ground follows surely earlier

/-- **The walk `heldWalk` answers with follows the unit the law holds**: it widened wherever the law does. -/
theorem heldWalk_follows : ∃ walk : Kernel.Admission.Flow.Walk,
    heldWalk reading program holding begun wandered = checkedWalk reading program walk begun ∧ walk.stop = holding.walk.stop ∧
      ((checkedWalk reading program walk begun).checked = true → Follows program (Laws.Flow.held program unit before) walk begun) := by
  unfold Kernel.Admission.Flow.Concurrency.heldWalk
  simp only
  split
  · refine ⟨_, rfl, rfl, fun _ => ⟨⟨follows.within.stop, follows.within.ascends, fun id into => ?_⟩, follows.waits, follows.started,
      follows.owned⟩⟩
    refine Bool.not_eq_true' _ ▸ Bool.eq_false_iff.mpr fun sure => ?_
    obtain ⟨stops, lasts⟩ := surely id (List.contains_iff_mem.mp sure)
    exact into.elim stops fun wide => wide.2 lasts
  · rename_i still
    simp only [Bool.or_eq_true, not_or] at still
    refine ⟨_, rfl, rfl, fun checked => ⟨⟨follows.within.stop, follows.within.ascends, fun id into => ?_⟩, follows.waits,
      follows.started, follows.owned⟩⟩
    rcases into with into | ⟨before | wander, _⟩
    · exact follows.within.into id into
    · exact absurd (earlier before) still.1
    · exact absurd (wanders_of ground follows checked wander) still.2

theorem heldWalk_covers (checked : (heldWalk reading program holding begun wandered).checked = true) :
    Covers program ((Laws.Flow.held program unit before).account program) (heldWalk reading program holding begun wandered) := by
  obtain ⟨walk, same, _, follows⟩ := heldWalk_follows ground follows surely earlier
  rw [same] at checked ⊢
  exact checkedWalk_covers ground (follows checked) checked

theorem heldWalk_wanders (checked : (heldWalk reading program holding begun wandered).checked = true)
    (wander : Laws.Flow.Wanders program (Laws.Flow.held program unit before)) :
    wanders (heldWalk reading program holding begun wandered) = true := by
  obtain ⟨walk, same, _, follows⟩ := heldWalk_follows ground follows surely earlier
  rw [same] at checked ⊢
  exact wanders_of ground (follows checked) checked wander

/-- A unit a token of which may end, a closure the checker accepted says so. -/
theorem heldWalk_ends (ends : Laws.Flow.Ends program (Laws.Flow.held program unit before)) :
    (!(heldWalk reading program holding begun wandered).checked || (heldWalk reading program holding begun wandered).ends) = true := by
  obtain ⟨walk, same, _, follows⟩ := heldWalk_follows ground follows surely earlier
  rw [same]
  cases checked : (checkedWalk reading program walk begun).checked with
  | false => rfl
  | true => exact checkedWalk_ends ground (follows checked) checked ends

theorem heldWalk_wakes (halts : HaltsWith reading program unit.walk holding.walk)
    (checked : (heldWalk reading program holding begun wandered).checked = true) {visit : Laws.Flow.Visit}
    (woken : Laws.Flow.Wakes program (Laws.Flow.held program unit before) visit) :
    Seated program visit ∧ ofLaw visit ∈ (heldWalk reading program holding begun wandered).wakes := by
  obtain ⟨walk, same, stop, follows⟩ := heldWalk_follows ground follows surely earlier
  rw [same] at checked ⊢
  refine wakes_listed ground (follows checked) checked (fun element seated stops => ?_) woken
  have halted := halts element seated stops
  rw [stopsAt_eq] at halted ⊢
  rwa [stop]

theorem heldWalk_own : ∀ visit ∈ (heldWalk reading program holding begun wandered).wakes, Owned program visit := by
  obtain ⟨walk, same, _⟩ := heldWalk_follows ground follows surely earlier
  rw [same]
  exact checkedWalk_wakes follows.owned

end

/-! ## Two paths one closure begins together -/

theorem conflict_checked {reading : Reading} {program : Program} {ours theirs : Closure} (free : conflict reading program ours theirs = none) :
    ours.checked = true ∧ theirs.checked = true := by
  unfold Kernel.Admission.Flow.Concurrency.conflict at free
  split at free
  · cases free
  · rename_i checked
    simpa only [Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, not_or, Bool.not_eq_false] using checked

/-- **Two paths `branchesAgainst` frees are apart**, in the closure that begins them and in each one a later broadcast
starts. -/
theorem branchesAgainst_free {reading : Reading} {program : Program} (ground : Grounded reading program)
    {own other : Laws.Flow.WorkUnit} {unit beside : Holding} {begun begun' : List Kernel.Admission.Flow.Visit}
    {others : List Closure}
    (free : branchesAgainst reading program unit (heldWalk reading program beside begun) others = none)
    (listed : heldWalk reading program beside begun' ∈ others)
    (follows : Follows program own beside.walk begun) (follows' : Follows program other beside.walk begun')
    (within : WalkWithin own.walk unit.walk ∧ WalkWithin other.walk unit.walk) (waits : ∀ element, unit.walk.mayWait element = true)
    (halts : HaltsWith reading program own.walk beside.walk ∧ HaltsWith reading program other.walk beside.walk)
    (alike : beside.sure = unit.sure) (surely : Surely own unit ∧ Surely other unit)
    {left right : Laws.Flow.Account} (pair : Laws.Flow.PathPair program own other left right) : Freed program left right := by
  unfold Kernel.Admission.Flow.Concurrency.branchesAgainst at free
  simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_none_iff] at free
  obtain ⟨together, later⟩ := free
  have first := List.findSome?_eq_none_iff.mp together _ listed
  have besides : Surely own beside ∧ Surely other beside :=
    ⟨fun id inside => surely.1 id (alike ▸ inside), fun id inside => surely.2 id (alike ▸ inside)⟩
  cases pair with
  | paths =>
    exact conflict_free ground first (heldWalk_covers ground follows besides.1 False.elim)
      (heldWalk_covers ground follows' besides.2 False.elim)
  | wakes signal =>
    obtain ⟨checked, checked'⟩ := conflict_checked first
    by_cases idle : ∀ visit, ¬ (Laws.Flow.wake program own signal).start visit
    · exact (freed_of_idle (idle_covers idle)).1
    by_cases idle' : ∀ visit, ¬ (Laws.Flow.wake program other signal).start visit
    · exact (freed_of_idle (idle_covers idle')).2
    obtain ⟨one, woken, subscription, ⟨has, caught, signals, same⟩⟩ := Classical.not_forall_not.mp idle
    obtain ⟨two, woken'⟩ := Classical.not_forall_not.mp idle'
    have listed' := (heldWalk_wakes ground follows besides.1 False.elim halts.1 checked woken).2
    obtain ⟨batch, made, inside, batched⟩ := broadcasts_covers (program := program)
      (List.mem_append_left (heldWalk reading program beside begun').wakes listed') ⟨subscription, has, signals⟩
    have equal := Laws.Flow.sameSignal_equivalence program
    have joins : ∀ visit, ofLaw visit ∈ (heldWalk reading program beside begun).wakes ++
        (heldWalk reading program beside begun').wakes → Laws.Flow.Broadcast program signal visit →
          batch.2.any (Kernel.Admission.Flow.visitKey · == Kernel.Admission.Flow.visitKey (ofLaw visit)) = true := by
      rintro visit member ⟨subscription', has', caught', signals', same'⟩
      exact List.any_eq_true.mpr ⟨_, broadcasts_closed made inside ⟨subscription, has, signals⟩ member
        ⟨subscription', has', signals'⟩ (equal.trans (equal.symm same) same'), beq_self_eq_true _⟩
    have starts : ∀ {path : Laws.Flow.WorkUnit} {begins : List Kernel.Admission.Flow.Visit}, Follows program path beside.walk begins →
        WalkWithin path.walk unit.walk → HaltsWith reading program path.walk beside.walk → Surely path beside →
        (heldWalk reading program beside begins).checked = true →
        (∀ visit ∈ (heldWalk reading program beside begins).wakes, visit ∈ (heldWalk reading program beside begun).wakes ++
          (heldWalk reading program beside begun').wakes) →
        Follows program
          { walk := path.walk, lasts := path.lasts
            start := fun visit => Laws.Flow.Wakes program (Laws.Flow.held program path) visit ∧ Laws.Flow.Broadcast program signal visit }
          unit.walk ((heldWalk reading program beside begins).wakes.filter
            fun visit => batch.2.any (Kernel.Admission.Flow.visitKey · == Kernel.Admission.Flow.visitKey visit)) := by
      intro path begins follows within halts surely checked among
      refine ⟨within, fun element _ _ => waits element, fun visit begins => ?_, fun visit held => ?_⟩
      · obtain ⟨seated, member⟩ := heldWalk_wakes ground follows surely False.elim halts checked begins.1
        exact ⟨seated, List.mem_filter.mpr ⟨member, joins visit (among _ member) begins.2⟩⟩
      · exact heldWalk_own ground follows surely (before := False) False.elim visit (List.mem_filter.mp held).1
    have ours := starts follows within.1 halts.1 besides.1 checked fun _ => List.mem_append_left _
    have theirs := starts follows' within.2 halts.2 besides.2 checked' fun _ => List.mem_append_right _
    have quiet := List.findSome?_eq_none_iff.mp (List.findSome?_eq_none_iff.mp later _ listed) batch made
    split at quiet
    · rename_i empty
      rcases Bool.or_eq_true_iff.mp empty with empty | empty
      · exact absurd (ours.started one ⟨woken, _, has, ⟨caught, signals, same⟩⟩).2 (by rw [List.isEmpty_iff.mp empty]; exact List.not_mem_nil)
      · exact absurd (theirs.started two woken').2 (by rw [List.isEmpty_iff.mp empty]; exact List.not_mem_nil)
    · have took : ∀ id ∈ takenBy reading program (some batch.1), Laws.Flow.Taken program signal (.subscriptions id) :=
        fun _ => takenBy_taken (equal.trans batched (equal.symm same))
      exact conflict_free ground quiet
        (fun now => startedBy_covers took (heldWalk_covers ground ours surely.1
          (heldWalk_wanders ground follows besides.1 False.elim checked) now))
        (fun now => startedBy_covers took (heldWalk_covers ground theirs surely.2
          (heldWalk_wanders ground follows' besides.2 False.elim checked') now))

/-! ## The walks of two units beside each other -/

/-- What a unit beside another stops at and ascends into, admission's walk does where `joined` names the join both
stop at and it shares no Scope the law says they do not. -/
theorem stoppingAt_within {join joined : Option ElementId} {shared : List ElementId} {apart : ElementId → Prop}
    {mayWait : Element → Bool} (joins : ∀ id, joined = some id → join = some id) (shares : ∀ id ∈ shared, apart id) :
    WalkWithin (Laws.Flow.stoppingAt join apart) (Kernel.Admission.Flow.Concurrency.stoppingAt joined shared mayWait) where
  stop element stopped := by
    simp only [Kernel.Admission.Flow.Concurrency.stoppingAt, Bool.or_eq_true] at stopped
    refine stopped.imp awaitsStimulus_iff.mp fun held => ?_
    obtain ⟨id, named, same⟩ := (Option.any_eq_true _ _).mp held
    exact beq_iff_eq.mp same ▸ joins id named
  ascends := rfl
  into id into := by
    simp only [Kernel.Admission.Flow.Concurrency.stoppingAt, Bool.not_eq_eq_eq_not, Bool.not_true]
    exact Bool.eq_false_iff.mpr fun held => into (shares id (List.contains_iff_mem.mp held))

/-- The join the law stops a unit at is a Gateway, so only a resumption it lacks is missed where admission names none. -/
theorem stoppingAt_halts {reading : Reading} {program : Program} (canonical : Canonical program) (errors : Exact reading program)
    {join joined : Option ElementId} {shared : List ElementId} {apart : ElementId → Prop} {mayWait : Element → Bool}
    (joins : ∀ id, join = some id → joined = some id ∨
      ∃ gate ∈ program.elements, gate.header.id = id ∧ gate.gateway?.isSome = true) :
    HaltsWith reading program (Laws.Flow.stoppingAt join apart)
      (Kernel.Admission.Flow.Concurrency.stoppingAt joined shared mayWait) := by
  rintro element seated ⟨stopped, waits⟩
  have runs : runsThrough reading element = false := Bool.eq_false_iff.mpr fun through => waits ?_
  rotate_left
  · exact of_runsThrough (errors.mayRunNone element) through
  have halts (held : (awaitsStimulus element || joined.any (· == element.header.id)) = true) :
      Kernel.Admission.Flow.stopsAt reading (Kernel.Admission.Flow.Concurrency.stoppingAt joined shared mayWait) element = true := by
    simp only [stopsAt_eq, Kernel.Admission.Flow.Concurrency.stoppingAt, held, runs, Bool.not_false, Bool.and_self]
  rcases stopped with waiting | closes
  · exact .inl (halts (by simp only [awaitsStimulus_iff.mpr waiting, Bool.true_or]))
  · rcases joins _ closes with named | ⟨gate, inside, same, gateway⟩
    · exact .inl (halts (by simp only [named, Option.any_some, beq_self_eq_true, Bool.or_true]))
    · cases unique canonical inside seated same
      exact .inr (Laws.Step.gateway?_alone gateway)

/-- The sure holders of what `element` begins below `shared` stop the law's ascent and last. -/
theorem holding_surely {reading : Reading} {program : Program} (resolve : TargetsResolve program) (ground : Grounded reading program)
    {element : Option Element} {shared : List ElementId} {join joined : Option ElementId} {start : Laws.Flow.Visit → Prop}
    {mayWait : Element → Prop} {apart lasts : ElementId → Prop} (shares : ∀ id ∈ shared, apart id)
    (last : ∀ id found, element = some found → (found ∈ program.elements → Laws.Flow.Lasts program found.header.id id) → lasts id) :
    Surely { walk := Laws.Flow.stoppingAt join apart, start, mayWait, lasts } (holding reading program element shared joined) :=
  fun id inside =>
    let ⟨listed, found, named, holds⟩ := lasting_sound resolve ground inside
    ⟨fun into => into (shares id listed), last id found named holds⟩

/-! ## What may be open twice, and a path against a second occurrence of itself -/

/-- **A path and a second occurrence of it are apart** where no write of it races itself, it removes no holder, and at a
holder open twice it meets no sibling. -/
theorem twin_free {reading : Reading} {program : Program} (ground : Grounded reading program) {account : Laws.Flow.Account}
    {closure : Closure} (covers : Covers program account closure) {held apart : ElementId → Prop}
    (quiet : closure.footprint.races closure.footprint = false)
    (stays : ∀ holder, held holder → closure.withdraws.any (fun withdrawal =>
      mayRemove program withdrawal (handlersEnded reading program withdrawal) holder) = false)
    (meets : ∀ holder, held holder → apart holder → meetsSibling reading program holder closure = false) :
    Freed program (account.twin program held apart) (account.twin program held apart) := by
  have keeps : ¬ Laws.Flow.Interferes program (account.twin program held apart) (account.twin program held apart) := by
    rintro (⟨region, id, withdraws, ⟨holds, removes⟩⟩ | ⟨used, ⟨uses, holder, holds, ⟨twice, outside⟩⟩, contends⟩)
    · obtain ⟨withdrawal, inside, rfl⟩ := covers.withdraws region withdraws
      have removed : closure.withdraws.any (fun withdrawal =>
          mayRemove program withdrawal (handlersEnded reading program withdrawal) id) = true :=
        List.any_eq_true.mpr ⟨withdrawal, inside, mayRemove_of ground.canonical (begins_handlers ground) removes⟩
      rw [stays id holds] at removed
      cases removed
    · obtain ⟨use, inside, thing, ⟨named, takes⟩⟩ := covers.uses used uses
      have conflicts := contends_sound ground.canonical covers thing named takes
        (contends.mono (own := (account.twin program held apart).toHandling) (other := account.toHandling) rfl rfl id
          (fun _ => id) (fun _ => id) fun found twin => ⟨found, twin.1, rfl, id⟩)
      have clear := meets holder holds twice
      unfold Kernel.Admission.Flow.Concurrency.meetsSibling at clear
      refine absurd (List.any_eq_true.mpr ⟨use, inside, Bool.and_eq_true_iff.mpr ⟨?_, conflicts⟩⟩)
        (Bool.eq_false_iff.mp (Bool.or_eq_false_iff.mp clear).2)
      refine Bool.not_eq_true' _ ▸ Bool.eq_false_iff.mpr fun own => ?_
      obtain ⟨compensates, within⟩ := Bool.and_eq_true_iff.mp own
      refine outside use.id ?_ (removes_of_checked ground.canonical ground.ended within)
      rw [← thing]
      simp only [useOf, beq_iff_eq.mp compensates, ite_true]
  refine ⟨fun races => ?_, keeps, keeps⟩
  have clash := races_sound covers covers races
  rw [quiet] at clash
  cases clash

/-- `twin_free` from the check `againstHolders`, whose holders hold the law's. -/
theorem againstHolders_free {reading : Reading} {program : Program} (resolve : TargetsResolve program)
    (ground : Grounded reading program) {account : Laws.Flow.Account} {closure : Closure} {holders : List ElementId}
    (free : againstHolders reading program holders (openTwice reading program) closure = none)
    (covers : closure.checked = true → Covers program account closure) {held : ElementId → Prop}
    (listed : ∀ holder, held holder → holder ∈ holders) (some_ : ∃ holder, held holder) :
    Freed program (account.twin program held (Laws.Flow.HeldTwice program))
      (account.twin program held (Laws.Flow.HeldTwice program)) := by
  unfold Kernel.Admission.Flow.Concurrency.againstHolders at free
  split at free
  · rename_i empty
    obtain ⟨holder, holds⟩ := some_
    rw [List.isEmpty_iff.mp empty] at listed
    cases listed holder holds
  · split at free
    · cases free
    · rename_i checked
      split at free
      · cases free
      · rename_i quiet
        split at free
        · cases free
        · rename_i apart
          simp only [Bool.or_eq_true, not_or] at apart
          refine twin_free ground (covers (by simpa only [Bool.not_eq_true', Bool.not_eq_false] using checked))
            (Bool.eq_false_iff.mpr quiet) (fun holder holds => Bool.eq_false_iff.mpr fun removed => apart.1 ?_)
            (fun holder holds twice => Bool.eq_false_iff.mpr fun meets => apart.2 ?_)
          · obtain ⟨withdrawal, inside, may⟩ := List.any_eq_true.mp removed
            exact List.any_eq_true.mpr ⟨withdrawal, inside, List.any_eq_true.mpr ⟨holder, listed holder holds, may⟩⟩
          · exact List.any_eq_true.mpr ⟨holder, listed holder holds,
              Bool.and_eq_true_iff.mpr ⟨openTwice_of resolve ground twice, meets⟩⟩

/-! ## Two units either way round -/

theorem Freed.symm {program : Program} {left right : Laws.Flow.Account} (freed : Freed program left right) :
    Freed program right left :=
  ⟨fun ⟨own, other, printed, ⟨printed', races⟩⟩ => freed.1 ⟨other, own, printed', printed, races_symm races⟩,
    freed.2.2, freed.2.1⟩

/-- Two distinct members of a list whose earlier members stand in a relation to its later ones stand in it one way. -/
theorem either_of_pairwise {α : Type} {related : α → α → Prop} :
    ∀ {list : List α}, list.Pairwise related → ∀ {first second : α}, first ∈ list → second ∈ list → first ≠ second →
      related first second ∨ related second first
  | [], _, _, _, inside, _, _ => absurd inside List.not_mem_nil
  | _ :: _, ordered, _, _, one, two, distinct => by
    obtain ⟨before, later⟩ := List.pairwise_cons.mp ordered
    rcases List.mem_cons.mp one with rfl | first <;> rcases List.mem_cons.mp two with rfl | second
    · exact absurd rfl distinct
    · exact .inl (before _ second)
    · exact .inr (before _ first)
    · exact either_of_pairwise later first second distinct

/-! ## What follows an element, and the path of one visit -/

/-- What a token leaving an element runs next, `continuation` covers. -/
theorem continuation_covers {reading : Reading} {program : Program} (ground : Grounded reading program) {element : Element}
    (checked : (continuation reading program element).checked = true) :
    Covers program ((Laws.Flow.continuationOf program element).account program) (continuation reading program element) := by
  refine checkedWalk_covers ground ?_ checked
  refine ⟨⟨fun _ stopped => awaitsStimulus_iff.mp stopped, rfl, fun _ _ => rfl⟩, fun _ _ _ => rfl, fun visit begins => ?_,
    fun visit inside => ?_⟩
  · refine ⟨onwardAlong_seated (.blind begins), onward_sound ground.faithful ?_⟩
    cases begins with
    | next continues => exact .next continues
    | parent ascends ends quiet named into found => exact .parent ascends ends quiet named rfl found
    | caller ascends ends quiet top located seated calls into => exact .caller ascends ends quiet top located seated calls rfl
  · exact onwardVisits_own visit inside

/-- The path of one resumption beside a unit the elements `other` always enclose, `pathBeside` covers. -/
theorem pathBeside_covers {reading : Reading} {program : Program} (resolve : TargetsResolve program) (ground : Grounded reading program)
    {visit : Laws.Flow.Visit} (seated : Seated program visit) {beside : Option Element} {other : ElementId → Prop}
    {join joined : Option ElementId} (joins : ∀ id, joined = some id → join = some id)
    (others : ∀ id element, beside = some element → (element ∈ program.elements → Laws.Flow.AlwaysEncloses program id element.header.id) →
      other id)
    (checked : (Kernel.Admission.Flow.Concurrency.pathBeside reading program (ofLaw visit) beside joined).checked = true) :
    Covers program ((Laws.Flow.pathBeside program visit other join).account program)
      (Kernel.Admission.Flow.Concurrency.pathBeside reading program (ofLaw visit) beside joined) := by
  refine checkedWalk_covers ground ⟨stoppingAt_within (mayWait := fun _ => true) joins fun id inside => ?_, fun _ _ _ => rfl, ?_, ?_⟩
    checked
  · obtain ⟨⟨⟨anchor, found, encloses⟩, element, named, around⟩, once⟩ := jointly_holds resolve ground inside
    obtain ⟨anchored, held⟩ := anchorOf_anchor seated found
    exact ⟨⟨⟨anchor, anchored, encloses held⟩, others id element named around⟩, once⟩
  · rintro _ rfl
    exact ⟨seated, List.mem_cons_self⟩
  · exact fun _ inside => List.mem_singleton.mp inside ▸ ⟨visit, rfl, seated⟩

/-- The path of a catcher or an arming's firing beside a unit the elements `other` enclose, `pathOf` covers. -/
theorem pathOf_covers {reading : Reading} {program : Program} (resolve : TargetsResolve program) (ground : Grounded reading program) {visit : Laws.Flow.Visit}
    (seated : Seated program visit) {beside : Option Element} {other : ElementId → Prop}
    (others : ∀ id element, beside = some element → (element ∈ program.elements → Laws.Flow.Encloses program element.header.id id) →
      other id)
    (checked : (Kernel.Admission.Flow.Concurrency.pathOf reading program (ofLaw visit) beside).checked = true) :
    Covers program ((Laws.Flow.pathOf program visit other).account program)
      (Kernel.Admission.Flow.Concurrency.pathOf reading program (ofLaw visit) beside) := by
  have shares : ∀ id ∈ sharedBy program (anchorOf program (ofLaw visit)) beside, Laws.Flow.Around program visit id ∧ other id := by
    intro id inside
    obtain ⟨⟨anchor, found, encloses⟩, element, named, around⟩ := sharedBy_encloses ground.canonical ground.ended inside
    obtain ⟨anchored, held⟩ := anchorOf_anchor seated found
    exact ⟨⟨anchor, anchored, encloses held⟩, others id element named around⟩
  refine heldWalk_covers ground ⟨stoppingAt_within (mayWait := fun _ => true) (fun _ none => none) shares, fun _ _ _ => rfl, ?_, ?_⟩
    (holding_surely resolve ground shares fun id anchor found lasts =>
      let ⟨anchored, held⟩ := anchorOf_anchor seated found
      ⟨anchor, anchored, lasts held⟩) False.elim checked
  · rintro _ rfl
    exact ⟨seated, List.mem_cons_self⟩
  · exact fun _ inside => List.mem_singleton.mp inside ▸ ⟨visit, rfl, seated⟩

/-! ## A resumption beside its thrower, a rival and itself -/

/-- The places admission compares, the law does. -/
theorem placeOf_place {program : Program} (canonical : Canonical program) {visit : Laws.Flow.Visit}
    (seated : Seated program visit) : ∀ id ∈ placeOf program (ofLaw visit), Laws.Flow.Place program visit id := by
  intro id inside
  unfold Kernel.Admission.Flow.Concurrency.placeOf at inside
  cases found : anchorOf program (ofLaw visit) with
  | none => simp only [found, Option.map_none, Option.getD_none, List.not_mem_nil] at inside
  | some anchor =>
    obtain ⟨anchored, held⟩ := anchorOf_anchor seated found
    simp only [found, Option.map_some, Option.getD_some] at inside
    rcases List.mem_cons.mp inside with rfl | above
    · exact ⟨anchor, anchored, .inl rfl⟩
    · obtain ⟨scope, listed, rfl⟩ := List.mem_map.mp above
      exact ⟨anchor, anchored, .inr (ancestors_ancestor canonical held listed).1⟩

theorem parted_symm {program : Program} {visit other : Laws.Flow.Visit} {join : Option ElementId}
    (parted : Laws.Flow.Parted program visit other join) : Laws.Flow.Parted program other visit join := by
  have turn : ∀ {visit other : Laws.Flow.Visit} {join : ElementId}, Laws.Flow.CrossRegion program visit other join →
      Laws.Flow.CrossRegion program other visit join :=
    fun ⟨regions, closes, first, ⟨second, distinct, one, two⟩⟩ => ⟨regions, closes, second, first, distinct.symm, two, one⟩
  cases join with
  | none => exact fun join crosses => parted join (turn crosses)
  | some join => exact turn parted

/-- What a pair of resumptions needs of the program besides `Grounded`: its references resolve and its levels name one
parent, on which the uniqueness of their join rests (`crossRegion_unique`). -/
structure Placed (program : Program) : Prop where
  admitted : Kernel.Admission.Flow.references program = []
  levelled : Levelled program

/-- **Two resumptions `pairConflict` frees are apart**, up to the join closing a block that parts them. -/
theorem rivals_free {reading : Reading} {program : Program} (ground : Grounded reading program) (placed : Placed program)
    {visit other : Laws.Flow.Visit} (seated : Seated program visit) (seated' : Seated program other)
    {held : List ElementId} {taken : Laws.Flow.Thing → Prop} (took : ∀ id ∈ held, taken (.subscriptions id))
    (free : pairConflict reading program (ofLaw visit) (ofLaw other) held = none) {join : Option ElementId}
    (parted : Laws.Flow.Parted program visit other join) :
    Freed program (((Laws.Flow.pathBeside program visit (Laws.Flow.AlwaysAround program other) join).account program).startedBy taken)
      (((Laws.Flow.pathBeside program other (Laws.Flow.AlwaysAround program visit) join).account program).startedBy taken) := by
  have resolve := references_resolve placed.admitted
  have joins : ∀ id, joinBetween program (ofLaw visit) (ofLaw other) = some id → join = some id := fun id found =>
    parted_join placed.admitted ground.ended placed.levelled parted found (placeOf_place ground.canonical seated)
      (placeOf_place ground.canonical seated')
  have around : ∀ {visit : Laws.Flow.Visit}, Seated program visit → ∀ id element, anchorOf program (ofLaw visit) = some element →
      (element ∈ program.elements → Laws.Flow.AlwaysEncloses program id element.header.id) → Laws.Flow.AlwaysAround program visit id :=
    fun seated id element found encloses =>
      let ⟨anchored, held⟩ := anchorOf_anchor seated found
      ⟨element, anchored, encloses held⟩
  exact conflict_free ground free
    (fun checked => startedBy_covers took (pathBeside_covers resolve ground seated joins (around seated') checked))
    (fun checked => startedBy_covers took (pathBeside_covers resolve ground seated' joins (around seated) checked))

/-- **A resumption `againstItself` frees is apart from a second open occurrence of itself**, in another occurrence of a
holder and at one anchor two tokens wait at. -/
theorem itself_free {reading : Reading} {program : Program} (ground : Grounded reading program) (placed : Placed program)
    {visit : Laws.Flow.Visit} (seated : Seated program visit) {held : List ElementId} {taken : Laws.Flow.Thing → Prop}
    (took : ∀ id ∈ held, taken (.subscriptions id)) (free : againstItself reading program (ofLaw visit) held = none) :
    (∀ holder, Laws.Flow.Holder program visit holder →
      Freed program (Laws.Flow.itselfAt program taken visit) (Laws.Flow.itselfAt program taken visit)) ∧
    (Laws.Flow.TwiceThere program visit →
      Freed program (Laws.Flow.itselfPath program taken visit) (Laws.Flow.itselfPath program taken visit)) := by
  have resolve := references_resolve placed.admitted
  unfold Kernel.Admission.Flow.Concurrency.againstItself at free
  simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_none_iff] at free
  have covers : ∀ checked, Covers program (Laws.Flow.itselfPath program taken visit) _ := fun checked =>
    startedBy_covers took (pathBeside_covers resolve ground seated (fun _ none => none) (fun id element found encloses =>
      let ⟨anchored, held⟩ := anchorOf_anchor seated found
      ⟨element, anchored, encloses held⟩) checked)
  · refine ⟨fun holder holds => againstHolders_free resolve ground free.2 covers (fun _ => holders_mem ground seated) ⟨holder, holds⟩,
      fun twice => conflict_free (ours := startedBy held _) (theirs := startedBy held _) ground ((ite_eq_left ?_).symm.trans free.1) covers covers⟩
    rcases twice with ⟨waits, anchor, anchored, twice⟩ | ⟨element, rfl, again⟩
    · rw [anchor_of anchored, Option.any_some, waitsTwice_of resolve twice]
      cases visit <;> first | exact absurd rfl (waits _) | rfl
    · exact Bool.or_eq_true_iff.mpr (.inr (heldAgain_of resolve ground again))

/-! ## The split -/

/-- **The branches of a split `concurrentBranches` frees are apart**, up to the join closing their block and in the closure
a later broadcast starts (BPMN 2.0.2 §13.3.1, Table 13.1). -/
theorem branches_apart {reading : Reading} {program : Program} (ground : Grounded reading program)
    (admitted : Kernel.Admission.Flow.references program = []) (scheduled : program.options.branchSchedule = .orderInvariant)
    {flow : Flow} (free : concurrentBranches reading program flow = none) {other : FlowId} {join : Option ElementId}
    {left right : Laws.Flow.Account} (forks : Laws.Flow.Forks program flow.source)
    (leaves : Laws.Flow.Leaving program flow.source other) (distinct : other ≠ flow.id)
    (closing : Laws.Flow.SplitClosing program flow.source join)
    (pair : Laws.Flow.PathPair program (Laws.Flow.branch program flow.source join flow.id)
      (Laws.Flow.branch program flow.source join other) left right) : Freed program left right := by
  have resolve := references_resolve admitted
  have canonical := ground.canonical
  rw [concurrentBranches_scheduled scheduled] at free
  have concurrent : (((program.element? flow.source).bind (·.gateway?)).all fun (_, payload) => (routing payload).concurrent) = true := by
    rcases forks with none | ⟨element, found, none | ⟨header, payload, gateway, forking⟩⟩
    · simp only [none, Option.bind_none, Option.all_none]
    · simp only [found, Option.bind_some, none, Option.all_none]
    · simp only [found, Option.bind_some, gateway, Option.all_some, concurrent_of_forking forking]
  simp only [concurrent, Bool.not_true, Bool.false_eq_true, ite_false] at free
  have joins : ∀ id, (Kernel.Admission.Flow.Level.sourceBlock program flow.source).map (·.1) = some id → join = some id := by
    intro id named
    obtain ⟨⟨_, regions⟩, found, rfl⟩ := Option.map_eq_some_iff.mp named
    cases join with
    | none => exact absurd (sourceBlock_sound found) (closing _ _)
    | some closes =>
      obtain ⟨_, closes⟩ := closing
      exact congrArg some (sourceBlock_unique admitted found closes)
  have missed : ∀ id, join = some id → (Kernel.Admission.Flow.Level.sourceBlock program flow.source).map (·.1) = some id ∨
      ∃ gate ∈ program.elements, gate.header.id = id ∧ gate.gateway?.isSome = true := by
    rintro id rfl
    obtain ⟨regions, closes⟩ := closing
    obtain ⟨gate, inside, same, gateway⟩ := splitCloses_gateway closes
    exact .inr ⟨gate, inside, same, gateway⟩
  have origin : ∀ id ∈ sharedBy program (program.element? flow.source <|> (program.boundary? flow.source).map (·.1))
      (program.element? flow.source <|> (program.boundary? flow.source).map (·.1)),
      ∃ origin, Laws.Flow.OriginOf program flow.source origin ∧ Laws.Flow.Encloses program origin.header.id id := by
    intro id inside
    obtain ⟨element, named, encloses⟩ := (sharedBy_encloses canonical ground.ended inside).1
    cases found : program.element? flow.source with
    | some first =>
      rw [found] at named
      obtain rfl : first = element := Option.some.inj named
      exact ⟨first, .inl found, encloses (element?_mem found)⟩
    | none =>
      rw [found] at named
      obtain ⟨⟨host, boundary⟩, held, rfl⟩ := Option.map_eq_some_iff.mp named
      exact ⟨host, .inr ⟨found, boundary, held⟩, encloses (boundary?_declared held).1⟩
  have follows : ∀ start, Follows program (Laws.Flow.branch program flow.source join start) _
      ((Kernel.Admission.Flow.flowTargets program [start]).map Kernel.Admission.Flow.Visit.enters) := fun start =>
    { within := stoppingAt_within (mayWait := heldBeside reading program flow.source) joins origin
      waits := fun element seated waits => heldBeside_sound canonical
        (fun _ _ => levelOnce_of resolve ground.faithful ground.errors) seated waits
      started := by
        rintro visit ⟨target, leads, rfl⟩
        exact ⟨targets_seated leads, List.mem_map.mpr ⟨target, targets_mem List.mem_cons_self leads, rfl⟩⟩
      owned := by
        rintro visit inside
        obtain ⟨target, held, rfl⟩ := List.mem_map.mp inside
        exact .enters (flowTargets_own target held) }
  have surely : ∀ start, Surely (Laws.Flow.branch program flow.source join start) (holding reading program
      (program.element? flow.source <|> (program.boundary? flow.source).map (·.1))
      (sharedBy program (program.element? flow.source <|> (program.boundary? flow.source).map (·.1))
        (program.element? flow.source <|> (program.boundary? flow.source).map (·.1)))
      ((Kernel.Admission.Flow.Level.sourceBlock program flow.source).map (·.1))) := fun start =>
    holding_surely resolve ground origin fun id element named lasts => by
      cases found : program.element? flow.source with
      | some first =>
        rw [found] at named
        obtain rfl : first = element := Option.some.inj named
        exact ⟨first, .inl found, lasts (element?_mem found)⟩
      | none =>
        rw [found] at named
        obtain ⟨⟨host, boundary⟩, held, rfl⟩ := Option.map_eq_some_iff.mp named
        exact ⟨host, .inr ⟨found, boundary, held⟩, lasts (boundary?_declared held).1⟩
  refine branchesAgainst_free ground free (List.mem_map.mpr ⟨other, List.mem_filter.mpr ⟨leaving_iff.mpr leaves, ?_⟩, rfl⟩)
    (follows flow.id) (follows other) ⟨stoppingAt_within joins origin, stoppingAt_within joins origin⟩ (fun _ => rfl)
    ⟨stoppingAt_halts canonical ground.errors missed, stoppingAt_halts canonical ground.errors missed⟩ rfl
    ⟨surely flow.id, surely other⟩ pair
  simpa only [bne_iff_ne, ne_eq] using distinct

/-! ## One element's fan-outs -/

/-- What `fanOutConflict` finds nothing in, mechanism by mechanism. -/
structure FanOutsFree (reading : Reading) (program : Program) (element : Element) : Prop where
  signalled : signalFanOut reading program element = none
  escalated : escalationFanOut reading program element = none
  written : writeFanOut reading program element = none
  compensating : compensationFanOut reading program element = none
  entered : implicitFanOut reading program element = none
  armed : armingFanOut reading program element = none
  rejoined : rejoinFanOut reading program element = none

theorem fanOuts_free {reading : Reading} {program : Program} {element : Element}
    (scheduled : program.options.branchSchedule = .orderInvariant) (free : fanOutConflict reading program element = none) :
    FanOutsFree reading program element := by
  have each := fanOutConflict_scheduled scheduled free
  have queued (mechanism : QueuingMechanism) (site : mechanism.queuedAt = .element) :
      Kernel.Admission.Flow.Concurrency.mechanismConflict mechanism reading program element = none :=
    each mechanism (List.mem_filter.mpr ⟨Laws.Flow.mechanism_mem_all mechanism, beq_iff_eq.mpr site⟩)
  exact { signalled := queued .signalled rfl, escalated := queued .escalated rfl, written := queued .writes rfl
          compensating := queued .compensating rfl, entered := queued .entered rfl, armed := queued .armed rfl
          rejoined := queued .rejoined rfl }

/-! ## The children a Scope's entry begins -/

/-- **The children a Scope's entry begins together are apart** where `implicitFanOut` frees them (BPMN 2.0.2 §13.3.4). -/
theorem entered_apart {reading : Reading} {program : Program} (ground : Grounded reading program)
    (admitted : Kernel.Admission.Flow.references program = []) {scope first second : Element} {header : Header}
    {payload : ScopePayload} (seated : scope ∈ program.elements) (has : scope.scope? = some (header, payload))
    (free : implicitFanOut reading program scope = none) (one : Laws.Flow.EnteredChildren program header.id first)
    (two : Laws.Flow.EnteredChildren program header.id second) (distinct : first.header.id ≠ second.header.id)
    {join : Option ElementId} (closing : Laws.Flow.EntryClosing program scope join) {left right : Laws.Flow.Account}
    (pair : Laws.Flow.PathPair program (Laws.Flow.enteredChild program header.id join first)
      (Laws.Flow.enteredChild program header.id join second) left right) : Freed program left right := by
  have same : scope.header = header := ground.headed scope seated header payload has
  unfold Kernel.Admission.Flow.Concurrency.implicitFanOut at free
  simp only [has, Option.bind_some] at free
  have ordered : ∀ {unit : Holding} {closures : List Closure},
      Kernel.Admission.Flow.Concurrency.implicitFanOut.pairs reading program unit closures = none →
        closures.Pairwise fun own other => ∃ rest, other ∈ rest ∧ branchesAgainst reading program unit own rest = none := by
    intro unit closures
    induction closures with
    | nil => exact fun _ => .nil
    | cons own rest ih =>
      intro free
      unfold Kernel.Admission.Flow.Concurrency.implicitFanOut.pairs at free
      simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_none_iff] at free
      exact .cons (fun other inside => ⟨rest, inside, free.1⟩) (ih free.2)
  have pairs := either_of_pairwise (List.pairwise_map.mp (ordered free)) (enteredChildren_iff.mpr one) (enteredChildren_iff.mpr two)
    fun same => distinct (same ▸ rfl)
  have joins : ∀ id, (entryBlock program scope).map (·.1) = some id → join = some id := by
    intro id named
    obtain ⟨⟨_, regions⟩, found, rfl⟩ := Option.map_eq_some_iff.mp named
    cases join with
    | none => exact absurd (entryBlock_sound found) (closing _ _)
    | some closes =>
      obtain ⟨_, closes⟩ := closing
      exact congrArg some (entryBlock_unique admitted found closes)
  have missed : ∀ id, join = some id → (entryBlock program scope).map (·.1) = some id ∨
      ∃ gate ∈ program.elements, gate.header.id = id ∧ gate.gateway?.isSome = true := by
    rintro id rfl
    obtain ⟨_, _, closes⟩ := closing
    exact .inr (closesAt_gateway closes)
  have shares : ∀ id ∈ header.id :: sharedBy program (some scope) (some scope), Laws.Flow.AtOrAbove program header.id id := by
    intro id inside
    rcases List.mem_cons.mp inside with rfl | shared
    · exact .inl rfl
    · obtain ⟨element, named, encloses⟩ := (sharedBy_encloses ground.canonical ground.ended shared).1
      cases named
      exact .inr (same ▸ encloses seated)
  have follows : ∀ {child : Element}, child ∈ program.children (some header.id) →
      Follows program (Laws.Flow.enteredChild program header.id join child) _ [.enters child] := fun inside =>
    { within := stoppingAt_within (mayWait := fun _ => true) joins shares
      waits := fun _ _ _ => rfl
      started := by rintro _ rfl; exact ⟨mem_children inside, List.mem_cons_self⟩
      owned := fun _ held => List.mem_singleton.mp held ▸ .enters (mem_children inside) }
  have halts := stoppingAt_halts (reading := reading) (shared := header.id :: sharedBy program (some scope) (some scope))
    (apart := Laws.Flow.AtOrAbove program header.id) (mayWait := fun _ => true) ground.canonical ground.errors missed
  have within := stoppingAt_within (mayWait := fun _ => true) joins shares
  have surely : ∀ child, Surely (Laws.Flow.enteredChild program header.id join child) (holding reading program (some scope)
      (header.id :: sharedBy program (some scope) (some scope)) ((entryBlock program scope).map (·.1))) := fun child =>
    holding_surely (references_resolve admitted) ground shares fun _ _ named lasts => by
      cases named
      exact same ▸ lasts seated
  rcases pairs with ⟨rest, inside, free⟩ | ⟨rest, inside, free⟩
  · exact branchesAgainst_free ground free inside (follows one.1) (follows two.1) ⟨within, within⟩ (fun _ => rfl)
      ⟨halts, halts⟩ rfl ⟨surely first, surely second⟩ pair
  · refine (branchesAgainst_free ground free inside (follows two.1) (follows one.1) ⟨within, within⟩ (fun _ => rfl)
      ⟨halts, halts⟩ rfl ⟨surely second, surely first⟩ (left := right) (right := left) ?_).symm
    cases pair with
    | paths => exact .paths
    | wakes signal => exact .wakes signal

/-! ## An Escalation throw -/

/-- **An Escalation thrower's continuation and a catcher that does not interrupt it are apart** where `escalationFanOut`
frees them (BPMN 2.0.2 §10.5.1). -/
theorem escalated_apart {reading : Reading} {program : Program} (resolve : TargetsResolve program) (ground : Grounded reading program) {thrower : Element}
    (seated : thrower ∈ program.elements) (free : escalationFanOut reading program thrower = none)
    (escalates : Laws.Flow.Escalates thrower) {visit : Laws.Flow.Visit} (catcher : Laws.Flow.Catcher program thrower visit)
    (continues : Laws.Flow.NonInterrupting visit) :
    Freed program ((Laws.Flow.continuationOf program thrower).account program)
      ((Laws.Flow.pathOf program visit (Laws.Flow.Encloses program thrower.header.id)).account program) := by
  unfold Kernel.Admission.Flow.Concurrency.escalationFanOut at free
  simp only [ground.errors.escalates thrower escalates, Bool.not_true, Bool.false_eq_true, ite_false] at free
  split at free
  · cases free
  · rename_i caught checked
    refine conflict_free ground (List.findSome?_eq_none_iff.mp free (ofLaw visit) (List.mem_filter.mpr
      ⟨catchersChecked_sound ground.canonical ground.faithful seated checked catcher, ?_⟩)) (continuation_covers ground)
      (pathOf_covers resolve ground (catcher_seated catcher seated)
        (fun id element named around => Option.some.inj named ▸ around (Option.some.inj named ▸ seated)))
    cases visit with
    | fires boundary =>
      have continues : boundary.interrupting = false := continues
      simp only [ofLaw, continues, Bool.not_false]
    | enters started =>
      have quiet : reading.interrupts started = false :=
        Bool.eq_false_iff.mpr fun interrupting => continues (ground.errors.interrupts _ interrupting)
      simp only [ofLaw, quiet, Bool.not_false]
    | completes _ => exact continues.elim
    | passes _ => exact continues.elim
    | released _ => exact continues.elim

/-! ## Two joins one round fires -/

theorem inclusiveJoin_of {element : Element} (joins : Laws.Flow.InclusiveJoin element) : inclusiveJoin element = true := by
  obtain ⟨header, payload, candidates, ⟨default, gateway, kind, many⟩⟩ := joins
  simp only [Kernel.Admission.Flow.Concurrency.inclusiveJoin, gateway, Option.any_some, routing_inclusive kind,
    decide_eq_true many, Bool.and_self]

theorem parallelJoin_of {element : Element} (joins : Laws.Flow.ParallelJoin element) : parallelJoin element = true := by
  obtain ⟨header, payload, gateway, ⟨kind, many⟩⟩ := joins
  unfold Kernel.Admission.Flow.Concurrency.parallelJoin
  simp only [gateway, Option.any_some, routing_parallel kind, decide_eq_true many, Bool.and_self]

/-- An Inclusive join is no Parallel one. -/
theorem inclusive_not_parallel {element : Element} (joins : Laws.Flow.InclusiveJoin element) : parallelJoin element = false := by
  obtain ⟨header, payload, candidates, ⟨default, gateway, kind, _⟩⟩ := joins
  unfold Kernel.Admission.Flow.Concurrency.parallelJoin
  have some_ : (routing payload).conditional.isNone = false := by
    rw [← Option.not_isSome, (routing_inclusive kind).2]; rfl
  simp only [gateway, Option.any_some, some_, Bool.and_false, Bool.false_and]

/-- **The continuations of two joins one round fires are apart** where `rejoinFanOut` frees them (BPMN 2.0.2 Table
13.3). -/
theorem rejoined_apart {reading : Reading} {program : Program} (ground : Grounded reading program) {first second : Element}
    (seated : second ∈ program.elements) (free : rejoinFanOut reading program first = none)
    (joins : Laws.Flow.InclusiveJoin first) (offered : Laws.Flow.InclusiveJoin second ∨ Laws.Flow.ParallelJoin second)
    (distinct : first.header.id ≠ second.header.id) :
    Freed program ((Laws.Flow.continuationOf program first).account program)
      ((Laws.Flow.continuationOf program second).account program) := by
  unfold Kernel.Admission.Flow.Concurrency.rejoinFanOut at free
  simp only [inclusive_not_parallel joins, inclusiveJoin_of joins, Bool.not_true, Bool.false_eq_true, ite_false,
    Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_none_iff] at free
  refine conflict_free ground (List.findSome?_eq_none_iff.mp free.1 second (List.mem_filter.mpr ⟨seated, ?_⟩))
    (continuation_covers ground) (continuation_covers ground)
  rw [Bool.or_eq_true_iff.mpr (offered.imp inclusiveJoin_of parallelJoin_of), Bool.true_and, bne_iff_ne]
  exact fun same => distinct same.symm

/-- **The continuations of two Parallel joins one round fires are apart** where `rejoinFanOut` frees them, up to the join
closing a block that parts them. -/
theorem rejoined_beside {reading : Reading} {program : Program} (ground : Grounded reading program) (placed : Placed program)
    {first second : Element} (seated : first ∈ program.elements) (seated' : second ∈ program.elements)
    (free : rejoinFanOut reading program first = none) (joins : Laws.Flow.ParallelJoin first)
    (joins' : Laws.Flow.ParallelJoin second) (distinct : first.header.id ≠ second.header.id)
    (held : Laws.Flow.HeldBeside program first.header.id second) {join : Option ElementId}
    (parted : Laws.Flow.Parted program (.completes first) (.completes second) join) :
    Freed program
      ((Laws.Flow.pathBeside program (.completes first) (Laws.Flow.AlwaysAround program (.completes second)) join).account program)
      ((Laws.Flow.pathBeside program (.completes second) (Laws.Flow.AlwaysAround program (.completes first)) join).account program) := by
  unfold Kernel.Admission.Flow.Concurrency.rejoinFanOut at free
  simp only [parallelJoin_of joins, ite_true] at free
  have each := List.findSome?_eq_none_iff.mp free second (List.mem_filter.mpr ⟨seated', by
    rw [parallelJoin_of joins', heldBeside_sound ground.canonical (fun _ _ => levelOnce_of (references_resolve placed.admitted)
      ground.faithful ground.errors) seated' held, Bool.true_and, Bool.and_true, bne_iff_ne]
    exact fun same => distinct same.symm⟩)
  have apart := rivals_free (visit := .completes first) (other := .completes second) ground placed seated seated' (held := [])
    (taken := fun _ => False) (fun _ inside => nomatch inside) each parted
  rwa [startedBy_nothing, startedBy_nothing] at apart

/-- **An Inclusive join's continuation and that of a second occurrence of the join are apart** where `rejoinFanOut` frees
them. -/
theorem rejoined_again {reading : Reading} {program : Program} (resolve : TargetsResolve program)
    (ground : Grounded reading program) {join : Element} (seated : join ∈ program.elements)
    (free : rejoinFanOut reading program join = none) (joins : Laws.Flow.InclusiveJoin join) {holder : ElementId}
    (holds : Laws.Flow.JoinHolder program join holder) :
    Freed program (Laws.Flow.joinAgain program join) (Laws.Flow.joinAgain program join) := by
  unfold Kernel.Admission.Flow.Concurrency.rejoinFanOut at free
  simp only [inclusive_not_parallel joins, inclusiveJoin_of joins, Bool.not_true, Bool.false_eq_true, ite_false,
    Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_none_iff] at free
  refine againstHolders_free resolve ground free.2 (pathOf_covers resolve ground (visit := .completes join) seated
    (fun id element named around => Option.some.inj named ▸ around (Option.some.inj named ▸ seated))) ?_ ⟨holder, holds⟩
  rintro holder ⟨around, lies, ⟨loops, rfl⟩⟩
  unfold Kernel.Admission.Flow.Concurrency.joinHolders
  have inProgram : around ∈ program.elements := by
    rcases lies with ⟨_, found⟩ | ⟨_, _, _, ⟨member, _⟩⟩
    · exact element?_mem found
    · exact member
  refine List.mem_map.mpr ⟨around, List.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
  · rcases lies with ⟨parent, found⟩ | ⟨parentless, process, located, ⟨member, calls⟩⟩
    · simp only [parent, found, Option.toList_some, List.mem_singleton]
    · simp only [parentless, located, Option.map_some, Option.getD_some]
      exact calls_callers member calls
  · refine Bool.or_eq_true_iff.mpr (loops.imp Option.isSome_iff_ne_none.mpr fun crowded => ?_)
    exact Bool.not_eq_true' _ ▸ Bool.eq_false_iff.mpr fun alone => crowded (solitary_sound ground inProgram alone)

/-! ## A parallel loop's instances -/

/-- Two instances of a body whose closure conflicts with no sibling of it are apart, where the completion condition ends
no body. -/
theorem instance_free {reading : Reading} {program : Program} (ground : Grounded reading program) {account : Laws.Flow.Account}
    {closure : Closure} {body : Element} {loop : MultiInstance} {ends : Prop}
    (quiet : (!closure.checked || closure.footprint.races closure.footprint || meetsSibling reading program body.header.id closure) = false)
    (covers : closure.checked = true → Covers program account closure)
    (lasts : ¬ (loop.completionCondition.isSome = true ∧ ends)) :
    Freed program (Laws.Flow.instances program body loop ends account) (Laws.Flow.instances program body loop ends account) := by
  obtain ⟨settled, meets⟩ := Bool.or_eq_false_iff.mp quiet
  obtain ⟨checked, races⟩ := Bool.or_eq_false_iff.mp settled
  have withdraws : (fun region => account.withdraws region ∨
      (loop.completionCondition.isSome = true ∧ ends ∧ region = Laws.Flow.bodyRegion body)) = account.withdraws :=
    funext fun _ => propext ⟨fun removed => removed.elim id fun ⟨conditioned, ended, _⟩ => absurd ⟨conditioned, ended⟩ lasts, .inl⟩
  have same : Laws.Flow.instances program body loop ends account =
      account.twin program (· = body.header.id) fun _ => True := by
    unfold Laws.Flow.instances
    rw [withdraws]
  rw [same]
  refine twin_free ground (covers (by simpa only [Bool.not_eq_false'] using checked)) races ?_ ?_
  · rintro _ rfl
    unfold Kernel.Admission.Flow.Concurrency.meetsSibling at meets
    exact (Bool.or_eq_false_iff.mp meets).1
  · rintro _ rfl _
    exact meets

/-- The walk of `instanceClosure`, below the Scopes and Calls around the body. -/
theorem body_within {reading : Reading} {program : Program} (ground : Grounded reading program) {body : Element}
    (seated : body ∈ program.elements) :
    WalkWithin (Laws.Flow.stoppingAt none (Laws.Flow.AtOrAbove program body.header.id))
        (Kernel.Admission.Flow.Concurrency.stoppingAt none (body.header.id :: sharedBy program (some body) (some body))) ∧
      HaltsWith reading program (Laws.Flow.stoppingAt none (Laws.Flow.AtOrAbove program body.header.id))
        (Kernel.Admission.Flow.Concurrency.stoppingAt none (body.header.id :: sharedBy program (some body) (some body))) := by
  refine ⟨stoppingAt_within (fun _ none => none) fun id inside => ?_,
    stoppingAt_halts ground.canonical ground.errors fun _ none => nomatch none⟩
  rcases List.mem_cons.mp inside with rfl | shared
  · exact .inl rfl
  · obtain ⟨element, named, encloses⟩ := (sharedBy_encloses ground.canonical ground.ended shared).1
    cases named
    exact .inr (encloses seated)

/-- The sure holders of `instanceClosure`'s walk last. -/
theorem body_surely {reading : Reading} {program : Program} (resolve : TargetsResolve program) (ground : Grounded reading program)
    {body : Element} (seated : body ∈ program.elements) {start : Laws.Flow.Visit → Prop} :
    Surely { walk := Laws.Flow.stoppingAt none (Laws.Flow.AtOrAbove program body.header.id), start
             lasts := Laws.Flow.Lasts program body.header.id }
      (holding reading program (some body) (body.header.id :: sharedBy program (some body) (some body))) :=
  holding_surely resolve ground (fun id inside => by
    rcases List.mem_cons.mp inside with rfl | shared
    · exact .inl rfl
    · obtain ⟨element, named, encloses⟩ := (sharedBy_encloses ground.canonical ground.ended shared).1
      cases named
      exact .inr (encloses seated)) fun _ _ named lasts => by
    cases named
    exact lasts seated

/-- The children a body's instance begins, as `instanceClosure` walks them. -/
theorem body_follows {reading : Reading} {program : Program} (ground : Grounded reading program) {body : Element}
    (seated : body ∈ program.elements) :
    Follows program (Laws.Flow.enteredFrom program body.header.id)
      (Kernel.Admission.Flow.Concurrency.stoppingAt none (body.header.id :: sharedBy program (some body) (some body)))
      ((program.enteredChildren body.header.id).map .enters) where
  within := (body_within ground seated).1
  waits _ _ _ := rfl
  started := by
    rintro _ ⟨child, entered, rfl⟩
    exact ⟨mem_children entered.1, List.mem_map.mpr ⟨child, enteredChildren_iff.mpr entered, rfl⟩⟩
  owned visit inside := by
    obtain ⟨child, held, rfl⟩ := List.mem_map.mp inside
    exact .enters (mem_children (enteredChildren_iff.mp held).1)

/-- What a broadcast of `signal` resumes of a unit, one batch of its checked closure's resumptions follows, and took no
more than the law says. -/
theorem broadcast_follows {reading : Reading} {program : Program} (ground : Grounded reading program)
    {unit : Laws.Flow.WorkUnit} {holding : Holding} {begun : List Kernel.Admission.Flow.Visit}
    (follows : Follows program unit holding.walk begun) (surely : Surely unit holding)
    (waits : ∀ element, holding.walk.mayWait element = true)
    (halts : HaltsWith reading program unit.walk holding.walk) (checked : (heldWalk reading program holding begun).checked = true)
    {signal : SignalTrigger} (some_ : ¬ ∀ visit, ¬ (Laws.Flow.wake program unit signal).start visit) :
    ∃ batch ∈ Kernel.Admission.Flow.broadcasts program (heldWalk reading program holding begun).wakes,
      Follows program
        { walk := unit.walk, lasts := unit.lasts
          start := fun visit => Laws.Flow.Wakes program (Laws.Flow.held program unit) visit ∧ Laws.Flow.Broadcast program signal visit }
        holding.walk batch.2 ∧
        ∀ id ∈ takenBy reading program (some batch.1), Laws.Flow.Taken program signal (.subscriptions id) := by
  obtain ⟨one, woken, subscription, ⟨caught, _, signals, same⟩⟩ := Classical.not_forall_not.mp some_
  have listed := (heldWalk_wakes ground follows surely False.elim halts checked woken).2
  obtain ⟨batch, batched, inside, alike⟩ := broadcasts_covers (program := program) listed ⟨subscription, caught, signals⟩
  have equal := Laws.Flow.sameSignal_equivalence program
  refine ⟨batch, batched, ⟨follows.within, fun element _ _ => waits element, ?_, fun visit inside =>
    heldWalk_own ground follows surely (before := False) False.elim visit (broadcasts_within batched visit inside)⟩,
    fun _ => takenBy_taken (equal.trans alike (equal.symm same))⟩
  rintro visit ⟨woken', subscription', caught', ⟨_, signals', same'⟩⟩
  obtain ⟨seated, member⟩ := heldWalk_wakes ground follows surely False.elim halts checked woken'
  exact ⟨seated, broadcasts_closed batched inside ⟨subscription, caught, signals⟩ member ⟨subscription', caught', signals'⟩
    (equal.trans (equal.symm same) same')⟩

/-- A Sub-Process instance that may complete in the closure beginning it, or in one a broadcast resumes it in,
`instanceClosure` says so. -/
theorem instance_completes {reading : Reading} {program : Program} (resolve : TargetsResolve program) (ground : Grounded reading program) {body : Element}
    (seated : body ∈ program.elements) {header : Header} {payload : ScopePayload} (typed : body.scope? = some (header, payload))
    (ends : Laws.Flow.Ends program (Laws.Flow.held program (Laws.Flow.enteredFrom program header.id)) ∨
      ∃ signal, Laws.Flow.Ends program (Laws.Flow.wake program (Laws.Flow.enteredFrom program header.id) signal)) :
    (instanceClosure reading program body).completes = true := by
  cases ground.headed body seated header payload typed
  have follows := body_follows ground seated
  have surely : Surely (Laws.Flow.enteredFrom program body.header.id) _ := body_surely resolve ground seated
  unfold Kernel.Admission.Flow.Concurrency.instanceClosure
  simp only [typed]
  refine Bool.or_eq_true_iff.mpr ?_
  rcases ends with ends | ⟨signal, ends⟩
  · exact .inl (heldWalk_ends ground follows surely False.elim ends)
  · cases checked : (heldWalk reading program (holding reading program (some body)
        (body.header.id :: sharedBy program (some body) (some body)))
        ((program.enteredChildren body.header.id).map .enters)).checked with
    | false => exact .inl rfl
    | true =>
      have some_ : ¬ ∀ visit, ¬ (Laws.Flow.wake program (Laws.Flow.enteredFrom program body.header.id) signal).start visit :=
        fun idle => by
          obtain ⟨_, ⟨_, reached⟩, _⟩ := ends
          exact idle_still idle reached
      obtain ⟨batch, batched, follows', _⟩ := broadcast_follows ground follows surely (fun _ => rfl) (body_within ground seated).2 checked some_
      exact .inr (List.any_eq_true.mpr ⟨_, List.mem_map.mpr ⟨batch, batched, rfl⟩, heldWalk_ends ground follows' surely
        (heldWalk_wanders ground follows surely False.elim checked) ends⟩)

/-- **A parallel body's instances are apart** where `instanceClosure` finds no race, in the closure that begins them and in
the one a broadcast resumes them in (BPMN 2.0.2 §13.3.7). -/
theorem instances_apart {reading : Reading} {program : Program} (resolve : TargetsResolve program) (ground : Grounded reading program) {body : Element}
    (seated : body ∈ program.elements) {loop : MultiInstance} (quiet : (instanceClosure reading program body).races = false)
    (lasts : ¬ (loop.completionCondition.isSome = true ∧ (instanceClosure reading program body).completes = true))
    {left right : Laws.Flow.Account} (pair : Laws.Flow.InstancePair program body loop left right) : Freed program left right := by
  have within := (body_within ground seated).1
  cases typed : body.scope? with
  | none =>
    unfold Kernel.Admission.Flow.Concurrency.instanceClosure at quiet lasts
    cases pair with
    | entered has => rw [typed] at has; cases has
    | woken has => rw [typed] at has; cases has
    | task _ runs =>
      have waits : awaitsStimulus body = false := Bool.eq_false_iff.mpr fun waits => runs (awaitsStimulus_iff.mp waits)
      simp only [typed, waits, Bool.false_eq_true, ite_false, and_true] at quiet lasts
      obtain ⟨settled, meets⟩ := Bool.or_eq_false_iff.mp quiet
      refine instance_free ground (closure := { heldWalk reading program _ _ with
          footprint := (Kernel.Admission.Flow.contribution reading program body).footprint
          withdraws := (Kernel.Admission.Flow.contribution reading program body).withdraws ++ _ }) quiet (fun checked => ?_)
        fun ⟨conditioned, _⟩ => lasts conditioned
      have covers := heldWalk_covers ground (unit := { walk := Laws.Flow.stoppingAt none (Laws.Flow.AtOrAbove program body.header.id)
                                                       start := fun visit => Laws.Flow.CalledEntry program body visit ∨
                                                         Laws.Flow.Beyond program body visit
                                                       lasts := Laws.Flow.Lasts program body.header.id })
        { within, waits := fun _ _ _ => rfl
          started := fun visit begins => by
            rcases begins with entry | beside
            · exact ⟨calledEntry_seated entry, List.mem_append_left _ (calledEntry_mem entry)⟩
            · exact ⟨beyondAlong_seated (chain := []) seated (beside.imp (And.imp_right .blind) (⟨rfl, ·⟩)), List.mem_append_right _ (beyond_of ground seated beside)⟩
          owned := fun visit inside => (List.mem_append.mp inside).elim (calledEntry_own visit) (beyond_own seated visit) }
        (body_surely resolve ground seated) False.elim checked
      exact {
        footprint := fun _ same => by cases same; rw [contribution_run ground.faithful]; exact ⟨.refl _, .refl _⟩
        withdraws := fun region removed => by
          rcases removed with unhandled | beside
          · obtain ⟨withdrawal, inside, same⟩ := unhandled_counted ground seated unhandled
            exact ⟨withdrawal, List.mem_append_left _ inside, same⟩
          · obtain ⟨withdrawal, inside, same⟩ := covers.withdraws region beside
            exact ⟨withdrawal, List.mem_append_right _ inside, same⟩
        exposed := covers.exposed
        uses := covers.uses
        opened := covers.opened
        recorded := covers.recorded
        ended := covers.ended
        kept := covers.kept }
  | some found =>
    obtain ⟨header, payload⟩ := found
    cases ground.headed body seated header payload typed
    have follows := body_follows ground seated
    have surely : Surely (Laws.Flow.enteredFrom program body.header.id) _ := body_surely resolve ground seated
    have completes := instance_completes resolve ground seated typed
    unfold Kernel.Admission.Flow.Concurrency.instanceClosure at quiet
    simp only [typed] at quiet
    obtain ⟨began, resumed⟩ := Bool.or_eq_false_iff.mp quiet
    cases pair with
    | task bare => rw [typed] at bare; cases bare
    | entered has made =>
      cases typed.symm.trans has
      rw [made]
      exact instance_free ground began (heldWalk_covers ground follows surely False.elim) fun ⟨conditioned, ends⟩ =>
        lasts ⟨conditioned, completes (.inl ends)⟩
    | @woken _ _ signal unit _ has woken made =>
      cases typed.symm.trans has
      subst woken
      rw [made]
      have lasts' : ¬ (loop.completionCondition.isSome = true ∧
          Laws.Flow.Ends program (Laws.Flow.wake program (Laws.Flow.enteredFrom program body.header.id) signal)) :=
        fun ⟨conditioned, ends⟩ => lasts ⟨conditioned, completes (.inr ⟨signal, ends⟩)⟩
      by_cases idle : ∀ visit, ¬ (Laws.Flow.wake program (Laws.Flow.enteredFrom program body.header.id) signal).start visit
      · refine instance_free ground (closure := { checked := true }) ?_ (fun _ => idle_covers idle) lasts'
        simp only [Bool.not_true, empty_races, Kernel.Admission.Flow.Concurrency.meetsSibling, List.any_nil, Bool.or_self]
      have checked := (Bool.not_eq_false' _).mp (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp began).1).1
      obtain ⟨batch, batched, follows', took⟩ := broadcast_follows ground follows surely (fun _ => rfl) (body_within ground seated).2
        checked idle
      rw [List.any_map] at resumed
      exact instance_free ground (Bool.eq_false_iff.mpr (List.any_eq_false.mp resumed batch batched))
        (fun now => startedBy_covers took (heldWalk_covers ground follows' surely
          (heldWalk_wanders ground follows surely False.elim checked) now)) lasts'

/-! ## The handlers one throw begins -/

/-- What `flowReaches` finds, a path of the law leads to from one of its sources. -/
theorem flowReaches_path {program : Program} {sources : List ElementId} {target : ElementId}
    (found : flowReaches program sources target = true) : ∃ source ∈ sources, Laws.Flow.TransitPath program source target := by
  have steps : ∀ {id : ElementId} {flow : FlowId}, flow ∈ flowsFrom program id → Laws.Flow.StepsOn program id flow := by
    intro id flow leaves
    unfold flowsFrom at leaves
    cases located : program.element? id with
    | some element =>
      rw [located] at leaves
      exact .inl ⟨element, located, mem_onward_iff.mp leaves⟩
    | none =>
      rw [located] at leaves
      cases held : program.boundary? id with
      | none => rw [held] at leaves; cases leaves
      | some pair => rw [held] at leaves; exact .inr ⟨located, pair.1, pair.2, held, leaves⟩
  obtain ⟨_, _, ⟨source, listed, extends_⟩, ⟨leaves, leads⟩⟩ := flowReaches_from
    (reached := fun id => ∃ source ∈ sources, ∀ target, Laws.Flow.TransitPath program id target →
      Laws.Flow.TransitPath program source target)
    (fun source listed => ⟨source, listed, fun _ => id⟩)
    (fun _ _ _ ⟨source, listed, extends_⟩ leaves leads passes => ⟨source, listed, fun target path =>
      extends_ target (.through (steps leaves) leads (transits_element passes) path)⟩) found
  exact ⟨source, listed, extends_ target (.direct (steps leaves) leads)⟩

/-- What `endsAlone` finds, the law says. -/
theorem endsAlone_iff {element : Element} :
    Kernel.Admission.Flow.Concurrency.endsAlone element = true ↔ Laws.Flow.EndsAlone element := by
  unfold Kernel.Admission.Flow.Concurrency.endsAlone Laws.Flow.EndsAlone
  rw [Bool.and_eq_true, awaitsStimulus_iff, Option.isNone_iff_eq_none]

theorem loopingScope_iff {element : Element} :
    Kernel.Admission.Flow.Concurrency.loopingScope element = true ↔ Laws.Flow.LoopingScope element := by
  unfold Kernel.Admission.Flow.Concurrency.loopingScope Laws.Flow.LoopingScope
  rw [Bool.and_eq_true]

theorem resumesTogether_of {program : Program} {element : Element} (resumes : Laws.Flow.ResumesTogether program element) :
    Kernel.Admission.Flow.Concurrency.resumesTogether program element = true := by
  unfold Kernel.Admission.Flow.Concurrency.resumesTogether
  refine Bool.or_eq_true_iff.mpr (resumes.imp mayHold_of fun ⟨visit, holds⟩ => ?_)
  have listed := catching_mem (element := element) (visit := visit)
    (picks := fun subscription => Kernel.Admission.Flow.signalled subscription || Kernel.Admission.Flow.conditional subscription) <| by
      cases holds with
      | caught has caught picks => exact .caught has caught (picks_of picks)
      | attached has inside picks => exact .attached has inside (picks_of picks)
      | started starting picks => exact .started starting (picks_of picks)
  exact Bool.not_eq_true' _ ▸ Bool.eq_false_iff.mpr fun empty => by
    rw [List.isEmpty_iff.mp empty] at listed
    cases listed

theorem settling_within : WalkWithin Laws.Flow.settling Kernel.Admission.Flow.Concurrency.closureOrder := by
  refine ⟨fun other stopped => ?_, rfl, fun _ _ => rfl⟩
  simpa only [Kernel.Admission.Flow.Concurrency.closureOrder, Kernel.Admission.Flow.Concurrency.holdsWork, Bool.or_eq_true,
    awaitsStimulus_iff, Laws.Flow.settling] using stopped

/-- A join the law says a token leaving `element` may release, `unblocks` finds. -/
theorem unblocks_of {program : Program} (resolve : TargetsResolve program) (canonical : Canonical program) {join element : Element}
    (frees : Laws.Flow.Unblocks program join element) :
    Kernel.Admission.Flow.Concurrency.unblocks program join element = true := by
  unfold Kernel.Admission.Flow.Concurrency.unblocks
  simp only [Bool.and_eq_true]
  refine ⟨⟨List.any_eq_true.mpr ⟨element, frees.level, beq_self_eq_true _⟩, ?_⟩, ?_⟩
  · refine Bool.not_eq_false _ ▸ fun apart => ?_
    exact besideIn_sound (fun other inside => canonical.element other (mem_siblings inside)) apart frees.beside
  · cases frees.goes with
    | on goes => exact reaches_of resolve List.mem_cons_self goes
    | @aside envelope boundary has inside goes =>
      refine reaches_of resolve (List.mem_cons_of_mem _ (List.mem_append_left _ ?_)) goes
      simp only [has, Option.map_some, Option.getD_some]
      exact List.mem_map.mpr ⟨boundary, inside, rfl⟩
    | @arm gateway seated waits continues goes =>
      refine reaches_of resolve (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr ⟨gateway, ?_, rfl⟩))) goes
      exact List.mem_filter.mpr ⟨seated, Bool.and_eq_true_iff.mpr
        ⟨routing_waits waits, List.any_eq_true.mpr ⟨element, continuing_mem continues, beq_self_eq_true _⟩⟩⟩

/-- An accepted `settledWalk` is the checked walk from its start and the joins it added, and every join a token the closure
moves may release is among them. -/
theorem settledWalk_closed {reading : Reading} {program : Program} {left : List Element}
    {begun : List Kernel.Admission.Flow.Visit}
    (checked : (Kernel.Admission.Flow.Concurrency.settledWalk reading program left begun).checked = true) :
    ∃ released : List Element, (∀ join ∈ released, join ∈ program.elements) ∧
      Kernel.Admission.Flow.Concurrency.settledWalk reading program left begun =
        checkedWalk reading program Kernel.Admission.Flow.Concurrency.closureOrder (begun ++ released.map .completes) ∧
      ∀ join ∈ program.elements, inclusiveJoin join = true → ∀ element ∈ left ++
          (checkedWalk reading program Kernel.Admission.Flow.Concurrency.closureOrder
            (begun ++ released.map .completes)).taken.filterMap (anchorOf program ·.1),
        Kernel.Admission.Flow.Concurrency.unblocks program join element = true → join.header.id ∈ released.map (·.header.id) := by
  unfold Kernel.Admission.Flow.Concurrency.settledWalk at checked ⊢
  generalize program.elements.length + 1 = fuel at checked ⊢
  have listed : ∀ join ∈ ([] : List Element), join ∈ program.elements := fun _ none_ => absurd none_ List.not_mem_nil
  generalize ([] : List Element) = released at checked listed ⊢
  induction fuel generalizing released with
  | zero =>
    unfold Kernel.Admission.Flow.Concurrency.settledWalk.go at checked
    cases checked
  | succ fuel ih =>
    unfold Kernel.Admission.Flow.Concurrency.settledWalk.go at checked ⊢
    dsimp only at checked ⊢
    split at checked
    · rename_i none_
      rw [ite_eq_left none_]
      refine ⟨released, listed, rfl, fun join seated joins element moved frees => ?_⟩
      have out := List.filter_eq_nil_iff.mp (List.isEmpty_iff.mp none_) join seated
      simp only [joins, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true', not_and, Bool.not_eq_true] at out
      refine Classical.byContradiction fun absent => ?_
      have unlisted : (released.any (·.header.id == join.header.id)) = false := by
        refine Bool.eq_false_iff.mpr fun found => ?_
        obtain ⟨other, inside, same⟩ := List.any_eq_true.mp found
        exact absent (List.mem_map.mpr ⟨other, inside, beq_iff_eq.mp same⟩)
      exact Bool.eq_false_iff.mp (out unlisted) (List.any_eq_true.mpr ⟨element, moved, frees⟩)
    · rename_i some_
      rw [ite_eq_right some_]
      exact ih _ checked fun join inside => (List.mem_append.mp inside).elim (listed join) fun more => (List.mem_filter.mp more).1

/-- Everything the law says a closure goes on from, an accepted `settledWalk` from its start walks from. -/
theorem withReleased_follows {reading : Reading} {program : Program} (resolve : TargetsResolve program)
    (ground : Grounded reading program) {left : List Element} {begun : List Kernel.Admission.Flow.Visit}
    {before : Element → Prop} {begins start : Laws.Flow.Visit → Prop}
    (started : ∀ visit, begins visit → Seated program visit ∧ ofLaw visit ∈ begun) (owned : ∀ visit ∈ begun, Owned program visit)
    (completed : ∀ element, before element → element ∈ left)
    (checked : (Kernel.Admission.Flow.Concurrency.settledWalk reading program left begun).checked = true)
    (goesOn : Laws.Flow.WithReleased program before begins start) :
    ∃ released : List Element,
      Kernel.Admission.Flow.Concurrency.settledWalk reading program left begun =
        checkedWalk reading program Kernel.Admission.Flow.Concurrency.closureOrder (begun ++ released.map .completes) ∧
      Follows program { walk := Laws.Flow.settling, start } Kernel.Admission.Flow.Concurrency.closureOrder
        (begun ++ released.map .completes) ∧
      ∀ join ∈ program.elements, inclusiveJoin join = true → ∀ element ∈ left ++
          (checkedWalk reading program Kernel.Admission.Flow.Concurrency.closureOrder
            (begun ++ released.map .completes)).taken.filterMap (anchorOf program ·.1),
        Kernel.Admission.Flow.Concurrency.unblocks program join element = true → join ∈ released := by
  induction goesOn with
  | begins =>
    obtain ⟨released, seated, same, closed⟩ := settledWalk_closed checked
    refine ⟨released, same, ⟨settling_within, fun _ _ _ => rfl,
      fun visit from_ => ⟨(started visit from_).1, List.mem_append_left _ (started visit from_).2⟩, fun visit inside => ?_⟩,
      fun join inside joins element moved frees => ?_⟩
    · rcases List.mem_append.mp inside with inside | inside
      · exact owned visit inside
      · obtain ⟨join, among, rfl⟩ := List.mem_map.mp inside
        exact .completes (seated join among)
    · obtain ⟨other, among, alike⟩ := List.mem_map.mp (closed join inside joins element moved frees)
      exact unique ground.canonical (seated other among) inside alike ▸ among
  | @released start element join _ moved frees ih =>
    obtain ⟨released, same, follows, closed⟩ := ih
    refine ⟨released, same, { follows with started := fun other from_ => ?_ }, closed⟩
    rcases from_ with from_ | rfl
    · exact follows.started other from_
    · refine ⟨frees.seated, List.mem_append_right _ (List.mem_map.mpr ⟨join, ?_, rfl⟩)⟩
      refine closed join frees.seated (inclusiveJoin_of frees.inclusive) element ?_ (unblocks_of resolve ground.canonical frees)
      rcases moved with before | ⟨visit, chain, reached, anchors⟩
      · exact List.mem_append_left _ (completed element before)
      · refine List.mem_append_right _ (List.mem_filterMap.mpr ⟨(ofLaw visit, chain.head?), ?_, anchor_of anchors⟩)
        rw [checkedWalk_taken]
        exact (walked_counted ground follows (same ▸ checked) reached).2.2.1

/-- An element the law says may complete again in the closure it completed in, `comesAgain` finds. -/
theorem comesAgain_of {reading : Reading} {program : Program} (resolve : TargetsResolve program)
    (ground : Grounded reading program) {element : Element} (seated : element ∈ program.elements) (again : Laws.Flow.ComesAgain program element) :
    Kernel.Admission.Flow.Concurrency.comesAgain reading program element = true := by
  unfold Kernel.Admission.Flow.Concurrency.comesAgain Kernel.Admission.Flow.Concurrency.following
  cases checked : (Kernel.Admission.Flow.Concurrency.settledWalk reading program [element]
      (Kernel.Admission.Flow.after reading program Kernel.Admission.Flow.Concurrency.closureOrder element)).checked with
  | false => simp only [checked, Bool.false_eq_true, ite_false, Option.all_none]
  | true =>
    obtain ⟨start, goesOn, ⟨⟨_, entered⟩, ⟨_, completed⟩⟩⟩ := again
    have started : ∀ visit, Laws.Flow.OnwardVisit program Laws.Flow.settling element visit ∨ Laws.Flow.Beyond program element visit →
        Seated program visit ∧ ofLaw visit ∈
          Kernel.Admission.Flow.after reading program Kernel.Admission.Flow.Concurrency.closureOrder element := fun visit begins => by
      rw [after_eq]
      rcases begins with goes | beyond
      · refine ⟨onwardAlong_seated (.blind goes), List.mem_append_left _ (onward_sound ground.faithful ?_)⟩
        cases goes with
        | next continues => exact .next continues
        | parent ascends ends quiet named into found => exact .parent rfl ends quiet named rfl found
        | caller ascends ends quiet top located seated calls into => exact .caller rfl ends quiet top located seated calls rfl
      · exact ⟨beyond.elim (fun raised => catcher_seated raised.2 seated) fun besides =>
          beyondAlong_seated (chain := []) (tag := []) seated (.inr ⟨rfl, besides⟩),
            List.mem_append_right _ (beyond_of ground seated beyond)⟩
    have owned : ∀ visit ∈ Kernel.Admission.Flow.after reading program Kernel.Admission.Flow.Concurrency.closureOrder element,
        Owned program visit := fun visit inside => by
      rw [after_eq] at inside
      rcases List.mem_append.mp inside with goes | beyond
      · exact onwardVisits_own visit goes
      · exact beyond_own seated visit beyond
    obtain ⟨_, same, follows, _⟩ :=
      withReleased_follows resolve ground started owned (fun _ same => List.mem_singleton.mpr same) checked goesOn
    simp only [checked, ite_true, Option.all_some, Bool.and_eq_true, List.contains_iff_mem]
    rw [same, checkedWalk_begun, checkedWalk_completed]
    exact ⟨((walked_counted ground follows (same ▸ checked) entered).2.2.2.begun element rfl).1,
      (walked_counted ground follows (same ▸ checked) completed).2.2.2.completed element (.inl rfl)⟩

/-- A subject the law says may complete twice in one closure, `completesTwice` finds. -/
theorem completesTwice_of {reading : Reading} {program : Program} (resolve : TargetsResolve program)
    (ground : Grounded reading program) {subject : ElementId} (twice : Laws.Flow.CompletesTwice program subject) :
    (program.element? subject).any (Kernel.Admission.Flow.Concurrency.completesTwice reading program) = true := by
  obtain ⟨element, located, joint, either⟩ := twice
  have seated := element?_mem located
  rw [located, Option.any_some]
  unfold Kernel.Admission.Flow.Concurrency.completesTwice
  refine Bool.and_eq_true_iff.mpr ⟨Bool.not_eq_true' _ ▸ Bool.eq_false_iff.mpr fun alone => joint (endsAlone_iff.mp alone),
    Bool.or_eq_true_iff.mpr ((or_assoc.mpr either).imp (fun either => ?_) fun ⟨loops, meets⟩ => ?_)⟩
  · refine Bool.or_eq_true_iff.mpr (either.imp (fun crowded => ?_) (comesAgain_of resolve ground seated))
    exact Bool.not_eq_true' _ ▸ Bool.eq_false_iff.mpr fun once => crowded (runsOnce_sound resolve ground seated once)
  · refine Bool.and_eq_true_iff.mpr ⟨loopingScope_iff.mpr loops, Bool.or_eq_true_iff.mpr (meets.imp ?_ ?_)⟩
    · exact fun ⟨_, _, typed, ends⟩ => instance_completes resolve ground seated typed ends
    · exact fun ⟨inner, inside, resumes, around⟩ => List.any_eq_true.mpr ⟨inner, inside,
        Bool.and_eq_true_iff.mpr ⟨resumesTogether_of resumes, encompasses_of ground.canonical around⟩⟩

/-- `groupsOf` lists the law's groups. -/
theorem groupsOf_iff {reading : Reading} {program : Program} (ground : Grounded reading program) {thrower : Element}
    (seated : thrower ∈ program.elements) {subject group : ElementId} :
    group ∈ Kernel.Admission.Flow.Concurrency.groupsOf program thrower subject ↔ Laws.Flow.GroupOf program thrower subject group := by
  unfold Kernel.Admission.Flow.Concurrency.groupsOf Laws.Flow.GroupOf
  cases located : program.element? subject with
  | none => simp only [Option.map_none, Option.getD_none, List.not_mem_nil, reduceCtorEq, false_and, exists_false]
  | some element =>
    have inside := element?_mem located
    have apart : ∀ {scope : Element}, (!(ancestors program program.elements.length thrower.header.parent).any (·.header.id == scope.header.id)) = true ↔
        ∀ around, Laws.Flow.Ancestor program thrower around → around.header.id ≠ scope.header.id := fun {scope} => by
      rw [Bool.not_eq_true', List.any_eq_false]
      exact ⟨fun none around encloses same => none around (ancestors_of ground.canonical ground.ended seated encloses) (beq_iff_eq.mpr same),
        fun none around listed same => none around (ancestors_ancestor ground.canonical seated listed) (beq_iff_eq.mp same)⟩
    simp only [Option.map_some, Option.getD_some, List.mem_map, List.mem_filter, Bool.and_eq_true, loopingScope_iff, apart]
    constructor
    · rintro ⟨scope, ⟨listed, loops, outside⟩, rfl⟩
      exact ⟨element, scope, rfl, ancestors_ancestor ground.canonical inside listed, loops, outside, rfl⟩
    · rintro ⟨_, scope, ⟨⟩, enclosed⟩
      obtain ⟨around, loops, outside, rfl⟩ := enclosed
      exact ⟨scope, ⟨ancestors_of ground.canonical ground.ended inside around, loops, outside⟩, rfl⟩

/-- A unit and the run of one element beside it, that run's uses without those `outside` leaves to it: the closure that adds
the run's contribution covers both. -/
theorem ran_covers {reading : Reading} {program : Program} (ground : Grounded reading program) {unit : Laws.Flow.WorkUnit}
    {walk : Kernel.Admission.Flow.Walk} {begun : List Kernel.Admission.Flow.Visit} (follows : Follows program unit walk begun)
    (checked : (checkedWalk reading program walk begun).checked = true) {element : Element} (seated : element ∈ program.elements)
    {runs : Prop} {own : Laws.Flow.Use → Prop} {kept : Kernel.Admission.Flow.Use → Bool}
    (leaves : ∀ used use, (useOf use).thing = used.thing → own used → kept use = true)
    {account : Laws.Flow.Account} {closure : Closure}
    (made : account =
      { unit.account program with
        footprint := fun found => (unit.account program).footprint found ∨ (runs ∧ found = Laws.Flow.runFootprint program element)
        withdraws := fun region => (unit.account program).withdraws region ∨ (runs ∧ Laws.Flow.Unhandled program element region)
        opens := fun thing => (unit.account program).opens thing ∨
          (runs ∧ ∃ id, thing = .records id ∧ Laws.Flow.Records program element id)
        uses := fun used => Laws.Flow.Uses program (fun other => Laws.Flow.Acts program unit other ∨ (runs ∧ other = element))
          (fun names => Laws.Flow.Writing program unit names ∨
            (runs ∧ names = (Laws.Flow.runFootprint program element).writes)) used ∧ own used
        ends := fun thing => (unit.account program).ends thing ∨
          (runs ∧ thing = .subscriptions element.header.id ∧ element.envelope?.isSome = true)
        exposed := fun id => (∃ other, other.header.id = id ∧ Laws.Flow.Exposes program unit other) ∨
          ∃ used, (Laws.Flow.Uses program (fun other => Laws.Flow.Acts program unit other ∨ (runs ∧ other = element))
            (fun names => Laws.Flow.Writing program unit names ∨
              (runs ∧ names = (Laws.Flow.runFootprint program element).writes)) used ∧ own used) ∧ used.thing.host = id })
    (counted : closure =
      { checkedWalk reading program walk begun with
        footprint := (checkedWalk reading program walk begun).footprint.union
          (Kernel.Admission.Flow.contribution reading program element).footprint
        completed := element.header.id :: (checkedWalk reading program walk begun).completed
        withdraws := (Kernel.Admission.Flow.contribution reading program element).withdraws ++
          (checkedWalk reading program walk begun).withdraws
        uses := (Kernel.Admission.Flow.usesOf reading program
          (element.header.id :: (checkedWalk reading program walk begun).completed)
          ((checkedWalk reading program walk begun).footprint.union
            (Kernel.Admission.Flow.contribution reading program element).footprint).writes).filter kept }) :
    Covers program account closure := by
  subst made counted
  have covers := checkedWalk_covers ground follows checked
  have ran {other : Element} (act : Laws.Flow.Acts program unit other ∨ (runs ∧ other = element)) :
      other ∈ program.elements ∧
        other.header.id ∈ element.header.id :: (checkedWalk reading program walk begun).completed := by
    rcases act with act | ⟨_, rfl⟩
    · obtain ⟨inside, done⟩ := acts_counted ground follows checked act
      exact ⟨inside, List.mem_cons_of_mem _ done⟩
    · exact ⟨seated, List.mem_cons_self⟩
  have uses {used : Laws.Flow.Use} (uses : Laws.Flow.Uses program (fun other => Laws.Flow.Acts program unit other ∨ (runs ∧ other = element))
      (fun names => Laws.Flow.Writing program unit names ∨
        (runs ∧ names = (Laws.Flow.runFootprint program element).writes)) used) (owned : own used) :
      ∃ use ∈ (Kernel.Admission.Flow.usesOf reading program
          (element.header.id :: (checkedWalk reading program walk begun).completed)
          ((checkedWalk reading program walk begun).footprint.union
            (Kernel.Admission.Flow.contribution reading program element).footprint).writes).filter kept,
        (useOf use).thing = used.thing ∧ (useOf use).named = used.named ∧ (used.takes = true → use.takes = true) := by
    obtain ⟨use, listed, thing, rest⟩ := usesOf_sound ground.faithful routing_waits
      (completed := element.header.id :: (checkedWalk reading program walk begun).completed)
      (written := ((checkedWalk reading program walk begun).footprint.union
        (Kernel.Admission.Flow.contribution reading program element).footprint).writes)
      (fun other act => ⟨ground.canonical.element other (ran act).1, (ran act).2⟩)
      (by
        rintro names (⟨visit, chain, found, ⟨reached, account, rfl⟩⟩ | ⟨_, rfl⟩)
        · exact (footprint_covered ground follows checked reached account).2.trans (footprint_left _ _).2
        · rw [← contribution_run ground.faithful]
          exact (footprint_right _ _).2)
      (fun other found act compensates handles => handlersOf_of ground (ran act).1 compensates handles) uses
    exact ⟨use, List.mem_filter.mpr ⟨listed, leaves used use thing owned⟩, thing, rest⟩
  exact {
    footprint := fun found printed => by
      rcases printed with printed | ⟨_, rfl⟩
      · obtain ⟨reads, writes⟩ := covers.footprint found printed
        exact ⟨reads.trans (footprint_left _ _).1, writes.trans (footprint_left _ _).2⟩
      · rw [← contribution_run ground.faithful]
        exact footprint_right _ _
    withdraws := fun region removed => by
      rcases removed with removed | ⟨_, unhandled⟩
      · obtain ⟨withdrawal, inside, same⟩ := covers.withdraws region removed
        exact ⟨withdrawal, List.mem_append_right _ inside, same⟩
      · obtain ⟨withdrawal, inside, same⟩ := unhandled_counted ground seated unhandled
        exact ⟨withdrawal, List.mem_append_left _ inside, same⟩
    exposed := fun id exposed => by
      rcases exposed with ⟨other, rfl, exposes⟩ | ⟨used, ⟨acted, owned⟩, rfl⟩
      · exact .inl (exposes_counted ground follows checked exposes)
      · obtain ⟨use, inside, thing, _⟩ := uses acted owned
        refine .inr ⟨use, inside, ?_⟩
        rw [← thing]
        simp only [useOf]
        split <;> rfl
    uses := fun _ ⟨acted, owned⟩ => uses acted owned
    opened := fun id opens => covers.opened id (opens.resolve_right fun ⟨_, _, same, _⟩ => nomatch same)
    recorded := fun id opens => by
      rcases opens with ⟨other, act, records⟩ | ⟨runs, _, same, records⟩
      · exact ⟨other.header.id, (ran (.inl act)).2, records⟩
      · cases same
        exact ⟨element.header.id, List.mem_cons_self, records⟩
    ended := fun id ends => by
      rcases ends with ends | ⟨_, same, hosts⟩
      · obtain ⟨done, hosts⟩ := covers.ended id ends
        exact ⟨List.mem_cons_of_mem _ done, hosts⟩
      · cases same
        exact ⟨List.mem_cons_self, by simp only [ground.canonical.element element seated, Option.any_some, hosts]⟩
    kept := fun id ends => ends.elim (covers.kept id) fun ⟨_, same, _⟩ => nomatch same }

/-- The run of one handler, `compensationFanOut`'s unit covers. -/
theorem handler_covers {reading : Reading} {program : Program} (resolve : TargetsResolve program) (ground : Grounded reading program) {element : Element}
    (seated : element ∈ program.elements) {begun : Closure}
    (made : begun = heldWalk reading program (holding reading program (some element)
      (element.header.id :: sharedBy program (some element) (some element)) (some element.header.id)) [.enters element])
    (checked : begun.checked = true) :
    Covers program (Laws.Flow.handlerAccount program element)
      (if awaitsStimulus element then begun
      else
        { begun with
          footprint := begun.footprint.union (Kernel.Admission.Flow.contribution reading program element).footprint
          completed := element.header.id :: begun.completed
          withdraws := (Kernel.Admission.Flow.contribution reading program element).withdraws ++ begun.withdraws
          uses := (Kernel.Admission.Flow.usesOf reading program (element.header.id :: begun.completed)
              (begun.footprint.union (Kernel.Admission.Flow.contribution reading program element).footprint).writes).filter fun use =>
            !(use.tag == .compensates && (Kernel.Admission.Flow.subjectsOf program element).any (encompasses program · use.id)) }) := by
  have shares : ∀ id ∈ element.header.id :: sharedBy program (some element) (some element), Laws.Flow.AtOrAbove program element.header.id id := by
    intro id inside
    rcases List.mem_cons.mp inside with rfl | shared
    · exact .inl rfl
    · obtain ⟨other, named, encloses⟩ := (sharedBy_encloses ground.canonical ground.ended shared).1
      cases named
      exact .inr (encloses seated)
  have base : Follows program { walk := Laws.Flow.stoppingAt (some element.header.id) (Laws.Flow.AtOrAbove program element.header.id)
                                start := (· = .enters element), lasts := Laws.Flow.Lasts program element.header.id }
      (holding reading program (some element) (element.header.id :: sharedBy program (some element) (some element))
        (some element.header.id)).walk [.enters element] :=
    { within := stoppingAt_within (fun _ => id) shares
      waits := fun _ _ _ => rfl
      started := by rintro _ rfl; exact ⟨seated, List.mem_cons_self⟩
      owned := fun _ inside => List.mem_singleton.mp inside ▸ .enters seated }
  obtain ⟨walk, same, _, follows⟩ := heldWalk_follows ground base
    (holding_surely resolve ground shares fun _ _ named lasts => by cases named; exact lasts seated) (wandered := false) False.elim
  rw [same] at made
  subst made
  have follows := follows checked
  have covers := checkedWalk_covers ground follows checked
  split
  · rename_i waits
    have idle : ¬ ¬ Laws.Flow.AwaitsStimulus element := fun runs => runs (awaitsStimulus_iff.mp waits)
    have own : ∀ used, (Laws.Flow.handlerAccount program element).uses used →
        (Laws.Flow.WorkUnit.uses program (Laws.Flow.held program
          { walk := Laws.Flow.stoppingAt (some element.header.id) (Laws.Flow.AtOrAbove program element.header.id)
            start := (· = .enters element), lasts := Laws.Flow.Lasts program element.header.id })) used := fun used ⟨uses, _⟩ => by
      cases uses with
      | signals act caught anchored takes => exact .signals (act.resolve_right fun runs => idle runs.1) caught anchored takes
      | writes wrote some_ caught truth anchored takes =>
        exact .writes (wrote.resolve_right fun runs => idle runs.1) some_ caught truth anchored takes
      | compensates act compensated => exact .compensates (act.resolve_right fun runs => idle runs.1) compensated
    exact {
      footprint := fun found printed => covers.footprint found (printed.resolve_right fun runs => idle runs.1)
      withdraws := fun region removed => covers.withdraws region (removed.resolve_right fun runs => idle runs.1)
      exposed := fun id exposed => covers.exposed id (exposed.imp (fun begins => begins) fun ⟨used, uses, same⟩ =>
        ⟨used, own used uses, same⟩)
      uses := fun used uses => covers.uses used (own used uses)
      opened := fun id opens => covers.opened id (opens.resolve_right fun runs => idle runs.1)
      recorded := fun id opens => covers.recorded id (opens.resolve_right fun runs => idle runs.1)
      ended := fun id ends => covers.ended id (ends.resolve_right fun runs => idle runs.1)
      kept := fun id ends => covers.kept id (ends.resolve_right fun runs => idle runs.1) }
  · refine ran_covers ground follows checked seated (runs := ¬ Laws.Flow.AwaitsStimulus element) ?_ rfl rfl
    intro used use thing outside
    refine Bool.not_eq_true' _ ▸ Bool.eq_false_iff.mpr fun kept => ?_
    obtain ⟨compensates, within⟩ := Bool.and_eq_true_iff.mp kept
    obtain ⟨subject, names, around⟩ := List.any_eq_true.mp within
    refine outside use.id subject ?_ (subjectsOf_subject names) (removes_of_checked ground.canonical ground.ended around)
    rw [← thing]
    simp only [useOf, beq_iff_eq.mp compensates, ite_true]

/-- A path the walk finds from one element, the law has. -/
theorem flowReaches_from {program : Program} {source target : ElementId} (found : flowReaches program [source] target = true) :
    Laws.Flow.TransitPath program source target := by
  obtain ⟨_, listed, path⟩ := flowReaches_path found
  exact List.mem_singleton.mp listed ▸ path

theorem bounds_leads {program : Program} {first second : ElementId}
    (found : Kernel.Admission.Flow.Concurrency.bounds program first second = true) : Laws.Flow.BoundaryLeads program first second := by
  obtain ⟨source, listed, path⟩ := flowReaches_path found
  cases located : program.element? first with
  | none => rw [located] at listed; cases listed
  | some host =>
    cases has : host.envelope? with
    | none => simp only [located, Option.bind_some, has, Option.map_none, Option.getD_none] at listed; cases listed
    | some envelope =>
      simp only [located, Option.bind_some, has, Option.map_some, Option.getD_some] at listed
      obtain ⟨boundary, inside, rfl⟩ := List.mem_map.mp listed
      exact ⟨host, envelope, boundary, located, has, inside, path⟩

/-! ## What one input begins, and the subjects its closure orders -/

private theorem rootStart_iff {program : Program} {element : Element} :
    (element.start?.isSome && element.header.parent.isNone && !program.inCalledProcess element.header.id) = true ↔
      Laws.Flow.RootStart program element := by
  simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none, Laws.Flow.RootStart, and_assoc]

/-- The level an entry opens is a Scope's children or a Call's. -/
theorem opensLevel_cases {program : Program} {element : Element} {level : List Element}
    (opens : Laws.Flow.OpensLevel program element level) :
    (∃ header payload, element.scope? = some (header, payload) ∧ level = program.children (some header.id)) ∨
      (element.scope? = none ∧ Laws.Flow.CalledLevel program element level) := by
  rcases opens with scoped_ | ⟨header, payload, work, ⟨process, has, call, ⟨bound, rfl⟩⟩⟩
  · exact .inl scoped_
  · refine .inr ⟨?_, work, by simp only [has, Option.bind_some, call], process, bound, rfl⟩
    exact Laws.Step.activity?_scope? (Option.isSome_iff_exists.mpr ⟨_, has⟩)

/-- A Conditional resumption the law says an entry arms, `armedOn` lists. -/
theorem armed_mem {program : Program} {element : Element} (seated : element ∈ program.elements) {visit : Laws.Flow.Visit}
    (armed : Laws.Flow.Armed program element visit) : Seated program visit ∧ ofLaw visit ∈ (armedOn program element).1 := by
  unfold Kernel.Admission.Flow.Concurrency.armedOn
  have listed : ∀ {envelope : Envelope} {boundary : Boundary}, element.envelope? = some envelope → boundary ∈ envelope.boundaries →
      Laws.Flow.Conditional boundary.subscription → ofLaw (.fires boundary) ∈
        (((element.envelope?.map (·.boundaries)).getD []).filter (Kernel.Admission.Flow.conditional ·.subscription)).map
          Kernel.Admission.Flow.Visit.fires := fun has inside picked =>
    List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨by simpa only [has, Option.map_some, Option.getD_some] using inside,
      conditional_of picked⟩, rfl⟩
  have starts : ∀ {level : List Element} {start : Element} {subscription : Subscription}, start ∈ level →
      Laws.Flow.EventSubProcessStart start subscription → Laws.Flow.Conditional subscription → ofLaw (.enters start) ∈
        (Kernel.Admission.Flow.startingSubProcesses level Kernel.Admission.Flow.conditional).map Kernel.Admission.Flow.Visit.enters :=
    fun inside starting picked => List.mem_map.mpr ⟨_, startingSubProcesses_mem inside starting (conditional_of picked), rfl⟩
  cases armed with
  | boundary has inside picked =>
    refine ⟨⟨element, seated, _, has, inside⟩, ?_⟩
    split
    · exact List.mem_append_left _ (listed has inside picked)
    · split
      · rename_i root
        rw [(Laws.Step.start?_alone (rootStart_iff.mp root).1).2.2] at has
        cases has
      · exact List.mem_append_left _ (listed has inside picked)
  | start opens inside starting picked =>
    rcases opensLevel_cases opens with ⟨header, payload, has, rfl⟩ | ⟨none, called⟩
    · refine ⟨mem_children inside, ?_⟩
      rw [has]
      exact List.mem_append_right _ (starts inside starting picked)
    · have unrooted : ¬ Laws.Flow.RootStart program element := by
        rintro ⟨begins, _⟩
        obtain ⟨_, call, _⟩ := called
        rw [(Laws.Step.start?_alone begins).1] at call
        cases call
      refine ⟨?_, ?_⟩
      · obtain ⟨_, _, _, ⟨_, rfl⟩⟩ := called
        exact mem_processChildren inside
      · simp only [none, ite_eq_right (fun root => unrooted (rootStart_iff.mp root))]
        exact List.mem_append_right _ (starts (calledLevel_mem called inside) starting picked)
  | root root inside starting picked =>
    refine ⟨mem_siblings inside, ?_⟩
    rw [(Laws.Step.start?_alone root.1).2.1]
    simp only [ite_eq_left (rootStart_iff.mpr root)]
    exact starts inside starting picked

theorem armedOn_own {program : Program} {element : Element} (seated : element ∈ program.elements) :
    ∀ visit ∈ (armedOn program element).1, Owned program visit := fun visit inside => by
  unfold Kernel.Admission.Flow.Concurrency.armedOn at inside
  have fired : ∀ visit ∈ (((element.envelope?.map (·.boundaries)).getD []).filter
      (Kernel.Admission.Flow.conditional ·.subscription)).map Kernel.Admission.Flow.Visit.fires, Owned program visit := fun visit inside => by
    obtain ⟨boundary, listed, rfl⟩ := List.mem_map.mp inside
    exact .fires seated (List.mem_filter.mp listed).1
  have started : ∀ {level : List Element}, (∀ child ∈ level, child ∈ program.elements) →
      ∀ visit ∈ (Kernel.Admission.Flow.startingSubProcesses level Kernel.Admission.Flow.conditional).map Kernel.Admission.Flow.Visit.enters,
        Owned program visit := fun level visit inside => by
    obtain ⟨start, listed, rfl⟩ := List.mem_map.mp inside
    exact .enters (level start (starting_own start listed))
  split at inside
  · exact (List.mem_append.mp inside).elim (fired visit) (started (fun _ => mem_children) visit)
  · split at inside
    · exact started (fun _ => mem_siblings) visit inside
    · exact (List.mem_append.mp inside).elim (fired visit) (started calledLevel_own visit)

theorem closureStarts_own {reading : Reading} {program : Program} :
    ∀ begun ∈ Kernel.Admission.Flow.Concurrency.closureStarts reading program, ∀ visit ∈ begun, Owned program visit := fun begun listed visit inside => by
  unfold Kernel.Admission.Flow.Concurrency.closureStarts at listed
  rcases List.mem_cons.mp listed with rfl | listed
  · exact writeWakes_own visit inside
  · obtain ⟨element, seated, listed⟩ := List.mem_flatMap.mp listed
    rcases List.mem_append.mp listed with listed | listed
    · rcases List.mem_append.mp listed with listed | listed
      · split at listed
        · cases List.mem_singleton.mp listed
          split at inside
          · unfold Kernel.Admission.Flow.Concurrency.startEntered at inside
            rcases List.mem_cons.mp inside with rfl | armed
            · exact .enters seated
            · exact armedOn_own seated visit armed
          · exact List.mem_singleton.mp inside ▸ .enters seated
        · cases listed
      · split at listed
        · cases List.mem_singleton.mp listed
          exact List.mem_singleton.mp inside ▸ .completes seated
        · cases listed
    · obtain ⟨boundary, held, rfl⟩ := List.mem_map.mp listed
      exact List.mem_singleton.mp inside ▸ .fires seated (List.mem_filter.mp held).1

/-- What the law says one input begins a closure with, `closureStarts` lists together. -/
theorem inputStart_listed {reading : Reading} {program : Program} (ground : Grounded reading program)
    {start : Laws.Flow.Visit → Prop} (begins : Laws.Flow.InputStart program start) :
    ∃ begun ∈ Kernel.Admission.Flow.Concurrency.closureStarts reading program, ∀ visit, start visit →
      Seated program visit ∧ ofLaw visit ∈ begun := by
  unfold Kernel.Admission.Flow.Concurrency.closureStarts
  cases begins with
  | writes => exact ⟨_, List.mem_cons_self, fun visit wakes => ⟨writeWakes_seated wakes, writeWakes_mem wakes⟩⟩
  | @enters element seated unstarted at_ =>
    refine ⟨[.enters element], List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨element, seated, ?_⟩),
      fun visit same => same ▸ ⟨seated, List.mem_cons_self⟩⟩
    refine List.mem_append_left _ (List.mem_append_left _ ?_)
    rw [ite_eq_left, unstarted]
    · exact List.mem_cons_self
    · rcases at_ with inner | ⟨top, unled, plain⟩
      · exact Bool.or_eq_true_iff.mpr (.inr (eventSubProcess_iff.mp inner))
      · simp only [top, unled, plain, Option.isNone_none, List.isEmpty_nil, Bool.not_false, Bool.and_self, Bool.true_or]
  | @starts element seated started top unled plain =>
    refine ⟨Kernel.Admission.Flow.Concurrency.startEntered program element,
      List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨element, seated, ?_⟩), fun visit from_ => ?_⟩
    · refine List.mem_append_left _ (List.mem_append_left _ ?_)
      rw [ite_eq_left, ite_eq_left started]
      · exact List.mem_cons_self
      · simp only [top, unled, plain, Option.isNone_none, List.isEmpty_nil, Bool.not_false, Bool.and_self, Bool.true_or]
    · unfold Kernel.Admission.Flow.Concurrency.startEntered
      rcases from_ with rfl | armed
      · exact ⟨seated, List.mem_cons_self⟩
      · exact ⟨(armed_mem seated armed).1, List.mem_cons_of_mem _ (armed_mem seated armed).2⟩
  | @resumes element seated waits =>
    refine ⟨[.completes element], List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨element, seated, ?_⟩),
      fun visit same => same ▸ ⟨seated, List.mem_cons_self⟩⟩
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    rw [ite_eq_left (awaitsStimulus_iff.mpr waits)]
    exact List.mem_cons_self
  | @fires host envelope boundary seated has inside other =>
    refine ⟨[.fires boundary], List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨host, seated, ?_⟩),
      fun visit same => same ▸ ⟨⟨host, seated, envelope, has, inside⟩, List.mem_cons_self⟩⟩
    refine List.mem_append_right _ (List.mem_map.mpr ⟨boundary, List.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩)
    · simpa only [has, Option.map_some, Option.getD_some] using inside
    · exact Bool.not_eq_true' _ ▸ Bool.eq_false_iff.mpr fun takes => other ((ground.faithful.compensationStart _).mp takes)

/-- Two subjects the law says one closure may complete, `sharesClosure` finds. -/
theorem sharesClosure_of {reading : Reading} {program : Program} (resolve : TargetsResolve program)
    (ground : Grounded reading program) {first second : ElementId} (shares : Laws.Flow.SharesClosure program first second) :
    Kernel.Admission.Flow.Concurrency.sharesClosure reading program first second = true := by
  obtain ⟨_, start, begins, ⟨goesOn, both⟩⟩ := shares
  obtain ⟨begun, listed, started⟩ := inputStart_listed ground begins
  unfold Kernel.Admission.Flow.Concurrency.sharesClosure Kernel.Admission.Flow.Concurrency.inputClosures
  refine List.any_eq_true.mpr ⟨_, List.mem_map.mpr ⟨begun, listed, rfl⟩, ?_⟩
  cases checked : (Kernel.Admission.Flow.Concurrency.settledWalk reading program [] begun).checked with
  | false => simp only [checked, Bool.not_false, Bool.true_or]
  | true =>
    obtain ⟨_, same, follows, _⟩ := withReleased_follows resolve ground started (closureStarts_own begun listed) (fun _ none_ => none_.elim) checked goesOn
    have completed : ∀ id, id = first ∨ id = second →
        id ∈ (Kernel.Admission.Flow.Concurrency.settledWalk reading program [] begun).completed := fun id one => by
      obtain ⟨element, chain, rfl, reached⟩ := both id one
      rw [same, checkedWalk_completed]
      exact (walked_counted ground follows (same ▸ checked) reached).2.2.2.completed element (.inl rfl)
    simp only [checked, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.contains_iff_mem]
    exact ⟨completed first (.inl rfl), completed second (.inr rfl)⟩

theorem structureOrders_orders {program : Program} {first second : ElementId}
    (found : Kernel.Admission.Flow.Concurrency.structureOrders program first second = true) :
    Laws.Flow.StructureOrders program first second := by
  unfold Kernel.Admission.Flow.Concurrency.structureOrders at found
  simp only [Bool.or_eq_true, Bool.and_eq_true] at found
  exact found.imp (.imp_left flowReaches_from) (.imp_left flowReaches_from)

theorem followsOnce_follows {reading : Reading} {program : Program} (resolve : TargetsResolve program)
    (ground : Grounded reading program) {first second : ElementId}
    (found : Kernel.Admission.Flow.Concurrency.followsOnce reading program first second = true) : Laws.Flow.Follows program first second := by
  unfold Kernel.Admission.Flow.Concurrency.followsOnce at found
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at found
  obtain ⟨⟨⟨leads, once⟩, back⟩, structure_⟩ := found
  obtain ⟨element, located, once⟩ := (Option.any_eq_true _ _).mp once
  refine ⟨flowReaches_from leads, ⟨element, located, runsOnce_sound resolve ground (element?_mem located) once⟩,
    back.imp flowReaches_from fun never goes => ?_, fun shares => ?_⟩
  · rw [reaches_of resolve List.mem_cons_self goes] at never
    cases never
  · refine structureOrders_orders (structure_.resolve_right fun apart => ?_)
    rw [sharesClosure_of resolve ground shares] at apart
    cases apart

theorem alternate_alternates {program : Program} {first second : ElementId}
    (found : Kernel.Admission.Flow.Concurrency.alternate program first second = true) : Laws.Flow.Alternate program first second := by
  unfold Kernel.Admission.Flow.Concurrency.alternate at found
  simp only [Bool.and_eq_true] at found
  obtain ⟨⟨⟨one, two⟩, forth⟩, back⟩ := found
  have alone : ∀ {id : ElementId}, (program.element? id).any Kernel.Admission.Flow.Concurrency.endsAlone = true →
      ∃ element, program.element? id = some element ∧ Laws.Flow.EndsAlone element := fun found => by
    obtain ⟨element, located, ends⟩ := (Option.any_eq_true _ _).mp found
    exact ⟨element, located, endsAlone_iff.mp ends⟩
  exact ⟨alone one, alone two, flowReaches_from forth, flowReaches_from back⟩

/-- Two subjects `orderedSubjects` orders, the law orders. -/
theorem orderedSubjects_ordered {reading : Reading} {program : Program} (resolve : TargetsResolve program)
    (ground : Grounded reading program) {thrower : Element} (seated : thrower ∈ program.elements) {first second : ElementId}
    (found : Kernel.Admission.Flow.Concurrency.orderedSubjects reading program thrower first second = true) :
    Laws.Flow.OrderedSubjects program thrower first second := by
  unfold Kernel.Admission.Flow.Concurrency.orderedSubjects at found
  have never : ∀ {subject : ElementId},
      (!(program.element? subject).any (Kernel.Admission.Flow.Concurrency.completesTwice reading program)) = true →
        ¬ Laws.Flow.CompletesTwice program subject := fun once twice => by
    rw [completesTwice_of resolve ground twice] at once; cases once
  have single : ∀ {subject : ElementId}, (∀ group ∈ Kernel.Admission.Flow.Concurrency.groupsOf program thrower subject,
      (!(program.element? group).any (Kernel.Admission.Flow.Concurrency.completesTwice reading program)) = true) →
        ∀ group, Laws.Flow.GroupOf program thrower subject group → ¬ Laws.Flow.CompletesTwice program group :=
    fun every group holds => never (every group ((groupsOf_iff ground seated).mpr holds))
  rcases Bool.or_eq_true_iff.mp found with same | apart
  · obtain ⟨same, every⟩ := Bool.and_eq_true_iff.mp same
    have every := List.all_eq_true.mp every
    exact .inl ⟨beq_iff_eq.mp same, ⟨fun _ => .rfl, single fun group listed => every group (List.mem_cons_of_mem _ listed)⟩,
      never (every first List.mem_cons_self)⟩
  · obtain ⟨left, ours, apart⟩ := List.any_eq_true.mp apart
    obtain ⟨right, theirs, apart⟩ := List.any_eq_true.mp apart
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne] at apart
    obtain ⟨⟨⟨distinct, alike⟩, every⟩, ordered⟩ := apart
    have alike := beq_iff_eq.mp alike
    have held : ∀ {member subject : ElementId}, member ∈ subject :: Kernel.Admission.Flow.Concurrency.groupsOf program thrower subject →
        member = subject ∨ Laws.Flow.GroupOf program thrower subject member :=
      fun listed => (List.mem_cons.mp listed).imp_right (groupsOf_iff ground seated).mp
    refine .inr ⟨left, right, held ours, held theirs, distinct, ⟨fun group => ?_, single (List.all_eq_true.mp every)⟩, ?_⟩
    · rw [← groupsOf_iff ground seated, ← groupsOf_iff ground seated, alike]
    · rcases ordered with (((one | two) | three) | four) | five
      · exact .inl (bounds_leads one)
      · exact .inr (.inl (bounds_leads two))
      · exact .inr (.inr (.inl (followsOnce_follows resolve ground three)))
      · exact .inr (.inr (.inr (.inl (followsOnce_follows resolve ground four))))
      · exact .inr (.inr (.inr (.inr (alternate_alternates five))))

/-- Two handlers whose subjects `compensationFanOut` orders, pair by pair, the law orders. -/
theorem handlers_ordered {reading : Reading} {program : Program} (resolve : TargetsResolve program)
    (ground : Grounded reading program) {thrower left right : Element} (seated : thrower ∈ program.elements)
    (ordered : ((Kernel.Admission.Flow.subjectsOf program left).all fun first => (Kernel.Admission.Flow.subjectsOf program right).all
      (Kernel.Admission.Flow.Concurrency.orderedSubjects reading program thrower first)) = true) :
    Laws.Flow.Ordered program thrower left right := fun first second one two =>
  orderedSubjects_ordered resolve ground seated
    (List.all_eq_true.mp (List.all_eq_true.mp ordered first (subjectsOf_mem one)) second (subjectsOf_mem two))

theorem ordered_symm {program : Program} {thrower left right : Element} (ordered : Laws.Flow.Ordered program thrower left right) :
    Laws.Flow.Ordered program thrower right left := by
  intro first second one two
  rcases ordered second first two one with ⟨rfl, once⟩ | ⟨ours, theirs, held, shown⟩
  · exact .inl ⟨rfl, once⟩
  · obtain ⟨holds, distinct, ⟨alike, single⟩, order⟩ := shown
    refine .inr ⟨theirs, ours, holds, held, distinct.symm, ⟨fun group => (alike group).symm,
      fun group inside => single group ((alike group).mpr inside)⟩, ?_⟩
    rcases order with one | two | three | four | ⟨alone, other, forth, back⟩
    · exact .inr (.inl one)
    · exact .inl two
    · exact .inr (.inr (.inr (.inl three)))
    · exact .inr (.inr (.inl four))
    · exact .inr (.inr (.inr (.inr ⟨other, alone, back, forth⟩)))

/-- What `compensationFanOut` compares: every two handlers of its list it leaves unordered, and each with itself. -/
private theorem handlerPairs_free {reading : Reading} {program : Program} {unit : Element → Closure} {ordered : Element → Element → Bool} :
    ∀ {list : List Element}, Kernel.Admission.Flow.Concurrency.compensationFanOut.pairs reading program unit ordered list = none →
      (list.Pairwise fun own other => ordered own other = false → conflict reading program (unit own) (unit other) = none) ∧
        ∀ own ∈ list, ordered own own = false → conflict reading program (unit own) (unit own) = none
  | [], _ => ⟨.nil, fun _ inside => nomatch inside⟩
  | own :: rest, free => by
    unfold Kernel.Admission.Flow.Concurrency.compensationFanOut.pairs at free
    simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_none_iff, List.findSome?_eq_none_iff, List.mem_filter,
      Bool.not_eq_true'] at free
    obtain ⟨against, later⟩ := free
    obtain ⟨between, itself⟩ := handlerPairs_free later
    refine ⟨.cons (fun other inside unordered => against other ⟨List.mem_cons_of_mem _ inside, unordered⟩) between, fun other inside unordered => ?_⟩
    rcases List.mem_cons.mp inside with rfl | inside
    · exact against other ⟨List.mem_cons_self, unordered⟩
    · exact itself other inside unordered

/-- **The handlers one Compensation throw or Cancel End begins together are apart** where `compensationFanOut` frees them
(BPMN 2.0.2 §13.5.5). -/
theorem compensating_apart {reading : Reading} {program : Program} (resolve : TargetsResolve program)
    (ground : Grounded reading program) {thrower first second : Element} (seated : thrower ∈ program.elements)
    (free : compensationFanOut reading program thrower = none) (compensates : Laws.Flow.Compensates program thrower)
    (one : Laws.Flow.HandlersOf program thrower first) (two : Laws.Flow.HandlersOf program thrower second)
    (unordered : ¬ Laws.Flow.Ordered program thrower first second) :
    Freed program (Laws.Flow.handlerAccount program first) (Laws.Flow.handlerAccount program second) := by
  unfold Kernel.Admission.Flow.Concurrency.compensationFanOut at free
  simp only [ground.faithful.compensates thrower compensates, Bool.not_true, Bool.false_eq_true, ite_false] at free
  obtain ⟨between, itself⟩ := handlerPairs_free free
  have listed : ∀ {handler : Element}, Laws.Flow.HandlersOf program thrower handler →
      handler ∈ Kernel.Admission.Flow.handlersOf reading program thrower := fun holds => handlersOf_of ground seated compensates holds
  by_cases same : first.header.id = second.header.id
  · obtain rfl : first = second := Option.some.inj ((ground.canonical.element _ (handlersOf_seated one)).symm.trans
      (same ▸ ground.canonical.element _ (handlersOf_seated two)))
    have covers := handler_covers resolve ground (handlersOf_seated one) rfl
    exact conflict_free ground (itself first (listed one)
      (Bool.eq_false_iff.mpr fun ordered => unordered (handlers_ordered resolve ground seated ordered)))
      (fun checked => covers (by split at checked <;> exact checked)) fun checked => covers (by split at checked <;> exact checked)
  · have ours := handler_covers resolve ground (handlersOf_seated one) rfl
    have theirs := handler_covers resolve ground (handlersOf_seated two) rfl
    rcases either_of_pairwise between (listed one) (listed two) fun equal => same (equal ▸ rfl) with free | free
    · exact conflict_free ground
        (free (Bool.eq_false_iff.mpr fun ordered => unordered (handlers_ordered resolve ground seated ordered)))
        (fun checked => ours (by split at checked <;> exact checked)) fun checked => theirs (by split at checked <;> exact checked)
    · exact (conflict_free ground
        (free (Bool.eq_false_iff.mpr fun ordered => unordered (ordered_symm (handlers_ordered resolve ground seated ordered))))
        (fun checked => theirs (by split at checked <;> exact checked))
        fun checked => ours (by split at checked <;> exact checked)).symm

/-! ## A Signal throw -/

/-- What admission says the throw of `thrower` took, the law does. -/
theorem thrown_took {reading : Reading} {program : Program} {thrower : Element} :
    ∀ id ∈ takenBy reading program (Kernel.Admission.Flow.thrownSignal thrower),
      Laws.Flow.TakenBy program thrower (.subscriptions id) := by
  intro id inside
  cases thrown : Kernel.Admission.Flow.thrownSignal thrower with
  | none => rw [thrown] at inside; cases inside
  | some signal =>
    rw [thrown] at inside
    obtain ⟨own, throws, signals⟩ := thrownSignal_iff.mp thrown
    exact ⟨own, signal, throws, signals, takenBy_taken ((Laws.Flow.sameSignal_equivalence program).refl signal) inside⟩

private theorem signalPairs_free {reading : Reading} {program : Program} {taken : List ElementId} :
    ∀ {wakes : List Kernel.Admission.Flow.Visit},
      Kernel.Admission.Flow.Concurrency.signalFanOut.pairs reading program taken wakes = none →
      wakes.Pairwise fun visit other => withdrawsHostBoundary reading program visit other = false ∧
        withdrawsHostBoundary reading program other visit = false ∧ pairConflict reading program visit other taken = none
  | [], _ => .nil
  | visit :: rest, free => by
    unfold Kernel.Admission.Flow.Concurrency.signalFanOut.pairs at free
    simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_none_iff] at free
    refine .cons (fun other inside => ?_) (signalPairs_free free.2)
    have each := List.findSome?_eq_none_iff.mp free.1 other inside
    split at each
    · cases each
    · rename_i quiet
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at quiet
      exact ⟨quiet.1, quiet.2, each⟩

/-- **The units one Signal throw starts are apart** where `signalFanOut` frees them, and none of its resumptions withdraws
a boundary another fires (BPMN 2.0.2 §10.5.1). -/
theorem signalled_apart {reading : Reading} {program : Program} (ground : Grounded reading program) (placed : Placed program)
    {thrower : Element} (seated : thrower ∈ program.elements) (free : signalFanOut reading program thrower = none) :
    (∀ {left right : Laws.Flow.Account}, Laws.Flow.SignalPair program thrower left right → Freed program left right) ∧
      ∀ visit other, Laws.Flow.SignalWake program thrower visit → Laws.Flow.SignalWake program thrower other →
        ¬ Laws.Flow.WithdrawsBoundary program visit other := by
  have resolve := references_resolve placed.admitted
  have listed : ∀ {visit : Laws.Flow.Visit}, Laws.Flow.SignalWake program thrower visit → Seated program visit ∧
      ofLaw visit ∈ (Kernel.Admission.Flow.signalsCaught program thrower).filter (!closedAt reading program thrower ·) := by
    intro visit wakes
    obtain ⟨caught, open_⟩ := wakes
    have seated' : Seated program visit := by
      obtain ⟨_, _, _, ⟨_, catching⟩⟩ := caught
      exact programCatching_seated catching
    exact ⟨seated', List.mem_filter.mpr ⟨signalsCaught_mem caught,
      Bool.not_eq_true' _ ▸ Bool.eq_false_iff.mpr fun closed => open_ (closedAt_sound ground seated seated' closed)⟩⟩
  unfold Kernel.Admission.Flow.Concurrency.signalFanOut at free
  dsimp only at free
  have clear : ∀ {visit : Laws.Flow.Visit}, Laws.Flow.SignalWake program thrower visit → _ := fun wakes => by
    have inside := (listed wakes).2
    split at free
    · rename_i empty
      rw [List.isEmpty_iff.mp empty] at inside
      cases inside
    · split at free
      · cases free
      · exact free
  have parts : ∀ {visit : Laws.Flow.Visit}, Laws.Flow.SignalWake program thrower visit → _ ∧ _ ∧ _ := fun wakes => by
    have all := clear wakes
    simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_none_iff] at all
    exact all
  have pairs : ∀ {visit other : Laws.Flow.Visit}, Laws.Flow.SignalWake program thrower visit →
      Laws.Flow.SignalWake program thrower other → visit ≠ other → _ := fun one two distinct =>
    either_of_pairwise (signalPairs_free (parts one).2.1) (listed one).2 (listed two).2 fun same => distinct (ofLaw_injective same)
  refine ⟨fun pair => ?_, fun visit other one two withdraws => ?_⟩
  · cases pair with
    | @continuation visit wakes continues =>
      have each := List.findSome?_eq_none_iff.mp (parts wakes).1 (ofLaw visit) (List.mem_filter.mpr ⟨(listed wakes).2,
        Bool.not_eq_true' _ ▸ Bool.eq_false_iff.mpr fun first => continues (preempts_sound resolve ground first)⟩)
      exact conflict_free ground each (fun checked => startedBy_covers thrown_took (continuation_covers ground checked))
        (fun checked => startedBy_covers thrown_took (pathBeside_covers resolve ground (listed wakes).1 (fun _ none => none)
          (fun id element named around => Option.some.inj named ▸ around (Option.some.inj named ▸ seated)) checked))
    | resumed one two distinct parted =>
      rcases pairs one two distinct with ⟨_, _, free⟩ | ⟨_, _, free⟩
      · exact rivals_free ground placed (listed one).1 (listed two).1 thrown_took free parted
      · exact (rivals_free ground placed (listed two).1 (listed one).1 thrown_took free (parted_symm parted)).symm
    | @itself visit holder wakes holds =>
      exact (itself_free ground placed (listed wakes).1 thrown_took
        (List.findSome?_eq_none_iff.mp (parts wakes).2.2 (ofLaw visit) (listed wakes).2)).1 holder holds
    | @together visit wakes twice =>
      exact (itself_free ground placed (listed wakes).1 thrown_took
        (List.findSome?_eq_none_iff.mp (parts wakes).2.2 (ofLaw visit) (listed wakes).2)).2 twice
  · have found := withdrawsHostBoundary_of ground withdraws
    have distinct : visit ≠ other := by
      rintro rfl
      cases visit <;> exact withdraws.elim
    rcases pairs one two distinct with ⟨quiet, _⟩ | ⟨_, quiet, _⟩
    · rw [found] at quiet; cases quiet
    · rw [found] at quiet; cases quiet

/-! ## What one write wakes -/

/-- **What follows an element's completion, `resumption` covers**, with the tokens of its own way on or by signal alone:
the former covers the latter too. -/
theorem resumption_covers {reading : Reading} {program : Program} (resolve : TargetsResolve program)
    (ground : Grounded reading program) {element : Element} (seated : element ∈ program.elements) {alone signals : Bool}
    (wider : signals = true → alone = true) (checked : (resumption reading program element signals).checked = true) :
    Covers program ((Laws.Flow.resumptionOf program element alone).account program) (resumption reading program element signals) := by
  unfold Kernel.Admission.Flow.Concurrency.resumption at checked ⊢
  have queued : ∀ {visit : Laws.Flow.Visit}, Laws.Flow.QueuedBeside program element visit →
      Seated program visit ∧ ofLaw visit ∈ Kernel.Admission.Flow.queuedBeside reading program element := by
    intro visit queued
    rw [queuedBeside_eq]
    rcases queued with beyond | ⟨loops, rfl⟩
    · exact ⟨beyond.elim (fun raised => catcher_seated raised.2 seated) fun besides =>
        beyondAlong_seated (chain := []) (tag := []) seated (.inr ⟨rfl, besides⟩), List.mem_append_left _ (beyond_of ground seated beyond)⟩
    · refine ⟨seated, List.mem_append_right _ ?_⟩
      rw [ite_eq_left (Option.isSome_iff_ne_none.mpr loops)]
      exact List.mem_cons_self
  have onward : ∀ {law : Laws.Flow.Walk} {walk : Kernel.Admission.Flow.Walk}, WalkWithin law walk → ∀ {visit : Laws.Flow.Visit},
      Laws.Flow.OnwardVisit program law element visit →
        Seated program visit ∧ ofLaw visit ∈ onwardVisits reading program walk element := by
    intro law walk within visit goes
    refine ⟨onwardAlong_seated (.blind goes), onward_sound ground.faithful ?_⟩
    cases goes with
    | next continues => exact .next continues
    | parent ascends ends quiet named into found => exact .parent (within.ascends.symm.trans ascends) ends quiet named (within.into _ into) found
    | caller ascends ends quiet top located seated calls into =>
      exact .caller (within.ascends.symm.trans ascends) ends quiet top located seated calls (within.into _ into)
  have owned : ∀ {walk : Kernel.Admission.Flow.Walk}, ∀ visit ∈
      (if (signals && ((element.envelope?).bind (·.multiInstance)).isNone) = true then []
        else onwardVisits reading program walk element) ++ Kernel.Admission.Flow.queuedBeside reading program element,
        Owned program visit := by
    intro walk visit inside
    rcases List.mem_append.mp inside with tokens | signalled
    · split at tokens
      · cases tokens
      · exact onwardVisits_own visit tokens
    · rw [queuedBeside_eq] at signalled
      rcases List.mem_append.mp signalled with beyond | loop
      · exact beyond_own seated visit beyond
      · split at loop
        · exact List.mem_singleton.mp loop ▸ .enters seated
        · cases loop
  have covers : ∀ {walk : Kernel.Admission.Flow.Walk}, WalkWithin (Laws.Flow.resumptionOf program element alone).walk walk →
      (∀ element, walk.mayWait element = true) → ∀ {tokens : List Kernel.Admission.Flow.Visit},
      tokens = (if (signals && ((element.envelope?).bind (·.multiInstance)).isNone) = true then []
        else onwardVisits reading program walk element) →
      (checkedWalk reading program walk (tokens ++ Kernel.Admission.Flow.queuedBeside reading program element)).checked = true →
      Covers program ((Laws.Flow.resumptionOf program element alone).account program)
        (checkedWalk reading program walk (tokens ++ Kernel.Admission.Flow.queuedBeside reading program element)) := by
    rintro walk within waits _ rfl checked
    refine checkedWalk_covers ground ⟨within, fun element _ _ => waits element, fun visit begins => ?_, owned⟩ checked
    rcases begins with beside | ⟨goes, onwards⟩
    · exact ⟨(queued beside).1, List.mem_append_right _ (queued beside).2⟩
    · have listed := onward within onwards
      refine ⟨listed.1, List.mem_append_left _ ?_⟩
      rw [ite_eq_right fun both => ?_]
      · exact listed.2
      · obtain ⟨signalled, single⟩ := Bool.and_eq_true_iff.mp both
        rcases goes with off | loops
        · rw [wider signalled] at off; cases off
        · exact loops (Option.isNone_iff_eq_none.mp single)
  have sound := handlesOnce_sound resolve ground (element := element)
  dsimp only at checked sound ⊢
  generalize handlesOnce reading program element = once at checked sound ⊢
  cases once with
  | false =>
    exact covers ⟨fun _ stops => .inr (awaitsStimulus_iff.mp stops), rfl, fun _ _ => rfl⟩ (fun _ => rfl) rfl checked
  | true =>
    exact covers ⟨fun _ stops => (Bool.or_eq_true_iff.mp stops).imp (fun same => ⟨sound rfl, beq_iff_eq.mp same⟩)
      awaitsStimulus_iff.mp, rfl, fun _ into => bne_iff_ne.mpr (into (sound rfl))⟩ (fun _ => rfl) rfl checked

/-- A firing the law says the loop's finish disarms, `disarmedByFinish` finds. -/
theorem disarmedByFinish_of {element : Element} {visit : Laws.Flow.Visit} (disarms : Laws.Flow.FinishDisarms element visit) :
    disarmedByFinish element (ofLaw visit) = true := by
  obtain ⟨loops, envelope, boundary, hung⟩ := disarms
  obtain ⟨has, inside, stands, rfl⟩ := hung
  simp only [ofLaw, disarmedByFinish, Bool.and_eq_true, Bool.not_eq_true', Option.isSome_iff_ne_none]
  exact ⟨⟨loops, stands⟩, by
    simpa only [has, Option.map_some, Option.getD_some] using List.any_eq_true.mpr ⟨boundary, inside, beq_self_eq_true boundary.id⟩⟩

/-- **No write of a loop's completion fires a boundary its finish disarms**, where `writeFanOut` frees the loop. -/
theorem written_undisarmed {reading : Reading} {program : Program} (faithful : Faithful reading program)
    {writer : Element} (free : writeFanOut reading program writer = none) {visit : Laws.Flow.Visit}
    (named : (Laws.Flow.Written program writer).names ≠ [] ∨ (Laws.Flow.Written program writer).all = true)
    (wakes : Laws.Flow.WriteWakes program (Laws.Flow.Written program writer) visit) : ¬ Laws.Flow.FinishDisarms writer visit := by
  intro disarms
  have found := disarmedByFinish_of disarms
  have listed := writeWakes_mem wakes
  obtain ⟨-, envelope, boundary, hung⟩ := disarms
  obtain ⟨-, -, -, rfl⟩ := hung
  unfold Kernel.Admission.Flow.Concurrency.writeFanOut at free
  simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_none_iff, contribution_run faithful] at free
  have own := (ite_eq_right (by
    simp only [Bool.and_eq_true, Bool.not_eq_true', not_and, Bool.not_eq_false, List.isEmpty_iff]
    exact fun empty => named.resolve_left fun some_ => some_ empty)).symm.trans free.1
  have free := List.findSome?_eq_none_iff.mp own _ (List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨listed, rfl⟩, rfl⟩)
  simp only [found, ite_true] at free
  cases free

/-- **What one write wakes is apart** from what follows its writer, from each other and from itself, where `writeFanOut`
frees it (BPMN 2.0.2 Tables 10.89 and 10.90, §10.4.2). -/
theorem written_apart {reading : Reading} {program : Program} (ground : Grounded reading program) (placed : Placed program)
    {writer : Element} (seated : writer ∈ program.elements) (free : writeFanOut reading program writer = none)
    {left right : Laws.Flow.Account} (pair : Laws.Flow.WritePair program writer left right) : Freed program left right := by
  have resolve := references_resolve placed.admitted
  unfold Kernel.Admission.Flow.Concurrency.writeFanOut at free
  simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_none_iff, contribution_run ground.faithful] at free
  obtain ⟨own, fired, rivals⟩ := free
  have resumes : ∀ {written : NameSet} {visit : Laws.Flow.Visit}, Laws.Flow.WriteWakes program written visit →
      ¬ Laws.Flow.ClosedRelease program writer visit → Seated program visit ∧
        ofLaw visit ∈ (Kernel.Admission.Flow.writeWakes program written).filter fun visit => match visit with
          | .released held => !(closedAt reading program writer visit || holdsWriter reading program writer held)
          | _ => true := by
    intro written visit wakes open_
    have seated' := writeWakes_seated wakes
    have listed := writeWakes_mem wakes
    refine ⟨seated', List.mem_filter.mpr ⟨listed, ?_⟩⟩
    cases visit with
    | released held =>
      exact Bool.not_eq_true' _ ▸ Bool.eq_false_iff.mpr fun closed => open_ (closedRelease_sound ground seated seated' closed)
    | enters _ => rfl
    | completes _ => rfl
    | fires _ => rfl
    | passes _ => rfl
  have path : ∀ {visit : Laws.Flow.Visit}, Seated program visit →
      (Kernel.Admission.Flow.Concurrency.pathBeside reading program (ofLaw visit) (some writer)).checked = true →
      Covers program (Laws.Flow.wakePath program writer visit)
        (Kernel.Admission.Flow.Concurrency.pathBeside reading program (ofLaw visit) (some writer)) := fun seated' =>
    pathBeside_covers resolve ground seated' (fun _ none => none)
      (fun id element named around => Option.some.inj named ▸ around (Option.some.inj named ▸ seated))
  have writes := fun {visit : Laws.Flow.Visit}
      (named : (Laws.Flow.Written program writer).names ≠ [] ∨ (Laws.Flow.Written program writer).all = true)
      (wakes : Laws.Flow.WriteWakes program (Laws.Flow.Written program writer) visit)
      (open_ : ¬ Laws.Flow.ClosedRelease program writer visit) =>
    List.findSome?_eq_none_iff.mp ((ite_eq_right (by
        simp only [Bool.and_eq_true, Bool.not_eq_true', not_and, Bool.not_eq_false, List.isEmpty_iff]
        exact fun empty => named.resolve_left fun some_ => some_ empty)).symm.trans own)
      _ (List.mem_map.mpr ⟨_, (resumes wakes open_).2, rfl⟩)
  have undisarmed : ∀ {disarmed : Bool} {rest : Option String},
      (if disarmed = true then some "flow.concurrentInterference" else rest) = none → rest = none := by
    intro disarmed rest none
    cases disarmed with
    | true => cases none
    | false => exact none
  cases pair with
  | @continuation visit named wakes open_ continues =>
    have free := undisarmed (writes named wakes open_)
    split at free
    · rename_i first
      exact absurd (preempts_sound resolve ground first) continues
    · exact conflict_free ground (Option.or_eq_none_iff.mp free).1
        (resumption_covers resolve ground seated fun off => nomatch off) (path (resumes wakes open_).1)
  | @signals visit named wakes open_ _ =>
    have free := undisarmed (writes named wakes open_)
    split at free
    · exact conflict_free ground free (resumption_covers resolve ground seated id) (path (resumes wakes open_).1)
    · exact conflict_free ground (Option.or_eq_none_iff.mp free).1
        (resumption_covers resolve ground seated fun off => nomatch off) (path (resumes wakes open_).1)
  | @inside visit header payload subscription named wakes open_ continues has starts =>
    have free := undisarmed (writes named wakes open_)
    have same : writer.header = header := ground.headed writer seated header payload has
    split at free
    · rename_i first
      exact absurd (preempts_sound resolve ground first) continues
    · have free := (Option.or_eq_none_iff.mp free).2
      simp only [begunInside_eq, has, Option.bind_some, starts, Option.isSome_some, ite_true, Option.map_some, Option.getD_some,
        ← same] at free
      exact same ▸ conflict_free ground free (heldWalk_covers ground (body_follows ground seated) (body_surely resolve ground seated) False.elim)
        (path (resumes wakes open_).1)
  | @fired envelope boundary visit has inside writes wakes open_ =>
    have free := List.findSome?_eq_none_iff.mp fired boundary (by simpa only [has, Option.map_some, Option.getD_some] using inside)
    rw [ground.faithful.boundaryWrites, ite_eq_right (by simpa only [List.isEmpty_iff] using writes)] at free
    have free := List.findSome?_eq_none_iff.mp free _ (List.mem_map.mpr ⟨_, (resumes wakes open_).2, rfl⟩)
    refine conflict_free ground free (checkedWalk_covers ground ⟨⟨fun _ stops => awaitsStimulus_iff.mp stops, rfl,
      fun _ _ => rfl⟩, fun _ _ _ => rfl, ?_, fun visit inside => ?_⟩) (path (resumes wakes open_).1)
    · rintro _ ⟨flow, target, out, ⟨targets, rfl⟩⟩
      exact ⟨targets_seated targets, List.mem_map.mpr ⟨target, targets_mem out targets, rfl⟩⟩
    · obtain ⟨target, listed, rfl⟩ := List.mem_map.mp inside
      exact .enters (flowTargets_own target listed)
  | @itself visit holder owns holds =>
    have seated' := owns_seated seated owns
    have listed := owns_mem owns
    exact (itself_free ground placed seated' (held := []) (fun _ inside => nomatch inside)
      (Option.or_eq_none_iff.mp (List.findSome?_eq_none_iff.mp rivals _ listed)).1).1 holder holds
  | @together visit owns twice =>
    have seated' := owns_seated seated owns
    have listed := owns_mem owns
    exact (itself_free ground placed seated' (held := []) (fun _ inside => nomatch inside)
      (Option.or_eq_none_iff.mp (List.findSome?_eq_none_iff.mp rivals _ listed)).1).2 twice
  | @rivals visit other join owns wakes together open_ parted =>
    have seated' := owns_seated seated owns
    have listed := owns_mem owns
    have seated'' := let ⟨_, wakes⟩ := wakes; writeWakes_seated wakes
    have listed' := wakeable_mem wakes
    have free := List.findSome?_eq_none_iff.mp (Option.or_eq_none_iff.mp (List.findSome?_eq_none_iff.mp rivals _ listed)).2
      (ofLaw other) (List.mem_filter.mpr ⟨listed', ?_⟩)
    · have apart := rivals_free ground placed seated' seated'' (held := []) (taken := fun _ => False) (fun _ inside => nomatch inside) free parted
      rwa [startedBy_nothing, startedBy_nothing] at apart
    · simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq]
      refine ⟨⟨fun same => together.1 (ofLaw_injective (owned_unique ground.canonical ⟨visit, rfl, seated'⟩ seated'' same)),
        Bool.eq_false_iff.mpr fun contest => together.2 (contested_sound resolve ground seated' seated'' contest)⟩,
        Bool.eq_false_iff.mpr fun apart => open_ (pendingApart_sound resolve ground seated' seated'' apart)⟩

/-! ## What one arming finds true -/

theorem calledLevel_opens {program : Program} {element : Element} {level : List Element}
    (called : Laws.Flow.CalledLevel program element level) : Laws.Flow.OpensLevel program element level := by
  obtain ⟨work, call, process, ⟨bound, rfl⟩⟩ := called
  obtain ⟨⟨header, payload⟩, has, call⟩ := Option.bind_eq_some_iff.mp call
  exact .inr ⟨header, payload, work, process, has, call, bound, rfl⟩

/-- What the law says an entry begins beside its arming, `armedOn` lists, and nothing else. -/
theorem opening_iff {program : Program} {element child : Element} : Laws.Flow.Opening program element child ↔ child ∈ (armedOn program element).2 := by
  unfold Kernel.Admission.Flow.Concurrency.armedOn
  constructor
  · intro opens
    cases opens with
    | child has entered => simpa only [has] using enteredChildren_iff.mpr entered
    | called opens inside starts plain =>
      rcases opensLevel_cases opens with ⟨header, payload, has, rfl⟩ | ⟨none, called⟩
      · simp only [has]
        exact enteredChildren_iff.mpr ⟨inside, .inl (Option.isSome_iff_exists.mpr ⟨_, starts⟩)⟩
      · have unrooted : ¬ Laws.Flow.RootStart program element := by
          rintro ⟨begins, _⟩
          obtain ⟨_, call, _⟩ := called
          rw [(Laws.Step.start?_alone begins).1] at call
          cases call
        simp only [none, ite_eq_right (fun root => unrooted (rootStart_iff.mp root))]
        exact calledStarts_iff.mpr ⟨_, called, inside, _, _, starts, plain⟩
    | root root =>
      rw [(Laws.Step.start?_alone root.1).2.1]
      simp only [ite_eq_left (rootStart_iff.mpr root), List.mem_singleton]
  · intro inside
    split at inside
    · rename_i header payload has
      exact .child has (enteredChildren_iff.mp inside)
    · split at inside
      · rename_i root
        cases List.mem_singleton.mp inside
        exact .root (rootStart_iff.mp root)
      · obtain ⟨level, called, held, ⟨_, _, starts, plain⟩⟩ := calledStarts_iff.mp inside
        exact .called (calledLevel_opens called) held starts plain

theorem opening_seated {program : Program} {element child : Element} (seated : element ∈ program.elements)
    (opens : Laws.Flow.Opening program element child) : child ∈ program.elements := by
  cases opens with
  | child _ entered => exact mem_children entered.1
  | called opens inside _ _ =>
    rcases opens with ⟨_, _, _, rfl⟩ | ⟨_, _, _, ⟨_, _, _, ⟨_, rfl⟩⟩⟩
    · exact mem_children inside
    · exact mem_processChildren inside
  | root _ => exact seated

/-- **A root start whose job defers its arming arms nothing**, where `armingFanOut` frees it. -/
theorem deferred_unarmed {reading : Reading} {program : Program} {start : Element} (seated : start ∈ program.elements)
    (free : armingFanOut reading program start = none) (defers : Laws.Flow.DefersArming program start) (visit : Laws.Flow.Visit) :
    ¬ Laws.Flow.Armed program start visit := fun armed => by
  have listed := (armed_mem seated armed).2
  unfold Kernel.Admission.Flow.Concurrency.armingFanOut at free
  dsimp only at free
  rw [ite_eq_left (by
    rw [show (program.standingStart? start.header.id).isSome = true from defers, Bool.true_and, Bool.not_eq_true']
    exact List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem listed))] at free
  cases free

private theorem armedRivals_free {reading : Reading} {program : Program} :
    ∀ {fired : List Kernel.Admission.Flow.Visit}, Kernel.Admission.Flow.Concurrency.armingFanOut.rivals reading program fired = none →
      fired.Pairwise fun visit other => contested reading program visit other = false →
        pairConflict reading program visit other [] = none
  | [], _ => .nil
  | visit :: rest, free => by
    unfold Kernel.Admission.Flow.Concurrency.armingFanOut.rivals at free
    simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_none_iff] at free
    exact .cons (fun other inside quiet => List.findSome?_eq_none_iff.mp free.1 other (List.mem_filter.mpr ⟨inside, by rw [quiet]; rfl⟩))
      (armedRivals_free free.2)

/-- **What one arming finds true is apart** from what the entry that armed it begins and from each other, where
`armingFanOut` frees it (BPMN 2.0.2 §13.4.4). -/
theorem armed_apart {reading : Reading} {program : Program} (ground : Grounded reading program) (placed : Placed program)
    {element : Element} (seated : element ∈ program.elements) (free : armingFanOut reading program element = none)
    {left right : Laws.Flow.Account} (pair : Laws.Flow.ArmPair program element left right) : Freed program left right := by
  have resolve := references_resolve placed.admitted
  unfold Kernel.Admission.Flow.Concurrency.armingFanOut at free
  dsimp only at free
  split at free
  · cases free
  simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_none_iff] at free
  obtain ⟨entry, rivals⟩ := free
  cases pair with
  | @entry visit armed keeps =>
    obtain ⟨seated', listed⟩ := armed_mem seated armed
    have begins : (armedOn program element).2 = [] ↔ ∀ child, ¬ Laws.Flow.Opening program element child :=
      ⟨fun empty child opens => (by rw [opening_iff, empty] at opens; cases opens), fun none_ =>
        List.eq_nil_iff_forall_not_mem.mpr fun child inside => none_ child (opening_iff.mpr inside)⟩
    have opened : ∀ {child : Element}, Laws.Flow.Opening program element child → child ∈ program.elements ∧
        Kernel.Admission.Flow.Visit.enters child ∈ (armedOn program element).2.map Kernel.Admission.Flow.Visit.enters :=
      fun opens => ⟨opening_seated seated opens, List.mem_map.mpr ⟨_, opening_iff.mp opens, rfl⟩⟩
    have owned : ∀ visit ∈ (armedOn program element).2.map Kernel.Admission.Flow.Visit.enters, Owned program visit := by
      intro visit inside
      obtain ⟨child, held, rfl⟩ := List.mem_map.mp inside
      exact .enters (opening_seated seated (opening_iff.mpr held))
    have each := List.findSome?_eq_none_iff.mp entry (ofLaw visit) (List.mem_filter.mpr ⟨listed, ?_⟩)
    · cases visit with
      | fires boundary =>
        refine conflict_free ground each (pathOf_covers resolve ground seated'
          fun id found named around => Option.some.inj named ▸ around (Option.some.inj named ▸ seated)) ?_
        have shares : ∀ id ∈ sharedBy program (some element) (some element), Laws.Flow.Encloses program element.header.id id := by
          intro id inside
          obtain ⟨found, named, encloses⟩ := (sharedBy_encloses ground.canonical ground.ended inside).1
          exact Option.some.inj named ▸ encloses (Option.some.inj named ▸ seated)
        refine heldWalk_covers ground ⟨stoppingAt_within (mayWait := fun _ => true) (fun _ none => none) shares,
          fun _ _ _ => rfl, fun visit starts => ?_, fun visit inside => ?_⟩
          (holding_surely resolve ground shares fun _ _ named lasts => by cases named; exact lasts seated) False.elim
        · rcases starts with ⟨child, opens, rfl⟩ | ⟨ends, rfl⟩
          · exact ⟨(opened opens).1, List.mem_append_left _ (opened opens).2⟩
          · refine ⟨seated, List.mem_append_right _ ?_⟩
            rw [ite_eq_left (Bool.or_eq_true_iff.mpr (ends.imp (runsThrough_of ground.faithful) fun ⟨runs, quiet⟩ => ?_))]
            · exact List.mem_cons_self
            · rw [begins.mpr quiet, List.isEmpty_nil, Bool.true_and, Bool.not_eq_true']
              exact Bool.eq_false_iff.mpr fun waits => runs (awaitsStimulus_iff.mp waits)
        · rcases List.mem_append.mp inside with begun | ends
          · exact owned visit begun
          · split at ends
            · exact List.mem_singleton.mp ends ▸ .completes seated
            · cases ends
      | enters start =>
        refine conflict_free ground each (pathOf_covers resolve ground seated' fun id found named around => ?_) ?_
        · cases listing : (armedOn program element).2 with
          | nil =>
            rw [listing] at named
            cases named
            exact .inr ⟨begins.mp listing, around seated⟩
          | cons child rest =>
            rw [listing] at named
            have opens : Laws.Flow.Opening program element child := opening_iff.mpr (listing ▸ List.mem_cons_self)
            cases named
            exact .inl ⟨child, opens, around (opened opens).1⟩
        · refine heldWalk_covers ground ⟨(body_within ground seated).1, fun _ _ _ => rfl, ?_, owned⟩
            (body_surely resolve ground seated) False.elim
          rintro _ ⟨child, opens, rfl⟩
          exact opened opens
      | completes _ => cases armed
      | passes _ => cases armed
      | released _ => cases armed
    · refine Bool.not_eq_true' _ ▸ Bool.eq_false_iff.mpr fun cleared => keeps ?_
      obtain ⟨withdrawal, listed, all⟩ := List.any_eq_true.mp cleared
      refine ⟨regionOf withdrawal, firstWithdrawals_sound ground listed, fun child opens => ?_, fun quiet => ?_⟩
      · rw [ite_eq_right (fun empty => begins.mp (List.isEmpty_iff.mp empty) child opens)] at all
        exact (firstRemoves_sound ground listed (List.all_eq_true.mp all _ (List.mem_map.mpr ⟨child, opening_iff.mp opens, rfl⟩))).2
      · rw [ite_eq_left (List.isEmpty_iff.mpr (begins.mpr quiet))] at all
        exact (firstRemoves_sound ground listed (List.all_eq_true.mp all _ List.mem_cons_self)).2
  | @rivals visit other join armed armed' distinct open_ parted =>
    obtain ⟨seated', listed⟩ := armed_mem seated armed
    obtain ⟨seated'', listed'⟩ := armed_mem seated armed'
    rcases either_of_pairwise (armedRivals_free rivals) listed listed' fun same => distinct (ofLaw_injective same) with free | free
    · have apart := rivals_free ground placed seated' seated'' (held := []) (taken := fun _ => False) (fun _ inside => nomatch inside)
        (free (Bool.eq_false_iff.mpr fun contest => open_ (contested_sound resolve ground seated' seated'' contest))) parted
      rwa [startedBy_nothing, startedBy_nothing] at apart
    · have apart := rivals_free ground placed seated'' seated' (held := []) (taken := fun _ => False) (fun _ inside => nomatch inside)
        (free (Bool.eq_false_iff.mpr fun contest => open_ (contested_symm (contested_sound resolve ground seated'' seated' contest))))
        (parted_symm parted)
      rw [startedBy_nothing, startedBy_nothing] at apart
      exact apart.symm

end Kernel.Laws.Admission.Flow
