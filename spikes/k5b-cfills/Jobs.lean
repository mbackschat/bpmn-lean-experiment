import Kernel.Run
import Kernel.Laws.AdmissionRegistry
import Kernel.Laws.Step.Nested
import Kernel.Proofs.Step

/-! # Spike (K5b c-fills, fill (b)): `SubscriptionsOps.jobRelease`, `jobBegin` and `jobHandler` for `Nests`

Each field queues a begin in an open job item's scope occurrence, after closing the item (and, but for `jobRelease`,
queueing its anchor's completion, which `Nests` does not read). The begin is placed by the item's anchor, the
reservation the item waits for (`Owned.itemOccurrences`: of the item's element, in its scope occurrence):

* `jobRelease` begins the anchor itself, by its own continuation, so the anchor's placement is the begin's: proved here
  from `WellFormed` and `Nests` alone (`jobRelease_nests`);
* `jobBegin` (`.flow`) and `jobHandler` (`.compensation home`) begin the element by another continuation. Placement reads
  a continuation only through `body?` (`PlacedIn.rework`), so they follow once the anchor has no instance continuation
  (`jobBegin_nests`, `jobHandler_nests`, premise `unbodied`). `WellFormed.sited` does not give it: `JobPhase.Stands`
  fixes `intoBody` only for `.staged` and `.counted` (`Kernel/State/Wait.lean`), so `.before` and `.handler` leave it
  free, though their openers (`State.openSubscription` through `Feature.Flow.openJob`, `State.openHandlerJob`) both
  reserve with `.flow`. The premise is applied on R-07's real run, where the handler job's anchor carries `.flow`. -/

namespace K5bCFills.Jobs

open Kernel Kernel.Laws.State

/-- Closing an item and queueing a completion leave what `Nests` reads but the queues, which a completion does not
place; the begin is placed where the anchor's placement says. -/
theorem closeComplete_begin_nests {program : Program} {s : State} (nests : Nests program s) (id : ItemKey)
    (occurrence : OccurrenceId) (request : BeginRequest)
    (placed : BeginPlaced program s request) :
    Nests program (((s.closeItem id).signal (.complete occurrence (.flows []) (.values []) .outward)).signal
      (.begin request)) := by
  have closed : Nests program (s.closeItem id) := by
    rw [closeItem_eq]; exact nests.same rfl rfl rfl rfl
  have completed := signal_nests closed (signal := .complete occurrence (.flows []) (.values []) .outward)
    (fun _ same => by cases same) (fun _ _ _ _ _ _ same => by cases same)
  refine signal_nests completed (fun r same => ?_) (fun _ _ _ _ _ _ same => by cases same)
  cases same
  refine ⟨fun holder held named => placed.1 holder ?_ named, fun reserved member named => placed.2 reserved ?_ named⟩
  · exact held
  · exact member

theorem closeBegin_nests {program : Program} {s : State} (nests : Nests program s) (id : ItemKey) (request : BeginRequest)
    (placed : BeginPlaced program s request) : Nests program ((s.closeItem id).signal (.begin request)) := by
  have closed : Nests program (s.closeItem id) := by
    rw [closeItem_eq]; exact nests.same rfl rfl rfl rfl
  refine signal_nests closed (fun r same => ?_) (fun _ _ _ _ _ _ same => by cases same)
  cases same
  refine ⟨fun holder held named => placed.1 holder ?_ named, fun reserved member named => placed.2 reserved ?_ named⟩
  · exact held
  · exact member

/-- The anchor of an open item: of its element, in its scope occurrence, unique by its key. -/
theorem anchor_of {program : Program} {s : State} (formed : WellFormed program s) {item : OpenItem}
    (member : item ∈ itemList s.openItems) {held : Occurrence} (present : held ∈ s.occurrences)
    (named : held.id = item.id.occurrence) : held.element = item.element ∧ held.scope = item.scope := by
  obtain ⟨o, inside, id, element, scope⟩ := formed.owned.itemOccurrences item member
  have same := formed.distinct.occurrencesKeyed.eq_of_id present inside (named.trans id.symm)
  subst same
  exact ⟨element, scope⟩

/-- **`jobRelease`**: the staged reservation begins where it stands, by its own continuation. -/
theorem jobRelease_nests {program : Program} {s : State} (formed : WellFormed program s) (nests : Nests program s)
    {item : OpenItem} {held : Occurrence} (member : item ∈ itemList s.openItems) (present : held ∈ s.occurrences)
    (named : held.id = item.id.occurrence) :
    Nests program ((s.closeItem item.id).signal (.begin
      { element := item.element, scope := item.scope, continuation := held.continuation, reserved := some held.id })) := by
  obtain ⟨element, scope⟩ := anchor_of formed member present named
  refine closeBegin_nests nests item.id _ ⟨?_, fun reserved inside same => ?_⟩
  · rw [← element, ← scope]; exact nests.2.occurrences held present
  · have one := formed.distinct.occurrencesKeyed.eq_of_id inside present (Option.some.inj same).symm
    rw [one, element]

/-- The anchor's placement read by another continuation with no body either. -/
theorem anchor_placed {program : Program} {s : State} (formed : WellFormed program s) (nests : Nests program s)
    {item : OpenItem} (member : item ∈ itemList s.openItems) (work : Continuation) (workUnbodied : work.body? = none)
    (unbodied : ∀ o ∈ s.occurrences, o.id = item.id.occurrence → o.continuation.body? = none) :
    PlacedAt program s work item.scope item.element := by
  obtain ⟨o, inside, id, element, scope⟩ := formed.owned.itemOccurrences item member
  rw [← element, ← scope]
  exact fun holder held same => (nests.2.occurrences o inside holder held same).rework
    (by rw [workUnbodied, unbodied o inside id])

/-- **`jobBegin`**, given that the anchor has no instance continuation. -/
theorem jobBegin_nests {program : Program} {s : State} (formed : WellFormed program s) (nests : Nests program s)
    {item : OpenItem} (member : item ∈ itemList s.openItems) (incoming : Option FlowId)
    (unbodied : ∀ o ∈ s.occurrences, o.id = item.id.occurrence → o.continuation.body? = none) :
    Nests program (((s.closeItem item.id).signal (.complete item.id.occurrence (.flows []) (.values []) .outward)).signal
      (.begin { element := item.element, scope := item.scope, incoming })) :=
  closeComplete_begin_nests nests _ _ _ ⟨anchor_placed formed nests member .flow rfl unbodied, fun _ _ none_ => by cases none_⟩

/-- **`jobHandler`**, given the same. -/
theorem jobHandler_nests {program : Program} {s : State} (formed : WellFormed program s) (nests : Nests program s)
    {item : OpenItem} (member : item ∈ itemList s.openItems) (home : ScopeOccurrenceId)
    (unbodied : ∀ o ∈ s.occurrences, o.id = item.id.occurrence → o.continuation.body? = none) :
    Nests program (((s.closeItem item.id).signal (.complete item.id.occurrence (.flows []) (.values []) .outward)).signal
      (.begin { element := item.element, scope := item.scope, continuation := .compensation home })) :=
  closeComplete_begin_nests nests _ _ _
    ⟨anchor_placed formed nests member (.compensation home) rfl unbodied, fun _ _ none_ => by cases none_⟩

#print axioms jobRelease_nests
#print axioms jobBegin_nests
#print axioms jobHandler_nests

end K5bCFills.Jobs

namespace K5bCFills.Jobs.Check

open Kernel Kernel.Laws.State

def rootProcB (program : Program) (id : ElementId) : Bool :=
  match placeHeader? program id with
  | some header => (program.processOf header).isNone
  | none => true

def calledB (program : Program) (holder : ScopeOccurrence) (id : ElementId) : Bool :=
  holder.calledInstance.isSome &&
  match holder.element with
  | none => false
  | some call => match program.element? call with
    | none => false
    | some callElement => match callElement.activity? with
      | none => false
      | some (_, payload) => match payload.work.call? with
        | none => false
        | some work => match placeHeader? program id with
          | none => false
          | some host => host.parent.isNone && match program.processOf host with
            | none => false
            | some process => match program.calledProcessFor program.options.calledElementResolution
                (program.caller callElement.header) work with
              | [bound] => decide (bound.definition = process.definition)
              | _ => false

theorem called_of {program : Program} {holder : ScopeOccurrence} {work : Continuation} {id : ElementId}
    (b : calledB program holder id = true) : LiesIn program holder work id := by
  unfold calledB at b
  simp only [Bool.and_eq_true] at b
  obtain ⟨isCalled, b⟩ := b
  split at b
  · cases b
  rename_i call held
  split at b
  · cases b
  rename_i callElement found
  split at b
  · cases b
  rename_i header payload activity
  split at b
  · cases b
  rename_i works works'
  split at b
  · cases b
  rename_i host placed
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at b
  obtain ⟨level, b⟩ := b
  split at b
  · cases b
  rename_i process processOf
  split at b
  · rename_i bound only
    exact .called isCalled held found activity works' placed level processOf only (of_decide_eq_true b)
  · cases b

def liesB (program : Program) (holder : ScopeOccurrence) (work : Continuation) (id : ElementId) : Bool :=
  (holder.element.isNone && (ilParent program id).isNone && rootProcB program id) ||
  (holder.element.isNone && (program.children none).any (·.header.id == id)) ||
  (match holder.element with | some x => ilParent program id == some x | none => false) ||
  (holder.element == some id && selfReason program work id) ||
  calledB program holder id

theorem lies_of {program : Program} {holder : ScopeOccurrence} {work : Continuation} {id : ElementId}
    (b : liesB program holder work id = true) : LiesIn program holder work id := by
  unfold liesB at b
  rcases Bool.or_eq_true_iff.mp b with b | called
  · simp only [Bool.or_eq_true, Bool.and_eq_true, Option.isNone_iff_eq_none, List.any_eq_true, beq_iff_eq] at b
    rcases b with ((⟨⟨none_, parent⟩, process⟩ | ⟨none_, el, member, named⟩) | inside) | ⟨self, reasoned⟩
    · refine .root none_ parent fun header found => ?_
      unfold rootProcB at process
      rw [found] at process
      exact Option.isNone_iff_eq_none.mp process
    · exact .top none_ ⟨el, member, named⟩
    · split at inside
      · rename_i x held; exact .inside held (by simpa using inside)
      · cases inside
    · exact .self self reasoned
  · exact called_of called

theorem lies_complete {program : Program} {holder : ScopeOccurrence} {work : Continuation} {id : ElementId}
    (lies : LiesIn program holder work id) : liesB program holder work id = true := by
  unfold liesB
  cases lies with
  | root none_ parent process =>
    have proc : rootProcB program id = true := by
      unfold rootProcB
      split
      · rename_i header found; simp [process header found]
      · rfl
    simp [none_, parent, proc]
  | top none_ found =>
    obtain ⟨el, member, named⟩ := found
    simp only [none_, Option.isNone_none, Bool.true_and, Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
    exact .inl (.inl (.inl (.inr ⟨el, member, named⟩)))
  | inside held parent => simp [held, parent]
  | self held reasoned => simp [held, reasoned]
  | called isCalled held found activity works placed level processOf only same =>
    have c : calledB program holder id = true := by
      simp [calledB, isCalled, held, found, activity, works, placed, level, processOf, only, same]
    simp [c]

def placedB (program : Program) (holder : ScopeOccurrence) (work : Continuation) (id : ElementId) : Bool :=
  liesB program holder work id || match ilParent program id with
    | some sub => liesB program holder work sub
    | none => false

theorem placed_of {program : Program} {holder : ScopeOccurrence} {work : Continuation} {id : ElementId}
    (b : placedB program holder work id = true) : PlacedIn program holder work id := by
  unfold placedB at b
  rcases Bool.or_eq_true_iff.mp b with lies | below
  · exact .lies (lies_of lies)
  · split at below
    · rename_i sub up; exact .below up (lies_of below)
    · cases below

theorem placed_complete {program : Program} {holder : ScopeOccurrence} {work : Continuation} {id : ElementId}
    (placed : PlacedIn program holder work id) : placedB program holder work id = true := by
  unfold placedB
  cases placed with
  | lies lies => simp [lies_complete lies]
  | below up lies => simp [up, lies_complete lies]

def placedAtB (program : Program) (s : State) (work : Continuation) (scope : ScopeOccurrenceId) (id : ElementId) : Bool :=
  s.scopes.all fun holder => holder.id != scope || placedB program holder work id

theorem placedAt_of {program : Program} {s : State} {work : Continuation} {scope : ScopeOccurrenceId} {id : ElementId}
    (b : placedAtB program s work scope id = true) : PlacedAt program s work scope id := fun holder held named => by
  have one := List.all_eq_true.mp b holder held
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at one
  exact placed_of (one.resolve_left (fun ne => ne named))

def beginB (program : Program) (s : State) (request : BeginRequest) : Bool :=
  placedAtB program s request.continuation request.scope request.element &&
    s.occurrences.all fun o => request.reserved != some o.id || o.element == request.element

theorem begin_of {program : Program} {s : State} {request : BeginRequest} (b : beginB program s request = true) :
    BeginPlaced program s request := by
  unfold beginB at b
  simp only [Bool.and_eq_true] at b
  refine ⟨placedAt_of b.1, fun o member named => ?_⟩
  have one := List.all_eq_true.mp b.2 o member
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at one
  exact one.resolve_left (fun ne => ne named)

/-- The nesting placed under some continuation: `.flow`, a handler's and an instance's cover every value `selfReason`
reads (`body?`). -/
def enteredB (program : Program) (holder : ScopeOccurrence) (id : ElementId) : Bool :=
  placedB program holder .flow id || placedB program holder (.multiInstance default) id

def nestsB (program : Program) (s : State) : Bool :=
  (s.scopes.all fun child => s.scopes.all fun holder => child.parent != some holder.id ||
    match child.element with
    | some id => (program.element? id).isSome && enteredB program holder id
    | none => false) &&
  (s.scopes.all fun holder => holder.id != State.root || holder.element.isNone) &&
  (s.occurrences.all fun o => placedAtB program s o.continuation o.scope o.element) &&
  ((allQueuedTokens s).all fun token => match token with
    | .flow flow scope _ => match program.target? flow with
      | some target => placedAtB program s .flow scope target
      | none => true
    | .begin request => beginB program s request
    | _ => true) &&
  ((allSignals s).all fun signal => match signal with
    | .begin request => beginB program s request
    | .occur element scope _ _ _ _ => placedAtB program s .flow scope element
    | _ => true)

theorem nests_of {program : Program} {s : State} (b : nestsB program s = true) : Nests program s := by
  unfold nestsB at b
  simp only [Bool.and_eq_true] at b
  obtain ⟨⟨⟨⟨key, root⟩, occurrences⟩, tokens⟩, signals⟩ := b
  refine ⟨fun child inside holder held linked => ?_, ⟨fun holder held named => ?_, fun o member => ?_,
    fun flow scope source member target found => ?_, fun request queued => ?_,
    fun element scope leave writes rule offers member => ?_⟩⟩
  · have one := List.all_eq_true.mp (List.all_eq_true.mp key child inside) holder held
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at one
    have rest := one.resolve_left (fun ne => ne linked)
    split at rest
    · rename_i id named
      simp only [Bool.and_eq_true] at rest
      unfold enteredB at rest
      rcases Bool.or_eq_true_iff.mp rest.2 with flowed | inst
      · exact .intro named rest.1 (placed_of flowed)
      · exact .intro named rest.1 (placed_of inst)
    · cases rest
  · have one := List.all_eq_true.mp root holder held
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Option.isNone_iff_eq_none] at one
    exact one.resolve_left (fun ne => ne named)
  · exact placedAt_of (List.all_eq_true.mp occurrences o member)
  · have one := List.all_eq_true.mp tokens _ member
    simp only [found] at one
    exact placedAt_of one
  · rcases queued with signalled | token
    · exact begin_of (List.all_eq_true.mp signals _ signalled)
    · exact begin_of (List.all_eq_true.mp tokens _ token)
  · exact placedAt_of (List.all_eq_true.mp signals _ member)

/-- The occurrence clause decided: which standing occurrence is unplaced, the counterexample a `false` names. -/
def unplaced (program : Program) (s : State) : List Occurrence :=
  s.occurrences.filter fun o => !placedAtB program s o.continuation o.scope o.element

end K5bCFills.Jobs.Check

namespace K5bCFills.Jobs

open Kernel Kernel.Step Kernel.Laws.State

theorem toOption_ok {ε α : Type} {x : Except ε α} {a : α} (h : x.toOption = some a) : x = .ok a := by
  cases x with
  | ok v => simp [Except.toOption] at h; rw [h]
  | error e => simp [Except.toOption] at h

def r07Stimuli : String :=
  "{\"stimuli\":[{\"kind\":\"start\",\"instanceId\":\"I\",\"commandId\":\"c0\",\"variables\":[]}," ++
  "{\"kind\":\"command\",\"commandId\":\"c1\",\"occurrence\":{\"processInstanceId\":\"I\",\"elementId\":\"T\",\"activation\":1},\"action\":{\"kind\":\"completeUserTask\",\"values\":[]}}]}"

def readTwo (text : String) : Except String (Program × Input × Input) := do
  let p ← Codec.programFromJson (← Codec.parseStrict text)
  let [(_, i, _), (_, j, _)] ← Run.stimuliFromJson (← Codec.parseStrict r07Stimuli) | .error "input"
  pure (p, i, j)

def rTwo := (readTwo (include_str "../k5b-reasonc/fixtures/r07.program.json")).toOption.get (by native_decide)
def pr : Program := rTwo.1
def r1 : State := (Step.step Registry.hooks pr none rTwo.2.1).toOption.get (by native_decide)
def r2 : State := (Step.step Registry.hooks pr (some r1) rTwo.2.2).toOption.get (by native_decide)
theorem ran1 : Step.step Registry.hooks pr none rTwo.2.1 = .ok r1 := toOption_ok (Option.some_get _).symm
theorem ran2 : Step.step Registry.hooks pr (some r1) rTwo.2.2 = .ok r2 := toOption_ok (Option.some_get _).symm
theorem r07_admitted : AdmissionRegistry.admit pr = none := by native_decide

theorem r2_formed : WellFormed pr r2 :=
  (Kernel.Proofs.Step.registered_stepKeeps pr rTwo.2.2 r1 r2
    (Kernel.Proofs.Step.registered_startIs pr rTwo.2.1 r1 ran1) ran2).formed
theorem r2_nests : Nests pr r2 := Check.nests_of (by native_decide)

/-- The handler job standing at `r2`: `K`'s, at the job site. -/
def hJob : OpenItem :=
  ((itemList r2.openItems).find? fun item => item.element == ⟨"K"⟩ && (match item.site with | .job => true | _ => false)).get (by native_decide)
theorem hJob_mem : hJob ∈ itemList r2.openItems := List.mem_of_find?_eq_some (Option.some_get _).symm

/-- `unbodied` holds there: the anchor continues by `.flow`. -/
theorem hJob_unbodied : ∀ o ∈ r2.occurrences, o.id = hJob.id.occurrence → o.continuation.body? = none := by
  have all : (r2.occurrences.all fun o => o.id != hJob.id.occurrence || o.continuation.body?.isNone) = true := by
    native_decide
  intro o member same
  have one := List.all_eq_true.mp all o member
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Option.isNone_iff_eq_none] at one
  exact one.resolve_left (fun ne => ne same)

/-- **The C9 application**: the job's run keeps `Nests` at R-07's reached state, through `jobHandler_nests`. -/
theorem r2_jobHandler (home : ScopeOccurrenceId) :
    Nests pr (((r2.closeItem hJob.id).signal (.complete hJob.id.occurrence (.flows []) (.values []) .outward)).signal
      (.begin { element := hJob.element, scope := hJob.scope, continuation := .compensation home })) :=
  jobHandler_nests r2_formed r2_nests hJob_mem home hJob_unbodied

/-! ### Negative control: without `unbodied` the rework fails

On `mibw` (`spikes/k5b-notself`), an instance of the looping `X` lies in `X`'s instance scope occurrence by its body
continuation; read by `.flow`, the same work lies nowhere there. -/

def read (text : String) : Except String (Program × Input) := do
  let p ← Codec.programFromJson (← Codec.parseStrict text)
  let [(_, i, _)] ← Run.stimuliFromJson (← Codec.parseStrict
      "{\"stimuli\":[{\"kind\":\"start\",\"instanceId\":\"I\",\"commandId\":\"s0\",\"variables\":[{\"name\":\"items\",\"value\":{\"kind\":\"stringList\",\"value\":[\"a\",\"b\"]}}]}]}") | .error "input"
  pure (p, i)

def mPair : Program × Input := (read (include_str "../k5b-notself/fixtures/mibw.program.json")).toOption.get (by native_decide)
def ms : State := (Step.step Registry.hooks mPair.1 none mPair.2).toOption.get (by native_decide)
def inst : Occurrence :=
  (ms.occurrences.find? fun o => o.element == ⟨"X"⟩ && o.begun && o.continuation.body?.isSome).get (by native_decide)
def instHolder : ScopeOccurrence := (ms.scopes.find? fun h => h.id == inst.scope).get (by native_decide)

theorem control_rework : Check.placedB mPair.1 instHolder inst.continuation inst.element = true ∧
    Check.placedB mPair.1 instHolder .flow inst.element = false := by
  constructor <;> native_decide

theorem control_unplaced : ¬ PlacedIn mPair.1 instHolder .flow inst.element := fun placed => by
  have b := Check.placed_complete placed
  rw [control_rework.2] at b
  cases b

#print axioms r2_jobHandler
#print axioms control_unplaced

end K5bCFills.Jobs
