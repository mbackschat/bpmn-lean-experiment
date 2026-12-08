import Kernel
import Lean

/-!
The kernel's cross-cone compositions, checked by elaboration: a `Laws` or `Proofs` theorem that takes as a premise a
fact whose proof lies in a module it may not import is stated here with that premise supplied by its discharge, so a
change to either statement that breaks the fit fails this file.

- Guard 15 caps a module at five direct importers, which `Laws.IL.Types` and `Laws.Step.Elements` have, and its
  admission cone (`scripts/kernel-rebuild-model.ts`, `inCone`) lets only the admission registry, its laws, an admission
  family's laws and `Run` import an admission module, so no proof imports `Laws.AdmissionRegistry`. The premise and its
  discharge therefore lie in modules neither of which imports the other, and the library itself never applies one to
  the other. This file imports the built library from outside it, so it moves no import count and no rebuild cone.
- Each composition states its consumer's conclusion in full, for every admitted program
  (`AdmissionRegistry.admit program = none`) or, where the discharge holds unconditionally, for every program, and its
  proof is the consumer applied to the discharge alone: a renamed or restated consumer, premise or discharge fails
  elaboration here. A premise admission enforces without a law proving it stays a premise of its composition. The
  contracts a proof takes of its hooks (`Laws.Step.HookContract`, the concurrency ghost's per-unit clauses) are not of
  this kind: the modules that read `Registry.hooks` discharge them inside the library.
- `#compositions` closes the population: every theorem this file declares under `KernelCompositions` is listed there,
  every name listed is such a theorem, each rests on no axiom outside `propext`, `Quot.sound` and `Classical.choice`
  (so `sorry` and `native_decide` cannot close a composition), and an empty list fails (guard 23). The seeded block
  before it shows each of those findings is raised, on every run.

Usage, after `./scripts/lake.sh build Kernel kernelRun`: `./scripts/lake.sh env lean scripts/kernel-compositions.lean`.
Exits non-zero on any elaboration error, a failed population check included; on success prints the count it checked.
-/

namespace KernelCompositions

section Check

open Lean Elab Command

/-- The axioms a composition may rest on: the standard set, the one `scripts/kernel-axioms.lean` admits. -/
def allowed : List Name := [`propext, `Quot.sound, `Classical.choice]

/-- Every finding of the population check of the theorems this file declares under `space` against `listed`. -/
def findings (env : Environment) (space : Name) (listed : List Name) : CoreM (List String) := do
  let declared := env.constants.foldStage2 (fun (found : List Name) name info =>
    if space.isPrefixOf name && !name.isInternal && info matches .thmInfo _ then name :: found else found) []
  let mut found : List String := []
  if listed.isEmpty then found := found ++ [s!"{space}: lists no composition, so the check checks nothing"]
  for name in listed do
    unless declared.contains name do found := found ++ [s!"{name}: listed but not declared as a theorem here"]
  for name in declared.mergeSort (·.toString ≤ ·.toString) do
    unless listed.contains name do found := found ++ [s!"{name}: declared but not listed"]
  for name in listed.filter declared.contains do
    for axiomName in ← collectAxioms name do
      unless allowed.contains axiomName do found := found ++ [s!"{name}: depends on the axiom {axiomName}"]
  return found

/-- `#compositions space name*` fails with one error per finding of the theorems this file declares under `space`
against the names listed, each relative to `space`; with none it reports how many it checked. -/
elab "#compositions " space:ident names:ident* : command => do
  let listed := names.toList.map (space.getId ++ ·.getId)
  let found ← liftCoreM (findings (← getEnv) space.getId listed)
  for finding in found do logError finding
  if found.isEmpty then
    logInfo m!"kernel-compositions: {listed.length} compositions elaborate against their discharges, resting only on \
      {", ".intercalate (allowed.map toString)}"

end Check

open Kernel

/-! ## `Laws.IL.ReferencesPlaced`, from `Laws.AdmissionRegistry.referencesPlaced_of_admit`

The placement lane's model premise, which the registered statements of `Proofs.Step` take. -/

/-- `Proofs.Step.registered_placed` on an admitted program. -/
theorem registered_placed {program : Program} (admitted : AdmissionRegistry.admit program = none)
    {before after : State} {input : Input} (rest : Laws.Step.AtRest Registry.hooks program before)
    (placed : Proofs.Former.PlacedLane program before)
    (ran : Step.step Registry.hooks program (some before) input = .ok after) : Proofs.Former.PlacedLane program after :=
  Proofs.Step.registered_placed (Laws.AdmissionRegistry.referencesPlaced_of_admit admitted) rest placed ran

/-- `Proofs.Step.registered_placedAtStart` on an admitted program. -/
theorem registered_placedAtStart {program : Program} (admitted : AdmissionRegistry.admit program = none)
    {input : Input} {after : State} (ran : Step.step Registry.hooks program none input = .ok after) :
    Proofs.Former.PlacedLane program after :=
  Proofs.Step.registered_placedAtStart program input after
    (Laws.AdmissionRegistry.referencesPlaced_of_admit admitted) ran

/-- `Proofs.Step.registered_placedInPopulation` for every instance whose deployment's program is admitted. -/
theorem registered_placedInPopulation {admission : Program → Option String} {stimuli : List Population.Stimulus}
    {result : Population.Result} (ran : Population.runStimuli Registry.hooks admission stimuli = .ok result) :
    ∀ instance_ ∈ result.instances, AdmissionRegistry.admit instance_.deployment.program = none →
      Proofs.Former.PlacedLane instance_.deployment.program instance_.state :=
  fun instance_ member admitted =>
    Proofs.Step.registered_placedInPopulation admission stimuli result ran instance_ member
      (Laws.AdmissionRegistry.referencesPlaced_of_admit admitted)

/-- `Proofs.Step.registered_calledIdentityUnique` on an admitted program, whose `PublicIdsApart` is
`Laws.AdmissionRegistry.publicIdsApart_of_admit`. -/
theorem registered_calledIdentityUnique {program : Program} (admitted : AdmissionRegistry.admit program = none)
    {input : Input} {before after : State} (rest : Laws.Step.AtRest Registry.hooks program before)
    (calls : Proofs.Former.CallsFormed program before)
    (placed : Proofs.Former.PlacedLane program before)
    (ran : Step.step Registry.hooks program (some before) input = .ok after) :
    (∀ root ∈ after.scopes, root ∉ before.scopes → root.calledInstance.isSome →
      ∃ call ∈ after.occurrences, root.occurrence = some call.id ∧ root.calledInstance =
        some ((after.instanceOf call.scope).calledBy (program.publicId call.element) call.activation)) ∧
    Proofs.Former.CallsFormed program after ∧ Proofs.Former.PlacedLane program after ∧
      Proofs.Former.IdentitiesApart after :=
  Proofs.Step.registered_calledIdentityUnique program input before after
    (Laws.AdmissionRegistry.publicIdsApart_of_admit admitted)
    (Laws.AdmissionRegistry.referencesPlaced_of_admit admitted) rest calls placed ran

/-! ## `Laws.MultiInstance.IdsUnique`, from `Laws.AdmissionRegistry.referencesPlaced_of_admit`'s `ids`

The Multi-Instance lane's identifier contract, which `Laws.IL.ReferencesPlaced` carries as its field `ids`. -/

/-- `Proofs.MultiInstance.registered_runsFormed` on an admitted program. -/
theorem registered_runsFormed {program : Program} (admitted : AdmissionRegistry.admit program = none) {input : Input}
    {before after : State} (rest : Laws.Step.AtRest Registry.hooks program before)
    (runs : Proofs.MultiInstance.RunsFormed program before)
    (ran : Step.step Registry.hooks program (some before) input = .ok after) :
    (Laws.State.WellFormed program after ∧ Proofs.MultiInstance.RunsFormed program after) ∧
      Laws.State.Committed after ∧ Laws.Step.Rested Registry.hooks program after :=
  Proofs.MultiInstance.registered_runsFormed (Laws.AdmissionRegistry.referencesPlaced_of_admit admitted).ids
    rest runs ran

/-- `Proofs.MultiInstance.registered_runsFormedAtStart` on an admitted program. -/
theorem registered_runsFormedAtStart {program : Program} (admitted : AdmissionRegistry.admit program = none)
    {input : Input} {after : State} (ran : Step.step Registry.hooks program none input = .ok after) :
    Proofs.MultiInstance.RunsFormed program after :=
  Proofs.MultiInstance.registered_runsFormedAtStart program input after
    (Laws.AdmissionRegistry.referencesPlaced_of_admit admitted).ids ran

/-- `Proofs.MultiInstance.registered_runsFormedInPopulation` for every instance whose deployment's program is
admitted. -/
theorem registered_runsFormedInPopulation {admission : Program → Option String} {stimuli : List Population.Stimulus}
    {result : Population.Result} (ran : Population.runStimuli Registry.hooks admission stimuli = .ok result) :
    ∀ instance_ ∈ result.instances, AdmissionRegistry.admit instance_.deployment.program = none →
      Proofs.MultiInstance.RunsFormed instance_.deployment.program instance_.state :=
  fun instance_ member admitted => Proofs.MultiInstance.registered_runsFormedInPopulation admission stimuli result ran
    instance_ member (Laws.AdmissionRegistry.referencesPlaced_of_admit admitted).ids

/-- `Proofs.MultiInstance.registered_runsShaped` on an admitted program. -/
theorem registered_runsShaped {program : Program} (admitted : AdmissionRegistry.admit program = none)
    {before after : State} {run : MultiInstanceRun} {loop : MultiInstance}
    (commits : Proofs.MultiInstance.Commits Registry.hooks program before after)
    (member : run ∈ after.slots.multiInstances) (looped : Laws.MultiInstance.LoopOf program run.element loop) :
    Proofs.MultiInstance.Shaped after run loop :=
  Proofs.MultiInstance.registered_runsShaped program before after run loop
    (Laws.AdmissionRegistry.referencesPlaced_of_admit admitted).ids commits member looped

/-- `Proofs.MultiInstance.registered_beginOrder` on an admitted program. -/
theorem registered_beginOrder {program : Program} (admitted : AdmissionRegistry.admit program = none)
    {before after : State} {element : ElementId} {loop : MultiInstance} {processInstance : InstanceName}
    (depthFirst : program.options.branchSchedule = .declarationDepthFirst)
    (commits : Proofs.MultiInstance.Commits Registry.hooks program before after)
    (looped : Laws.MultiInstance.LoopOf program element loop) :
    Laws.MultiInstance.BeginsInOrder (after.journal.flatMap (·.started)) processInstance element :=
  Proofs.MultiInstance.registered_beginOrder program before after element loop processInstance
    (Laws.AdmissionRegistry.referencesPlaced_of_admit admitted).ids depthFirst commits looped

/-! ## `Proofs.MultiInstance.ItemApart`, from `Laws.AdmissionRegistry.itemApart_of_admit` and `Laws.Step.envelope?_some`

The counters' item premise under `MultiInstanceCounters.cibLocals`, of every loop of an admitted program. -/

/-- `Proofs.Step.registered_countersEntered`'s arrival, for a loop of an admitted program, under `cibLocals`. -/
theorem registered_countersEnteredOnArrival {ctx : Ctx} (admitted : AdmissionRegistry.admit ctx.program = none)
    {header : Header} {envelope : Envelope} {loop : MultiInstance} {element : ElementId} {occurrence : Occurrence}
    {state after : State} (looped : Laws.MultiInstance.LoopOf ctx.program element loop)
    (formed : Laws.State.WellFormed ctx.program state) (member : occurrence ∈ state.occurrences)
    (begun : occurrence.begun = true) (cib : ctx.program.options.multiInstanceCounters = .cibLocals)
    (ran : Registry.hooks.arriveMultiInstance ctx header envelope loop occurrence state = .ok after) :
    Laws.MultiInstance.SlotsCounted state after :=
  Proofs.Step.registered_countersEntered.1 ctx header envelope loop occurrence state after formed member begun cib
    (Laws.AdmissionRegistry.itemApart_of_admit admitted Laws.Step.envelope?_some cib element loop looped) ran

/-- `Proofs.Step.registered_countersEntered`'s instance completion on an admitted program under `cibLocals`. -/
theorem registered_countersEnteredOnCompletion {ctx : Ctx} (admitted : AdmissionRegistry.admit ctx.program = none)
    {body : OccurrenceId} {occurrence : Occurrence} {writes : List (String × Value)} {state after : State}
    (formed : Laws.State.WellFormed ctx.program state) (stands : occurrence.scope ∈ Laws.State.scopeIds state)
    (cib : ctx.program.options.multiInstanceCounters = .cibLocals)
    (ran : Registry.hooks.instanceCompleted ctx body occurrence writes state = .ok after) :
    Laws.MultiInstance.SlotsCounted state after :=
  Proofs.Step.registered_countersEntered.2 ctx body occurrence writes state after formed stands cib
    (Laws.AdmissionRegistry.itemApart_of_admit admitted Laws.Step.envelope?_some cib) ran

/-! ## `Proofs.MultiInstance.OutputsNamed`, from `Laws.AdmissionRegistry.outputsNamed_of_admit` and
`Laws.Step.envelope?_some`

The output collection's premise under `MultiInstanceOutputs.aggregates`, of every loop of an admitted program. -/

/-- `Proofs.Step.registered_collectsOnCompletion`'s body completion, for a loop of an admitted program. -/
theorem registered_collectsOnBodyCompletion {ctx : Ctx} (admitted : AdmissionRegistry.admit ctx.program = none)
    {header : Header} {envelope : Envelope} {loop : MultiInstance} {occurrence : Occurrence} {state after : State}
    {run : MultiInstanceRun} {name : String} (formed : Proofs.MultiInstance.RunsFormed ctx.program state)
    (looped : Laws.MultiInstance.LoopOf ctx.program run.element loop) (member : run ∈ state.slots.multiInstances)
    (owns : run.occurrence = occurrence.id) (collection : loop.outputCollection = some name)
    (ran : Registry.hooks.completeBody ctx header envelope loop occurrence state = .ok after) :
    ∃ new, Laws.State.Queues state after new ∧ ∀ queued ∈ new, ∀ writes value, (name, value) ∈ writes →
      ((∃ id leave rule, queued = .complete id leave writes rule) ∨ ∃ scope rule, queued = .write scope writes rule) →
      ∃ outputs, collectionItems value = some outputs ∧ Laws.MultiInstance.Collects run (some outputs) :=
  Proofs.Step.registered_collectsOnCompletion.1 ctx header envelope loop occurrence state after run name formed
    (Laws.AdmissionRegistry.outputsNamed_of_admit admitted Laws.Step.envelope?_some run.element loop looped) looped
    member owns collection ran

/-- `Proofs.Step.registered_collectsOnCompletion`'s instance completion, for a loop of an admitted program. -/
theorem registered_collectsOnInstanceCompletion {ctx : Ctx} (admitted : AdmissionRegistry.admit ctx.program = none)
    {body : OccurrenceId} {occurrence : Occurrence} {writes : List (String × Value)} {state after : State}
    {run : MultiInstanceRun} {loop : MultiInstance} {name : String}
    (formed : Proofs.MultiInstance.RunsFormed ctx.program state)
    (looped : Laws.MultiInstance.LoopOf ctx.program run.element loop) (member : run ∈ after.slots.multiInstances)
    (owns : run.occurrence = body) (collection : loop.outputCollection = some name)
    (ran : Registry.hooks.instanceCompleted ctx body occurrence writes state = .ok after) :
    ∃ new, Laws.State.Queues state after new ∧ ∀ id leave written rule, Signal.complete id leave written rule ∈ new →
      ∀ value, (name, value) ∈ written →
        ∃ outputs, collectionItems value = some outputs ∧ Laws.MultiInstance.Collects run (some outputs) :=
  Proofs.Step.registered_collectsOnCompletion.2 ctx body occurrence writes state after run loop name formed
    (Laws.AdmissionRegistry.outputsNamed_of_admit admitted Laws.Step.envelope?_some run.element loop looped) looped
    member owns collection ran

/-! ## `Proofs.Compensation.CancelCatchers`, from `Laws.AdmissionRegistry.cancelStarts_of_admit` and
`Laws.AdmissionRegistry.cancelBoundaries_of_admit`

The Cancel statement's model premise, whose halves `Laws.Step.scope?_some`, `Laws.Step.start?_some`,
`Laws.Scopes.eventSubProcess_of_start?` and `Laws.Step.envelope?_some` complete. -/

/-- `Proofs.Compensation.registered_cancelCompensatesFirst`'s raise of a Cancel, on an admitted program. -/
theorem registered_cancelRaised {ctx : Ctx} (admitted : AdmissionRegistry.admit ctx.program = none) {origin : Origin}
    {state after : State} (queries : Proofs.Compensation.StepQueries Registry.hooks ctx) (outside : origin.host = none)
    (ran : Registry.hooks.raise ctx .cancel origin state = .ok after) :
    (∀ token ∈ Laws.State.allQueuedTokens after, token ∈ Laws.State.allQueuedTokens state) ∧
      ∃ scope leave element at_ flows,
        Laws.State.Queues state after [.compensate scope none
          { processInstanceId := state.instanceOf origin.scope, element := origin.element, activation := origin.activation }
          leave (some (.occur element at_ flows))] ∧ Proofs.Compensation.CancelBoundary ctx.program element flows :=
  Proofs.Compensation.registered_cancelCompensatesFirst.2 ctx origin state after queries
    ⟨Laws.AdmissionRegistry.cancelStarts_of_admit admitted Laws.Step.scope?_some Laws.Step.start?_some
      Laws.Scopes.eventSubProcess_of_start?,
      Laws.AdmissionRegistry.cancelBoundaries_of_admit admitted Laws.Step.envelope?_some⟩ outside ran

/-! ## `Laws.IL.ILNested`, from `Laws.AdmissionRegistry.ilNested_of_admit` and `Laws.Step.activity?_scope?`

The removal bridge's model premise. -/

/-- `Proofs.Concurrency.Removal.removes_of_run` on an admitted program. -/
theorem removes_of_run {program : Program} (admitted : AdmissionRegistry.admit program = none) {s : State}
    (nested : Laws.State.NestedKey program s) (distinct : Laws.State.Distinct s) {region : Laws.Flow.Region}
    {removed : Proofs.Concurrency.Bridge.Place → Prop}
    (bounded : Proofs.Concurrency.Removal.RunRemoves program s region removed) {place : Proofs.Concurrency.Bridge.Place}
    {holder : ScopeOccurrence} (held : holder ∈ s.scopes) (at_ : holder.id = place.scope)
    (placed : Laws.State.PlacedIn program holder place.element) (known : (program.element? place.element).isSome = true)
    (reached : removed place) : Laws.Flow.Removes program region place.element :=
  Proofs.Concurrency.Removal.removes_of_run
    (Laws.AdmissionRegistry.ilNested_of_admit admitted fun _ typed => Laws.Step.activity?_scope? typed)
    nested distinct bounded held at_ placed known reached

/-! ## `Laws.Admission.Flow.ScopesHeaded`, from `Laws.Step.scope?_header`

The closure walk's premise, beside `canonical_of_admit` and `chainEnds_of_admit`. -/

/-- `Laws.Admission.Flow.declaredIn_admitted` on an admitted program: the order checks' `declaredIn` is settled at the
element count. -/
theorem declaredIn_admitted {program : Program} (admitted : AdmissionRegistry.admit program = none)
    {level : List Element} (seated : ∀ element ∈ level, element ∈ program.elements) {more : Nat}
    (bound : program.elements.length ≤ more) :
    Admission.Flow.declaredIn program more level = Admission.Flow.declaredIn program program.elements.length level :=
  Laws.Admission.Flow.declaredIn_admitted (Laws.AdmissionRegistry.canonical_of_admit admitted)
    (fun _ _ _ _ typed => Laws.Step.scope?_header typed) (Laws.AdmissionRegistry.chainEnds_of_admit admitted)
    seated bound

/-! ## `Laws.Hooks.PublicNaming`, from `Laws.IL.mem_publicNamed_publicId` and `Laws.IL.publicNamed_nodup`

The reference index's reads against the former scan, for every program. -/

/-- `Laws.Hooks.refOccurrences_complete` for every program. -/
theorem refOccurrences_complete {program : Program} {ctx : Ctx} {s : State} {ref : OccurrenceRef}
    (formed : Laws.State.WellFormed program s) (empty : s.issued = ∅) {occurrence : Occurrence}
    (scanned : Laws.Hooks.ScanNames ctx s ref occurrence) : occurrence ∈ ctx.refOccurrences s ref :=
  Laws.Hooks.refOccurrences_complete formed empty
    ⟨Laws.IL.mem_publicNamed_publicId ctx.program, Laws.IL.publicNamed_nodup ctx.program⟩ scanned

/-- `Laws.Hooks.candidates_complete` for every program. -/
theorem candidates_complete {program : Program} {ctx : Ctx} {s : State} {ref : OccurrenceRef}
    (formed : Laws.State.WellFormed program s) (empty : s.issued = ∅) {item : OpenItem}
    (member : item ∈ itemList s.openItems) (scanned : Laws.Hooks.ScanMatch ctx s ref item = true) :
    item ∈ inOpenOrder ctx.positionLe ((ctx.refOccurrences s ref).flatMap (s.ownItems ·.id)) :=
  Laws.Hooks.candidates_complete formed empty
    ⟨Laws.IL.mem_publicNamed_publicId ctx.program, Laws.IL.publicNamed_nodup ctx.program⟩ member scanned

/-- `Laws.Hooks.itemDetail?_none_scan` for every program. -/
theorem itemDetail?_none_scan {α : Type} {program : Program} {ctx : Ctx} {s : State} {ref : OccurrenceRef}
    {detail : WaitView → Option α} (formed : Laws.State.WellFormed program s) (empty : s.issued = ∅)
    (none_ : itemDetail? ctx s ref detail = none) : Laws.Hooks.scanDetail? ctx s ref detail = none :=
  Laws.Hooks.itemDetail?_none_scan formed empty
    ⟨Laws.IL.mem_publicNamed_publicId ctx.program, Laws.IL.publicNamed_nodup ctx.program⟩ none_

/-- `Laws.Hooks.itemDetail?_isSome_scan` for every program. -/
theorem itemDetail?_isSome_scan {α : Type} {program : Program} {ctx : Ctx} {s : State} {ref : OccurrenceRef}
    {detail : WaitView → Option α} (formed : Laws.State.WellFormed program s) (empty : s.issued = ∅) :
    (itemDetail? ctx s ref detail).isSome = (Laws.Hooks.scanDetail? ctx s ref detail).isSome :=
  Laws.Hooks.itemDetail?_isSome_scan formed empty
    ⟨Laws.IL.mem_publicNamed_publicId ctx.program, Laws.IL.publicNamed_nodup ctx.program⟩

/-- `Laws.Hooks.itemDetail?_eq_scan` for every program. -/
theorem itemDetail?_eq_scan {α : Type} {program : Program} {ctx : Ctx} {s : State} {ref : OccurrenceRef}
    (detail : WaitView → Option α) (formed : Laws.State.WellFormed program s) (empty : s.issued = ∅)
    [Std.TransCmp ctx.issuerOrder] : itemDetail? ctx s ref detail = Laws.Hooks.scanDetail? ctx s ref detail :=
  Laws.Hooks.itemDetail?_eq_scan detail formed empty
    ⟨Laws.IL.mem_publicNamed_publicId ctx.program, Laws.IL.publicNamed_nodup ctx.program⟩

end KernelCompositions

/-! ## The population check's seeds

One theorem listed and declared, one declared and not listed, one listed and not declared, and one resting on an axiom
outside the standard set (`Lean.ofReduceBool`, which `native_decide` reaches too), checked as `#compositions` checks the
real population: each is reported, and the listed, allowed theorem is not. -/

namespace KernelCompositionsSeed

theorem kept : True := trivial

theorem unlisted : True := trivial

set_option linter.deprecated false in
theorem compiled (a b : Bool) (h : Lean.reduceBool a = b) : a = b := Lean.ofReduceBool a b h

end KernelCompositionsSeed

/--
error: KernelCompositionsSeed.compiled: depends on the axiom Lean.ofReduceBool
---
error: KernelCompositionsSeed.compiled: depends on the axiom Lean.trustCompiler
---
error: KernelCompositionsSeed.missing: listed but not declared as a theorem here
---
error: KernelCompositionsSeed.unlisted: declared but not listed
-/
#guard_msgs (ordering := sorted) in
#compositions KernelCompositionsSeed kept missing compiled

/-- error: KernelCompositionsEmpty: lists no composition, so the check checks nothing -/
#guard_msgs in
#compositions KernelCompositionsEmpty

#compositions KernelCompositions
  registered_placed registered_placedAtStart registered_placedInPopulation registered_calledIdentityUnique
  registered_runsFormed registered_runsFormedAtStart registered_runsFormedInPopulation registered_runsShaped
  registered_beginOrder
  registered_countersEnteredOnArrival registered_countersEnteredOnCompletion
  registered_collectsOnBodyCompletion registered_collectsOnInstanceCompletion
  registered_cancelRaised
  removes_of_run
  declaredIn_admitted
  refOccurrences_complete candidates_complete itemDetail?_none_scan itemDetail?_isSome_scan itemDetail?_eq_scan
