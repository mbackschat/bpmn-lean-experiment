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
- `#premises` finds the premises in the built library. A premise is marked by the words `cross-cone premise (guard 15)`
  in its docstring, and some composition must supply each marked premise: where a binder of a theorem it applies
  concludes the premise, its proof passes the premise's discharge, built only of theorems under `Kernel` (through
  conjunctions, `Prop` structures and projections), while its own statement does not carry the premise; a proof built
  in the composition, such as `trivial` at its own instance, supplies nothing. Every theorem under
  `Laws.AdmissionRegistry` that no library constant applies must be applied by a composition or listed as a law with no
  consumer, so a new discharge without its composition fails. Every composition must supply a marked premise or apply
  such a theorem, so the premise of a new composition cannot stay unmarked. An empty mark set fails (guard 23), and a
  seeded block shows each finding raised. Limits:
  - A premise that the importer cap, not the cone, keeps apart from its discharge is found only by its mark. The
    unapplied-theorem scan reads only the admission cone, because only there can no proof apply a theorem: the
    discharges outside it (`Laws.IL.mem_publicNamed_publicId` and `Laws.IL.publicNamed_nodup` for `PublicNaming`,
    `Laws.Step.scope?_header` for `ScopesHeaded`) sit among importable laws that no library constant applies by design
    (127 under `Laws.Step` and 13 under `Laws.IL`, 2026-12-08), so the scan would read nothing there.
  - A premise counts as supplied once one consumer of it is composed.
  - A mark lives on a `def`'s or inductive's docstring, so a premise stated inline as a theorem's hypothesis cannot be
    marked; it is found only when its discharge lies in the admission cone. On 2026-12-08 every binder a composition
    discharges is a named predicate: the nine marked premises and `Laws.Admission.Flow.Canonical` and
    `Laws.Flow.ChainEnds`, which the admission cone discharges.
- `#mirrors` ties a classification a proof reads below a cone to the owner's dispatch it mirrors: `Laws.Work.Waits`,
  under which DC18's waiting-Task clause is read, is `true` on exactly the `Work` constructors whose alternative in
  `Feature.Work.behaveActivity` applies `openWork`. It reads the elaborated matchers, so a new constructor or a changed
  alternative fails here; a classifier or dispatch that names no constructor fails too, and a seeded block shows each
  finding raised.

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

/-- The words whose presence in a `def`'s or `structure`'s docstring marks it a premise composed here: a `Laws` or
`Proofs` theorem takes it, and its discharge lies across that theorem's import cap or cone. -/
def mark : String := "cross-cone premise (guard 15)"

/-- Whether a type is a predicate's: a `Prop` after its binders. -/
def predicate : Expr → Bool
  | .forallE _ _ body _ => predicate body
  | .sort .zero => true
  | _ => false

/-- Whether `expr` mentions `premise`, itself or through the body of a predicate defined under `root` that it mentions;
the state holds the predicates already unfolded. Executable definitions are never unfolded, so a program never
carries a premise. -/
partial def carries (env : Environment) (root premise : Name) (expr : Expr) : StateM NameSet Bool := do
  for name in expr.getUsedConstants do
    if name == premise then return true
    if root.isPrefixOf name && !(← get).contains name then
      modify (·.insert name)
      if let some (.defnInfo info) := env.find? name then
        if predicate info.type then
          if ← carries env root premise info.value then return true
  return false

/-- Whether a proof argument is the library's discharge: under its binders, an application of a theorem under `root`,
or a conjunction, `Prop` structure or projection built only of such. A hypothesis of the composition, or a proof built
in it (`trivial`, a tactic's term), is not, so a composition cannot supply a premise by proving it at its own
instance. -/
partial def discharged (env : Environment) (root : Name) (proof : Expr) : Bool :=
  match proof.consumeMData with
  | .lam _ _ body _ => discharged env root body
  | .proj _ _ inner => discharged env root inner
  | proof =>
    let args := proof.getAppArgs
    match proof.getAppFn.constName? with
    | some ``And.intro => args.size == 4 && discharged env root args[2]! && discharged env root args[3]!
    | some name => match env.getProjectionFnInfo? name, env.find? name with
      | some info, _ => args.size > info.numParams && discharged env root args[info.numParams]!
      | none, some (.ctorInfo ctor) =>
        args.size > ctor.numParams && (args.extract ctor.numParams args.size).all (discharged env root)
      | none, some (.thmInfo _) => root.isPrefixOf name
      | _, _ => false
    | none => false

/-- Whether `proof` passes a `discharged` proof as an argument whose binder concludes `premise`: the binder's type,
after its own binders, applies `premise`. -/
partial def dischargesAt (env : Environment) (root premise : Name) (proof : Expr) : MetaM Bool := do
  match proof with
  | .lam .. => Meta.lambdaTelescope proof fun _ body => dischargesAt env root premise body
  | .mdata _ inner => dischargesAt env root premise inner
  | .app .. =>
    let mut type? : Option Expr := some (← Meta.inferType proof.getAppFn)
    for arg in proof.getAppArgs do
      if ← dischargesAt env root premise arg then return true
      if let some type := type? then
        let type ← if type.isForall then pure type else Meta.whnf type
        if let .forallE _ domain body _ := type then
          if domain.getForallBody.getAppFn.isConstOf premise && discharged env root arg then return true
          type? := some (body.instantiate1 arg)
        else type? := none
    return false
  | _ => return false

/-- Whether the composition `composition` supplies `premise`: its proof passes the premise's discharge, built of
theorems under `root` (`discharged`), where a binder concludes the premise, and its own statement does not carry the
premise, so the premise was discharged here rather than passed on. -/
def supplies (env : Environment) (root premise composition : Name) : MetaM Bool := do
  let some (.thmInfo info) := env.find? composition | return false
  if Id.run ((carries env root premise info.type).run' {}) then return false
  dischargesAt env root premise info.value

/-- Every finding of the premise check of the library under `root` against the compositions this file declares under
`space`: a marked premise no composition supplies; a theorem proved under `cone`, which no proof of the library may
import, that no constant under `root` applies and no composition applies, unless `terminal` lists it as a law with no
consumer; a `terminal` entry that is no such theorem; and a composition that supplies no marked premise and applies no
theorem under `cone`, whose premise is then unmarked. An empty mark set fails (guard 23). -/
def premiseFindings (env : Environment) (root cone space : Name) (terminal : List Name) : CoreM (List String) := do
  let constants := env.constants.toList.filter fun (name, _) => !name.isInternal
  let compositions := constants.filterMap fun (name, info) =>
    if space.isPrefixOf name && info matches .thmInfo _ then some name else none
  let mut marked : List Name := []
  for (name, info) in constants do
    if root.isPrefixOf name && (info matches .defnInfo _ || info matches .inductInfo _) then
      if let some doc ← (findDocString? env name : IO _) then
        if (doc.replace "\n" " ").contains mark then marked := name :: marked
  let usedBy (names : List Name) : NameSet := names.foldl (init := {}) fun set name =>
    match (env.find? name).bind (·.value? (allowOpaque := true)) with
    | some value => value.getUsedConstants.foldl NameSet.insert set
    | none => set
  let library := usedBy ((env.constants.toList.map (·.1)).filter fun name => root.isPrefixOf name && !space.isPrefixOf name)
  let composed := usedBy compositions
  let proved := constants.filterMap fun (name, info) =>
    if cone.isPrefixOf name && info matches .thmInfo _ then some name else none
  let mut found : List String := []
  if marked.isEmpty then found := found ++ [s!"{root}: marks no cross-cone premise, so the check checks nothing"]
  for premise in marked.mergeSort (·.toString ≤ ·.toString) do
    unless ← compositions.anyM fun composition => (supplies env root premise composition).run' do
      found := found ++ [s!"{premise}: a cross-cone premise that no composition supplies"]
  for name in proved.mergeSort (·.toString ≤ ·.toString) do
    unless library.contains name || composed.contains name || terminal.contains name do
      found := found ++ [s!"{name}: proved across the cone, applied by no proof and composed by none"]
  for name in terminal do
    unless proved.contains name && !library.contains name && !composed.contains name do
      found := found ++ [s!"{name}: listed as a law with no consumer, but it is no unapplied theorem under {cone}"]
  for composition in compositions.mergeSort (·.toString ≤ ·.toString) do
    let viaCone := proved.any fun name => (usedBy [composition]).contains name
    unless viaCone || (← marked.anyM fun premise => (supplies env root premise composition).run') do
      found := found ++ [s!"{composition}: supplies no marked premise and applies nothing under {cone}"]
  return found

/-- `#premises root cone space terminal*` fails with one error per finding of the premise check (`premiseFindings`),
`terminal` relative to `cone`; with none it reports how many premises and cone theorems it checked. -/
elab "#premises " root:ident cone:ident space:ident terminal:ident* : command => do
  let found ← liftCoreM
    (premiseFindings (← getEnv) root.getId cone.getId space.getId (terminal.toList.map (cone.getId ++ ·.getId)))
  for finding in found do logError finding
  if found.isEmpty then
    logInfo m!"kernel-compositions: every cross-cone premise marked under {root.getId} is supplied, and every theorem \
      under {cone.getId} is applied, composed or a law with no consumer"

/-- Every matcher application in `expr`, as the matcher and its arguments. -/
partial def matcherApps (env : Environment) (expr : Expr) : Array (Name × Array Expr) :=
  match expr with
  | .app .. =>
    let args := expr.getAppArgs
    let inner := (args.push expr.getAppFn).foldl (fun found arg => found ++ matcherApps env arg) #[]
    match expr.getAppFn with
    | .const name _ => if Meta.isMatcherCore env name then #[(name, args)] ++ inner else inner
    | _ => inner
  | .lam _ type body _ | .forallE _ type body _ => matcherApps env type ++ matcherApps env body
  | .letE _ type value body _ => matcherApps env type ++ matcherApps env value ++ matcherApps env body
  | .mdata _ inner | .proj _ _ inner => matcherApps env inner
  | _ => #[]

/-- Each alternative of each match on `type` in the body of `name`, with the constructor whose pattern heads it: the
argument the alternative's type applies the motive to. A match whose alternatives are not each one constructor of
`type` is skipped. -/
def arms (name type : Name) : MetaM (List (Name × Expr)) := do
  let env ← getEnv
  let some value := (env.find? name).bind (·.value? (allowOpaque := true)) | return []
  let mut found : List (Name × Expr) := []
  for (matcher, args) in matcherApps env value do
    let some info ← Meta.getMatcherInfo? matcher | continue
    let first := info.getFirstAltPos
    let heads ← Meta.forallTelescope (← getConstInfo matcher).type fun binders _ => do
      let mut heads : List (Option Name) := []
      for position in [first:first + info.numAlts] do
        let head ← Meta.forallTelescope (← Meta.inferType binders[position]!) fun _ body =>
          pure body.appArg!.getAppFn.constName?
        heads := heads ++ [head]
      return heads
    let constructors := heads.filterMap fun head => head.bind fun ctor =>
      match env.find? ctor with
      | some (.ctorInfo ctorInfo) => if ctorInfo.induct == type then some ctor else none
      | _ => none
    if constructors.length == info.numAlts && args.size ≥ first + info.numAlts then
      found := found ++ constructors.zipIdx.map fun (ctor, index) => (ctor, args[first + index]!)
  return found

/-- Every finding of the tie between `classifier`, a `Bool` classification of `type` a proof reads, and `dispatch`, the
owner's match on `type` that it mirrors: a constructor the classifier marks `true` exactly when the dispatch's
alternative for it applies `marker`. A classifier or dispatch with no match on `type`, or one that misses a
constructor, fails, so a tie that reads nothing cannot pass. -/
def mirrorFindings (classifier dispatch marker type : Name) : MetaM (List String) := do
  let some (.inductInfo typeInfo) := (← getEnv).find? type | return [s!"{type}: no inductive type"]
  let classified ← arms classifier type
  let dispatched ← arms dispatch type
  let mut found : List String := []
  for ctor in typeInfo.ctors do
    let classes := classified.filter (·.1 == ctor)
    let routes := dispatched.filter (·.1 == ctor)
    if classes.isEmpty || routes.isEmpty then
      found := found ++ [s!"{ctor}: no alternative of {if classes.isEmpty then classifier else dispatch} names it"]
    else
      let marked := classes.any fun (_, alt) => (alt.find? (·.isConstOf ``Bool.true)).isSome
      let applies := routes.any fun (_, alt) => (alt.find? (·.isConstOf marker)).isSome
      if marked != applies then
        found := found ++ [s!"{ctor}: {classifier} says {marked}, but {dispatch} {if applies then "applies" else
          "does not apply"} {marker} there"]
  return found

/-- `#mirrors classifier dispatch marker type` fails with one error per finding of `mirrorFindings`; with none it reports
the constructors it compared. -/
elab "#mirrors " classifier:ident dispatch:ident marker:ident type:ident : command => do
  let found ← liftTermElabM (mirrorFindings classifier.getId dispatch.getId marker.getId type.getId)
  for finding in found do logError finding
  if found.isEmpty then
    logInfo m!"kernel-compositions: {classifier.getId} marks exactly the {type.getId} constructors on which \
      {dispatch.getId} applies {marker.getId}"

end Check

open Kernel

/-! ## D9's premise, from `Laws.AdmissionRegistry.silent_of_admit`

The proofs that rest on today's admission fact (listener design D9), under which every execution listener is refused,
on an admitted program, and those of a Call's begin and return, from `Laws.AdmissionRegistry.processSilent_of_admit`.
K5b states its listener units generic over the listener list. -/

/-- `Proofs.Step.exclusiveArrival` on an admitted program, whose listeners, take listeners among them, are silent. -/
theorem registered_exclusiveArrival {ctx : Ctx} (admitted : AdmissionRegistry.admit ctx.program = none) (unit : UnitKey)
    (flow : FlowId) (scope : ScopeOccurrenceId) (source : Option FlowSource) (gateway : ElementId) (header : Header)
    (payload : GatewayPayload) (candidates : List FlowId) (default : Option FlowId) (state after : State)
    (target : ctx.program.target? flow = some gateway) (element : ctx.program.element? gateway = some (.gateway header payload))
    (kind : payload.kind = .exclusive candidates default) (immediate : payload.envelope.asyncBefore = false)
    (ran : Step.moveToken Registry.hooks ctx unit (.flow flow scope source) state = .ok after) :
    ∃ next sourceType begun occurrence taken evaluated,
      Step.arrive Registry.hooks ctx flow scope source { state with issuing := unit, issueNext := 0 } = .ok next ∧
      { state with issuing := unit, issueNext := 0 }.beginOccurrence { element := gateway, scope, incoming := some flow }
        (Step.roleOf ctx.program { element := gateway, scope, incoming := some flow }) sourceType = (begun, occurrence) ∧
      occurrence.element = gateway ∧ occurrence.scope = scope ∧ occurrence.incoming = some flow ∧
      next = begun.signal (.complete occurrence.id (.flows taken) (.values []) .outward) ∧
      Laws.Flow.ExclusiveTakes candidates default
        (Laws.Flow.candidateHolds ctx
          { variables := state.visible ctx.program scope, nowMs := state.logicalTimeMs, bounds := ctx.program.options.bounds })
        evaluated (some taken) :=
  Proofs.Step.exclusiveArrival ctx unit flow scope source gateway header payload candidates default state after
    (Laws.AdmissionRegistry.silent_of_admit admitted) (Laws.AdmissionRegistry.takeSilent_of_admit admitted) target element
    kind immediate ran

/-- `Proofs.Step.registered_callInstallsSnapshot` on an admitted program, whose called processes' start listeners are
silent. -/
theorem registered_callInstallsSnapshot {ctx : Ctx} (admitted : AdmissionRegistry.admit ctx.program = none)
    (header : Header) (payload : ActivityPayload) (work : CallWork) (occurrence : Occurrence)
    (inputs : List (String × Value)) (state entered after : State) (root : ScopeOccurrence)
    (formed : Laws.State.WellFormed ctx.program state) (called : payload.work.call? = some work)
    (entry : Registry.hooks.enterActivity ctx header payload occurrence state = .ok (entered, some inputs))
    (ran : Registry.hooks.behaveActivity ctx header payload occurrence inputs state entered = .ok after)
    (inside : root ∈ after.scopes) (isCalled : root.calledInstance.isSome) (owned : root.occurrence = some occurrence.id)
    (fresh : root ∉ state.scopes) :
    ∃ process initiator installed, Feature.Work.Call.calledProcess ctx header work = .ok process ∧
      Feature.Work.Call.calledInitiator ctx entered occurrence process = .ok initiator ∧
      Feature.Work.Call.inputCopies ctx entered occurrence work = .ok (some installed) ∧
      after.variables[root.id]? = some (Variables.ofBindings (initiator ++ installed)) :=
  Proofs.Step.registered_callInstallsSnapshot ctx header payload work occurrence inputs state entered after root formed
    (Laws.AdmissionRegistry.processSilent_of_admit admitted "start") called entry ran inside isCalled owned fresh

/-- `Proofs.Step.registered_returnContinuesCaller` on an admitted program, whose called processes' end listeners are
silent. -/
theorem registered_returnContinuesCaller {ctx : Ctx} (admitted : AdmissionRegistry.admit ctx.program = none)
    (header : Header) (payload : ActivityPayload) (root : ScopeOccurrence) (occurrence : Occurrence)
    (state after : State) (owned : root.occurrence = some occurrence.id)
    (ran : Registry.hooks.completeCall ctx header payload root occurrence state = .ok after) :
    (∃ new, Laws.State.Queues state after new ∧ ∀ queued ∈ new, ∀ id leave writes rule,
      queued = .complete id leave writes rule → id = occurrence.id) ∧
    (∀ other ∈ state.scopes, other.id ≠ root.id → other ∈ after.scopes) ∧
    (∀ item ∈ itemList state.openItems, ¬ Laws.State.Within state item.scope root.id → item ∈ itemList after.openItems) ∧
    Laws.State.allQueuedTokens after = Laws.State.allQueuedTokens state :=
  Proofs.Step.registered_returnContinuesCaller ctx header payload root occurrence state after
    (Laws.AdmissionRegistry.processSilent_of_admit admitted "end") owned ran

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
    Proofs.MultiInstance.Shaped program.options.multiInstanceOutputs after run loop :=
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

/-- `Proofs.Step.registered_countersEntered`'s body behaviour, for a loop of an admitted program, under `cibLocals`. -/
theorem registered_countersEnteredOnArrival {ctx : Ctx} (admitted : AdmissionRegistry.admit ctx.program = none)
    {header : Header} {envelope : Envelope} {loop : MultiInstance} {element : ElementId} {occurrence : Occurrence}
    {scope : ScopeOccurrenceId} {begun entered state after : State} (looped : Laws.MultiInstance.LoopOf ctx.program element loop)
    (isBegun : occurrence.begun = true) (cib : ctx.program.options.multiInstanceCounters = .cibLocals)
    (entry : Registry.hooks.enterBody ctx header envelope loop occurrence begun = .ok (entered, some scope))
    (formed : Laws.State.WellFormed ctx.program state) (member : occurrence ∈ state.occurrences)
    (frame : Laws.Step.BeginFrame entered state)
    (ran : Registry.hooks.behaveBody ctx header envelope loop occurrence scope state = .ok after) :
    Laws.MultiInstance.SlotsCounted state after :=
  Proofs.Step.registered_countersEntered.1 ctx header envelope loop occurrence scope begun entered state after isBegun cib
    (Laws.AdmissionRegistry.itemApart_of_admit admitted Laws.Step.envelope?_some cib element loop looped) entry formed
    member frame ran

/-- `Proofs.Step.registered_countersEntered`'s instance completion and termination on an admitted program under
`cibLocals`. -/
theorem registered_countersEnteredOnEnd {ctx : Ctx} (admitted : AdmissionRegistry.admit ctx.program = none)
    {body : OccurrenceId} {occurrence : Occurrence} {state after : State}
    (formed : Laws.State.WellFormed ctx.program state) (stands : occurrence.scope ∈ Laws.State.scopeIds state)
    (cib : ctx.program.options.multiInstanceCounters = .cibLocals)
    (ran : (∃ writes, Registry.hooks.instanceCompleted ctx body occurrence writes .counted state = .ok after) ∨
      Registry.hooks.instanceEnded ctx body occurrence state = .ok after) :
    Laws.MultiInstance.SlotsCounted state after :=
  Proofs.Step.registered_countersEntered.2 ctx body occurrence state after formed stands cib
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
    ∃ new, Laws.State.Queues state after new ∧
      (∀ queued ∈ new, ∀ id leave outputs rule, queued = .complete id leave outputs rule →
        ∃ writes, outputs = .values writes) ∧
      ∀ queued ∈ new, ∀ writes value, (name, value) ∈ writes →
      ((∃ id leave rule, queued = .complete id leave (.values writes) rule) ∨
        ∃ scope rule, queued = .write scope writes rule) →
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
    (ran : Registry.hooks.instanceCompleted ctx body occurrence writes .counted state = .ok after) :
    ∃ new, Laws.State.Queues state after new ∧ ∀ id leave outputs rule, Signal.complete id leave outputs rule ∈ new →
      ∃ written, outputs = .values written ∧ ∀ value, (name, value) ∈ written →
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
    {state after : State} {carried : Bool} (queries : Proofs.Compensation.StepQueries Registry.hooks ctx)
    (outside : origin.host = none) (ran : Registry.hooks.raise ctx .cancel origin state = .ok (after, carried)) :
    (∀ token ∈ Laws.State.allQueuedTokens after, token ∈ Laws.State.allQueuedTokens state) ∧
      ∃ scope leave element at_ flows,
        Laws.State.Queues state after [.compensate scope none
          { processInstanceId := state.instanceOf origin.scope, element := origin.element, activation := origin.activation
            role := origin.role }
          leave (some (.occur element at_ flows))] ∧ Proofs.Compensation.CancelBoundary ctx.program element flows :=
  Proofs.Compensation.registered_cancelCompensatesFirst.2 ctx origin state after carried queries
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

/-! ## What the order checks call sure, over a state

The theorems of `Proofs.Concurrency.SureRemoval` on an admitted program, read off the checks' own answers through
`Laws.AdmissionRegistry.grounded_of_admit`. **They stay conditional**: `StandsOnItsWay`, where the occurrences of the state
stand, is a premise of each composition, since no proof gives it of a reached state
(`docs/kernel/k5b/README.md`, "Open premise of the sure-removal theorems"). -/

/-- `Proofs.Concurrency.SureRemoval.cleared_every` for a removal `removesEvery` says reaches every occurrence of `element`. -/
theorem cleared_every_of_admit {program : Program} (admitted : AdmissionRegistry.admit program = none) {s : State}
    (formed : Laws.State.WellFormed program s) (stands : Proofs.Concurrency.SureRemoval.StandsOnItsWay program s)
    {visit : Laws.Flow.Visit} {withdrawal : Admission.Flow.Withdrawal} {element : Element}
    (found : program.element? element.header.id = some element)
    (listed : withdrawal ∈ Admission.Flow.Occurrences.firstWithdrawals (AdmissionRegistry.reading program) program
      (Laws.Admission.Flow.ofLaw visit))
    (removes : Admission.Flow.Occurrences.removesEvery (AdmissionRegistry.reading program) program withdrawal element = true)
    {root : ElementId} (rooted : withdrawal.root = some root) (other : element.header.id ≠ root) {anchor : ScopeOccurrence}
    (member : anchor ∈ s.scopes) (named : anchor.element = some root)
    (entered : Proofs.Concurrency.SureRemoval.Entered s anchor)
    (outermost : withdrawal.inclusive = true → ∀ up ∈ s.scopes, anchor.parent = some up.id → up.element ≠ some root)
    (le : Issue → Issue → Bool) (keep : List OccurrenceId) :
    ∀ occurrence ∈ (s.clearInside le anchor.id keep).occurrences, occurrence.begun = true →
      occurrence.element = element.header.id → occurrence.id ∈ keep :=
  Proofs.Concurrency.SureRemoval.cleared_every (region := Laws.Admission.Flow.regionOf withdrawal) formed stands found rooted
    (Laws.Admission.Flow.removesEvery_sound (Laws.Admission.Flow.references_resolve
      (Laws.AdmissionRegistry.references_of_admit admitted))
      (Laws.AdmissionRegistry.grounded_of_admit admitted fun _ _ _ _ typed => Laws.Step.scope?_header typed)
      (Laws.IL.element?_mem found) listed removes).2
    other member named entered outermost le keep

/-- `Proofs.Concurrency.SureRemoval.left_every` for a removal `removesEvery` says reaches every occurrence of `element`. -/
theorem left_every_of_admit {program : Program} (admitted : AdmissionRegistry.admit program = none) {s : State}
    (formed : Laws.State.WellFormed program s) (stands : Proofs.Concurrency.SureRemoval.StandsOnItsWay program s)
    {visit : Laws.Flow.Visit} {withdrawal : Admission.Flow.Withdrawal} {element : Element}
    (found : program.element? element.header.id = some element)
    (listed : withdrawal ∈ Admission.Flow.Occurrences.firstWithdrawals (AdmissionRegistry.reading program) program
      (Laws.Admission.Flow.ofLaw visit))
    (removes : Admission.Flow.Occurrences.removesEvery (AdmissionRegistry.reading program) program withdrawal element = true)
    {root : ElementId} (rooted : withdrawal.root = some root) (other : element.header.id ≠ root) {anchor : ScopeOccurrence}
    (member : anchor ∈ s.scopes) (named : anchor.element = some root)
    (entered : Proofs.Concurrency.SureRemoval.Entered s anchor)
    (outermost : withdrawal.inclusive = true → ∀ up ∈ s.scopes, anchor.parent = some up.id → up.element ≠ some root)
    (le : Issue → Issue → Bool) :
    ∀ occurrence ∈ (s.leaveScope le anchor.id).occurrences, occurrence.begun = true →
      occurrence.element ≠ element.header.id :=
  Proofs.Concurrency.SureRemoval.left_every (region := Laws.Admission.Flow.regionOf withdrawal) formed stands found rooted
    (Laws.Admission.Flow.removesEvery_sound (Laws.Admission.Flow.references_resolve
      (Laws.AdmissionRegistry.references_of_admit admitted))
      (Laws.AdmissionRegistry.grounded_of_admit admitted fun _ _ _ _ typed => Laws.Step.scope?_header typed)
      (Laws.IL.element?_mem found) listed removes).2
    other member named entered outermost le

/-- `Proofs.Concurrency.SureRemoval.holder_waits` for a holder `lasting` names around `element`. -/
theorem holder_waits_of_admit {program : Program} (admitted : AdmissionRegistry.admit program = none) {s : State}
    (formed : Laws.State.WellFormed program s) (stands : Proofs.Concurrency.SureRemoval.StandsOnItsWay program s)
    {occurrence : Occurrence} (standing : occurrence ∈ s.occurrences) (begun : occurrence.begun = true) {element : Element}
    (found : program.element? occurrence.element = some element) {shared : List ElementId} {outer : ElementId}
    (listed : outer ∈ Admission.Flow.Occurrences.lasting (AdmissionRegistry.reading program) program (some element) shared)
    (other : occurrence.element ≠ outer) {entry : ScopeOccurrence} (member : entry ∈ s.scopes)
    (named : entry.element = some outer) (entered : Proofs.Concurrency.SureRemoval.Entered s entry) :
    s.idle entry.id = false := by
  obtain ⟨_, holder, same, lasts⟩ := Laws.Admission.Flow.lasting_sound (Laws.Admission.Flow.references_resolve
    (Laws.AdmissionRegistry.references_of_admit admitted))
    (Laws.AdmissionRegistry.grounded_of_admit admitted fun _ _ _ _ typed => Laws.Step.scope?_header typed) listed
  cases same
  exact Proofs.Concurrency.SureRemoval.holder_waits formed stands standing begun found (lasts (Laws.IL.element?_mem found))
    other member named entered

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

/-! ## `Laws.Admission.Flow.Grounded`, from `Laws.AdmissionRegistry.grounded_of_admit`

What the closure walk's coverage reads of a program, its shape fact from `Laws.Step.scope?_header`. -/

/-- `Laws.AdmissionRegistry.apart_of_admit` on an admitted program: the order-invariance premise of
`Proofs.Concurrency.SchedulesAgree` (`Laws.Flow.Apart`) asks nothing admission has not settled. -/
theorem apart_of_admit {program : Program} (admitted : AdmissionRegistry.admit program = none)
    (scheduled : program.options.branchSchedule = .orderInvariant) : Laws.Flow.Apart program :=
  Laws.AdmissionRegistry.apart_of_admit admitted
    (Laws.AdmissionRegistry.grounded_of_admit admitted fun _ _ _ _ typed => Laws.Step.scope?_header typed) scheduled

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

/-! ## `Laws.State.Unmarked`, from `Laws.AdmissionRegistry.unmarked_of_admit`

Root decision OD-1 (2026-12-09): under `orderInvariant` an admitted program carries no mark no job stands for, so
neither a failure nor an issuer meets a transaction boundary inside an input, whatever the order of its units (T53). -/

/-- `Laws.Step.deferred_unmarked` on an admitted `orderInvariant` program. -/
theorem deferred_of_admit {program : Program} (admitted : AdmissionRegistry.admit program = none)
    (invariant : program.options.branchSchedule = .orderInvariant) (state : State) (outcome : Outcome) :
    Step.deferred program state outcome = outcome :=
  Laws.Step.deferred_unmarked (Laws.AdmissionRegistry.unmarked_of_admit admitted invariant Laws.Step.marks_of_event) state outcome

/-- `Laws.Hooks.recordedIssuer_unmarked` on an admitted `orderInvariant` program. -/
theorem recordedIssuer_of_admit {ctx : Ctx} (admitted : AdmissionRegistry.admit ctx.program = none)
    (invariant : ctx.program.options.branchSchedule = .orderInvariant) (state : State) (key : OccurrenceKey) :
    ctx.recordedIssuer state (behind ctx.program key) = .ok ctx.issuer :=
  Laws.Hooks.recordedIssuer_unmarked (Laws.AdmissionRegistry.unmarked_of_admit admitted invariant Laws.Step.marks_of_event) state key

/-! ## `Laws.IL.IncomingEnds`, from `Laws.AdmissionRegistry.incomingEnds_of_admit`

The model premise of a join round's turns: a flow a gateway lists as incoming leads to it, so a firing takes no arrival of
another join slot (DC16). -/

/-- `Proofs.Step.reaches_ready_in_turn` on an admitted program. -/
theorem reaches_ready_in_turn {ctx : Ctx} (admitted : AdmissionRegistry.admit ctx.program = none) {d d' : Option UnitKey}
    {log log' : Step.RunLog} {start state mid : State} {slots earlier later : List SlotKey} {slot : SlotKey}
    {keys : List UnitKey} (reach : Proofs.Concurrency.Reaches Registry.hooks ctx d log start d' log' state)
    (holds : Laws.State.WellFormed ctx.program start) (between : Laws.Step.Between start) (drained : Laws.Step.Drained start)
    (ready : Step.readyJoins Registry.hooks ctx state = .ok slots) (split : slots = earlier ++ slot :: later)
    (ran : Proofs.Concurrency.fireRound Registry.hooks ctx earlier state = .ok (keys, mid)) :
    ∃ found, Step.offerSlot Registry.hooks ctx mid slot = .ok (some found) :=
  Proofs.Step.reaches_ready_in_turn (Laws.AdmissionRegistry.incomingEnds_of_admit admitted) reach holds between drained
    ready split ran

/-- `Proofs.Step.registered_unrefused` on an admitted program, of the loop `Step.step` runs. -/
theorem loop_unrefused {program : Program} (admitted : AdmissionRegistry.admit program = none) {input : Input}
    {start : State} (opens : Proofs.Concurrency.OpensAttempt Registry.hooks program input start) :
    Proofs.Concurrency.LoopUnrefused Registry.hooks program input start :=
  (Proofs.Step.registered_unrefused (Laws.AdmissionRegistry.incomingEnds_of_admit admitted) opens).2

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

/-! ## The premise check's seeds

A marked premise one composition supplies, one no composition supplies and one a composition proves at its own
instance (`trivial`) instead of applying a discharge, a theorem under the seed cone that a composition applies, one that
nothing applies and one listed as a law with no consumer, a listed law that does not exist, and a composition that
passes its premise on: each finding is reported, and what passes is not. A seed root
that marks nothing fails. -/

namespace KernelPremiseSeed

/-- A cross-cone premise (guard 15) that a composition supplies. -/
def Supplied : Prop := True

/-- A cross-cone premise (guard 15) that no composition supplies. -/
def Unsupplied : Prop := True

theorem takesSupplied (_premise : Supplied) : True := trivial

theorem takesUnsupplied (_premise : Unsupplied) : True := trivial

theorem Cone.supplied_of_admit : Supplied := trivial

theorem Cone.stray_of_admit : Unsupplied := trivial

theorem Cone.law_of_admit : True := trivial

theorem Compositions.composed : True := takesSupplied Cone.supplied_of_admit

theorem Compositions.passing (premise : Supplied) : True := takesSupplied premise

/-- A cross-cone premise (guard 15) that a composition proves at its own instance instead of applying a discharge. -/
def LocallySupplied : Prop := True

theorem takesLocallySupplied (_premise : LocallySupplied) : True := trivial

theorem Compositions.atOwnInstance : True := takesLocallySupplied trivial

end KernelPremiseSeed

/--
error: KernelPremiseSeed.Compositions.atOwnInstance: supplies no marked premise and applies nothing under KernelPremiseSeed.Cone
---
error: KernelPremiseSeed.Compositions.passing: supplies no marked premise and applies nothing under KernelPremiseSeed.Cone
---
error: KernelPremiseSeed.Cone.missing: listed as a law with no consumer, but it is no unapplied theorem under KernelPremiseSeed.Cone
---
error: KernelPremiseSeed.Cone.stray_of_admit: proved across the cone, applied by no proof and composed by none
---
error: KernelPremiseSeed.LocallySupplied: a cross-cone premise that no composition supplies
---
error: KernelPremiseSeed.Unsupplied: a cross-cone premise that no composition supplies
-/
#guard_msgs (ordering := sorted) in
#premises KernelPremiseSeed KernelPremiseSeed.Cone KernelPremiseSeed.Compositions law_of_admit missing

/-- error: KernelPremiseSeedEmpty: marks no cross-cone premise, so the check checks nothing -/
#guard_msgs in
#premises KernelPremiseSeedEmpty KernelPremiseSeedEmpty.Cone KernelPremiseSeedEmpty.Compositions

/-! ## The mirror check's seeds

A classifier that marks a constructor whose dispatch alternative applies no marker and misses one whose alternative
applies it, and a classifier with no match at all: each finding is reported, and the agreeing constructor is not. -/

namespace KernelMirrorSeed

inductive Kind where
  | waiting | plain | opening

def opens (_ : Kind) : Nat := 0

def dispatch : Kind → Nat
  | .waiting => opens .waiting
  | .plain => 1
  | .opening => opens .opening

def classify : Kind → Bool
  | .waiting => true
  | .plain => true
  | .opening => false

def unmatched (_ : Kind) : Bool := true

end KernelMirrorSeed

/--
error: KernelMirrorSeed.Kind.opening: KernelMirrorSeed.classify says false, but KernelMirrorSeed.dispatch applies KernelMirrorSeed.opens there
---
error: KernelMirrorSeed.Kind.plain: KernelMirrorSeed.classify says true, but KernelMirrorSeed.dispatch does not apply KernelMirrorSeed.opens there
-/
#guard_msgs (ordering := sorted) in
#mirrors KernelMirrorSeed.classify KernelMirrorSeed.dispatch KernelMirrorSeed.opens KernelMirrorSeed.Kind

/--
error: KernelMirrorSeed.Kind.opening: no alternative of KernelMirrorSeed.unmatched names it
---
error: KernelMirrorSeed.Kind.plain: no alternative of KernelMirrorSeed.unmatched names it
---
error: KernelMirrorSeed.Kind.waiting: no alternative of KernelMirrorSeed.unmatched names it
-/
#guard_msgs (ordering := sorted) in
#mirrors KernelMirrorSeed.unmatched KernelMirrorSeed.dispatch KernelMirrorSeed.opens KernelMirrorSeed.Kind

#compositions KernelCompositions
  registered_placed registered_placedAtStart registered_placedInPopulation registered_calledIdentityUnique
  registered_runsFormed registered_runsFormedAtStart registered_runsFormedInPopulation registered_runsShaped
  registered_beginOrder
  registered_countersEnteredOnArrival registered_countersEnteredOnEnd
  registered_collectsOnBodyCompletion registered_collectsOnInstanceCompletion
  registered_cancelRaised registered_exclusiveArrival registered_callInstallsSnapshot registered_returnContinuesCaller
  removes_of_run cleared_every_of_admit left_every_of_admit holder_waits_of_admit
  declaredIn_admitted apart_of_admit
  refOccurrences_complete candidates_complete itemDetail?_none_scan itemDetail?_isSome_scan itemDetail?_eq_scan
  deferred_of_admit recordedIssuer_of_admit reaches_ready_in_turn loop_unrefused

-- The laws under `Laws.AdmissionRegistry` that no proof takes as a premise: each holds of every admitted program and is
-- stated for itself.
#premises Kernel Kernel.Laws.AdmissionRegistry KernelCompositions
  ancestors_settled_of_admit checkedWalk_sound_admitted checkedWalk_exposed_sound_admitted
  calledStart_of_admit effectHostMarked_of_admit eventSubProcessesHeld_of_admit markedStart_of_admit standards_of_admit
  reaches_settled_of_admit stagesInstances_or_effectHost_of_admit

-- DC18's waiting-Task clause is read under `Laws.Work.Waits` (`Kernel.Laws.Step.WaitingTask`), below the cone of
-- `Feature.Work`, whose arrival opens the item a Task waits on (`openWork`).
#mirrors Kernel.Laws.Work.Waits Kernel.Feature.Work.behaveActivity Kernel.Feature.Work.openWork Kernel.Work
