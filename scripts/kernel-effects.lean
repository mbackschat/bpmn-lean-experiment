import Lean

/-!
Guards 17 and 18 of the [kernel architecture](../docs/kernel/ARCHITECTURE-SPEC.md#guardrails-against-degradation),
read from the built environment because who calls what and which state field a structure update writes are only
visible after elaboration; guard 19, field liveness, is [its own scan](kernel-liveness.lean), and KD8's proof estate
(pairwise statements, ghost premises) [another](kernel-proof-estate.lean). The dispatch guards see matches and miss
effects: nine completers passed guards 1 and 2 (hence guard 17), so this scan reads calls and writes rather than
matches.

- One writer per effect (17): one writer per `Token` case, flow tokens emitted only by `Feature.Flow`, deferred begins
  stacked only by `Feature.MultiInstance` and deferred actions (`Token.deferred`) built by no executable module but the
  one defining `Token` until a producer is built (R-15, `unbuiltConstructors` below); variables are written only by `Feature.Data`; occurrences and activations are created and removed only by `Step` and `State`; the completion pipeline's hooks are
  called only by `Step`, and the begin pipeline's and the join offer's only by `Step`, `Step.Begin` and `Step.Offer`; each `Token` case is built by its one
  writer declaration (`tokenWriters`), and a held occurrence's Ready entry by `State.hold` alone (`declarationWriters`);
  a called instance's identifier is spelled only by the commit, publication and the readers of committed names (KD5). A
  rule that sees no permitted caller fails, so a renamed primitive cannot read as clean.
- One writer owner per summarized field (DC29, K0.12's coherence-laws group): a content field an index summarizes is
  written only by the State layer and `Step`, whose owner primitives keep the index (`Kernel.State.Summarized` for the
  ones features change), so a feature inherits each index's coherence and adds no coherence proof. A structure update of
  `State`, `FeatureSlots` or `Compensations` writes a field it does not re-project; replacing a field that holds one of
  those structures by anything but an update of it writes every field below.
- Fan-out (18): match sites per guarded type, codecs excluded, against `budgets` below; a guarded type, as the owners
  table of [the dispatch guard](kernel-dispatch.lean) lists it, with no budget fails; a new mechanism that needs
  another site changes the seam, not the budget, and the budget moves only by owner decision. A site is one matcher
  that destructures the type, counted once per source declaration however many copies the compiler makes of it (#101);
  a derived instance's match is a site (the JUEL budgets count their derived `Repr`).
- The spine (KD7 and DC20 of [the rewrite-2 proposal](../docs/REWRITE-2-PROPOSAL.md)): a `Spine` node is built only by
  `Spine.push`, so its cached depth and fingerprint are its path's by the laws of `push` alone; and the key-order
  contract: each comparator in `orderContracts` reads its key's fixed-size cached fields, in the listed order, before any
  variable-length component, and reads one of those last, so the full path decides. A `DecidableEq`, `Ord` or `BEq`
  instance of a type holding a `Spine` must reach a contracted comparator, so a new key type cannot skip the contract.
- The run log (KD7, DC4 of [the rewrite-2 proposal](../docs/REWRITE-2-PROPOSAL.md)): its position is read only through
  its one reader, which only the token order and the commit call, and its positions only by its reader and writer, so
  no unit's body reads when another ran. No iteration-order read of a unit-keyed map: an operation that reads a map's
  iteration order, which is its key order and no order of entry, applied at the unit key, only in the choices that break
  every tie by the key itself, the commit's sort by position then key, and the queued tokens' multiset view.
- Raw flags (KD7, T4b D3 of [the rewrite-2 proposal](../docs/REWRITE-2-PROPOSAL.md)): only `Feature.Scopes.eventStart`
  and `Admission.Scopes.eventSubProcess?` bind an Event Sub-Process's declared interrupting flag, in a definition's body,
  a statement or a constructor, in `Laws` and `Proofs` as in admission and runtime; besides them only their laws, the
  codecs and `Laws.Flow.Interrupts`, while a theorem equates it with an owner's reading. A law that bound the flag
  itself skipped the Compensation exemption admission applies, so the two disagreed.

Usage, after `./scripts/lake.sh build Kernel kernelRun`: `./scripts/lake.sh run scripts/kernel-effects.lean`.
Prints one line per finding and exits 1 when it prints any. `--self-test` elaborates the fixture below with violations
seeded (guard 23) and exits 0 only when each is reported, and when a scan of an environment with no kernel fails.
-/

open Lean Meta

namespace KernelEffects

structure CallRule where
  primitive : Name
  writers : List Name
  label : String

/-- The effect primitives and the modules that may call them; the module defining one may always call it. -/
def callRules : List CallRule :=
  let flow := [`Kernel.Feature.Flow]
  let data := [`Kernel.Feature.Data]
  let lifecycle := [`Kernel.Step, `Kernel.State]
  let tokens := "flow tokens are emitted only by Flow"
  let variables := "variables are written only by Data"
  let occurrences := "occurrences are created and removed only by Step and State"
  -- KD5: a pending name is spelled only where its activations are numbered (the commit) or once they are: publication
  -- and the readers of an input's committed names; `Hooks` also spells the prospective identifier (`Ctx.nameText`).
  let spellers := [`Kernel.Step.Commit, `Kernel.Publish, `Kernel.Host, `Kernel.Run, `Kernel.Population, `Kernel.Hooks,
    `Kernel.Step.Inputs, `Kernel.Feature.Correlation, `Kernel.State]
  let spelling := "a called instance's identifier is spelled only at commit, in publication and by readers of committed names"
  -- KD5: a body reads a pending activation's number only through `Hooks`' prospective identifier, and only where it is
  -- exact: the Call's identity bound, which asks for the number where `numbersExact` and leaves the name to the commit's
  -- `boundIdentities` elsewhere, and `declarationDepthFirst`'s receiver order.
  let prospective := "a pending activation's number is read only by the Call's identity bound and the receiver order"
  [ ⟨`Kernel.State.emit, flow, tokens⟩,
    ⟨`Kernel.State.deferBegins, [`Kernel.Feature.MultiInstance], "deferred begins are stacked only by MultiInstance"⟩,
    -- Data writes through `setVariableAs`, which State's own `setVariable` and `setUnoffered` serve.
    ⟨`Kernel.State.setVariableAs, data, variables⟩,
    ⟨`Kernel.State.setVariable, data ++ [`Kernel.State], variables⟩,
    ⟨`Kernel.State.setUnoffered, data ++ [`Kernel.State], variables⟩,
    ⟨`Kernel.State.beginOccurrence, lifecycle, occurrences⟩,
    ⟨`Kernel.State.startReserved, lifecycle, occurrences⟩,
    ⟨`Kernel.State.reserve, lifecycle, occurrences⟩,
    ⟨`Kernel.State.removeOccurrence, lifecycle, occurrences⟩,
    ⟨`Kernel.State.cancelOccurrence, lifecycle, occurrences⟩,
    ⟨`Kernel.State.activate, lifecycle, occurrences⟩,
    ⟨`Kernel.Step.complete, [`Kernel.Step], "an Activity completes only through Step's one pipeline"⟩,
    ⟨`Kernel.InstanceName.textWith, spellers, spelling⟩,
    ⟨`Kernel.InstanceName.text, spellers, spelling⟩,
    ⟨`Kernel.State.calledInstanceId, spellers, spelling⟩,
    ⟨`Kernel.State.pendingNumber, [], prospective⟩,
    ⟨`Kernel.State.numberCeiling, [], prospective⟩,
    ⟨`Kernel.Ctx.provisional, [], prospective⟩,
    ⟨`Kernel.Ctx.nameText, [`Kernel.Feature.Propagation.Throws], prospective⟩,
    ⟨`Kernel.Ctx.nameFits, [`Kernel.Feature.Work.Call], prospective⟩ ]

/-- The Step family, the only modules that call `pipelineHooks` (guard 17): `Kernel.Step`, its begin pipeline
`Kernel.Step.Begin` and its join offer `Kernel.Step.Offer`, which offers a parked arrival to its join through
`Hooks.arriveGateway`. Named, not a prefix: no other Step submodule calls a pipeline hook. -/
def pipelineCallers : List Name := [`Kernel.Step, `Kernel.Step.Begin, `Kernel.Step.Offer]

/-- The hooks of the completion and begin pipelines, the join offer, idle completion and the lifecycle notifications,
which only `pipelineCallers` call: a module calling a begin stage would be a second begin pipeline. Each must have a
caller there, so a renamed hook fails rather than leaving its rule empty. -/
def pipelineHooks : List Name :=
  [`Kernel.Hooks.leave, `Kernel.Hooks.writeOutputs, `Kernel.Hooks.completed, `Kernel.Hooks.outflow,
   `Kernel.Hooks.instanceCompleted, `Kernel.Hooks.instanceEnded, `Kernel.Hooks.handlerCompleted,
   `Kernel.Hooks.handlerEnded, `Kernel.Hooks.completeScope,
   `Kernel.Hooks.completeCall, `Kernel.Hooks.completeBody, `Kernel.Hooks.cancelled, `Kernel.Hooks.written] ++
  [`arriveStart, `startValues, `enterActivity, `behaveActivity, `enterBody, `behaveBody, `enterSubProcess,
   `behaveSubProcess, `enterEvent, `openCatch, `behaveCatch, `arriveThrow, `arriveLink, `opensArms, `openBegun,
   `openTimers, `evaluateBegun, `evaluateTaken, `openRoot, `listen, `take, `arriveGateway].map (`Kernel.Hooks ++ ·)

/-- Each `Token` case with the one declaration that builds it (guard 17): flow tokens by `State.emit`, which only
`Feature.Flow` calls, deferred begins by `State.deferBegins`, which only `Feature.MultiInstance` calls. A constructor
applied anywhere else, the defining module's hand-written declarations included, is a second writer; the auxiliary
declarations the compiler makes for the constructor are none. A constructor its writer does not apply fails. -/
def tokenWriters : List (Name × Name) :=
  [(`Kernel.Token.flow, `Kernel.State.emit), (`Kernel.Token.begin, `Kernel.State.deferBegins)]

/-- Ruled fields with the one declaration that may write them by a structure update (guard 17, PD2): a held
occurrence's Ready entry only by `State.hold` (in `Kernel.Hooks`), so the micro-step's Ready list names exactly the
occurrences it holds. Emptying the field (`[]`, as a fresh draft does) adds no entry and is no write of it. -/
def declarationWriters : List (Name × List Name) := [(`Kernel.Draft.ready, [`Kernel.State.hold])]

/-- Constructors no executable module applies until their producer is built, each with its rule (guard 17): only the
module defining the type may name one, where its derived instances do. A constructor missing from the environment fails,
so a renamed one cannot leave its rule empty. -/
def unbuiltConstructors : List (Name × String) :=
  [(`Kernel.Token.deferred, "deferred actions are queued by none until one is built (R-15)")]

/-- The structures whose fields a structure update is read for, `State` first: a written field is named by its
structure, as `Kernel.FeatureSlots.parkedMap`. -/
def ruledStructures : List Name := [`Kernel.State, `Kernel.FeatureSlots, `Kernel.Compensations, `Kernel.Draft]

/-- The content fields a DC21 or DC29 index summarizes ([the field table](../Kernel/Laws/State/Fields.lean)):
`busyCount` and `idleRanked` the tokens, open items, occurrences, scope occurrences, parked arrivals and held
occurrences, `tokenQueue` the queued tokens, the running-context index `Compensations.holders` the compensation runs,
and the offer index `State.offerRounds` the transitions. Each has one writer owner, the State layer with `Step`. -/
def summarizedFields : List Name :=
  [`Kernel.State.queuedTokens, `Kernel.State.batchTokens, `Kernel.State.openItems, `Kernel.State.occurrenceMap,
   `Kernel.State.scopeMap, `Kernel.FeatureSlots.parkedMap, `Kernel.FeatureSlots.heldMap, `Kernel.Compensations.runMap,
   `Kernel.State.transitions]

/-- The ruled fields, and the modules that may write them through a structure update. The owner, attachment and element
indexes (DC21) are written only beside the scope occurrences and open items they index, by the State layer's owner primitives and
the commit's renaming; the reach index beside the tokens, items, scope occurrences and slots it counts, also by the commit,
the resume index beside the compensation runs, by the State layer alone, the offer index beside the transitions, by
`Step`'s journal and commit, and the reach reports beside the reach entries and occurrence records they report, by the State
layer, emptied by the commit. -/
def fieldWriters : List (Name × List Name) :=
  let lifecycle := [`Kernel.State, `Kernel.Step]
  summarizedFields.map (·, lifecycle) ++
  [(`Kernel.State.activations, lifecycle), (`Kernel.State.variables, [`Kernel.State]), (`Kernel.State.writes, lifecycle),
   (`Kernel.State.handledError, [`Kernel.State]), (`Kernel.State.interrupted, [`Kernel.State]),
   (`Kernel.State.draft, [`Kernel.State, `Kernel.Step, `Kernel.Hooks]), (`Kernel.State.owners, [`Kernel.State]),
   (`Kernel.State.attached, [`Kernel.State]), (`Kernel.State.elements, [`Kernel.State]),
   (`Kernel.State.reachIn, lifecycle), (`Kernel.Compensations.resumes, [`Kernel.State]),
   (`Kernel.State.offerRounds, lifecycle), (`Kernel.State.reporting, lifecycle)]

/-- Maximum match sites per guarded type across the kernel, codecs excluded (guard 18). Values measured 2026-11-08 on
the mid-rewrite tree; the owner sets them once the W0.1 shape lands, and only by owner decision after. Every guarded
type of the dispatch guard's owners table has one (`guardedTypes`). -/
def budgets : List (Name × Nat) := [
  (`Kernel.Element, 13), (`Kernel.EventRole, 7), (`Kernel.Input, 3), (`Kernel.Signal, 3),
  (`Kernel.Continuation, 4), (`Kernel.Raised, 9), (`Kernel.OpenKind, 2), (`Kernel.Trigger, 11),
  (`Kernel.Work, 11), (`Kernel.GatewayKind, 4), (`Kernel.ScopeKind, 7), (`Kernel.Throw, 4),
  (`Kernel.MultiInstanceMode, 4),
  (`Kernel.ActivationRole, 11), -- owner decision 2026-12-09 (O-J-3): the sites measured when it became guarded, its laws and proofs included
  (`Kernel.Population.Command, 2), -- owner decision 2026-12-09 (O-J-5): the sites measured when it became guarded
  (`Kernel.Closing, 3), -- `Closing.input`, `Closing.deadlineMs` and `Run.closingJson`, the sites it was guarded with
  (`Kernel.JobPhase, 5), -- owner decision 2026-12-11: the sites measured when it became guarded
  (`Kernel.Token, 4), -- owner decision 2026-12-11: the sites measured when it became guarded
  (`Kernel.DeferredAction, 1), -- root decision 2026-12-17: the sites measured when it became guarded
  (`Kernel.Outputs, 1), -- R-18 (2026-12-18): `Step.resolveOutputs`, the one site when it became guarded
  (`Kernel.VariableOp, 1), -- root decision 2026-12-19 (R-48, R-67, audit F5): `Feature.Data.applyOp`, the one site when it became guarded
  (`Kernel.ItemSite, 6), -- owner decision 2026-12-11: the sites measured when it became guarded
  (`Kernel.InstanceStatus, 2), -- root decision 2026-12-17: the sites measured when it became guarded
  (`Kernel.Iteration, 4), -- root decision 2026-12-17: the sites measured when it became guarded
  (`Kernel.Resume, 2), -- root decision 2026-12-17: the sites measured when it became guarded
  (`Kernel.WriteSource, 2), -- root decision 2026-12-17: the sites measured when it became guarded
  (`Kernel.ScopeName, 2), -- root decision 2026-12-17: the sites measured when it became guarded
  (`Kernel.Halt, 3), -- root decision 2026-12-17: the sites measured when it became guarded
  -- root decision 2026-12-19 (#388): no site outside the codecs when its missing budget was found; the host request
  -- loop's site in `Step` (docs/PLAN.md, "Host-evaluated values inside a transition") moves it by owner decision.
  (`Kernel.HostRequest, 0),
  (`Kernel.TakeOrder, 1), -- owner decision 2026-12-12: the sites measured when it became guarded
  (`Kernel.BranchSchedule, 35), -- owner decision 2026-12-12: the sites measured when it became guarded
  -- The JUEL types (M2), measured 2026-11-10; each is its TypeScript budget plus the derived `Repr` instance that
  -- `Expression`'s derived `Repr` requires.
  (`Kernel.JuelNode, 3), -- Admission.Data.juelNode, Feature.Data.Juel.visit, Repr
  (`Kernel.JuelBinary, 3), -- Admission.Data.juelOperator, Feature.Data.Juel.operate, Repr (2026-11-10: guard 2's owner clause)
  (`Kernel.JuelUnary, 2), -- Feature.Data.Juel.unary, Repr
  (`Kernel.JuelCall, 3), -- Admission.Data.juelCall, Feature.Data.Juel.methodCall, Repr
  (`Kernel.JuelMethod, 5), -- the String, List and Map methods, JuelMethod.admits, Repr
  (`Kernel.Feature.Data.Juel.JVal, 22)] -- owner decision 2026-11-17: the sites measured once its catch-alls were gone

structure Uses where
  constants : NameSet := {}
  projections : Std.HashSet (Name × Nat) := {}
  writtenFields : NameSet := {}
  /-- Fields of `declarationWriters` a constructor application sets to the empty list. -/
  emptiedFields : NameSet := {}

/-- A ruled structure, its fields and, per field, the ruled structure the field holds, if any. -/
structure Ruled where
  name : Name
  fields : Array Name
  holds : Array (Option Name)

/-- Every field below a field holding the ruled structure `held`, at any depth. -/
partial def fieldsBelow (ruled : Array Ruled) (held : Name) : List Name :=
  match ruled.find? (·.name == held) with
  | none => []
  | some structure_ => (structure_.fields.zip structure_.holds).toList.flatMap fun (field, inner) =>
    (held ++ field) :: (inner.map (fieldsBelow ruled ·)).getD []

/-- Whether `value`, past its `let`s and metadata, applies the constructor of `name`. -/
partial def buildsStructure (name : Name) : Expr → Bool
  | .letE _ _ _ body _ | .mdata _ body => buildsStructure name body
  | value => value.getAppFn.isConstOf (name ++ `mk)

/-- What a value references: constants, `.proj` projections, and the ruled fields a constructor application of a ruled
structure replaces. A structure update elaborates to the constructor with every kept field re-projected from the
source, so a field whose argument is not a projection of its own index is a written field; a field holding a ruled
structure is updated field by field when its argument builds that structure, and replaced whole, with every field
below it, otherwise. -/
partial def collect (ruled : Array Ruled) (root : Expr) : Uses := Id.run do
  let mut uses : Uses := {}
  let mut visited : Std.HashSet Expr := {}
  let mut stack := [root]
  while !stack.isEmpty do
    let expr := stack.head!
    stack := stack.tail!
    if visited.contains expr then continue
    visited := visited.insert expr
    match expr with
    | .const name _ => uses := { uses with constants := uses.constants.insert name }
    | .proj owner index body =>
      uses := { uses with projections := uses.projections.insert (owner, index) }
      stack := body :: stack
    | .app .. =>
      let function := expr.getAppFn
      let arguments := expr.getAppArgs
      for structure_ in ruled do
        if function.isConstOf (structure_.name ++ `mk) && arguments.size == structure_.fields.size then
          for h : index in [0:arguments.size] do
            let argument := arguments[index]
            let field := structure_.fields[index]!
            let keeps := match argument with
              | .proj _ source _ => source == index
              | _ => argument.getAppFn.isConstOf (structure_.name ++ field)
            let empties := argument.getAppFn.isConstOf ``List.nil &&
              declarationWriters.any (·.1 == structure_.name ++ field)
            if empties then
              uses := { uses with emptiedFields := uses.emptiedFields.insert (structure_.name ++ field) }
            else unless keeps do
              uses := { uses with writtenFields := uses.writtenFields.insert (structure_.name ++ field) }
              if let some held := structure_.holds[index]!.filter (!buildsStructure · argument) then
                for below in fieldsBelow ruled held do
                  uses := { uses with writtenFields := uses.writtenFields.insert below }
      stack := function :: arguments.toList ++ stack
    | .lam _ type body _ | .forallE _ type body _ => stack := type :: body :: stack
    | .letE _ type value body _ => stack := type :: value :: body :: stack
    | .mdata _ body => stack := body :: stack
    | _ => pure ()
  return uses

/-- The discriminant type heads of a matcher, by position. -/
def matcherTypes (matcher : Name) (info : Match.MatcherInfo) : MetaM (List Name) := do
  let constant ← getConstInfo matcher
  forallTelescope constant.type fun xs _ => do
    let start := info.numParams + 1
    let discriminants := (xs.extract start (start + info.numDiscrs)).toList
    let alternatives := xs.extract (start + info.numDiscrs) (start + info.numDiscrs + info.numAlts)
    -- A discriminant every alternative only binds (`| fuel + 1, element =>`) is no site on its type (#101): an
    -- alternative's conclusion applies the motive to its patterns, and a bound one is the alternative's own variable.
    let destructures (index : Nat) : MetaM Bool := alternatives.anyM fun alternative => do
      forallTelescope (← inferType alternative) fun bound conclusion =>
        pure <| match conclusion.getAppArgs[index]? with
          | some pattern => !(pattern.isFVar && bound.contains pattern)
          | none => true
    (discriminants.zipIdx).filterMapM fun (discriminant, index) => do
      if ← destructures index then pure (← whnf (← inferType discriminant)).getAppFn.constName? else pure none

/-- Compiler-generated declarations (recursors and their helpers, match helpers), exempt from the spine, run-log and
keyed-map rules. The names miss a derived instance's functions (`instReprX.repr`), which the
[liveness scan](kernel-liveness.lean) tells by their declaration range. A private declaration's name starts with
`_private`, which `Name.isInternal` alone counts as generated, so it is read without that prefix. A declaration under a
matcher is the match compiler's (its `splitter`, made for the equation lemmas of `Spine.climb` and `Spine.meet`; the
self-test fixture, which imports only `Init`, cannot make one, so the kernel scan is its witness). -/
def isGenerated (env : Environment) (declaration : Name) : Bool :=
  (privateToUserName declaration).isInternal || declaration.hasMacroScopes || isAuxRecursor env declaration ||
    isAuxRecursor env declaration.getPrefix ||
    isNoConfusion env declaration || env.isProjectionFn declaration ||
    (Match.Extension.getMatcherInfo? env declaration).isSome ||
    (Match.Extension.getMatcherInfo? env declaration.getPrefix).isSome ||
    (match declaration with
     | .str _ last => ["sizeOf", "ctorIdx", "toCtorIdx", "injEq", "inj", "sizeOf_spec", "noConfusionType", "ctorElimType"].contains last
     | _ => false)

/-- The source declaration a compiled copy belongs to: `f._sunfold`, `f._unsafe_rec` and the other copies the compiler
adds for a recursive `f` name it with trailing components that start with `_` (#101). -/
partial def sourceOf : Name → Name
  | declaration@(.str parent last) =>
    if last.startsWith "_" && !parent.isAnonymous then sourceOf parent else declaration
  | declaration => declaration

/-- The spine node constructor and the one declaration that may call it (KD7). -/
def spineNode : Name := `Kernel.Spine.node
def spineBuilder : Name := `Kernel.Spine.push

/-- One comparator of the key-order contract: the fixed-size cached reads it makes first, in this order, and the
variable-length reads (the path, or a comparator over it) that may only follow them. -/
structure OrderContract where
  comparator : Name
  cached : List Name
  decisive : List Name

/-- The kernel's key comparators (KD7, DC20). Equality rejects on depth and fingerprint before it compares paths; the
outermost-first order branches on depth before it compares, climbs or meets. -/
def orderContracts : List OrderContract :=
  let depth := `Kernel.Spine.level
  let fingerprint := `Kernel.Spine.fingerprint
  [ ⟨`Kernel.Spine.sameNode, [depth, fingerprint], [`Kernel.Spine.path]⟩,
    ⟨`Kernel.instDecidableEqScopeOccurrenceId, [depth, fingerprint], [`Kernel.ScopeOccurrenceId.segments]⟩,
    ⟨`Kernel.Spine.compareOuter, [depth],
      [`Kernel.Spine.sameNode, `Kernel.Spine.meet, `Kernel.Spine.climb, `Kernel.Spine.stepOrder, `Kernel.Spine.path]⟩,
    ⟨`Kernel.instDecidableEqUnitKey, [depth, fingerprint], [`Kernel.UnitKey.path]⟩,
    ⟨`Kernel.UnitKey.comparePath, [], [`Kernel.UnitKey.path]⟩,
    ⟨`Kernel.UnitKey.compareKeys, [depth, fingerprint], [`Kernel.UnitKey.comparePath]⟩,
    ⟨`Kernel.UnitKey.breadth, [depth], [`Kernel.Spine.outer]⟩ ]

/-- The listed constants in the order a value first reads them: left to right, a function before its arguments, so
the condition of an `if` comes before its branches. -/
partial def firstReads (names : List Name) (root : Expr) : List Name := Id.run do
  let mut seen : Array Name := #[]
  let mut visited : Std.HashSet Expr := {}
  let mut stack := [root]
  while !stack.isEmpty do
    let expr := stack.head!
    stack := stack.tail!
    if visited.contains expr then continue
    visited := visited.insert expr
    match expr with
    | .const name _ => if names.contains name && !seen.contains name then seen := seen.push name
    | .app .. => stack := expr.getAppFn :: expr.getAppArgs.toList ++ stack
    | .lam _ type body _ | .forallE _ type body _ => stack := type :: body :: stack
    | .letE _ type value body _ => stack := type :: value :: body :: stack
    | .mdata _ body | .proj _ _ body => stack := body :: stack
    | _ => pure ()
  return seen.toList

/-- Key-order contract findings for one comparator. -/
def contractFindings (env : Environment) (contract : OrderContract) : List String :=
  match (env.find? contract.comparator).bind (·.value? (allowOpaque := true)) with
  | none => [s!"KD7: {contract.comparator} is not defined, so its key-order contract read nothing"]
  | some value =>
    let reads := firstReads (contract.cached ++ contract.decisive) value
    if reads.take contract.cached.length != contract.cached then
      [s!"KD7 {contract.comparator}: reads {reads}, not its cached fields {contract.cached} first"]
    else if reads.length == contract.cached.length then
      [s!"KD7 {contract.comparator}: reads no variable-length component of {contract.decisive} last"]
    else []

/-- The run log's one reader (KD7, DC4): `reader` is called only by `readers`, and the log structure's fields are read only
by `fieldOwners`, its reader and its writer. -/
structure RunLogRule where
  reader : Name
  readers : List Name
  log : Name
  fieldOwners : List Name

def runLogRule : RunLogRule :=
  ⟨`Kernel.Step.RunLog.runPosition, [`Kernel.Step.orderKey, `Kernel.Step.byRun],
    `Kernel.Step.RunLog, [`Kernel.Step.RunLog.record, `Kernel.Step.RunLog.runPosition]⟩

/-- No iteration-order read of a unit-keyed map (KD7): an operation of `map` applied at the key type `key` that is not
in `orderFree` reads the map's iteration order, which is its key order and no order of entry, so only `owners` may
apply one, each ordering by an explicit key or reading the result as a multiset: the token index's readers
(`State.tokensOf`, `tokensTakeOne`) read one scope occurrence's keys as a set, every reader of the idle reports'
scope occurrences (`idleReportedScopes`) collects them into a set, and the one reader of the parking reports' arrivals
(`parkedReported`) re-reads each from the state, whatever their order (`Step.seededRuns`). -/
structure KeyedMapRule where
  map : Name
  key : Name
  orderFree : List String
  owners : List Name

def keyedMapRule : KeyedMapRule :=
  ⟨`Std.ExtTreeMap, `Kernel.UnitKey,
    ["insert", "insertIfNew", "erase", "get?", "getD", "get!", "get", "getKey?", "contains", "size", "isEmpty", "filter",
      "any", "all", "alter", "modify", "empty", "emptyc"],
    [`Kernel.Step.earliest, `Kernel.Step.latest, `Kernel.Step.firstBreadth, `Kernel.Step.enabledUnits, `Kernel.Step.byRun, `Kernel.State.allTokens,
      `Kernel.Step.TokenQueue.ofQueued, `Kernel.State.tokensOf, `Kernel.tokensTakeOne, `Kernel.idleReportedScopes,
      `Kernel.parkedReported]⟩

/-- The operations of `rule.map` that `root` applies at `rule.key` and that read the map's iteration order. -/
partial def keyedOrderReads (rule : KeyedMapRule) (root : Expr) : NameSet := Id.run do
  let mut reads : NameSet := {}
  let mut visited : Std.HashSet Expr := {}
  let mut stack := [root]
  while !stack.isEmpty do
    let expr := stack.head!
    stack := stack.tail!
    if visited.contains expr then continue
    visited := visited.insert expr
    match expr with
    | .app .. =>
      let function := expr.getAppFn
      let arguments := expr.getAppArgs
      if let .const name _ := function then
        if let .str parent last := name then
          if parent == rule.map && !rule.orderFree.contains last && !last.startsWith "inst" &&
              arguments[0]?.any (·.isConstOf rule.key) then
            reads := reads.insert name
      stack := function :: arguments.toList ++ stack
    | .lam _ type body _ | .forallE _ type body _ => stack := type :: body :: stack
    | .letE _ type value body _ => stack := type :: value :: body :: stack
    | .mdata _ body | .proj _ _ body => stack := body :: stack
    | _ => pure ()
  return reads

structure Config where
  /-- The module a declaration belongs to; the fixture maps by namespace, a real scan by the module table. -/
  moduleOf : Name → Option Name
  budgets : List (Name × Nat)
  /-- The guarded types, each of which must have a budget. -/
  guarded : List Name
  orderContracts : List OrderContract
  unbuilt : List (Name × String) := unbuiltConstructors
  tokenWriters : List (Name × Name) := tokenWriters
  runLog : RunLogRule := runLogRule
  keyedMaps : KeyedMapRule := keyedMapRule
  /-- A real scan requires each guarded type with a nonzero budget to have at least one site, and one with a zero budget
  to exist, so a renamed type empties no budget silently. -/
  requireEveryGuardedType : Bool

def allowedFor (config : Config) (module : Name) (writers : List Name) (primitive : Name) : Bool :=
  config.moduleOf primitive == some module || writers.any (·.isPrefixOf module)

/-- Every executable kernel declaration with a value, across imported and local constants. `Kernel.Laws` and
`Kernel.Proofs` are not executable: a law's example state is no effect. -/
def kernelDeclarations (env : Environment) (config : Config) : Array (Name × Name × ConstantInfo) :=
  env.constants.fold (init := #[]) fun acc declaration info =>
    match config.moduleOf declaration with
    | some module =>
      if (`Kernel).isPrefixOf module && !(`Kernel.Laws).isPrefixOf module && !(`Kernel.Proofs).isPrefixOf module then
        acc.push (declaration, module, info)
      else acc
    | none => acc

structure Report where
  findings : Array String := #[]
  /-- Match sites per guarded type, as `(type, count)`. -/
  sites : Array (Name × Nat) := #[]

/-- The reading kinds a declaration may do, reduced to one fold over the environment. -/
def scan (config : Config) : MetaM Report := do
  let env ← getEnv
  let declarations := kernelDeclarations env config
  let ruled := ruledStructures.toArray.filterMap fun name =>
    if isStructure env name then
      let fields := getStructureFields env name
      some { name, fields, holds := fields.map fun field =>
        ((env.find? (name ++ field)).bind (·.type.getForallBody.getAppFn.constName?)).filter ruledStructures.contains }
    else none
  let mut findings : Array String := #[]
  let mut sawCaller : NameSet := {}
  let mut sawHookCaller : NameSet := {}
  let mut sawFieldWriter : NameSet := {}
  let mut sawTokenWriter : NameSet := {}
  let mut matcherCache : Std.HashMap Name (List Name) := {}
  let mut siteCounts : Std.HashMap Name Nat := {}
  -- A site is one matcher in one source declaration: the copies of a recursive function share its matcher (#101), while
  -- two declarations may share one matcher the match compiler reused, and each still counts.
  let mut sitesSeen : Std.HashSet (Name × Name × Name) := {}
  let mut sawSpineBuilder := false
  let mut sawLogReader := false
  let mut sawLogField := false
  let mut sawKeyedOwner := false
  let mut usesOf : Std.HashMap Name NameSet := {}
  for (declaration, module, info) in declarations do
    if (Match.Extension.getMatcherInfo? env declaration).isSome then continue
    let some value := info.value? (allowOpaque := true) | continue
    let uses := collect ruled value
    usesOf := usesOf.insert declaration uses.constants
    -- A theorem is erased, so it builds no spine node and reads no order at run time; the equation lemmas Lean
    -- generates for a function on `Spine` mention `Spine.node` in their statements.
    let exempt := isGenerated env declaration || info matches .thmInfo _
    if uses.constants.contains spineNode then
      if declaration == spineBuilder then sawSpineBuilder := true
      else if !exempt then
        findings := findings.push s!"KD7 {module} {declaration}: builds a {spineNode} outside {spineBuilder}"
    let log := config.runLog
    if uses.constants.contains log.reader && declaration != log.reader then
      if log.readers.any (·.isPrefixOf declaration) then sawLogReader := true
      else findings := findings.push s!"KD7 {module} {declaration}: reads the run log through {log.reader} outside {log.readers}"
    let fields := if isStructure env log.log then getStructureFields env log.log else #[]
    let readsField := fields.any (fun field => uses.constants.contains (log.log ++ field)) ||
      uses.projections.toList.any (·.1 == log.log)
    if readsField && !exempt && !(log.log.isPrefixOf declaration && (← isInstance declaration)) then
      if log.fieldOwners.contains declaration then sawLogField := true
      else findings := findings.push s!"KD7 {module} {declaration}: reads the run log's positions outside {log.fieldOwners}"
    let keyedReads := keyedOrderReads config.keyedMaps value
    unless keyedReads.isEmpty do
      if config.keyedMaps.owners.any (·.isPrefixOf declaration) then sawKeyedOwner := true
      else if !exempt then
        findings := findings.push
          s!"KD7 {module} {declaration}: reads the iteration order of a unit-keyed map ({keyedReads.toList})"
    for rule in callRules do
      if uses.constants.contains rule.primitive && declaration != rule.primitive then
        if allowedFor config module rule.writers rule.primitive then
          sawCaller := sawCaller.insert rule.primitive
        else
          findings := findings.push s!"G17 {module} {declaration}: calls {rule.primitive} ({rule.label})"
    for (constructor, label) in config.unbuilt do
      if uses.constants.contains constructor && config.moduleOf constructor != some module then
        findings := findings.push s!"G17 {module} {declaration}: applies {constructor} ({label})"
    for (constructor, writer) in config.tokenWriters do
      if uses.constants.contains constructor then
        if privateToUserName declaration == writer then sawTokenWriter := sawTokenWriter.insert constructor
        else unless isGenerated env declaration || constructor.isPrefixOf declaration ||
            declaration == constructor.getPrefix ++ `ctorElim do
          findings := findings.push s!"G17 {module} {declaration}: applies {constructor}, which only {writer} builds"
    for hook in pipelineHooks do
      if uses.constants.contains hook then
        if pipelineCallers.contains module then sawHookCaller := sawHookCaller.insert hook
        else if config.moduleOf hook != some module then
          findings := findings.push s!"G17 {module} {declaration}: calls pipeline hook {hook} outside Step"
    for field in uses.writtenFields do
      if let some (_, writers) := declarationWriters.find? (·.1 == field) then
        if writers.contains (privateToUserName declaration) then sawFieldWriter := sawFieldWriter.insert field
        -- A ruled structure's own constructor auxiliaries rebuild it whole; they are the compiler's, no writer.
        else unless isGenerated env declaration || ruledStructures.any (fun ruled => (ruled ++ `mk).isPrefixOf declaration) do
          findings := findings.push s!"G17 {module} {declaration}: writes {field}, which only {writers} writes"
      if let some (_, writers) := fieldWriters.find? (·.1 == field) then
        if writers.any (·.isPrefixOf module) then sawFieldWriter := sawFieldWriter.insert field
        else if summarizedFields.contains field then
          findings := findings.push
            s!"G17 {module} {declaration}: writes {field}, a summarized field, outside its owner, the State layer and Step"
        else findings := findings.push s!"G17 {module} {declaration}: writes {field} through a structure update"
    for used in uses.constants do
      if let some matcherInfo := Match.Extension.getMatcherInfo? env used then
        let types ← match matcherCache.get? used with
          | some types => pure types
          | none => do
            let types ← matcherTypes used matcherInfo
            matcherCache := matcherCache.insert used types
            pure types
        for type in types.eraseDups do
          let site := (type, sourceOf declaration, used)
          if (config.budgets.any (·.1 == type) || config.guarded.contains type) && !(`Kernel.IL.Codec).isPrefixOf module &&
              !sitesSeen.contains site then
            sitesSeen := sitesSeen.insert site
            siteCounts := siteCounts.insert type ((siteCounts.getD type 0) + 1)
  for rule in callRules do
    unless sawCaller.contains rule.primitive do
      findings := findings.push s!"G17: {rule.primitive} has no permitted caller, so its rule read nothing"
  for (constructor, writer) in config.tokenWriters do
    unless sawTokenWriter.contains constructor do
      findings := findings.push s!"G17: {writer} applies no {constructor}, so its writer rule read nothing"
  for (field, _) in declarationWriters do
    unless sawFieldWriter.contains field do
      findings := findings.push s!"G17: {field} has no permitted writer, so its rule read nothing"
  for (constructor, _) in config.unbuilt do
    unless env.contains constructor do
      findings := findings.push s!"G17: {constructor} is not in the environment, so its rule read nothing"
  for hook in pipelineHooks do
    unless sawHookCaller.contains hook do
      findings := findings.push s!"G17: {hook} is not called from the Step family, so its rule read nothing"
  for (field, _) in fieldWriters do
    unless sawFieldWriter.contains field do
      findings := findings.push s!"G17: {field} has no permitted writer, so its rule read nothing"
  unless sawSpineBuilder do
    findings := findings.push s!"KD7: {spineBuilder} builds no {spineNode}, so its rule read nothing"
  unless sawLogReader do
    findings := findings.push s!"KD7: {config.runLog.reader} has no permitted caller, so the run-log rule read nothing"
  unless sawLogField do
    findings := findings.push s!"KD7: {config.runLog.log} is read by none of its owners, so the run-log rule read nothing"
  unless sawKeyedOwner do
    findings := findings.push "KD7: no owner reads a unit-keyed map's order, so the keyed-map rule read nothing"
  for contract in config.orderContracts do
    findings := findings ++ (contractFindings env contract).toArray
  -- A type holding a spine is a key: each of its equality and order instances reaches a contracted comparator through
  -- declarations of its own module.
  let contracted := config.orderContracts.map (·.comparator)
  for (declaration, module, info) in declarations do
    unless (← isInstance declaration) do continue
    let type := info.type
    unless [``DecidableEq, ``Ord, ``BEq].any type.getAppFn.isConstOf do continue
    let some key := type.getAppArgs[0]?.bind (·.getAppFn.constName?) | continue
    unless isStructure env key do continue
    let holdsSpine := (getStructureFieldsFlattened env key (includeSubobjectFields := false)).any fun field =>
      match (env.find? (key ++ field)) with
      | some projection => projection.type.getForallBody.getAppFn.isConstOf `Kernel.Spine
      | none => false
    unless holdsSpine do continue
    let mut reached : NameSet := {}
    let mut pending := [declaration]
    while !pending.isEmpty do
      let next := pending.head!
      pending := pending.tail!
      if reached.contains next then continue
      reached := reached.insert next
      for used in (usesOf.getD next {}).toList do
        if config.moduleOf used == some module then pending := used :: pending
    unless contracted.any reached.contains do
      findings := findings.push s!"KD7 {module} {declaration}: an instance on the spine key {key} reaches no key-order contract"
  let mut sites : Array (Name × Nat) := #[]
  for (type, budget) in config.budgets do
    let count := siteCounts.getD type 0
    sites := sites.push (type, count)
    -- A zero budget states that no site exists yet; only the type's presence shows that it read something.
    if config.requireEveryGuardedType && count == 0 && budget == 0 && !env.contains type then
      findings := findings.push s!"G18: {type} is not in the environment, so its zero budget read nothing"
    if config.requireEveryGuardedType && count == 0 && budget != 0 then
      findings := findings.push s!"G18: {type} has no match site, so the budget read nothing"
    if count > budget then
      findings := findings.push s!"G18: {count} match sites on {type}, above its budget of {budget}"
  for type in config.guarded do
    unless config.budgets.any (·.1 == type) do
      sites := sites.push (type, siteCounts.getD type 0)
      findings := findings.push s!"G18: guarded {type} has no site budget; adding one is an owner decision"
  pure { findings, sites }

/-- KD7's raw-flag rule (T4b D3): the flag a constructor's field carries, read only through its owners. -/
structure RawFlagRule where
  /-- The constructor and the position of the flag among its arguments. -/
  constructor : Name
  position : Nat
  /-- The declarations that bind the flag, each with its own `Laws` module, whose theorems naming the owner state it. -/
  owners : List (Name × Name)
  /-- Law restatements over the IL a layer that may import no owner keeps, each admitted only while some theorem states
  it `↔` a reading that names an owner. -/
  bridged : List Name
  /-- Modules that carry the field as data: the codecs. -/
  carriers : List Name

/-- The interrupting flag of an Event Sub-Process: admission and runtime read it through `startInterrupts`, which
exempts a Compensation start (BPMN 2.0.2 Table 10.87), so a reader of the declared flag that skips its owners is a
second reading, which made the law remove a Compensation handler's parent interior where admission does not (T4b D3).
`Laws.Flow.Interrupts` restates the reading over the IL because the law walk's module may import no admission module. -/
def rawFlagRule : RawFlagRule :=
  { constructor := `Kernel.ScopeKind.eventSubProcess, position := 1,
    owners := [(`Kernel.Feature.Scopes.eventStart, `Kernel.Laws.Scopes),
      (`Kernel.Admission.Scopes.eventSubProcess?, `Kernel.Laws.Admission.Scopes)],
    bridged := [`Kernel.Laws.Flow.Interrupts], carriers := [`Kernel.IL.Codec] }

/-- The flag argument of an application of the rule's constructor to its flag position. -/
def flagArgument? (rule : RawFlagRule) (e : Expr) : Option Expr :=
  if e.isAppOf rule.constructor && e.getAppNumArgs > rule.position then some (e.getArg! rule.position) else none

/-- The occurrences of the loose bound variable `index` in `e`: all of them, and those in the flag position. -/
partial def flagUses (rule : RawFlagRule) (e : Expr) (index : Nat) : Nat × Nat :=
  let add (a b : Nat × Nat) : Nat × Nat := (a.1 + b.1, a.2 + b.2)
  match e with
  | .bvar i => if i == index then (1, 0) else (0, 0)
  | .app .. =>
    let own : Nat := match flagArgument? rule e with
      | some (.bvar i) => if i == index then 1 else 0
      | _ => 0
    add (0, own) (e.getAppArgs.foldl (fun acc arg => add acc (flagUses rule arg index)) (flagUses rule e.getAppFn index))
  | .lam _ domain body _ | .forallE _ domain body _ => add (flagUses rule domain index) (flagUses rule body (index + 1))
  | .letE _ type value body _ =>
    add (add (flagUses rule type index) (flagUses rule value index)) (flagUses rule body (index + 1))
  | .mdata _ inner | .proj _ _ inner => flagUses rule inner index
  | _ => (0, 0)

/-- The binders below `offset` and above `offset + depth`, counted from the telescope's first, that stand in the flag
position of the constructor somewhere in `e`. -/
partial def flagBinders (rule : RawFlagRule) (depth : Nat) (e : Expr) (offset : Nat) : List Nat :=
  match e with
  | .app .. =>
    let own : List Nat := match flagArgument? rule e with
      | some (.bvar i) => if offset ≤ i && i < offset + depth then [depth - 1 - (i - offset)] else []
      | _ => []
    own ++ flagBinders rule depth e.getAppFn offset ++ e.getAppArgs.toList.flatMap (flagBinders rule depth · offset)
  | .lam _ domain body _ | .forallE _ domain body _ =>
    flagBinders rule depth domain offset ++ flagBinders rule depth body (offset + 1)
  | .mdata _ inner => flagBinders rule depth inner offset
  | _ => []

/-- A telescope's length and its body. -/
partial def telescope (e : Expr) (depth : Nat := 0) : Nat × Expr :=
  match e with
  | .forallE _ _ body _ => telescope body (depth + 1)
  | .mdata _ inner => telescope inner depth
  | body => (depth, body)

/-- A parameter type that hands its argument the flag: the length of its telescope and the binders of that telescope
standing in the flag position of the constructor in its result, as a matcher's, `casesOn`'s or `rec`'s alternative
for the constructor does. -/
def handedFlags (rule : RawFlagRule) (type : Expr) : Nat × List Nat :=
  let (depth, body) := telescope type
  (depth, (flagBinders rule depth body 0).eraseDups)

/-- `(parameter, telescope length, flag binders)` for each parameter of a constant's type that hands on the flag. -/
partial def handingParameters (rule : RawFlagRule) (type : Expr) (index : Nat := 0) : List (Nat × Nat × List Nat) :=
  match type with
  | .forallE _ domain body _ =>
    let (depth, flags) := handedFlags rule domain
    (if flags.isEmpty then [] else [(index, depth, flags)]) ++ handingParameters rule body (index + 1)
  | .mdata _ inner => handingParameters rule inner index
  | _ => []

partial def stripLambdas (e : Expr) (most : Nat) (count : Nat := 0) : Nat × Expr :=
  if count == most then (count, e) else
    match e with
    | .lam _ _ body _ => stripLambdas body most (count + 1)
    | .mdata _ inner => stripLambdas inner most count
    | _ => (count, e)

/-- How `e` reads the flag: a binder in the flag position that the scope also reads; a flag position holding anything
but a binder (a literal, a projection); an alternative handed the flag that reads it, or that is no lambda and so
passes it on unseen. A binder only in the flag position (`∃ declared, kind = .eventSubProcess start declared`, a `_`
pattern) reads nothing. -/
partial def flagReads (rule : RawFlagRule) (handing : NameMap (List (Nat × Nat × List Nat))) (e : Expr) : List String :=
  match e with
  | .app .. =>
    let function := e.getAppFn
    let arguments := e.getAppArgs
    let own : List String := match flagArgument? rule e with
      | some (.bvar _) | none => []
      | some other => [s!"puts {other} in the flag position"]
    let handed : List String := match function.constName? >>= handing.find? with
      | some parameters => parameters.flatMap fun (parameter, depth, flags) =>
        match arguments[parameter]? with
        | none => []
        | some argument =>
          let (bound, body) := stripLambdas argument depth
          flags.filterMap fun flag =>
            if bound ≤ flag then some s!"passes on the flag {function.constName!} binds"
            else if body.hasLooseBVar (bound - 1 - flag) then some s!"reads the flag {function.constName!} binds"
            else none
      | none => []
    own ++ handed ++ flagReads rule handing function ++ arguments.toList.flatMap (flagReads rule handing)
  | .lam _ domain body _ | .forallE _ domain body _ =>
    let (uses, flagged) := flagUses rule body 0
    (if flagged > 0 && uses > flagged then ["binds the flag and reads it"] else []) ++
      flagReads rule handing domain ++ flagReads rule handing body
  | .letE _ type value body _ => flagReads rule handing type ++ flagReads rule handing value ++ flagReads rule handing body
  | .mdata _ inner | .proj _ _ inner => flagReads rule handing inner
  | _ => []

/-- A lemma the equation compiler generated: its name ends as `Lean.Meta`'s reserved equation names do. -/
def isEquationLemma (declaration : Name) : Bool :=
  match declaration with
  | .str _ last => isEqnReservedNameSuffix last || ["eq_def", "eq_unfold", "splitter"].contains last
  | _ => false

/-- The conclusion of a statement, under its binders. -/
partial def conclusion : Expr → Expr
  | .forallE _ _ body _ => conclusion body
  | .mdata _ inner => conclusion inner
  | e => e

/-- KD7, raw flags (T4b D3): no declaration of a kernel module reads the flag `rule` names (a definition's type and
body, a theorem's statement, an inductive's constructors; a proof's term is not a statement) but its owners; the
owners' laws, theorems of the owner's own `Laws` module whose statements name it; the codecs; and each `bridged`
restatement, while a theorem states it `↔` a reading naming an owner. A missing constructor or owner, an owner that
reads no flag, and a bridged restatement with no bridge fail, so a rename cannot read as clean (guard 23). -/
def rawFlagFindings (env : Environment) (moduleOf : Name → Option Name) (rule : RawFlagRule := rawFlagRule) :
    Array String := Id.run do
  let label := "KD7 raw flag"
  unless env.contains rule.constructor do
    return #[s!"{label}: {rule.constructor} is not in the environment, so the raw-flag scan read nothing"]
  let handing : NameMap (List (Nat × Nat × List Nat)) := env.constants.fold (init := {}) fun found name info =>
    if info.type.getUsedConstants.contains rule.constructor then
      match handingParameters rule info.type with
      | [] => found
      | parameters => found.insert name parameters
    else found
  let mut findings : Array String := #[]
  let mut ownerReads : NameSet := {}
  let mut bridges : NameSet := {}
  for (declaration, info) in env.constants.toList do
    let some module := moduleOf declaration | continue
    unless (`Kernel).isPrefixOf module && !isGenerated env declaration && !isEquationLemma declaration do continue
    let statements : List Expr := match info with
      | .defnInfo value => [value.type, value.value]
      | .thmInfo value => [value.type]
      | .inductInfo value => value.type :: value.ctors.filterMap fun ctor => (env.find? ctor).map (·.type)
      | .opaqueInfo value => [value.type]
      | .axiomInfo value => [value.type]
      | _ => []
    if let .thmInfo value := info then
      let stated := conclusion value.type
      if stated.isAppOfArity ``Iff 2 then
        for restated in rule.bridged do
          if stated.appFn!.appArg!.getAppFn.isConstOf restated &&
              rule.owners.any (fun (owner, _) => stated.appArg!.getUsedConstants.contains owner) then
            bridges := bridges.insert restated
    let used := statements.any fun e => e.getUsedConstants.any fun c => c == rule.constructor || handing.contains c
    unless used do continue
    let reads := (statements.flatMap (flagReads rule handing)).eraseDups
    if reads.isEmpty then continue
    let user := privateToUserName declaration
    if rule.owners.any (·.1 == user) then
      ownerReads := ownerReads.insert user
      continue
    let ownerLaw := match info with
      | .thmInfo value => rule.owners.any fun (owner, laws) => module == laws && value.type.getUsedConstants.contains owner
      | _ => false
    if ownerLaw || rule.bridged.contains user || rule.carriers.any (·.isPrefixOf module) then continue
    findings := findings.push s!"{label} {module} {declaration}: {", ".intercalate reads} outside its owners"
  for (owner, _) in rule.owners do
    unless ownerReads.contains owner do
      findings := findings.push s!"{label}: the owner {owner} reads no flag, so the raw-flag scan read nothing"
  for restated in rule.bridged do
    unless bridges.contains restated do
      findings := findings.push s!"{label}: {restated} restates the flag's reading with no theorem equating it with an owner's"
  return findings

/-- The guarded types of [the dispatch guard](kernel-dispatch.lean)'s owners table, each entry's first name, read from its
source text because a script cannot import another; empty where no table is found, which `main` fails. -/
def guardedTypes (text : String) : List Name :=
  let table := (((text.splitOn "\ndef owners").getD 1 "").splitOn "\ndef guarded").headD ""
  ((table.splitOn "(`").drop 1).map fun entry => ((entry.splitOn ",").headD "").toName

def run (env : Environment) (config : Config) : IO Report :=
  Prod.fst <$> (scan config).run'.toIO { fileName := "kernel-effects", fileMap := default } { env }

/-- A self-contained kernel that keeps every rule's permitted caller and seeds each violation once. -/
def fixture : String := "
namespace Kernel
structure UnitKey where
  index : Nat
structure KeyMap (α β : Type) where
  entries : List (α × β)
def KeyMap.toList {α β : Type} (map : KeyMap α β) : List (α × β) := map.entries
def KeyMap.size {α β : Type} (map : KeyMap α β) : Nat := map.entries.length
structure Compensations where
  retained : List Nat := []
  runMap : List Nat := []
structure Draft where
  ready : List Nat := []
  started : List Nat := []
structure FeatureSlots where
  parkedMap : List Nat := []
  heldMap : List Nat := []
  instances : List Nat := []
  compensation : Compensations := {}
structure State where
  batchTokens : List Nat := []
  queuedTokens : List Nat := []
  occurrenceMap : List Nat := []
  scopeMap : List Nat := []
  openItems : List Nat := []
  activations : List Nat := []
  variables : List Nat := []
  writes : List Nat := []
  slots : FeatureSlots := {}
  draft : Draft := {}
structure Hooks where
  outflow : State → State := id
  completed : State → State := id
  leave : State → State := id
  writeOutputs : State → State := id
  instanceCompleted : State → State := id
  instanceEnded : State → State := id
  handlerCompleted : State → State := id
  handlerEnded : State → State := id
  completeScope : State → State := id
  completeCall : State → State := id
  completeBody : State → State := id
  cancelled : State → State := id
  written : State → State := id
  enterActivity : State → State := id
  arriveGateway : State → State := id
namespace State
def emit (state : State) : State := { state with batchTokens := 1 :: state.batchTokens }
def deferBegins (state : State) : State := { state with batchTokens := 2 :: state.batchTokens }
def setVariable (state : State) : State := { state with variables := 1 :: state.variables, writes := [1] }
def setUnoffered (state : State) : State := { state.setVariable with writes := state.writes }
def setVariableAs (state : State) : State := state.setUnoffered
def beginOccurrence (state : State) : State := { state with occurrenceMap := 1 :: state.occurrenceMap }
def startReserved (state : State) : State := beginOccurrence state
def reserve (state : State) : State := beginOccurrence state
def removeOccurrence (state : State) : State := { state with occurrenceMap := [] }
def cancelOccurrence (state : State) : State := removeOccurrence state
def activate (state : State) : State := { state with activations := 1 :: state.activations }
def queueBatch (state : State) : State := { state with queuedTokens := state.batchTokens, batchTokens := [] }
def enterScope (state : State) : State := { state with scopeMap := 1 :: state.scopeMap }
def putItem (state : State) : State := { state with openItems := 1 :: state.openItems }
def park (state : State) : State := { state with slots := { state.slots with parkedMap := 1 :: state.slots.parkedMap } }
def putHeld (state : State) : State := { state with slots := { state.slots with heldMap := 1 :: state.slots.heldMap } }
def hold (state : State) : State := { state with draft := { state.draft with ready := 1 :: state.draft.ready } }
def storeRun (state : State) : State :=
  { state with slots := { state.slots with
      compensation := { state.slots.compensation with runMap := 1 :: state.slots.compensation.runMap } } }
end State
namespace Step
def complete (hooks : Hooks) (state : State) : State :=
  hooks.handlerEnded (hooks.handlerCompleted (hooks.instanceEnded (hooks.instanceCompleted (hooks.writeOutputs
    (hooks.leave (hooks.completed (hooks.outflow state)))))))
def idle (hooks : Hooks) (state : State) : State :=
  hooks.written (hooks.cancelled (hooks.completeBody (hooks.completeCall (hooks.completeScope state))))
def lifecycle (state : State) : State :=
  state.beginOccurrence.startReserved.reserve.removeOccurrence.cancelOccurrence.activate
def run (hooks : Hooks) (state : State) : State := complete hooks state
def resetDraft (state : State) : State := { state with draft := {} }
def seededReady (state : State) : State := { state with draft := { state.draft with ready := [2] } }
structure RunLog where
  positions : List Nat := []
def RunLog.record (log : RunLog) (unit : Nat) : RunLog := ⟨log.positions ++ [unit]⟩
def RunLog.runPosition (log : RunLog) (unit : Nat) : Nat := log.positions.getD unit 0
def orderKey (log : RunLog) (unit : Nat) : Nat := log.runPosition unit
def seededPosition (log : RunLog) : Nat := log.runPosition 0
def seededPositions (log : RunLog) : Nat := log.positions.length
private def seededPrivatePositions (log : RunLog) : Nat := log.positions.length
def byRun (map : KeyMap UnitKey Nat) : List Nat := map.toList.map (·.2)
def seededKeyOrder (map : KeyMap UnitKey Nat) : Option Nat := (map.toList.map (·.2)).head?
private def seededPrivateKeyOrder (map : KeyMap UnitKey Nat) : Option Nat := (map.toList.map (·.2)).head?
def keyFree (map : KeyMap UnitKey Nat) : Nat := map.size
def otherKeyOrder (map : KeyMap Nat Nat) : List Nat := map.toList.map (·.2)
end Step
namespace Feature.Flow
def good (state : State) : State := state.emit
def seededPark (state : State) : State := { state with slots := { state.slots with parkedMap := [] } }
end Feature.Flow
namespace Feature.Data
def good (state : State) : State := state.setVariableAs
end Feature.Data
namespace Feature.MultiInstance
def good (state : State) : State := state.deferBegins
def goodSlots (state : State) : State :=
  { state with slots := { state.slots with instances := 1 :: state.slots.instances } }
end Feature.MultiInstance
namespace InstanceName
def textWith (number : Nat) : Nat := number
def text (number : Nat) : Nat := textWith number
end InstanceName
def State.calledInstanceId (number : Nat) : Nat := number
def Hooks.spelled (number : Nat) : Nat := InstanceName.textWith (InstanceName.text (State.calledInstanceId number))
def Ctx.nameText (number : Nat) : Nat := number
def Ctx.nameFits (number : Nat) : Bool := Ctx.nameText number == 0
namespace Feature.Work
def seededSpell (number : Nat) : Nat := InstanceName.textWith number
def seededProspective (number : Nat) : Nat := Ctx.nameText number
def seededEmit (state : State) : State := state.emit
def seededDefer (state : State) : State := state.deferBegins
def seededWrite (state : State) : State := { state with batchTokens := [] }
def seededItems (state : State) : State := { state with openItems := [] }
def seededSlots (state : State) (slots : FeatureSlots) : State := { state with slots }
def seededHook (hooks : Hooks) (state : State) : State := hooks.outflow state
def seededBeginStage (hooks : Hooks) (state : State) : State := hooks.enterActivity state
def seededVariables (state : State) : State := state.setVariableAs
def seededOccurrence (state : State) : State := state.beginOccurrence.activate
def seededComplete (hooks : Hooks) (state : State) : State := Step.complete hooks state
def seededDraft (state : State) : State := { state with draft := {} }
end Feature.Work
namespace Step.Begin
def stage (hooks : Hooks) (state : State) : State := hooks.enterActivity state
end Step.Begin
def Step.Offer.offerParked (hooks : Hooks) (state : State) : State := hooks.arriveGateway state
def Step.OfferQueue.seededOffer (hooks : Hooks) (state : State) : State := hooks.arriveGateway state
def Feature.Flow.seededGateway (hooks : Hooks) (state : State) : State := hooks.arriveGateway state
namespace Feature.Data
def seededVariablesField (state : State) : State := { state with variables := [] }
end Feature.Data
inductive Element where
  | task
  | gateway
inductive Token where
  | flow (flow : Nat)
  | begin (request : Nat)
  | deferred (action : Nat)
def Token.idle : Token := .deferred 0
def State.emitToken (flow : Nat) : Token := .flow flow
def State.deferToken (request : Nat) : Token := .begin request
def State.seededEmitAt (flow : Nat) : Token := .flow (flow + 1)
def Feature.Work.seededFlowToken (flow : Nat) : Token := Token.flow flow
namespace Step
def runToken : Token → Nat
  | .flow flow => flow
  | .begin request => request
  | .deferred action => action
end Step
namespace Feature.Work
def seededDeferred (action : Nat) : Token := .deferred action
end Feature.Work
namespace Laws.State
def lawWrite (state : State) : State := { state with batchTokens := [], occurrenceMap := [] }
def lawLifecycle (state : State) : State := state.emit.beginOccurrence
end Laws.State
inductive Spine where
  | root
  | node (step : Nat) (path : List Nat) (depth : Nat) (fingerprint : UInt64) (parent : Spine)
namespace Spine
def depth : Spine → Nat
  | .root => 0
  | .node _ _ depth _ _ => depth
def fingerprint : Spine → UInt64
  | .root => 0
  | .node _ _ _ fingerprint _ => fingerprint
def path : Spine → List Nat
  | .root => []
  | .node _ path _ _ _ => path
def push (step : Nat) (parent : Spine) : Spine :=
  .node step (step :: parent.path) (parent.depth + 1) (parent.fingerprint + 1) parent
def seededNode (parent : Spine) : Spine := .node 0 parent.path parent.depth parent.fingerprint parent
private def seededPrivateNode (parent : Spine) : Spine := .node 1 parent.path parent.depth parent.fingerprint parent
theorem nodeDepth (parent : Spine) : (Spine.node 0 [] 0 0 parent).depth = 0 := rfl
def same (a b : Spine) : Bool := a.depth == b.depth && a.fingerprint == b.fingerprint && a.path == b.path
def seededPathFirst (a b : Spine) : Bool := a.path == b.path && a.depth == b.depth && a.fingerprint == b.fingerprint
def seededCachedOnly (a b : Spine) : Bool := a.depth == b.depth && a.fingerprint == b.fingerprint
end Spine
structure Keyed where
  spine : Spine
instance : BEq Keyed := ⟨fun a b => Spine.same a.spine b.spine⟩
structure Unkeyed where
  spine : Spine
instance seededUncontracted : BEq Unkeyed := ⟨fun a b => a.spine.path == b.spine.path⟩
namespace Step
def firstMatch (element : Element) : Nat := match element with
  | .task => 1
  | .gateway => 2
def secondMatch (element : Element) : Nat := match element with
  | .task => 3
  | .gateway => 4
-- One source match that structural recursion compiles into `thirdMatch` and `thirdMatch._sunfold`: one site (#101).
def thirdMatch : Nat → Element → Nat
  | 0, _ => 0
  | fuel + 1, .task => thirdMatch fuel .gateway
  | _ + 1, .gateway => 5
-- A match that only binds an `Element` destructures none: no site on it (#101).
def boundOnly : Nat → Element → Nat
  | 0, _ => 0
  | fuel + 1, element => boundOnly fuel element
end Step
inductive ScopeKind where
  | embedded
  | eventSubProcess (start : Nat) (interrupting : Bool)
namespace Feature.Scopes
def eventStart (kind : ScopeKind) : Option (Nat × Bool) := match kind with
  | .embedded => none
  | .eventSubProcess start interrupting => some (start, interrupting)
def entersHandler (kind : ScopeKind) : Bool := match kind with
  | .embedded => false
  | .eventSubProcess _ _ => true
def seededMatch (kind : ScopeKind) : Bool := match kind with
  | .embedded => false
  | .eventSubProcess _ interrupting => interrupting
private def seededPrivateMatch (kind : ScopeKind) : Bool := match kind with
  | .embedded => false
  | .eventSubProcess _ interrupting => !interrupting
def seededCases (kind : ScopeKind) : Bool := ScopeKind.casesOn (motive := fun _ => Bool) kind false fun _ flag => flag
def seededPassed (kind : ScopeKind) : Bool := ScopeKind.casesOn (motive := fun _ => Bool) kind false fun _ => id
end Feature.Scopes
namespace Admission.Scopes
def eventSubProcess? (kind : ScopeKind) : Option (Nat × Bool) := match kind with
  | .embedded => none
  | .eventSubProcess start interrupting => some (start, interrupting)
def startInterrupts (start : Nat) (declared : Bool) : Bool := declared && start != 0
end Admission.Scopes
namespace Laws.Scopes
theorem eventStart_of_kind {kind : ScopeKind} {start : Nat} {declared : Bool} (same : kind = .eventSubProcess start declared) :
    Feature.Scopes.eventStart kind = some (start, declared) := by
  subst same; rfl
theorem seededOwnerFree {kind : ScopeKind} {start : Nat} {declared : Bool} (_ : kind = .eventSubProcess start declared) :
    declared = declared := rfl
end Laws.Scopes
namespace Laws.Flow
def Interrupts (kind : ScopeKind) : Prop := ∃ start declared, kind = .eventSubProcess start declared ∧ declared = true ∧ start ≠ 0
def Handler (kind : ScopeKind) : Prop := ∃ start declared, kind = .eventSubProcess start declared
def ThroughOwner (kind : ScopeKind) : Prop := ∃ start, Feature.Scopes.eventStart kind = some (start, true)
def SeededRaw (kind : ScopeKind) : Prop := ∃ start declared, kind = .eventSubProcess start declared ∧ declared = true
def SeededLiteral (kind : ScopeKind) : Prop := ∃ start, kind = .eventSubProcess start true
end Laws.Flow
namespace Laws.Admission.Subscriptions
theorem interrupts_iff (kind : ScopeKind) : Laws.Flow.Interrupts kind ↔
    ∃ start declared, Admission.Scopes.eventSubProcess? kind = some (start, declared) ∧
      Admission.Scopes.startInterrupts start declared = true := by
  cases kind <;> simp [Laws.Flow.Interrupts, Admission.Scopes.eventSubProcess?, Admission.Scopes.startInterrupts]
end Laws.Admission.Subscriptions
end Kernel
"

/-- Which fixture namespace is a module: the longest prefix among the fixture's stand-in modules. -/
def fixtureModuleOf (declaration : Name) : Option Name :=
  let declaration := privateToUserName declaration
  let modules := [`Kernel.Step, `Kernel.Feature.Flow, `Kernel.Feature.Data, `Kernel.Feature.MultiInstance,
    `Kernel.Feature.Work, `Kernel.IL.Types, `Kernel.Hooks, `Kernel.State, `Kernel.Laws.State, `Kernel.Step.Begin, `Kernel.Step.Offer,
    `Kernel.Step.OfferQueue, `Kernel.Feature.Scopes,
    `Kernel.Admission.Scopes, `Kernel.Laws.Scopes, `Kernel.Laws.Flow, `Kernel.Laws.Admission.Subscriptions]
  match modules.filter (·.isPrefixOf declaration) with
  | [] => if (`Kernel).isPrefixOf declaration then some `Kernel.IL.Types else none
  | head :: tail => some (tail.foldl (fun best module => if best.isPrefixOf module then module else best) head)

def expectedInFixture : List String := [
  "calls Kernel.State.emit (flow tokens are emitted only by Flow)",
  "calls Kernel.State.deferBegins (deferred begins are stacked only by MultiInstance)",
  "Kernel.Feature.Work.seededWrite: writes Kernel.State.batchTokens, a summarized field, outside its owner",
  "Kernel.Feature.Work.seededItems: writes Kernel.State.openItems, a summarized field, outside its owner",
  "Kernel.Feature.Flow.seededPark: writes Kernel.FeatureSlots.parkedMap, a summarized field, outside its owner",
  "Kernel.Feature.Work.seededSlots: writes Kernel.Compensations.runMap, a summarized field, outside its owner",
  "calls pipeline hook Kernel.Hooks.outflow outside Step",
  "calls Kernel.InstanceName.textWith (a called instance's identifier is spelled only at commit",
  "Kernel.Feature.Work.seededProspective: calls Kernel.Ctx.nameText (a pending activation's number is read only",
  "3 match sites on Kernel.Element, above its budget of 1",
  "G18: guarded Kernel.ScopeKind has no site budget",
  "Kernel.Feature.Work.seededDeferred: applies Kernel.Token.deferred (deferred actions are queued by none",
  "Kernel.Spine.seededNode: builds a Kernel.Spine.node outside Kernel.Spine.push",
  "Kernel.Feature.Work.seededBeginStage: calls pipeline hook Kernel.Hooks.enterActivity outside Step",
  "Kernel.Step.OfferQueue.seededOffer: calls pipeline hook Kernel.Hooks.arriveGateway outside Step",
  "Kernel.Feature.Flow.seededGateway: calls pipeline hook Kernel.Hooks.arriveGateway outside Step",
  "Kernel.Feature.Work.seededVariables: calls Kernel.State.setVariableAs (variables are written only by Data)",
  "Kernel.Feature.Work.seededOccurrence: calls Kernel.State.beginOccurrence (occurrences are created and removed only",
  "Kernel.Feature.Work.seededOccurrence: calls Kernel.State.activate (occurrences are created and removed only",
  "Kernel.Feature.Work.seededComplete: calls Kernel.Step.complete (an Activity completes only through Step's one pipeline)",
  "Kernel.Feature.Work.seededDraft: writes Kernel.State.draft through a structure update",
  "Kernel.Feature.Data.seededVariablesField: writes Kernel.State.variables through a structure update",
  "Kernel.State.seededEmitAt: applies Kernel.Token.flow, which only Kernel.State.emitToken builds",
  "Kernel.Feature.Work.seededFlowToken: applies Kernel.Token.flow, which only Kernel.State.emitToken builds",
  "Kernel.Step.seededReady: writes Kernel.Draft.ready, which only [Kernel.State.hold] writes",
  "KD7 Kernel.Spine.seededPathFirst: reads [Kernel.Spine.path, Kernel.Spine.depth, Kernel.Spine.fingerprint]",
  "KD7 Kernel.Spine.seededCachedOnly: reads no variable-length component",
  "Kernel.seededUncontracted: an instance on the spine key Kernel.Unkeyed reaches no key-order contract",
  "Kernel.Step.seededPosition: reads the run log through Kernel.Step.RunLog.runPosition outside",
  "Kernel.Step.seededPositions: reads the run log's positions outside",
  "Kernel.Step.seededKeyOrder: reads the iteration order of a unit-keyed map ([Kernel.KeyMap.toList])",
  -- A private declaration's name starts `_private`, which `Name.isInternal` counts as compiler-generated.
  "Kernel.Spine.seededPrivateNode: builds a Kernel.Spine.node outside Kernel.Spine.push",
  "Kernel.Step.seededPrivatePositions: reads the run log's positions outside",
  "Kernel.Step.seededPrivateKeyOrder: reads the iteration order of a unit-keyed map"]

/-- The fixture's unit-keyed map: its own stand-in for `Std.ExtTreeMap`, which the fixture does not import. -/
def fixtureKeyedMaps : KeyedMapRule :=
  { keyedMapRule with map := `Kernel.KeyMap, owners := [`Kernel.Step.byRun] }

/-- The fixture's comparators: one keeps the contract and two break it. -/
def fixtureContracts : List OrderContract :=
  let cached := [`Kernel.Spine.depth, `Kernel.Spine.fingerprint]
  [⟨`Kernel.Spine.same, cached, [`Kernel.Spine.path]⟩, ⟨`Kernel.Spine.seededPathFirst, cached, [`Kernel.Spine.path]⟩,
   ⟨`Kernel.Spine.seededCachedOnly, cached, [`Kernel.Spine.path]⟩]

def expectedRawFlags : List String := [
  "Kernel.Feature.Scopes.seededMatch: reads the flag",
  "Kernel.Feature.Scopes.seededPrivateMatch: reads the flag",
  "Kernel.Feature.Scopes.seededCases: reads the flag Kernel.ScopeKind.casesOn binds",
  "Kernel.Feature.Scopes.seededPassed: passes on the flag Kernel.ScopeKind.casesOn binds",
  "Kernel.Laws.Scopes.seededOwnerFree: binds the flag and reads it",
  "Kernel.Laws.Flow.SeededRaw: binds the flag and reads it",
  "Kernel.Laws.Flow.SeededLiteral: puts Bool.true in the flag position"]

def selfTest : IO UInt32 := do
  let base ← importModules #[{ module := `Init }] {} (loadExts := true)
  let (env, messages) ← Elab.process fixture base {} (some "kernel-effects-fixture")
  if messages.hasErrors then
    for message in messages.toList do IO.eprintln (← message.toString)
    IO.eprintln "the self-test fixture did not elaborate"
    return 1
  let config : Config :=
    { moduleOf := fixtureModuleOf, budgets := [(`Kernel.Element, 1)], guarded := [`Kernel.Element, `Kernel.ScopeKind],
      orderContracts := fixtureContracts, keyedMaps := fixtureKeyedMaps, requireEveryGuardedType := false,
      tokenWriters := [(`Kernel.Token.flow, `Kernel.State.emitToken), (`Kernel.Token.begin, `Kernel.State.deferToken)] }
  let report ← run env config
  let joined := "\n".intercalate report.findings.toList
  let mut failed := false
  for expected in expectedInFixture do
    unless (joined.splitOn expected).length > 1 do
      IO.eprintln s!"self-test: the seeded violation was not reported: {expected}"
      failed := true
  for clean in ["Kernel.Spine.same", "Kernel.instBEqKeyed", "Kernel.Spine.push", "Kernel.Spine.nodeDepth", "Kernel.Step.orderKey",
      "Kernel.Step.RunLog.record", "Kernel.Step.byRun", "Kernel.Step.keyFree", "Kernel.Step.otherKeyOrder",
      "Kernel.Feature.MultiInstance.goodSlots", "Kernel.Token.idle", "Kernel.Step.runToken", "Kernel.State.hold",
      "Kernel.Step.resetDraft", "Kernel.Step.Begin.stage", "Kernel.Step.Offer.offerParked", "Kernel.State.emitToken", "Kernel.State.deferToken",
      "Kernel.Token.flow.", "Kernel.Token.begin."] do
    if (joined.splitOn (clean ++ ":")).length > 1 then
      IO.eprintln s!"self-test: {clean}, which keeps the spine, run-log and writer rules, was reported"
      failed := true
  for kept in ["Kernel.Draft.ready has no permitted writer", "applies no Kernel.Token"] do
    if (joined.splitOn kept).length > 1 then
      IO.eprintln s!"self-test: a rule its writer keeps was reported as reading nothing: {kept}"
      failed := true
  -- A law builds states without being an executable effect (`lawWrite`, `lawLifecycle`).
  if (joined.splitOn "Kernel.Laws").length > 1 then
    IO.eprintln "self-test: a Laws declaration was scanned as executable"
    failed := true
  let raw := "\n".intercalate (rawFlagFindings env fixtureModuleOf).toList
  for expected in expectedRawFlags do
    unless (raw.splitOn expected).length > 1 do
      IO.eprintln s!"self-test: the seeded raw-flag read was not reported: {expected}"
      failed := true
  for clean in ["eventStart:", "eventSubProcess?:", "entersHandler:", "eventStart_of_kind:", "Interrupts:", "Handler:",
      "ThroughOwner:", "interrupts_iff:", "read nothing", "reads no flag", "no theorem"] do
    if (raw.splitOn clean).length > 1 then
      IO.eprintln s!"self-test: the raw-flag scan reported {clean}, which reads the flag only through its owners"
      failed := true
  -- A restatement no theorem bridges to an owner is a raw reader, and so fails twice; an owner reading no flag fails.
  let unbridged := "\n".intercalate
    (rawFlagFindings env fixtureModuleOf { rawFlagRule with bridged := [`Kernel.Laws.Flow.Handler] }).toList
  for expected in ["Kernel.Laws.Flow.Handler restates the flag's reading with no theorem",
      "Kernel.Laws.Flow.Interrupts: binds the flag and reads it outside its owners"] do
    unless (unbridged.splitOn expected).length > 1 do
      IO.eprintln s!"self-test: the raw-flag scan with an unbridged restatement did not report: {expected}"
      failed := true
  let idleOwner := rawFlagFindings env fixtureModuleOf
    { rawFlagRule with owners := rawFlagRule.owners ++ [(`Kernel.Feature.Scopes.entersHandler, `Kernel.Laws.Scopes)] }
  unless idleOwner.any (fun line => (line.splitOn "Kernel.Feature.Scopes.entersHandler reads no flag").length > 1) do
    IO.eprintln "self-test: a raw-flag owner that reads no flag did not fail"
    failed := true
  unless (rawFlagFindings base fixtureModuleOf).any (fun line => (line.splitOn "read nothing").length > 1) do
    IO.eprintln "self-test: a raw-flag scan of an environment with no kernel did not fail"
    failed := true
  let empty ← run base
    { moduleOf := fixtureModuleOf, budgets := [], guarded := [], orderContracts, requireEveryGuardedType := false }
  unless empty.findings.any (fun line => (line.splitOn "read nothing").length > 1 || (line.splitOn "read no ").length > 1) do
    IO.eprintln "self-test: a scan of an environment with no kernel did not fail"
    failed := true
  unless empty.findings.any (fun line => (line.splitOn "Kernel.State.emit applies no Kernel.Token.flow").length > 1) do
    IO.eprintln "self-test: a Token writer that builds nothing did not fail"
    failed := true
  unless empty.findings.any (fun line => (line.splitOn "Kernel.Draft.ready has no permitted writer").length > 1) do
    IO.eprintln "self-test: a Ready-entry rule that read nothing did not fail"
    failed := true
  unless empty.findings.any (fun line => (line.splitOn "Kernel.Token.deferred is not in the environment").length > 1) do
    IO.eprintln "self-test: an unbuilt constructor missing from the environment did not fail"
    failed := true
  let zeroBudgets : List (Name × Nat) :=
    [(`Kernel.Element, 3), (`Kernel.Token, 0), (`Kernel.Missing, 0), (`Kernel.Compensations, 0)]
  let zero ← run env { config with budgets := zeroBudgets, guarded := [], requireEveryGuardedType := true }
  let zeroJoined := "\n".intercalate zero.findings.toList
  for expected in ["1 match sites on Kernel.Token, above its budget of 0", "Kernel.Missing is not in the environment"] do
    unless (zeroJoined.splitOn expected).length > 1 do
      IO.eprintln s!"self-test: a zero budget was not held: {expected}"
      failed := true
  if (zeroJoined.splitOn "G18: Kernel.Compensations").length > 1 || (zeroJoined.splitOn "on Kernel.Element").length > 1 then
    IO.eprintln "self-test: a zero budget on a present type with no site, or a budget the sites keep, was reported"
    failed := true
  unless guardedTypes "\ndef owners : List (Name × List Name) := [\n  (`Kernel.A, [`Kernel.Step]),\n  (`Kernel.B.C, [])]\n\ndef guarded" ==
      [`Kernel.A, `Kernel.B.C] do
    IO.eprintln "self-test: the owners table was misread"
    failed := true
  if failed then
    IO.eprintln joined
    IO.eprintln raw
    return 1
  IO.println "kernel-effects self-test: every seeded violation was reported and the empty input failed"
  return 0

end KernelEffects

open KernelEffects in
unsafe def main (arguments : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  -- Matcher information lives in an environment extension, which only loads with initializers enabled.
  enableInitializersExecution
  if arguments.contains "--self-test" then return ← selfTest
  let env ← importModules #[{ module := `Kernel, importAll := true }, { module := `Kernel.Run, importAll := true }]
    {} (loadExts := true)
  let moduleOf (declaration : Name) : Option Name :=
    (env.getModuleIdxFor? declaration).bind fun idx => env.header.moduleNames[idx.toNat]?
  let guarded := guardedTypes (← IO.FS.readFile "scripts/kernel-dispatch.lean")
  if guarded.isEmpty then
    IO.println "G18: scripts/kernel-dispatch.lean's owners table lists no guarded type, so the budget check read nothing"
    return 1
  let report ← run env { moduleOf, budgets, guarded, orderContracts, requireEveryGuardedType := true }
  for (type, count) in report.sites do IO.println s!"G18 sites {type}: {count}"
  let lines := (report.findings ++ rawFlagFindings env moduleOf).toList.eraseDups.toArray.qsort (· < ·)
  for line in lines do IO.println line
  return if lines.isEmpty then 0 else 1
