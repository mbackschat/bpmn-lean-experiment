import Lean
import Kernel.Proofs.Concurrency
import Kernel.Laws.Work.Waits
import Kernel.Run

/-! # Spike (K5b gate 2c): monitors over every reachable configuration of a closure

Gate 2b's typed configuration graph (`spikes/k5b-induction2/FullState.lean`, its core copied, since a spike is not
importable), with the pair and square analysis dropped and these monitors added, each evaluated at every configuration
or edge:

- the micro-step wrapper's premises: the batch and the draft's cancellations are empty where every unit starts
  (`Quiet`); an idle check's micro-step records no cancelled end (no `Hooks.cancelled` call); every charged action
  records exactly one transition, under a key absent before (`journal_count`, `journalFails`);
- M16's `Establishing`: `Pending` at the opened state and, per edge, `Laws.Step.Establishes` for the action's key, each
  read as a `Bool` transcription of its `Prop` (`waitingTask`, `holdsItem`, `shapeB`, `beforeB`);
- outside `orderInvariant`, where no proof makes the run log inert, the nodes keep the log and erasing it is checked
  (`logErasure`).

Every nonzero finding must be declared by its call, every declared one must occur, and every control is injected into
the predicate the run uses; any failure, exception included, fails the evaluation, so the command exits nonzero. Run
from the repository root: `./scripts/lake.sh env lean spikes/k5b-induction3/Monitor.lean`. -/

/-! ## The checker's core (shared: copied verbatim between `spikes/k5b-induction2/FullState.lean` and
`spikes/k5b-induction3/Monitor.lean`, since a spike is not importable)

Configuration and action identity is typed (second opinion 3, finding 5). A string key (`oldKey`: the draining batch's
short text, the round's length and the state's derived representation, the key gate 2b and gate 2c used as identity)
only finds candidates; two configurations are one node exactly when `Explorer.same` relates them, a structural
comparison of the complete configuration (`BEq` derived for every `Kernel` type it reaches, maps by their sorted
`toList`), quotiented only by what is proved for the fixture's schedule: the run log under `orderInvariant`
(gate 2's `Concrete.logFree_sim`), nothing under any other schedule. Actions compare structurally, payload and batch
included. -/

section DeriveRepr
open Lean Elab Command Meta

/-- Every `Kernel` inductive reachable from `roots`' constructor fields (through type aliases), dependencies first. -/
partial def reachableTypesFrom (env : Environment) (roots : List Lean.Name) : Array Lean.Name := Id.run do
  let mut visited : NameSet := {}
  let mut order : Array Lean.Name := #[]
  let mut stack : List (Lean.Name × Bool) := roots.map (·, false)
  while true do
    match stack with
    | [] => break
    | (n, true) :: rest => stack := rest; order := order.push n
    | (n, false) :: rest =>
      stack := rest
      if visited.contains n then continue
      visited := visited.insert n
      let deps : Array Lean.Name := match env.find? n with
        | some (.inductInfo info) => info.ctors.toArray.flatMap fun c => match env.find? c with
          | some ci => ci.type.getUsedConstants
          | none => #[]
        | some (.defnInfo d) => d.value.getUsedConstants
        | _ => #[]
      let isInd := match env.find? n with | some (.inductInfo _) => true | _ => false
      if isInd then stack := (n, true) :: stack
      for d in deps do
        if (`Kernel : Lean.Name).isPrefixOf d && !visited.contains d then stack := (d, false) :: stack
  return order

/-- Derive `Repr` for `Kernel.State` and every `Kernel` type its fields reach that has none: the candidate key's text. -/
elab "#derive_state_repr" : command => do
  let env ← getEnv
  for n in reachableTypesFrom env [`Kernel.State] do
    let has ← liftTermElabM do
      try pure (← synthInstance? (mkApp (mkConst ``Repr [Level.zero]) (mkConst n))).isSome
      catch _ => pure true
    unless has do
      -- A type whose derivation fails (one carrying a function) is reported, not an error: `State` needs none of them.
      let before := (← get).messages
      try elabCommand (← `(deriving instance Repr for $(mkIdent n)))
      catch e => logWarning m!"derive {n} failed: {e.toMessageData}"
      if (← get).messages.hasErrors && !before.hasErrors then
        modify fun st => { st with messages := before }
        logInfo m!"no Repr derived for {n} (a field without one)"

#derive_state_repr

end DeriveRepr

section DeriveBEq
open Lean Elab Command Meta

/-- Maps compare by their sorted entries: `Std.ExtTreeMap.toList_inj` makes this the maps' equality, read
structurally, where the library instance would compare keys through `cmp`. -/
instance (priority := high) treeMapBEq {α β : Type} {cmp : α → α → Ordering} [Std.TransCmp cmp] [BEq α] [BEq β] :
    BEq (Std.ExtTreeMap α β cmp) :=
  ⟨fun a b => a.toList == b.toList⟩

/-- Derive `BEq` for every `Kernel` type a configuration or an action reaches that has none. `Kernel.Value` nests
through lists, for which Lean derives no `DecidableEq`, so the comparison is derived structural `BEq`; no reached type
carries a hand-written `BEq` (audited 2026-12-21: every existing instance is `instBEqOfDecidableEq`). -/
elab "#derive_config_beq" : command => do
  let env ← getEnv
  for n in reachableTypesFrom env [`Kernel.State, `Kernel.Step.Enabled, `Kernel.Step.RunLog, `Kernel.SlotKey] do
    let info ← getConstInfo n
    unless info.type.isSort do continue
    let has ← liftTermElabM do
      try pure (← synthInstance? (mkApp (mkConst ``BEq [Level.zero]) (mkConst n))).isSome catch _ => pure false
    unless has do elabCommand (← `(deriving instance BEq for $(mkIdent n)))

#derive_config_beq

end DeriveBEq

namespace K5bCheck

open Kernel Kernel.Step

structure Cl where
  draining : Option UnitKey
  round : List SlotKey
  log : Step.RunLog
  state : State
  deriving BEq

inductive Action where
  | unit (enabled : Step.Enabled)
  | slot (slot : SlotKey)
  | read
  | finish
  deriving BEq

instance : Inhabited Cl := ⟨⟨none, [], {}, { instanceId := "" }⟩⟩

def unitOf : Step.Enabled → Proofs.Concurrency.ClosureUnit
  | .signal unit _ _ => .signal unit
  | .token unit _ => .token unit
  | .idle scope => .idle scope.id

def units (c : Cl) : List Step.Enabled :=
  Step.enabledUnits c.state c.draining (Step.idleChecks c.state) ++ Proofs.Concurrency.rootFirst c.state

abbrev body (ctx : Ctx) (c : Cl) : Ctx := Step.settleCtx ctx c.log c.state

def offers (hooks : Hooks) (ctx : Ctx) (c : Cl) : List Action :=
  if c.state.status.isRunning then
    match c.round with
    | slot :: _ => [.slot slot]
    | [] =>
      match units c with
      | _ :: _ => (units c).map .unit
      | [] =>
        match Step.readyJoins hooks (body ctx c) c.state with
        | .error _ => [.read]
        | .ok (slot :: _) => [.slot slot]
        | .ok [] => if c.state.idle State.root && c.state.queuedSignals.isEmpty then [.finish] else []
  else []

def later (hooks : Hooks) (ctx : Ctx) (c : Cl) : List SlotKey :=
  match c.round with
  | _ :: rest => rest
  | [] => match Step.readyJoins hooks (body ctx c) c.state with
    | .ok (_ :: rest) => rest
    | _ => []

def failureText : Failure → String
  | .unsupported code => s!"unsupported {code}"
  | .rolledBack code => s!"rolledBack {code}"
  | .rejected code _ => s!"rejected {code}"
  | .semanticFailure _ code => s!"semanticFailure {code}"
  | .located element (.rejected code _) => s!"located {element.value} rejected {code}"
  | .located element (.rolledBack code) => s!"located {element.value} rolledBack {code}"
  | .located element (.semanticFailure _ code) => s!"located {element.value} semanticFailure {code}"
  | .located element (.unsupported code) => s!"located {element.value} unsupported {code}"
  | .request _ => "request"

/-- One action with the unit key its micro-step ran under (gate 2's `Concrete.run`, its failure kept). -/
def runE (hooks : Hooks) (ctx : Ctx) : Action → Cl → Except String (UnitKey × Cl)
  | .unit e, c => match Step.runEnabled hooks (body ctx c) e c.state with
    | .ok (key, after) => .ok (key, ⟨(unitOf e).draining, [], c.log.record key, { after with reporting := [] }⟩)
    | .error f => .error (failureText f)
  | .slot s, c => match Step.fireJoin hooks (body ctx c) s c.state with
    | .ok (key, after) => .ok (key, ⟨none, later hooks ctx c, c.log.record key, { after with reporting := [] }⟩)
    | .error f => .error (failureText f)
  | .read, c => match Step.readyJoins hooks (body ctx c) c.state with
    | .error f => .error s!"read: {failureText f}"
    | .ok _ => .error "read"
  | .finish, c => match Step.microStep hooks (body ctx c) (.ofRoot (.idle [])) (.idle State.root) none State.root
      (fun s => .ok (Step.endInstance (body ctx c).positionLe .completed none s)) c.state with
    | .ok after => .ok (.ofRoot (.idle []), ⟨none, [], c.log.record (.ofRoot (.idle [])), after⟩)
    | .error f => .error (failureText f)

def stepText : UnitStep → String
  | .signal i => s!"signal{i}" | .token i => s!"token{i}" | .idle i => s!"idle{i}"
  | .offer i r => s!"offer{i}.{r}" | .finish i o => s!"finish{i}.{o}" | .ready i o => s!"ready{i}.{o}"

/-- A unit key's short text: every root but the input prints as `root`. -/
def keyText (k : UnitKey) : String :=
  "/".intercalate ((match k.root with | .input => "input" | _ => "root") :: k.path.reverse.map stepText)

def actText : Action → String
  | .unit (.signal u next _) => s!"{signalName next}@{keyText u}"
  | .unit (.token u _) => s!"token@{keyText u}"
  | .unit (.idle s) => s!"idle@{repr s.id |>.pretty 10000}"
  | .slot _ => "slot" | .read => "read" | .finish => "finish"

/-- The action key gates 2b and 2c used as identity, kept only to count and inject its collisions: it drops a signal's
payload and batch, a token, an idle record's content but its ID, and a slot. -/
def actKey : Action → String
  | .unit (.signal u next _) => s!"signal {signalName next} {(repr u).pretty 100000}"
  | .unit (.token u _) => s!"token {(repr u).pretty 100000}"
  | .unit (.idle s) => s!"idle {(repr s.id).pretty 100000}"
  | .slot _ => "slot" | .read => "read" | .finish => "finish"

def kindOf : Action → String
  | .unit (.signal _ next _) => signalName next
  | .unit (.token _ _) => "token"
  | .unit (.idle _) => "idle"
  | .slot _ => "join" | .read => "read" | .finish => "finish"

def stateText (s : State) : String := (repr s).pretty 1000000

/-- The configuration key gates 2b and 2c used as identity, now a candidate key only: equal configurations, and
configurations equal but for the run log, print alike; distinct ones may too (the draining batch's root, the round's
slots). -/
def oldKey (c : Cl) : String := s!"d={c.draining.map keyText}|round={c.round.length}|{stateText c.state}"

/-- Whether the closure runs under `orderInvariant`, the one schedule gate 2 proves the run log inert for. -/
def orderInvariant (ctx : Ctx) : Bool := match ctx.program.options.branchSchedule with
  | .orderInvariant => true
  | _ => false

/-- Gate 2's `Concrete.LogFree`, decided: equal but for the run log. -/
def logFree (c c' : Cl) : Bool := c.draining == c'.draining && c.round == c'.round && c.state == c'.state

/-- Gate 2's `Concrete.Inert`, decided: equal but for the run log and, while nothing is queued, the draining batch. -/
def inert (c c' : Cl) : Bool :=
  c.round == c'.round && c.state == c'.state && (c.draining == c'.draining || c.state.queuedSignals.isEmpty)

/-! ### A closure system as the checker explores it, and its graph

Generic, so the controls run the very predicates the real run uses on small systems built to break them. -/

structure Explorer (γ α κ : Type) where
  offers : γ → List α
  run : α → γ → Except String (κ × γ)
  /-- Candidates only: configurations `same` relates must have one key. -/
  key : γ → String
  /-- Node identity: structural equality, quotiented only by an equivalence proved for this schedule. -/
  same : γ → γ → Bool
  /-- The square's endpoint relation (`Square`'s `Close`): a simulation proved for this schedule. -/
  close : γ → γ → Bool
  /-- Nothing queued: where a stretch with no other action to wait for stops. -/
  quiet : γ → Bool
  text : α → String

/-- The explorer of a kernel closure: `LogFree` nodes and `Inert` ends under `orderInvariant` (`logFree_sim`,
`inert_sim`, `inert_equiv`), literal equality, run log included, under any other schedule. -/
def realExplorer (ctx : Ctx) : Explorer Cl Action UnitKey :=
  let invariant := orderInvariant ctx
  { offers := offers Registry.hooks ctx
    run := runE Registry.hooks ctx
    key := oldKey
    same := if invariant then logFree else (· == ·)
    close := if invariant then inert else (· == ·)
    quiet := fun c => c.state.queuedSignals.isEmpty
    text := actText }

structure Node (γ α κ : Type) where
  cl : γ
  edges : List (α × Except String (κ × Nat))

instance {γ α κ : Type} [Inhabited γ] : Inhabited (Node γ α κ) := ⟨⟨default, []⟩⟩

structure Graph (γ α κ : Type) where
  nodes : Array (Node γ α κ) := #[]
  ids : Std.HashMap String (List Nat) := {}
  /-- Typed comparisons made on the candidates a key found. -/
  compared : Nat := 0
  /-- Configurations interned under a key that a typed-different configuration already held: old-key merges. -/
  collisions : Nat := 0

section Core
variable {γ α κ : Type} [Inhabited γ] [BEq α]

/-- Look `c` up among its key's candidates by `same`; intern it as a new node when none matches. -/
def Graph.intern (E : Explorer γ α κ) (g : Graph γ α κ) (c : γ) : Bool × Nat × Graph γ α κ :=
  let k := E.key c
  let bucket := g.ids.getD k []
  let rec scan : List Nat → Nat → Option Nat × Nat
    | [], n => (none, n)
    | j :: js, n => if E.same (g.nodes[j]!).cl c then (some j, n + 1) else scan js (n + 1)
  let (found, n) := scan bucket 0
  let g := { g with compared := g.compared + n }
  match found with
  | some j => (false, j, g)
  | none =>
    let id := g.nodes.size
    let collisions := g.collisions + (if bucket.isEmpty then 0 else 1)
    (true, id, { g with nodes := g.nodes.push ⟨c, []⟩, ids := g.ids.insert k (bucket ++ [id]), collisions })

partial def explore (E : Explorer γ α κ) (c : γ) (g : Graph γ α κ) : Nat × Graph γ α κ :=
  let (fresh, id, g) := g.intern E c
  if !fresh then (id, g) else
  let (edges, g) := (E.offers c).foldl (init := ([], g)) fun (edges, g) a =>
    match E.run a c with
    | .ok (k, c') => let (j, g) := explore E c' g; (edges ++ [(a, Except.ok (k, j))], g)
    | .error code => (edges ++ [(a, Except.error code)], g)
  (id, { g with nodes := g.nodes.modify id fun n => { n with edges } })

def Graph.offered (g : Graph γ α κ) (i : Nat) : List α := (g.nodes[i]!).edges.map (·.1)

/-- The node `a` leads to from `i`, by typed action equality. -/
def Graph.step (g : Graph γ α κ) (i : Nat) (a : α) : Option Nat :=
  ((g.nodes[i]!).edges.find? (·.1 == a)).bind fun (_, r) => r.toOption.map (·.2)

/-- Two nodes `same` relates (necessarily under one key): a broken interning. -/
def Graph.duplicates (E : Explorer γ α κ) (g : Graph γ α κ) : Nat :=
  g.ids.fold (init := 0) fun n _ bucket =>
    n + (bucket.zipIdx.filter fun (j, idx) => (bucket.drop (idx + 1)).any fun j' => E.same (g.nodes[j]!).cl (g.nodes[j']!).cl).length

end Core

/-! ### Injected collisions

Each pair below is one the old keys merge (asserted, so a control never passes vacuously) and that typed identity must
keep apart, injected into the predicates the run uses: `Graph.intern` under the explorer's own `same` and `key`, and
`Graph.step` with `==` on actions (the pair loop's `x == y` and a stretch's `contains` are that `==`). -/

/-- The failures of the collision controls at the opened configuration `c0` of a closure explored by `E`. -/
def collisionControls (E : Explorer Cl Action UnitKey) (c0 : Cl) : List String := Id.run do
  let mut fails : List String := []
  let root := State.root
  let slotA : SlotKey := ⟨root, ⟨"control-slot-A"⟩⟩
  let slotB : SlotKey := ⟨root, ⟨"control-slot-B"⟩⟩
  let idleRoot := UnitKey.ofRoot (.idle [])
  let finishRoot := UnitKey.ofRoot (.finish [] ⟨"control-finish"⟩ 0)
  -- configurations
  let configPairs : List (String × Cl × Cl) := [
    ("distinct slots, one round length", { c0 with round := [slotA] }, { c0 with round := [slotB] }),
    ("two non-input roots, one path", { c0 with draining := some idleRoot }, { c0 with draining := some finishRoot }),
    ("an issue-counter change", c0, { c0 with state := { c0.state with issueNext := c0.state.issueNext + 1 } })]
  for (what, c1, c2) in configPairs do
    if what != "an issue-counter change" && oldKey c1 != oldKey c2 then
      fails := s!"control vacuous: {what} is no old-key collision" :: fails
    let (_, i1, g) := ({} : Graph Cl Action UnitKey).intern E c1
    let (fresh, i2, g) := g.intern E c2
    if !fresh || i1 == i2 || g.nodes.size != 2 then fails := s!"CONTROL-FAILED: interning merges {what}" :: fails
  -- the slot pair also differs as an end (`Close` keeps the round)
  if E.close { c0 with round := [slotA] } { c0 with round := [slotB] } then
    fails := "CONTROL-FAILED: Close relates two different rounds" :: fails
  -- actions
  let sigA : Signal := .endInstance .completed none
  let sigB : Signal := .endInstance .terminated none
  let tokA : Token := .flow ⟨"control-flow-A"⟩ root none
  let tokB : Token := .flow ⟨"control-flow-B"⟩ root none
  let scopeA? := c0.state.scopes.head?
  let mut actionPairs : List (String × Action × Action) := [
    ("one signal unit and constructor, two payloads", .unit (.signal idleRoot sigA idleRoot), .unit (.signal idleRoot sigB idleRoot)),
    ("one signal, two batches", .unit (.signal idleRoot sigA idleRoot), .unit (.signal idleRoot sigA finishRoot)),
    ("one token unit, two tokens", .unit (.token idleRoot tokA), .unit (.token idleRoot tokB)),
    ("two slots", .slot slotA, .slot slotB)]
  match scopeA? with
  | some s => actionPairs := actionPairs ++ [("one idle ID, two records", .unit (.idle s), .unit (.idle { s with frame := !s.frame }))]
  | none => fails := "control vacuous: no scope occurrence for the idle-record pair" :: fails
  for (what, a1, a2) in actionPairs do
    if actKey a1 != actKey a2 then fails := s!"control vacuous: {what} is no old action-key collision" :: fails
    if a1 == a2 then fails := s!"CONTROL-FAILED: == merges {what}" :: fails
    let g : Graph Cl Action UnitKey := { nodes := #[⟨c0, [(a1, .ok (idleRoot, 0))]⟩] }
    if g.step 0 a2 != none || g.step 0 a1 != some 0 then fails := s!"CONTROL-FAILED: Graph.step merges {what}" :: fails
  return fails

/-- The fixture's program, its prefix committed under the default schedule, and its last input. -/
def prefixOf (program : Program) (stimuli : List Run.RunStimulus) : Except String (Option State × Input) := do
  let some stimulus := stimuli.getLast? | .error "no stimuli"
  let last := stimulus.2.1
  let before ← (stimuli.dropLast).foldlM (init := (none : Option State)) fun before stimulus =>
    match Step.step Registry.hooks program before stimulus.2.1 with
    | .ok s => .ok (some s)
    | .error _ => .error "a prefix stimulus failed"
  pure (before, last)

/-- An input's closure, as `Step.step` opens it: its context and the configuration after its own micro-step. -/
def opened (program : Program) (before : Option State) (input : Input) : Except Failure (Ctx × Cl) := do
  let hooks := Registry.hooks
  let ctx : Ctx := { issuerContext hooks program (inputHead input).2.2.2.1 (inputAnswers input) with
    conditionChoices := (inputHead input).2.2.1 }
  let unit := UnitKey.ofRoot .input
  match input, before with
  | .start payload, none =>
    let start ← chooseStart payload.startEvent (← admittedStartsFired hooks ctx payload)
    let initial ← advanceClock payload.atMs
      ((State.initial payload.instanceId (startVariables program payload) payload.businessKey).queueBatch (.ofRoot .seed))
    admitHead hooks ctx .start payload.transients
    let s ← microStep hooks ctx unit (.input .start) (some start) State.root (beginRoot hooks ctx start payload.trigger) initial
    pure (ctx, ⟨none, [], RunLog.record {} unit, { s with reporting := [] }⟩)
  | .command data, some state =>
    let ctx := withTakeOrder ctx before .lastFirst (commandResumed? ctx · data)
    let (tag, at?, _, _, transients) := inputHead input
    let cleared : State := { state with journal := [], intents := [], transitions := ∅, offerRounds := ∅, outboxes := ∅, draft := {}, writes := [], completionBase := state.nextOrder }
    let start ← advanceClock at? cleared
    admitHead hooks ctx tag transients
    let s ← microStep hooks ctx unit (.input tag) none State.root (command hooks ctx data) start
    pure (ctx, ⟨none, [], RunLog.record {} unit, { s with reporting := [] }⟩)
  | .deliver data, some state =>
    let ctx := withTakeOrder ctx before .lastFirst (deliveredResumed? hooks ctx data)
    running ctx state fun state => do
      let (item, fired) ← hooks.delivered ctx data state
      fireItem hooks ctx item fired state
  -- `effectContinuation`'s retry as a technical failure is not modelled: the witnesses' results commit or are refused.
  | .effectResult data, some state =>
    let ctx := { withTakeOrder ctx before .declared (effectResumed? ctx · data) with userUnknown := true }
    running ctx state (deliverEffectResult hooks ctx data)
  | _, _ => .error (.rejected "not-opened-here")
where
  /-- `onRunning`'s opening, before `settleFrom`. -/
  running (ctx : Ctx) (state : State) (transition : State → Outcome) : Except Failure (Ctx × Cl) := do
    let unit := UnitKey.ofRoot .input
    let (tag, at?, _, _, transients) := inputHead input
    let cleared : State := { state with journal := [], intents := [], transitions := ∅, offerRounds := ∅, outboxes := ∅, draft := {}, writes := [], completionBase := state.nextOrder }
    let start ← advanceClock at? cleared
    admitHead Registry.hooks ctx tag transients
    let s ← microStep Registry.hooks ctx unit (.input tag) none State.root transition start
    pure (ctx, ⟨none, [], RunLog.record {} unit, { s with reporting := [] }⟩)

/-- A fixture's closure at stimulus `at_`: its admission verdict (`none`: admitted), program, the state before and the
input, its context and opened configuration. -/
def load (dir name : String) (at_ : Nat) : IO (Option String × Program × Option State × Input × Ctx × Cl) := do
  let program ← Run.orFail name (Codec.programFromJson (← Run.readJson s!"{dir}/{name}.program.json"))
  let stimuli ← Run.orFail name (Run.stimuliFromJson (← Run.readJson s!"{dir}/{name}.scenario.json"))
  let refused := AdmissionRegistry.admit program
  let (before, input) ← Run.orFail name (prefixOf program (stimuli.take (at_ + 1)))
  let (ctx, c0) ← match opened program before input with
    | .ok r => pure r
    | .error f => throw (IO.userError s!"{name}: opening failed {failureText f}")
  pure (refused, program, before, input, ctx, c0)

end K5bCheck

namespace K5bInd3

open Kernel Kernel.Step K5bCheck


/-! ## Monitors: `Bool` transcriptions of `Laws.Step.Waiting`'s clauses -/

def waitingTask (program : Program) (s : State) (o : OccurrenceId) : Bool :=
  s.occurrences.any fun occ => decide (occ.id = o) && decide (occ.role = .element) &&
    match program.element? occ.element with
    | some (.activity _ payload) => Laws.Work.Waits payload.work
    | _ => false

def holdsItem (s : State) (o : OccurrenceId) : Bool :=
  (itemList s.openItems).any fun item => decide (item.id.occurrence = o) && item.attachedTo.isNone && !item.passive

def completions (s : State) : List (UnitKey × OccurrenceId) :=
  s.queuedSignals.toList.filterMap fun (k, sig) => match sig with
    | .complete o _ _ _ => some (k, o)
    | _ => none

def completionAt (s : State) (k : UnitKey) (o : OccurrenceId) : Bool :=
  match s.queuedSignals[k]? with
  | some (.complete o' _ _ _) => decide (o' = o)
  | _ => false

def isWrite : Signal → Bool
  | .write _ _ _ => true
  | _ => false

def lt (a b : UnitKey) : Bool := UnitKey.breadth.val a b == .lt

def shapeB (s : State) (d : Option UnitKey) (k : UnitKey) : Bool :=
  s.queuedSignals.toList.all fun (k', sig) => k' == k ||
    (batchOf k' == batchOf k && (lt k k' || (lt k' k && k' != batchOf k && isWrite sig))) ||
    (batchOf k' != batchOf k && d == some (batchOf k))

def beforeB (s : State) (k : UnitKey) : Bool :=
  s.queuedSignals.toList.all fun (k', sig) => k' == k || !lt k' k ||
    (batchOf k' == batchOf k && k' != batchOf k && !Laws.Step.groupRoot k' && isWrite sig)

/-- The failing clauses of `Pending` at one queued waiting completion, empty when it holds. -/
def clauseFails (s : State) (d : Option UnitKey) (k : UnitKey) (o : OccurrenceId) : List String :=
  (if holdsItem s o then [] else ["HoldsItem"]) ++ (if shapeB s d k then [] else ["Shape"]) ++
    (if beforeB s k then [] else ["Before"])

def occText (o : OccurrenceId) : String := (repr o).pretty 100000

/-- `Laws.State.RunsBodied`, transcribed: every running Multi-Instance record keys a body occurrence. -/
def runsBodiedB (s : State) : Bool :=
  s.slots.multiInstances.all fun run => s.occurrences.all fun occurrence =>
    occurrence.id != run.occurrence || decide (occurrence.role = .multiInstanceBody)

/-- `Pending`'s failures at `s`, draining `d`. -/
def pendingFails (program : Program) (s : State) (d : Option UnitKey) : List String :=
  (completions s).filterMap fun (k, o) =>
    if !waitingTask program s o then none else
    match clauseFails s d k o with
    | [] => none
    | fs => some s!"{fs} at {keyText k} of {occText o}"

/-- `Establishes`' failures for the unit run under `key` from `s` to `after`, `d` draining after it. -/
def establishesFails (program : Program) (s : State) (key : UnitKey) (d : Option UnitKey) (after : State) :
    List String :=
  (completions after).filterMap fun (k, o) =>
    if !waitingTask program after o then none
    else if completionAt s k o && waitingTask program s o && k != key then none
    else match clauseFails after d k o with
      | [] => none
      | fs => some s!"{fs} at {keyText k} of {occText o}"

/-- The waiting completions `after` holds that the unit did not carry: the ones `Establishes` asks about. -/
def established (program : Program) (s : State) (key : UnitKey) (after : State) : Nat :=
  ((completions after).filter fun (k, o) => waitingTask program after o &&
    !(completionAt s k o && waitingTask program s o && k != key)).length

def cancelledEnds (s : State) (key : UnitKey) : Nat :=
  match s.transitions[key]? with
  | some t => (t.ended.filter fun (_, terminal) => terminal == .cancelled).length
  | none => 0

def begunCount (s : State) : Nat := (s.occurrences.filter (·.begun)).length

def begunWaiting (program : Program) (s : State) : Nat :=
  (s.occurrences.filter fun occ => occ.begun && waitingTask program s occ.id).length

/-! ## Journal: `journal_count` as one predicate the run and its controls share -/

/-- `journal_count`'s failure at one charged action run under `key` from `s` to `after`, `none` when it holds: one
transition more, under a key absent before. -/
def journalFails (s : State) (key : UnitKey) (after : State) : Option String :=
  let fresh := !s.transitions.contains key
  let one := after.transitions.size == s.transitions.size + 1
  let present := after.transitions.contains key
  if fresh && one && present then none else some s!"fresh={fresh} one={one} present={present}"

/-- Three edits of a real edge the journal monitor holds at, each breaking exactly one of its conditions (the key
present before; absent after; two transitions added), injected into `journalFails` itself: dropping any condition from
it lets one through. -/
def journalControls (s : State) (key : UnitKey) (after : State) : List String :=
  match after.transitions[key]? with
  | none => ["control vacuous: no transition under the key"]
  | some t =>
    let other := UnitKey.ofRoot (.finish [] ⟨"journal-control"⟩ 999)
    if s.transitions.contains other || after.transitions.contains other then ["control vacuous: the control key is in use"] else
    let cases : List (String × State × State) := [
      ("the key present before", { s with transitions := s.transitions.insert key t }, { after with transitions := after.transitions.insert other t }),
      ("the key absent after", s, { after with transitions := (after.transitions.erase key).insert other t }),
      ("two transitions added", s, { after with transitions := after.transitions.insert other t })]
    cases.filterMap fun (what, s', after') =>
      if (journalFails s' key after').isNone then some s!"CONTROL-FAILED.journal: the monitor accepts {what}" else none

/-! ## The run -/

/-- The kernel's own schedule (`Step.step`) through every stimulus of a fixture, against the outcomes `expected`
(`ok` or the failure text, per stimulus until the first failure). -/
def kernelRuns (dir name : String) (expected : List String) : IO (List String) := do
  let program ← Run.orFail name (Codec.programFromJson (← Run.readJson s!"{dir}/{name}.program.json"))
  let stimuli ← Run.orFail name (Run.stimuliFromJson (← Run.readJson s!"{dir}/{name}.scenario.json"))
  let admitted := (AdmissionRegistry.admit program).getD "admitted"
  let mut before : Option State := none
  let mut outcomes : List String := []
  for stimulus in stimuli do
    match Step.step Registry.hooks program before stimulus.2.1 with
    | .ok s => before := some s; outcomes := outcomes ++ ["ok"]
    | .error f => outcomes := outcomes ++ [failureText f]; break
  IO.println s!"== kernel {name} ({admitted}): {outcomes}"
  return if outcomes == expected then [] else [s!"kernel {name}: {outcomes}, expected {expected}"]

structure Tally where
  counts : Std.HashMap String Nat := {}
  samples : Array String := #[]

def Tally.bump (t : Tally) (k : String) (n : Nat := 1) : Tally := { t with counts := t.counts.insert k (t.counts.getD k 0 + n) }
def Tally.note (t : Tally) (s : String) : Tally := if t.samples.size < 6 then { t with samples := t.samples.push s } else t

def Tally.text (t : Tally) : String :=
  let ks := (t.counts.toList.map (·.1)).mergeSort (· ≤ ·)
  ", ".intercalate (ks.map fun k => s!"{k}={t.counts.getD k 0}")

/-- Counters whose nonzero value is a finding: each must be declared by the call that expects it, and a declared one
must occur. -/
def findingClass : List String :=
  ["quiet.batchNonempty", "quiet.cancelledNonempty", "node.PendingFails", "journal.fail.", "IDLE-CANCELS",
    "ESTABLISHES-FAIL.", "RAISE-PREMISES-HOLD-BUT-FAIL", "target.PendingFails.", "start.PendingFails", "edge.failed",
    "DIFFER.", "rFails.", "yFails.", "rFailsAfterY.", "LOG-ERASURE-DIFFERS"]

/-- A finding counter's name matched by a declared finding (a prefix), or `.OTHER.` inside `yFailsAfterR`. -/
def isFinding (k : String) : Bool :=
  findingClass.any (k.startsWith ·) || (k.startsWith "yFailsAfterR." && (k.splitOn ".OTHER.").length > 1)

/-- The failures of a tally against its declared findings: every control failure, every undeclared finding, every
declared finding absent. -/
def Tally.judge (t : Tally) (declared : List String) : List String :=
  let nonzero := t.counts.toList.filter (·.2 > 0)
  (nonzero.filter (·.1.startsWith "CONTROL-FAILED")).map (fun (k, n) => s!"{k}={n}") ++
  ((nonzero.filter fun (k, _) => isFinding k && !declared.any (k.startsWith ·)).map fun (k, n) => s!"undeclared finding {k}={n}") ++
  ((declared.filter fun d => !nonzero.any (·.1.startsWith d)).map fun d => s!"declared finding {d} absent")

/-- One closure's counts for the per-witness table. -/
structure Row where
  name : String
  admitted : String := "admitted"
  configurations : Nat := 0
  edges : Nat := 0
  oldKeyMerges : Nat := 0
  compared : Nat := 0
  findings : String := ""
  failures : List String := []

/-- Whether two nodes offer alike and run every offered action alike: the same action, unit key and failure, or
successors equal but for the run log. -/
def alike (g : Graph Cl Action UnitKey) (e e' : List (Action × Except String (UnitKey × Nat))) : Bool :=
  e.length == e'.length && (e.zip e').all fun ((a, r), (a', r')) => a == a' && match r, r' with
    | .error x, .error x' => x == x'
    | .ok (k, j), .ok (k', j') => k == k' && logFree (g.nodes[j]!).cl (g.nodes[j']!).cl
    | _, _ => false

/-- Log erasure outside `orderInvariant`, where no proof makes the run log inert: the nodes (run log kept) equal but for
the log, grouped; a group whose members do not behave `alike` shows erasing the log merges configurations that differ.
Returns the groups, their nodes, the differing groups and the controls' failures. -/
def logErasure (g : Graph Cl Action UnitKey) : Nat × Nat × Nat × List String := Id.run do
  let mut groups := 0
  let mut members := 0
  let mut differ := 0
  for (_, bucket) in g.ids.toList do
    let mut rest := bucket
    while !rest.isEmpty do
      let r := rest.head!
      let (same, other) := rest.partition fun j => logFree (g.nodes[r]!).cl (g.nodes[j]!).cl
      rest := other
      if same.length > 1 then
        groups := groups + 1
        members := members + same.length
        if !(same.all fun j => alike g (g.nodes[r]!).edges (g.nodes[j]!).edges) then differ := differ + 1
  -- controls: a node against itself with an offer dropped, and with a successor replaced by one the log does not explain
  let mut fails : List String := []
  match g.nodes.toList.zipIdx.find? fun (n, _) => n.edges.any fun (_, r) => r.isOk with
  | some (n, i) =>
    if alike g n.edges n.edges.dropLast then fails := "CONTROL-FAILED.logErasure: alike despite a dropped offer" :: fails
    let swapped := n.edges.map fun (a, r) => (a, match r with | .ok (k, _) => .ok (k, i) | e => e)
    if alike g n.edges swapped then fails := "CONTROL-FAILED.logErasure: alike despite a changed successor" :: fails
  | none => fails := "control vacuous: no node with a successful edge" :: fails
  return (groups, members, differ, fails)

/-- Every monitor over the closure of stimulus `at_` of fixture `name`, exhaustively over its reachable configurations;
`unadmitted` probes a model admission refuses, as a latent case for when its refusal lifts, never evidence about the
admitted surface; `declared` names the findings expected. -/
def monitor (dir name : String) (at_ : Nat) (declared : List String := []) (unadmitted := false)
    (refusal : Option String := none) : IO Row := do
  let (refused, program, _, _, ctx, c0) ← load dir name at_
  let mut row : Row := { name := s!"{name}@{at_}" }
  match refused, unadmitted, refusal with
  | some r, _, some e =>
    IO.println s!"== {name} stimulus {at_}: refused at admission ({r}){if r == e then ", as expected" else ""}"
    return { row with admitted := s!"refused {r}", failures := if r == e then [] else [s!"refused {r}, expected {e}"] }
  | some r, true, none => row := { row with admitted := s!"unadmitted ({r})" }
  | some r, false, none => return { row with admitted := s!"refused {r}", failures := [s!"unexpected refusal {r}"] }
  | none, true, _ => return { row with failures := ["admitted, expected a refusal"] }
  | none, false, some e => return { row with failures := [s!"admitted, expected refusal {e}"] }
  | none, false, none => pure ()
  let E := realExplorer ctx
  let (root, g) := explore E c0 {}
  let mut t : Tally := {}
  -- start: `Establishing`'s first conjunct
  let startFails := pendingFails program c0.state none
  t := t.bump "start.waitingCompletions" ((completions c0.state).filter (fun (_, o) => waitingTask program c0.state o)).length
  t := t.bump "start.PendingFails" startFails.length
  for f in startFails do t := t.note s!"START {f}"
  let mut journalControlled := false
  for i in [0:g.nodes.size] do
    let n := g.nodes[i]!
    let s := n.cl.state
    t := t.bump "nodes"
    if !s.batchSignals.isEmpty then t := (t.bump "quiet.batchNonempty").note s!"batch nonempty at node {i}"
    if !s.draft.cancelled.isEmpty then t := (t.bump "quiet.cancelledNonempty").note s!"draft.cancelled at node {i}"
    let pf := pendingFails program s n.cl.draining
    if !pf.isEmpty then t := (t.bump "node.PendingFails" pf.length).note s!"node {i} Pending {pf}"
    if begunWaiting program s > 0 then t := t.bump "node.withBegunWaitingTask"
    -- one action offered twice (a group root both `enabledUnits` and `rootFirst` offer) reaches one target
    let acts := n.edges.map (·.1)
    for a in acts.eraseDups do
      let targets := (n.edges.filter (·.1 == a)).map fun (_, r) => match r with
        | .ok (_, j) => toString j
        | .error e => e
      if targets.length > 1 then
        t := t.bump "control.sameActionOfferedTwice"
        if targets.eraseDups.length > 1 then t := t.bump "CONTROL-FAILED.oneActionTwoTargets"
    for a in acts do
      if acts.any fun b => actKey b == actKey a && !(b == a) then t := t.bump "oldActionKeyClash"
    for (a, r) in n.edges do
      match r with
      | .error e => t := (t.bump "edge.failed").note s!"node {i} --{kindOf a}--> {e}"
      | .ok (key, j) =>
        let after := (g.nodes[j]!).cl
        let kind := kindOf a
        t := t.bump s!"edge.{kind}"
        match journalFails s key after.state with
        | some why => t := (t.bump s!"journal.fail.{kind}").note s!"journal {kind} {keyText key} {why}"
        | none =>
          if !journalControlled then
            journalControlled := true
            for f in journalControls s key after.state do t := (t.bump "CONTROL-FAILED.journal").note f
        let ce := cancelledEnds after.state key
        if ce > 0 then t := t.bump s!"cancelledEnds.{kind}" ce
        if kind == "idle" then
          if ce > 0 then t := (t.bump "IDLE-CANCELS").note s!"idle {keyText key} cancels {ce} at node {i}"
          if begunCount s > 0 then t := t.bump "idle.besideBegun"
          if begunWaiting program s > 0 then t := t.bump "idle.besideBegunWaitingTask"
          if begunWaiting program after.state > 0 then t := t.bump "idle.begunWaitingTaskSurvives"
        -- `Establishes`
        let asked := established program s key after.state
        if asked > 0 then t := t.bump s!"establishes.asked.{kind}" asked
        let ef := establishesFails program s key after.draining after.state
        if !ef.isEmpty then
          t := (t.bump s!"ESTABLISHES-FAIL.{kind}" ef.length).note s!"node {i} --{kind} {keyText key}--> {j}: {ef}"
        -- `raiseUnit_establishes`'s closure-level premises at every raise unit: the raise alone in the queue, its host
        -- holding its item, `RunsBodied` where it leaves. All three holding while (E) fails would refute the theorem
        -- or show a branch other than the host-caught one ran.
        if let .unit (.signal _ (.raise _ origin) _) := a then
          let alone := s.queuedSignals.size == 1
          let hostHolds := match origin.host with
            | some h => holdsItem s h
            | none => true
          let bodied := runsBodiedB after.state
          t := t.bump s!"raise.premise.alone.{alone}"
          t := t.bump s!"raise.premise.hostHolds.{hostHolds}"
          t := t.bump s!"raise.premise.bodied.{bodied}"
          if alone && hostHolds && bodied && !ef.isEmpty then
            t := (t.bump "RAISE-PREMISES-HOLD-BUT-FAIL").note s!"raise {keyText key} at node {i}: {ef}"
        -- the clause as the carrier needs it, at the target
        if !(pendingFails program after.state after.draining).isEmpty then t := t.bump s!"target.PendingFails.{kind}"
  if !journalControlled then t := t.bump "control.journalVacuous"
  -- Controls: the Pending monitor fails once a queued waiting completion loses its items; interning, `==` and
  -- `Graph.step` keep every injected collision apart.
  let withWaiting := g.nodes.toList.filter fun n => (completions n.cl.state).any fun (_, o) => waitingTask program n.cl.state o
  match withWaiting.head? with
  | some n =>
    let stripped := { n.cl.state with openItems := ∅ }
    if (pendingFails program stripped n.cl.draining).isEmpty then t := t.bump "CONTROL-FAILED.pendingBlind"
    else t := t.bump "control.pendingSeesItemLoss"
  | none => t := t.bump "control.noWaitingCompletion"
  for f in collisionControls E c0 do t := (t.bump "CONTROL-FAILED.collision").note f
  let dups := g.duplicates E
  if dups > 0 then t := t.bump "CONTROL-FAILED.duplicateNodes" dups
  -- outside `orderInvariant` the nodes keep the run log; erasing it is checked, not assumed
  if !orderInvariant ctx then
    let (groups, members, differ, fails) := logErasure g
    let (_, gFree) := explore { E with same := logFree } c0 {}
    t := t.bump "logErasure.groups" groups
    t := t.bump "logErasure.nodesInGroups" members
    t := t.bump "logErasure.logFreeConfigurations" gFree.nodes.size
    if differ > 0 then t := (t.bump "LOG-ERASURE-DIFFERS" differ).note s!"{differ} groups equal but for the log behave differently"
    for f in fails do t := (t.bump "CONTROL-FAILED.logErasure").note f
  let edges := g.nodes.foldl (init := 0) fun n node => n + node.edges.length
  IO.println s!"== {name} stimulus {at_}{if orderInvariant ctx then "" else " (outside orderInvariant: run log kept)"}: root {root}, {g.nodes.size} configurations, {edges} edges (exhaustive), old-key merges resolved {g.collisions}, typed comparisons {g.compared}\n   {t.text}"
  for s in t.samples do IO.println s!"   ! {s.take 700}"
  let fails := t.judge declared
  for f in fails do IO.println s!"   FAIL {f}"
  let found := (t.counts.toList.filter fun (k, n) => n > 0 && isFinding k).map fun (k, n) => s!"{k}={n}"
  return { row with
    configurations := g.nodes.size, edges, oldKeyMerges := g.collisions, compared := g.compared
    findings := ", ".intercalate (found.mergeSort (· ≤ ·)), failures := fails }

/-! ## RootY, evaluated: a body's finish root against another unit at one configuration

At every configuration where the finish root `r` of a Multi-Instance body (a `complete` signal under a `finish` group
key) is offered, and for every other unit `y` the state holds (an idle check or a queued token, offered or not), run
`r;y` and `y;r` and compare the configurations reached by the explorer's `same` (equal but for the run log under
`orderInvariant`): RootY's literal form at the micro-step boundary. A pair where `y` no longer runs after `r` is counted
and classified by whether `r`'s completing occurrence owns `y`'s scope (`ownSubtree`) or not (`OTHER`). -/

def isFinishRoot : Action → Bool
  | .unit (.signal u (.complete _ _ _ _) _) => Laws.Step.groupRoot u && match u.path with
    | .finish _ _ :: _ => true
    | [] => match u.root with | .finish _ _ _ => true | _ => false
    | _ => false
  | _ => false

def rootY (dir name : String) (at_ : Nat) (declared : List String := []) : IO Row := do
  let (_, _, _, _, ctx, c0) ← load dir name at_
  let E := realExplorer ctx
  let (_, g) := explore E c0 {}
  let mut t : Tally := {}
  for i in [0:g.nodes.size] do
    let os := (g.nodes[i]!).edges.map (·.1)
    for r in os.filter isFinishRoot do
      -- `y` ranges over every unit the state holds, offered or not: a queued finish root forces every signal ahead of
      -- an idle check or token, so the shifted square's `y` is never offered beside `r`, yet runs after it.
      let st := (g.nodes[i]!).cl.state
      let held : List Action := (Step.idleChecks st).map (fun sc => .unit (.idle sc)) ++
        st.queuedTokens.toList.map (fun (u, tok) => .unit (.token u tok))
      t := t.bump "finishRootsOffered"
      for y in held do
        if y == r then continue
        t := t.bump s!"pairs.{kindOf y}"
        let c := (g.nodes[i]!).cl
        match E.run r c, E.run y c with
        | .ok (_, a), .ok (_, b) =>
          match E.run y a, E.run r b with
          | .ok (_, ry), .ok (_, yr) =>
            if E.same ry yr then t := t.bump s!"equal.{kindOf y}"
            else t := (t.bump s!"DIFFER.{kindOf y}").note s!"node {i}: {actText r} / {actText y}"
          | .error e, _ =>
            -- is `y`'s scope owned, through its scope parents, by the occurrence `r` completes (r's own subtree)?
            let own : Bool := match r, y with
              | .unit (.signal _ (.complete o _ _ _) _), .unit (.idle sc) =>
                let rec up (fuel : Nat) (id : ScopeOccurrenceId) : Bool := match fuel with
                  | 0 => false
                  | f + 1 => match c.state.scopes.find? (·.id == id) with
                    | none => false
                    | some e => e.occurrence == some o || (match e.parent with | some p => up f p | none => false)
                up 64 sc.id
              | _, _ => false
            t := t.bump s!"yFailsAfterR.{kindOf y}.{if own then "ownSubtree" else "OTHER"}.{e}"
          | _, .error e => t := t.bump s!"rFailsAfterY.{kindOf y}.{e}"
        | .error e, _ => t := t.bump s!"rFails.{e}"
        | _, .error e => t := t.bump s!"yFails.{kindOf y}.{e}"
  let dups := g.duplicates E
  if dups > 0 then t := t.bump "CONTROL-FAILED.duplicateNodes" dups
  IO.println s!"== RootY {name} stimulus {at_}: {g.nodes.size} configurations\n   {t.text}"
  for s in t.samples do IO.println s!"   ! {s.take 500}"
  let fails := t.judge declared
  for f in fails do IO.println s!"   FAIL {f}"
  let found := (t.counts.toList.filter fun (k, n) => n > 0 && (isFinding k || k.startsWith "yFailsAfterR.")).map fun (k, n) => s!"{k}={n}"
  return {
    name := s!"RootY {name}@{at_}", configurations := g.nodes.size
    edges := g.nodes.foldl (init := 0) fun n node => n + node.edges.length, oldKeyMerges := g.collisions
    compared := g.compared, findings := ", ".intercalate (found.mergeSort (· ≤ ·)), failures := fails }

end K5bInd3


open K5bInd3

def old := "spikes/k5b-induction/fixtures"
def new := "spikes/k5b-induction2/fixtures"
def mine := "spikes/k5b-induction3/fixtures"

/-- A closure that must fail to load with `what` in its message (an admission refusal or an opening the kernel rejects). -/
def expectThrow (name what : String) (run : IO Row) : IO Row := do
  try
    let row ← run
    return { row with failures := row.failures ++ [s!"expected a failure containing {what}"] }
  catch e =>
    let text := toString e
    IO.println s!"== {name}: {text} (expected)"
    return { name, admitted := text, failures := if (text.splitOn what).length > 1 then [] else [s!"failed otherwise: {text}"] }

/-- `lis-own` and `lis-own-par` (CE-3, unadmitted): the raise caught by its own listener's boundary. -/
def raiseCaughtByOwnListener : List String := ["ESTABLISHES-FAIL.raise", "node.PendingFails", "target.PendingFails.raise"]

/-- `ext-def-*` (CE-2): a Conditional firing the write unit queued sits before the host's raised completion. -/
def writeAheadOfRaise : List String := ["ESTABLISHES-FAIL.raise", "node.PendingFails", "target.PendingFails.raise"]

/-- The kernel's own schedule through a fixture, as a row. -/
def kernelRow (dir name : String) (expected : List String) : IO Row := do
  return { name := s!"kernel {name}", failures := ← kernelRuns dir name expected }

/-- Run every closure, then print the table; fails (so the evaluation, and the command, exit nonzero) on any failure,
an exception or a control's included. -/
def runAll (runs : List (String × IO Row)) : IO Unit := do
  let mut rows : Array Row := #[]
  let mut fails : Array String := #[]
  for (name, run) in runs do
    try
      let row ← run
      rows := rows.push row
      for f in row.failures do fails := fails.push s!"{row.name}: {f}"
    catch e => fails := fails.push s!"{name}: exception {e}"
  IO.println "| closure | admitted | configurations / edges | old-key merges | typed comparisons | findings (nonzero) | failures |"
  IO.println "|---|---|---|---|---|---|---|"
  for r in rows do
    IO.println s!"| {r.name} | {r.admitted} | {r.configurations} / {r.edges} | {r.oldKeyMerges} | {r.compared} | {r.findings} | {r.failures.length} |"
  for f in fails do IO.println s!"FAIL {f.take 800}"
  IO.println s!"SUMMARY: {rows.size} closures, {fails.size} failures"
  if fails.size > 0 then throw (IO.userError s!"{fails.size} failures")

#eval runAll [
    ("comp-idle@1", monitor mine "comp-idle" 1),
    ("comp-idle@2", monitor mine "comp-idle" 2),
    ("comp-seq@1", monitor mine "comp-seq" 1),
    ("comp-seq@2", monitor mine "comp-seq" 2),
    ("mi-idle@0", monitor mine "mi-idle" 0),
    ("mi-idle@1", monitor mine "mi-idle" 1),
    ("mi-idle@2", monitor mine "mi-idle" 2),
    ("eff-err@1", monitor mine "eff-err" 1),
    -- refused at admission, and not monitored, already in gate 2c's run, whose `attempt` printed the refusal and went on
    ("eff-err-mi@1", monitor mine "eff-err-mi" 1 (refusal := some "multiInstance.instanceResult")),
    -- its effect result is rejected at opening, already in gate 2c's run, which likewise printed it and went on
    ("eff-err-out@1", expectThrow "eff-err-out@1" "rejected error-path-outputs-not-accepted" (monitor mine "eff-err-out" 1)),
    ("eff-err-up@1", monitor mine "eff-err-up" 1),
    ("eff-err-esp@1", monitor mine "eff-err-esp" 1),
    ("eff-err-none@1", monitor mine "eff-err-none" 1),
    ("eff-ok@1", monitor mine "eff-ok" 1),
    ("eff-ok@2", monitor mine "eff-ok" 2),
    -- `declarationDepthFirst`: the nodes keep the run log, and log erasure is checked; CE-2 (a write unit ahead of the
    -- raise) and, on the two boundary witnesses, CE-1's failing edges
    ("ext-def-par@1", monitor mine "ext-def-par" 1 writeAheadOfRaise),
    ("ext-def-bnd@1", monitor mine "ext-def-bnd" 1 (writeAheadOfRaise ++ ["edge.failed", "target.PendingFails.fire"])),
    ("ext-def-bnd-par@1", monitor mine "ext-def-bnd-par" 1 (writeAheadOfRaise ++ ["edge.failed", "target.PendingFails.fire"])),
    ("lis-own@1", monitor mine "lis-own" 1 raiseCaughtByOwnListener (unadmitted := true)),
    ("lis-own-par@1", monitor mine "lis-own-par" 1 raiseCaughtByOwnListener (unadmitted := true)),
    ("RootY m12-two@1", rootY old "m12-two" 1),
    ("RootY m12-nested@1", rootY old "m12-nested" 1),
    ("RootY root-two@0", rootY new "root-two" 0),
    ("RootY root-mid@0", rootY new "root-mid" 0),
    ("RootY term-mi@0", rootY new "term-mi" 0),
    ("RootY mi-idle@0", rootY mine "mi-idle" 0),
    ("RootY mi-idle@2", rootY mine "mi-idle" 2),
    -- Gate 2b's committing witnesses.
    ("b9-one@0", monitor old "b9-one" 0),
    ("b9-both@0", monitor old "b9-both" 0),
    ("m12-two@1", monitor old "m12-two" 1),
    ("m12-nested@1", monitor old "m12-nested" 1),
    ("YZW-71@5", monitor old "YZW-71" 5),
    ("ZYW-71@5", monitor old "ZYW-71" 5),
    ("c-deep@5", monitor old "c-deep" 5),
    ("b8-waitZ-YZW-plain@6", monitor old "b8-waitZ-YZW-plain" 6),
    ("joins2@0", monitor new "joins2" 0),
    ("joins2-uneven@0", monitor new "joins2-uneven" 0),
    ("root-mid@0", monitor new "root-mid" 0),
    ("root-two@0", monitor new "root-two" 0),
    ("term-sub@0", monitor new "term-sub" 0),
    ("term-mi@0", monitor new "term-mi" 0),
    -- CE-1: the kernel's own schedule fails at stimulus 1 of the two boundary witnesses
    ("kernel ext-def-par", kernelRow mine "ext-def-par" ["ok", "ok"]),
    ("kernel ext-def-bnd", kernelRow mine "ext-def-bnd" ["ok", "semanticFailure queued-work-occurrence-gone"]),
    ("kernel ext-def-bnd-par", kernelRow mine "ext-def-bnd-par" ["ok", "semanticFailure queued-work-occurrence-gone"])]
