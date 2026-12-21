import Lean
import Kernel.Proofs.Concurrency
import Kernel.Run

/-! # Spike (K5b gate 2b): the induction's premise evaluated by typed configurations

Gate 2 (`spikes/k5b-induction/Induction.lean`) proves the charged induction from `Square`, a premise about pairs of
offered actions. This file evaluates that premise on every reachable configuration of each witness closure, and
commit-or-refuse and uniform fuel beside it, with every count trustworthy only as far as its identities: configurations
and actions compare as complete typed values (a printed key only finds candidates), a square closes only once both its
legs are replayed with equal charged lengths and related ends, and every control is injected into the predicates the run
uses. Shapes gate 2 did not sample run too: two jointly ready joins, failure inside a burst (commit-or-refuse: every
schedule fails, its code free to differ), a Terminate End inside a stretch, and group roots arising mid-burst. Any
failure, exception included, fails the evaluation, so the command exits nonzero. Run from the repository root:
`./scripts/lake.sh env lean spikes/k5b-induction2/FullState.lean`. -/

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

namespace K5bInd2

open Kernel Kernel.Step K5bCheck

/-! ## The square, by typed configurations

`Square` (`spikes/k5b-induction/Induction.lean`) asks, at a configuration `c` with two distinct offered actions `x`
(which ran) and `y`: a guided `ps` after `x`, and after `y` a `qs` of the same length, the two ends related by `Close`.
The graph only proposes candidates: `x`'s stretch until `y` is offered again (`fx`), `y`'s until `x` is (`fy`), `y` after
`fx` and its own stretch to quiet (`fy'`), so `ps := fx ++ y :: fy'`; then the canonical `qs := fy ++ x :: fx` (asked
only when `|fy| = |fy'|`, else its length differs from `ps`'s), the common tail `qs := x :: fy'` (asked only when
`fx = []`, the one case its length is `ps`'s), else a searched `qs` of `ps`'s length. A candidate counts only after
`verify` replays both legs from `c` itself, every action offered where it starts and succeeding, with equal charged
lengths asserted first and the ends compared by the explorer's `close`. -/

section Square
variable {γ α κ : Type} [Inhabited γ] [BEq α]

/-- A pair's verdict. `broken`: the graph accepted a candidate the replay refused, a defect of the checker. -/
inductive Verdict (α : Type) where
  | closed (shape how : String) (ps qs : List α)
  | opened (why : String)
  | unchecked (why : String)
  | capped (why : String)
  | broken (why : String)

def Verdict.tag : Verdict α → String
  | .closed .. => "closed" | .opened _ => "open" | .unchecked _ => "unchecked" | .capped _ => "capped"
  | .broken _ => "broken"

/-- Run `as` from `c` through the explorer itself (no graph): each action offered where it starts, and succeeding. -/
def replay (E : Explorer γ α κ) : γ → List α → Except String γ
  | c, [] => .ok c
  | c, a :: as =>
    if (E.offers c).contains a then
      match E.run a c with
      | .ok (_, c') => replay E c' as
      | .error e => .error s!"{E.text a} failed: {e}"
    else .error s!"{E.text a} not offered"

/-- `Square`'s conclusion for one candidate, replayed: `|qs| = |ps|` first, then `x;ps` and `y;qs` from `c`, then
`close` at their ends. -/
def verify (E : Explorer γ α κ) (c : γ) (x y : α) (ps qs : List α) : Except String Unit := do
  unless ps.length == qs.length do throw s!"unequal charged lengths: x-leg {1 + ps.length}, y-leg {1 + qs.length}"
  if x == y then throw "x = y"
  let m ← replay E c (x :: ps)
  let m' ← replay E c (y :: qs)
  unless E.close m m' do throw "the legs' ends are not related by Close"

/-- A forced stretch, the first offered action each time, until `other` is offered (with `other := none`: until quiet);
at most `cap` actions. -/
partial def stretch (E : Explorer γ α κ) (g : Graph γ α κ) (cap i : Nat) (acc : List α) (other : Option α) :
    Except (Verdict α) (List α × Nat) :=
  let os := g.offered i
  let done := match other with
    | some o => os.contains o
    | none => E.quiet (g.nodes[i]!).cl
  if done then .ok (acc.reverse, i)
  else if acc.length ≥ cap then .error (.capped s!"stretch longer than {cap}")
  else match os with
    | a :: _ => match g.step i a with
      | some j => stretch E g cap j (a :: acc) other
      | none => .error (.unchecked s!"stretch step {E.text a} failed")
    | [] => .ok (acc.reverse, i)

def runs (g : Graph γ α κ) : Nat → List α → Option Nat
  | i, [] => some i
  | i, a :: as => (g.step i a).bind (runs g · as)

/-- A run of `n` actions from `i` ending `close`-related to node `m`'s configuration, if any (the searched `qs`). -/
partial def findPath (E : Explorer γ α κ) (g : Graph γ α κ) (m n i : Nat) (memo : Std.HashMap (Nat × Nat) Bool) :
    Option (List α) × Std.HashMap (Nat × Nat) Bool :=
  if memo[(i, n)]? == some false then (none, memo) else
  match n with
  | 0 => if E.close (g.nodes[m]!).cl (g.nodes[i]!).cl then (some [], memo) else (none, memo.insert (i, 0) false)
  | n + 1 =>
    let (found, memo) := (g.nodes[i]!).edges.foldl (init := (none, memo)) fun (found, memo) (a, r) =>
      match found, r with
      | some p, _ => (some p, memo)
      | none, .ok (_, j) => let (p, memo) := findPath E g m n j memo; (p.map (a :: ·), memo)
      | none, .error _ => (none, memo)
    (found, if found.isNone then memo.insert (i, n + 1) false else memo)

/-- The square at node `i` for `x`, `y`. `shape` names a closed pair's exchange shape from the configuration after `x`,
`x`, `y`, `fx`, `fy`, `fy'` and how it closed. -/
def square (E : Explorer γ α κ) (g : Graph γ α κ) (shape : γ → α → α → List α → List α → List α → String → String)
    (i : Nat) (x y : α) : Verdict α :=
  match go with
  | .ok v => v
  | .error v => v
where
  go : Except (Verdict α) (Verdict α) := do
    let cap := g.nodes.size + 1
    let some a := g.step i x | throw (.unchecked "x fails")
    let (fx, ax) ← stretch E g cap a [] (some y)
    let some b := g.step i y | throw (.opened "y fails")
    let (fy, _) ← stretch E g cap b [] (some x)
    let some ay := g.step ax y | throw (.unchecked "y fails after x's stretch")
    let (fy', m) ← stretch E g cap ay [] none
    let ps := fx ++ y :: fy'
    let c := (g.nodes[i]!).cl
    let label := shape (g.nodes[a]!).cl x y fx fy fy'
    let candidates : List (String × List α) :=
      (if fy.length == fy'.length then [("canonical", fy ++ x :: fx)] else []) ++
      (if fx.isEmpty then [("common tail", x :: fy')] else [])
    for (how, qs) in candidates do
      if let some m' := runs g b qs then
        if E.close (g.nodes[m]!).cl (g.nodes[m']!).cl then
          let how := if how == "canonical" && !E.same (g.nodes[m]!).cl (g.nodes[m']!).cl then "canonical (Inert)" else how
          match verify E c x y ps qs with
          | .ok () => return .closed (label how) how ps qs
          | .error e => throw (.broken s!"{how}: the graph closed it, the replay refused: {e}")
    match (findPath E g m ps.length b {}).1 with
    | some qs => match verify E c x y ps qs with
      | .ok () => return .closed (label "searched") "searched" ps qs
      | .error e => throw (.broken s!"searched: the graph closed it, the replay refused: {e}")
    | none => throw (.opened s!"|fx|={fx.length} |fy|={fy.length} |fy'|={fy'.length}: {E.text x};{ps.map E.text}")

/-- The charged lengths of every complete run from `i`, its terminal nodes and its failure codes, memoized by number. -/
partial def lengths (g : Graph γ α κ) (i : Nat) (memo : Std.HashMap Nat (List Nat × List Nat × List String)) :
    (List Nat × List Nat × List String) × Std.HashMap Nat (List Nat × List Nat × List String) :=
  match memo[i]? with
  | some r => (r, memo)
  | none =>
    let n := g.nodes[i]!
    let (r, memo) := match n.edges with
      | [] => (([0], [i], []), memo)
      | es => es.foldl (init := (([], [], []), memo)) fun ((ls, ends, fails), memo) (p : α × Except String (κ × Nat)) =>
        match p.2 with
        | .ok (_, j) => let ((ls', ends', fails'), memo) := lengths g j memo
          (((ls ++ ls'.map (· + 1)).eraseDups, (ends ++ ends').eraseDups, (fails ++ fails').eraseDups), memo)
        | .error code => ((ls, ends, (fails ++ [code]).eraseDups), memo)
    (r, memo.insert i r)

/-- Representatives of the end classes under `close` (an equivalence where it is proved one). -/
def endClasses (E : Explorer γ α κ) (g : Graph γ α κ) (ends : List Nat) : List Nat :=
  ends.foldl (init := []) fun reps e => if reps.any (fun r => E.close (g.nodes[r]!).cl (g.nodes[e]!).cl) then reps else reps ++ [e]

/-- The metered outcomes at fuel `F` over every schedule; a failure carries its code. -/
partial def metered (g : Graph γ α κ) (F i : Nat) (memo : Std.HashMap (Nat × Nat) (List String)) :
    List String × Std.HashMap (Nat × Nat) (List String) :=
  match memo[(i, F)]? with
  | some r => (r, memo)
  | none =>
    let (r, memo) := match (g.nodes[i]!).edges, F with
      | [], _ => (["commit"], memo)
      | _, 0 => (["stop"], memo)
      | es, F + 1 => es.foldl (init := ([], memo)) fun (r, memo) (p : α × Except String (κ × Nat)) => match p.2 with
        | .ok (_, j) => let (r', memo) := metered g F j memo; ((r ++ r').eraseDups, memo)
        | .error code => ((r ++ [s!"fail({code})"]).eraseDups, memo)
    (r, memo.insert (i, F) r)

end Square

/-! ### The classifier's controls on systems built to break it

Toy systems, states numbered, actions named, run through the same `explore`, `square` and `verify`: the finding's
common-tail example (`x;r;y` and `y;x` meet, lengths 3 and 2, so `fx = [r]`), its canonical twin (`x;y;s` and `y;x`
meet, `|fy| = 0`, `|fy'| = 1`), and a disjoint diamond that must still close. -/

def toy (moves : List (Nat × String × Nat)) (loud : List Nat) : Explorer Nat String Unit where
  offers s := (moves.filter (·.1 == s)).map (·.2.1)
  run a s := match moves.find? fun (s', a', _) => s' == s && a' == a with
    | some (_, _, t) => .ok ((), t)
    | none => .error "no move"
  key s := toString s
  same := (· == ·)
  close := (· == ·)
  quiet s := !loud.contains s
  text a := a

def toyShape (_ : Nat) (_ _ : String) (_ _ _ : List String) (how : String) : String := how

/-- The classifier's control failures. -/
def classifierControls : List String := Id.run do
  let mut fails : List String := []
  let cases : List (String × List (Nat × String × Nat) × List Nat × Bool) := [
    ("common tail with fx = [r]", [(0, "x", 1), (0, "y", 2), (1, "r", 3), (3, "y", 4), (2, "x", 4)], [], false),
    ("canonical with |fy| ≠ |fy'|", [(0, "x", 1), (0, "y", 4), (1, "y", 2), (2, "s", 3), (4, "x", 3)], [2], false),
    ("disjoint diamond", [(0, "x", 1), (0, "y", 2), (1, "y", 3), (2, "x", 3)], [], true)]
  for (what, moves, loud, closes) in cases do
    let E := toy moves loud
    let (root, g) := explore E 0 {}
    match square E g toyShape root "x" "y", closes with
    | .closed _ how ps qs, false => fails := s!"CONTROL-FAILED: {what} closed ({how}, |ps|={ps.length}, |qs|={qs.length})" :: fails
    | .closed .., true => pure ()
    | .opened _, false => pure ()
    | v, _ => fails := s!"CONTROL-FAILED: {what} gave {v.tag}" :: fails
  -- `verify` alone: an unequal-length pair of legs that meet, and an equal-length pair that does not
  let E := toy [(0, "x", 1), (0, "y", 2), (1, "r", 3), (3, "y", 4), (2, "x", 4)] []
  match verify E 0 "x" "y" ["r", "y"] ["x"] with
  | .error e => if !e.startsWith "unequal charged lengths" then fails := s!"CONTROL-FAILED: verify refused unequal lengths for another reason: {e}" :: fails
  | .ok () => fails := "CONTROL-FAILED: verify accepted legs of lengths 3 and 2" :: fails
  let E := toy [(0, "x", 1), (0, "y", 2), (1, "y", 3), (2, "x", 4)] []
  match verify E 0 "x" "y" ["y"] ["x"] with
  | .error e => if !e.startsWith "the legs' ends" then fails := s!"CONTROL-FAILED: verify refused different ends for another reason: {e}" :: fails
  | .ok () => fails := "CONTROL-FAILED: verify accepted different ends" :: fails
  return fails

/-! ## The kernel closures -/

def isRoot (c : Cl) : Action → Bool
  | .unit (.signal u _ _) => (Proofs.Concurrency.rootFirst c.state).any fun
    | .signal u' _ _ => u' == u
    | _ => false
  | _ => false

def batchKey? : Action → Option UnitKey
  | .unit (.signal u _ _) => some (Step.batchOf u)
  | _ => none

/-- The exchange shape that closes the pair: `disjoint` and `group` (`ofDisjoint`: `ps = [y]`, a group if `x`, `y` are
signals of one batch), `shifted` (`x`'s stretch is one root, `y`'s empty: `ofShifted`), `three-step` (one action after
both: `ofThreeStep`), `stretch` (other canonical stretches: `ofStretches`), `common-tail` (`x;y;w ≡ y;x;w`:
`ofCommonTail`), `drained` (only a searched `qs` closes it: `Square`'s general existential). -/
def shapeOf (ax : Cl) (x y : Action) (fx fy fy' : List Action) (how : String) : String :=
  if how == "searched" then "drained"
  else if how == "common tail" then (if fy'.length == 1 then "three-step" else "common-tail")
  else if fx.isEmpty && fy.isEmpty && fy'.isEmpty then
    (if (batchKey? x).isSome && batchKey? x == batchKey? y then "group" else "disjoint")
  else if fx.length == 1 && fy.isEmpty && fy'.isEmpty && (fx.head?.map (isRoot ax)).getD false then "shifted"
  else if fx.isEmpty && fy.isEmpty && fy'.length == 1 then "three-step"
  else "stretch"

def withSteps (program : Program) (n : Nat) : Program :=
  { program with options := { program.options with bounds := { program.options.bounds with closureSteps := n } } }

def kernelText : Except Failure State → String
  | .ok s => s!"committed {s.status.statusName}"
  | .error f => failureText f

/-- One closure's counts for the per-witness table. -/
structure Row where
  name : String
  admitted : String := "admitted"
  configurations : Nat := 0
  edges : Nat := 0
  oldKeyMerges : Nat := 0
  compared : Nat := 0
  attempted : Nat := 0
  inDomain : Nat := 0
  closed : Nat := 0
  shapes : List (String × Nat) := []
  opened : Nat := 0
  unchecked : Nat := 0
  outside : Nat := 0
  capped : Nat := 0
  broken : Nat := 0
  oldActKeyClashes : Nat := 0
  failures : List String := []

def shapeNames : List String := ["disjoint", "group", "shifted", "three-step", "common-tail", "stretch", "drained"]

/-- Check the closure of stimulus `at_` of fixture `name`. `expectFail`: every complete run fails (commit-or-refuse's
negative side); `refusal`: admission refuses the model with this code. Every unexpected outcome is a failure. -/
def check (dir name : String) (at_ : Nat) (fuels : List Nat) (expectFail : Bool := false) (refusal : Option String := none) :
    IO Row := do
  let (refused, program, before, input, ctx, c0) ← load dir name at_
  let mut row : Row := { name := s!"{name}@{at_}" }
  match refused, refusal with
  | some r, some e =>
    row := { row with admitted := s!"refused {r}" }
    if r != e then row := { row with failures := [s!"refused {r}, expected {e}"] }
    IO.println s!"== {name} stimulus {at_}: refused at admission ({r}), as expected"
    return row
  | some r, none => return { row with admitted := s!"refused {r}", failures := [s!"unexpected refusal {r}"] }
  | none, some e => return { row with failures := [s!"admitted, expected refusal {e}"] }
  | none, none => pure ()
  let mut fails : List String := []
  let E := realExplorer ctx
  unless orderInvariant ctx do fails := fails ++ ["not orderInvariant: no proved quotient; nodes include the run log"]
  let (root, g) := explore E c0 {}
  let edges := g.nodes.foldl (init := 0) fun n node => n + node.edges.length
  let dups := g.duplicates E
  if dups > 0 then fails := fails ++ [s!"{dups} node pairs `same` relates"]
  if g.nodes.toList.zipIdx.any (fun (n, i) => n.edges.any fun (_, r) => r.toOption.map (·.2) == some i) then
    fails := fails ++ ["a step returns to its own configuration"]
  -- completable nodes (some complete run reaches a terminal configuration)
  let mut memoL : Std.HashMap Nat (List Nat × List Nat × List String) := {}
  let ((ls, ends, codes), memo') := lengths g root memoL
  memoL := memo'
  let classes := endClasses E g ends
  IO.println s!"== {name} stimulus {at_}: {g.nodes.size} configurations, {edges} edges (exhaustive); old-key merges resolved {g.collisions}, typed comparisons {g.compared}; complete-run lengths {ls}, {classes.length} end classes, failure codes {codes}"
  if expectFail then
    if !ends.isEmpty then fails := fails ++ ["COUNTEREXAMPLE: a schedule commits where every schedule should fail"]
    if codes.isEmpty then fails := fails ++ ["no failure code where every schedule should fail"]
  else
    if classes.length != 1 then fails := fails ++ [s!"{classes.length} end classes"]
    if !codes.isEmpty then fails := fails ++ [s!"a schedule fails: {codes}"]
  let mut sq : Array (Nat × Action × Action × Verdict Action) := #[]
  let mut midRoot := 0
  let mut clash := 0
  for i in [0:g.nodes.size] do
    let os := g.offered i
    let c := (g.nodes[i]!).cl
    for x in os do
      for y in os do
        if x == y then continue
        if actKey x == actKey y then clash := clash + 1
        if c.draining.isSome && (isRoot c x || isRoot c y) then midRoot := midRoot + 1
        sq := sq.push (i, x, y, square E g (shapeOf) i x y)
  let completable (i : Nat) : Bool := !((lengths g i memoL).1.2.1.isEmpty)
  let closedV := sq.filter fun p => p.2.2.2.tag == "closed"
  let shapes := shapeNames.map fun sh => (sh, (closedV.filter fun p => match p.2.2.2 with | .closed s .. => s == sh | _ => false).size)
  let mut opened := 0
  let mut unchecked := 0
  let mut outside := 0
  let mut capped := 0
  let mut broken := 0
  for (i, _, _, v) in sq do
    match v with
    | .closed .. => pure ()
    | .broken why => broken := broken + 1; fails := fails ++ [s!"BROKEN at {i}: {why}"]
    | .capped why => capped := capped + 1; fails := fails ++ [s!"CAPPED at {i}: {why}"]
    | .opened why =>
      if completable i then opened := opened + 1; fails := fails ++ [s!"OPEN at completable {i}: {why}"]
      else outside := outside + 1
    | .unchecked why =>
      if completable i then unchecked := unchecked + 1; fails := fails ++ [s!"UNCHECKED at completable {i}: {why}"]
      else outside := outside + 1
  let inDomain := (sq.filter fun p => completable p.1).size
  IO.println s!"   ordered pairs attempted {sq.size} ({inDomain} at completable configurations): closed {closedV.size} {shapes.map fun (s, n) => s!"{s} {n}"}, open {opened}, unchecked {unchecked}, outside the domain {outside}, capped {capped}, broken {broken}; pairs with a group root offered while a batch drains {midRoot}; ordered pairs the old action key merged {clash}"
  for (_, _, _, v) in (closedV.filter fun p => match p.2.2.2 with | .closed s .. => s == "drained" | _ => false).toList.take 2 do
    match v with
    | .closed _ _ ps qs => IO.println s!"   drained: ps {ps.map actText}; qs {qs.map actText}"
    | _ => pure ()
  -- uniform fuel at the sampled fuels: below the one charged length nothing commits, from it everything does
  let mut memo : Std.HashMap (Nat × Nat) (List String) := {}
  let fuels := match fuels, ls with
    | [], [n] => [0, 1, n - 1, n, n + 1]
    | [], _ => [0, 1, 50]
    | _, _ => fuels
  for F in fuels do
    let (outs, memo') := metered g F root memo
    memo := memo'
    let kernel := Step.step Registry.hooks (withSteps program F) before input
    IO.println s!"   fuel {F}: metered outcomes over every schedule {outs}; Step.step (native schedule): {kernelText kernel}"
    let committed := match kernel with | .ok _ => true | .error _ => false
    if expectFail then
      if committed || outs.contains "commit" then fails := fails ++ [s!"fuel {F}: a commit where every schedule should fail"]
    else match ls with
      | [n] =>
        if F ≥ n && (outs != ["commit"] || !committed) then fails := fails ++ [s!"fuel {F} ≥ {n}: {outs}, {kernelText kernel}"]
        if F < n && (outs.contains "commit" || committed) then fails := fails ++ [s!"fuel {F} < {n}: {outs}, {kernelText kernel}"]
      | _ => fails := fails ++ [s!"complete-run lengths {ls}: no single charged length"]
  -- controls, through the run's own predicates
  fails := fails ++ collisionControls E c0
  -- an unequal-length endpoint on this closure's own types: a closed pair's `qs` shortened must be refused for its length
  match sq.toList.find? (fun (_, _, _, v) => match v with | .closed _ _ _ qs => !qs.isEmpty | _ => false) with
  | some (i, x, y, .closed _ _ ps qs) =>
    let c := (g.nodes[i]!).cl
    match verify E c x y ps qs.dropLast with
    | .error e => if !e.startsWith "unequal charged lengths" then fails := fails ++ [s!"CONTROL-FAILED: shortened qs refused for another reason: {e}"]
    | .ok () => fails := fails ++ ["CONTROL-FAILED: verify accepted a shortened qs"]
  | _ =>
    -- a closure where every schedule fails closes no pair; the toy systems inject the same predicate there
    unless expectFail do fails := fails ++ ["control vacuous: no closed pair with a nonempty qs"]
  IO.println s!"   controls run: {(collisionControls E c0).length} collision-control failures; unequal-length endpoint injected{if expectFail then " (none closes: not applicable)" else ""}"
  for f in fails.take 8 do IO.println s!"   FAIL {f.take 600}"
  return { row with
    configurations := g.nodes.size, edges, oldKeyMerges := g.collisions, compared := g.compared
    attempted := sq.size, inDomain, closed := closedV.size, shapes, opened, unchecked, outside, capped, broken
    oldActKeyClashes := clash, failures := fails }

end K5bInd2

open K5bInd2

def old := "spikes/k5b-induction/fixtures"
def new := "spikes/k5b-induction2/fixtures"

/-- Run every closure, then print the table; fails (so the evaluation, and the command, exit nonzero) on any failure,
an exception or a control's included. -/
def runAll (runs : List (String × IO Row)) : IO Unit := do
  let mut rows : Array Row := #[]
  let mut fails : Array String := #[]
  for f in classifierControls do fails := fails.push s!"classifier: {f}"
  IO.println s!"== classifier controls (toy systems through explore, square, verify): {classifierControls.length} failures"
  for (name, run) in runs do
    try
      let row ← run
      rows := rows.push row
      for f in row.failures do fails := fails.push s!"{row.name}: {f}"
    catch e => fails := fails.push s!"{name}: exception {e}"
  IO.println "| witness | admitted | configurations / edges | old-key merges | typed comparisons | pairs attempted | at completable | closed | shapes | open | unchecked | outside domain | capped | broken | old action-key clashes | failures |"
  IO.println "|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|"
  for r in rows do
    let shapes := ", ".intercalate ((r.shapes.filter (·.2 > 0)).map fun (s, n) => s!"{s} {n}")
    IO.println s!"| {r.name} | {r.admitted} | {r.configurations} / {r.edges} | {r.oldKeyMerges} | {r.compared} | {r.attempted} | {r.inDomain} | {r.closed} | {shapes} | {r.opened} | {r.unchecked} | {r.outside} | {r.capped} | {r.broken} | {r.oldActKeyClashes} | {r.failures.length} |"
  for f in fails do IO.println s!"FAIL {f.take 800}"
  IO.println s!"SUMMARY: {rows.size} closures, {fails.size} failures"
  if fails.size > 0 then throw (IO.userError s!"{fails.size} failures")

#eval runAll [
    -- Gate 2's closures.
    ("b9-one", check old "b9-one" 0 [0, 1, 5, 6, 7]),
    ("b9-both", check old "b9-both" 0 [0, 1, 8, 9, 10]),
    ("m12-two", check old "m12-two" 1 [0, 1, 22, 23, 24, 25, 26]),
    ("m12-nested", check old "m12-nested" 1 [0, 1, 31, 32, 33]),
    ("YZW-71", check old "YZW-71" 5 []),
    ("ZYW-71", check old "ZYW-71" 5 []),
    ("c-deep", check old "c-deep" 5 []),
    ("b8-waitZ-YZW-plain", check old "b8-waitZ-YZW-plain" 6 []),
    -- The shapes gate 2 did not sample.
    ("joins2", check new "joins2" 0 []),
    ("joins2-uneven", check new "joins2-uneven" 0 []),
    ("root-mid", check new "root-mid" 0 []),
    ("root-two", check new "root-two" 0 []),
    ("term-root", check new "term-root" 0 [] (refusal := some "flow.concurrentInterference")),
    ("term-sub", check new "term-sub" 0 []),
    ("term-mi", check new "term-mi" 0 []),
    ("fail-excl", check new "fail-excl" 0 [0, 1, 3, 4, 5, 50] (expectFail := true)),
    ("fail-two", check new "fail-two" 0 [0, 1, 2, 3, 4, 50] (expectFail := true))]
