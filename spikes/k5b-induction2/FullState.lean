import Lean
import Kernel.Proofs.Concurrency
import Kernel.Run

/-! # Spike (K5b gate 2b): the induction's premise evaluated by full state

Gate 2 (`spikes/k5b-induction/Induction.lean`, Part 3) compared configurations and ends by a fingerprint (status, queue,
token and transition keys, journal length, position counter, round, host observation). This file compares the whole
`State`: `Repr` is derived for `State` and every `Kernel` type its fields reach (`#derive_state_repr`), and a
configuration's key is its state's representation beside its draining batch and round (the run log excluded, which
`Concrete.logFree_sim` proves inert). The fingerprint is kept beside it only to count its collisions: two
configurations with one fingerprint and different states.

It also runs the shapes review row 3 asks for that gate 2 did not sample: two jointly ready joins, failure inside a burst
(commit-or-refuse: every schedule fails, its code free to differ), a Terminate End inside a stretch, and group roots
arising mid-burst. The system is gate 2's (`Concrete.sys`), copied, since a spike is not importable. Run from the
repository root: `./scripts/lake.sh env lean spikes/k5b-induction2/FullState.lean`. -/

section DeriveRepr
open Lean Elab Command Meta

/-- Every `Kernel` inductive reachable from `root`'s constructor fields (through type aliases), dependencies first. -/
partial def reachableTypes (env : Environment) (root : Lean.Name) : Array Lean.Name := Id.run do
  let mut visited : NameSet := {}
  let mut order : Array Lean.Name := #[]
  let mut stack : List (Lean.Name × Bool) := [(root, false)]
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

/-- Derive `Repr` for `Kernel.State` and every `Kernel` type its fields reach that has none. -/
elab "#derive_state_repr" : command => do
  let env ← getEnv
  for n in reachableTypes env `Kernel.State do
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

namespace K5bInd2

open Kernel

/-! ## Gate 2's system, copied (`Induction.lean`, Part 2) -/

structure Cl where
  draining : Option UnitKey
  round : List SlotKey
  log : Step.RunLog
  state : State

inductive Action where
  | unit (enabled : Step.Enabled)
  | slot (slot : SlotKey)
  | read
  | finish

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

/-- `Concrete.run`, its failure kept: the code a failing action fails with. -/
def runE (hooks : Hooks) (ctx : Ctx) : Action → Cl → Except String Cl
  | .unit e, c => match Step.runEnabled hooks (body ctx c) e c.state with
    | .ok (key, after) => .ok ⟨(unitOf e).draining, [], c.log.record key, { after with reporting := [] }⟩
    | .error f => .error (failureText f)
  | .slot s, c => match Step.fireJoin hooks (body ctx c) s c.state with
    | .ok (key, after) => .ok ⟨none, later hooks ctx c, c.log.record key, { after with reporting := [] }⟩
    | .error f => .error (failureText f)
  | .read, c => match Step.readyJoins hooks (body ctx c) c.state with
    | .error f => .error s!"read: {failureText f}"
    | .ok _ => .error "read"
  | .finish, c => match Step.microStep hooks (body ctx c) (.ofRoot (.idle [])) (.idle State.root) none State.root
      (fun s => .ok (Step.endInstance (body ctx c).positionLe .completed none s)) c.state with
    | .ok after => .ok ⟨none, [], c.log.record (.ofRoot (.idle [])), after⟩
    | .error f => .error (failureText f)
where
  failureText : Failure → String
    | .unsupported code => s!"unsupported {code}"
    | .rolledBack code => s!"rolledBack {code}"
    | .rejected code _ => s!"rejected {code}"
    | .semanticFailure _ code => s!"semanticFailure {code}"
    | .located element (.rejected code _) => s!"located {element.value} rejected {code}"
    | .located element (.rolledBack code) => s!"located {element.value} rolledBack {code}"
    | .located element (.semanticFailure _ code) => s!"located {element.value} semanticFailure {code}"
    | .located element (.unsupported code) => s!"located {element.value} unsupported {code}"
    | .request _ => "request"

def run (hooks : Hooks) (ctx : Ctx) (a : Action) (c : Cl) : Option Cl := (runE hooks ctx a c).toOption

/-! ## The check, by full state -/

open Kernel.Step

def stepText : UnitStep → String
  | .signal i => s!"signal{i}" | .token i => s!"token{i}" | .idle i => s!"idle{i}"
  | .offer i r => s!"offer{i}.{r}" | .finish i o => s!"finish{i}.{o}" | .ready i o => s!"ready{i}.{o}"

def keyText (k : UnitKey) : String :=
  "/".intercalate ((match k.root with | .input => "input" | _ => "root") :: k.path.reverse.map stepText)

def actText : Action → String
  | .unit (.signal u next _) => s!"{signalName next}@{keyText u}"
  | .unit (.token u _) => s!"token@{keyText u}"
  | .unit (.idle s) => s!"idle@{repr s.id |>.pretty 10000}"
  | .slot _ => "slot" | .read => "read" | .finish => "finish"

/-- An action's identity: its unit key in full (`actText` shows a group root's key only as `root`, so two group roots
would print alike). -/
def actKey : Action → String
  | .unit (.signal u next _) => s!"signal {signalName next} {(repr u).pretty 100000}"
  | .unit (.token u _) => s!"token {(repr u).pretty 100000}"
  | .unit (.idle s) => s!"idle {(repr s.id).pretty 100000}"
  | .slot _ => "slot" | .read => "read" | .finish => "finish"

instance : BEq Action where
  beq a b := actKey a == actKey b

/-- The whole state, as its derived representation prints it. -/
def stateText (s : State) : String := (repr s).pretty 1000000

/-- A configuration by everything but its run log (`LogFree`): its full state, draining batch and round. -/
def fullKey (c : Cl) : String :=
  s!"d={c.draining.map keyText}|round={c.round.length}|{stateText c.state}"

/-- What `Inert` compares: the full key, the draining batch dropped while nothing is queued. -/
def inertKey (c : Cl) : String :=
  if c.state.queuedSignals.isEmpty then fullKey { c with draining := none } else fullKey c

/-- Gate 2's fingerprint, kept only to count its collisions. -/
def fingerprint (program : Program) (c : Cl) : String :=
  let obs := match Run.observationJson program c.state with | .ok j => j.compress | .error _ => "observation-error"
  s!"{c.state.status.statusName}|sig={c.state.queuedSignals.toList.map (keyText ·.1)}|tok={c.state.queuedTokens.toList.map (keyText ·.1)}|tr={c.state.transitions.toList.map (keyText ·.1)}|journal={c.state.journal.length}|next={c.state.nextOrder}|d={c.draining.map keyText}|round={c.round.length}|{obs}"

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
  | _, _ => .error (.rejected "not-opened-here")

/-! ### The configuration graph

Every configuration the system reaches from the opened one, each keyed once by `fullKey` (the state's derived
representation, its draining batch and round) and numbered; an edge per offered action, to a number or a failure code.
Every analysis below walks numbers, so two configurations are one exactly when their full keys are equal. -/

structure Node where
  cl : Cl
  key : String
  /-- `inertKey`: the full key with the draining batch dropped while nothing is queued. -/
  inert : String
  print : String
  edges : List (Action × Except String Nat)

structure Graph where
  nodes : Array Node := #[]
  ids : Std.HashMap String Nat := {}

instance : Inhabited Cl := ⟨⟨none, [], {}, { instanceId := "" }⟩⟩
instance : Inhabited Node := ⟨{ cl := default, key := "", inert := "", print := "", edges := [] }⟩

/-- `fullKey`'s state part, so `inertKey` is a prefix swap and costs no second representation. -/
def keysOf (c : Cl) : String × String :=
  let rest := s!"|round={c.round.length}|{stateText c.state}"
  let key := s!"d={c.draining.map keyText}{rest}"
  (key, if c.state.queuedSignals.isEmpty then s!"d={(none : Option String)}{rest}" else key)

partial def explore (program : Program) (ctx : Ctx) (c : Cl) (g : Graph) : Nat × Graph :=
  let (key, inert) := keysOf c
  match g.ids[key]? with
  | some id => (id, g)
  | none =>
    let id := g.nodes.size
    let g : Graph := { nodes := g.nodes.push { cl := c, key, inert, print := fingerprint program c, edges := [] }, ids := g.ids.insert key id }
    let (edges, g) := (offers Registry.hooks ctx c).foldl (init := ([], g)) fun (edges, g) a =>
      match runE Registry.hooks ctx a c with
      | .ok c' => let (j, g) := explore program ctx c' g; (edges ++ [(a, Except.ok j)], g)
      | .error code => (edges ++ [(a, Except.error code)], g)
    (id, { g with nodes := g.nodes.modify id fun n => { n with edges } })

def Graph.offered (g : Graph) (i : Nat) : List Action := (g.nodes[i]!).edges.map (·.1)

def Graph.step (g : Graph) (i : Nat) (a : Action) : Option Nat :=
  ((g.nodes[i]!).edges.find? (actKey ·.1 == actKey a)).bind fun (_, r) => r.toOption

/-- The charged lengths of every complete run from `i` and its ends (`inert`), memoized by number. -/
partial def lengths (g : Graph) (i : Nat) (memo : Std.HashMap Nat (List Nat × List String)) :
    (List Nat × List String) × Std.HashMap Nat (List Nat × List String) :=
  match memo[i]? with
  | some r => (r, memo)
  | none =>
    let n := g.nodes[i]!
    let (r, memo) := match n.edges with
      | [] => (([0], [n.inert]), memo)
      | es => es.foldl (init := (([], []), memo)) fun ((ls, ends), memo) (p : Action × Except String Nat) => match p.2 with
        | .ok j => let ((ls', ends'), memo) := lengths g j memo
          (((ls ++ ls'.map (· + 1)).eraseDups, (ends ++ ends').eraseDups), memo)
        | .error code => ((ls, (ends ++ [s!"FAIL {code}"]).eraseDups), memo)
    (r, memo.insert i r)

/-- The metered outcomes at fuel `F` over every schedule; a failure carries its code. -/
partial def metered (g : Graph) (F i : Nat) (memo : Std.HashMap (Nat × Nat) (List String)) :
    List String × Std.HashMap (Nat × Nat) (List String) :=
  match memo[(i, F)]? with
  | some r => (r, memo)
  | none =>
    let (r, memo) := match (g.nodes[i]!).edges, F with
      | [], _ => (["commit"], memo)
      | _, 0 => (["stop"], memo)
      | es, F + 1 => es.foldl (init := ([], memo)) fun (r, memo) (p : Action × Except String Nat) => match p.2 with
        | .ok j => let (r', memo) := metered g F j memo; ((r ++ r').eraseDups, memo)
        | .error code => ((r ++ [s!"fail({code})"]).eraseDups, memo)
    (r, memo.insert (i, F) r)

/-- A unit's forced stretch before `other` is offered again (with `other := none`: while a signal is queued), the first
offered action each time, as gate 2's. -/
partial def stretch (g : Graph) (i : Nat) (acc : List Action) (other : Option Action := none) :
    Except String (List Action × Nat) :=
  let os := g.offered i
  let done := match other with
    | some o => os.any (actKey · == actKey o)
    | none => (g.nodes[i]!).cl.state.queuedSignals.isEmpty
  if done then .ok (acc.reverse, i)
  else match os with
    | a :: _ => match g.step i a with
      | some j => stretch g j (a :: acc) other
      | none => .error s!"stretch step {actText a} failed"
    | [] => .ok (acc.reverse, i)

def runs (g : Graph) : Nat → List Action → Except String Nat
  | i, [] => .ok i
  | i, a :: as => match g.step i a with
    | some j => runs g j as
    | none => .error s!"{actText a} not offered or failed"

/-- A run of `n` actions from `i` ending `inert`-equal to `target`, if any (the searched `qs`). -/
partial def findPath (g : Graph) (target : String) (n i : Nat) (memo : Std.HashMap (Nat × Nat) Bool) :
    Option (List Action) × Std.HashMap (Nat × Nat) Bool :=
  if memo[(i, n)]? == some false then (none, memo) else
  match n with
  | 0 => if (g.nodes[i]!).inert == target then (some [], memo) else (none, memo.insert (i, 0) false)
  | n + 1 =>
    let (found, memo) := (g.nodes[i]!).edges.foldl (init := (none, memo)) fun (found, memo) (a, r) =>
      match found, r with
      | some p, _ => (some p, memo)
      | none, .ok j => let (p, memo) := findPath g target n j memo; (p.map (a :: ·), memo)
      | none, .error _ => (none, memo)
    (found, if found.isNone then memo.insert (i, n + 1) false else memo)

def isRoot (c : Cl) : Action → Bool
  | .unit (.signal u _ _) => (Proofs.Concurrency.rootFirst c.state).any fun
    | .signal u' _ _ => u' == u
    | _ => false
  | _ => false

def batchKey? : Action → Option UnitKey
  | .unit (.signal u _ _) => some (Step.batchOf u)
  | _ => none

/-- The exchange shape that closes the pair: `disjoint` and `group` (`ofDisjoint`: `ps = [y]`, a group if `x`, `y` are
signals of one batch), `shifted` (`x`'s stretch is one root, `y`'s empty: `ofShifted`), `three-step` (`y`'s stretch is
empty first and one action after `x`: `ofThreeStep`), `stretch` (other canonical stretches: `ofStretches`), `drained`
(only a searched `qs` closes it: `Square`'s general existential). -/
def shapeOf (x y : Action) (fx fy fy' : List Action) (ax : Cl) : String :=
  if fx.isEmpty && fy.isEmpty && fy'.isEmpty then
    (if (batchKey? x).isSome && batchKey? x == batchKey? y then "group" else "disjoint")
  else if fx.length == 1 && fy.isEmpty && fy'.isEmpty && (fx.head?.map (isRoot ax)).getD false then "shifted"
  else if fx.isEmpty && fy.isEmpty && fy'.length == 1 then "three-step"
  else "stretch"

/-- `Square`'s premise at `i` for `x`, `y`: `ps := fx ++ y :: fy'`; the canonical `qs := fy ++ x :: fx` first, compared by
number (full state), then up to `Inert`, else searched. -/
def square (g : Graph) (i : Nat) (x y : Action) : Except String (String × String) := do
  let some a := g.step i x | .error "x failed"
  let (fx, ax) ← stretch g a [] (some y)
  let some b := g.step i y | .error "OPEN: y fails"
  let (fy, _) ← stretch g b [] (some x)
  let ay ← runs g ax [y]
  let (fy', m) ← stretch g ay []
  let ps := fx ++ y :: fy'
  let shape := shapeOf x y fx fy fy' (g.nodes[a]!).cl
  let shown := s!"|fx|={fx.length} |fy|={fy.length} |fy'|={fy'.length}: {actText x};{ps.map actText}"
  match runs g b (fy ++ x :: fx) with
  | .ok m' =>
    if m == m' then return (shape, s!"closed canonical {shown}")
    if (g.nodes[m]!).inert == (g.nodes[m']!).inert then return (shape, s!"closed canonical (Inert) {shown}")
  | .error _ => pure ()
  -- `x;y;w ≡ y;x;w`: after `y`, `x` then `y`'s own stretch after `x` reaches the same end, a common tail
  -- (`ofThreeStep` when the tail is one root)
  match runs g b (x :: fy') with
  | .ok m' =>
    if (g.nodes[m]!).inert == (g.nodes[m']!).inert then
      return (if fy'.length == 1 then "three-step" else "common-tail", s!"closed common tail {shown}")
  | .error _ => pure ()
  match (findPath g (g.nodes[m]!).inert ps.length b {}).1 with
  | some qs =>
    -- no common tail: the two sides' tails differ (`drained`, `Square`'s general existential)
    .ok ("drained", s!"closed searched {shown} = {actText y};{qs.map actKey}; x;y side {actKey x};{ps.map actKey}")
  | none => .error s!"OPEN {shown}"

def withSteps (program : Program) (n : Nat) : Program :=
  { program with options := { program.options with bounds := { program.options.bounds with closureSteps := n } } }

def prefixOf (program : Program) (stimuli : List Run.RunStimulus) : Except String (Option State × Input) := do
  let some stimulus := stimuli.getLast? | .error "no stimuli"
  let last := stimulus.2.1
  let before ← (stimuli.dropLast).foldlM (init := (none : Option State)) fun before stimulus =>
    match Step.step Registry.hooks program before stimulus.2.1 with
    | .ok s => .ok (some s)
    | .error _ => .error "a prefix stimulus failed"
  pure (before, last)

def kernelText : Except Failure State → String
  | .ok s => s!"committed {s.status.statusName}"
  | .error f => runE.failureText f

def load (dir name : String) (at_ : Nat) : IO (Program × Option State × Input × Ctx × Cl) := do
  let program ← Run.orFail name (Codec.programFromJson (← Run.readJson s!"{dir}/{name}.program.json"))
  let stimuli ← Run.orFail name (Run.stimuliFromJson (← Run.readJson s!"{dir}/{name}.scenario.json"))
  if let some refused := AdmissionRegistry.admit program then throw (IO.userError s!"{name}: refused {refused}")
  let (before, input) ← Run.orFail name (prefixOf program (stimuli.take (at_ + 1)))
  let (ctx, c0) ← match opened program before input with
    | .ok r => pure r
    | .error f => throw (IO.userError s!"{name}: opening failed {runE.failureText f}")
  pure (program, before, input, ctx, c0)

/-- Check the closure of stimulus `at_` of fixture `name`: `expectFail` asks commit-or-refuse's negative side (every
complete run fails, whatever the schedule). -/
def check (dir name : String) (at_ : Nat) (fuels : List Nat) (expectFail : Bool := false) : IO Unit := do
  let (program, before, input, ctx, c0) ← load dir name at_
  let (root, g) := explore program ctx c0 {}
  let edges := g.nodes.foldl (init := 0) fun n node => n + node.edges.length
  let prints : Std.HashMap String Nat := g.nodes.foldl (init := {}) fun m node => m.insert node.print (m.getD node.print 0 + 1)
  let collisions := prints.fold (init := 0) fun n _ k => if k > 1 then n + 1 else n
  let ((ls, ends), _) := lengths g root {}
  IO.println s!"== {name} stimulus {at_}: {g.nodes.size} configurations by full state, {edges} edges (exhaustive); {prints.size} fingerprints, {collisions} with more than one state; complete-run lengths {ls}, {ends.length} distinct ends"
  let rounds := g.nodes.foldl (init := 0) fun best node => match node.cl.round, units node.cl with
    | [], [] => match Step.readyJoins Registry.hooks (body ctx node.cl) node.cl.state with
      | .ok slots => max best slots.length
      | .error _ => best
    | _, _ => best
  IO.println s!"   largest join round read at rest: {rounds}"
  if expectFail then
    let fails := ends.filter (·.startsWith "FAIL")
    IO.println s!"   ends: {fails.length} failure codes {fails}, {ends.length - fails.length} committing ends"
    if fails.length != ends.length then IO.println s!"   COUNTEREXAMPLE: a schedule commits and another fails"
  else if ends.length != 1 then
    for e in ends do IO.println s!"   END {e.take 300}"
    IO.println s!"   ENDS DIFFER"
  let mut sq : Array (String × String) := #[]
  let mut midRoot := 0
  for i in [0:g.nodes.size] do
    let os := g.offered i
    let c := (g.nodes[i]!).cl
    for x in os do
      for y in os do
        if x == y then continue
        if c.draining.isSome && (isRoot c x || isRoot c y) then midRoot := midRoot + 1
        sq := sq.push (match square g i x y with | .ok t => t | .error t => ("open", t))
  let closed := sq.filter (·.2.startsWith "closed")
  let opens := sq.filter (·.2.startsWith "OPEN")
  let others := sq.filter fun t => !t.2.startsWith "closed" && !t.2.startsWith "OPEN"
  let shapes := ["disjoint", "group", "shifted", "three-step", "common-tail", "stretch", "drained"].map fun sh =>
    s!"{sh} {(closed.filter (·.1 == sh)).size}"
  IO.println s!"   ordered pairs checked {sq.size}: closed {closed.size} {shapes}, open {opens.size}, unchecked (an action fails) {others.size}; pairs with a group root offered while a batch drains: {midRoot}"
  let idlePairs := sq.size
  let textClash := g.nodes.foldl (init := 0) fun n node => let os := node.edges.map (·.1)
    n + (os.filter fun a => (os.filter fun b => actText b == actText a && actKey b != actKey a).length > 0).length
  IO.println s!"   offered actions whose short text another offered action shares (gate 2 compared actions by that text): {textClash}"
  let idleIdle := (g.nodes.toList.map fun n => let os := n.edges.map (·.1)
    (os.filter (fun | .unit (.idle _) => true | _ => false)).length).foldl (init := 0) fun acc k => acc + k * (k - 1)
  IO.println s!"   of them idle-against-idle pairs (gate 2's `actText` named every idle check alike, so it skipped these): {idleIdle} (of {idlePairs})"
  for t in (closed.toList.filter (·.1 == "drained")).take 2 do IO.println s!"   {t.2.take 600}"
  for t in (opens ++ others).toList.take 3 do IO.println s!"   ! {t.2.take 600}"
  let mut memo : Std.HashMap (Nat × Nat) (List String) := {}
  let fuels := match fuels, ls with
    | [], [n] => [0, 1, n - 1, n, n + 1]
    | [], _ => [0, 1, 50]
    | _, _ => fuels
  for F in fuels do
    let (outs, memo') := metered g F root memo
    memo := memo'
    IO.println s!"   fuel {F}: metered outcomes over every schedule {outs}; Step.step (native schedule): {kernelText (Step.step Registry.hooks (withSteps program F) before input)}"
  -- Stale-evaluator controls: the full key sees a field the fingerprint does not (the issue counter); a step changes it.
  let probe := { c0 with state := { c0.state with issueNext := c0.state.issueNext + 1 } }
  if (keysOf probe).1 == (keysOf c0).1 then throw (IO.userError "control: full key blind to the issue counter")
  if fingerprint program probe != fingerprint program c0 then throw (IO.userError "control: fingerprint sees the issue counter")
  if (g.nodes[root]!).edges.any (fun p => p.2.toOption == some root) then throw (IO.userError "control: a step keeps the full key")
  IO.println "   control: the full key separates an issue-counter change the fingerprint misses, and no step returns to its own key"

end K5bInd2

open K5bInd2

def old := "spikes/k5b-induction/fixtures"
def new := "spikes/k5b-induction2/fixtures"
def attempt (run : IO Unit) : IO Unit := try run catch e => IO.println s!"   !! {e}"

-- Gate 2's closures, now by full state.
#eval attempt <| check old "b9-one" 0 [0, 1, 5, 6, 7]
#eval attempt <| check old "b9-both" 0 [0, 1, 8, 9, 10]
#eval attempt <| check old "m12-two" 1 [0, 1, 22, 23, 24, 25, 26]
#eval attempt <| check old "m12-nested" 1 [0, 1, 31, 32, 33]
#eval attempt <| check old "YZW-71" 5 []
#eval attempt <| check old "ZYW-71" 5 []
#eval attempt <| check old "c-deep" 5 []
#eval attempt <| check old "b8-waitZ-YZW-plain" 6 []
-- The shapes gate 2 did not sample.
#eval attempt <| check new "joins2" 0 []
#eval attempt <| check new "joins2-uneven" 0 []
#eval attempt <| check new "root-mid" 0 []
#eval attempt <| check new "root-two" 0 []
#eval attempt <| check new "term-root" 0 []
#eval attempt <| check new "term-sub" 0 []
#eval attempt <| check new "term-mi" 0 []
#eval attempt <| check new "fail-excl" 0 [0, 1, 3, 4, 5, 50] (expectFail := true)
#eval attempt <| check new "fail-two" 0 [0, 1, 2, 3, 4, 50] (expectFail := true)
