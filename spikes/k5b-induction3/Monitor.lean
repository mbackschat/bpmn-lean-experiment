import Lean
import Kernel.Proofs.Concurrency
import Kernel.Laws.Work.Waits
import Kernel.Run

/-! # Spike (K5b gate 2c): monitors over every reachable configuration of a closure

Gate 2b's full-state graph (`spikes/k5b-induction2/FullState.lean`, copied, since a spike is not importable), with the
pair and square analysis dropped and these monitors added, each evaluated at every configuration or edge:

- the micro-step wrapper's premises: the batch and the draft's cancellations are empty where every unit starts
  (`Quiet`); an idle check's micro-step records no cancelled end (no `Hooks.cancelled` call); every charged action
  records exactly one transition, under a key absent before (`journal_count`);
- M16's `Establishing`: `Pending` at the opened state and, per edge, `Laws.Step.Establishes` for the action's key, each
  read as a `Bool` transcription of its `Prop` (`waitingTask`, `holdsItem`, `shapeB`, `beforeB`).

Run from the repository root: `./scripts/lake.sh env lean spikes/k5b-induction3/Monitor.lean`. -/

section DeriveRepr
open Lean Elab Command Meta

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

elab "#derive_state_repr" : command => do
  let env ← getEnv
  for n in reachableTypes env `Kernel.State do
    let has ← liftTermElabM do
      try pure (← synthInstance? (mkApp (mkConst ``Repr [Level.zero]) (mkConst n))).isSome
      catch _ => pure true
    unless has do
      let before := (← get).messages
      try elabCommand (← `(deriving instance Repr for $(mkIdent n)))
      catch e => logWarning m!"derive {n} failed: {e.toMessageData}"
      if (← get).messages.hasErrors && !before.hasErrors then
        modify fun st => { st with messages := before }

#derive_state_repr

end DeriveRepr

namespace K5bInd3

open Kernel Kernel.Step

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

/-- One action with the unit key its micro-step ran under. -/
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

def keyText (k : UnitKey) : String :=
  "/".intercalate ((match k.root with | .input => "input" | _ => "root") :: k.path.reverse.map stepText)

def actKey : Action → String
  | .unit (.signal u next _) => s!"signal {signalName next} {(repr u).pretty 100000}"
  | .unit (.token u _) => s!"token {(repr u).pretty 100000}"
  | .unit (.idle s) => s!"idle {(repr s.id).pretty 100000}"
  | .slot _ => "slot" | .read => "read" | .finish => "finish"

/-- The unit kind a monitor files a hit under: the signal's name, or the action's kind. -/
def kindOf : Action → String
  | .unit (.signal _ next _) => signalName next
  | .unit (.token _ _) => "token"
  | .unit (.idle _) => "idle"
  | .slot _ => "join" | .read => "read" | .finish => "finish"

def stateText (s : State) : String := (repr s).pretty 1000000

def keysOf (c : Cl) : String := s!"d={c.draining.map keyText}|round={c.round.length}|{stateText c.state}"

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

structure Node where
  cl : Cl
  edges : List (Action × Except String (UnitKey × Nat))

structure Graph where
  nodes : Array Node := #[]
  ids : Std.HashMap String Nat := {}

instance : Inhabited Cl := ⟨⟨none, [], {}, { instanceId := "" }⟩⟩
instance : Inhabited Node := ⟨{ cl := default, edges := [] }⟩

partial def explore (ctx : Ctx) (c : Cl) (g : Graph) : Nat × Graph :=
  let key := keysOf c
  match g.ids[key]? with
  | some id => (id, g)
  | none =>
    let id := g.nodes.size
    let g : Graph := { nodes := g.nodes.push { cl := c, edges := [] }, ids := g.ids.insert key id }
    let (edges, g) := (offers Registry.hooks ctx c).foldl (init := ([], g)) fun (edges, g) a =>
      match runE Registry.hooks ctx a c with
      | .ok (k, c') => let (j, g) := explore ctx c' g; (edges ++ [(a, Except.ok (k, j))], g)
      | .error code => (edges ++ [(a, Except.error code)], g)
    (id, { g with nodes := g.nodes.modify id fun n => { n with edges } })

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

/-! ## The run -/

def prefixOf (program : Program) (stimuli : List Run.RunStimulus) : Except String (Option State × Input) := do
  let some stimulus := stimuli.getLast? | .error "no stimuli"
  let last := stimulus.2.1
  let before ← (stimuli.dropLast).foldlM (init := (none : Option State)) fun before stimulus =>
    match Step.step Registry.hooks program before stimulus.2.1 with
    | .ok s => .ok (some s)
    | .error _ => .error "a prefix stimulus failed"
  pure (before, last)

/-- `unadmitted` probes a model admission refuses, as a latent case for when its refusal lifts; never evidence about
the admitted surface. -/
def load (dir name : String) (at_ : Nat) (unadmitted := false) : IO (Program × Ctx × Cl) := do
  let program ← Run.orFail name (Codec.programFromJson (← Run.readJson s!"{dir}/{name}.program.json"))
  let stimuli ← Run.orFail name (Run.stimuliFromJson (← Run.readJson s!"{dir}/{name}.scenario.json"))
  if let some refused := AdmissionRegistry.admit program then
    if unadmitted then IO.println s!"   (unadmitted: {refused})"
    else throw (IO.userError s!"{name}: refused {refused}")
  let (before, input) ← Run.orFail name (prefixOf program (stimuli.take (at_ + 1)))
  let (ctx, c0) ← match opened program before input with
    | .ok r => pure r
    | .error f => throw (IO.userError s!"{name}: opening failed {failureText f}")
  pure (program, ctx, c0)

/-- The kernel's own schedule (`Step.step`) through every stimulus of a fixture: what a host commits. -/
def kernelRuns (dir name : String) : IO Unit := do
  let program ← Run.orFail name (Codec.programFromJson (← Run.readJson s!"{dir}/{name}.program.json"))
  let stimuli ← Run.orFail name (Run.stimuliFromJson (← Run.readJson s!"{dir}/{name}.scenario.json"))
  let admitted := (AdmissionRegistry.admit program).getD "admitted"
  let mut before : Option State := none
  let mut n := 0
  for stimulus in stimuli do
    match Step.step Registry.hooks program before stimulus.2.1 with
    | .ok s => before := some s; IO.println s!"== kernel {name} ({admitted}) stimulus {n}: ok"
    | .error f => IO.println s!"== kernel {name} ({admitted}) stimulus {n}: FAILED {failureText f}"; return
    n := n + 1

structure Tally where
  counts : Std.HashMap String Nat := {}
  samples : Array String := #[]

def Tally.bump (t : Tally) (k : String) (n : Nat := 1) : Tally := { t with counts := t.counts.insert k (t.counts.getD k 0 + n) }
def Tally.note (t : Tally) (s : String) : Tally := if t.samples.size < 6 then { t with samples := t.samples.push s } else t

def Tally.text (t : Tally) : String :=
  let ks := (t.counts.toList.map (·.1)).mergeSort (· ≤ ·)
  ", ".intercalate (ks.map fun k => s!"{k}={t.counts.getD k 0}")

/-- Every monitor over the closure of stimulus `at_` of fixture `name`, exhaustively over its reachable configurations. -/
def monitor (dir name : String) (at_ : Nat) (unadmitted := false) : IO Unit := do
  let (program, ctx, c0) ← load dir name at_ unadmitted
  let (root, g) := explore ctx c0 {}
  let mut t : Tally := {}
  -- start: `Establishing`'s first conjunct
  let startFails := pendingFails program c0.state none
  t := t.bump "start.waitingCompletions" ((completions c0.state).filter (fun (_, o) => waitingTask program c0.state o)).length
  t := t.bump "start.PendingFails" startFails.length
  for f in startFails do t := t.note s!"START {f}"
  for i in [0:g.nodes.size] do
    let n := g.nodes[i]!
    let s := n.cl.state
    t := t.bump "nodes"
    if !s.batchSignals.isEmpty then t := (t.bump "quiet.batchNonempty").note s!"batch nonempty at node {i}"
    if !s.draft.cancelled.isEmpty then t := (t.bump "quiet.cancelledNonempty").note s!"draft.cancelled at node {i}"
    let pf := pendingFails program s n.cl.draining
    if !pf.isEmpty then t := (t.bump "node.PendingFails" pf.length).note s!"node {i} Pending {pf}"
    if begunWaiting program s > 0 then t := t.bump "node.withBegunWaitingTask"
    -- Action keys: two offers under one key must be one action offered twice (a group root both `enabledUnits` and
    -- `rootFirst` offer), reaching one target; two different targets under one key would be a key that merges actions.
    let ks := n.edges.map (actKey ·.1)
    for k in ks.eraseDups do
      let targets := (n.edges.filter (actKey ·.1 == k)).map fun (_, r) => match r with
        | .ok (_, j) => toString j
        | .error e => e
      if targets.length > 1 then
        t := t.bump "control.sameActionOfferedTwice"
        if targets.eraseDups.length > 1 then t := t.bump "CONTROL-FAILED.actionKeyMerges"
    for (a, r) in n.edges do
      match r with
      | .error _ => t := t.bump "edge.failed"
      | .ok (key, j) =>
        let after := (g.nodes[j]!).cl
        let kind := kindOf a
        t := t.bump s!"edge.{kind}"
        -- journal_count: one transition, under a key absent before
        let fresh := !s.transitions.contains key
        let one := after.state.transitions.size == s.transitions.size + 1 && after.state.transitions.contains key
        if !(fresh && one) then t := (t.bump s!"journal.fail.{kind}").note s!"journal {kind} {keyText key} fresh={fresh} sizes {s.transitions.size}->{after.state.transitions.size}"
        -- stale-monitor control: comparing `after` with itself must fail
        if !after.state.transitions.contains key && after.state.transitions.size == after.state.transitions.size + 1 then
          t := t.bump "CONTROL-FAILED.journalBlind"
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
  -- Controls: the Pending monitor fails once a queued waiting completion loses its items; the full key sees a counter.
  let withWaiting := g.nodes.toList.filter fun n => (completions n.cl.state).any fun (_, o) => waitingTask program n.cl.state o
  match withWaiting.head? with
  | some n =>
    let stripped := { n.cl.state with openItems := ∅ }
    if (pendingFails program stripped n.cl.draining).isEmpty then t := t.bump "CONTROL-FAILED.pendingBlind"
    else t := t.bump "control.pendingSeesItemLoss"
  | none => t := t.bump "control.noWaitingCompletion"
  let probe := { c0 with state := { c0.state with issueNext := c0.state.issueNext + 1 } }
  if keysOf probe == keysOf c0 then t := t.bump "CONTROL-FAILED.keyBlind"
  IO.println s!"== {name} stimulus {at_}: root {root}, {g.nodes.size} configurations (exhaustive)\n   {t.text}"
  for s in t.samples do IO.println s!"   ! {s.take 700}"

/-! ## RootY, evaluated: a body's finish root against another unit at one configuration

At every configuration where the finish root `r` of a Multi-Instance body (a `complete` signal under a `finish` group
key) is offered, and for every other unit `y` the state holds (an idle check or a queued token, offered or not), run
`r;y` and `y;r` and compare the configurations reached by full key (the state's whole representation, its draining batch
and round): RootY's literal form at the micro-step boundary. A pair where `y` no longer runs after `r` is counted and
classified by whether `r`'s completing occurrence owns `y`'s scope (`ownSubtree`) or not (`OTHER`). -/

def isFinishRoot : Action → Bool
  | .unit (.signal u (.complete _ _ _ _) _) => Laws.Step.groupRoot u && match u.path with
    | .finish _ _ :: _ => true
    | [] => match u.root with | .finish _ _ _ => true | _ => false
    | _ => false
  | _ => false

def rootY (dir name : String) (at_ : Nat) : IO Unit := do
  let (_, ctx, c0) ← load dir name at_
  let (_, g) := explore ctx c0 {}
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
        if actKey y == actKey r then continue
        t := t.bump s!"pairs.{kindOf y}"
        let c := (g.nodes[i]!).cl
        match runE Registry.hooks ctx r c, runE Registry.hooks ctx y c with
        | .ok (_, a), .ok (_, b) =>
          match runE Registry.hooks ctx y a, runE Registry.hooks ctx r b with
          | .ok (_, ry), .ok (_, yr) =>
            if keysOf ry == keysOf yr then t := t.bump s!"equal.{kindOf y}"
            else t := (t.bump s!"DIFFER.{kindOf y}").note s!"node {i}: {actKey r} / {actKey y}"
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
  -- control: two different configurations never share a number, so `equal` is full-state equality
  if g.ids.size != g.nodes.size then t := t.bump "CONTROL-FAILED.numbering"
  IO.println s!"== RootY {name} stimulus {at_}: {g.nodes.size} configurations\n   {t.text}"
  for s in t.samples do IO.println s!"   ! {s.take 500}"

end K5bInd3

open K5bInd3

def old := "spikes/k5b-induction/fixtures"
def new := "spikes/k5b-induction2/fixtures"
def mine := "spikes/k5b-induction3/fixtures"
def attempt (run : IO Unit) : IO Unit := try run catch e => IO.println s!"   !! {e}"

#eval attempt <| monitor mine "comp-idle" 1
#eval attempt <| monitor mine "comp-idle" 2
#eval attempt <| monitor mine "comp-seq" 1
#eval attempt <| monitor mine "comp-seq" 2
#eval attempt <| monitor mine "mi-idle" 0
#eval attempt <| monitor mine "mi-idle" 1
#eval attempt <| monitor mine "mi-idle" 2
#eval attempt <| monitor mine "eff-err" 1
#eval attempt <| monitor mine "eff-err-mi" 1
#eval attempt <| monitor mine "eff-err-out" 1
#eval attempt <| monitor mine "eff-err-up" 1
#eval attempt <| monitor mine "eff-err-esp" 1
#eval attempt <| monitor mine "eff-err-none" 1
#eval attempt <| monitor mine "eff-ok" 1
#eval attempt <| monitor mine "eff-ok" 2
#eval attempt <| monitor mine "ext-def-par" 1
#eval attempt <| monitor mine "ext-def-bnd" 1
#eval attempt <| monitor mine "ext-def-bnd-par" 1
#eval attempt <| kernelRuns mine "ext-def-par"
#eval attempt <| kernelRuns mine "ext-def-bnd"
#eval attempt <| kernelRuns mine "ext-def-bnd-par"
#eval attempt <| monitor mine "lis-own" 1 (unadmitted := true)
#eval attempt <| monitor mine "lis-own-par" 1 (unadmitted := true)
-- outside orderInvariant (installsVariables): -- #eval attempt <| monitor mine "eff-ok-out" 1
-- outside orderInvariant (installsVariables): -- #eval attempt <| monitor mine "iv-par" 1
-- outside orderInvariant (installsVariables): -- #eval attempt <| monitor mine "iv-par" 2
-- outside orderInvariant (installsVariables): -- #eval attempt <| monitor mine "iv-mi" 1
-- outside orderInvariant (installsVariables): -- #eval attempt <| monitor mine "iv-mi" 2
-- outside orderInvariant (installsVariables): -- #eval attempt <| monitor mine "iv-sub" 1
#eval attempt <| rootY old "m12-two" 1
#eval attempt <| rootY old "m12-nested" 1
#eval attempt <| rootY new "root-two" 0
#eval attempt <| rootY new "root-mid" 0
#eval attempt <| rootY new "term-mi" 0
#eval attempt <| rootY mine "mi-idle" 0
#eval attempt <| rootY mine "mi-idle" 2
-- Gate 2b's committing witnesses.
#eval attempt <| monitor old "b9-one" 0
#eval attempt <| monitor old "b9-both" 0
#eval attempt <| monitor old "m12-two" 1
#eval attempt <| monitor old "m12-nested" 1
#eval attempt <| monitor old "YZW-71" 5
#eval attempt <| monitor old "ZYW-71" 5
#eval attempt <| monitor old "c-deep" 5
#eval attempt <| monitor old "b8-waitZ-YZW-plain" 6
#eval attempt <| monitor new "joins2" 0
#eval attempt <| monitor new "joins2-uneven" 0
#eval attempt <| monitor new "root-mid" 0
#eval attempt <| monitor new "root-two" 0
#eval attempt <| monitor new "term-sub" 0
#eval attempt <| monitor new "term-mi" 0
