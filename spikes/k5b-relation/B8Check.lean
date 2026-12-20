import Kernel.Run

/-! Spike (K5b relation, B8 regression): run each witness's last command under `Step.settle`'s own order, checking at
each signal the kernel's pick (`firstBreadth`) against `enabledUnits` under `ClosureUnit.draining` (the relation B8
refutes) and against the corrected relations of `Relation.lean` (`enabledFixed` under `drainsFixed`, `enabledUnion`),
and fail unless every pick is offered by both while the witnesses still leave the old one. The B8 witness runs at
`closureWork` 68 to 71 (declaration orders Y,Z,W and Z,Y,W); `c-deep` is probe (c)'s group root whose child runs before
the interrupted batch; `b8-waitZ-YZW-plain` is M15's second committed root. Run from the repository root:
`./scripts/lake.sh env lean spikes/k5b-relation/B8Check.lean`. -/

open Kernel Kernel.Step

def stepText : UnitStep → String
  | .signal i => s!"signal{i}" | .token i => s!"token{i}" | .idle i => s!"idle{i}"
  | .offer i r => s!"offer{i}.{r}" | .finish i o => s!"finish{i}.{o}" | .ready i o => s!"ready{i}.{o}"

def rootText : UnitRoot → String
  | .input => "input"
  | .ready .. => "readyRoot"
  | .finish .. => "finishRoot"
  | _ => "root"

def keyText (k : UnitKey) : String :=
  "/".intercalate (rootText k.root :: k.path.reverse.map stepText)

def failText : Failure → String
  | .rejected c _ => s!"rejected {c}" | .rolledBack c => s!"rolledBack {c}"
  | .semanticFailure _ c => s!"semanticFailure {c}" | .unsupported c => s!"unsupported {c}"
  | _ => "halt"

def admittedBy (s : State) (d : Option UnitKey) (unit : UnitKey) : Bool :=
  (enabledUnits s d (idleChecks s)).any fun | .signal u _ _ => u == unit | _ => false

/-- A group root's key, as `Relation.lean`'s `grouped`. -/
def grouped (k : UnitKey) : Bool :=
  match k.path with
  | .finish _ _ :: _ | .ready _ _ :: _ => true
  | _ :: _ => false
  | [] => match k.root with
    | .finish _ _ _ | .ready _ _ _ => true
    | _ => false

/-- The global minimum when it is a group root (`rootFirst`), or after a group root in the union variant. -/
def minOffered (s : State) (unit : UnitKey) (afterRoot : Bool) : Bool :=
  match firstBreadth s.queuedSignals with
  | some (u, _) => u == unit && (grouped u || afterRoot)
  | none => false

/-- Membership in `enabledFixed` under `drainsFixed`'s batch `df`. -/
def admittedFixed (s : State) (df : Option UnitKey) (unit : UnitKey) : Bool := admittedBy s df unit || minOffered s unit false

/-- Membership in `enabledUnion` under `ClosureUnit.draining`'s batch `d`. -/
def admittedUnion (s : State) (d : Option UnitKey) (afterRoot : Bool) (unit : UnitKey) : Bool :=
  admittedBy s d unit || minOffered s unit afterRoot

instance : Inhabited (Except (Failure × Array String) (State × Array String)) := ⟨.error (.unsupported "x", #[])⟩

/-- `Step.settle`, with the relation's draining batch `d` threaded beside it and a line per signal unit. -/
partial def settleTraced (hooks : Hooks) (ctx : Ctx) : Nat → Nat → RunLog → List SlotKey → Option UnitKey × Option UnitKey × Bool → Array String → State →
    Except (Failure × Array String) (State × Array String)
  | fuel, work, log, round, (d, df, afterRoot), lines, entered =>
    let state := { entered with reporting := [] }
    if !state.status.isRunning then .ok (state, lines)
    else
      let body := settleCtx ctx log state
      let pay (work : Nat) (k : Nat → Except (Failure × Array String) (State × Array String)) :=
        match fuel with
        | 0 => .error (.unsupported "closure-bound", lines.push "stop: fuel")
        | _ + 1 => if work < state.entryCount then .error (.unsupported "closure-bound", lines.push s!"stop: work {work} < {state.entryCount}") else k (work - state.entryCount)
      let fuel' := fuel - 1
      let lift {α : Type} (r : Except Failure α) : Except (Failure × Array String) α := r.mapError (·, lines)
      match round with
      | slot :: round => pay work fun work => do
        let (unit, after) ← lift (fireJoin hooks body slot state)
        settleTraced hooks ctx fuel' work (log.record unit) round (none, none, false) (lines.push s!"join {keyText unit}") after
      | [] =>
      match firstBreadth state.queuedSignals with
      | some (unit, next) => pay work fun work => do
        let ok := admittedBy state d unit
        let okF := admittedFixed state df unit
        let okU := admittedUnion state d afterRoot unit
        let line := s!"{if ok then "ok " else "OUT"} fixed={if okF then "ok " else "OUT"} union={if okU then "ok " else "OUT"} {signalName next} {keyText unit} d={(d.map keyText).getD "-"} work={work}"
        let after ← lift (microStep hooks body unit (Cause.signal (signalName next)) none State.root (dispatchSignal hooks body next)
          { state with queuedSignals := state.queuedSignals.erase unit })
        settleTraced hooks ctx fuel' work (log.record unit) [] (some (batchOf unit), (if grouped unit then none else some (batchOf unit)), grouped unit) (lines.push line) after
      | none =>
        match nextToken ctx log state with
        | some (unit, token) => pay work fun work => do
          let after ← lift (moveToken hooks body unit token (state.takeToken unit))
          settleTraced hooks ctx fuel' work (log.record unit) [] (none, none, false) (lines.push s!"token {keyText unit}") after
        | none =>
          match idleScope? (settleCtx ctx log state) state with
          | some scope => pay work fun work =>
            match UnitKey.idleUnit? scope.id with
            | none => .error (.semanticFailure .invariant "idle-unit-unkeyed", lines)
            | some unit => do
              let after ← lift (microStep hooks body unit (.idle scope.id) scope.element scope.id (completeIdleScope hooks body scope) state)
              settleTraced hooks ctx fuel' work (log.record unit) [] (none, none, false) (lines.push s!"idle {keyText unit}") after
          | none => do
            match ← lift (readyJoins hooks body state) with
            | slot :: round => pay work fun work => do
              let (unit, after) ← lift (fireJoin hooks body slot state)
              settleTraced hooks ctx fuel' work (log.record unit) round (none, none, false) (lines.push s!"join {keyText unit}") after
            | [] =>
              if state.idle State.root && state.queuedSignals.isEmpty then pay work fun _ => do
                let unit := UnitKey.ofRoot (.idle [])
                let after ← lift (microStep hooks body unit (.idle State.root) none State.root
                  (fun state => .ok (endInstance body.positionLe .completed none state)) state)
                .ok (after, lines.push "finish")
              else .ok (state, lines)

/-- `Step.step`'s command branch with `settleTraced` in place of `settleFrom` (equal to `settle` by
`Laws.Step.settleFrom_settle`); no commit, so the outcome is the closure's. -/
def commandTraced (program : Program) (before : State) (input : Input) : Except (Failure × Array String) (State × Array String) :=
  let hooks := Registry.hooks
  let ctx := { issuerContext hooks program (inputHead input).2.2.2.1 (inputAnswers input) with
    conditionChoices := (inputHead input).2.2.1 }
  match input with
  | .command data => do
    let ctx := withTakeOrder ctx (some before) .lastFirst (commandResumed? ctx · data)
    let (tag, at?, _, _, transients) := inputHead input
    let start ← (advanceClock at? { before with journal := [], intents := [], transitions := ∅, offerRounds := ∅, outboxes := ∅, draft := {}, writes := [], completionBase := before.nextOrder }).mapError (·, #[])
    (admitHead hooks ctx tag transients).mapError (·, #[])
    let unit := UnitKey.ofRoot .input
    let opened ← (microStep hooks ctx unit (.input tag) none State.root (command hooks ctx data) start).mapError (·, #[])
    let (_, lines) ← settleTraced hooks ctx (closureBound ctx) (closureWorkBound ctx) (RunLog.record {} unit) [] (none, none, false) #[] opened |>.tryCatch (fun e => .ok (opened, e.2.push s!"settle: {failText e.1}"))
    let under (pick : Nat → Nat → Nat) : String :=
      match settleUnder hooks ctx (.choose pick) none (closureBound ctx) (closureWorkBound ctx) (RunLog.record {} unit) [] opened with
      | .ok (s, log) => s!"ok {s.status.statusName}, {log.positions.size} units" | .error f => failText f
    .ok (opened, lines ++ #[s!"settleUnder choose first: {under fun _ _ => 0}", s!"settleUnder choose last: {under fun n _ => n - 1}"])
  | _ => .error (.rejected "not-a-command", #[])

/-- The regression's oracle: no kernel pick outside the corrected relations, and the witness still leaves the old one. -/
def check (name : String) (lines : Array String) (oldOut : IO.Ref Nat) : IO Unit := do
  for l in lines do
    if (l.splitOn "fixed=OUT").length > 1 || (l.splitOn "union=OUT").length > 1 then
      throw (IO.userError s!"{name}: kernel pick outside the corrected relation: {l}")
    if l.startsWith "OUT" then oldOut.modify (· + 1)

def runFixture (dir name : String) (oldOut : IO.Ref Nat) (work : Option Nat := none) : IO Unit := do
  let read ← Run.orFail name (Codec.programFromJson (← Run.readJson s!"{dir}/{name}.program.json"))
  let program := match work with
    | some w => { read with options := { read.options with bounds := { read.options.bounds with closureWork := w } } }
    | none => read
  let stimuli ← Run.orFail name (Run.stimuliFromJson (← Run.readJson s!"{dir}/{name}.scenario.json"))
  let name := match work with | some w => s!"{name}@{w}" | none => name
  let some refused := AdmissionRegistry.admit program | do
    let inputs := stimuli.map (·.2.1)
    let mut state : Option State := none
    for input in inputs.dropLast do
      match Step.step Registry.hooks program state input with
      | .ok s => state := some s
      | .error f => throw (IO.userError s!"{name}: prefix input failed: {failText f}")
    let some s := state | throw (IO.userError "no state")
    let some last := inputs.getLast? | throw (IO.userError "no input")
    let kernel := match Step.step Registry.hooks program state last with
      | .ok s => s!"committed {s.status.statusName}" | .error f => failText f
    IO.println s!"== {name}: Step.step outcome: {kernel}"
    match commandTraced program s last with
    | .ok (after, lines) => do
      check name lines oldOut
      for l in lines do IO.println s!"  {l}"
      IO.println s!"  settle: ok {after.status.statusName}"
    | .error (f, lines) => do
      check name lines oldOut
      for l in lines do IO.println s!"  {l}"
      IO.println s!"  settle: {failText f}"
  IO.println s!"== {name}: refused {refused}"

#eval show IO Unit from do
  let oldOut : IO.Ref Nat ← (IO.mkRef 0 : IO (IO.Ref Nat))
  let dir := "spikes/k5b-relation/fixtures"
  for order in ["YZW", "ZYW"] do
    for w in [68, 69, 70, 71] do
      runFixture dir s!"{order}-71" oldOut (some w)
  for name in ["c-deep", "b8-waitZ-YZW-plain"] do
    runFixture dir name oldOut
  let n ← oldOut.get
  if n == 0 then throw (IO.userError "the witnesses no longer leave the old relation")
  IO.println s!"B8 REGRESSION PASS: every kernel pick offered by enabledFixed and enabledUnion; {n} picks outside enabledUnits"
