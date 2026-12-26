module

public import Checked
public meta import Checked
public meta import Lean

/-! # Spike (K5b, seventeenth pilot): evaluating closed terms with Lean's kernel, and writing the value down

`evaluate! a := e` adds `a`, the value of the closed term `e` written out, and the theorem `a.is : e = a`. The proof inside a tree map is replaced by `K5bChecked.sound` of the tree
that is written down, so a value does not carry the computation that made it. Lean's kernel checks both. -/

public section

namespace K5bNormal

open Lean Meta

meta def reduced (e : Expr) : MetaM Expr := do
  match Lean.Kernel.whnf (← getEnv) (← getLCtx) e with
  | .ok e => return e
  | .error x => throwError "the kernel does not evaluate{indentExpr e}\n{x.toMessageData (← getOptions)}"

/-- Where an evaluation stops. -/
meta partial def blockedAt (e : Expr) (fuel : Nat) : MetaM MessageData := do
  if fuel == 0 then return m!"..."
  match e.getAppFn with
  | .const c _ =>
    match (← getEnv).find? c with
    | some (.recInfo info) =>
      if h : info.getMajorIdx < e.getAppArgs.size then return m!"{c} > {← blockedAt (← reduced e.getAppArgs[info.getMajorIdx]) (fuel - 1)}" else return m!"{c}"
    | some (.quotInfo _) => return m!"{c} > {← blockedAt (← reduced e.getAppArgs[5]!) (fuel - 1)}"
    | _ => return m!"{c}"
  | .proj s i b => return m!"{s}.{i} > {← blockedAt (← reduced b) (fuel - 1)}"
  | f => return m!"{f}"

/-- A proof of a closed proposition, new where it can be checked. -/
meta def proved (type old : Expr) : MetaM Expr := do
  let type ← instantiateMVars type
  let t ← whnfR type
  if t.isAppOf ``Std.DTreeMap.Internal.Impl.WF then
    let args := t.getAppArgs
    -- `WF {α} [Ord α] {β} t`
    let order ← reduced args[1]!
    let level ← getDecLevel args[0]!
    let cmp := if order.isAppOfArity ``Ord.mk 2 then order.appArg! else mkApp2 (mkConst ``Ord.compare [level]) args[0]! args[1]!
    let given := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true)
    let info ← getConstInfo ``K5bChecked.sound
    let us := t.getAppFn.constLevels!
    if us.length != info.levelParams.length then throwError "levels {us} of {t.getAppFn}, {info.levelParams} expected"
    return mkAppN (mkConst ``K5bChecked.sound us) #[args[0]!, args[2]!, cmp, args[3]!, given]
  return old

/-- The value of a closed term, written out down to functions and types. -/
meta partial def normal (e : Expr) : MetaM Expr := do
  let e ← reduced e
  match e with
  | .lit _ | .lam .. | .forallE .. | .sort _ => return e
  | _ =>
    let f := e.getAppFn
    let args := e.getAppArgs
    match f with
    | .const c _ =>
      match (← getEnv).find? c with
      | some (.ctorInfo info) =>
        let mut now := mkAppN f (args.extract 0 info.numParams)
        let mut type ← inferType now
        for a in args.extract info.numParams args.size do
          let .forallE _ dom body _ ← whnf type | throwError "too many arguments: {c}"
          let b ←
            if ← isProp dom then proved dom a
            else
              let sort ← whnfR dom
              if sort.isSort || sort.isForall then pure a else normal a
          now := mkApp now b
          type := body.instantiate1 b
        return now
      | some (.quotInfo q) =>
        match q.kind with
        | .ctor => return mkApp3 f args[0]! args[1]! (← normal args[2]!)
        | _ => throwError "stuck at {c}"
      | _ => throwError "stuck at {← blockedAt e 40}"
    | _ => throwError "stuck at{indentExpr f}"

open Elab Command Term in
elab "evaluate! " id:ident " := " t:term : command => liftTermElabM do
  let e ← elabTerm t none
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let type ← inferType e
  let value ← normal e
  let name := (← getCurrNamespace) ++ id.getId
  addDecl (.defnDecl { name, levelParams := [], type, value, hints := .abbrev, safety := .safe })
  let us ← getLevel type
  addDecl (.thmDecl { name := name ++ `is, levelParams := [], type := mkApp3 (mkConst ``Eq [us]) type e (mkConst name), value := mkApp2 (mkConst ``Eq.refl [us]) type (mkConst name) })

/-- What a loop is: its function of a context, fuel and a state, how a state is made, how many parts one has. -/
meta structure Looping where
  run : Expr → Expr → Expr
  make : Name
  type : Expr
  parts : Nat
  out : Expr

meta def Looping.equal (k : Looping) (a b : Expr) : Expr := mkApp3 (mkConst ``Eq [1]) k.out a b

meta def Looping.refl (k : Looping) (a : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [1]) k.out a

/-- One unit from `cur`: the value the loop ends in, or the state it goes on from. -/
meta def Looping.next (k : Looping) (cur : Expr) : MetaM (Bool × Expr) :=
  withLocalDeclD `n (mkConst ``Nat) fun n => do
    let e ← reduced (k.run (mkApp (mkConst ``Nat.succ) n) cur)
    if e.isAppOf ``Except.ok || e.isAppOf ``Except.error then return (true, ← normal e)
    let args := e.getAppArgs
    let l ← normal (mkAppN (mkConst k.make) (args.extract (args.size - k.parts) args.size))
    if l.hasFVar then throwError "the fuel is left in a state"
    return (false, l)

meta def written (name : Name) (type value : Expr) : MetaM Unit :=
  addDecl (.defnDecl { name, levelParams := [], type, value, hints := .abbrev, safety := .safe })

/-- For any fuel, one more unit from `cur` leads to `goal`. -/
meta def Looping.lead (k : Looping) (name : Name) (cur : Expr) (goal : Expr → Expr) : MetaM Unit := do
  let (type, value) ← withLocalDeclD `n (mkConst ``Nat) fun n => do
    let type ← mkForallFVars #[n] (k.equal (k.run (mkApp (mkConst ``Nat.succ) n) cur) (goal n))
    let value ← mkLambdaFVars #[n] (k.refl (goal n))
    return (type, value)
  addDecl (.thmDecl { name, levelParams := [], type, value })

meta partial def Looping.unroll (k : Looping) (base : Name) (all : Array Expr) (steps : Array Name) (most : Nat := 200) : MetaM (Array Expr × Array Name) := do
  if steps.size ≥ most then return (all, steps)
  let cur := all.back!
  let some (ended, value) ← (try some <$> k.next cur catch x => do logInfo m!"stopped after {steps.size}: {x.toMessageData}"; return none) | return (all, steps)
  if ended then
    written base k.out value
    k.lead (base ++ `last) cur fun _ => mkConst base
    return (all, steps)
  let name := base ++ Name.mkSimple s!"at{steps.size + 1}"
  let step := base ++ Name.mkSimple s!"step{steps.size + 1}"
  written name k.type value
  k.lead step cur fun n => k.run n (mkConst name)
  k.unroll base (all.push (mkConst name)) (steps.push step) most

meta def Looping.close (k : Looping) (base : Name) (bound : Nat) (all : Array Expr) (steps : Array Name) : MetaM Unit := do
  let mut proof := mkApp (mkConst (base ++ `last)) (mkRawNatLit (bound - steps.size - 1))
  for j in [0:steps.size] do
    let i := steps.size - 1 - j
    let n := mkRawNatLit (bound - i - 1)
    proof := mkAppN (mkConst ``Eq.trans [1]) #[k.out, k.run (mkRawNatLit (bound - i)) all[i]!, k.run n all[i + 1]!, mkConst base, mkApp (mkConst steps[i]!) n, proof]
  addDecl (.thmDecl { name := base ++ `is, levelParams := [], type := k.equal (k.run (mkRawNatLit bound) all[0]!) (mkConst base), value := proof })
  logInfo m!"{base}: {steps.size + 1} units"

open Elab Command Term in
/-- `unroll! a : loop make ctx first bound` writes down every state of the loop from `first` and adds `a.is : loop ctx bound first = a`; `at most n` stops after `n` units and leaves the rest open. -/
elab "unroll! " id:ident " : " loop:ident make:ident c:term:max first:term:max bound:num extra:(" at " " most " num)? : command => liftTermElabM do
  let loop ← realizeGlobalConstNoOverloadWithInfo loop
  let make ← realizeGlobalConstNoOverloadWithInfo make
  let c ← instantiateMVars (← elabTerm c none)
  let first ← instantiateMVars (← elabTerm first none)
  let type ← inferType first
  let run := fun (n l : Expr) => mkApp3 (mkConst loop) c n l
  let out ← inferType (run (mkRawNatLit 0) first)
  let .ctorInfo info ← getConstInfo make | throwError "no constructor"
  let k : Looping := { run, make, type, parts := info.numFields, out }
  let base := (← getCurrNamespace) ++ id.getId
  let (all, steps) ← k.unroll base #[first] #[] (match extra with | some x => x.raw[2].isNatLit?.getD 200 | none => 200)
  if (← getEnv).contains (base ++ `last) then k.close base bound.getNat all steps

open Elab Tactic in
/-- Closes `a = b` where Lean's kernel finds both sides equal by evaluation; the elaborator does not try. -/
elab "kernel_rfl" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let some (type, a, _) := (← instantiateMVars (← goal.getType)).consumeMData.eq? | throwError "no equality"
    goal.assign (mkApp2 (mkConst ``Eq.refl [← getLevel type]) type a)
    replaceMainGoal []

end K5bNormal
