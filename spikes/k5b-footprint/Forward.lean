module

public import Normal
public meta import Normal
public meta import Lean

/-! # Spike (K5b, seventeenth pilot): evaluating a program step by step, arguments first

Lean's kernel passes arguments unevaluated, so one micro-step that reads its state in many places computes it many times and runs out of memory. `ran` walks a closed term of type
`Except` as a program would run: it evaluates every state before it is passed on, and writes it down. Each step is a theorem of its own that the kernel checks. -/

public section

namespace K5bForward

open Lean Meta

/-- What a walk keeps: the name its values are written under, how many there are, and the types whose values are written down apart. -/
meta structure Walk where
  base : Name
  count : Nat := 0
  apart : List Name
  proofs : Nat := 0
  since : Nat := 0
  paused : Bool := false

meta abbrev WalkM := StateT Walk MetaM

meta def fresh (type value : Expr) : WalkM Expr := do
  let w ← get
  let name := w.base ++ Name.mkSimple s!"v{w.count}"
  set { w with count := w.count + 1 }
  addDecl (.defnDecl { name, levelParams := [], type, value, hints := .regular 0, safety := .safe })
  return mkConst name

meta def isApart (type : Expr) : WalkM Bool := do
  match type.getAppFn with
  | .const c _ => return (← get).apart.contains c
  | _ => return false

/-- The value of a closed term, its states written down apart. -/
meta partial def valued (e : Expr) (top : Bool := true) : WalkM Expr := do
  if let .const c _ := e then
    if let some (.defnInfo d) := (← getEnv).find? c then
      if d.value.getAppFn.isConst && (← isApart d.type) then
        if let some (.ctorInfo _) := (← getEnv).find? d.value.getAppFn.constName! then return e
  let type ← whnfR (← inferType e)
  if ← isApart type then
    let v ← parts e
    if top then fresh type v else fresh type v
  else parts e
where
  parts (e : Expr) : WalkM Expr := do
    let e ← K5bNormal.reduced e
    match e with
    | .lit _ | .lam .. | .forallE .. | .sort _ | .fvar _ => return e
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
              if ← isProp dom then K5bNormal.proved dom a
              else
                let sort ← whnfR dom
                if sort.isSort || sort.isForall then pure a else valued a false
            now := mkApp now b
            type := body.instantiate1 b
          return now
        | some (.quotInfo q) =>
          match q.kind with
          | .ctor => return mkApp3 f args[0]! args[1]! (← valued args[2]! false)
          | _ => throwError "stuck at {← K5bNormal.blockedAt e 40}"
        | _ => throwError "stuck at {← K5bNormal.blockedAt e 40}"
      | _ => throwError "stuck at {← K5bNormal.blockedAt e 40}"

/-- A closed equality by evaluation, as a theorem of its own. -/
meta def lemma_ (a b : Expr) : WalkM Expr := do
  let type ← mkEq a b
  let value ← mkEqRefl b
  if a.hasFVar || b.hasFVar then return ← mkExpectedTypeHint value type
  let w ← get
  let name := w.base ++ Name.mkSimple s!"e{w.proofs}"
  set { w with proofs := w.proofs + 1 }
  addDecl (.thmDecl { name, levelParams := [], type, value })
  return mkConst name

meta def small (e : Expr) : Bool := e.isConst || e.isLit || e.isFVar || e.isSort || e.isLambda

/-- `e` with argument `i` evaluated, and why it is the same. -/
meta def forced (f : Expr) (args : Array Expr) (i : Nat) (v h : Expr) : MetaM (Expr × Expr) := do
  let type ← inferType args[i]!
  let g ← withLocalDeclD `x type fun x => mkLambdaFVars #[x] (mkAppN f (args.set! i x))
  return (mkAppN f (args.set! i v), ← mkCongrArg g h)

/-- What an equality says, read off its type. -/
meta def sides (h : Expr) : MetaM (Expr × Expr × Expr) := do
  let type ← instantiateMVars (← inferType h)
  let some r := type.eq? | throwError "no equality:{indentExpr type}"
  return r

/-- One step's outcome, joined to what went before; that the two ends meet is left to the kernel. -/
meta def joined (before : Option Expr) (h : Expr) : MetaM (Option Expr) := do
  match before with
  | none => return some h
  | some p =>
    let (type, a, _) ← sides p
    let (_, b, c) ← sides h
    return some (mkAppN (mkConst ``Eq.trans [← getLevel type]) #[type, a, b, c, p, h])

/-- A step by unfolding alone. -/
meta def alike (a b : Expr) : MetaM Expr := do mkExpectedTypeHint (← mkEqRefl b) (← mkEq a b)

meta partial def ran (e : Expr) (before : Option Expr := none) : WalkM (Expr × Option Expr) := do
  -- a command that has done much stops here, and the next one goes on
  let ended := (e.isAppOfArity ``Except.ok 3 || e.isAppOfArity ``Except.error 3) && e.appArg!.isConst
  if !ended && (← IO.getNumHeartbeats) - (← get).since > 18000000 then
    modify fun w => { w with paused := true }
    return (e, before)
  let f := e.getAppFn
  let args := e.getAppArgs
  let go := fun (e' h : Expr) => do ran e' (← joined before h)
  let whole : WalkM (Expr × Option Expr) := do
    let v ← valued e
    return (v, ← joined before (← lemma_ e v))
  match f with
  | .mdata _ b => ran (mkAppN b args) before
  | .fvar _ =>
    let mut now := e
    let mut proof := before
    for i in [0:args.size] do
      let a := now.getAppArgs[i]!
      let v ← valued a
      if v != a then
        let (e', h) ← forced f now.getAppArgs i v (← lemma_ a v)
        now := e'
        proof ← joined proof h
    return (now, proof)
  | .letE n t v b _ =>
    let e' := mkAppN (.app (.lam n t b .default) v) args
    go e' (← alike e e')
  | .lam .. =>
    let mut now := e
    let mut proof := before
    for i in [0:args.size] do
      let a := now.getAppArgs[i]!
      if small a then continue
      let type ← whnfR (← inferType a)
      if (type.getUsedConstants.any fun c => c == `Kernel.State) && !type.isForall && !type.isAppOf ``Except then
        let v ← valued a
        let (e', h) ← forced f now.getAppArgs i v (← lemma_ a v)
        now := e'
        proof ← joined proof h
    let e' := now.headBeta
    ran e' (← joined proof (← alike now e'))
  | .proj .. =>
    let f' ← K5bNormal.reduced f
    if f' == f then whole else go (mkAppN f' args) (← alike e (mkAppN f' args))
  | .const c us =>
    if c == ``Except.ok || c == ``Except.error then return ← whole
    if (c == ``ite || c == ``dite) && args.size ≥ 5 then
      let inst ← K5bNormal.reduced args[2]!
      let e' ←
        if c == ``ite then pure (mkAppN (if inst.isAppOf ``Decidable.isTrue then args[3]! else args[4]!) (args.extract 5 args.size))
        else pure (mkAppN (mkApp (if inst.isAppOf ``Decidable.isTrue then args[3]! else args[4]!) inst.appArg!) (args.extract 5 args.size))
      return ← go e' (← alike e e')
    if let some info ← getMatcherInfo? c then
      let first := info.getFirstDiscrPos
      let mut now := e
      let mut proof := before
      for i in [first : first + info.numDiscrs] do
        let a := now.getAppArgs[i]!
        let type ← whnfR (← inferType a)
        if type.isAppOf ``Except then
          let (v, h) ← ran a
          if let some h := h then
            let (e', h) ← forced f now.getAppArgs i v h
            now := e'
            proof ← joined proof h
          if (← get).paused then return (now, proof)
        else
          let v ← valued a
          if v != a then
            let (e', h) ← forced f now.getAppArgs i v (← lemma_ a v)
            now := e'
            proof ← joined proof h
      let .reduced unfolded ← withTransparency .all <| reduceMatcher? now
        | let v ← valued now
          return (v, ← joined proof (← lemma_ now v))
      return ← ran unfolded (← joined proof (← alike now unfolded))
    if let some info ← getProjectionFnInfo? c then
      if args.size > info.numParams then
        let head := mkAppN f (args.extract 0 (info.numParams + 1))
        let f' ← K5bNormal.reduced head
        let e' := mkAppN f' (args.extract (info.numParams + 1) args.size)
        if f'.isLambda || f'.getAppFn.isConst then return ← go e' (← alike e e')
      return ← whole
    match (← getEnv).find? c with
    | some (.defnInfo d) =>
      let body := d.value.instantiateLevelParams d.levelParams us
      let mut inner := body
      while inner.isLambda do inner := inner.bindingBody!
      let head := inner.getAppFn
      let recursive := match head with
        | .const h _ => (h.isStr && (h.getString! == "brecOn" || h.getString! == "rec" || h.getString! == "casesOn")) || h == ``WellFounded.fix || h == `K5bComputed.fueled
        | .proj .. => true
        | _ => false
      if recursive then return ← whole
      let e' := mkAppN body args
      go e' (← alike e e')
    | _ => whole
  | _ => whole

open Elab Command Term in
/-- `forward! a := e` adds the value `a` of `e : Except _ _` and the theorem `a.is : e = a`. -/
elab "forward! " id:ident " writing_down " cs:ident,+ " := " t:term : command => liftTermElabM do
  let e ← elabTerm t none
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let apart ← (cs.getElems.toList.map (·.raw)).mapM fun c => realizeGlobalConstNoOverloadWithInfo c
  let base := (← getCurrNamespace) ++ id.getId
  let type ← inferType e
  let ((v, h), w) ← (ran e).run { base, apart, since := ← IO.getNumHeartbeats }
  addDecl (.defnDecl { name := base, levelParams := [], type, value := v, hints := .abbrev, safety := .safe })
  let some h := h | throwError "nothing ran"
  addDecl (.thmDecl { name := base ++ `is, levelParams := [], type := ← mkEq e (mkConst base), value := h })
  logInfo m!"{base}: {w.count} values, {w.proofs} evaluations{if w.paused then ", paused" else ""}"

end K5bForward
