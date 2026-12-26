module

public import Computed
public meta import Lean

/-! # Spike (K5b, seventeenth pilot): copying a definition with its recursions unsealed

`computable! f` adds `f.computed`, where every definition that `f` uses down to `WellFounded.fix` is copied with that recursion replaced by `K5bComputed.fueled`, and the theorem
`f.computed_eq : f = f.computed`, by congruence from `K5bComputed.fueled_eq`. The command trusts nothing: both are checked by Lean's kernel as they are added. -/

public section

open Lean Meta Elab Command in
/-- The definitions `c` uses that recurse on a measure, each after those it uses. -/
meta partial def reaching (env : Environment) (seeds : NameMap (Name × Name)) (c : Name) : StateM (NameMap Bool × Array Name) Bool := do
  if seeds.contains c then return true
  if c.getString! == "computed" then return false
  if let some b := (← get).1.find? c then return b
  modify fun (m, o) => (m.insert c false, o)
  match env.find? c with
  | some (.defnInfo d) =>
    let mut any := false
    for k in d.value.getUsedConstants do
      if ← reaching env seeds k then any := true
    if any then modify fun (m, o) => (m.insert c true, o.push c)
    return any
  | _ => return false

open Lean Meta in
/-- The occurrences of the given constants in a term, each level instance once. -/
meta def instances (names : Lean.NameMap (Name × Name)) (e : Expr) : Array Expr := Id.run do
  let mut found : Array Expr := #[]
  let mut seen : Std.HashSet Expr := {}
  let mut todo : Array Expr := #[e]
  while h : todo.size > 0 do
    let x := todo[todo.size - 1]
    todo := todo.pop
    if seen.contains x then continue
    seen := seen.insert x
    match x with
    | .const n _ => if names.contains n then found := found.push x
    | .app f a => todo := (todo.push f).push a
    | .lam _ t b _ | .forallE _ t b _ => todo := (todo.push t).push b
    | .letE _ t v b _ => todo := ((todo.push t).push v).push b
    | .mdata _ b | .proj _ _ b => todo := todo.push b
    | _ => pure ()
  return found

open Lean Meta in
meta partial def withLocals (olds : Array Expr) (xs : Array Expr) (k : Array Expr → MetaM Expr) : MetaM Expr := do
  if h : xs.size < olds.size then withLocalDeclD `x (← inferType olds[xs.size]) fun x => withLocals olds (xs.push x) k
  else k xs

open Lean Meta Elab Command in
elab "computable! " id:ident : command => liftTermElabM do
  let target ← realizeGlobalConstNoOverloadWithInfo id
  let seeds : NameMap (Name × Name) := ({} : NameMap (Name × Name)).insert ``WellFounded.fix (``K5bComputed.fueled, ``K5bComputed.fueled_eq)
  let env ← getEnv
  let (_, (_, order)) := (reaching env seeds target).run ({}, #[])
  let mut made := seeds
  let mut count := 0
  for c in order do
    if env.contains (c ++ `computed) then
      made := made.insert c (c ++ `computed, c ++ `computed_eq)
      continue
    count := count + 1
    let some (.defnInfo d) := env.find? c | throwError "no definition {c}"
    let us := d.levelParams.map mkLevelParam
    let olds := instances made d.value
    let value := d.value.replace fun
      | .const n ls => (made.find? n).map fun p => .const p.1 ls
      | _ => none
    let copy := c ++ `computed
    let equal := c ++ `computed_eq
    addDecl (.defnDecl { d with name := copy, value, all := [copy] })
    let proof ← withLocals olds #[] fun xs => do
      let body := d.value.replace fun e => (olds.findIdx? (· == e)).map fun i => xs[i]!
      let F ← mkLambdaFVars xs body
      let mut h ← mkEqRefl F
      for o in olds do
        if let .const m ls := o then h ← mkCongr h (.const (made.get! m).2 ls)
      return h
    let type ← mkEq (mkConst c us) (mkConst copy us)
    -- A proof inside the definition may speak of what it calls; then the two are equal by unfolding alone.
    let before ← getEnv
    try addDecl (.thmDecl { name := equal, levelParams := d.levelParams, type, value := proof })
    catch _ =>
      setEnv before
      addDecl (.thmDecl { name := equal, levelParams := d.levelParams, type, value := ← mkEqRefl (mkConst copy us) })
    made := made.insert c (copy, equal)
  logInfo m!"{target}: {count} definitions copied"

open Lean in
/-- The recursions in a definition that the kernel does not unfold. -/
meta partial def blockedIn (env : Environment) (c : Name) : StateM (Lean.NameSet × Array Name) Unit := do
  if (← get).1.contains c then return
  modify fun (m, o) => (m.insert c, o)
  if let some (.defnInfo d) := env.find? c then
    let us := d.value.getUsedConstants
    if us.contains ``WellFounded.fix && c != ``K5bComputed.fueled then modify fun (m, o) => (m, o.push c)
    for u in us do blockedIn env u

open Lean Elab Command in
elab "blocked! " id:ident : command => liftTermElabM do
  let target ← realizeGlobalConstNoOverloadWithInfo id
  let (_, (_, hits)) := (blockedIn (← getEnv) target).run ({}, #[])
  logInfo m!"{hits.toList}"
