/-! Scratch (K5b F1): the reviewer's admitted two-writer pair (`Pair.lean` of the 2026-12-22 review) under the gated
footprint of `Offer.lean` in this folder, with the three controls the brief requires. Not a module: `join.sh` appends this
file to `Offer.lean` and elaborates the result with `scripts/lake.sh env lean`, the fixtures beside it. -/

namespace K5bF1.Offer

open Kernel Kernel.Laws.State Kernel.Proofs.Concurrency.Equal Kernel.Feature.Subscriptions
open Kernel.Laws.Hooks (Declared)

/-- A kind whose Conditional view is `detail` is that Conditional. -/
theorem kind_of_view {k : OpenKind} {detail : ConditionalWaitDetail} (seen : k.view.conditional = some detail) :
    k = .conditional detail := by
  cases k with
  | conditional d => simp only [OpenKind.view, Option.some.injEq] at seen; rw [seen]
  | _ => simp only [OpenKind.view] at seen; first | cases seen | (split at seen <;> simp at seen)

/-- A one-element list is its head. -/
theorem single_of {α : Type} {l : List α} {h : l.head?.isSome} (len : l.length = 1) : l = [l.head?.get h] := by
  match l, len with
  | [a], _ => rfl

def detailSame (a b : ConditionalWaitDetail) : Bool :=
  decide (a.variableName = b.variableName) && decide (a.variableEvents = b.variableEvents) && decide (a.lastValue = b.lastValue)

theorem detailSame_eq {a b : ConditionalWaitDetail} (same : detailSame a b = true) : a = b := by
  cases a; cases b; simp_all [detailSame]

theorem detailSame_refl (a : ConditionalWaitDetail) : detailSame a a = true := by simp [detailSame]

/-- `Unchanged`, computed: what a concrete witness decides. -/
def unchangedB (ctx : Ctx) (item : OpenItem) (trigger : ConditionTrigger) (s : State) : Bool :=
  match s.openItems[item.id]? with
  | none => true
  | some stored =>
    match item.kind.view.conditional, predicateHolds ctx s (homeScope s item) trigger.condition, stored.kind.view.conditional with
    | some detail, .ok v, some held => detailSame held { detail with lastValue := some v }
    | _, _, _ => false

theorem unchanged_of {ctx : Ctx} {item : OpenItem} {trigger : ConditionTrigger} {s : State}
    (checked : unchangedB ctx item trigger s = true) : Unchanged ctx item trigger s := by
  intro stored found
  unfold unchangedB at checked
  rw [found] at checked
  dsimp only at checked
  split at checked
  · rename_i detail v held some holds view
    exact ⟨detail, v, some, holds, by rw [kind_of_view view, detailSame_eq checked]; rfl⟩
  · cases checked

theorem unchangedB_of {ctx : Ctx} {item : OpenItem} {trigger : ConditionTrigger} {s : State}
    (unchanged : Unchanged ctx item trigger s) : unchangedB ctx item trigger s = true := by
  unfold unchangedB
  cases found : s.openItems[item.id]? with
  | none => rfl
  | some stored =>
    obtain ⟨detail, v, some, holds, kind⟩ := unchanged stored found
    dsimp only
    rw [some, holds, kind]
    simp only [recorded, OpenKind.view]
    exact detailSame_refl _

/-- A single-candidate offer whose one evaluation is `Unchanged` writes nothing but the running cell. -/
theorem single_writes {skip : OpenItem → Bool} {ctx : Ctx} {R : List OpenItem → List OpenItem → State → Cell → Prop}
    {write : WriteEvent} {s : State} {item : OpenItem} {trigger : ConditionTrigger}
    (single : ordered skip ctx write s = [(item, trigger)]) (unchanged : Unchanged ctx item trigger s) :
    ∀ c, (withScans (foldCells skip ctx R [write] [] s)).writes c → c = .running := by
  intro c w
  change (stepCells skip ctx R [] write s).writes c ∨ (after (offerStep skip ctx [] write) (fun e t => foldCells skip ctx R [] e t) s).writes c at w
  have tail : ¬ (after (offerStep skip ctx [] write) (fun e t => foldCells skip ctx R [] e t) s).writes c := by
    unfold after; split <;> simp [foldCells, nothing]
  rcases w with w | w
  · change (chainCells ctx [] (ordered skip ctx write s) s).writes c ∨
      (after (fun s' => chain ctx [] (ordered skip ctx write s) s')
        (fun fired t => (⟨R [] fired t, fun _ => False⟩ : Foot).seq (after (contested ctx [] fired) (fun _ _ => runningCells) t)) s).writes c at w
    rw [single] at w
    rcases w with w | w
    · change EvalWrites ctx item trigger s c ∨ (after (evaluateItem ctx item trigger) (fun fires t => chainCells ctx (if fires then [] ++ [item] else []) [] t) s).writes c at w
      rcases w with w | w
      · cases w with
        | own _ changed => exact absurd unchanged changed
        | scan _ changed _ _ => exact absurd unchanged changed
      · unfold after at w; split at w <;> simp [chainCells, nothing] at w
    · unfold after at w
      split at w
      · rcases w with w | w
        · exact w.elim
        · split at w
          · exact w
          · exact w.elim
      · exact w.elim
  · exact (tail w).elim

/-- **One edge evaluation leaves its item recorded** (the per-evaluation closing fact of the invariant): after
`evaluateItem` runs on the stored item, a second evaluation at the state it left is `Unchanged`. Subscriptions-owned; its
one foreign premise is Data's evaluator frame law (`Declared`, existing). -/
theorem evaluateItem_records {ctx : Ctx} (declared : Declared ctx) {item : OpenItem} {trigger : ConditionTrigger}
    {s t : State} {fires : Bool} {detail : ConditionalWaitDetail} (edge : ctx.program.options.conditionalRetrigger = .edge)
    (conditional : item.kind.view.conditional = some detail)
    (ran : evaluateItem ctx item trigger s = .ok (t, fires)) : Unchanged ctx item trigger t := by
  unfold evaluateItem at ran
  simp only [conditional, bind, Except.bind] at ran
  cases holds : predicateHolds ctx s (homeScope s item) trigger.condition with
  | error e => rw [holds] at ran; cases ran
  | ok v =>
    rw [holds] at ran
    dsimp only at ran
    rw [edge] at ran
    cases ran
    change Unchanged ctx item trigger (s.rekindItem item.id (recorded detail v))
    intro stored' found
    -- A rekind changes the items alone: the home scope and the predicate read the same at the state it leaves.
    have home : homeScope (s.rekindItem item.id (recorded detail v)) item = homeScope s item := rfl
    have value := predicateHolds_reads (s := s) (s' := s.rekindItem item.id (recorded detail v)) declared
      (scope := homeScope s item) (condition := trigger.condition) fun c h => by
        cases h with
        | seen r => cases r <;> rfl
        | clock => rfl
    refine ⟨detail, v, conditional, by rw [home, value, holds], ?_⟩
    simp only [State.rekindItem, Std.ExtTreeMap.getElem?_modify_self] at found
    cases o : s.openItems[item.id]? with
    | none => rw [o] at found; cases found
    | some o' => rw [o] at found; simp only [Option.map_some, Option.some.injEq] at found; rw [← found]

/-- The conditional square (i), stated for any two single-candidate offers of one item: given choice-point accuracy at
both pre-offer states, the two offers' footprints are apart on every cell but `.running`. -/
theorem offers_apart {ctx : Ctx} {R T : List OpenItem → List OpenItem → State → Cell → Prop} {a b : WriteEvent} {sa sb : State}
    {qa qb : OpenItem × ConditionTrigger}
    (singleA : ordered (fun _ => false) ctx a sa = [qa]) (singleB : ordered (fun _ => false) ctx b sb = [qb])
    (accurateA : Unchanged ctx qa.1 qa.2 sa) (accurateB : Unchanged ctx qb.1 qb.2 sb) :
    (∀ c, (withScans (foldCells (fun _ => false) ctx R [a] [] sa)).writes c → c ≠ .running →
      ¬ (withScans (foldCells (fun _ => false) ctx T [b] [] sb)).reads c ∧
      (¬ c.Scan → ¬ (withScans (foldCells (fun _ => false) ctx T [b] [] sb)).writes c)) ∧
    ∀ c, (withScans (foldCells (fun _ => false) ctx T [b] [] sb)).writes c → c ≠ .running →
      ¬ (withScans (foldCells (fun _ => false) ctx R [a] [] sa)).reads c :=
  ⟨fun c w other => (other (single_writes singleA accurateA c w)).elim,
   fun c w other => (other (single_writes singleB accurateB c w)).elim⟩

end K5bF1.Offer

namespace K5bF1.Pair
open Kernel Kernel.Step Kernel.Proofs.Concurrency.Equal K5bF1.Offer Kernel.Feature.Subscriptions

def startNone := "{\"stimuli\":[{\"kind\":\"start\",\"instanceId\":\"I\",\"variables\":[],\"commandId\":\"s0\"}]}"
def startX := "{\"stimuli\":[{\"kind\":\"start\",\"instanceId\":\"I\",\"variables\":[{\"name\":\"x\",\"value\":{\"kind\":\"string\",\"value\":\"set\"}}],\"commandId\":\"s0\"}]}"

def read (program stimuli : String) : Except String (Program × Input) := do
  let p ← Codec.programFromJson (← Codec.parseStrict program)
  let [(_, i, _)] ← Run.stimuliFromJson (← Codec.parseStrict stimuli) | .error "input"
  pure (p, i)

def h := Registry.hooks
def ctxOf (p : Program) (i : Input) : Ctx :=
  { issuerContext h p (inputHead i).2.2.2.1 (inputAnswers i) with conditionChoices := (inputHead i).2.2.1 }

/-- The registered start, as `Step.step`'s start branch runs it (the review's `begin`). -/
def begin (p : Program) (i : Input) : Except Failure State := do
  let c := ctxOf p i
  let .start payload := i | .error (.rejected "input")
  let start ← chooseStart payload.startEvent (← admittedStartsFired h c payload)
  let initial ← advanceClock payload.atMs ((State.initial payload.instanceId (startVariables p payload) payload.businessKey).queueBatch (.ofRoot .seed))
  admitHead h c .start payload.transients
  microStep h c (.ofRoot .input) (.input .start) (some start) State.root (beginRoot h c start payload.trigger) initial

/-- Data's evaluator frame law (`Laws.Data.evaluate_reads`, `construct_reads`) discharges `Declared` for every context
whose evaluators are the registered ones with fixed answers. -/
theorem declaredOf {c : Ctx} {a : Answers}
    (ev : c.evaluate = fun reads => Feature.Data.evaluate { reads with answers := a })
    (co : c.construct = fun reads => Feature.Data.construct Feature.Data.evaluate { reads with answers := a }) :
    Laws.Hooks.Declared c where
  expression := by
    intro context variables expression same
    rw [ev]
    exact Laws.Data.evaluate_reads (context := { context with answers := a }) same
  construct := by
    intro context variables nodes same
    rw [co]
    exact Laws.Data.construct_reads (context := { context with answers := a }) same

theorem ctxOf_declared (p : Program) (i : Input) : Laws.Hooks.Declared (ctxOf p i) := declaredOf rfl rfl

/-- The first enabled moves, through the registered `runEnabled`, to a rest where exactly two idle checks are enabled. -/
def go (c : Ctx) : Nat → State → RunLog → Option UnitKey → Option (State × Ctx × ScopeOccurrence × ScopeOccurrence)
  | 0, _, _, _ => none
  | fuel+1, s, log, batch => do
    let body := settleCtx c log s
    let opts := enabledUnits s batch (idleChecks s)
    if let [.idle a, .idle b] := opts then
      let _ ← (runEnabled h body (.idle a) s).toOption
      let _ ← (runEnabled h body (.idle b) s).toOption
      return (s, body, a, b)
    let e ← opts.head?
    let (unit, t) ← (runEnabled h body e s).toOption
    go c fuel { t with reporting := [] } (RunLog.record log unit) e.batch?

def reached (p : Program) (i : Input) := (begin p i).toOption.bind fun s =>
  go (ctxOf p i) 30 { s with reporting := [] } (RunLog.record {} (.ofRoot .input)) none

/-- `go` hands back a settle context: the evaluators are the input's. -/
theorem go_fields {c : Ctx} : ∀ n s log batch r, go c n s log batch = some r →
    r.2.1.evaluate = c.evaluate ∧ r.2.1.construct = c.construct
  | 0, _, _, _, _, ran => by simp [go] at ran
  | n+1, s, log, batch, r, ran => by
    unfold go at ran
    dsimp only at ran
    split at ran
    · simp only [bind, Option.bind, pure] at ran
      split at ran
      · cases ran
      · split at ran
        · cases ran
        · cases ran; exact ⟨rfl, rfl⟩
    · cases hd : (enabledUnits s batch (idleChecks s)).head? with
      | none => simp [hd, bind, Option.bind] at ran
      | some e =>
        cases ru : (runEnabled h (settleCtx c log s) e s).toOption with
        | none => simp [hd, ru, bind, Option.bind] at ran
        | some ut =>
          simp only [hd, ru, bind, Option.bind] at ran
          exact go_fields n _ _ _ r ran

theorem reached_declared {p : Program} {i : Input} {r} (ran : reached p i = some r) : Laws.Hooks.Declared r.2.1 := by
  unfold reached at ran
  cases b : (begin p i).toOption with
  | none => rw [b] at ran; cases ran
  | some s =>
    rw [b] at ran
    obtain ⟨ev, co⟩ := go_fields _ _ _ _ r ran
    exact declaredOf (a := (ctxOf p i).answers) (ev.trans rfl) (co.trans rfl)

theorem except_ok {ε α : Type} {e : Except ε α} {v : α} (seen : e.toOption = some v) : e = .ok v := by
  cases e <;> simp_all [Except.toOption]

/-- The state an idle unit's completion offers its one write at, with the write (the review's `beforeOffer`). -/
def beforeOffer (r : State × Ctx × ScopeOccurrence × ScopeOccurrence) (e : ScopeOccurrence) : Option (State × WriteEvent) := do
  let unit ← UnitKey.idleUnit? e.id
  let t ← (completeIdleScope h r.2.1 e { r.1 with issuing := unit, issueNext := 0 }).toOption
  let u ← (absorb h r.2.1 r.1.batchSignals.length t).toOption
  guard (u.draft.cancelled.isEmpty && u.status.isRunning)
  let [w] := u.writes.drop u.draft.offered | none
  return (journalDraft unit (.idle e.id) e.element e.id u, w)

def offers (r : State × Ctx × ScopeOccurrence × ScopeOccurrence) (a : State × WriteEvent) :=
  ordered (fun _ => false) r.2.1 a.2 a.1
def foot (r : State × Ctx × ScopeOccurrence × ScopeOccurrence) (a : State × WriteEvent) (R : List OpenItem → List OpenItem → State → Cell → Prop) :=
  withScans (foldCells (fun _ => false) r.2.1 R [a.2] [] a.1)

/-- The offered write lands on `key`'s footprint whenever the head candidate is `key` and its evaluation is not unchanged. -/
theorem writesItem (r : State × Ctx × ScopeOccurrence × ScopeOccurrence) (a : State × WriteEvent) R (q : OpenItem × ConditionTrigger)
    (single : offers r a = [q]) (edge : r.2.1.program.options.conditionalRetrigger = .edge)
    (changed : ¬ Unchanged r.2.1 q.1 q.2 a.1) : (foot r a R).writes (.item q.1.id) := by
  change (stepCells (fun _ => false) r.2.1 R [] a.2 a.1).writes (.item q.1.id) ∨ _
  left
  change (chainCells r.2.1 [] (offers r a) a.1).writes (.item q.1.id) ∨ _
  left
  rw [single]
  simp only [chainCells, Footprint.seq]
  exact .inl (.own edge changed)

/-- The offer of `a` reads the entry of its single candidate `q`, under `edge`. -/
theorem readsItem (r : State × Ctx × ScopeOccurrence × ScopeOccurrence) (a : State × WriteEvent) R (q : OpenItem × ConditionTrigger)
    (single : offers r a = [q]) (edge : r.2.1.program.options.conditionalRetrigger = .edge) :
    (foot r a R).reads (.item q.1.id) := by
  have chainRead : (chainCells r.2.1 [] (offers r a) a.1).reads (.item q.1.id) := by
    rw [single]
    simp only [chainCells, Footprint.seq]
    exact .inl (.own edge)
  exact Or.inl (Or.inl (Or.inl (Or.inr chainRead)))

/-! ## The admitted pair: Pack writes `y`, Track writes `z`, BC reads `x` -/

def pair := (read (include_str "fixtures/pair.json") startNone).toOption.get (by native_decide)
def r := (reached pair.1 pair.2).get (by native_decide)
def x := (beforeOffer r r.2.2.1).get (by native_decide)
def y := (beforeOffer r r.2.2.2).get (by native_decide)
def qx := ((offers r x).head?).get (by native_decide)
def qy := ((offers r y).head?).get (by native_decide)

theorem admitted : AdmissionRegistry.admit pair.1 = none := by native_decide
theorem runs : (Step.step h pair.1 none pair.2).toOption.isSome = true := by native_decide
theorem orderInvariant : (match pair.1.options.branchSchedule with | .orderInvariant => true | _ => false) = true := by native_decide
theorem edge : r.2.1.program.options.conditionalRetrigger = .edge := by
  have d : (match r.2.1.program.options.conditionalRetrigger with | .edge => true | _ => false) = true := by native_decide
  split at d <;> simp_all
/-- The two units write different names, neither the one BC reads, and both offer the one item BC. -/
theorem shape : x.2.name ≠ y.2.name ∧ x.2.name ≠ "x" ∧ y.2.name ≠ "x" ∧ qx.1.id = qy.1.id ∧ qx.1.element.value = "BC" := by
  native_decide
theorem singleX : offers r x = [qx] := single_of (by native_decide)
theorem singleY : offers r y = [qy] := single_of (by native_decide)

/-- **Choice-point accuracy, at the item both units offer**: BC holds the value its predicate reads at both pre-offer
states, so each evaluation is `Unchanged`. -/
theorem accurateX : Unchanged r.2.1 qx.1 qx.2 x.1 := unchanged_of (by native_decide)
theorem accurateY : Unchanged r.2.1 qy.1 qy.2 y.1 := unchanged_of (by native_decide)

/-- **The review's `overlap`, reversed**: under the gated footprint the two offers are apart, on every cell. -/
theorem apart (R T : List OpenItem → List OpenItem → State → Cell → Prop) :
    (∀ c, (foot r x R).writes c → c ≠ .running → ¬ (foot r y T).reads c ∧ (¬ c.Scan → ¬ (foot r y T).writes c)) ∧
    ∀ c, (foot r y T).writes c → c ≠ .running → ¬ (foot r x R).reads c :=
  ⟨fun c w other => (other (single_writes singleX accurateX c w)).elim,
   fun c w other => (other (single_writes singleY accurateY c w)).elim⟩

/-! ## The invariant on the reached witness (C9): BC is recorded at the choice point itself, and stays recorded after
Pack's whole unit, which writes into BC's view (`y` is offered to BC) -/

/-- At the reached choice point (two idle checks enabled), BC's record is the value its predicate reads. -/
theorem accurateAtChoice : ((itemList r.1.openItems).find? (·.id == qx.1.id)).isSome = true ∧ unchangedB r.2.1 qx.1 qx.2 r.1 = true := by
  native_decide
theorem accurateR : Unchanged r.2.1 qx.1 qx.2 r.1 := unchanged_of accurateAtChoice.2
theorem rDeclared : Laws.Hooks.Declared r.2.1 := reached_declared (Option.some_get _).symm

/-- **C9 application of the closing law** on the reached witness: Pack's offer evaluates BC at Pack's pre-offer state, and
`evaluateItem_records` (general, Subscriptions-owned, Data's `Declared` discharged above) gives BC recorded at the
state that evaluation leaves. -/
def evX := (evaluateItem r.2.1 qx.1 qx.2 x.1).toOption.get (by native_decide)
theorem recordedAfterPackEval : Unchanged r.2.1 qx.1 qx.2 evX.1 :=
  evaluateItem_records (fires := evX.2) rDeclared edge (Option.some_get (by native_decide : qx.1.kind.view.conditional.isSome)).symm
    (except_ok (e := evaluateItem r.2.1 qx.1 qx.2 x.1) (Option.some_get _).symm)

def afterPackPair := (runEnabled h r.2.1 (.idle r.2.2.1) r.1).toOption.get (by native_decide)
/-- Pack's real unit ran (its offer evaluated BC) and BC is recorded at the state it left; Track's offer from there is
`Unchanged` too. -/
theorem preservedByPack : ((offerFold (fun _ => false) r.2.1 [x.2] [] x.1).toOption.map (·.2.length)) = some 0 ∧
    unchangedB r.2.1 qx.1 qx.2 afterPackPair.2 = true ∧
    ((beforeOffer ({ afterPackPair.2 with reporting := [] }, r.2.1, r.2.2.1, r.2.2.2) r.2.2.2).bind fun a =>
      (offers ({ afterPackPair.2 with reporting := [] }, r.2.1, r.2.2.1, r.2.2.2) a).head?.map fun q =>
        (q.1.id == qx.1.id, unchangedB r.2.1 q.1 q.2 a.1)) = some (true, true) := by native_decide

/-! ## Control 1, a genuinely changed value: Pack writes `x` (admission refuses it, `flow.concurrentWrite`) -/

def changed := (read (include_str "fixtures/changed.json") startNone).toOption.get (by native_decide)
def rc := (reached changed.1 changed.2).get (by native_decide)
def xc := (beforeOffer rc rc.2.2.1).get (by native_decide)
def yc := (beforeOffer rc rc.2.2.2).get (by native_decide)
def qxc := ((offers rc xc).head?).get (by native_decide)
def qyc := ((offers rc yc).head?).get (by native_decide)
theorem sameC : qyc.1.id = qxc.1.id := by native_decide

theorem changedRefused : AdmissionRegistry.admit changed.1 = some "flow.concurrentWrite" := by native_decide
theorem changedNames : xc.2.name = "x" ∧ qxc.1.element.value = "BC" ∧ (offers rc xc).length = 1 ∧ (offers rc yc).length = 1 := by native_decide
theorem edgeC : rc.2.1.program.options.conditionalRetrigger = .edge := by
  have d : (match rc.2.1.program.options.conditionalRetrigger with | .edge => true | _ => false) = true := by native_decide
  split at d <;> simp_all
theorem changesX : ¬ Unchanged rc.2.1 qxc.1 qxc.2 xc.1 := fun u => by
  have := unchangedB_of u
  revert this; native_decide

/-- The gate does not hide a real change: Pack's offer writes BC, which Track's offer reads, so the frame law's premise
fails as the review's `overlap` says, and only the admission conflict can exclude the pair. -/
theorem changedOverlap R T : ¬ (∀ c, (foot rc xc R).writes c → c ≠ .running →
    ¬ (foot rc yc T).reads c ∧ (¬ c.Scan → ¬ (foot rc yc T).writes c)) := by
  intro separated
  have w := writesItem rc xc R qxc (single_of (by native_decide)) edgeC changesX
  have rd := readsItem rc yc T qyc (single_of (by native_decide)) edgeC
  rw [sameC] at rd
  exact (separated (.item qxc.1.id) w (by simp)).1 rd

/-! ## Control 1′, a genuinely changed value that admission accepts: a root non-interrupting Conditional Event
Sub-Process `Z` on `x`, Pack writes `x`, Track writes `z` -/

def espPair := (read (include_str "fixtures/espNoHold.json") startNone).toOption.get (by native_decide)
def re := (reached espPair.1 espPair.2).get (by native_decide)
def xe := (beforeOffer re re.2.2.1).get (by native_decide)
def ye := (beforeOffer re re.2.2.2).get (by native_decide)
def qxe := ((offers re xe).head?).get (by native_decide)
def qye := ((offers re ye).head?).get (by native_decide)

theorem espAdmitted : AdmissionRegistry.admit espPair.1 = none := by native_decide
theorem espShape : xe.2.name = "x" ∧ ye.2.name = "z" ∧ qye.1.id = qxe.1.id ∧ (offers re xe).length = 1 ∧ (offers re ye).length = 1 := by
  native_decide
theorem edgeE : re.2.1.program.options.conditionalRetrigger = .edge := by
  have d : (match re.2.1.program.options.conditionalRetrigger with | .edge => true | _ => false) = true := by native_decide
  split at d <;> simp_all
/-- Choice-point accuracy holds at the item both offer: Track's evaluation is `Unchanged`, Pack's is not. -/
theorem espGate : unchangedB re.2.1 qye.1 qye.2 ye.1 = true ∧ unchangedB re.2.1 qxe.1 qxe.2 xe.1 = false := by native_decide

/-- **Choice-point accuracy does not suffice for the frame law here**: Pack's offer writes Z's entry and Track's reads it,
though Track's evaluation is unchanged. -/
theorem espOverlap R T : ¬ (∀ c, (foot re xe R).writes c → c ≠ .running →
    ¬ (foot re ye T).reads c ∧ (¬ c.Scan → ¬ (foot re ye T).writes c)) := by
  intro separated
  have cx : ¬ Unchanged re.2.1 qxe.1 qxe.2 xe.1 := fun u => by have := unchangedB_of u; rw [espGate.2] at this; cases this
  have w := writesItem re xe R qxe (single_of (by native_decide)) edgeE cx
  have rd := readsItem re ye T qye (single_of (by native_decide)) edgeE
  rw [espShape.2.2.1] at rd
  exact (separated (.item qxe.1.id) w (by simp)).1 rd

/-- What the frame law misses, measured: after Pack's whole unit, Track's offer of `z` is still `Unchanged` on Z (Pack's
own offer recorded Z), so Track's evaluation is the identity in both orders. -/
def afterPack := (runEnabled h re.2.1 (.idle re.2.2.1) re.1).toOption.get (by native_decide)
def yeAfter := (beforeOffer ({ afterPack.2 with reporting := [] }, re.2.1, re.2.2.1, re.2.2.2) re.2.2.2).get (by native_decide)
theorem espClosed : ((offers ({ afterPack.2 with reporting := [] }, re.2.1, re.2.2.1, re.2.2.2) yeAfter).head?.map fun q =>
    (q.1.id == qxe.1.id, unchangedB re.2.1 q.1 q.2 yeAfter.1)) = some (true, true) := by native_decide

/-- **The commutation core for a changing co-offerer** (C9): Track's offer of `z` writes nothing but `.running` before
Pack's unit and after it, because Z is recorded at both of Track's pre-offer states; the frame law cannot say this, since
Track's evaluation reads the `x` Pack writes (`espOverlap`). -/
def rAfter : State × Ctx × ScopeOccurrence × ScopeOccurrence := ({ afterPack.2 with reporting := [] }, re.2.1, re.2.2.1, re.2.2.2)
def qyAfter := ((offers rAfter yeAfter).head?).get (by native_decide)
theorem trackIdentityBoth (R : List OpenItem → List OpenItem → State → Cell → Prop) :
    (∀ c, (foot re ye R).writes c → c = .running) ∧ (∀ c, (foot rAfter yeAfter R).writes c → c = .running) :=
  ⟨single_writes (single_of (by native_decide)) (unchanged_of espGate.1),
   single_writes (single_of (by native_decide)) (unchanged_of (by native_decide : unchangedB re.2.1 qyAfter.1 qyAfter.2 yeAfter.1 = true))⟩

/-- **The invariant through a unit that changes the value** (C9): Pack's offer of `x` finds Z stale against the new
value and records it (the general closing law, `Declared` discharged for the reached context), and Z is recorded at the
state Pack's whole registered unit leaves. -/
theorem reDeclared : Laws.Hooks.Declared re.2.1 := reached_declared (Option.some_get _).symm
def evXe := (evaluateItem re.2.1 qxe.1 qxe.2 xe.1).toOption.get (by native_decide)
theorem espStale : ¬ Unchanged re.2.1 qxe.1 qxe.2 xe.1 := fun u => by
  have := unchangedB_of u
  rw [espGate.2] at this
  cases this
theorem espRecorded : Unchanged re.2.1 qxe.1 qxe.2 evXe.1 :=
  evaluateItem_records (fires := evXe.2) reDeclared edgeE (Option.some_get (by native_decide : qxe.1.kind.view.conditional.isSome)).symm
    (except_ok (e := evaluateItem re.2.1 qxe.1 qxe.2 xe.1) (Option.some_get _).symm)
theorem espFires : evXe.2 = true := by native_decide
theorem espPreservedByPack : unchangedB re.2.1 qxe.1 qxe.2 re.1 = true ∧ unchangedB re.2.1 qxe.1 qxe.2 afterPack.2 = true := by
  native_decide

/-! ## Control 2, two possible firing issuers: the pair started with `x` set, BC's record made stale (`false`) -/

def pairX := (read (include_str "fixtures/pair.json") startX).toOption.get (by native_decide)
def rx := (reached pairX.1 pairX.2).get (by native_decide)
def bcKey := ((itemList rx.1.openItems).find? (·.element.value == "BC")).get (by native_decide) |>.id
def staleDetail : ConditionalWaitDetail := { lastValue := some false }
/-- The injected state: BC's record set to `false` while `x` is present. Constructed, not reached. -/
def rs : State × Ctx × ScopeOccurrence × ScopeOccurrence := (rx.1.rekindItem bcKey (.conditional staleDetail), rx.2)
def xs := (beforeOffer rs rs.2.2.1).get (by native_decide)
def ys := (beforeOffer rs rs.2.2.2).get (by native_decide)
def qxs := ((offers rs xs).head?).get (by native_decide)
def qys := ((offers rs ys).head?).get (by native_decide)

/-- The reached run is accurate (`true` recorded, since `x` is set) and the injection makes it stale. -/
theorem reachedAccurate : ((((itemList rx.1.openItems).find? (·.element.value == "BC")).bind (·.kind.view.conditional)).bind (·.lastValue)) = some true := by
  native_decide
theorem staleBoth : unchangedB rs.2.1 qxs.1 qxs.2 xs.1 = false ∧ unchangedB rs.2.1 qys.1 qys.2 ys.1 = false ∧ qxs.1.id = bcKey ∧ qys.1.id = bcKey := by
  native_decide
/-- Either unit's offer fires BC: two possible issuers of one firing. -/
theorem firesBoth : ((offerFold (fun _ => false) rs.2.1 [xs.2] [] xs.1).toOption.map (·.2.map (·.id))) = some [bcKey] ∧
    ((offerFold (fun _ => false) rs.2.1 [ys.2] [] ys.1).toOption.map (·.2.map (·.id))) = some [bcKey] := by native_decide
theorem staleOverlap R T : ¬ (∀ c, (foot rs xs R).writes c → c ≠ .running →
    ¬ (foot rs ys T).reads c ∧ (¬ c.Scan → ¬ (foot rs ys T).writes c)) := by
  intro separated
  have edgeS : rs.2.1.program.options.conditionalRetrigger = .edge := by
    have d : (match rs.2.1.program.options.conditionalRetrigger with | .edge => true | _ => false) = true := by native_decide
    split at d <;> simp_all
  have cx : ¬ Unchanged rs.2.1 qxs.1 qxs.2 xs.1 := fun u => by have := unchangedB_of u; rw [staleBoth.1] at this; cases this
  have cy : ¬ Unchanged rs.2.1 qys.1 qys.2 ys.1 := fun u => by have := unchangedB_of u; rw [staleBoth.2.1] at this; cases this
  have wx := writesItem rs xs R qxs (single_of (by native_decide)) edgeS cx
  have wy := writesItem rs ys T qys (single_of (by native_decide)) edgeS cy
  have same : qys.1.id = qxs.1.id := staleBoth.2.2.2.trans staleBoth.2.2.1.symm
  rw [same] at wy
  exact (separated (.item qxs.1.id) wx (by simp)).2 (by simp [Cell.Scan]) wy

/-! ## Control 3, a mutant gate that suppresses an actual firing: "recorded at all" in place of "records the value read now" -/

def UnchangedM (item : OpenItem) (s : State) : Prop :=
  ∀ stored, s.openItems[item.id]? = some stored → ∃ detail, stored.kind.view.conditional = some detail ∧ detail.lastValue.isSome

inductive EvalWritesM (ctx : Ctx) (item : OpenItem) (s : State) : Cell → Prop where
  | own : ctx.program.options.conditionalRetrigger = .edge → ¬ UnchangedM item s → EvalWritesM ctx item s (.item item.id)

def lastAt (s : State) (key : ItemKey) : Option (Option Bool) :=
  (s.openItems[key]?).bind fun item => item.kind.view.conditional.map (·.lastValue)

/-- The mutant's gate holds at the stale state, yet the evaluation fires and changes the record. -/
theorem mutantFires : (evaluateItem rs.2.1 qxs.1 qxs.2 xs.1).toOption.map (fun r => (r.2, lastAt r.1 qxs.1.id)) = some (true, some (some true)) ∧
    lastAt xs.1 qxs.1.id = some (some false) := by native_decide

theorem mutantGate : UnchangedM qxs.1 xs.1 := by
  intro stored found
  have h : lastAt xs.1 qxs.1.id = some (some false) := mutantFires.2
  unfold lastAt at h
  rw [found] at h
  simp only [Option.bind_some] at h
  cases v : stored.kind.view.conditional with
  | none => rw [v] at h; cases h
  | some d => rw [v] at h; simp only [Option.map_some, Option.some.injEq] at h; exact ⟨d, rfl, by rw [h]; rfl⟩

/-- **The mutant footprint is not local**: from the stale state itself, the frame law it states is false. -/
theorem mutantUnsound : ¬ LocalAt (fun _ => True) (evaluateItem rs.2.1 qxs.1 qxs.2)
    ⟨EvalReads rs.2.1 qxs.1 qxs.2 xs.1, EvalWritesM rs.2.1 qxs.1 xs.1⟩ xs.1 := by
  intro localAt
  obtain ⟨⟨t, fires⟩, ran, ftrue, last⟩ : ∃ r, evaluateItem rs.2.1 qxs.1 qxs.2 xs.1 = .ok r ∧ r.2 = true ∧ lastAt r.1 qxs.1.id = some (some true) := by
    cases e : evaluateItem rs.2.1 qxs.1 qxs.2 xs.1 with
    | error _ => have := mutantFires.1; rw [e] at this; cases this
    | ok r => have := mutantFires.1; rw [e] at this; simp only [Except.toOption, Option.map_some, Option.some.injEq, Prod.mk.injEq] at this; exact ⟨r, rfl, this.1, this.2⟩
  obtain ⟨t', _, cells⟩ := localAt xs.1 trivial (fun c _ => .refl c _) t fires ran
  have unwritten : ¬ EvalWritesM rs.2.1 qxs.1 xs.1 (.item qxs.1.id) := by
    intro w; cases w with | own _ ch => exact ch mutantGate
  have frame := ((cells (.item qxs.1.id)).2 unwritten).1
  simp only [Cell.Agree] at frame
  have before := mutantFires.2
  unfold lastAt at last before
  rw [frame] at last
  rw [last] at before
  cases before

end K5bF1.Pair

#print axioms K5bF1.Offer.evaluateItem_local
#print axioms K5bF1.Offer.offerWrites_Local
#print axioms K5bF1.Offer.written_clause
#print axioms K5bF1.Offer.single_writes
#print axioms K5bF1.Offer.evaluateItem_records
#print axioms K5bF1.Offer.offers_apart
#print axioms K5bF1.Pair.rDeclared
#print axioms K5bF1.Pair.recordedAfterPackEval
#print axioms K5bF1.Pair.accurateR
#print axioms K5bF1.Pair.preservedByPack
#print axioms K5bF1.Pair.apart
#print axioms K5bF1.Pair.changedOverlap
#print axioms K5bF1.Pair.staleOverlap
#print axioms K5bF1.Pair.firesBoth
#print axioms K5bF1.Pair.mutantUnsound
#print axioms K5bF1.Pair.espOverlap
#print axioms K5bF1.Pair.espClosed
#print axioms K5bF1.Pair.espRecorded
#print axioms K5bF1.Pair.espPreservedByPack
#print axioms K5bF1.Pair.trackIdentityBoth
