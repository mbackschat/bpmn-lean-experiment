import Kernel.Run
import Kernel.Laws.AdmissionRegistry
import Kernel.Laws.Step.Nested
import Kernel.Laws.Subscriptions
import Kernel.Proofs.Step
import Kernel.Proofs.Step.Subscriptions

/-! # Spike (K5b F2): the host-placed `LiesIn` holds where the review's called boundary refuted `Nests`

The witness `f2w` (the review's `calledstd.json`, exact standards options, admitted by both kernels): the root Call `A`
binds the process `Q`; at `Q`'s top level the User Task `QW` carries the true, non-interrupting Conditional boundary
`QB`. The registered start step (`Step.step Registry.hooks p none input`, the Step-owned relation that admits the input
head and selects the continuation) reserves `QB` in `A`'s called root and fires `occur QB` there.

`Laws.State.LiesIn` now places a boundary by its host (`placeHeader?`): the root's process check and the called root's
level, process and binding read the host's header, and the binding is the one `Feature.Work.Call.calledProcess` takes
(`calledProcessFor … = [bound]`). This file proves:

* `nests_s`, `nestedInv_s`: the repaired `Nests` and `NestedInv` hold at the step's result;
* `occur_nests`, `occur_nestedInv`: `SubscriptionsOps.occur` keeps the repaired pair from its own premises
  (`Owned.itemOccurrences` and `Nests.occurrences`), applied at the witness to `QB`'s open item;
* controls: the old `root` over-acceptance (`old_root_accepts`, `new_root_rejects`), a wrong-process boundary in the
  called root (`rb_rejected`, `tb_rejected`, beside `qb_accepted` on the same holder).

`native_decide` reads only the witness: the parsed program, the step's result and finite list checks whose soundness
is proved for every program and state (`NestsCheck.nests_of`). -/

namespace K5bF2

open Kernel Kernel.Step Kernel.Laws.State

def read (text : String) : Except String (Program × Input) := do
  let p ← Codec.programFromJson (← Codec.parseStrict text)
  let [(_, i, _)] ← Run.stimuliFromJson (← Codec.parseStrict
      "{\"stimuli\":[{\"kind\":\"start\",\"instanceId\":\"I\",\"variables\":[],\"commandId\":\"s0\"}]}") | .error "input"
  pure (p, i)

def pair : Program × Input := (read (include_str "fixtures/f2w.program.json")).toOption.get (by native_decide)
def p : Program := pair.1
def input : Input := pair.2
def s : State := (Step.step Registry.hooks p none input).toOption.get (by native_decide)

theorem toOption_ok {ε α : Type} {x : Except ε α} {a : α} (h : x.toOption = some a) : x = .ok a := by
  cases x with
  | ok v => simp [Except.toOption] at h; rw [h]
  | error e => simp [Except.toOption] at h

/-- The registered start step commits `s`. -/
theorem ran : Step.step Registry.hooks p none input = .ok s := toOption_ok (Option.some_get _).symm

theorem admitted : AdmissionRegistry.admit p = none := by native_decide
theorem scheduled : (match p.options.branchSchedule with | .orderInvariant => true | _ => false) = true := by
  native_decide

def qb : ElementId := ⟨"QB"⟩
def ca : ElementId := ⟨"A"⟩

/-- What the review observed is there: `QB`'s occurrence stands in `A`'s called root. -/
theorem observed : (s.occurrences.any fun o => o.element == qb && s.scopes.any fun x =>
    x.id == o.scope && x.element == some ca && x.calledInstance.isSome) = true := by native_decide

end K5bF2

namespace K5bF2.NestsCheck

open Kernel Kernel.Laws.State

def rootProcB (program : Program) (id : ElementId) : Bool :=
  match placeHeader? program id with
  | some header => (program.processOf header).isNone
  | none => true

def calledB (program : Program) (holder : ScopeOccurrence) (id : ElementId) : Bool :=
  holder.calledInstance.isSome &&
  match holder.element with
  | none => false
  | some call => match program.element? call with
    | none => false
    | some callElement => match callElement.activity? with
      | none => false
      | some (_, payload) => match payload.work.call? with
        | none => false
        | some work => match placeHeader? program id with
          | none => false
          | some host => host.parent.isNone && match program.processOf host with
            | none => false
            | some process => match program.calledProcessFor program.options.calledElementResolution
                (program.caller callElement.header) work with
              | [bound] => decide (bound.definition = process.definition)
              | _ => false

theorem called_of {program : Program} {holder : ScopeOccurrence} {id : ElementId} (b : calledB program holder id = true) :
    LiesIn program holder id := by
  unfold calledB at b
  simp only [Bool.and_eq_true] at b
  obtain ⟨isCalled, b⟩ := b
  split at b
  · cases b
  rename_i call held
  split at b
  · cases b
  rename_i callElement found
  split at b
  · cases b
  rename_i header payload activity
  split at b
  · cases b
  rename_i work works
  split at b
  · cases b
  rename_i host placed
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at b
  obtain ⟨level, b⟩ := b
  split at b
  · cases b
  rename_i process processOf
  split at b
  · rename_i bound only
    exact .called isCalled held found activity works placed level processOf only (of_decide_eq_true b)
  · cases b

def liesB (program : Program) (holder : ScopeOccurrence) (id : ElementId) : Bool :=
  (holder.element.isNone && (ilParent program id).isNone && rootProcB program id) ||
  (holder.element.isNone && (program.children none).any (·.header.id == id)) ||
  (match holder.element with | some x => ilParent program id == some x | none => false) ||
  holder.element == some id ||
  calledB program holder id

theorem lies_of {program : Program} {holder : ScopeOccurrence} {id : ElementId} (b : liesB program holder id = true) :
    LiesIn program holder id := by
  unfold liesB at b
  rcases Bool.or_eq_true_iff.mp b with b | called
  · simp only [Bool.or_eq_true, Bool.and_eq_true, Option.isNone_iff_eq_none, List.any_eq_true, beq_iff_eq] at b
    rcases b with ((⟨⟨none_, parent⟩, process⟩ | ⟨none_, el, member, named⟩) | inside) | self
    · refine .root none_ parent fun header found => ?_
      unfold rootProcB at process
      rw [found] at process
      exact Option.isNone_iff_eq_none.mp process
    · exact .top none_ ⟨el, member, named⟩
    · split at inside
      · rename_i x held; exact .inside held (by simpa using inside)
      · cases inside
    · exact .self self
  · exact called_of called

def placedB (program : Program) (holder : ScopeOccurrence) (id : ElementId) : Bool :=
  liesB program holder id || match ilParent program id with
    | some sub => liesB program holder sub
    | none => false

theorem placed_of {program : Program} {holder : ScopeOccurrence} {id : ElementId} (b : placedB program holder id = true) :
    PlacedIn program holder id := by
  unfold placedB at b
  rcases Bool.or_eq_true_iff.mp b with lies | below
  · exact .lies (lies_of lies)
  · split at below
    · rename_i sub up; exact .below up (lies_of below)
    · cases below

def placedAtB (program : Program) (s : State) (scope : ScopeOccurrenceId) (id : ElementId) : Bool :=
  s.scopes.all fun holder => holder.id != scope || placedB program holder id

theorem placedAt_of {program : Program} {s : State} {scope : ScopeOccurrenceId} {id : ElementId}
    (b : placedAtB program s scope id = true) : PlacedAt program s scope id := fun holder held named => by
  have one := List.all_eq_true.mp b holder held
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at one
  exact placed_of (one.resolve_left (fun ne => ne named))

def beginB (program : Program) (s : State) (request : BeginRequest) : Bool :=
  placedAtB program s request.scope request.element &&
    s.occurrences.all fun o => request.reserved != some o.id || o.element == request.element

theorem begin_of {program : Program} {s : State} {request : BeginRequest} (b : beginB program s request = true) :
    BeginPlaced program s request := by
  unfold beginB at b
  simp only [Bool.and_eq_true] at b
  refine ⟨placedAt_of b.1, fun o member named => ?_⟩
  have one := List.all_eq_true.mp b.2 o member
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at one
  exact one.resolve_left (fun ne => ne named)

def nestsB (program : Program) (s : State) : Bool :=
  (s.scopes.all fun child => s.scopes.all fun holder => child.parent != some holder.id ||
    match child.element with
    | some id => (program.element? id).isSome && placedB program holder id
    | none => false) &&
  (s.scopes.all fun holder => holder.id != State.root || holder.element.isNone) &&
  (s.occurrences.all fun o => placedAtB program s o.scope o.element) &&
  ((allQueuedTokens s).all fun token => match token with
    | .flow flow scope _ => match program.target? flow with
      | some target => placedAtB program s scope target
      | none => true
    | .begin request => beginB program s request
    | _ => true) &&
  ((allSignals s).all fun signal => match signal with
    | .begin request => beginB program s request
    | .occur element scope _ _ _ _ => placedAtB program s scope element
    | _ => true)

theorem nests_of {program : Program} {s : State} (b : nestsB program s = true) : Nests program s := by
  unfold nestsB at b
  simp only [Bool.and_eq_true] at b
  obtain ⟨⟨⟨⟨key, root⟩, occurrences⟩, tokens⟩, signals⟩ := b
  refine ⟨fun child inside holder held linked => ?_, ⟨fun holder held named => ?_, fun o member => ?_,
    fun flow scope source member target found => ?_, fun request queued => ?_,
    fun element scope leave writes rule offers member => ?_⟩⟩
  · have one := List.all_eq_true.mp (List.all_eq_true.mp key child inside) holder held
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at one
    have rest := one.resolve_left (fun ne => ne linked)
    split at rest
    · rename_i id named
      simp only [Bool.and_eq_true] at rest
      exact .intro named rest.1 (placed_of rest.2)
    · cases rest
  · have one := List.all_eq_true.mp root holder held
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Option.isNone_iff_eq_none] at one
    exact one.resolve_left (fun ne => ne named)
  · exact placedAt_of (List.all_eq_true.mp occurrences o member)
  · have one := List.all_eq_true.mp tokens _ member
    simp only [found] at one
    exact placedAt_of one
  · rcases queued with signalled | token
    · have one := List.all_eq_true.mp signals _ signalled
      exact begin_of one
    · have one := List.all_eq_true.mp tokens _ token
      exact begin_of one
  · exact placedAt_of (List.all_eq_true.mp signals _ member)

end K5bF2.NestsCheck

namespace K5bF2

open Kernel Kernel.Step Kernel.Laws.State

/-! ## The repaired invariant at the witness -/

/-- **The repaired `Nests` holds after the registered start step.** -/
theorem nests_s : Nests p s := NestsCheck.nests_of (by native_decide)

/-- `WellFormed` at the step's result, from the registered start's own `WellFormed` theorem. -/
theorem formed_s : WellFormed p s := (Kernel.Proofs.Step.registered_startIs p input s ran).formed

/-- **K5b's invariant holds at the admitted reachable state** the review's `Called.lean` refuted the old one at. -/
theorem nestedInv_s : Laws.Step.NestedInv p s := ⟨formed_s, nests_s⟩

/-! ## One producer: Subscriptions' `occur` of a boundary -/

/-- **`SubscriptionsOps.occur` keeps the repaired `Nests`** from its own premise `item ∈ openItems` alone: the item's
reservation stands with its element and scope (`Owned.itemOccurrences`), where `Nests.occurrences` placed it. No
premise of another feature, and none on `LiesIn`'s cases: a boundary in a called root is placed by the same reservation. -/
theorem occur_nests {program : Program} {state : State} (formed : WellFormed program state) (nests : Nests program state)
    {item : OpenItem} (open_ : item ∈ itemList state.openItems) {element : ElementId} (same : element = item.element)
    (leave : Leave) (writes : List (String × Value)) (rule : WriteRule) (offers : List WriteEvent) :
    Nests program (state.signal (.occur element item.scope leave writes rule offers)) := by
  refine signal_nests nests (fun _ made => by cases made) (fun e scope _ _ _ _ made => ?_)
  cases made
  obtain ⟨o, member, _, el, sc⟩ := formed.owned.itemOccurrences item open_
  have placed := nests.2.occurrences o member
  rw [el, sc] at placed
  exact same ▸ placed

/-- The `occur` field of `SubscriptionsOps` for `NestedInv`, beside its `WellFormed` fill (`Proofs.Step.subscriptionsOps`). -/
theorem occur_nestedInv {program : Program} : ∀ state item element leave writes, Laws.Step.NestedInv program state →
    item ∈ itemList state.openItems → Laws.IL.BoundaryOf program element → element = item.element →
    (∀ selected, leave = .flows selected → ∀ flow ∈ selected, Laws.Flow.Lists program item.element flow) →
    Laws.Step.NestedInv program (state.signal (.occur element item.scope leave writes .outward [])) :=
  fun state item element leave writes holds open_ boundary same lists =>
    ⟨(Kernel.Proofs.Step.subscriptionsOps (program := program)).occur state item element leave writes holds.1 open_
      boundary same lists, occur_nests holds.1 holds.2 open_ same leave writes .outward []⟩

/-- `QB`'s item is still open at the witness (non-interrupting). -/
theorem qb_open : ∃ item ∈ itemList s.openItems, item.element = qb := by
  have b : ((itemList s.openItems).any fun item => item.element == qb) = true := by native_decide
  simp only [List.any_eq_true, beq_iff_eq] at b
  exact b

/-- **The producer applied at the witness:** `QB`'s next firing, the `occur` the Conditional's re-evaluation queues in
the called root, keeps `NestedInv`. -/
theorem qb_occur_keeps : ∃ item ∈ itemList s.openItems, item.element = qb ∧ ∀ leave writes rule offers,
    Nests p (s.signal (.occur qb item.scope leave writes rule offers)) := by
  obtain ⟨item, open_, named⟩ := qb_open
  exact ⟨item, open_, named, fun leave writes rule offers =>
    occur_nests formed_s nests_s open_ named.symm leave writes rule offers⟩

end K5bF2

namespace K5bF2.NestsCheck

open Kernel Kernel.Laws.State

/-- The checker decides `LiesIn`: it accepts every case, so a `false` refutes. -/
theorem lies_complete {program : Program} {holder : ScopeOccurrence} {id : ElementId} (lies : LiesIn program holder id) :
    liesB program holder id = true := by
  unfold liesB
  cases lies with
  | root none_ parent process =>
    have proc : rootProcB program id = true := by
      unfold rootProcB
      split
      · rename_i header found; simp [process header found]
      · rfl
    simp [none_, parent, proc]
  | top none_ found =>
    obtain ⟨el, member, named⟩ := found
    simp only [none_, Option.isNone_none, Bool.true_and, Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
    exact .inl (.inl (.inl (.inr ⟨el, member, named⟩)))
  | inside held parent => simp [held, parent]
  | self held => simp [held]
  | called isCalled held found activity works placed level processOf only same =>
    have c : calledB program holder id = true := by
      simp [calledB, isCalled, held, found, activity, works, placed, level, processOf, only, same]
    simp [c]

theorem not_lies {program : Program} {holder : ScopeOccurrence} {id : ElementId} (b : liesB program holder id = false) :
    ¬ LiesIn program holder id := fun lies => by rw [lies_complete lies] at b; cases b

end K5bF2.NestsCheck

namespace K5bF2

open Kernel Kernel.Laws.State

/-! ## Controls -/

/-- The definition this spike replaces, verbatim (`Kernel/Laws/State/Nested.lean` at `97ee91ad0`). -/
inductive LiesInOld (program : Program) (holder : ScopeOccurrence) (id : ElementId) : Prop where
  | root : holder.element = none → ilParent program id = none →
      (∀ element, program.element? id = some element → program.processOf element.header = none) → LiesInOld program holder id
  | top : holder.element = none → (∃ element ∈ program.children none, element.header.id = id) → LiesInOld program holder id
  | inside {x : ElementId} : holder.element = some x → ilParent program id = some x → LiesInOld program holder id
  | self : holder.element = some id → LiesInOld program holder id
  | called {call : ElementId} {callElement element : Element} {header : Header} {payload : ActivityPayload}
      {work : CallWork} {process bound : CalledProcess} : holder.calledInstance.isSome = true →
      holder.element = some call → program.element? call = some callElement →
      callElement.activity? = some (header, payload) → payload.work.call? = some work →
      program.element? id = some element → program.processOf element.header = some process →
      bound ∈ program.calledProcessFor program.options.calledElementResolution
        (program.caller callElement.header) work →
      bound.definition = process.definition → LiesInOld program holder id

def rootHolder : ScopeOccurrence := (s.scopes.find? (·.id == State.root)).get (by native_decide)
def calledHolder : ScopeOccurrence :=
  (s.scopes.find? fun x => x.element == some ca && x.calledInstance.isSome).get (by native_decide)

/-- `QB`'s occurrence stands in `calledHolder`, the one called root of the witness. -/
theorem qb_in_called : (s.occurrences.any fun o => o.element == qb && o.scope == calledHolder.id) = true := by
  native_decide

/-- **F2's mechanism, at `LiesIn`:** the old definition rejects `QB` in the called root that holds it, the new accepts. -/
theorem old_called_rejects : ¬ LiesInOld p calledHolder qb := by
  intro lies
  have par : ilParent p qb = none := by native_decide
  have miss : p.element? qb = none := by native_decide
  have el : calledHolder.element = some ca := by native_decide
  cases lies with
  | root n => rw [el] at n; cases n
  | top n => rw [el] at n; cases n
  | inside _ up => rw [par] at up; cases up
  | self same => rw [el] at same; simp [ca, qb] at same
  | called _ _ _ _ _ found => rw [miss] at found; cases found

theorem new_called_accepts : LiesIn p calledHolder qb := NestsCheck.lies_of (by native_decide)

/-- **The old `root` over-acceptance:** `QB`, a boundary of the called process `Q`, passes the old root case vacuously
(`element? QB = none`), and the new one rejects it, as it rejects it below the root's level. -/
theorem old_root_accepts : LiesInOld p rootHolder qb := by
  have el : rootHolder.element = none := by native_decide
  have par : ilParent p qb = none := by native_decide
  have miss : p.element? qb = none := by native_decide
  exact .root el par fun element found => by rw [miss] at found; cases found

theorem new_root_rejects : ¬ LiesIn p rootHolder qb := NestsCheck.not_lies (by native_decide)

theorem new_root_rejects_placed : ¬ PlacedIn p rootHolder qb := by
  intro placed
  cases placed with
  | lies lies => exact new_root_rejects lies
  | below parent _ =>
    have par : ilParent p qb = none := by native_decide
    rw [par] at parent; cases parent

/-! ### Wrong-process boundaries (`fixtures/f2neg.program.json`: `f2w` plus `RW`/`RB` at the top level of a second
called process `R`, and `TW`/`TB` at the root process's top level) -/

def pneg : Program := (read (include_str "fixtures/f2neg.program.json")).toOption.get (by native_decide) |>.1
def rb : ElementId := ⟨"RB"⟩
def tb : ElementId := ⟨"TB"⟩

/-- The control program's boundaries are what they claim: `RB`'s host is in `R`, `TB`'s in the root process, `QB`'s in
`Q`, and `A` still binds `Q` alone. -/
theorem neg_shape : ((placeHeader? pneg rb).bind (pneg.processOf ·)).map (·.definition.key) = some "R" ∧
    ((placeHeader? pneg tb).map fun h => (pneg.processOf h).isNone) = some true ∧
    ((placeHeader? pneg qb).bind (pneg.processOf ·)).map (·.definition.key) = some "Q" := by
  native_decide

/-- Discrimination: the same called-root holder accepts `QB`, of the process `A` binds… -/
theorem qb_accepted : LiesIn pneg calledHolder qb := NestsCheck.lies_of (by native_decide)
/-- …and rejects a boundary of another called process… -/
theorem rb_rejected : ¬ LiesIn pneg calledHolder rb := NestsCheck.not_lies (by native_decide)
/-- …and a boundary of the root process. -/
theorem tb_rejected : ¬ LiesIn pneg calledHolder tb := NestsCheck.not_lies (by native_decide)
/-- The root holds the root process's boundary and neither called process's. -/
theorem tb_root : LiesIn pneg rootHolder tb := NestsCheck.lies_of (by native_decide)
theorem rb_root_rejected : ¬ LiesIn pneg rootHolder rb := NestsCheck.not_lies (by native_decide)
theorem old_rb_root_accepts : LiesInOld pneg rootHolder rb := by
  have el : rootHolder.element = none := by native_decide
  have par : ilParent pneg rb = none := by native_decide
  have miss : pneg.element? rb = none := by native_decide
  exact .root el par fun element found => by rw [miss] at found; cases found

end K5bF2

#print axioms K5bF2.nests_s
#print axioms K5bF2.nestedInv_s
#print axioms K5bF2.occur_nests
#print axioms K5bF2.occur_nestedInv
#print axioms K5bF2.qb_occur_keeps
#print axioms K5bF2.NestsCheck.lies_complete
#print axioms K5bF2.old_called_rejects
#print axioms K5bF2.new_root_rejects
#print axioms K5bF2.rb_rejected
#print axioms K5bF2.old_rb_root_accepts
#print axioms K5bF2.neg_shape

namespace K5bF2

open Kernel Kernel.Laws.State

/-! ## Supply: a boundary lies where its host does

The reservation a Subscriptions `subscribe*` field makes for a boundary, and the `occur` Propagation's
`boundaryFire_keeps` queues, name the boundary in the scope occurrence of its host's occurrence. `Nests` places the host
there; the host-placed `LiesIn` moves that placement to the boundary from IL facts alone, except where the host lies in
a scope occurrence of its own element (`self`): a Multi-Instance instance, whose begin opens no boundary
(`Step.opensBoundaries`), or a compensation handler in its context, whose boundaries admission refuses
(`compensation.handlerBoundary`; probe `review-c/f2/hb.mjs`). That exclusion is the premise `notSelf`. -/

theorem placeHeader?_of_boundary {program : Program} {b : ElementId} {hostEl : Element} {boundary : Boundary}
    (none_ : program.element? b = none) (bound : program.boundary? b = some (hostEl, boundary)) :
    placeHeader? program b = some hostEl.header := by
  simp only [placeHeader?, none_, bound, Option.map_some]

theorem ilParent_of_boundary {program : Program} {b : ElementId} {hostEl : Element} {boundary : Boundary}
    (none_ : program.element? b = none) (bound : program.boundary? b = some (hostEl, boundary)) :
    ilParent program b = hostEl.header.parent := by
  rw [ilParent_eq_placeHeader, placeHeader?_of_boundary none_ bound]; rfl

/-- A root-process top-level element belongs to no called process. -/
theorem processOf_root {program : Program} {el : Element} (member : el ∈ program.children none)
    (found : program.element? el.header.id = some el) : program.processOf el.header = none := by
  obtain ⟨inside, cond⟩ := List.mem_filter.mp member
  have parent : el.header.parent = none := by
    cases h : el.header.parent with
    | none => rfl
    | some _ => simp [h] at cond
  have uncalled : program.inCalledProcess el.header.id = false := by
    cases h : program.inCalledProcess el.header.id with
    | false => rfl
    | true => simp [h] at cond
  rw [Laws.IL.processOf_top (by simp [found, parent])]
  simp only [Program.inCalledProcess, List.any_eq_false] at uncalled
  rw [List.find?_eq_none]
  intro process member'
  simpa using uncalled process member'

/-- **A boundary lies where its host lies**, but in a scope occurrence of the host's own element. -/
theorem boundary_lies {program : Program} {holder : ScopeOccurrence} {host b : ElementId} {hostEl : Element}
    {boundary : Boundary} (found : program.element? host = some hostEl) (named : hostEl.header.id = host)
    (one : ∀ el ∈ program.elements, el.header.id = host → el = hostEl)
    (unique : program.element? b = none) (bound : program.boundary? b = some (hostEl, boundary))
    (lies : LiesIn program holder host) (notSelf : holder.element ≠ some host) : LiesIn program holder b := by
  have sameHeader : placeHeader? program b = placeHeader? program host := by
    rw [placeHeader?_of_boundary unique bound, placeHeader?_of_element found]
  have sameParent : ilParent program b = ilParent program host := by
    rw [ilParent_eq_placeHeader, ilParent_eq_placeHeader, sameHeader]
  cases lies with
  | root none_ parent process => exact .root none_ (sameParent ▸ parent) (sameHeader ▸ process)
  | top none_ top =>
    obtain ⟨el, member, id⟩ := top
    have same : el = hostEl := one el (List.mem_filter.mp member).1 id
    subst same
    have parent : el.header.parent = none := by
      have cond := (List.mem_filter.mp member).2
      cases h : el.header.parent with
      | none => rfl
      | some _ => simp [h] at cond
    refine .root none_ (by rw [ilParent_of_boundary unique bound, parent]) fun header placed => ?_
    rw [placeHeader?_of_boundary unique bound] at placed
    cases placed
    exact processOf_root member (id ▸ found)
  | inside held parent => exact .inside held (sameParent ▸ parent)
  | self held => exact absurd held notSelf
  | called isCalled held found' activity works placed level process only same =>
    exact .called isCalled held found' activity works (sameHeader ▸ placed) level process only same

end K5bF2

namespace K5bF2

open Kernel Kernel.Laws.State

/-- **The supply at a boundary's reservation or occurrence:** a begun host occurrence standing in `scope`, where
`Nests` places it, places its boundary there, given the IL facts and that no holder keyed `scope` is the host's own. -/
theorem boundary_placed {program : Program} {s : State} (nests : Nests program s) {o : Occurrence}
    (member : o ∈ s.occurrences) {hostEl : Element} {boundary : Boundary} {b : ElementId}
    (found : program.element? o.element = some hostEl) (named : hostEl.header.id = o.element)
    (one : ∀ el ∈ program.elements, el.header.id = o.element → el = hostEl)
    (unique : program.element? b = none) (bound : program.boundary? b = some (hostEl, boundary))
    (notSelf : ∀ holder ∈ s.scopes, holder.id = o.scope → holder.element ≠ some o.element) :
    PlacedAt program s o.scope b := fun holder held key => by
  cases nests.2.occurrences o member holder held key with
  | lies lies => exact .lies (boundary_lies found named one unique bound lies (notSelf holder held key))
  | below parent lies =>
    refine .below (sub := _) ?_ lies
    rw [ilParent_of_boundary unique bound, ← ilParent_of_element found]
    exact parent

end K5bF2

#print axioms K5bF2.boundary_lies
#print axioms K5bF2.boundary_placed

namespace K5bF2

open Kernel Kernel.Laws.State

/-! ## A reservation-writing field: `SubscriptionsOps.subscribeConditional` for `NestedInv`

`subscribe*` reserves an occurrence (`State.openSubscription` → `State.reserve`), which `Nests.occurrences` reads, so no
`Nests.same` fill exists. The field's own anchor premise (`Laws.Flow.Anchored`) is per process; the fill takes the
IL-level `PlacedAt` beside it, which `boundary_placed` supplies at a boundary site. -/

/-- **Opening a subscription** where its element's work lies keeps `Nests`: its reservation is the one occurrence it
adds, and the item, positions and journal it writes are read by no clause. -/
theorem openSubscription_nests {program : Program} {s : State} (formed : WellFormed program s) (nests : Nests program s)
    (kind : OpenKind) {element : ElementId} {scope : ScopeOccurrenceId} (site : ItemSite) (released : Option FlowSource)
    (stands : scope ∈ standingKeys s) (placed : PlacedAt program s scope element) :
    Nests program (s.openSubscription kind element scope site released).1 := by
  rw [openSubscription_eq s kind element scope site released, putItem_eq]
  have reserved : Nests program (s.reserve element scope site.role .flow released).1 := by
    have reserves := reserve_reserves s element scope site.role .flow released
    refine nests.put reserves.scopeMap reserves.tokens reserves.signals fun o inside => ?_
    rcases reserves.mem_occurrences inside with old | rfl
    · exact .inl old
    refine .inr ⟨by rw [reserves.placed, reserves.kind]; exact placed, fun request queued named => ?_⟩
    exact absurd named (unnamed_of_unissued formed (reserves.fresh formed.issuer (by rw [reserves.placed]; exact stands))
      request queued)
  exact reserved.same rfl rfl rfl rfl

/-- The `subscribeConditional` field for `NestedInv`: the `WellFormed` fill (`Proofs.Step.subscriptionsOps`) beside
`openSubscription_nests`, with the added premise `placed`. -/
theorem subscribeConditional_nestedInv {program : Program} : ∀ state (detail : ConditionalWaitDetail) element scope site,
    Laws.Step.NestedInv program state → site.role = .element →
    (∃ entry ∈ state.scopes, entry.id = scope) →
    (∀ id, site.host? = some id → ∃ occurrence ∈ state.occurrences, occurrence.id = id ∧ occurrence.begun = true ∧
      occurrence.scope = scope) → Laws.IL.Reservable program element → Laws.State.Declares program site element →
    Laws.Flow.Anchored (Laws.Step.NestedInv program) program state element scope → (site = .start →
      ∃ child ∈ Laws.State.declaredAt program state scope, Laws.State.StartsUnder program element child.header.id) →
    PlacedAt program state scope element →
    Laws.Step.NestedInv program (state.openSubscription (.conditional detail) element scope site).1 :=
  fun state detail element scope site holds role stands hangs reservable declares anchored starts placed =>
    ⟨(Kernel.Proofs.Step.subscriptionsOps (program := program)).subscribeConditional state detail element scope site
        holds.1 role stands hangs reservable declares (anchored.mono fun _ h => h.1) starts,
      openSubscription_nests holds.1 holds.2 _ site none
        (by obtain ⟨entry, member, named⟩ := stands; exact named ▸ List.mem_map.mpr ⟨entry, member, rfl⟩) placed⟩

end K5bF2

#print axioms K5bF2.openSubscription_nests
#print axioms K5bF2.subscribeConditional_nestedInv

namespace K5bF2

open Kernel Kernel.Laws.State

/-! ## The called-root binding as a state fact (F3's `CalledAnchor` row)

`Laws.Flow.CalledAnchor` and `Laws.State.declaredAt` read the definition a called root *recorded*
(`State.enterCalled`'s `definition`), while `LiesIn.called` reads the binding off the IL, as `Feature.Work.Call.calledProcess`
takes it. `CalledBound` links them: every called root's recorded definition is the one its Call binds. Its producer is
Work's `enterCalled` alone, whose applier computed `calledProcess … = .ok process` and passes `process.definition`. -/

def CalledBound (program : Program) (s : State) : Prop :=
  ∀ holder ∈ s.scopes, holder.calledInstance.isSome = true →
    ∃ call callElement header payload work bound, holder.element = some call ∧ program.element? call = some callElement ∧
      callElement.activity? = some (header, payload) ∧ payload.work.call? = some work ∧
      program.calledProcessFor program.options.calledElementResolution (program.caller callElement.header) work =
        [bound] ∧
      (s.slots.instances[holder.id]?).bind (·.definition) = some bound.definition

/-- **Supply at a called root:** a top-level element of the process the root recorded lies in it, given `CalledBound` and
the IL facts that place a process's child (its header's parent is none, its process is one of the recorded definition). -/
theorem recorded_lies {program : Program} {s : State} (bound : CalledBound program s) {holder : ScopeOccurrence}
    (member : holder ∈ s.scopes) (isCalled : holder.calledInstance.isSome = true) {id : ElementId} {child : Header}
    {process : CalledProcess} (placed : placeHeader? program id = some child) (level : child.parent = none)
    (processOf : program.processOf child = some process)
    (recorded : (s.slots.instances[holder.id]?).bind (·.definition) = some process.definition) :
    LiesIn program holder id := by
  obtain ⟨call, callElement, header, payload, work, b, held, found, activity, works, only, def_⟩ := bound holder member isCalled
  rw [recorded] at def_
  exact .called isCalled held found activity works placed level processOf only (Option.some.inj def_).symm

def calledBoundB (program : Program) (s : State) : Bool :=
  s.scopes.all fun holder => !holder.calledInstance.isSome ||
    match holder.element with
    | none => false
    | some call => match program.element? call with
      | none => false
      | some callElement => match callElement.activity? with
        | none => false
        | some (_, payload) => match payload.work.call? with
          | none => false
          | some work => match program.calledProcessFor program.options.calledElementResolution
              (program.caller callElement.header) work with
            | [bound] => decide ((s.slots.instances[holder.id]?).bind (·.definition) = some bound.definition)
            | _ => false

theorem calledBound_of {program : Program} {s : State} (b : calledBoundB program s = true) : CalledBound program s := by
  intro holder member isCalled
  have one := List.all_eq_true.mp b holder member
  simp only [isCalled, Bool.not_true, Bool.false_or] at one
  split at one
  · cases one
  rename_i call held
  split at one
  · cases one
  rename_i callElement found
  split at one
  · cases one
  rename_i header payload activity
  split at one
  · cases one
  rename_i work works
  split at one
  · rename_i bound only
    exact ⟨call, callElement, header, payload, work, bound, held, found, activity, works, only, of_decide_eq_true one⟩
  · cases one

/-- `CalledBound` holds at the witness: `A`'s called root recorded `Q`, the process `A` binds. -/
theorem calledBound_s : CalledBound p s := calledBound_of (by native_decide)

end K5bF2

#print axioms K5bF2.recorded_lies
#print axioms K5bF2.calledBound_s
