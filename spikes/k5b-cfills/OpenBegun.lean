import Kernel.Run
import Kernel.Laws.AdmissionRegistry
import Kernel.Laws.Step.Nested
import Kernel.Proofs.Step

/-! # Spike (K5b c-fills, fill (c)): `HookContract.openBegun`'s field for `NestedInv` as stated

`HookContract.openBegun` gives the hook a begun host whose scope occurrence stands, and any `boundaries` flag. Step
passes `opensBoundaries` (false for a looping element) to an Activity's entry and `!boundaries.isEmpty` to a body's,
so the registered hook never opens a looping element's boundaries on one of its instances; the field does not say so.
This file decides whether the `Nests` fill of that field can be proved without a new premise: on the admitted `mibw`
witness (`spikes/k5b-notself`), at the committed start state, it calls the registered `openBegun` on an instance of the
looping `X` with the flag set and shows that `Nests` held before and fails after, with every premise the field gives
proved. The checker is reason C's (`spikes/k5b-reasonc`), copied: sound, and complete for `PlacedIn`, so `false`
refutes. -/

namespace K5bCFills.OpenBegun.Check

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

theorem called_of {program : Program} {holder : ScopeOccurrence} {work : Continuation} {id : ElementId}
    (b : calledB program holder id = true) : LiesIn program holder work id := by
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
  rename_i works works'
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
    exact .called isCalled held found activity works' placed level processOf only (of_decide_eq_true b)
  · cases b

def liesB (program : Program) (holder : ScopeOccurrence) (work : Continuation) (id : ElementId) : Bool :=
  (holder.element.isNone && (ilParent program id).isNone && rootProcB program id) ||
  (holder.element.isNone && (program.children none).any (·.header.id == id)) ||
  (match holder.element with | some x => ilParent program id == some x | none => false) ||
  (holder.element == some id && selfReason program work id) ||
  calledB program holder id

theorem lies_of {program : Program} {holder : ScopeOccurrence} {work : Continuation} {id : ElementId}
    (b : liesB program holder work id = true) : LiesIn program holder work id := by
  unfold liesB at b
  rcases Bool.or_eq_true_iff.mp b with b | called
  · simp only [Bool.or_eq_true, Bool.and_eq_true, Option.isNone_iff_eq_none, List.any_eq_true, beq_iff_eq] at b
    rcases b with ((⟨⟨none_, parent⟩, process⟩ | ⟨none_, el, member, named⟩) | inside) | ⟨self, reasoned⟩
    · refine .root none_ parent fun header found => ?_
      unfold rootProcB at process
      rw [found] at process
      exact Option.isNone_iff_eq_none.mp process
    · exact .top none_ ⟨el, member, named⟩
    · split at inside
      · rename_i x held; exact .inside held (by simpa using inside)
      · cases inside
    · exact .self self reasoned
  · exact called_of called

theorem lies_complete {program : Program} {holder : ScopeOccurrence} {work : Continuation} {id : ElementId}
    (lies : LiesIn program holder work id) : liesB program holder work id = true := by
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
  | self held reasoned => simp [held, reasoned]
  | called isCalled held found activity works placed level processOf only same =>
    have c : calledB program holder id = true := by
      simp [calledB, isCalled, held, found, activity, works, placed, level, processOf, only, same]
    simp [c]

def placedB (program : Program) (holder : ScopeOccurrence) (work : Continuation) (id : ElementId) : Bool :=
  liesB program holder work id || match ilParent program id with
    | some sub => liesB program holder work sub
    | none => false

theorem placed_of {program : Program} {holder : ScopeOccurrence} {work : Continuation} {id : ElementId}
    (b : placedB program holder work id = true) : PlacedIn program holder work id := by
  unfold placedB at b
  rcases Bool.or_eq_true_iff.mp b with lies | below
  · exact .lies (lies_of lies)
  · split at below
    · rename_i sub up; exact .below up (lies_of below)
    · cases below

theorem placed_complete {program : Program} {holder : ScopeOccurrence} {work : Continuation} {id : ElementId}
    (placed : PlacedIn program holder work id) : placedB program holder work id = true := by
  unfold placedB
  cases placed with
  | lies lies => simp [lies_complete lies]
  | below up lies => simp [up, lies_complete lies]

def placedAtB (program : Program) (s : State) (work : Continuation) (scope : ScopeOccurrenceId) (id : ElementId) : Bool :=
  s.scopes.all fun holder => holder.id != scope || placedB program holder work id

theorem placedAt_of {program : Program} {s : State} {work : Continuation} {scope : ScopeOccurrenceId} {id : ElementId}
    (b : placedAtB program s work scope id = true) : PlacedAt program s work scope id := fun holder held named => by
  have one := List.all_eq_true.mp b holder held
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at one
  exact placed_of (one.resolve_left (fun ne => ne named))

def beginB (program : Program) (s : State) (request : BeginRequest) : Bool :=
  placedAtB program s request.continuation request.scope request.element &&
    s.occurrences.all fun o => request.reserved != some o.id || o.element == request.element

theorem begin_of {program : Program} {s : State} {request : BeginRequest} (b : beginB program s request = true) :
    BeginPlaced program s request := by
  unfold beginB at b
  simp only [Bool.and_eq_true] at b
  refine ⟨placedAt_of b.1, fun o member named => ?_⟩
  have one := List.all_eq_true.mp b.2 o member
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at one
  exact one.resolve_left (fun ne => ne named)

/-- The nesting placed under some continuation: `.flow`, a handler's and an instance's cover every value `selfReason`
reads (`body?`). -/
def enteredB (program : Program) (holder : ScopeOccurrence) (id : ElementId) : Bool :=
  placedB program holder .flow id || placedB program holder (.multiInstance default) id

def nestsB (program : Program) (s : State) : Bool :=
  (s.scopes.all fun child => s.scopes.all fun holder => child.parent != some holder.id ||
    match child.element with
    | some id => (program.element? id).isSome && enteredB program holder id
    | none => false) &&
  (s.scopes.all fun holder => holder.id != State.root || holder.element.isNone) &&
  (s.occurrences.all fun o => placedAtB program s o.continuation o.scope o.element) &&
  ((allQueuedTokens s).all fun token => match token with
    | .flow flow scope _ => match program.target? flow with
      | some target => placedAtB program s .flow scope target
      | none => true
    | .begin request => beginB program s request
    | _ => true) &&
  ((allSignals s).all fun signal => match signal with
    | .begin request => beginB program s request
    | .occur element scope _ _ _ _ => placedAtB program s .flow scope element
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
      unfold enteredB at rest
      rcases Bool.or_eq_true_iff.mp rest.2 with flowed | inst
      · exact .intro named rest.1 (placed_of flowed)
      · exact .intro named rest.1 (placed_of inst)
    · cases rest
  · have one := List.all_eq_true.mp root holder held
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Option.isNone_iff_eq_none] at one
    exact one.resolve_left (fun ne => ne named)
  · exact placedAt_of (List.all_eq_true.mp occurrences o member)
  · have one := List.all_eq_true.mp tokens _ member
    simp only [found] at one
    exact placedAt_of one
  · rcases queued with signalled | token
    · exact begin_of (List.all_eq_true.mp signals _ signalled)
    · exact begin_of (List.all_eq_true.mp tokens _ token)
  · exact placedAt_of (List.all_eq_true.mp signals _ member)

/-- The occurrence clause decided: which standing occurrence is unplaced, the counterexample a `false` names. -/
def unplaced (program : Program) (s : State) : List Occurrence :=
  s.occurrences.filter fun o => !placedAtB program s o.continuation o.scope o.element

end K5bCFills.OpenBegun.Check

namespace K5bCFills.OpenBegun

open Kernel Kernel.Step Kernel.Laws.State Kernel.Laws.Step

theorem toOption_ok {ε α : Type} {x : Except ε α} {a : α} (h : x.toOption = some a) : x = .ok a := by
  cases x with
  | ok v => simp [Except.toOption] at h; rw [h]
  | error e => simp [Except.toOption] at h

def read (text : String) : Except String (Program × Input) := do
  let p ← Codec.programFromJson (← Codec.parseStrict text)
  let [(_, i, _)] ← Run.stimuliFromJson (← Codec.parseStrict
      "{\"stimuli\":[{\"kind\":\"start\",\"instanceId\":\"I\",\"commandId\":\"s0\",\"variables\":[{\"name\":\"items\",\"value\":{\"kind\":\"stringList\",\"value\":[\"a\",\"b\"]}}]}]}") | .error "input"
  pure (p, i)

def pair : Program × Input := (read (include_str "../k5b-notself/fixtures/mibw.program.json")).toOption.get (by native_decide)
def p : Program := pair.1
def input : Input := pair.2
def s : State := (Step.step Registry.hooks p none input).toOption.get (by native_decide)

theorem ran : Step.step Registry.hooks p none input = .ok s := toOption_ok (Option.some_get _).symm
theorem admitted : AdmissionRegistry.admit p = none := by native_decide

def x : ElementId := ⟨"X"⟩
def xb : ElementId := ⟨"XB"⟩

/-- An instance of `X`: begun, of `X`, continuing into the body (`body?`). -/
def inst : Occurrence :=
  (s.occurrences.find? fun o => o.element == x && o.begun && o.continuation.body?.isSome).get (by native_decide)

theorem inst_mem : inst ∈ s.occurrences := List.mem_of_find?_eq_some (Option.some_get _).symm

theorem inst_shape : inst.begun = true ∧ inst.element = x ∧ inst.continuation.body?.isSome = true ∧
    inst.role = .element := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> native_decide

theorem inst_stands : ScopeStands s inst.scope := by
  have found := List.mem_of_find?_eq_some (Option.some_get (by native_decide : (s.scopes.find? fun h => h.id == inst.scope).isSome)).symm
  exact ⟨_, found, by simpa using List.find?_some (Option.some_get (by native_decide : (s.scopes.find? fun h => h.id == inst.scope).isSome)).symm⟩

def ctx : Ctx := Laws.Step.inputCtx Registry.hooks p none input

def after : State := (Registry.hooks.openBegun ctx inst true none s).toOption.get (by native_decide)

theorem opened : Registry.hooks.openBegun ctx inst true none s = .ok after := toOption_ok (Option.some_get _).symm

theorem ctx_program : ctx.program = p := Laws.Step.inputCtx_program

#eval ((s.occurrences.filter (·.element == xb)).map fun o => (o.scope == inst.scope, o.begun),
  (after.occurrences.filter (·.element == xb)).map fun o => (o.scope == inst.scope, o.begun, o.continuation.body?.isNone),
  after.occurrences.length, s.occurrences.length)

/-- `Nests` holds before (and `WellFormed`, from the registered step's own proof): the field's premise `inv`. -/
theorem before_nested : NestedInv p s :=
  ⟨(Kernel.Proofs.Step.registered_startIs p input s ran).formed, Check.nests_of (by native_decide)⟩

/-- The call opens `XB`'s reservation in the instance's scope occurrence, a scope occurrence of `X`. -/
def xbOcc : Occurrence := (after.occurrences.find? fun o => o.element == xb && o.scope == inst.scope).get (by native_decide)
theorem xbOcc_mem : xbOcc ∈ after.occurrences := List.mem_of_find?_eq_some (Option.some_get _).symm
def holder : ScopeOccurrence := (after.scopes.find? fun h => h.id == xbOcc.scope).get (by native_decide)
theorem holder_mem : holder ∈ after.scopes := List.mem_of_find?_eq_some (Option.some_get _).symm

theorem shape : xbOcc.scope = inst.scope ∧ holder.element = some x ∧ xbOcc.continuation.body? = none := by
  refine ⟨?_, ?_, ?_⟩ <;> native_decide

/-- **The field is false for `NestedInv` as stated**: every premise it gives holds, and `Nests` fails after. -/
theorem field_false : NestedInv ctx.program s ∧ inst ∈ s.occurrences ∧ inst.begun = true ∧ ScopeStands s inst.scope ∧
    (∀ scope, (none : Option ScopeOccurrenceId) = some scope → ScopeStands s scope) ∧
    Registry.hooks.openBegun ctx inst true none s = .ok after ∧ ¬ Nests ctx.program after := by
  rw [ctx_program]
  refine And.intro before_nested (And.intro inst_mem (And.intro inst_shape.1 (And.intro inst_stands
    (And.intro (fun _ none_ => by cases none_) (And.intro opened fun nests => ?_)))))
  have placed := nests.2.occurrences xbOcc xbOcc_mem holder holder_mem (by native_decide)
  have b := Check.placed_complete placed
  have no : Check.placedB p holder xbOcc.continuation xbOcc.element = false := by native_decide
  rw [no] at b
  cases b

/-- Step never makes this call: an instance's entry passes `opensBoundaries`, false for the looping `X`. -/
theorem step_flag : Step.opensBoundaries (((p.element? x).bind (·.envelope?)).get (by native_decide)) = false := by
  native_decide

/-- Control: the same call with the flag Step passes keeps `Nests`. -/
theorem control_unset : ∃ kept, Registry.hooks.openBegun ctx inst false none s = .ok kept ∧ Nests p kept :=
  ⟨_, toOption_ok (Option.some_get (by native_decide : (Registry.hooks.openBegun ctx inst false none s).toOption.isSome)).symm,
    Check.nests_of (by native_decide)⟩

#print axioms field_false
#print axioms control_unset

/-! ## The fill's slice once a premise says the host is no instance

Whatever supplies it (a new `HookContract.openBegun` premise from Step, or a check in `openHost`), the fill needs that a
host whose boundaries open lies where it stands by no `self` reason: an instance continuation is excluded by the
premise, a compensation handler with boundaries by admission (`compensation.handlerBoundary`). Then each boundary's
reservation is placed (`boundary_placed`, CSelf's `boundary_placedC` restated against the kernel's reason C), and one
subscription keeps `Nests` (`openSubscription_nests`). -/

theorem boundary_lies {program : Program} {holder : ScopeOccurrence} {host b : ElementId} {hostEl : Element}
    {boundary : Boundary} {work work' : Continuation} (found : program.element? host = some hostEl)
    (one : ∀ el ∈ program.elements, el.header.id = host → el = hostEl)
    (unique : program.element? b = none) (bound : program.boundary? b = some (hostEl, boundary))
    (lies : LiesIn program holder work host) (unreasoned : selfReason program work host = false) :
    LiesIn program holder work' b := by
  have sameHeader : placeHeader? program b = placeHeader? program host := by
    rw [show placeHeader? program b = some hostEl.header by simp only [placeHeader?, unique, bound, Option.map_some],
      placeHeader?_of_element found]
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
    refine .root none_ (by rw [sameParent, ilParent_of_element found, parent]) fun header placed => ?_
    rw [sameHeader, placeHeader?_of_element found] at placed
    cases placed
    obtain ⟨inside, cond⟩ := List.mem_filter.mp member
    have uncalled : program.inCalledProcess el.header.id = false := by
      cases h : program.inCalledProcess el.header.id with
      | false => rfl
      | true => simp [h] at cond
    rw [Laws.IL.processOf_top (by simp [id ▸ found, parent])]
    simp only [Program.inCalledProcess, List.any_eq_false] at uncalled
    rw [List.find?_eq_none]
    intro process member'
    simpa using uncalled process member'
  | inside held parent => exact .inside held (sameParent ▸ parent)
  | self _ reasoned => rw [unreasoned] at reasoned; cases reasoned
  | called isCalled held found' activity works placed level process only same =>
    exact .called isCalled held found' activity works (sameHeader ▸ placed) level process only same

/-- **A boundary of a host with no `self` reason is placed where the host stands**, for any continuation. -/
theorem boundary_placed {program : Program} {s : State} (nests : Nests program s) {o : Occurrence}
    (member : o ∈ s.occurrences) {hostEl : Element} {boundary : Boundary} {b : ElementId} {work' : Continuation}
    (found : program.element? o.element = some hostEl)
    (one : ∀ el ∈ program.elements, el.header.id = o.element → el = hostEl)
    (unique : program.element? b = none) (bound : program.boundary? b = some (hostEl, boundary))
    (unreasoned : selfReason program o.continuation o.element = false) : PlacedAt program s work' o.scope b :=
  fun holder held key => by
  cases nests.2.occurrences o member holder held key with
  | lies lies => exact .lies (boundary_lies found one unique bound lies unreasoned)
  | below parent lies =>
    have up : ilParent program b = ilParent program o.element := by
      rw [ilParent_eq_placeHeader, ilParent_eq_placeHeader,
        show placeHeader? program b = some hostEl.header by simp only [placeHeader?, unique, bound, Option.map_some],
        placeHeader?_of_element found]
    cases lies with
    | root a c d => exact .below (up ▸ parent) (.root a c d)
    | top a c => exact .below (up ▸ parent) (.top a c)
    | inside a c => exact .below (up ▸ parent) (.inside a c)
    | self a _ => exact .lies (.inside a (up ▸ parent))
    | called a c d e f g h i j k => exact .below (up ▸ parent) (.called a c d e f g h i j k)

/-- The host's reason is false once it is no instance and no compensation handler. -/
theorem unreasoned_of {program : Program} {o : Occurrence} (uninstanced : o.continuation.body? = none)
    (unhandled : handles program o.element = false) : selfReason program o.continuation o.element = false := by
  simp [selfReason, uninstanced, unhandled]

/-- **One subscription** (`State.openSubscription`, a reservation at the site's counter, then its item) keeps `Nests`
where the element's `.flow` work may lie in the scope occurrence, which stands. -/
theorem openSubscription_nests {program : Program} {s : State} (formed : WellFormed program s) (nests : Nests program s)
    {element : ElementId} {scope : ScopeOccurrenceId} (kind : OpenKind) (site : ItemSite) (released : Option FlowSource)
    (stands : scope ∈ standingKeys s) (placed : PlacedAt program s .flow scope element) :
    Nests program (s.openSubscription kind element scope site released).1 := by
  have reserves := reserve_reserves s element scope site.role .flow released
  have reserved : Nests program (s.reserve element scope site.role .flow released).1 := by
    refine nests.put reserves.scopeMap reserves.tokens reserves.signals fun o inside => ?_
    rcases reserves.mem_occurrences inside with old | rfl
    · exact .inl old
    refine .inr ⟨by rw [reserves.placed, reserves.kind,
      show (s.reserve element scope site.role .flow released).2.continuation = .flow from rfl]; exact placed,
      fun request queued named => ?_⟩
    exact absurd named (unnamed_of_unissued formed (reserves.fresh formed.issuer (by rw [reserves.placed]; exact stands))
      request queued)
  rw [openSubscription_eq s kind element scope site released]
  refine reserved.same ?_ ?_ ?_ ?_ <;> rw [putItem_eq] <;> rfl

#print axioms boundary_placed
#print axioms openSubscription_nests

/-! ### Applied at the reachable state (C9): the body, the host Step opens `XB` on, places it -/

def body : Occurrence :=
  (s.occurrences.find? fun o => o.element == x && o.role == .multiInstanceBody).get (by native_decide)
theorem body_mem : body ∈ s.occurrences := List.mem_of_find?_eq_some (Option.some_get _).symm
theorem body_shape : body.element = x ∧ body.continuation.body? = none ∧ handles p x = false := by
  refine ⟨?_, ?_, ?_⟩ <;> native_decide

def hostEl : Element := (p.element? x).get (by native_decide)
def xbPair : Element × Boundary := (p.boundary? xb).get (by native_decide)

theorem hostEl_found : p.element? body.element = some hostEl := by
  rw [body_shape.1]; exact (Option.some_get _).symm

theorem one_x : ∀ el ∈ p.elements, el.header.id = body.element → el = hostEl := by
  have single : (p.elements.filter fun el => el.header.id == x).length = 1 := by native_decide
  obtain ⟨a, only⟩ := List.length_eq_one_iff.mp single
  have hostIn : hostEl ∈ p.elements.filter fun el => el.header.id == x := by
    refine List.mem_filter.mpr ⟨Laws.IL.element?_mem (body_shape.1 ▸ hostEl_found), ?_⟩
    native_decide
  intro el member named
  have elIn : el ∈ p.elements.filter fun el => el.header.id == x :=
    List.mem_filter.mpr ⟨member, by simp [named, body_shape.1]⟩
  rw [only] at elIn hostIn
  simp only [List.mem_singleton] at elIn hostIn
  rw [elIn, hostIn]

theorem xb_bound : p.boundary? xb = some (hostEl, xbPair.2) := by
  have found : p.boundary? xb = some xbPair := (Option.some_get _).symm
  have declared := Laws.IL.boundary?_declared found
  have hostId : xbPair.1.header.id = body.element := by rw [body_shape.1]; native_decide
  rw [found, ← one_x xbPair.1 declared.1 hostId]

/-- **`XB` placed at the body's scope occurrence** through `boundary_placed`, from the body's own continuation and
element, with no `notSelf` premise. -/
theorem xb_placed : PlacedAt p s .flow body.scope xb :=
  boundary_placed before_nested.2 body_mem hostEl_found one_x (by native_decide) xb_bound
    (unreasoned_of body_shape.2.1 (body_shape.1 ▸ body_shape.2.2))

#print axioms xb_placed

/-! ## Fill (a): `HookContract.outflow`'s field for `NestedInv` as stated

The field gives an occurrence whose scope occurrence stands, a leave other than `.raised`, and `LeavesFrom` under
`NestedInv`; not that the occurrence continues by `.flow`, the one continuation `Step.continueAfter` dispatches to
`outflow`. On the same state, the instance `inst` of the looping `X` leaving by `.outgoing` meets every premise (the held
state is `s` itself, which keeps `NestedInv`), and its token stands in `X`'s instance scope occurrence, where no work
of `X`'s successor may lie. -/

#eval ((p.element? x).map fun e => e.outgoing.length, (Registry.hooks.outflow ctx inst .outgoing s).toOption.isSome)

def leftOut : State := (Registry.hooks.outflow ctx inst .outgoing s).toOption.get (by native_decide)
theorem outflowed : Registry.hooks.outflow ctx inst .outgoing s = .ok leftOut := toOption_ok (Option.some_get _).symm

def outTok : FlowId × ScopeOccurrenceId × Option FlowSource :=
  ((allQueuedTokens leftOut).filterMap fun t => match t with
    | .flow f sc src => if sc == inst.scope then some (f, sc, src) else none
    | _ => none).head!
def outFlow : FlowId := outTok.1
def outSource : Option FlowSource := outTok.2.2
def outTarget : ElementId := (p.target? outFlow).get (by native_decide)
def outHolder : ScopeOccurrence := (leftOut.scopes.find? fun h => h.id == inst.scope).get (by native_decide)

theorem leaves : Laws.Flow.LeavesFrom (NestedInv p) p s inst .outgoing :=
  ⟨s, before_nested, fun _ _ found => found, fun _ inside => inside,
    .inl ⟨⟨inst, inst_mem, rfl, rfl, rfl⟩, fun _ same => by cases same⟩⟩

/-- **The field is false for `NestedInv` as stated**: every premise holds, and `Nests` fails after. -/
theorem outflow_field_false : NestedInv ctx.program s ∧ ScopeStands s inst.scope ∧ (Leave.outgoing ≠ .raised) ∧
    Laws.Flow.LeavesFrom (NestedInv ctx.program) ctx.program s inst .outgoing ∧
    Registry.hooks.outflow ctx inst .outgoing s = .ok leftOut ∧ ¬ Nests ctx.program leftOut := by
  rw [ctx_program]
  refine And.intro before_nested (And.intro inst_stands (And.intro (by simp) (And.intro leaves
    (And.intro outflowed fun nests => ?_))))
  have all : (allQueuedTokens leftOut).all (fun t => match t with
      | .flow f sc _ => (p.target? f).all fun tgt => Check.placedAtB p leftOut .flow sc tgt
      | _ => true) = true := by
    refine List.all_eq_true.mpr fun t member => ?_
    cases t with
    | flow f sc src =>
      dsimp only
      cases found : p.target? f with
      | none => rfl
      | some tgt =>
        have placed := nests.2.flows f sc src member tgt found
        simp only [Option.all_some, Check.placedAtB, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq]
        intro holder held
        by_cases same : holder.id = sc
        · exact .inr (Check.placed_complete (placed holder held same))
        · exact .inl same
    | begin _ => rfl
    | deferred _ _ => rfl
  have no : (allQueuedTokens leftOut).all (fun t => match t with
      | .flow f sc _ => (p.target? f).all fun tgt => Check.placedAtB p leftOut .flow sc tgt
      | _ => true) = false := by native_decide
  rw [no] at all
  cases all

#print axioms outflow_field_false

end K5bCFills.OpenBegun
