import Kernel.Run
import Kernel.Laws.AdmissionRegistry
import Kernel.Laws.Step.Nested
import Kernel.Proofs.Step

/-! # Spike (K5b notSelf): a boundary's host may be a Multi-Instance body

D2's proposed `notSelf` route gives `LiesIn.self` an IL reason (the element loops, or is a compensation handler) and
has Step supply, on `HookContract.openBegun`, `boundaries = true → multiInstance = none`. This file measures that route
on the admitted witness `mibw`: a parallel Multi-Instance Receive Task `X` over a two-item collection, carrying an
interrupting Timer boundary `XB`. The registered start step (`Step.step Registry.hooks p none input`) begins `X`'s body
(`role = .multiInstanceBody`), whose entry (`Step.bodyEntry`) opens the boundaries with the flag
`!envelope.boundaries.isEmpty`, not `opensBoundaries`, and reserves `XB` on the body (`ItemSite.boundary`). It proves:

* `admitted`, `ran`, `nests_s`: the witness is admitted, the step commits `s`, and `Nests` holds there;
* `host_body`, `xb_on_body`, `body_flag`: the host of `XB`'s reservation is the body, whose element loops, so the
  proposed Step premise is false at this reachable call;
* `notSelf_s`, `xb_placed`: `notSelf` holds at `s`, and F2's `boundary_placed` applied there places `XB`;
* `self_used`, `reason_x`: `X`'s instances lie in scope occurrences of `X` (`LiesIn.self`), and `X` has the IL reason,
  so the reason cannot tell the body from its instances;
* `moved_not_nests`, `reasoned_moved`, `notSelf_fails_moved`, `xb_unplaced_moved`: the countermodel, which reason C
  (ported 2026-12-22) dissolves: `Nests` now fails there (`moved_not_nests`), so it no longer separates. Move the
  body into one of `X`'s instance scope occurrences: `Nests` and the IL reason for every self placement still hold,
  `notSelf` fails, and `XB` could not be placed. `Nests` with the reasoned `self` does not give `notSelf` for a body;
* controls: a compensation handler with a boundary (`compensation.handlerBoundary`) and a looping handler
  (`compensation.handlerMultiInstance`) are refused, and the reason rejects a non-looping non-handler element. -/

namespace K5bNotSelf

open Kernel Kernel.Step Kernel.Laws.State

def read (text : String) : Except String (Program × Input) := do
  let p ← Codec.programFromJson (← Codec.parseStrict text)
  let [(_, i, _)] ← Run.stimuliFromJson (← Codec.parseStrict
      "{\"stimuli\":[{\"kind\":\"start\",\"instanceId\":\"I\",\"commandId\":\"s0\",\"variables\":[{\"name\":\"items\",\"value\":{\"kind\":\"stringList\",\"value\":[\"a\",\"b\"]}}]}]}") | .error "input"
  pure (p, i)

def pair : Program × Input := (read (include_str "fixtures/mibw.program.json")).toOption.get (by native_decide)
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

def x : ElementId := ⟨"X"⟩
def xb : ElementId := ⟨"XB"⟩

/-- `X`'s body occurrence, the one occurrence of `X` with the body role. -/
def host : Occurrence :=
  (s.occurrences.find? fun o => o.element == x && o.role == .multiInstanceBody).get (by native_decide)

theorem host_mem : host ∈ s.occurrences := by
  unfold host
  exact List.mem_of_find?_eq_some (Option.some_get _).symm

/-- **The host is the body**: begun, of `X`, with the body role. -/
theorem host_body : host.role = .multiInstanceBody ∧ host.element = x ∧ host.begun = true := by
  refine ⟨?_, ?_, ?_⟩ <;> native_decide

/-- `XB`'s reservation stands on the body: its open item's site is `ItemSite.boundary host.id`, which only
`Feature.Subscriptions.openHost` writes, inside `Hooks.openBegun`. -/
theorem xb_on_body : ((itemList s.openItems).any fun item => item.element == xb &&
    match item.site with | .boundary h => h == host.id | _ => false) = true := by native_decide

def envX : Envelope := ((p.element? x).bind (·.envelope?)).get (by native_decide)

theorem envX_found : (p.element? x).bind (·.envelope?) = some envX := (Option.some_get _).symm

/-- **The proposed Step premise is false at this call**: the body's entry opens `X`'s boundaries
(`Step.bodyEntry`: `boundaries := !envelope.boundaries.isEmpty`), and `X` loops; `opensBoundaries`, the flag of an
Activity's and a Scope's entry, is false here, so the premise's form for those entries says nothing of the body. -/
theorem body_flag : (!envX.boundaries.isEmpty) = true ∧ envX.multiInstance.isSome = true ∧
    Step.opensBoundaries envX = false := by
  refine ⟨?_, ?_, ?_⟩ <;> native_decide

theorem proposed_premise_false : ¬ ((!envX.boundaries.isEmpty) = true → envX.multiInstance = none) := fun premise => by
  have none_ := premise body_flag.1
  have some_ := body_flag.2.1
  rw [none_] at some_
  cases some_

end K5bNotSelf

namespace K5bNotSelf.NestsCheck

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

theorem not_lies {program : Program} {holder : ScopeOccurrence} {work : Continuation} {id : ElementId}
    (b : liesB program holder work id = false) : ¬ LiesIn program holder work id := fun lies => by
  rw [lies_complete lies] at b; cases b

end K5bNotSelf.NestsCheck

namespace K5bNotSelf

open Kernel Kernel.Step Kernel.Laws.State

/-! ## `Nests`, `notSelf` and the boundary's placement at the witness -/

theorem nests_s : Nests p s := NestsCheck.nests_of (by native_decide)

theorem formed_s : WellFormed p s := (Kernel.Proofs.Step.registered_startIs p input s ran).formed

theorem nestedInv_s : Laws.Step.NestedInv p s := ⟨formed_s, nests_s⟩

/-- **`notSelf` holds at the reachable state**: no scope occurrence keyed by the body's is one of `X`'s. -/
theorem notSelf_s : ∀ holder ∈ s.scopes, holder.id = host.scope → holder.element ≠ some host.element := by
  have b : (s.scopes.all fun holder => holder.id != host.scope || holder.element != some host.element) = true := by
    native_decide
  intro holder member key same
  have h := List.all_eq_true.mp b holder member
  simp [key, same] at h

/-- F2's supply lemma, verbatim (`spikes/k5b-f2/F2Nested.lean`, `boundary_lies`). -/
theorem boundary_lies {program : Program} {holder : ScopeOccurrence} {host b : ElementId} {hostEl : Element}
    {boundary : Boundary} {work work' : Continuation} (found : program.element? host = some hostEl)
    (named : hostEl.header.id = host) (one : ∀ el ∈ program.elements, el.header.id = host → el = hostEl)
    (unique : program.element? b = none) (bound : program.boundary? b = some (hostEl, boundary))
    (lies : LiesIn program holder work host) (notSelf : holder.element ≠ some host) : LiesIn program holder work' b := by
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
  | self held _ => exact absurd held notSelf
  | called isCalled held found' activity works placed level process only same =>
    exact .called isCalled held found' activity works (sameHeader ▸ placed) level process only same

/-- F2's `boundary_placed`, verbatim. -/
theorem boundary_placed {program : Program} {s : State} (nests : Nests program s) {o : Occurrence}
    (member : o ∈ s.occurrences) {hostEl : Element} {boundary : Boundary} {b : ElementId} {work' : Continuation}
    (found : program.element? o.element = some hostEl) (named : hostEl.header.id = o.element)
    (one : ∀ el ∈ program.elements, el.header.id = o.element → el = hostEl)
    (unique : program.element? b = none) (bound : program.boundary? b = some (hostEl, boundary))
    (notSelf : ∀ holder ∈ s.scopes, holder.id = o.scope → holder.element ≠ some o.element) :
    PlacedAt program s work' o.scope b := fun holder held key => by
  cases nests.2.occurrences o member holder held key with
  | lies lies => exact .lies (boundary_lies found named one unique bound lies (notSelf holder held key))
  | below parent lies =>
    have up : ilParent program b = ilParent program o.element := by
      rw [ilParent_eq_placeHeader, ilParent_eq_placeHeader,
        show placeHeader? program b = some hostEl.header by simp only [placeHeader?, unique, bound, Option.map_some],
        placeHeader?_of_element found]
    -- Reason C: a sub-level placement reads the continuation only in `self`, where the boundary lies inside.
    cases lies with
    | root a c d => exact .below (up ▸ parent) (.root a c d)
    | top a c => exact .below (up ▸ parent) (.top a c)
    | inside a c => exact .below (up ▸ parent) (.inside a c)
    | self a _ => exact .lies (.inside a (up ▸ parent))
    | called a c d e f g h i j k => exact .below (up ▸ parent) (.called a c d e f g h i j k)

def hostEl : Element := (p.element? x).get (by native_decide)
def xbPair : Element × Boundary := (p.boundary? xb).get (by native_decide)

theorem hostEl_found : p.element? host.element = some hostEl := by
  rw [host_body.2.1]; exact (Option.some_get _).symm

theorem one_x : ∀ el ∈ p.elements, el.header.id = host.element → el = hostEl := by
  have single : (p.elements.filter fun el => el.header.id == x).length = 1 := by native_decide
  obtain ⟨a, only⟩ := List.length_eq_one_iff.mp single
  have hostIn : hostEl ∈ p.elements.filter fun el => el.header.id == x := by
    refine List.mem_filter.mpr ⟨Laws.IL.element?_mem (host_body.2.1 ▸ hostEl_found), ?_⟩
    native_decide
  intro el member named
  have elIn : el ∈ p.elements.filter fun el => el.header.id == x :=
    List.mem_filter.mpr ⟨member, by simp [named, host_body.2.1]⟩
  rw [only] at elIn hostIn
  simp only [List.mem_singleton] at elIn hostIn
  rw [elIn, hostIn]

/-- `XB` is declared on `X`: the host `Program.boundary?` finds is `X`'s element. -/
theorem xb_bound : p.boundary? xb = some (hostEl, xbPair.2) := by
  have found : p.boundary? xb = some xbPair := (Option.some_get _).symm
  have declared := Laws.IL.boundary?_declared found
  have hostId : xbPair.1.header.id = host.element := by rw [host_body.2.1]; native_decide
  rw [found, ← one_x xbPair.1 declared.1 hostId]

/-- **`notSelf` applied at the reachable state**: F2's supply places `XB` where its host, the body, stands. -/
theorem xb_placed : PlacedAt p s .flow host.scope xb :=
  boundary_placed nests_s host_mem hostEl_found (by rw [host_body.2.1]; native_decide) one_x (by native_decide)
    xb_bound notSelf_s

/-! ## The IL reason cannot separate the body from its instances -/

/-- D2's IL reason for `LiesIn.self`: the element loops, or runs as a compensation handler (an Activity or Scope marked
for compensation, or a Compensation Event Sub-Process, `AdmissionRegistry.compensationHandler`). -/
def selfReasonB (program : Program) (id : ElementId) : Bool :=
  (program.element? id).any fun el =>
    (el.envelope?.any (·.multiInstance.isSome)) || AdmissionRegistry.compensationHandler el

theorem reason_x : selfReasonB p x = true := by native_decide

/-- At `s` the instances of `X` lie in scope occurrences of `X` (`LiesIn.self`), with the element role. -/
theorem self_used : (s.occurrences.any fun o => o.element == x && o.role == .element &&
    s.scopes.any fun h => h.id == o.scope && h.element == some x) = true := by native_decide

/-- Every self placement of an occurrence in `t` carries the IL reason: `Nests` with the reasoned `self` holds where
`Nests` and this hold, for the occurrences clause (the only one a committed state's empty queues leave). -/
def reasonedB (program : Program) (t : State) : Bool :=
  t.occurrences.all fun o => t.scopes.all fun h => h.id != o.scope || h.element != some o.element || selfReasonB program o.element

theorem reasoned_s : reasonedB p s = true := by native_decide

/-! ## The separating countermodel: the body moved into an instance scope occurrence of `X` -/

def instanceScope : ScopeOccurrenceId :=
  ((s.scopes.find? fun h => h.element == some x && h.occurrence.isNone).get (by native_decide)).id

/-- `s` with the body in an instance scope occurrence of `X` and `XB`'s reservation withdrawn: the shape the opening
would see were a body begun in a scope occurrence of its own element. Unreachable; it separates what `Nests` says
from what `notSelf` needs. -/
def moved : State :=
  { s with
    occurrenceMap := (s.occurrenceMap.erase host.id).insert host.id { host with scope := instanceScope } |>.filter
      fun _ o => o.element != xb }

theorem moved_host : (moved.occurrences.any fun o => o.id == host.id && o.scope == instanceScope &&
    o.element == x && o.role == .multiInstanceBody) = true := by native_decide

theorem moved_queues : allQueuedTokens moved = [] ∧ allSignals moved = [] := by
  constructor <;> native_decide

/-- **Under reason C `Nests` fails at the countermodel** (it held under the old `self`): the moved body continues by no
instance continuation and `X` is no compensation handler, so `selfReason` is false and nothing places the body in a
scope occurrence of `X`. Reason C's `Nests` gives `notSelf` for a body, which this file's old reading had refuted. -/
theorem moved_not_nests : ¬ Nests p moved := fun nests => by
  have b : (moved.occurrences.any fun o => moved.scopes.any fun h => h.id == o.scope &&
      !NestsCheck.placedB p h o.continuation o.element) = true := by native_decide
  obtain ⟨o, member, cond⟩ := List.any_eq_true.mp b
  obtain ⟨h, held, cond⟩ := List.any_eq_true.mp cond
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at cond
  rw [NestsCheck.placed_complete (nests.2.occurrences o member h held cond.1)] at cond
  cases cond.2

/-- **The IL reason holds for every self placement there.** -/
theorem reasoned_moved : reasonedB p moved = true := by native_decide

/-- **`notSelf` fails there for the body.** -/
theorem notSelf_fails_moved : ∃ holder ∈ moved.scopes, holder.id = instanceScope ∧ holder.element = some x := by
  have b : (moved.scopes.any fun h => h.id == instanceScope && h.element == some x) = true := by native_decide
  obtain ⟨h, member, cond⟩ := List.any_eq_true.mp b
  simp only [Bool.and_eq_true, beq_iff_eq] at cond
  exact ⟨h, member, cond⟩

/-- **And `XB` could not be placed there**: no `PlacedIn` of `XB` in the instance scope occurrence, so opening it on the
moved body would break `Nests`. -/
theorem xb_unplaced_moved : ∃ holder ∈ moved.scopes, holder.id = instanceScope ∧ ¬ PlacedIn p holder .flow xb := by
  have b : (moved.scopes.any fun h => h.id == instanceScope && !NestsCheck.placedB p h .flow xb) = true := by native_decide
  obtain ⟨h, member, cond⟩ := List.any_eq_true.mp b
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at cond
  refine ⟨h, member, cond.1, fun placed => ?_⟩
  rw [NestsCheck.placed_complete placed] at cond
  cases cond.2

/-! ## Controls -/

def pHb : Program := ((read (include_str "fixtures/hb.program.json")).toOption.get (by native_decide)).1
def pMihb : Program := ((read (include_str "fixtures/mihb.program.json")).toOption.get (by native_decide)).1

/-- A compensation handler carrying a boundary is refused. -/
theorem hb_refused : AdmissionRegistry.admit pHb = some "compensation.handlerBoundary" := by native_decide
/-- A looping compensation handler carrying a boundary is refused, as a looping handler. -/
theorem mihb_refused : AdmissionRegistry.admit pMihb = some "compensation.handlerMultiInstance" := by native_decide

/-- In the refused `hb`, the handler `H` has the reason and a boundary: admission is what keeps the two apart. -/
theorem hb_reason_and_boundary : selfReasonB pHb ⟨"H"⟩ = true ∧
    ((pHb.element? ⟨"H"⟩).bind (·.envelope?)).any (!·.boundaries.isEmpty) = true := by
  constructor <;> native_decide

/-- The reason rejects a non-looping, non-handler element: the subject `A` and the start `S`. -/
theorem reason_rejects : selfReasonB pHb ⟨"A"⟩ = false ∧ selfReasonB p ⟨"S"⟩ = false := by
  constructor <;> native_decide

/-! ## The acyclicity fact: admission's, already a law

Admission refuses a parent cycle (`Admission.Scopes.membership`'s `rooted`, refusal `il.reference`), and
`Laws.AdmissionRegistry.chainEnds_of_admit` states it of every admitted program. Parent irreflexivity, the one consequence
the `inside` case of a strong `notSelf` needs, follows in a few lines. -/

theorem chain_no_self {program : Program} {id : ElementId} {el : Element} (found : program.element? id = some el)
    (parent : el.header.parent = some id) : ∀ fuel, ¬ Laws.Flow.ChainEnds program fuel (some id)
  | 0, ends => by cases ends
  | n + 1, ends => by
    cases ends with
    | up found' rest =>
      rw [found] at found'
      cases found'
      rw [parent] at rest
      exact chain_no_self found parent n rest

/-- **No admitted element is its own IL parent.** -/
theorem ilParent_irrefl_of_admit {program : Program} (admitted : AdmissionRegistry.admit program = none) {id : ElementId}
    {el : Element} (found : program.element? id = some el) : ilParent program id ≠ some id := fun parent => by
  rw [ilParent_of_element found] at parent
  have ends := Laws.AdmissionRegistry.chainEnds_of_admit admitted el (Laws.IL.element?_mem found)
  rw [parent] at ends
  exact chain_no_self found parent _ ends

theorem ilParent_x : ilParent p x ≠ some x := ilParent_irrefl_of_admit admitted (el := hostEl) (Option.some_get _).symm

/-! ## Admission is load-bearing for a handler's body: the refused looping handler run by the real step

`mihb` (refused, `compensation.handlerMultiInstance`) loops the compensation handler `H` and gives it the Timer boundary
`HB`. Started, then its subject `A` completed, the compensation throw begins `H`: its body is begun in `H`'s context
scope occurrence, a scope occurrence of its own element, and `HB` is reserved on that body there. -/

def readTwo (text : String) : Except String (Program × Input × Input) := do
  let p ← Codec.programFromJson (← Codec.parseStrict text)
  let [(_, i, _), (_, j, _)] ← Run.stimuliFromJson (← Codec.parseStrict
      "{\"stimuli\":[{\"kind\":\"start\",\"instanceId\":\"I\",\"commandId\":\"s0\",\"variables\":[{\"name\":\"items\",\"value\":{\"kind\":\"stringList\",\"value\":[\"a\",\"b\"]}}]},{\"kind\":\"command\",\"commandId\":\"c1\",\"occurrence\":{\"processInstanceId\":\"I\",\"elementId\":\"A\",\"activation\":1},\"action\":{\"kind\":\"completeUserTask\",\"values\":[]}}]}") | .error "input"
  pure (p, i, j)

def mTriple : Program × Input × Input := (readTwo (include_str "fixtures/mihb.program.json")).toOption.get (by native_decide)
def m1 : State := (Step.step Registry.hooks mTriple.1 none mTriple.2.1).toOption.get (by native_decide)
def m2 : State := (Step.step Registry.hooks mTriple.1 (some m1) mTriple.2.2).toOption.get (by native_decide)

def hH : ElementId := ⟨"H"⟩
def hHB : ElementId := ⟨"HB"⟩

def hBody : Occurrence := (m2.occurrences.find? fun o => o.element == hH && o.role == .multiInstanceBody).get (by native_decide)

/-- **The handler's body lies in a scope occurrence of its own element, and `HB` is reserved on it**: `notSelf` is
false at this state, which the real step reaches from a program admission refuses. -/
theorem hBody_self : (m2.scopes.any fun h => h.id == hBody.scope && h.element == some hBody.element) = true ∧
    ((itemList m2.openItems).any fun item => item.element == hHB &&
      match item.site with | .boundary h => h == hBody.id | _ => false) = true ∧
    hBody.element = hH ∧ hBody.role = .multiInstanceBody := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> native_decide

def hbOcc : Occurrence := (m2.occurrences.find? fun o => o.element == hHB).get (by native_decide)

/-- **There `Nests` fails**: `HB`'s reservation stands where no `PlacedIn` places it. -/
theorem mihb_not_nests : ¬ Nests mTriple.1 m2 := fun nests => by
  have member : hbOcc ∈ m2.occurrences := List.mem_of_find?_eq_some (Option.some_get _).symm
  have b : (m2.scopes.any fun h => h.id == hbOcc.scope && !NestsCheck.placedB mTriple.1 h hbOcc.continuation hbOcc.element) = true := by
    native_decide
  obtain ⟨h, held, cond⟩ := List.any_eq_true.mp b
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at cond
  rw [NestsCheck.placed_complete (nests.2.occurrences hbOcc member h held cond.1)] at cond
  cases cond.2

end K5bNotSelf

#print axioms K5bNotSelf.nests_s
#print axioms K5bNotSelf.xb_placed
#print axioms K5bNotSelf.proposed_premise_false
#print axioms K5bNotSelf.moved_not_nests
#print axioms K5bNotSelf.notSelf_fails_moved
#print axioms K5bNotSelf.xb_unplaced_moved
#print axioms K5bNotSelf.boundary_placed
#print axioms K5bNotSelf.hb_refused
#print axioms K5bNotSelf.mihb_refused
#print axioms K5bNotSelf.hBody_self
#print axioms K5bNotSelf.mihb_not_nests
#print axioms K5bNotSelf.ilParent_irrefl_of_admit
