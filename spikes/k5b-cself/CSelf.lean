import Kernel.Run
import Kernel.Laws.AdmissionRegistry
import Kernel.Laws.Step.Nested
import Kernel.Proofs.Step

/-! # Spike (K5b cself): a continuation-reasoned `LiesIn.self`

The design under calibration: `LiesIn.self` is admissible only for work whose continuation is not `.flow` (a
Multi-Instance instance's, `.multiInstance`, or a compensation handler's, `.compensation`), and every placement clause
of `Nests` reads the continuation of the work it places (an occurrence's own, a begin request's, `.flow` for a flow
token and a queued occurrence). The new types are stated here spike-locally, parameterised by the `self` reason `r`, so
that one checker decides both the brief's reason (`reasonA`: the continuation is not `.flow`) and the repair this file
finds necessary (`reasonB`: that, or the element is a compensation handler, an IL fact):

* `LiesInC r`, `PlacedInC r`, `PlacedAtC r`, `BeginPlacedC r`, `EnteredUnderC r`, `NestedKeyC r`, `ScopePlacedC r`,
  `NestsC r`; every one maps to the kernel's (`NestsC.old`), so `NestsC r` only strengthens `Nests`;
* **stop trigger 2**: `reasonA_false_r07`. On the admitted R-07 witness (`packages/kernel/test/compensation-handler-job.test.ts`:
  a Compensation Event Sub-Process `K` marked `asyncBefore`), started and then `complete T` through the real registered
  `Step.step`, the handler's job reservation (`State.openHandlerJob`, continuation `.flow`, element `K`) stands in
  the handler context, a scope occurrence of `K`: only `self` places it, so `NestsC reasonA` is false at a reachable
  admitted state, while the kernel's `Nests` holds there;
* `reasonB` holds there and at the Multi-Instance witness `mibw`, and derives the boundary's placement on the body from
  the body's own reason (`xb_placedB`), with no `notSelf` premise;
* controls: the `moved` countermodel, a flow token into `X` queued in an instance scope occurrence of `X`, and the
  refused `mihb` run each violate `NestsC reasonB`. -/

namespace K5bCSelf

open Kernel Kernel.Step Kernel.Laws.State

/-! ## The new types -/

/-- Where work of `id` continuing by `work` may lie in `holder`: `LiesIn`'s cases, with `self` only where the reason
`r work id` holds. -/
inductive LiesInC (r : Continuation → ElementId → Bool) (program : Program) (holder : ScopeOccurrence) (work : Continuation)
    (id : ElementId) : Prop where
  | root : holder.element = none → ilParent program id = none →
      (∀ header, placeHeader? program id = some header → program.processOf header = none) → LiesInC r program holder work id
  | top : holder.element = none → (∃ element ∈ program.children none, element.header.id = id) → LiesInC r program holder work id
  | inside {x : ElementId} : holder.element = some x → ilParent program id = some x → LiesInC r program holder work id
  | self : holder.element = some id → r work id = true → LiesInC r program holder work id
  | called {call : ElementId} {callElement : Element} {header host : Header} {payload : ActivityPayload}
      {work' : CallWork} {process bound : CalledProcess} : holder.calledInstance.isSome = true →
      holder.element = some call → program.element? call = some callElement →
      callElement.activity? = some (header, payload) → payload.work.call? = some work' →
      placeHeader? program id = some host → host.parent = none → program.processOf host = some process →
      program.calledProcessFor program.options.calledElementResolution (program.caller callElement.header) work' =
        [bound] →
      bound.definition = process.definition → LiesInC r program holder work id

inductive PlacedInC (r : Continuation → ElementId → Bool) (program : Program) (holder : ScopeOccurrence) (work : Continuation)
    (id : ElementId) : Prop where
  | lies : LiesInC r program holder work id → PlacedInC r program holder work id
  | below {sub : ElementId} : ilParent program id = some sub → LiesInC r program holder work sub → PlacedInC r program holder work id

def PlacedAtC (r : Continuation → ElementId → Bool) (program : Program) (s : State) (work : Continuation)
    (scope : ScopeOccurrenceId) (id : ElementId) : Prop :=
  ∀ holder ∈ s.scopes, holder.id = scope → PlacedInC r program holder work id

def BeginPlacedC (r : Continuation → ElementId → Bool) (program : Program) (s : State) (request : BeginRequest) : Prop :=
  PlacedAtC r program s request.continuation request.scope request.element ∧
    ∀ reserved ∈ s.occurrences, request.reserved = some reserved.id → reserved.element = request.element

/-- A scope occurrence's nesting is placed for some continuation: an instance scope occurrence has no owner, and a
handler's own scope occurrence lies in its context by the handler's `self`, so the nesting stays as loose as today's. -/
inductive EnteredUnderC (r : Continuation → ElementId → Bool) (program : Program) (holder child : ScopeOccurrence) : Prop where
  | intro {id : ElementId} {work : Continuation} : child.element = some id → (program.element? id).isSome = true →
      PlacedInC r program holder work id → EnteredUnderC r program holder child

def NestedKeyC (r : Continuation → ElementId → Bool) (program : Program) (s : State) : Prop :=
  ∀ child ∈ s.scopes, ∀ holder ∈ s.scopes, child.parent = some holder.id → EnteredUnderC r program holder child

structure ScopePlacedC (r : Continuation → ElementId → Bool) (program : Program) (s : State) : Prop where
  root : ∀ holder ∈ s.scopes, holder.id = State.root → holder.element = none
  occurrences : ∀ occurrence ∈ s.occurrences,
    PlacedAtC r program s occurrence.continuation occurrence.scope occurrence.element
  flows : ∀ flow scope source, Token.flow flow scope source ∈ allQueuedTokens s → ∀ target, program.target? flow = some target →
    PlacedAtC r program s .flow scope target
  queued : ∀ request, Queued s request → BeginPlacedC r program s request
  occurs : ∀ element scope leave writes rule offers, Signal.occur element scope leave writes rule offers ∈ allSignals s →
    PlacedAtC r program s .flow scope element

def NestsC (r : Continuation → ElementId → Bool) (program : Program) (s : State) : Prop :=
  NestedKeyC r program s ∧ ScopePlacedC r program s

/-- The brief's reason: the work's continuation is not `.flow`, read through `Continuation.body?`/`home?` (guard 1). -/
def reasonA : Continuation → ElementId → Bool := fun work _ => work.body?.isSome || work.home?.isSome

/-- The element `id` runs as a compensation handler (an IL fact: `AdmissionRegistry.compensationHandler`). -/
def handlerB (program : Program) (id : ElementId) : Bool := (program.element? id).any AdmissionRegistry.compensationHandler

/-- The repaired reason: `reasonA`, or the element is a compensation handler. -/
def reasonB (program : Program) : Continuation → ElementId → Bool := fun work id => reasonA work id || handlerB program id

/-! ## Every reasoned form strengthens the kernel's -/

theorem LiesInC.old {r} {program : Program} {holder : ScopeOccurrence} {work : Continuation} {id : ElementId}
    (lies : LiesInC r program holder work id) : LiesIn program holder id := by
  cases lies with
  | root a b c => exact .root a b c
  | top a b => exact .top a b
  | inside a b => exact .inside a b
  | self a _ => exact .self a
  | called a b c d e f g h i j => exact .called a b c d e f g h i j

theorem PlacedInC.old {r} {program : Program} {holder : ScopeOccurrence} {work : Continuation} {id : ElementId}
    (placed : PlacedInC r program holder work id) : PlacedIn program holder id := by
  cases placed with
  | lies lies => exact .lies lies.old
  | below up lies => exact .below up lies.old

theorem NestsC.old {r} {program : Program} {s : State} (nests : NestsC r program s) : Nests program s := by
  obtain ⟨key, placed⟩ := nests
  refine ⟨fun child inside holder held linked => ?_, ⟨placed.root, fun o member holder held named => ?_,
    fun flow scope source member target found holder held named => ?_, fun request queued => ?_,
    fun element scope leave writes rule offers member holder held named => ?_⟩⟩
  · obtain ⟨named, known, at_⟩ := key child inside holder held linked
    exact .intro named known at_.old
  · exact (placed.occurrences o member holder held named).old
  · exact (placed.flows flow scope source member target found holder held named).old
  · obtain ⟨at_, reserved⟩ := placed.queued request queued
    exact ⟨fun holder held named => (at_ holder held named).old, reserved⟩
  · exact (placed.occurs element scope leave writes rule offers member holder held named).old

/-! ## The boundary's placement from the host's own reason (no `notSelf` premise) -/

/-- F2's `boundary_lies` restated: a boundary lies where its host lies, unless the host lies there by `self`; that case
is closed by the host's reason being false, a fact of the host's own continuation and element, not of the scope tree. -/
theorem boundary_liesC {r} {program : Program} {holder : ScopeOccurrence} {host b : ElementId} {hostEl : Element}
    {boundary : Boundary} {work work' : Continuation} (found : program.element? host = some hostEl)
    (one : ∀ el ∈ program.elements, el.header.id = host → el = hostEl)
    (unique : program.element? b = none) (bound : program.boundary? b = some (hostEl, boundary))
    (lies : LiesInC r program holder work host) (unreasoned : r work host = false) : LiesInC r program holder work' b := by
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

/-- **The boundary of a host whose reason is false is placed where the host stands**, for any continuation of the
boundary's own work, read off `NestsC` alone. -/
theorem boundary_placedC {r} {program : Program} {s : State} (nests : NestsC r program s) {o : Occurrence}
    (member : o ∈ s.occurrences) {hostEl : Element} {boundary : Boundary} {b : ElementId} {work' : Continuation}
    (found : program.element? o.element = some hostEl)
    (one : ∀ el ∈ program.elements, el.header.id = o.element → el = hostEl)
    (unique : program.element? b = none) (bound : program.boundary? b = some (hostEl, boundary))
    (unreasoned : r o.continuation o.element = false) : PlacedAtC r program s work' o.scope b := fun holder held key => by
  cases nests.2.occurrences o member holder held key with
  | lies lies => exact .lies (boundary_liesC found one unique bound lies unreasoned)
  | below parent lies =>
    have up : ilParent program b = ilParent program o.element := by
      rw [ilParent_eq_placeHeader, ilParent_eq_placeHeader,
        show placeHeader? program b = some hostEl.header by simp only [placeHeader?, unique, bound, Option.map_some],
        placeHeader?_of_element found]
    cases lies with
    | root a c d => exact .below (up ▸ parent) (.root a c d)
    | top a c => exact .below (up ▸ parent) (.top a c)
    | inside a c => exact .below (up ▸ parent) (.inside a c)
    -- The holder is of the host's IL parent `sub` itself: the boundary lies inside it, whatever its continuation.
    | self a _ => exact .lies (.inside a (up ▸ parent))
    | called a c d e f g h i j k => exact .below (up ▸ parent) (.called a c d e f g h i j k)

end K5bCSelf

/-! ## A checker for the new types, sound and complete for `LiesInC` -/

namespace K5bCSelf.Check

open Kernel Kernel.Laws.State K5bCSelf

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

theorem called_of {r} {program : Program} {holder : ScopeOccurrence} {work : Continuation} {id : ElementId}
    (b : calledB program holder id = true) : LiesInC r program holder work id := by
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

def liesB (r : Continuation → ElementId → Bool) (program : Program) (holder : ScopeOccurrence) (work : Continuation)
    (id : ElementId) : Bool :=
  (holder.element.isNone && (ilParent program id).isNone && rootProcB program id) ||
  (holder.element.isNone && (program.children none).any (·.header.id == id)) ||
  (match holder.element with | some x => ilParent program id == some x | none => false) ||
  (holder.element == some id && r work id) ||
  calledB program holder id

theorem lies_of {r} {program : Program} {holder : ScopeOccurrence} {work : Continuation} {id : ElementId}
    (b : liesB r program holder work id = true) : LiesInC r program holder work id := by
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

theorem lies_complete {r} {program : Program} {holder : ScopeOccurrence} {work : Continuation} {id : ElementId}
    (lies : LiesInC r program holder work id) : liesB r program holder work id = true := by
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

def placedB (r : Continuation → ElementId → Bool) (program : Program) (holder : ScopeOccurrence) (work : Continuation)
    (id : ElementId) : Bool :=
  liesB r program holder work id || match ilParent program id with
    | some sub => liesB r program holder work sub
    | none => false

theorem placed_of {r} {program : Program} {holder : ScopeOccurrence} {work : Continuation} {id : ElementId}
    (b : placedB r program holder work id = true) : PlacedInC r program holder work id := by
  unfold placedB at b
  rcases Bool.or_eq_true_iff.mp b with lies | below
  · exact .lies (lies_of lies)
  · split at below
    · rename_i sub up; exact .below up (lies_of below)
    · cases below

theorem placed_complete {r} {program : Program} {holder : ScopeOccurrence} {work : Continuation} {id : ElementId}
    (placed : PlacedInC r program holder work id) : placedB r program holder work id = true := by
  unfold placedB
  cases placed with
  | lies lies => simp [lies_complete lies]
  | below up lies => simp [up, lies_complete lies]

def placedAtB (r : Continuation → ElementId → Bool) (program : Program) (s : State) (work : Continuation)
    (scope : ScopeOccurrenceId) (id : ElementId) : Bool :=
  s.scopes.all fun holder => holder.id != scope || placedB r program holder work id

theorem placedAt_of {r} {program : Program} {s : State} {work : Continuation} {scope : ScopeOccurrenceId} {id : ElementId}
    (b : placedAtB r program s work scope id = true) : PlacedAtC r program s work scope id := fun holder held named => by
  have one := List.all_eq_true.mp b holder held
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at one
  exact placed_of (one.resolve_left (fun ne => ne named))

def beginB (r : Continuation → ElementId → Bool) (program : Program) (s : State) (request : BeginRequest) : Bool :=
  placedAtB r program s request.continuation request.scope request.element &&
    s.occurrences.all fun o => request.reserved != some o.id || o.element == request.element

theorem begin_of {r} {program : Program} {s : State} {request : BeginRequest} (b : beginB r program s request = true) :
    BeginPlacedC r program s request := by
  unfold beginB at b
  simp only [Bool.and_eq_true] at b
  refine ⟨placedAt_of b.1, fun o member named => ?_⟩
  have one := List.all_eq_true.mp b.2 o member
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at one
  exact one.resolve_left (fun ne => ne named)

/-- The nesting placed under some continuation: the checker tries `.flow`, a handler's (`.compensation`) and an
instance's (`.multiInstance`); the reasons read a continuation only through `body?` and `home?`. -/
def enteredB (r : Continuation → ElementId → Bool) (program : Program) (holder : ScopeOccurrence) (id : ElementId) : Bool :=
  placedB r program holder .flow id || placedB r program holder (.compensation State.root) id ||
    placedB r program holder (.multiInstance default) id

def nestsB (r : Continuation → ElementId → Bool) (program : Program) (s : State) : Bool :=
  (s.scopes.all fun child => s.scopes.all fun holder => child.parent != some holder.id ||
    match child.element with
    | some id => (program.element? id).isSome && enteredB r program holder id
    | none => false) &&
  (s.scopes.all fun holder => holder.id != State.root || holder.element.isNone) &&
  (s.occurrences.all fun o => placedAtB r program s o.continuation o.scope o.element) &&
  ((allQueuedTokens s).all fun token => match token with
    | .flow flow scope _ => match program.target? flow with
      | some target => placedAtB r program s .flow scope target
      | none => true
    | .begin request => beginB r program s request
    | _ => true) &&
  ((allSignals s).all fun signal => match signal with
    | .begin request => beginB r program s request
    | .occur element scope _ _ _ _ => placedAtB r program s .flow scope element
    | _ => true)

theorem nests_of {r} {program : Program} {s : State} (b : nestsB r program s = true) : NestsC r program s := by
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
      rcases Bool.or_eq_true_iff.mp rest.2 with two | inst
      · rcases Bool.or_eq_true_iff.mp two with flowed | other
        · exact .intro named rest.1 (placed_of flowed)
        · exact .intro named rest.1 (placed_of other)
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

end K5bCSelf.Check

namespace K5bCSelf

open Kernel Kernel.Step Kernel.Laws.State

theorem toOption_ok {ε α : Type} {x : Except ε α} {a : α} (h : x.toOption = some a) : x = .ok a := by
  cases x with
  | ok v => simp [Except.toOption] at h; rw [h]
  | error e => simp [Except.toOption] at h

/-! ## Stop trigger 2: the brief's reason is false at the admitted R-07 witness

`r07` is the program of `packages/kernel/test/compensation-handler-job.test.ts` (`S → O → E`, `O` a Sub-Process with
an interrupting Timer boundary `BT`, inside it `P` and the compensation throw `OC`; `P` runs `T` and holds the
Compensation Event Sub-Process `K`, marked `asyncBefore`), rebuilt by `review-c/cself/probe/r07.mjs`. `r1` is the
registered start step, `r2` the registered `complete T`: `OC` compensates `P`, `Compensation.beginHandler` enters the
handler context for `K` and, as `K` stands its job (`Program.standsHandler`, R-07), opens it there
(`State.openHandlerJob` → `State.openSubscription` → `State.reserve … .flow`). -/

def readTwo (text : String) : Except String (Program × Input × Input) := do
  let p ← Codec.programFromJson (← Codec.parseStrict text)
  let [(_, i, _), (_, j, _)] ← Run.stimuliFromJson (← Codec.parseStrict
      "{\"stimuli\":[{\"kind\":\"start\",\"instanceId\":\"I\",\"commandId\":\"c0\",\"variables\":[]},{\"kind\":\"command\",\"commandId\":\"c1\",\"occurrence\":{\"processInstanceId\":\"I\",\"elementId\":\"T\",\"activation\":1},\"action\":{\"kind\":\"completeUserTask\",\"values\":[]}}]}") | .error "input"
  pure (p, i, j)

def rTriple : Program × Input × Input := (readTwo (include_str "fixtures/r07.program.json")).toOption.get (by native_decide)
def pr : Program := rTriple.1
def r1 : State := (Step.step Registry.hooks pr none rTriple.2.1).toOption.get (by native_decide)
def r2 : State := (Step.step Registry.hooks pr (some r1) rTriple.2.2).toOption.get (by native_decide)

theorem r07_admitted : AdmissionRegistry.admit pr = none := by native_decide
theorem r07_ran1 : Step.step Registry.hooks pr none rTriple.2.1 = .ok r1 := toOption_ok (Option.some_get _).symm
theorem r07_ran2 : Step.step Registry.hooks pr (some r1) rTriple.2.2 = .ok r2 := toOption_ok (Option.some_get _).symm

/-- Both steps commit to a running instance: `r2` is a committed, reachable state. -/
def runningB : InstanceStatus → Bool
  | .running => true
  | _ => false

theorem r07_running : runningB r1.status = true ∧ runningB r2.status = true := by constructor <;> native_decide

def kId : ElementId := ⟨"K"⟩

/-- The handler's job reservation at `r2`. -/
def kJob : Occurrence := (r2.occurrences.find? fun o => o.element == kId && o.role == .job).get (by native_decide)

theorem kJob_mem : kJob ∈ r2.occurrences := List.mem_of_find?_eq_some (Option.some_get _).symm

/-- The handler context, the scope occurrence `kJob` stands in. -/
def context : ScopeOccurrence := (r2.scopes.find? fun h => h.id == kJob.scope).get (by native_decide)

theorem context_mem : context ∈ r2.scopes := List.mem_of_find?_eq_some (Option.some_get _).symm
theorem context_id : context.id = kJob.scope := by native_decide

/-- **The shape**: an unbegun job reservation of `K` continuing by `.flow`, in a scope occurrence of `K`; `K` is a
compensation handler, and its IL parent is `P`, not `K`. -/
theorem kJob_shape : kJob.begun = false ∧ kJob.continuation.body? = none ∧ kJob.continuation.home? = none ∧
    context.element = some kId ∧ kJob.element = kId ∧ handlerB pr kId = true ∧ ilParent pr kId = some ⟨"P"⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> native_decide

/-- The registered invariant holds there: `WellFormed` by the registered step theorems. -/
theorem r07_formed : WellFormed pr r2 :=
  (Kernel.Proofs.Step.registered_stepKeeps pr rTriple.2.2 r1 r2
    (Kernel.Proofs.Step.registered_startIs pr rTriple.2.1 r1 r07_ran1) r07_ran2).formed

/-- **The kernel's `Nests` holds at `r2`**, and so does the repaired design's (`reasonB`). -/
theorem r07_nestsB : NestsC (reasonB pr) pr r2 := Check.nests_of (by native_decide)
theorem r07_nests : Nests pr r2 := r07_nestsB.old

/-- **Stop trigger 2: the brief's design is false at `r2`.** The reservation's only placement in its scope occurrence is
`self`, which `reasonA` refuses for `.flow` work. -/
theorem reasonA_false_r07 : ¬ NestsC reasonA pr r2 := fun nests => by
  have placed := nests.2.occurrences kJob kJob_mem context context_mem context_id
  have b := Check.placed_complete placed
  have no : Check.placedB reasonA pr context kJob.continuation kJob.element = false := by native_decide
  rw [no] at b
  cases b

/-! ## The Multi-Instance witness `mibw` (from `spikes/k5b-notself`) -/

def read (text : String) : Except String (Program × Input) := do
  let p ← Codec.programFromJson (← Codec.parseStrict text)
  let [(_, i, _)] ← Run.stimuliFromJson (← Codec.parseStrict
      "{\"stimuli\":[{\"kind\":\"start\",\"instanceId\":\"I\",\"commandId\":\"s0\",\"variables\":[{\"name\":\"items\",\"value\":{\"kind\":\"stringList\",\"value\":[\"a\",\"b\"]}}]}]}") | .error "input"
  pure (p, i)

def pair : Program × Input := (read (include_str "fixtures/mibw.program.json")).toOption.get (by native_decide)
def p : Program := pair.1
def input : Input := pair.2
def s : State := (Step.step Registry.hooks p none input).toOption.get (by native_decide)

theorem ran : Step.step Registry.hooks p none input = .ok s := toOption_ok (Option.some_get _).symm
theorem admitted : AdmissionRegistry.admit p = none := by native_decide

def x : ElementId := ⟨"X"⟩
def xb : ElementId := ⟨"XB"⟩

def host : Occurrence :=
  (s.occurrences.find? fun o => o.element == x && o.role == .multiInstanceBody).get (by native_decide)

theorem host_mem : host ∈ s.occurrences := List.mem_of_find?_eq_some (Option.some_get _).symm

/-- The host of `XB`'s reservation is `X`'s body: begun, continuing by `.flow`. -/
theorem host_body : host.role = .multiInstanceBody ∧ host.element = x ∧ host.begun = true ∧
    host.continuation.body? = none ∧ host.continuation.home? = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> native_decide

/-- Both designs hold at `s`. -/
theorem nestsA_s : NestsC reasonA p s := Check.nests_of (by native_decide)
theorem nestsB_s : NestsC (reasonB p) p s := Check.nests_of (by native_decide)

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

theorem xb_bound : p.boundary? xb = some (hostEl, xbPair.2) := by
  have found : p.boundary? xb = some xbPair := (Option.some_get _).symm
  have declared := Laws.IL.boundary?_declared found
  have hostId : xbPair.1.header.id = host.element := by rw [host_body.2.1]; native_decide
  rw [found, ← one_x xbPair.1 declared.1 hostId]

/-- The body's reason is false: its continuation is `.flow` (Step routes a body's completion by flows) and `X` is no
compensation handler. -/
theorem host_unreasoned : reasonB p host.continuation host.element = false := by native_decide

/-- **`XB` placed on the body from the body's own reason**, through the real start step, with no `notSelf`. -/
theorem xb_placedB : PlacedAtC (reasonB p) p s .flow host.scope xb :=
  boundary_placedC nestsB_s host_mem hostEl_found one_x (by native_decide) xb_bound host_unreasoned

/-- And the same under the brief's reason. -/
theorem xb_placedA : PlacedAtC reasonA p s .flow host.scope xb :=
  boundary_placedC nestsA_s host_mem hostEl_found one_x (by native_decide) xb_bound (by native_decide)

/-- `notSelf` itself, derived from `NestsC`: no scope occurrence keyed by the body's is one of `X`'s, read off the body's
placement and the IL (only `self` or an IL parent cycle would place it there). Evaluated at `s`. -/
theorem notSelf_s : ∀ holder ∈ s.scopes, holder.id = host.scope → holder.element ≠ some host.element := by
  have b : (s.scopes.all fun holder => holder.id != host.scope || holder.element != some host.element) = true := by
    native_decide
  intro holder member key same
  have h := List.all_eq_true.mp b holder member
  simp [key, same] at h

/-! ## Controls -/

def instanceScope : ScopeOccurrenceId :=
  ((s.scopes.find? fun h => h.element == some x && h.occurrence.isNone).get (by native_decide)).id

/-- NotSelf's countermodel: the body moved into an instance scope occurrence of `X`, `XB` withdrawn. -/
def moved : State :=
  { s with
    occurrenceMap := (s.occurrenceMap.erase host.id).insert host.id { host with scope := instanceScope } |>.filter
      fun _ o => o.element != xb }

/-- **Control 4a**: the kernel's `Nests` holds at `moved`; neither reasoned design does. -/
theorem moved_old : Nests p moved := (Check.nests_of (r := fun _ _ => true) (by native_decide)).old
theorem moved_failsA : Check.nestsB reasonA p moved = false := by native_decide
theorem moved_failsB : Check.nestsB (reasonB p) p moved = false := by native_decide

/-- The moved body and the instance scope occurrence it stands in. -/
def movedBody : Occurrence := (moved.occurrences.find? fun o => o.id == host.id).get (by native_decide)
def movedHolder : ScopeOccurrence := (moved.scopes.find? fun h => h.id == movedBody.scope).get (by native_decide)

theorem movedBody_shape : movedBody.scope = instanceScope ∧ movedBody.role = .multiInstanceBody ∧ movedBody.element = x ∧
    movedHolder.element = some x := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> native_decide

/-- At `moved` the body's placement fails, as a proposition. -/
theorem moved_violatesB : ¬ NestsC (reasonB p) p moved := fun nests => by
  have placed := nests.2.occurrences movedBody (List.mem_of_find?_eq_some (Option.some_get _).symm) movedHolder
    (List.mem_of_find?_eq_some (Option.some_get _).symm) (by native_decide)
  have b := Check.placed_complete placed
  have no : Check.placedB (reasonB p) p movedHolder movedBody.continuation movedBody.element = false := by native_decide
  rw [no] at b
  cases b

/-- **Control 4b**: a flow token claiming `self`. `S → X`'s token queued in an instance scope occurrence of `X`: its
target `X` lies there only by `self`, which `.flow` work has no reason for. -/
def sx : FlowId := ⟨"sx"⟩
def tokenSelf : State := s.emit [sx] instanceScope none

theorem tokenSelf_old : Nests p tokenSelf := (Check.nests_of (r := fun _ _ => true) (by native_decide)).old
theorem tokenSelf_failsA : Check.nestsB reasonA p tokenSelf = false := by native_decide
theorem tokenSelf_failsB : Check.nestsB (reasonB p) p tokenSelf = false := by native_decide

def tokenHolder : ScopeOccurrence := (tokenSelf.scopes.find? fun h => h.id == instanceScope).get (by native_decide)

theorem tokenSelf_violatesB : ¬ NestsC (reasonB p) p tokenSelf := fun nests => by
  have member : Token.flow sx instanceScope none ∈ allQueuedTokens tokenSelf := by
    unfold tokenSelf; rw [emit_eq]; simp [allQueuedTokens]
  have target : p.target? sx = some x := by native_decide
  have placed := nests.2.flows sx instanceScope none member x target tokenHolder
    (List.mem_of_find?_eq_some (Option.some_get _).symm) (by native_decide)
  have b := Check.placed_complete placed
  have no : Check.placedB (reasonB p) p tokenHolder .flow x = false := by native_decide
  rw [no] at b
  cases b

/-- **Control 4c**: the refused `mihb` (`compensation.handlerMultiInstance`), run by the real step to the handler's
body: `HB`'s reservation stands in the handler's context, a scope occurrence of `H`, where no `PlacedInC` places it. -/
def readMihb (text : String) : Except String (Program × Input × Input) := do
  let p ← Codec.programFromJson (← Codec.parseStrict text)
  let [(_, i, _), (_, j, _)] ← Run.stimuliFromJson (← Codec.parseStrict
      "{\"stimuli\":[{\"kind\":\"start\",\"instanceId\":\"I\",\"commandId\":\"s0\",\"variables\":[{\"name\":\"items\",\"value\":{\"kind\":\"stringList\",\"value\":[\"a\",\"b\"]}}]},{\"kind\":\"command\",\"commandId\":\"c1\",\"occurrence\":{\"processInstanceId\":\"I\",\"elementId\":\"A\",\"activation\":1},\"action\":{\"kind\":\"completeUserTask\",\"values\":[]}}]}") | .error "input"
  pure (p, i, j)

def mTriple : Program × Input × Input := (readMihb (include_str "fixtures/mihb.program.json")).toOption.get (by native_decide)
def m1 : State := (Step.step Registry.hooks mTriple.1 none mTriple.2.1).toOption.get (by native_decide)
def m2 : State := (Step.step Registry.hooks mTriple.1 (some m1) mTriple.2.2).toOption.get (by native_decide)

theorem mihb_refused : AdmissionRegistry.admit mTriple.1 = some "compensation.handlerMultiInstance" := by native_decide

def hbOcc : Occurrence := (m2.occurrences.find? fun o => o.element == ⟨"HB"⟩).get (by native_decide)

def hbHolder : ScopeOccurrence := (m2.scopes.find? fun h => h.id == hbOcc.scope).get (by native_decide)

/-- `HB`'s reservation stands in a scope occurrence of `H`, on the handler's body. -/
theorem hb_shape : hbHolder.element = some ⟨"H"⟩ ∧ hbOcc.begun = false := by constructor <;> native_decide

theorem mihb_violatesB : ¬ NestsC (reasonB mTriple.1) mTriple.1 m2 := fun nests => by
  have placed := nests.2.occurrences hbOcc (List.mem_of_find?_eq_some (Option.some_get _).symm) hbHolder
    (List.mem_of_find?_eq_some (Option.some_get _).symm) (by native_decide)
  have b := Check.placed_complete placed
  have no : Check.placedB (reasonB mTriple.1) mTriple.1 hbHolder hbOcc.continuation hbOcc.element = false := by
    native_decide
  rw [no] at b
  cases b

/-- And under the brief's reason. -/
theorem mihb_failsA : Check.nestsB reasonA mTriple.1 m2 = false := by native_decide

/-- The repaired reason does not over-accept at the refused run's handler body: the body (`.compensation`, looping
handler) does lie in its own context by `self` under both reasons; what fails is `HB`. -/
theorem mihb_body_reasoned : (m2.occurrences.any fun o => o.element == ⟨"H"⟩ && o.role == .multiInstanceBody &&
    reasonA o.continuation o.element) = true := by native_decide


/-! ## Reason C: an instance's `self` needs a looping element, a handler's needs nothing more

`reasonB` admits `self` for any non-`.flow` work, so a boundary host's reason is false only where its continuation is
`.flow`; at an Activity's entry that is a fact of who began it (Compensation begins only handlers with `.compensation`,
Multi-Instance only its own looping element's instances with `.multiInstance`): another feature's producer fact.
`reasonC` ties each continuation to the IL fact its producer establishes: an instance (`body?`) of a looping element, or
any work of a compensation handler (a handler job's `.flow` reservation, R-07, included). A boundary host's reason is
then false from Step's entry flag (`opensBoundaries` is false for a looping element; a body's continuation has no
`body?`, `Step.roleOf`) and admission (`compensation.handlerBoundary`). -/

def loopsB (program : Program) (id : ElementId) : Bool :=
  ((program.element? id).bind (·.envelope?)).any (·.multiInstance.isSome)

def reasonC (program : Program) : Continuation → ElementId → Bool := fun work id =>
  (work.body?.isSome && loopsB program id) || handlerB program id

theorem r07_nestsC : NestsC (reasonC pr) pr r2 := Check.nests_of (by native_decide)
theorem nestsC_s : NestsC (reasonC p) p s := Check.nests_of (by native_decide)
theorem xb_placedC : PlacedAtC (reasonC p) p s .flow host.scope xb :=
  boundary_placedC nestsC_s host_mem hostEl_found one_x (by native_decide) xb_bound (by native_decide)
theorem moved_failsC : Check.nestsB (reasonC p) p moved = false := by native_decide
theorem tokenSelf_failsC : Check.nestsB (reasonC p) p tokenSelf = false := by native_decide
theorem mihb_failsC : Check.nestsB (reasonC mTriple.1) mTriple.1 m2 = false := by native_decide

/-- R-07 continued: the handler job fires (`timerFire` of `K`'s job), beginning `K` with `.compensation` in its
context, then `KT` completes. Each design is evaluated at every committed state of the run. -/
def readFour (text : String) : Except String (Program × Input × Input × Input × Input) := do
  let p ← Codec.programFromJson (← Codec.parseStrict text)
  let [(_, i, _), (_, j, _), (_, k, _), (_, l, _)] ← Run.stimuliFromJson (← Codec.parseStrict
      ("{\"stimuli\":[{\"kind\":\"start\",\"instanceId\":\"I\",\"commandId\":\"c0\",\"variables\":[]}," ++
       "{\"kind\":\"command\",\"commandId\":\"c1\",\"occurrence\":{\"processInstanceId\":\"I\",\"elementId\":\"T\",\"activation\":1},\"action\":{\"kind\":\"completeUserTask\",\"values\":[]}}," ++
       "{\"kind\":\"timerFire\",\"commandId\":\"c2\",\"logicalTimeMs\":0,\"occurrence\":{\"processInstanceId\":\"I\",\"elementId\":\"K\",\"activation\":1,\"role\":\"job\"}}," ++
       "{\"kind\":\"command\",\"commandId\":\"c3\",\"occurrence\":{\"processInstanceId\":\"I\",\"elementId\":\"KT\",\"activation\":1},\"action\":{\"kind\":\"completeUserTask\",\"values\":[]}}]}")) | .error "input"
  pure (p, i, j, k, l)

def rFour := (readFour (include_str "fixtures/r07.program.json")).toOption.get (by native_decide)
def r3 : State := (Step.step Registry.hooks pr (some r2) rFour.2.2.2.1).toOption.get (by native_decide)
def r4 : State := (Step.step Registry.hooks pr (some r3) rFour.2.2.2.2).toOption.get (by native_decide)

/-- After the job's run `K` runs in its context with `.compensation`, `KT` inside it; after `KT` the run completes. -/
theorem r34_shape : (r3.occurrences.any fun o => o.element == kId && o.continuation.home?.isSome &&
      r3.scopes.any fun h => h.id == o.scope && h.element == some kId) = true ∧
    (r3.occurrences.any (·.element == ⟨"KT"⟩)) = true ∧ runningB r3.status = true ∧ runningB r4.status = false := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> native_decide

theorem r07_run_designs :
    Check.nestsB (reasonC pr) pr r1 = true ∧ Check.nestsB (reasonC pr) pr r3 = true ∧ Check.nestsB (reasonC pr) pr r4 = true ∧
    Check.nestsB reasonA pr r1 = true ∧ Check.nestsB reasonA pr r2 = false ∧ Check.nestsB reasonA pr r3 = true ∧
    Check.nestsB (fun _ _ => true) pr r2 = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> native_decide

/-- D2's admitted Event Sub-Process witness `espw`, start and Timer fire: every design holds. -/
def stimuliW : String :=
  "{\"stimuli\":[{\"kind\":\"start\",\"instanceId\":\"I\",\"variables\":[],\"commandId\":\"s0\"}," ++
  "{\"kind\":\"timerFire\",\"commandId\":\"t1\",\"logicalTimeMs\":1000,\"occurrence\":{\"processInstanceId\":\"I\",\"elementId\":\"ES\",\"activation\":1}}]}"

def readW (text : String) (stimuli : String) : Except String (Program × Input × Input) := do
  let p ← Codec.programFromJson (← Codec.parseStrict text)
  let [(_, i0, _), (_, i1, _)] ← Run.stimuliFromJson (← Codec.parseStrict stimuli) | .error "inputs"
  pure (p, i0, i1)

def eTriple := (readW (include_str "fixtures/espw.program.json") stimuliW).toOption.get (by native_decide)
def e1 : State := (Step.step Registry.hooks eTriple.1 none eTriple.2.1).toOption.get (by native_decide)
def e2 : State := (Step.step Registry.hooks eTriple.1 (some e1) eTriple.2.2).toOption.get (by native_decide)

theorem espw_designs : AdmissionRegistry.admit eTriple.1 = none ∧
    Check.nestsB reasonA eTriple.1 e1 = true ∧ Check.nestsB reasonA eTriple.1 e2 = true ∧
    Check.nestsB (reasonC eTriple.1) eTriple.1 e1 = true ∧ Check.nestsB (reasonC eTriple.1) eTriple.1 e2 = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> native_decide

/-- F2's admitted called-boundary witness `f2w`, started: every design holds (the checker decides `called`). -/
def fPair := (read (include_str "fixtures/f2w.program.json")).toOption.get (by native_decide)
def f1 : State := (Step.step Registry.hooks fPair.1 none fPair.2).toOption.get (by native_decide)

theorem f2w_designs : AdmissionRegistry.admit fPair.1 = none ∧
    Check.nestsB reasonA fPair.1 f1 = true ∧ Check.nestsB (reasonC fPair.1) fPair.1 f1 = true := by
  refine ⟨?_, ?_, ?_⟩ <;> native_decide

end K5bCSelf

#print axioms K5bCSelf.reasonA_false_r07
#print axioms K5bCSelf.r07_nests
#print axioms K5bCSelf.r07_formed
#print axioms K5bCSelf.boundary_placedC
#print axioms K5bCSelf.xb_placedB
#print axioms K5bCSelf.xb_placedA
#print axioms K5bCSelf.NestsC.old
#print axioms K5bCSelf.moved_violatesB
#print axioms K5bCSelf.tokenSelf_violatesB
#print axioms K5bCSelf.mihb_violatesB
#print axioms K5bCSelf.r07_nestsC
#print axioms K5bCSelf.xb_placedC
#print axioms K5bCSelf.r07_run_designs
#print axioms K5bCSelf.espw_designs
#print axioms K5bCSelf.f2w_designs
