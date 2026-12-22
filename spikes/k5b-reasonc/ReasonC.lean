import Kernel.Run
import Kernel.Laws.AdmissionRegistry
import Kernel.Laws.Step.Nested
import Kernel.Proofs.Step

/-! # Spike (K5b reason C): the kernel's `LiesIn.self` retyped to reason C, applied on real runs

`Kernel.Laws.State.Nested` now carries reason C: `LiesIn`, `PlacedIn`, `PlacedAt` take the continuation of the work they
place, and `self` needs `selfReason program work id` (an instance, `body?`, of a looping element, or any work of a
compensation handler, `handles`). This file decides the retyped kernel `Nests` by a Bool checker (sound, and complete for
`LiesIn`/`PlacedIn`, so `false` refutes), applies it to states opened by the registered `Step.step`, and states the
controls. -/

namespace K5bReasonC.Check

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

end K5bReasonC.Check

namespace K5bReasonC

open Kernel Kernel.Step Kernel.Laws.State

theorem toOption_ok {ε α : Type} {x : Except ε α} {a : α} (h : x.toOption = some a) : x = .ok a := by
  cases x with
  | ok v => simp [Except.toOption] at h; rw [h]
  | error e => simp [Except.toOption] at h

/-- Start, then `complete T`, then the handler job's `timerFire`, then `complete KT`: R-07's run. -/
def r07Stimuli : String :=
  "{\"stimuli\":[{\"kind\":\"start\",\"instanceId\":\"I\",\"commandId\":\"c0\",\"variables\":[]}," ++
  "{\"kind\":\"command\",\"commandId\":\"c1\",\"occurrence\":{\"processInstanceId\":\"I\",\"elementId\":\"T\",\"activation\":1},\"action\":{\"kind\":\"completeUserTask\",\"values\":[]}}," ++
  "{\"kind\":\"timerFire\",\"commandId\":\"c2\",\"logicalTimeMs\":0,\"occurrence\":{\"processInstanceId\":\"I\",\"elementId\":\"K\",\"activation\":1,\"role\":\"job\"}}," ++
  "{\"kind\":\"command\",\"commandId\":\"c3\",\"occurrence\":{\"processInstanceId\":\"I\",\"elementId\":\"KT\",\"activation\":1},\"action\":{\"kind\":\"completeUserTask\",\"values\":[]}}]}"

def readFour (text : String) : Except String (Program × Input × Input × Input × Input) := do
  let p ← Codec.programFromJson (← Codec.parseStrict text)
  let [(_, i, _), (_, j, _), (_, k, _), (_, l, _)] ← Run.stimuliFromJson (← Codec.parseStrict r07Stimuli) | .error "input"
  pure (p, i, j, k, l)

def rFour := (readFour (include_str "fixtures/r07.program.json")).toOption.get (by native_decide)
def pr : Program := rFour.1
def r1 : State := (Step.step Registry.hooks pr none rFour.2.1).toOption.get (by native_decide)
def r2 : State := (Step.step Registry.hooks pr (some r1) rFour.2.2.1).toOption.get (by native_decide)
def r3 : State := (Step.step Registry.hooks pr (some r2) rFour.2.2.2.1).toOption.get (by native_decide)
def r4 : State := (Step.step Registry.hooks pr (some r3) rFour.2.2.2.2).toOption.get (by native_decide)

theorem r07_admitted : AdmissionRegistry.admit pr = none := by native_decide

/-- **Reason C holds along R-07's run**, the handler job's `.flow` reservation in `K`'s context included (`r2`). -/
theorem r07_nests : Nests pr r1 ∧ Nests pr r2 ∧ Nests pr r3 ∧ Nests pr r4 :=
  ⟨Check.nests_of (by native_decide), Check.nests_of (by native_decide), Check.nests_of (by native_decide),
    Check.nests_of (by native_decide)⟩

/-! ## Stop trigger 2: reason C is false at an admitted run whose handler list names a Timer Event Sub-Process

`r07timer` is R-07's program with `K`'s start trigger, in its Event Sub-Process kind and in its start Event `KS`, a
`PT1H` Timer instead of Compensation; `P`'s envelope still lists `K` as its compensation handler. Admission admits it:
`AdmissionRegistry.handlerPlacement` returns `none` for every Event Sub-Process (`eventSubProcess → none`), so a listed
Event Sub-Process is never asked to be a Compensation one, and `handlerKind` refuses only a listed element that is
neither an Activity nor a Scope. The run is R-07's first two stimuli: start, then `complete T`. `OC` compensates `P`,
whose record names `K` (`Compensation.placement`, `compensationHandlers.head?`); `K` stands no job (`standsHandler` reads
a Compensation start), so `beginHandler` enters `K`'s context and queues `K`'s begin there with `.compensation`. `K` then
begins in a scope occurrence of `K`, where only `self` places it, and `handles pt K = false`. -/

def tFour := (readFour (include_str "fixtures/r07timer.program.json")).toOption.get (by native_decide)
def pt : Program := tFour.1
def t1 : State := (Step.step Registry.hooks pt none tFour.2.1).toOption.get (by native_decide)
def t2 : State := (Step.step Registry.hooks pt (some t1) tFour.2.2.1).toOption.get (by native_decide)

/-- Since `0df2561fb` admission refuses `pt`: the handler list names an Event Sub-Process whose start is a Timer. The
run below is no longer a run of an admitted program, so `reasonC_false_t2` no longer refutes reason C. -/
theorem pt_refused : AdmissionRegistry.admit pt = some "compensation.handlerEventSubProcessStart" := by native_decide
theorem t_ran1 : Step.step Registry.hooks pt none tFour.2.1 = .ok t1 := toOption_ok (Option.some_get _).symm
theorem t_ran2 : Step.step Registry.hooks pt (some t1) tFour.2.2.1 = .ok t2 := toOption_ok (Option.some_get _).symm

def runningB : InstanceStatus → Bool
  | .running => true
  | _ => false

theorem t_running : runningB t1.status = true ∧ runningB t2.status = true := by constructor <;> native_decide

/-- `WellFormed` holds at `t2`, by the registered step theorems: the state is in the invariant's domain. -/
theorem t2_formed : WellFormed pt t2 :=
  (Kernel.Proofs.Step.registered_stepKeeps pt tFour.2.2.1 t1 t2
    (Kernel.Proofs.Step.registered_startIs pt tFour.2.1 t1 t_ran1) t_ran2).formed

def kId : ElementId := ⟨"K"⟩
def pId : ElementId := ⟨"P"⟩

/-- `K`'s begun occurrence at `t2`, continuing as a handler. -/
def kOcc : Occurrence := (t2.occurrences.find? fun o => o.element == kId && o.continuation.home?.isSome).get (by native_decide)
theorem kOcc_mem : kOcc ∈ t2.occurrences := List.mem_of_find?_eq_some (Option.some_get _).symm

/-- The handler context it stands in. -/
def kContext : ScopeOccurrence := (t2.scopes.find? fun h => h.id == kOcc.scope).get (by native_decide)
theorem kContext_mem : kContext ∈ t2.scopes := List.mem_of_find?_eq_some (Option.some_get _).symm

/-- The shape: `K`, begun, continuing as a handler (`home?`), in a scope occurrence of `K`; `P` lists `K` as its
compensation handler; `K` is no compensation handler by reason C's reading (`handles`), nor by admission's
(`AdmissionRegistry.compensationHandler`); `K`'s IL parent is `P`; `K`'s continuation is no instance's. -/
theorem kOcc_shape : kOcc.begun = true ∧ kOcc.continuation.home?.isSome = true ∧ kOcc.continuation.body? = none ∧
    kContext.id = kOcc.scope ∧ kContext.element = some kId ∧ kOcc.element = kId ∧
    ((pt.element? pId).bind (·.envelope?)).any (·.compensationHandlers.contains kId) = true ∧
    handles pt kId = false ∧ (pt.element? kId).any AdmissionRegistry.compensationHandler = false ∧
    ilParent pt kId = some pId ∧ AdmissionRegistry.associated pt kId = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> native_decide

/-- **Stop trigger 2: the retyped kernel `Nests` (reason C) is false at `t2`**, a committed state two registered steps
from an admitted program. -/
theorem reasonC_false_t2 : ¬ Nests pt t2 := fun nests => by
  have placed := nests.2.occurrences kOcc kOcc_mem kContext kContext_mem (by native_decide)
  have b := Check.placed_complete placed
  have no : Check.placedB pt kContext kOcc.continuation kOcc.element = false := by native_decide
  rw [no] at b
  cases b

/-- `K`'s occurrence is the only unplaced work at `t2`; at `t1` nothing is unplaced. -/
theorem t_unplaced : Check.nestsB pt t1 = true ∧ (Check.unplaced pt t2).map (·.element) = [kId] := by
  constructor <;> native_decide

#print axioms r07_nests
#print axioms reasonC_false_t2
#print axioms kOcc_shape
#print axioms t2_formed
#print axioms pt_refused
#print axioms r07_admitted

end K5bReasonC
