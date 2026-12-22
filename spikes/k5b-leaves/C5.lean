import Kernel.Run
import Kernel.Laws.AdmissionRegistry
import Kernel.Laws.Step.Nested
import Kernel.Proofs.Step

/-! # Spike (K5b leaves): C5's compensation-context placement on reachable states

Runs the admitted `throws-parent-activity-standards` and `throws-nested-activity-standards` schedules (compiled from
`scenarios/open-rows/compensation-event-subprocess-throws`) through `Step.step` and decides reason C's `Nests` at every
committed state with reason C's checker, copied from `spikes/k5b-cfills/OpenBegun.lean` (sound, and complete for
`PlacedIn`, so `false` refutes). -/

namespace K5bLeaves.Check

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

end K5bLeaves.Check

namespace K5bLeaves.C5

open Kernel Kernel.Step Kernel.Laws.State Kernel.Laws.Step

def read (program stimuli : String) : Except String (Program × List Input) := do
  let p ← Codec.programFromJson (← Codec.parseStrict program)
  let inputs ← Run.stimuliFromJson (← Codec.parseStrict stimuli)
  pure (p, inputs.map (·.2.1))

/-- The committed states of a schedule, in order, stopping at the first failure. -/
def states (p : Program) : List Input → Option State → List State
  | [], _ => []
  | input :: rest, before => match Step.step Registry.hooks p before input with
    | .ok after => after :: states p rest (some after)
    | .error _ => []

/-- Which clause of `Nests` fails, by the checker's conjuncts, and the parent links whose nesting fails, each as the
child's element, its own scope element chain head and the holder's element. -/
def diagnose (p : Program) (s : State) : List String :=
  let key := s.scopes.filterMap fun child => (s.scopes.find? fun holder => child.parent == some holder.id).bind fun holder =>
    match child.element with
    | some id => if (p.element? id).isSome && Check.enteredB p holder id then none
      else some s!"key: child {id.value} under holder {(holder.element.map (·.value)).getD "root"}"
    | none => some "key: elementless child"
  let occ := (Check.unplaced p s).map fun o =>
    let holder := (s.scopes.find? (·.id == o.scope)).bind (·.element)
    s!"occurrence {o.element.value} in scope of {(holder.map (·.value)).getD "root"}"
  key ++ occ

def report (program stimuli : String) : List (Bool × List String) :=
  match read program stimuli with
  | .ok (p, inputs) => (states p inputs none).map fun s => (Check.nestsB p s, diagnose p s)
  | .error e => [(false, [e])]

def admittedCode (program : String) : Option String :=
  match Codec.parseStrict program >>= Codec.programFromJson with
  | .ok p => AdmissionRegistry.admit p
  | .error e => some e

/-! ## The counterexample, decided on the reached state -/

theorem toOption_ok {ε α : Type} {x : Except ε α} {a : α} (h : x.toOption = some a) : x = .ok a := by
  cases x with
  | ok v => simp [Except.toOption] at h; rw [h]
  | error e => simp [Except.toOption] at h

def pair : Program × List Input :=
  (read (include_str "fixtures/throws-parent-activity-standards.program.json")
    (include_str "fixtures/throws-parent-activity-standards.stimuli.json")).toOption.get (by native_decide)
def p : Program := pair.1
def i1 : Input := (pair.2[0]?).get (by native_decide)
def i2 : Input := (pair.2[1]?).get (by native_decide)
def i3 : Input := (pair.2[2]?).get (by native_decide)
def i4 : Input := (pair.2[3]?).get (by native_decide)

theorem admitted : AdmissionRegistry.admit p = none := by native_decide

def s1 : State := (Step.step Registry.hooks p none i1).toOption.get (by native_decide)
theorem ran1 : Step.step Registry.hooks p none i1 = .ok s1 := toOption_ok (Option.some_get _).symm
def s2 : State := (Step.step Registry.hooks p (some s1) i2).toOption.get (by native_decide)
theorem ran2 : Step.step Registry.hooks p (some s1) i2 = .ok s2 := toOption_ok (Option.some_get _).symm
def s3 : State := (Step.step Registry.hooks p (some s2) i3).toOption.get (by native_decide)
theorem ran3 : Step.step Registry.hooks p (some s2) i3 = .ok s3 := toOption_ok (Option.some_get _).symm
def s4 : State := (Step.step Registry.hooks p (some s3) i4).toOption.get (by native_decide)
theorem ran4 : Step.step Registry.hooks p (some s3) i4 = .ok s4 := toOption_ok (Option.some_get _).symm

def undoTask : ElementId := ⟨"UserTask_UndoTask"⟩
def esp : ElementId := ⟨"EventSubProcess_Group"⟩

/-- The handler's context: the scope occurrence of `UserTask_UndoTask`. -/
def child : ScopeOccurrence := (s4.scopes.find? fun c => c.element == some undoTask).get (by native_decide)
theorem child_mem : child ∈ s4.scopes := List.mem_of_find?_eq_some (Option.some_get _).symm
/-- Its parent: the scope occurrence of the Compensation Event Sub-Process `EventSubProcess_Group`. -/
def holder : ScopeOccurrence := (s4.scopes.find? fun h => child.parent == some h.id).get (by native_decide)
theorem holder_mem : holder ∈ s4.scopes := List.mem_of_find?_eq_some (Option.some_get _).symm
theorem linked : child.parent = some holder.id := by native_decide
theorem shape : child.element = some undoTask ∧ holder.element = some esp ∧
    Laws.State.ilParent p undoTask = some ⟨"SubProcess_Group"⟩ ∧ Laws.State.ilParent p esp = some ⟨"SubProcess_Group"⟩ ∧
    Laws.State.handles p undoTask = true ∧ Laws.State.handles p esp = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> native_decide

/-- Reason C's checker accepts the three states before (control: the failure is the fourth input's). -/
theorem before_nests : Nests p s1 ∧ Nests p s2 ∧ Nests p s3 :=
  ⟨Check.nests_of (by native_decide), Check.nests_of (by native_decide), Check.nests_of (by native_decide)⟩

/-- **`NestedKey` is false at the reached state `s4`**: the handler context of `UserTask_UndoTask` stands directly
under the Compensation Event Sub-Process's scope occurrence, where no `PlacedIn` case places `UserTask_UndoTask` for any
continuation (its IL parent is `SubProcess_Group`, the holder's element is the Event Sub-Process). -/
theorem not_nested : ¬ NestedKey p s4 := by
  intro key
  cases key child child_mem holder holder_mem linked with
  | intro named _ placed =>
    rename_i id work _
    have same : id = undoTask := by
      have := shape.1; rw [this] at named; exact (Option.some.inj named).symm
    subst same
    cases bodied : work.body?.isSome with
    | false =>
      have b := Check.placed_complete (placed.rework (work' := .flow) (by rw [bodied]; rfl))
      have no : Check.placedB p holder .flow undoTask = false := by native_decide
      rw [no] at b; cases b
    | true =>
      have b := Check.placed_complete (placed.rework (work' := .multiInstance default) (by rw [bodied]; rfl))
      have no : Check.placedB p holder (.multiInstance default) undoTask = false := by native_decide
      rw [no] at b; cases b

theorem not_nests : ¬ Nests p s4 := fun nests => not_nested nests.1

/-- Negative control for `not_nested`: re-parented to a holder of the handler's IL parent `SubProcess_Group`, the same
child is placed (`inside`), for both continuations the refutation reads, so the refutation rests on the holder's
element and not on the checker refusing the child outright. -/
theorem control_reparented : Check.placedB p { holder with element := some ⟨"SubProcess_Group"⟩ } .flow undoTask = true ∧
    Check.placedB p { holder with element := some ⟨"SubProcess_Group"⟩ } (.multiInstance default) undoTask = true ∧
    PlacedIn p { holder with element := some ⟨"SubProcess_Group"⟩ } .flow undoTask :=
  ⟨by native_decide, by native_decide, Check.placed_of (by native_decide)⟩

-- What `RunsOps.enter`'s anchor reads at `s4`: the compensation runs whose scope is the holder, with their pending
-- and running records' subjects and handlers.
#eval (s4.slots.compensation.runs.filter (·.scope == holder.id)).map fun run =>
  (run.pending.values.map fun r => (r.subject.value, r.handler.map (·.value)),
   run.running.values.map fun r => (r.subject.value, r.handler.map (·.value)))
#eval (s3.slots.compensation.runs).map fun run => (run.scope == holder.id,
  run.pending.values.map fun r => (r.subject.value, r.handler.map (·.value)))
#eval (holder.element.map (·.value), child.occurrence.isSome, child.calledInstance.isSome)

#print axioms not_nests
#print axioms admitted
#print axioms before_nests
#print axioms control_reparented

#eval admittedCode (include_str "fixtures/throws-parent-activity-standards.program.json")
#eval report (include_str "fixtures/throws-parent-activity-standards.program.json")
  (include_str "fixtures/throws-parent-activity-standards.stimuli.json")
#eval admittedCode (include_str "fixtures/throws-nested-activity-standards.program.json")
#eval report (include_str "fixtures/throws-nested-activity-standards.program.json")
  (include_str "fixtures/throws-nested-activity-standards.stimuli.json")

end K5bLeaves.C5

/-! ## `LeaveOffered` does not place a named flow's target where the completing occurrence lies (`self`)

On the admitted `mibw` witness (`spikes/k5b-notself`) at its committed start state, an instance of the looping `X`
lies in its own scope occurrence (reason C's `self`), so `X`'s outgoing flow `xe` is `Offered` there and a completion of
the instance by it is `LeaveOffered` (the premise every `complete` producer already supplies through
`FrameAlongside.complete` and `FlowOps.complete`), yet `xe`'s target `E` is placed nowhere in that scope occurrence: a
`Nests` clause on queued completions cannot be filled from `LeaveOffered` alone. -/

namespace K5bLeaves.Self

open Kernel Kernel.Step Kernel.Laws.State Kernel.Laws.Step

def read (text : String) : Except String (Program × Input) := do
  let p ← Codec.programFromJson (← Codec.parseStrict text)
  let [(_, i, _)] ← Run.stimuliFromJson (← Codec.parseStrict
      "{\"stimuli\":[{\"kind\":\"start\",\"instanceId\":\"I\",\"commandId\":\"s0\",\"variables\":[{\"name\":\"items\",\"value\":{\"kind\":\"stringList\",\"value\":[\"a\",\"b\"]}}]}]}") | .error "input"
  pure (p, i)

def pair : Program × Input := (read (include_str "../k5b-notself/fixtures/mibw.program.json")).toOption.get (by native_decide)
def p : Program := pair.1
def input : Input := pair.2
def s : State := (Step.step Registry.hooks p none input).toOption.get (by native_decide)
theorem ran : Step.step Registry.hooks p none input = .ok s := C5.toOption_ok (Option.some_get _).symm
theorem admitted : AdmissionRegistry.admit p = none := by native_decide

def x : ElementId := ⟨"X"⟩
def xe : FlowId := ⟨"xe"⟩
def e : ElementId := ⟨"E"⟩

def inst : Occurrence :=
  (s.occurrences.find? fun o => o.element == x && o.begun && o.continuation.body?.isSome).get (by native_decide)
theorem inst_mem : inst ∈ s.occurrences := List.mem_of_find?_eq_some (Option.some_get _).symm
def holder : ScopeOccurrence := (s.scopes.find? fun h => h.id == inst.scope).get (by native_decide)
theorem holder_mem : holder ∈ s.scopes := List.mem_of_find?_eq_some (Option.some_get _).symm
def xEl : Element := (p.element? x).get (by native_decide)
theorem xEl_found : p.element? x = some xEl := (Option.some_get _).symm

theorem nested : NestedInv p s :=
  ⟨(Kernel.Proofs.Step.registered_startIs p input s ran).formed, Check.nests_of (by native_decide)⟩

theorem shape : inst.element = x ∧ holder.id = inst.scope ∧ holder.element = some x ∧ xe ∈ xEl.outgoing ∧
    p.target? xe = some e := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> native_decide

/-- The completion of the instance by `xe` is `LeaveOffered` under `NestedInv`, read off `s` itself. -/
theorem offered : Laws.Flow.LeaveOffered (NestedInv p) p s inst.id (.flows [xe]) := by
  intro selected same flow inside
  cases same
  cases List.mem_singleton.mp inside
  refine ⟨s, nested, fun _ h _ => h, fun _ h => h, fun _ _ h => h, .inl ⟨inst, inst_mem, rfl, inst, inst_mem, rfl, ?_⟩⟩
  exact .inl (.inl ⟨xEl, shape.1 ▸ xEl_found, .inl shape.2.2.2.1⟩)

/-- ... and `xe`'s target is not placed in the instance's scope occurrence. -/
theorem unplaced : ¬ PlacedAt p s .flow inst.scope e := by
  intro placed
  have b := Check.placed_complete (placed holder holder_mem shape.2.1)
  have no : Check.placedB p holder .flow e = false := by native_decide
  rw [no] at b; cases b

#print axioms offered
#print axioms unplaced

end K5bLeaves.Self
