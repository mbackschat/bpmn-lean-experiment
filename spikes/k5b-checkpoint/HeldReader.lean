import Lean
import Kernel.Proofs.Step
import Kernel.Laws.Step.Turn
import Kernel.Laws.Step.Release
import Kernel.Laws.Registry
import Kernel.Laws.AdmissionRegistry
import Kernel.Run

/-! # K5b final checkpoint, G3: the held-reader discharge of M16's `alone`

M16's raise kind (`registered_raiseUnit_establishes`) takes `alone`: at the state the raise unit runs from, no other
signal is queued. The second opinion's finding 3 showed `Laws.Work.raiseFrom_queue` (the raise is the only signal the
effect's body queues) does not give it: `Step.conclude` queues the releases of every write the micro-step logged
(`Step.queueReleases`), carried ones included, so a held reader of a written name is queued beside the raise.

This file proves `alone` for an effect result's raise from the committed queue: the input micro-step's start holds no
queued signal (`Laws.Step.orderJournal_closed`), and on the admitted `orderInvariant` domain the business Error's raise
writes nothing, because `errorPathOutputs` is the standards reading `.none` (`Laws.AdmissionRegistry.standards_of_admit`),
so its patch is empty or the result is rejected. With no write, no release is queued whatever is held. No premise names
another feature's releases or held occurrences.
-/

namespace K5bCPH

open Kernel Kernel.Step Kernel.Laws Kernel.Laws.Step Kernel.Laws.State

/-! ## Work: the business Error's raise on the domain writes nothing -/

/-- What an effect's raise leaves (`Feature.Work.raiseFrom` with no variables and an empty patch): the raise queued
behind the batch, and the write log, the cancellations, the status and the queue as they were. -/
def RaiseFrame (state after : State) : Prop :=
  (∃ event origin, after.batchSignals = state.batchSignals ++ [.raise event origin]) ∧ after.writes = state.writes ∧
    after.draft.cancelled = state.draft.cancelled ∧ after.status = state.status ∧ after.queuedSignals = state.queuedSignals

/-- **A business Error's raise under `errorPathOutputs = .none` writes nothing**: a nonempty patch is rejected, and with
no variables and no locals both writes are skipped, so the raise is all it does. -/
theorem raiseFrom_unwritten {write : Ctx → ScopeOccurrenceId → List (String × Value) → Writer → State → Outcome}
    {ctx : Ctx} (std : ctx.program.options.errorPathOutputs = .none) {item : OpenItem} {place : Feature.Work.LocalPlace}
    {code : String} {message : Option String} {patch : List (String × Value)} {state after : State}
    (ran : Feature.Work.raiseFrom write ctx item place code message [] patch state = .ok after) : RaiseFrame state after := by
  have nil : ∀ {place source scope s}, Feature.Work.raisedLocals write ctx place source scope [] s = .ok s := by
    intro place source scope s
    unfold Feature.Work.raisedLocals
    split <;> simp
  by_cases empty : patch = []
  · subst empty
    unfold Feature.Work.raiseFrom at ran
    simp only [std, bind, Except.bind, List.isEmpty_nil, if_true, ite_self, nil, Bool.not_true, Bool.false_eq_true,
      if_false] at ran
    repeat' split at ran
    all_goals (try cases ran)
    all_goals first
      | (rw [raiseCarrying_eq, signal_eq]; exact ⟨⟨_, _, rfl⟩, rfl, rfl, rfl, rfl⟩)
      | skip
  · unfold Feature.Work.raiseFrom at ran
    have nonempty : patch.isEmpty = false := by cases patch <;> simp_all
    simp [std, bind, Except.bind, nonempty] at ran


/-- The registered effect result of a business Error (`Feature.Work.effectResult`'s `businessFailure` case). -/
theorem effectResult_failure {ctx : Ctx} (std : ctx.program.options.errorPathOutputs = .none) {item : OpenItem}
    {code : String} {message : Option String} {patch : List (String × Value)} {state after : State}
    (ran : Registry.hooks.effectResult ctx item (.businessFailure code message patch) state = .ok after) :
    RaiseFrame state after := by
  rw [Laws.Registry.hooks_effectResult] at ran
  unfold Feature.Work.effectResult at ran
  simp only [bind, Except.bind] at ran
  split at ran
  · cases ran
  exact raiseFrom_unwritten std ran

/-- **The input's body**: delivering a business Error result, the offer that follows it included, leaves the raise
frame, its draft's offer mark aside. -/
theorem deliver_failure {ctx : Ctx} (std : ctx.program.options.errorPathOutputs = .none) {data : EffectInput}
    {code : String} {message : Option String} {patch : List (String × Value)}
    (failure : data.outcome = .businessFailure code message patch) {state after : State}
    (unwritten : state.writes = [])
    (ran : deliverEffectResult Registry.hooks ctx data state = .ok after) : RaiseFrame state after := by
  unfold deliverEffectResult at ran
  rw [failure] at ran
  split at ran
  · cases ran
  split at ran
  · cases ran
  split at ran
  · exact effectResult_failure std ran
  · simp only [bind, Except.bind] at ran
    split at ran
    · cases ran
    rename_i raised hraised
    have frame := effectResult_failure std hraised
    unfold offerBegun at ran
    have writes : raised.writes = [] := frame.2.1.trans unwritten
    rw [writes, List.drop_nil, Proofs.Step.registered_notices.unwritten] at ran
    simp only [bind, Except.bind] at ran
    cases ran
    obtain ⟨⟨e, o, batch⟩, w, c, st, q⟩ := frame
    exact ⟨⟨e, o, batch⟩, w, c, st, q⟩

/-! ## Step: the input micro-step queues the raise alone -/

/-- **`alone` from the committed queue (G3).** An effect result's input micro-step that delivers a business Error, run
from a state with no queued signal, no running batch, no logged write and no noted cancellation, as a committed state
cleared for its input is, under `errorPathOutputs = .none`, leaves exactly one queued signal, the raise. Whatever is held
beside it, no release is queued: the micro-step logged no write. -/
theorem effectRaise_alone {ctx : Ctx} (std : ctx.program.options.errorPathOutputs = .none) {data : EffectInput}
    {code : String} {message : Option String} {patch : List (String × Value)}
    (failure : data.outcome = .businessFailure code message patch) {unit : UnitKey} {cause : Cause}
    {element : Option ElementId} {owner : ScopeOccurrenceId} {start s : State}
    (unsignalled : start.queuedSignals = ∅) (unbatched : start.batchSignals = []) (unwritten : start.writes = [])
    (uncancelled : start.draft.cancelled = []) (running : start.status = .running)
    (ran : microStep Registry.hooks ctx unit cause element owner (deliverEffectResult Registry.hooks ctx data) start = .ok s) :
    ∃ key event origin, s.queuedSignals[key]? = some (Signal.raise event origin) ∧
      ∀ k : UnitKey, k ≠ key → s.queuedSignals[k]? = none := by
  obtain ⟨-, -, next, absorbed, body, absorbs, concluded⟩ := microStep_ok ran
  obtain ⟨⟨event, origin, batch⟩, writes, cancelled, status, queued⟩ :=
    deliver_failure std failure (by exact unwritten) body
  simp only at batch writes cancelled status queued
  rw [unbatched, List.nil_append] at batch
  rw [unbatched, List.length_nil] at absorbs
  have same : absorbed = next := by
    rcases absorb_ok absorbs with same | ⟨_, _, _, _, sole, _⟩
    · exact same
    · rw [batch, List.drop_zero] at sole; cases sole
  subst same
  obtain ⟨notified, written, grouped, ⟨folded, ⟨told, wrote, rfl⟩, -, rfl⟩⟩ := conclude_ok concluded
  obtain ⟨_, fold, ended⟩ := folded.parts
  rw [cancelled, uncancelled] at fold
  cases fold
  rw [processEnd_running (status.trans running)] at ended
  cases ended
  rw [writes, unwritten, List.drop_nil, Proofs.Step.registered_notices.unwritten] at wrote
  cases wrote
  rw [writes, unwritten, queueReleases_nil, queueBatch_grouped_eq]
  refine ⟨batchKey unit grouped 0, event, origin, ?_, ?_⟩
  · simp [batch, queued, unsignalled]
  · intro k other
    simp only [batch, queued, unsignalled, List.zipIdx_cons, List.zipIdx_nil, List.foldl_cons, List.foldl_nil]
    rw [Std.ExtTreeMap.getElem?_insert]
    have : ¬ compare (batchKey unit grouped 0) k = .eq := fun eq => other (Std.LawfulEqCmp.eq_of_compare eq).symm
    simp [this]

/-! ## Admission: the domain gives `errorPathOutputs = .none` -/

/-- On the admitted `orderInvariant` domain an Error path carries no outputs: the option is the standards reading. -/
theorem std_of_admit {program : Program} (admitted : AdmissionRegistry.admit program = none)
    (invariant : program.options.branchSchedule = .orderInvariant) : program.options.errorPathOutputs = .none := by
  rw [Laws.AdmissionRegistry.standards_of_admit admitted invariant]
  rfl

/-- **`alone` on the admitted `orderInvariant` domain.** -/
theorem admitted_effectRaise_alone {ctx : Ctx} (admitted : AdmissionRegistry.admit ctx.program = none)
    (invariant : ctx.program.options.branchSchedule = .orderInvariant) {data : EffectInput}
    {code : String} {message : Option String} {patch : List (String × Value)}
    (failure : data.outcome = .businessFailure code message patch) {unit : UnitKey} {cause : Cause}
    {element : Option ElementId} {owner : ScopeOccurrenceId} {start s : State}
    (unsignalled : start.queuedSignals = ∅) (unbatched : start.batchSignals = []) (unwritten : start.writes = [])
    (uncancelled : start.draft.cancelled = []) (running : start.status = .running)
    (ran : microStep Registry.hooks ctx unit cause element owner (deliverEffectResult Registry.hooks ctx data) start = .ok s) :
    ∃ key event origin, s.queuedSignals[key]? = some (Signal.raise event origin) ∧
      ∀ k : UnitKey, k ≠ key → s.queuedSignals[k]? = none :=
  effectRaise_alone (std_of_admit admitted invariant) failure unsignalled unbatched unwritten uncancelled running ran

/-! ## C9: the application on reachable admitted witnesses -/

def parse (programText scenarioText : String) : Except String (Program × List Input) := do
  let program ← Codec.programFromJson (← Codec.parseStrict programText)
  let stimuli ← Run.stimuliFromJson (← Codec.parseStrict scenarioText)
  pure (program, stimuli.map (·.2.1))

/-- A fixture's effect result as `Step.step` opens it (`Step.onRunning`'s prefix, gate 2c's `openedOf`): the committed
state the first stimulus leaves, cleared for the input, its clock advanced, then the input's micro-step. Its context,
input, the micro-step's start and the state it leaves. -/
def opening (programText scenarioText : String) : Option (Ctx × EffectInput × State × State) :=
  match parse programText scenarioText with
  | .ok (program, [first, .effectResult data]) =>
    match Step.step Registry.hooks program none first with
    | .ok before =>
      let ctx := Laws.Step.inputCtx Registry.hooks program (some before) (.effectResult data)
      let cleared : State :=
        { before with journal := [], intents := [], transitions := ∅, offerRounds := ∅, outboxes := ∅, draft := {},
                      writes := [], completionBase := before.nextOrder }
      match advanceClock (inputHead (.effectResult data)).2.1 cleared with
      | .ok start =>
        match microStep Registry.hooks ctx (UnitKey.ofRoot .input) (.input (inputHead (.effectResult data)).1) none
            State.root (deliverEffectResult Registry.hooks ctx data) start with
        | .ok after => some (ctx, data, start, after)
        | .error _ => none
      | .error _ => none
    | .error _ => none
  | _ => none

theorem opening_ran {programText scenarioText : String} {ctx : Ctx} {data : EffectInput} {start after : State}
    (opened : opening programText scenarioText = some (ctx, data, start, after)) :
    microStep Registry.hooks ctx (UnitKey.ofRoot .input) (.input (inputHead (.effectResult data)).1) none State.root
      (deliverEffectResult Registry.hooks ctx data) start = .ok after := by
  unfold opening at opened
  dsimp only at opened
  repeat' split at opened
  all_goals (try cases opened)
  assumption

def runningB (s : State) : Bool := match s.status with | .running => true | _ => false
def failureB (data : EffectInput) : Bool := match data.outcome with | .businessFailure .. => true | _ => false
def invariantB (program : Program) : Bool := match program.options.branchSchedule with | .orderInvariant => true | _ => false

/-- The premises of `admitted_effectRaise_alone`, read off the opening. -/
def premisesB (ctx : Ctx) (data : EffectInput) (start : State) : Bool :=
  decide (AdmissionRegistry.admit ctx.program = none) && invariantB ctx.program && failureB data &&
    start.queuedSignals.isEmpty && start.batchSignals.isEmpty && start.writes.isEmpty && start.draft.cancelled.isEmpty &&
    runningB start

def checkB (programText scenarioText : String) : Bool :=
  match opening programText scenarioText with
  | some (ctx, data, start, _) => premisesB ctx data start
  | none => false

/-- The opening's state holds one queued signal, a raise. -/
def AloneAt (programText scenarioText : String) : Prop :=
  ∃ ctx data start after, opening programText scenarioText = some (ctx, data, start, after) ∧
    ∃ key event origin, after.queuedSignals[key]? = some (Signal.raise event origin) ∧
      ∀ k : UnitKey, k ≠ key → after.queuedSignals[k]? = none

/-- **The application**: an opening whose premises read true has its raise queued alone. -/
theorem opening_alone {programText scenarioText : String} (checked : checkB programText scenarioText = true) :
    AloneAt programText scenarioText := by
  unfold checkB at checked
  split at checked
  · rename_i ctx data start after opened
    refine ⟨ctx, data, start, after, opened, ?_⟩
    simp only [premisesB, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨⟨⟨⟨⟨admitted, invariant⟩, failure⟩, unsignalled⟩, unbatched⟩, unwritten⟩, uncancelled⟩, running⟩ := checked
    have invariant : ctx.program.options.branchSchedule = .orderInvariant := by
      unfold invariantB at invariant; split at invariant <;> simp_all
    have running : start.status = .running := by unfold runningB at running; split at running <;> simp_all
    unfold failureB at failure
    split at failure
    · rename_i code message patch outcome
      exact admitted_effectRaise_alone admitted invariant outcome (Std.ExtTreeMap.isEmpty_iff.mp unsignalled)
        (List.isEmpty_iff.mp unbatched) (List.isEmpty_iff.mp unwritten) (List.isEmpty_iff.mp uncancelled) running
        (opening_ran opened)
    · cases failure
  · cases checked

/-- `eff-err`: gate 2c's witness, admitted under `orderInvariant`, nothing held. -/
theorem effErr_checked : checkB (include_str "fixtures/eff-err.program.json") (include_str "fixtures/eff-err.scenario.json") = true := by
  native_decide

/-- `rel-bf-oi`: the same Error beside a User Task `U` held on `x` (a Data Input Association from an absent `x`), admitted
under `orderInvariant`: the held reader is there, and no release is queued. -/
theorem relBf_checked : checkB (include_str "fixtures/rel-bf-oi.program.json") (include_str "fixtures/rel-bf-oi.scenario.json") = true := by
  native_decide

theorem effErr_alone : AloneAt (include_str "fixtures/eff-err.program.json") (include_str "fixtures/eff-err.scenario.json") :=
  opening_alone effErr_checked
theorem relBf_alone : AloneAt (include_str "fixtures/rel-bf-oi.program.json") (include_str "fixtures/rel-bf-oi.scenario.json") :=
  opening_alone relBf_checked

/-- The held reader is really held at `rel-bf-oi`'s raise. -/
theorem relBf_held : (match opening (include_str "fixtures/rel-bf-oi.program.json") (include_str "fixtures/rel-bf-oi.scenario.json") with
    | some (_, _, _, after) => after.slots.heldMap.size
    | none => 0) = 1 := by native_decide

/-! ### Controls -/

def admitText (programText : String) : Option String :=
  match parse programText "{\"stimuli\":[]}" with
  | .ok (program, _) => AdmissionRegistry.admit program
  | .error e => some e

def kindOf : Signal → String
  | .raise .. => "raise" | .release _ => "release" | .complete .. => "complete" | .fire .. => "fire" | _ => "other"

/-- The queued signals the effect result's input micro-step leaves, as `Step.step` runs it (the opening's micro-step, for
any outcome). -/
def queuedAfter (programText scenarioText : String) : List String :=
  match parse programText scenarioText with
  | .ok (program, [first, .effectResult data]) =>
    match Step.step Registry.hooks program none first with
    | .ok before =>
      let ctx := Laws.Step.inputCtx Registry.hooks program (some before) (.effectResult data)
      let cleared : State :=
        { before with journal := [], intents := [], transitions := ∅, offerRounds := ∅, outboxes := ∅, draft := {},
                      writes := [], completionBase := before.nextOrder }
      match advanceClock (inputHead (.effectResult data)).2.1 cleared >>= microStep Registry.hooks ctx (UnitKey.ofRoot .input)
          (.input (inputHead (.effectResult data)).1) none State.root (deliverEffectResult Registry.hooks ctx data) with
      | .ok after => after.queuedSignals.toList.map (kindOf ·.2)
      | .error _ => ["failed"]
    | .error _ => ["start failed"]
  | _ => ["unparsed"]

/-- **The release witness (negative control)**: the second opinion's shape, a worker's success that its error definition
turns into a raise, its outputs writing `ctx`, which the held `U` reads. Under `declarationDepthFirst` (and JUEL) it is
admitted and the release is queued beside the raise: `alone` is false there, and the premises read false. Under
`orderInvariant` the same model is refused (`work.service.externalErrorDefinition.expression`: Simple Boolean reads no
error definition's expression), so the domain holds no such raise. -/
theorem control_release :
    queuedAfter (include_str "fixtures/rel-def-ddf.program.json") (include_str "fixtures/rel-def-ddf.scenario.json") = ["raise", "release"] ∧
    admitText (include_str "fixtures/rel-def-ddf.program.json") = none ∧
    checkB (include_str "fixtures/rel-def-ddf.program.json") (include_str "fixtures/rel-def-ddf.scenario.json") = false ∧
    admitText (include_str "fixtures/rel-def-oi.program.json") = some "work.service.externalErrorDefinition.expression" := by
  native_decide

/-- The `rel-bf-oi` opening with a write of `x` injected into the micro-step's start log: the micro-step that would carry
it queues U's release beside the raise, so `unwritten` is what keeps the raise alone, not the absence of a reader. -/
def injectedAfter : List String :=
  match opening (include_str "fixtures/rel-bf-oi.program.json") (include_str "fixtures/rel-bf-oi.scenario.json") with
  | some (ctx, data, start, _) =>
    let injected := { start with writes := [{ scope := State.root, name := "x", kind := .create }] }
    match microStep Registry.hooks ctx (UnitKey.ofRoot .input) (.input (inputHead (.effectResult data)).1) none State.root
        (deliverEffectResult Registry.hooks ctx data) injected with
    | .ok after => after.queuedSignals.toList.map (kindOf ·.2)
    | .error _ => ["failed"]
  | none => ["unopened"]

theorem control_injected : injectedAfter = ["raise", "release"] := by native_decide

end K5bCPH

#print axioms K5bCPH.raiseFrom_unwritten
#print axioms K5bCPH.deliver_failure
#print axioms K5bCPH.effectRaise_alone
#print axioms K5bCPH.admitted_effectRaise_alone
#print axioms K5bCPH.opening_alone
#print axioms K5bCPH.effErr_alone
#print axioms K5bCPH.relBf_alone
#print axioms K5bCPH.relBf_held
#print axioms K5bCPH.control_release
#print axioms K5bCPH.control_injected
