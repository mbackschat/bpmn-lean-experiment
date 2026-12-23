module

public import Kernel.Laws.IL.Reads
public import Kernel.Laws.Hooks
public import Kernel.Laws.State
public import Kernel.Laws.State.Slots
public import Kernel.Laws.Work
public import Kernel.Laws.Step.Stale
public import Kernel.Laws.Listeners
import all Kernel.Feature.Listeners
import all Kernel.Step
import all Kernel.Step.Stale
import all Kernel.State
import all Kernel.State.Slots
import all Kernel.Hooks
import all Kernel.Feature.Work
import all Kernel.Laws.IL.Reads

/-! Spike: lemmas the footprint draft added to the law modules, kept here until each returns to its owner. -/

@[expose] public section

open Kernel
open Kernel.Laws.IL (SameAt)
open Kernel.Laws.Hooks (Declared)
variable {ctx : Ctx}

/-! From `Kernel/Laws/IL/Reads.lean`. -/
namespace Kernel.Laws.IL

theorem holds_iff {names : NameSet} {name : String} : Holds names name ↔ names.all = true ∨ name ∈ names.names := .rfl

end Kernel.Laws.IL

/-! From `Kernel/Laws/Hooks.lean`. -/
namespace Kernel.Laws.Hooks

theorem requireMappings_nil {ctx : Ctx} {context : EvalContext} : ctx.requireMappings context [] = .ok (lastWrites []) := by rfl

theorem sameAt_append {names : NameSet} {a b c d : List (String × Value)} (front : SameAt names a b) (back : SameAt names c d) :
    SameAt names (a ++ c) (b ++ d) :=
  ⟨fun every => by rw [front.every every, back.every every],
    fun name held => by rw [List.find?_append, List.find?_append, front.named name held, back.named name held]⟩

/-- **Mappings read alike** where every context they read differs from another only in variables that agree at the
names their sources name. -/
theorem evaluateMappingsWith_reads (declared : Declared ctx) {mappings : List Mapping}
    {reads reads' : List (String × Value) → EvalContext}
    (same : ∀ made, reads' made = { reads made with variables := (reads' made).variables } ∧
      SameAt (mappingReads mappings) (reads made).variables (reads' made).variables) :
    ctx.evaluateMappingsWith reads' mappings = ctx.evaluateMappingsWith reads mappings := by
  unfold Ctx.evaluateMappingsWith
  rw [foldlM_congr fun mapping inside made => ?_]
  obtain ⟨made, available⟩ := made
  have source : ctx.evaluateSource (reads' made) mapping.source = ctx.evaluateSource (reads made) mapping.source := by
    rw [(same made).1]
    exact evaluateSource_reads declared ((same made).2.mapping inside)
  dsimp only
  rw [source]

/-- **Outputs read from a frame with nothing installed read alike** where the frame's own variables and the chain they
are written into agree at the names the outputs' sources name. -/
theorem requireMappingsWith_outputReads (declared : Declared ctx) {mappings : List Mapping} {nowMs : Nat}
    {own own' outer outer' : List (String × Value)} (sameOwn : SameAt (mappingReads mappings) own own')
    (sameOuter : SameAt (mappingReads mappings) outer outer') :
    ctx.requireMappingsWith (ctx.outputReads nowMs own' [] outer') mappings =
      ctx.requireMappingsWith (ctx.outputReads nowMs own [] outer) mappings := by
  unfold Ctx.requireMappingsWith
  rw [evaluateMappingsWith_reads declared fun made => ?_]
  unfold Ctx.outputReads
  cases ctx.program.options.outputContext with
  | submission => exact ⟨rfl, sameAt_append (sameAt_append (SameAt.refl _ _) sameOwn) sameOuter⟩
  | activityScope =>
    exact ⟨rfl, sameAt_append (sameAt_append (sameAt_append (sameAt_append (SameAt.refl _ _) sameOwn) (SameAt.refl _ _))
      (SameAt.refl _ _)) sameOuter⟩

end Kernel.Laws.Hooks

/-! From `Kernel/Laws/State.lean`. -/
namespace Kernel.Laws.State

theorem stands_congr {state other : State} {id : ScopeOccurrenceId} (same : other.scopeMap[id]? = state.scopeMap[id]?) : other.stands id = state.stands id := by
  simp only [State.stands, State.scopeOf?, same]

end Kernel.Laws.State

/-! From `Kernel/Laws/State/Slots.lean`. -/
namespace Kernel.Laws.State

theorem holdersMark_def (holders : Holders) (key : RunKey) (contexts : List ScopeOccurrenceId) :
    holdersMark holders key contexts =
      contexts.foldl (fun holders context => holders.insert context ((holders.getD context ∅).insert key ())) holders := by
  unfold holdersMark; rfl

theorem holdersUnmark_def (holders : Holders) (key : RunKey) (contexts : List ScopeOccurrenceId) :
    holdersUnmark holders key contexts = contexts.foldl (fun holders context =>
      let rest := (holders.getD context ∅).erase key
      if rest.isEmpty then holders.erase context else holders.insert context rest) holders := by
  unfold holdersUnmark; rfl

end Kernel.Laws.State

/-! From `Kernel/Laws/Work.lean`. -/
namespace Kernel.Laws.Work

/-- An Event without inputs that enters no frame is entered by nothing. -/
theorem enterEvent_unframed {ctx : Ctx} {header : Header} {payload : EventPayload} {occurrence : Occurrence} {state : State}
    (unframed : payload.envelope.inputs = [] ∧ ctx.program.framesElement (.event header payload) = false) :
    Feature.Work.enterEvent ctx header payload occurrence state = .ok state := by
  simp [Feature.Work.enterEvent, Laws.Hooks.requireMappings_nil, Laws.Hooks.lastWrites_eq, Laws.State.keyed_eq.1, Feature.Work.enterInputs, unframed.1, unframed.2, bind, Except.bind]

end Kernel.Laws.Work

/-! From `Kernel/Laws/Step/Stale.lean`. -/
namespace Kernel.Laws.Step

open Kernel.Step

/-- What `writeAheadOfEnd` reads of a queued signal's work, its `ends`, reads at most the occurrence a completion names
and consults no hook. -/
theorem signalWork_ends_congr (hooks : Hooks) (ctx : Ctx) {s s' : State} (signal : Signal)
    (record : ∀ occurrence leave outputs rule, signal = .complete occurrence leave outputs rule →
      s'.occurrence? occurrence = s.occurrence? occurrence) :
    (signalWork hooks ctx signal).ends s' = (signalWork hooks ctx signal).ends s := by
  cases signal <;> simp only [signalWork]
  case complete occurrence leave outputs rule => rw [record occurrence leave outputs rule rfl]

end Kernel.Laws.Step

/-! From `Kernel/Laws/Listeners.lean`. -/
namespace Kernel.Laws.Listeners

/-- A process that declares no end listener runs none at its root as its instance ends: `Step.processEnd`'s silence, the
premise of the proofs that rest on today's admission (D9, `Laws.AdmissionRegistry.rootSilent_of_admit`). -/
theorem rootEnd_silent {ctx : Ctx} {hooks : Feature.Listeners.ListenersHooks} {cancelled : Bool} {state : State}
    (none : ∀ listener ∈ ctx.program.listeners, listener.event ≠ some "end") :
    Feature.Listeners.processListen hooks ctx (.end cancelled) State.root state = .ok state := by
  have empty : ctx.program.listeners.filter (·.event == some "end") = [] :=
    List.filter_eq_nil_iff.mpr fun listener member => by simpa using none listener member
  simp only [Feature.Listeners.processListen, beq_self_eq_true, ite_true, Feature.Listeners.listenProcess, empty,
    Feature.Listeners.runAt]
  rfl


end Kernel.Laws.Listeners
