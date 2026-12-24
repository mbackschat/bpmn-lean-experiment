module

public import Returns
public import Scoped
import all Kernel.State
import all Kernel.State.Items
import all Kernel.State.Slots
import all Kernel.State.Busy
import all Kernel.Hooks
import all Kernel.Registry
import all Kernel.IL.Types
import all Kernel.IL.Types.Options
import all Kernel.IL.Footprint
import all Kernel.Laws.IL.Reads
import all Kernel.Laws.Flow.Walk
import all Kernel.Feature.MultiInstance
import all Kernel.Feature.Scopes
import Kernel.Laws.MultiInstance
import all Kernel.Feature.MultiInstance.Opening

/-! Scratch (K5b Q3, second half): the hooks of a loop's body. -/

@[expose] public section

namespace K5bLoops

open Kernel Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bOffered K5bWaking K5bQueues K5bLeaves K5bHosted K5bJobs K5bWrites K5bRaised K5bThrown K5bContests K5bCompleted K5bBegins K5bEnters K5bScoped
open Kernel.Laws.State hiding ordered HangsOn
open K5bAccuracy (Wired)
open Kernel.Laws.Flow (WorkUnit Walked Visit Region)
open Kernel.Feature.MultiInstance

local instance : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s : State} {v : UnitKey}

/-! ## An idle body completes -/

/-- What completing an idle body touches: it reads the loop's record and queues the body's own completion. -/
def bodyCells (id : OccurrenceId) : Kernel.Proofs.Concurrency.Equal.Footprint where
  reads c := c = .running ∨ c = .body id
  writes c := c = .running

theorem completeBody_runs (header : Header) (envelope : Envelope) (loop : MultiInstance) (occurrence : Occurrence) :
    Runs Any (lift (Registry.hooks.completeBody ctx header envelope loop occurrence)) (bodyCells occurrence.id) s := by
  rw [Laws.Registry.hooks_completeBody]
  have covers : ∀ c, (bodyCells occurrence.id).writes c → ¬ c.Scan → (bodyCells occurrence.id).reads c := fun _ written _ => .inl written
  have picked := runs_picked (Holds := Any) (R := fun c => c = .body occurrence.id)
    (f := completeBody ctx header envelope loop occurrence)
    (pick := fun u => match runOf? u occurrence.id with | none => .error (.semanticFailure .invariant "body-without-multi-instance") | some run => .ok run)
    (g := fun run u => .ok (finish ctx loop run u)) (F := fun _ => ⟨(· = .running), (· = .running)⟩) (s := s) trivial
    (fun u _ => by unfold completeBody; cases runOf? u occurrence.id <;> rfl)
    (fun s' _ agree => by
      have same := agree _ rfl
      simp only [Cell.Agree] at same
      simp only [runOf?, same])
    (fun run _ => (batched_run (batched_queue [_])).widen (fun _ => id) (fun _ => id) fun _ written _ => written)
  exact picked.widen (fun _ read => read.elim .inr fun ⟨_, _, read⟩ => .inl read) (fun _ ⟨_, _, written⟩ => written) covers

theorem body_told {effect : Effect} {id : OccurrenceId} {x : ScopeOccurrenceId} (idle : ByIdle v) (ends : Ending s effect id x)
    (within : ∀ run : MultiInstanceRecord, s.slots.multiInstanceMap[id]? = some run → run.scope = x) : Told (conditionReads ctx) ctx.program v s effect (bodyCells id) where
  writes c written := by cases written; exact .own .running
  reads c read := by
    rcases read with rfl | rfl
    · exact .own .running
    · exact .leaving ends idle (.body within)

/-- The effect of an idle check that ends a loop: it goes on with the loop's occurrence and places its work there. -/
def idlingEffect (id : OccurrenceId) (element : ElementId) : Effect :=
  { K5bQueues.placing (· = ⟨id.scope, element⟩) with acts := (· = id) }

/-- **The second half of Q3 for `completeBody`**, run by the idle check of the body's scope occurrence. It only queues the body's completion,
so every account covers it. -/
theorem completeBody_held (header : Header) (envelope : Envelope) (loop : MultiInstance) (occurrence : Occurrence) (element : ElementId) (idle : ByIdle v)
    (stands : ∃ record, s.occurrenceMap[occurrence.id]? = some record) {x : ScopeOccurrenceId} (owned : ∃ entry, s.scopeMap[x]? = some entry ∧ entry.occurrence = some occurrence.id)
    (within : ∀ run : MultiInstanceRecord, s.slots.multiInstanceMap[occurrence.id]? = some run → run.scope = x) :
    Runs Any (lift (Registry.hooks.completeBody ctx header envelope loop occurrence)) (bodyCells occurrence.id) s ∧
      Told (conditionReads ctx) ctx.program v s (idlingEffect occurrence.id element) (bodyCells occurrence.id) ∧
      ∀ bounded (unit : WorkUnit), Kernel.Proofs.Concurrency.Bridge.Sound ctx.program bounded (unit.account ctx.program) (idlingEffect occurrence.id element) :=
  ⟨completeBody_runs header envelope loop occurrence, body_told idle ⟨rfl, stands, ⟨_, rfl, rfl⟩, owned⟩ within, fun _ _ =>
    ⟨fun _ no => no.elim, fun _ no => no.elim, fun _ no => no.elim, fun _ no => no.elim, fun _ no => no.elim, fun _ no => no.elim⟩⟩

/-! ## A body is entered -/

/-- A loop's begin is charged with every name: its count, its collection and its condition are evaluated then or later. -/
theorem begins_all {owner : Element} {loop : MultiInstance} (loops : (owner.envelope?).bind (·.multiInstance) = some loop) : (beginReads ctx.program owner).all = true := by
  cases found : owner.envelope? with
  | none => rw [found] at loops; cases loops
  | some envelope =>
    rw [found] at loops
    simp only [Option.bind_some] at loops
    simp [beginReads, found, loops, NameSet.union]

/-- What it reads decides the whole context there. -/
theorem context_seen {names : NameSet} (all : names.all = true) {x : ScopeOccurrenceId} {s' : State} (agree : ∀ c, EvalAt x names c → c.Agree s s') :
    s'.evalContext ctx.program x = s.evalContext ctx.program x := by
  obtain ⟨variables, same, alike⟩ := evalContext_sameAt (program := ctx.program) agree
  rw [same]
  cases alike.every all
  rfl

theorem recordOwned_nil (u : State) (occurrence : Occurrence) : u.recordOwned occurrence [] = u := by
  have none_ : ∀ target source, State.entryFacts target source ∅ (Variables.ofBindings []).toList = [] := fun _ _ => by simp [Variables.ofBindings, State.entryFacts]
  simp only [State.recordOwned, none_, State.recordWrites, List.append_nil]

/-- Whether the entry waits for what the loop reads: where it does, the occurrence is held. -/
def waits (ctx : Ctx) (loop : MultiInstance) (occurrence : Occurrence) (u : State) : Option (List (String × Value)) :=
  match entryRead ctx loop u occurrence.scope with
  | .ok none => none
  | _ => some []

/-- **The second half of Q3 for `enterBody`.** A loop's entry reads what its begin is charged with and enters or holds as a Scope's does. -/
theorem enterBody_held {occurrence : Occurrence} {owner : Element} {header : Header} {envelope : Envelope} {loop : MultiInstance}
    (declared : ctx.program.element? occurrence.element = some owner) (loops : (owner.envelope?).bind (·.multiInstance) = some loop)
    (at_ : Entry ctx v occurrence s) (stands : occurrence.scope ∈ s.scopeMap) :
    Runs (Entry ctx v occurrence) (Registry.hooks.enterBody ctx header envelope loop occurrence) (entryCells header.id occurrence (beginReads ctx.program owner) v false s) s ∧
      (∀ effect, Entered ctx owner ⟨occurrence.scope, occurrence.element⟩ effect → Mine ctx.program v s effect occurrence.id →
        Told (conditionReads ctx) ctx.program v s effect (entryCells header.id occurrence (beginReads ctx.program owner) v false s)) ∧
      ∀ bounded unit chain, Walked ctx.program unit (.enters owner) chain →
        Kernel.Proofs.Concurrency.Bridge.Sound ctx.program bounded (unit.account ctx.program) (enteringEffect ctx owner occurrence false) := by
  refine ⟨?_, fun effect covers mine => entry_told at_ declared stands covers mine _, fun _ _ _ walked => entering_sound walked⟩
  rw [Laws.Registry.hooks_enterBody]
  refine (Runs.next (Then := Entry ctx v occurrence) (g := scoping header occurrence none) entry_covers
    (runs_answer entry_covers (q := waits ctx loop occurrence) fun s' _ agree => ?_) at_ (fun t inputs ran => ?_) fun s' t _ held _ ran => ?_).map id fun u => ?_
  · have context := context_seen (ctx := ctx) (begins_all (ctx := ctx) loops) fun c read => agree c (.inl (.evaluated read))
    unfold waits
    rw [Laws.MultiInstance.entryRead_congr context]
  · cases ran; exact scoping_runs at_ _
  · cases ran; exact held
  · unfold enterBody andThen waits
    dsimp only
    cases entryRead ctx loop u occurrence.scope with
    | error => simp only [scoping, recordOwned_nil]; rfl
    | ok answer => cases answer <;> (simp only [scoping, recordOwned_nil, Feature.Scopes.heldStart]; rfl)

end K5bLoops

#print axioms K5bLoops.completeBody_held
#print axioms K5bLoops.enterBody_held
