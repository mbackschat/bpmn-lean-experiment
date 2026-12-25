module

public import Caught
public import Kernel.Proofs.Concurrency.Tasks
import all Kernel.State
import all Kernel.State.Items
import all Kernel.State.Wait
import all Kernel.Hooks
import all Kernel.IL.Types
import all Kernel.IL.Reads
import all Kernel.IL.Footprint
import all Kernel.Laws.IL.Reads

/-! # Spike (K5b, pilot): what a catch Event's opening reads and writes, over any hooks -/

@[expose] public section

namespace K5bCaughtOver

open Kernel Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bOffered K5bHung K5bHosted K5bJobs
open Kernel.Laws.State hiding ordered HangsOn
open Kernel.Laws.Flow (WorkUnit Walked Visit Anchors ProgramCatching)
open Kernel.Proofs.Concurrency (CatchHook Announces)
open K5bCaught (Catching)

variable {hooks : Hooks} {ctx : Ctx} {s : State} {v : UnitKey}

/-- What `openCatch` reads and writes. -/
def catchCells (ctx : Ctx) (v : UnitKey) (owner : Element) (subscription : Subscription) (occurrence : Occurrence) (s : State) : Kernel.Proofs.Concurrency.Equal.Footprint where
  reads c := PickReads v (fun _ => False) occurrence.scope (armingNames ctx owner) c ∨ ReaderReads v occurrence.scope {} s c
  writes c := ItemWrites v occurrence (Announces ctx subscription) c

/-- The names an element's condition reads. -/
def conditionNames (ctx : Ctx) (id : ElementId) (name : String) : Prop :=
  ∃ trigger, (Kernel.subscription? ctx id).bind (·.trigger.condition?) = some trigger ∧ Laws.IL.Holds (expressionReads trigger.condition) name

/-- **The second half of Q3 for `openCatch`**, over any hooks that open a catch Event's item as `CatchHook` says. -/
theorem openCatch_held {occurrence : Occurrence} (hook : CatchHook hooks ctx) (edge : ctx.program.options.conditionalRetrigger = .edge)
    (unbound : ctx.program.boundary? occurrence.element = none) (unpriced : ctx.program.jobPrioritySource occurrence.element false = none)
    {owner : Element} {header : Header} {payload : EventPayload} {subscription : Subscription}
    (declared : ctx.program.element? occurrence.element = some owner) (typed : owner.event? = some (header, payload)) (catches : payload.catch? = some subscription)
    (own : Of v occurrence.id.ordinal) (stands : occurrence.scope ∈ s.scopeMap) (at_ : Catching v occurrence s) :
    Runs (Catching v occurrence) (lift (hooks.openCatch ctx subscription occurrence)) (catchCells ctx v owner subscription occurrence s) s ∧
      (∀ effect, Covers ctx owner ⟨occurrence.scope, occurrence.element⟩ effect → Told (conditionNames ctx) ctx.program v s effect (catchCells ctx v owner subscription occurrence s)) ∧
      ∀ bounded unit chain, Walked ctx.program unit (.enters owner) chain →
        Kernel.Proofs.Concurrency.Bridge.Sound ctx.program bounded (unit.account ctx.program) (openingEffect ctx owner ⟨occurrence.scope, occurrence.element⟩) := by
  obtain ⟨wait, opens, reads, announces⟩ := hook.opens subscription occurrence unpriced
  have names : ∀ name, Laws.IL.Holds (armingReads subscription.trigger) name → armingNames ctx owner name := fun name held => ⟨_, .caught typed catches, held⟩
  have identified := (Laws.IL.element?_header declared).symm
  have asked : Kernel.subscription? ctx occurrence.element = some subscription := by
    unfold Kernel.subscription?
    rw [unbound]
    simp only [declared, Option.bind_some, typed, catches]
    rfl
  refine ⟨?_, fun effect covers => ⟨fun c written => ?_, fun c read => ?_⟩, fun bounded unit chain walked => ?_⟩
  · refine (runs_picked (R := PickReads v (fun _ => False) occurrence.scope (armingNames ctx owner)) (pick := fun u => wait (u.evalContext ctx.program (u.ownScope occurrence.id occurrence.scope)))
      (g := fun kind u => .ok (u.openItem kind occurrence)) (F := fun _ => ⟨ReaderReads v occurrence.scope {} s, ItemWrites v occurrence (Announces ctx subscription)⟩) at_
      (fun u _ => ?_) (fun s' at' agree => ?_) fun kind waits => ⟨?_, fun _ _ _ e ran => by cases ran⟩).widen (fun c read => ?_) (fun c written => ?_) fun c written keyed => .inr (item_covers c written keyed)
    · rw [opens]
      cases wait (u.evalContext ctx.program (u.ownScope occurrence.id occurrence.scope)) <;> rfl
    · obtain ⟨same, inner⟩ := ownScope_framed (agree _ (.own (.owners own))) at_.framing fun c owned => agree c (.own owned)
      obtain ⟨variables, inside, alike⟩ := evalContext_sameAt (program := ctx.program) (eval_reads inner names agree)
      rw [same, inside, reads _ _ alike]
    · exact (openItem_at (s := s) (names := {}) kind at_.begun (announces _ _ waits) at_.unwaiting).weaken fun _ held => held.begun
    · rcases read with read | ⟨_, _, read⟩
      · exact .inl read
      · exact .inr read
    · obtain ⟨_, _, written⟩ := written
      exact written
  · cases written with
    | own owned => exact .own owned
    | scanned anchored element site opens hit =>
      obtain ⟨kind, suspended, announced, made⟩ := opens
      refine .opened (.inl (by rw [anchored]; exact own)) (fun detail waits => ?_) ⟨_, .wait site, by rw [element, identified]; exact covers.opens _ rfl⟩ (fun name minds at_ => ?_) hit
      · rw [made] at waits
        obtain ⟨signal, declares, address⟩ := announced _ (created_signal waits)
        refine ⟨.completes owner, signal, ⟨owner, Laws.IL.element?_mem declared, .caught typed catches declares⟩, address, fun id hangs => ?_⟩
        cases hangs with
        | wait _ => exact .inl (element.trans identified)
        | boundary other | arm other | start other | called other => rw [site] at other; cases other
      · obtain ⟨trigger, condition, holds⟩ := minds
        rw [element, asked, Option.bind_some] at condition
        exact covers.reads _ ⟨subscription, .caught typed catches, .inr ⟨trigger, condition, holds⟩⟩
  · rcases read with read | read
    · cases read with
      | own owned => exact .own owned
      | clock => exact .clock
      | scope above => exact .placed covers.places stands (.scope above)
      | binding above named =>
        obtain ⟨subscription, held, holds⟩ := named
        exact .binding covers.places stands above (covers.reads _ ⟨subscription, held, .inl holds⟩)
      | host no => exact no.elim
    · cases read with
      | own owned => exact .own owned
      | placed placed => exact .placed covers.places stands placed
      | suspension above => exact .placed covers.places stands (.calls above)
      | source read =>
        cases read with
        | clock => exact .clock
        | seen read => cases read with
          | scope above => exact .placed covers.places stands (.scope above)
          | binding _ held => simp [Laws.IL.Holds] at held
  · exact ⟨fun cell read => by
        obtain ⟨subscription, held, evaluated | ⟨trigger, condition, holds⟩⟩ := read
        · exact ⟨_, ⟨_, _, walked, .inr ⟨_, .inl (.evaluates held), rfl⟩⟩, evaluated⟩
        · refine ⟨_, ⟨_, _, walked, .inr ⟨_, .inl (.opens held condition), rfl⟩⟩, ?_⟩
          rw [edge]
          exact holds,
      fun _ written => written.elim, fun thing opened => by cases opened; exact ⟨owner, rfl, _, walked⟩, fun _ used => used.elim, fun _ ended => ended.elim, fun _ removes => removes.elim⟩

end K5bCaughtOver
