module

public import Jobs
import all Kernel.State
import all Kernel.State.Items
import all Kernel.State.Wait
import all Kernel.Hooks
import all Kernel.IL.Types
import all Kernel.IL.Reads
import all Kernel.Laws.IL.Reads
import all Kernel.Feature.Subscriptions
import all Kernel.Feature.Subscriptions.Conditions

/-! Scratch (K5b Q3, second half): the hooks of a catch Event's begin, `openCatch` and `behaveCatch`.

A catch Event waits on its own occurrence, which its begin has just made (no catch begins on an older reservation), so what it opens
and evaluates is the unit's own. -/

@[expose] public section

namespace K5bCaught

open Kernel Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bOffered K5bWaking K5bQueues K5bLeaves K5bOpens K5bHung K5bHosted K5bJobs
open Kernel.Laws.State hiding ordered HangsOn
open Kernel.Laws.IL (SameAt)
open Kernel.Laws.Flow (WorkUnit Walked Visit Anchors ProgramCatching)
open Kernel.Feature.Subscriptions
open K5bAccuracy (Wired)

local instance : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s : State} {v : UnitKey}

/-- The begin of a catch Event before it opens its item: its occurrence stands, waits for nothing, and owns no frame but its own entry's. -/
structure Catching (v : UnitKey) (occurrence : Occurrence) (s : State) : Prop where
  begun : Begun occurrence v s
  framing : Framing occurrence v s
  unwaiting : ∀ index, s.openItems[(⟨occurrence.id, .wait, .fresh v index⟩ : ItemKey)]? = none

def catchArming (ctx : Ctx) (occurrence : Occurrence) (s : State) : Arming :=
  { values := s.evalContext ctx.program (s.ownScope occurrence.id occurrence.scope), jobPriority := ctx.program.jobPrioritySource occurrence.element false }

/-- What the catch waits for. -/
def catchWait (ctx : Ctx) (subscription : Subscription) (occurrence : Occurrence) (s : State) : Except Failure OpenKind :=
  (waitKind ctx (catchArming ctx occurrence s) subscription).bind fun found => match found with
    | some kind => .ok kind
    | none => .error (.unsupported "event-catch-error")

theorem openCatch_picks (subscription : Subscription) (occurrence : Occurrence) (u : State) :
    openCatch ctx subscription occurrence u = (catchWait ctx subscription occurrence u).bind fun kind => .ok (u.openItem kind occurrence) := by
  unfold openCatch catchWait
  show (waitKind ctx (catchArming ctx occurrence u) subscription >>= _) = _
  cases waitKind ctx (catchArming ctx occurrence u) subscription with
  | error => rfl
  | ok found => cases found <;> rfl

theorem catchWait_waits {subscription : Subscription} {occurrence : Occurrence} {kind : OpenKind} (waits : catchWait ctx subscription occurrence s = .ok kind) :
    ∃ arming, waitKind ctx arming subscription = .ok (some kind) := by
  unfold catchWait at waits
  refine ⟨catchArming ctx occurrence s, ?_⟩
  cases made : waitKind ctx (catchArming ctx occurrence s) subscription with
  | error => rw [made] at waits; cases waits
  | ok found => cases found with
    | none => rw [made] at waits; cases waits
    | some => rw [made] at waits; cases waits; rfl

/-- What `openCatch` reads and writes. -/
def catchCells (ctx : Ctx) (v : UnitKey) (owner : Element) (subscription : Subscription) (occurrence : Occurrence) (s : State) : Kernel.Proofs.Concurrency.Equal.Footprint where
  reads c := PickReads v (fun _ => False) occurrence.scope (armingNames ctx owner) c ∨ ∃ kind, catchWait ctx subscription occurrence s = .ok kind ∧ ReaderReads v occurrence.scope {} s c
  writes c := ∃ kind, catchWait ctx subscription occurrence s = .ok kind ∧ ItemWrites v occurrence (· = kind) c

/-- A catch Event's item, told as an opening of its element. -/
theorem catch_of (wired : Wired ctx) {occurrence : Occurrence} {owner : Element} {header : Header} {payload : EventPayload} {subscription : Subscription}
    (declared : ctx.program.element? occurrence.element = some owner) (typed : owner.event? = some (header, payload)) (catches : payload.catch? = some subscription) (pick : Pick)
    (picks : ∀ s kind released, pick s = .ok (some (kind, released)) → ∃ arming, waitKind ctx arming subscription = .ok (some kind)) :
    Subscribes ctx owner ⟨occurrence.element, occurrence.scope, .wait, pick⟩ subscription (.completes owner) where
  held := .caught typed catches
  declared := by
    unfold Kernel.subscription?
    rw [wired.admits.unbound _ (by rw [declared]; rfl)]
    simp only [declared, Option.bind_some, typed, catches]
    rfl
  catching picks holds := ⟨owner, Laws.IL.element?_mem declared, .caught typed catches holds⟩
  hangs item element site := by
    have := HangsOn.wait (program := ctx.program) site
    rwa [element, ← Laws.IL.element?_header declared] at this
  anchors item element site id hangs := by
    cases hangs with
    | wait _ => exact .inl (element.trans (Laws.IL.element?_header declared).symm)
    | boundary at_ | arm at_ | start at_ | called at_ => rw [site] at at_; cases at_
  picks := picks

/-- **The second half of Q3 for `openCatch`.** -/
theorem openCatch_held (wired : Wired ctx) {occurrence : Occurrence} {owner : Element} {header : Header} {payload : EventPayload} {subscription : Subscription}
    (declared : ctx.program.element? occurrence.element = some owner) (typed : owner.event? = some (header, payload)) (catches : payload.catch? = some subscription)
    (own : Of v occurrence.id.ordinal) (stands : occurrence.scope ∈ s.scopeMap) (at_ : Catching v occurrence s) :
    Runs (Catching v occurrence) (lift (Registry.hooks.openCatch ctx subscription occurrence)) (catchCells ctx v owner subscription occurrence s) s ∧
      (∀ effect, Covers ctx owner ⟨occurrence.scope, occurrence.element⟩ effect → Told (conditionReads ctx) ctx.program v s effect (catchCells ctx v owner subscription occurrence s)) ∧
      ∀ bounded unit chain, Walked ctx.program unit (.enters owner) chain →
        Kernel.Proofs.Concurrency.Bridge.Sound ctx.program bounded (unit.account ctx.program) (openingEffect ctx owner ⟨occurrence.scope, occurrence.element⟩) := by
  have names : ∀ name, Laws.IL.Holds (armingReads subscription.trigger) name → armingNames ctx owner name := fun name held => ⟨_, .caught typed catches, held⟩
  refine ⟨?_, fun effect covers => ⟨fun c written => ?_, fun c read => ?_⟩, fun bounded unit chain walked => opening_sound wired walked⟩
  · refine runs_picked (g := fun kind u => .ok (u.openItem kind occurrence)) (F := fun kind => ⟨ReaderReads v occurrence.scope {} s, ItemWrites v occurrence (· = kind)⟩) at_
      (fun u _ => by rw [Laws.Registry.hooks_openCatch]; exact openCatch_picks ..) (fun s' at' agree => ?_) fun kind _ => ⟨?_, fun _ _ _ e ran => by cases ran⟩
    · obtain ⟨same, inner⟩ := ownScope_framed (agree _ (.own (.owners own))) at_.framing fun c owned => agree c (.own owned)
      unfold catchWait catchArming
      rw [same, K5bPriced.unpriced wired.stage.admitted, armed_alike wired inner inner names agree]
    · exact (openItem_at (s := s) (names := {}) own kind at_.begun (kinds := (· = kind)) rfl at_.unwaiting).weaken fun _ held => held.begun
  · obtain ⟨kind, waits, written⟩ := written
    obtain ⟨arming, waited⟩ := catchWait_waits waits
    cases written with
    | own owned => exact .own owned
    | scanned anchored element site opens hit =>
      obtain ⟨_, suspended, rfl, made⟩ := opens
      exact (catch_of wired declared typed catches (fun _ => .ok none) fun _ _ _ picked => by cases picked).wrote covers waited (by rw [anchored]; exact own) element site made hit
  · rcases read with read | ⟨kind, -, read⟩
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

end K5bCaught

#print axioms K5bCaught.openCatch_held
