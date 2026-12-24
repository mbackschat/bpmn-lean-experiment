module

public import Enters
public import Disarms
import all Kernel.State
import all Kernel.State.Items
import all Kernel.State.Wait
import all Kernel.Hooks
import all Kernel.IL.Types
import all Kernel.IL.Reads
import all Kernel.IL.Footprint
import all Kernel.Laws.IL.Reads
import all Kernel.Feature.Scopes

/-! Scratch (K5b Q3, second half): `enterSubProcess`, for a Sub-Process or Transaction a token begins. -/

@[expose] public section

namespace K5bScoped

open Kernel Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bOffered K5bWaking K5bWrites K5bLeaves K5bOpens K5bHosted K5bJobs K5bBegins K5bEnters K5bQueues
open Kernel.Laws.State hiding ordered HangsOn
open Kernel.Laws.Flow (WorkUnit Walked Visit VisitRun)
open K5bAccuracy (Wired)

local instance : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t : State} {v : UnitKey}

/-- What the entry goes on with once its inputs are evaluated: it holds the occurrence, and cancels the reservation `inner` of its
start, or enters its scope occurrence. -/
def scoping (header : Header) (occurrence : Occurrence) (inner : Option OccurrenceId) : Option (List (String × Value)) → State → Except Failure (State × Option ScopeOccurrenceId)
  | none, u => .ok (Feature.Scopes.heldStart occurrence inner u, none)
  | some locals, u =>
    let entered := (u.recordOwned occurrence locals).enterScope header.id occurrence.scope locals (some occurrence.id)
    .ok (entered.1, some entered.2)

/-- What the inputs of a Scope read it reads as it begins. -/
theorem scope_begins {program : Program} {owner : Element} {header : Header} {payload : ScopePayload} (typed : owner.scope? = some (header, payload))
    {left right : List (String × Value)} (same : Laws.IL.SameAt (beginReads program owner) left right) : Laws.IL.SameAt (mappingReads payload.envelope.inputs) left right := by
  have envelope : owner.envelope? = some payload.envelope := by cases owner <;> simp_all [Element.scope?, Element.envelope?]
  have read := Laws.IL.SameAt.left same
  simp only [envelope, Option.map_some, Option.getD_some] at read
  exact Laws.IL.SameAt.left read

/-- A signal queued writes the running micro-step's part alone. -/
theorem signal_runs {Holds : State → Prop} (signal : Signal) : Runs Holds (fun u => .ok (u.signal signal, ())) (queueCells fun _ => False) t :=
  (Posts.runs_at (f := fun u => .ok (u.signal signal)) (R := fun _ => False) (pick := fun _ => .ok (·.signal signal))
    ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ _ made => by cases made; exact batched_signal signal⟩ Holds t).map id fun _ => rfl

theorem holding_runs {occurrence : Occurrence} (at_ : Entry ctx v occurrence s) (inner : Option OccurrenceId) :
    Runs (Entry ctx v occurrence) (fun u => .ok (Feature.Scopes.heldStart occurrence inner u, ())) ⟨KeepReads occurrence v, KeepWrites occurrence v⟩ s := by
  cases inner with
  | none => exact keep_runs at_
  | some reserved =>
    have covers : ∀ c, KeepWrites occurrence v c → ¬ c.Scan → KeepReads occurrence v c := fun c written keyed => by
      cases written with
      | running => exact .running
      | idled => exact .idled
      | held => exact .held
      | scanned => exact absurd trivial keyed
    refine (Runs.next (Then := Any) (g := fun _ u => .ok (u.signal (.cancel reserved), ())) covers (keep_runs at_) at_ (fun t _ _ => ?_) fun _ _ _ _ _ _ => trivial).map id fun _ => rfl
    exact (signal_runs (.cancel reserved)).widen (fun c read => by rcases read with rfl | no; exact .running; exact no.elim) (fun c written => by cases (show c = .running from written); exact .running) covers

theorem scoping_runs {header : Header} {occurrence : Occurrence} {inner : Option OccurrenceId} {names : NameSet} (at_ : Entry ctx v occurrence s) (inputs : Option (List (String × Value))) :
    Runs (Entry ctx v occurrence) (scoping header occurrence inner inputs) (entryCells header.id occurrence names v false s) s := by
  cases inputs with
  | none =>
    exact ((holding_runs at_ inner).widen (G := entryCells header.id occurrence names v false s) (fun _ read => .inr (.inl read)) (fun _ written => .inr (.inl written)) entry_covers).map
      (fun _ => none) fun _ => rfl
  | some locals =>
    have one := ((owned_runs (s := s) header.id occurrence names locals false).widen (G := entryCells header.id occurrence names v false s) (fun _ => .inl) (fun _ => .inl) entry_covers)
    have two : Runs (Entry ctx v occurrence) (fun u => .ok ((u.recordOwned occurrence locals).enterScope header.id occurrence.scope locals (some occurrence.id) false))
        (entryCells header.id occurrence names v false s) s :=
      ⟨fun s' _ agree => one.located s' trivial agree, fun s' _ agree => one.fails s' trivial agree⟩
    exact two.map some fun _ => rfl

/-- What an entry touches is told, whether it enters or holds. -/
theorem entry_told {occurrence : Occurrence} {owner : Element} {effect : Effect} (at_ : Entry ctx v occurrence s) (declared : ctx.program.element? occurrence.element = some owner)
    (stands : occurrence.scope ∈ s.scopeMap) (covers : Entered ctx owner ⟨occurrence.scope, occurrence.element⟩ effect) (mine : Mine ctx.program v s effect occurrence.id) (name : ElementId) :
    Told (conditionReads ctx) ctx.program v s effect (entryCells name occurrence (beginReads ctx.program owner) v false s) where
  writes c written := by
    rcases written with entered | kept | ⟨no, _⟩
    · exact (frame_told at_.formed at_.issuing stands covers mine _).writes c entered
    · exact (keep_told at_ declared stands covers mine).writes c kept
    · cases no
  reads c read := by
    rcases read with frame | kept | own | ⟨no, _⟩
    · exact (frame_told at_.formed at_.issuing stands covers mine _).reads c frame
    · exact (keep_told at_ declared stands covers mine).reads c kept
    · exact .own own
    · cases no

theorem enter_eq (header : Header) (payload : ScopePayload) (occurrence : Occurrence) (inner : Option OccurrenceId) (u : State) :
    Feature.Scopes.enter ctx header payload occurrence (.ok (Feature.Scopes.heldStart occurrence inner u, none)) u =
      andThen (fun u => (ctx.evaluateMappings (u.evalContext ctx.program occurrence.scope) payload.envelope.inputs).map fun answer => (u, answer)) (scoping header occurrence inner) u := by
  unfold andThen Feature.Scopes.enter
  cases found : ctx.evaluateMappings (u.evalContext ctx.program occurrence.scope) payload.envelope.inputs with
  | error => simp [bind, Except.bind, Except.map, found]
  | ok inputs => cases inputs <;> simp [bind, Except.bind, Except.map, found, scoping]

/-- Evaluating a Scope's inputs, then entering or holding it. -/
theorem enter_runs (wired : Wired ctx) (inner : Option OccurrenceId) {occurrence : Occurrence} {owner : Element} {header : Header} {payload : ScopePayload} (typed : owner.scope? = some (header, payload))
    (at_ : Entry ctx v occurrence s) :
    Runs (Entry ctx v occurrence) (fun u => Feature.Scopes.enter ctx header payload occurrence (.ok (Feature.Scopes.heldStart occurrence inner u, none)) u)
      (entryCells header.id occurrence (beginReads ctx.program owner) v false s) s := by
  refine (Runs.next (Then := Entry ctx v occurrence) (g := scoping header occurrence inner) entry_covers
    (runs_question entry_covers fun t' _ agree => (mapped_seen wired.declared (mappings := payload.envelope.inputs) (fun c read => agree c (.inl (.evaluated read))) (scope_begins typed)).1) at_
    (fun t inputs ran => ?_) fun s' t _ held _ ran => ?_).map id fun u => ?_
  · cases picked : ctx.evaluateMappings (s.evalContext ctx.program occurrence.scope) payload.envelope.inputs with
    | error => rw [picked] at ran; cases ran
    | ok => rw [picked] at ran; cases ran; exact scoping_runs at_ inputs
  · cases picked : ctx.evaluateMappings (s'.evalContext ctx.program occurrence.scope) payload.envelope.inputs with
    | error => rw [picked] at ran; cases ran
    | ok => rw [picked] at ran; cases ran; exact held
  · rw [enter_eq]
    cases andThen (fun u => (ctx.evaluateMappings (u.evalContext ctx.program occurrence.scope) payload.envelope.inputs).map fun answer => (u, answer)) (scoping header occurrence inner) u <;> rfl

/-- **The second half of Q3 for `enterSubProcess`, where a token begins the Scope.** -/
theorem enterScope_held (wired : Wired ctx) {occurrence : Occurrence} {owner : Element} {header : Header} {payload : ScopePayload} {entry : ScopeEntry}
    (declared : ctx.program.element? occurrence.element = some owner) (typed : owner.scope? = some (header, payload)) (plain : payload.kind.start? = none)
    (at_ : Entry ctx v occurrence s) (stands : occurrence.scope ∈ s.scopeMap) :
    Runs (Entry ctx v occurrence) (Registry.hooks.enterSubProcess ctx header payload occurrence entry) (entryCells header.id occurrence (beginReads ctx.program owner) v false s) s ∧
      (∀ effect, Entered ctx owner ⟨occurrence.scope, occurrence.element⟩ effect → Mine ctx.program v s effect occurrence.id →
        Told (conditionReads ctx) ctx.program v s effect (entryCells header.id occurrence (beginReads ctx.program owner) v false s)) ∧
      ∀ bounded unit chain, Walked ctx.program unit (.enters owner) chain →
        Kernel.Proofs.Concurrency.Bridge.Sound ctx.program bounded (unit.account ctx.program) (enteringEffect ctx owner occurrence false) := by
  refine ⟨(enter_runs wired none typed at_).map id fun u => ?_, fun effect covers mine => entry_told at_ declared stands covers mine _, fun _ _ _ walked => entering_sound walked⟩
  rw [Laws.Registry.hooks_enterSubProcess]
  have same : Feature.Scopes.enterSubProcess ctx header payload occurrence entry u = Feature.Scopes.enter ctx header payload occurrence (.ok (u.hold occurrence, none)) u := by
    unfold Feature.Scopes.enterSubProcess
    cases kind : payload.kind with
    | embedded => rfl
    | transaction => rfl
    | eventSubProcess => simp [kind, ScopeKind.start?] at plain
  rw [same]
  show Feature.Scopes.enter ctx header payload occurrence (.ok (u.hold occurrence, none)) u = (Feature.Scopes.enter ctx header payload occurrence (.ok (u.hold occurrence, none)) u).map _
  cases Feature.Scopes.enter ctx header payload occurrence (.ok (u.hold occurrence, none)) u <;> rfl

end K5bScoped

#print axioms K5bScoped.enterScope_held
