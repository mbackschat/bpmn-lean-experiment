module

public import Kernel.Proofs.Concurrency.EqualSound
public import Kernel.Laws.Registry
import all Kernel.State
import all Kernel.Feature.Flow

/-! # Spike: one `HookSound` clause filled end to end, a Link throw's arrival

`Feature.Flow.arriveLink` queues its occurrence's completion, on the flows of the one catching Link of its name or on its
own: it reads and writes only the running micro-step's batch, which its unit owns, and places its work at its own
element. Nothing executable imports this module. -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal

open Kernel Kernel.Laws.Flow Kernel.Proofs.Concurrency.Bridge

/-- The completion a Link throw's arrival queues, read off the program alone. -/
def linkSignal (ctx : Ctx) (header : Header) (payload : EventPayload) (occurrence : Occurrence) : Except Failure Signal :=
  match payload.linkThrow? with
  | some name =>
    match Feature.Flow.linkCatches ctx.program header name with
    | [(_, target)] => .ok (.complete occurrence.id (.flows target.outgoing) [] .outward)
    | [] => .error (.semanticFailure .invariant "link-without-catch")
    | _ :: _ :: _ => .error (.semanticFailure .invariant "link-ambiguous-catch")
  | none => .ok (.complete occurrence.id .outgoing [] .outward)

theorem arriveLink_signal (ctx : Ctx) (header : Header) (payload : EventPayload) (occurrence : Occurrence) (s : State) :
    Feature.Flow.arriveLink ctx header payload occurrence s = (linkSignal ctx header payload occurrence).map s.signal := by
  unfold Feature.Flow.arriveLink linkSignal Feature.Flow.signalComplete
  split <;> (try split) <;> simp_all [Except.map]

/-- What a Link throw's arrival does, in the law's vocabulary: nothing but place its work at its element. -/
def linkEffect (scope : ScopeOccurrenceId) (element : ElementId) : Effect where
  opens _ := False
  uses _ := False
  ends _ := False
  reads _ := False
  writes _ := False
  removes _ := False
  places place := place = ⟨scope, element⟩

theorem signal_agree (c : Cell) (s : State) (signal : Signal) (other : c ≠ .running) : c.Agree s (s.signal signal) := by
  cases c <;> first | exact absurd rfl other | rfl

/-- A Link throw's arrival is bound at its element, from any state. -/
theorem link_bound {Holds : Program → State → Prop} {bounded : State → Region → (Place → Prop) → Prop} (ctx : Ctx)
    (header : Header) (payload : EventPayload) (occurrence : Occurrence) (s : State) :
    HookBound ctx.program (Holds ctx.program) bounded (EntersAt ctx.program header.id) NoExtra
      (asStep (Feature.Flow.arriveLink ctx header payload occurrence)) s := by
  refine ⟨linkEffect occurrence.scope header.id, ⟨Owns s.issuing, Owns s.issuing⟩, ?_, ?_,
    ⟨fun c owned => .own owned, fun c owned => .own owned⟩, trivial, ?_, fun unit reaching => ⟨?_, ?_⟩⟩
  · intro s' _ agree t a ran
    simp only [asStep, arriveLink_signal] at ran ⊢
    cases linked : linkSignal ctx header payload occurrence with
    | error e => simp [linked, Except.map] at ran
    | ok signal =>
      simp only [linked, Except.map] at ran
      cases ran
      refine ⟨s'.signal signal, rfl, fun c => ⟨fun owned _ => ?_, fun unowned => ?_⟩⟩
      · by_cases running : c = .running
        · subst running
          have run := agree _ .running
          simp only [Cell.Agree, runningOf, Prod.mk.injEq] at run ⊢
          obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := run
          simp [State.signal, r1, r2, r3, r4, r5, r6, r7]
        · exact (signal_agree c s signal running).symm.trans ((agree c owned).trans (signal_agree c s' signal running))
      · have other : c ≠ .running := fun same => unowned (same ▸ .running)
        exact ⟨signal_agree c s signal other, signal_agree c s' signal other⟩
  · intro s' _ _ e ran
    simp only [asStep, arriveLink_signal] at ran ⊢
    cases linked : linkSignal ctx header payload occurrence with
    | error e' => exact ⟨e', by simp [linked, Except.map]⟩
    | ok signal => simp [linked, Except.map] at ran
  · intro after a ran
    simp only [asStep, arriveLink_signal] at ran
    cases linked : linkSignal ctx header payload occurrence with
    | error e => simp [linked, Except.map] at ran
    | ok signal =>
      simp only [linked, Except.map, Except.ok.injEq, Prod.mk.injEq] at ran
      obtain ⟨same, -⟩ := ran
      subst same
      refine ⟨fun scope idle busy => ?_, fun scope member => .inl ⟨scope, by simpa [State.signal] using member, rfl, rfl⟩,
        fun key token queued => .inl (by simpa [State.signal] using queued)⟩
      simp [State.signal, State.idle] at idle busy
      rw [idle] at busy
      exact absurd busy (by decide)
  · exact { reads := fun _ read => read.elim, writes := fun _ written => written.elim, opens := fun _ opened => opened.elim,
            uses := fun _ used => used.elim, ends := fun _ ended => ended.elim, withdraws := fun _ removes => removes.elim }
  · intro place placed
    cases placed
    exact .inl (.inl reaching)

/-- **The clause `HookSound.arriveLink` of the registered hooks**, from any state. -/
theorem arriveLink_bound {Holds : Program → State → Prop} {bounded : State → Region → (Place → Prop) → Prop} (ctx : Ctx)
    (header : Header) (payload : EventPayload) (occurrence : Occurrence) (s : State) :
    HookBound ctx.program (Holds ctx.program) bounded (EntersAt ctx.program header.id) NoExtra
      (asStep (Registry.hooks.arriveLink ctx header payload occurrence)) s := by
  rw [Laws.Registry.hooks_arriveLink]
  exact link_bound ctx header payload occurrence s

end Kernel.Proofs.Concurrency.Equal
