module

public import Kernel.Proofs.Concurrency.EqualSound
public import Kernel.Laws.Flow

/-! # Spike: one `HookSound` clause filled end to end, a Link throw's arrival

`Feature.Flow.arriveLink` queues its occurrence's completion, on the flows of the one catching Link of its name or on its
own (`Laws.Flow.arriveLink_signal`): it reads and writes only the running micro-step's batch, which its unit owns, and
places its work at its own element. The fill reads the body through its feature's laws alone; the clause of the
registered hooks is assembled in `EqualRegistered`. Nothing executable imports this module. -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal

open Kernel Kernel.Laws.Flow Kernel.Proofs.Concurrency.Bridge

/-- What a Link throw's arrival does, in the law's vocabulary: nothing but place its work at its element. -/
def linkEffect (scope : ScopeOccurrenceId) (element : ElementId) : Effect where
  opens _ := False
  uses _ := False
  ends _ := False
  reads _ := False
  writes _ := False
  removes _ := False
  places place := place = ⟨scope, element⟩

/-- A Link throw's arrival is bound at its element, from any state. -/
theorem link_bound {Holds : Program → State → Prop} {bounded : State → Region → (Place → Prop) → Prop} (ctx : Ctx)
    (header : Header) (payload : EventPayload) (occurrence : Occurrence) (s : State) :
    HookBound ctx.program (Holds ctx.program) bounded (EntersAt ctx.program header.id) NoExtra
      (asStep (Feature.Flow.arriveLink ctx header payload occurrence)) s := by
  refine ⟨linkEffect occurrence.scope header.id, ⟨Owns s.issuing, Owns s.issuing⟩,
    { localAt := ?_, failsAt := ?_, told := ⟨fun c owned => .own owned, fun c owned => .own owned⟩, meets := trivial,
      tells := ?_, sound := fun unit reaching => ⟨?_, ?_⟩ }⟩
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
          exact signal_running (agree _ .running)
        · exact (signal_agree c s signal running).symm.trans ((agree c owned).trans (signal_agree c s' signal running))
      · have other : c ≠ .running := fun same => unowned (same ▸ .running)
        exact ⟨signal_agree c s signal other, signal_agree c s' signal other⟩
  · intro s' _ _ e ran
    simp only [asStep, arriveLink_signal] at ran ⊢
    cases linked : linkSignal ctx header payload occurrence with
    | error e' => exact ⟨e', by simp [Except.map]⟩
    | ok signal => simp [linked, Except.map] at ran
  · intro after a ran
    simp only [asStep, arriveLink_signal] at ran
    cases linked : linkSignal ctx header payload occurrence with
    | error e => simp [linked, Except.map] at ran
    | ok signal =>
      simp only [linked, Except.map, Except.ok.injEq, Prod.mk.injEq] at ran
      obtain ⟨same, -⟩ := ran
      subst same
      obtain ⟨idle, scopes, tokens⟩ := signal_kept s signal
      refine ⟨fun scope was busy => ?_, fun scope member => .inl ⟨scope, scopes ▸ member, rfl, rfl⟩,
        fun key token queued => .inl (tokens ▸ queued)⟩
      rw [idle, was] at busy
      cases busy
  · exact { reads := fun _ read => read.elim, writes := fun _ written => written.elim, opens := fun _ opened => opened.elim,
            uses := fun _ used => used.elim, ends := fun _ ended => ended.elim, withdraws := fun _ removes => removes.elim }
  · intro place placed
    cases placed
    exact .inl (.inl reaching)

end Kernel.Proofs.Concurrency.Equal
