module

public import Kernel.Admission.Propagation
import all Kernel.Admission.Propagation

/-! # Laws of throw admission: what a throw's reading says it does

KD4's bridge for the throw readings the closure walk takes from `Kernel.Admission.Propagation.throwReading`
(`Kernel.AdmissionRegistry.reading`): a throw the law's walk counts as raising (`Kernel.Laws.Flow.Raises`) or beginning
compensation handlers (`Kernel.Laws.Flow.Compensates`) is one the reading marks so, under every option set and site.
-/

public section

namespace Kernel.Laws.Admission.Propagation

open Kernel Kernel.Admission.Propagation

/-- A thrown Error, Escalation or Cancel raises, and so does a throw that opens an effect, whose failure raises: a bound
Message throw. `effects` is what `Throw.effect?` reads, which only `Kernel.Laws.IL.Types` sees
(`Laws.IL.effect?_message` and its siblings). -/
theorem throwReading_raises {options : ProfileOptions} {site : ThrowSite} {cancelSite : CancelSite} {thrown : Throw}
    (effects : (∀ payload : MessageThrow, (Throw.message payload).effect? = payload.binding) ∧ Throw.none.effect? = none ∧
      (∀ payload : SignalThrow, (Throw.signal payload).effect? = none) ∧
      (∀ payload : CompensationThrow, (Throw.compensation payload).effect? = none) ∧ Throw.terminate.effect? = none ∧
      ∀ form : UnlistedThrow, (Throw.unlisted form).effect? = none)
    (raising : (∃ record, thrown = .error record) ∨ (∃ record, thrown = .escalation record) ∨ thrown = .cancel ∨
      thrown.effect?.isSome = true) :
    (throwReading options site cancelSite thrown).raises = true := by
  obtain ⟨message, none, signal, quiet⟩ := effects
  obtain ⟨compensation, terminate, unlisted⟩ := quiet
  rcases raising with ⟨record, rfl⟩ | ⟨record, rfl⟩ | rfl | opens
  · simp only [throwReading]
  · simp only [throwReading]
  · simp only [throwReading]
  · cases thrown with
    | message payload => simpa only [throwReading, message] using opens
    | none => simp only [none, Option.isSome_none, Bool.false_eq_true] at opens
    | signal payload => simp only [signal, Option.isSome_none, Bool.false_eq_true] at opens
    | compensation payload => simp only [compensation, Option.isSome_none, Bool.false_eq_true] at opens
    | terminate => simp only [terminate, Option.isSome_none, Bool.false_eq_true] at opens
    | unlisted form => simp only [unlisted, Option.isSome_none, Bool.false_eq_true] at opens
    | error record => simp only [throwReading]
    | escalation record => simp only [throwReading]
    | cancel => simp only [throwReading]

/-- A Compensation throw and a Cancel End begin compensation handlers. -/
theorem throwReading_compensates {options : ProfileOptions} {site : ThrowSite} {cancelSite : CancelSite}
    {thrown : Throw} (compensating : (∃ record, thrown = .compensation record) ∨ thrown = .cancel) :
    (throwReading options site cancelSite thrown).compensates = true := by
  rcases compensating with ⟨record, rfl⟩ | rfl <;> simp only [throwReading]

/-- An Escalation throw escalates. -/
theorem throwReading_escalates {options : ProfileOptions} {site : ThrowSite} {cancelSite : CancelSite}
    {record : EscalationThrow} : (throwReading options site cancelSite (.escalation record)).escalates = true := by
  simp only [throwReading]

/-- A thrown Error's code is the one the reading gives, the reading `Kernel.Laws.Admission.Flow.Exact` asks for. -/
theorem throwReading_errorCode {options : ProfileOptions} {site : ThrowSite} {cancelSite : CancelSite} {record : ErrorThrow} :
    (throwReading options site cancelSite (.error record)).errorCode = some record.code := by simp only [throwReading]

/-- A Terminate stands only on an End (`throw.intermediate.terminate`). -/
theorem throwReading_terminate {options : ProfileOptions} {site : ThrowSite} {cancelSite : CancelSite} :
    (throwReading options site cancelSite .terminate).endOnly.isSome = true := by simp only [throwReading, Option.isSome_some]

end Kernel.Laws.Admission.Propagation
