module

public import Kernel.State.Request

/-! # Step failures

Why a step does not commit. Part of `Kernel.State`, which re-exports it.
-/

public section

namespace Kernel

/-- Why a semantic failure happened, which its producer states. `model`: the model's data reaches it, so CIB's job fails
alike (CIB-EXT-0027). `invariant`: admission or the kernel's own construction excludes it, so reaching it is a kernel
defect, which `Step.deferred` passes through every boundary unchanged. -/
inductive SemanticCause where
  | model
  | invariant

/-- Why a step does not commit, a semantic failure carrying `σ` beside its code. Harness failures never appear here.
`rolledBack` is a command whose closure could not continue (no outgoing flow to take): it ends the run with the state
before the command. A rejection's `stale` says the input arrived for an open item the instance no longer has, which a
host drops, where it suspends the instance on any other rejected arrival (PD7). No site sets it until P2 classifies the
arrival sites, and the record drops it, so a pattern names it explicitly: one that omits it matches only `false`. -/
inductive FailureOf (σ : Type) where
  | rejected (code : String) (stale : Bool := false)
  | rolledBack (code : String)
  | semanticFailure (cause : σ) (code : String)
  | unsupported (code : String)
  deriving DecidableEq

def FailureOf.stopCode {σ : Type} : FailureOf σ → String
  | .rejected code _ | .rolledBack code | .semanticFailure _ code | .unsupported code => code

/-- A semantic failure as a rollback of the same code; any other failure unchanged. -/
def FailureOf.rollBack {σ : Type} : FailureOf σ → FailureOf σ
  | .semanticFailure _ code => .rolledBack code
  | .rejected code stale => .rejected code stale
  | .rolledBack code => .rolledBack code
  -- dynamic-only(via FailureOf.unsupported): the code a step already refused with
  | .unsupported code => .unsupported code

/-- Guarded type: besides `Kernel.Step`, its readers ask the queries below, so a stop gains a form without a change at
each of them. Why a step stops without committing: a failure, or a request its host must answer first, which is no
outcome. -/
inductive Halt where
  | failure (failure : FailureOf SemanticCause)
  | request (request : HostRequest)
  /-- A failure a job's run records, at the element whose micro-step raised it (`Step.locate`): CIB's latest activity of
  the failed command (`ExecuteJobsCmd.java:112-118`). -/
  | located (element : ElementId) (failure : FailureOf SemanticCause)

/-- A step's stop. Its failure constructors are spelled as `FailureOf`'s, so a site writes `.rolledBack code`. -/
abbrev Failure := Halt

@[match_pattern] abbrev Halt.rejected (code : String) (stale : Bool := false) : Halt := .failure (.rejected code stale)
@[match_pattern] abbrev Halt.rolledBack (code : String) : Halt := .failure (.rolledBack code)
@[match_pattern] abbrev Halt.semanticFailure (cause : SemanticCause) (code : String) : Halt :=
  .failure (.semanticFailure cause code)
-- dynamic-only(via Halt.unsupported): the constructor's alias, so each use is a construction the scan reads
@[match_pattern] abbrev Halt.unsupported (code : String) : Halt := .failure (.unsupported code)

/-- A failure as a contract records it (`Failure.recorded`): without a cause, so no decoder invents one and no equality
of records compares one. The wire never carries a cause. -/
abbrev RecordedFailure := FailureOf Unit

/-- `failure` without its cause, and a rejection without its `stale` flag, which no contract records yet. -/
def FailureOf.recorded : FailureOf SemanticCause → RecordedFailure
  | .rejected code _ => .rejected code
  | .rolledBack code => .rolledBack code
  | .semanticFailure _ code => .semanticFailure () code
  -- dynamic-only(via FailureOf.unsupported): the code a step already refused with
  | .unsupported code => .unsupported code

/-- The failure of a stop and the element it happened at, where the stop has one; `none` for a request, which is no
failure. -/
def Halt.failure? : Halt → Option (Option ElementId × FailureOf SemanticCause)
  | .failure stop => some (none, stop)
  | .located element stop => some (some element, stop)
  | .request _ => none

/-- The failure of a stop as a contract records it, without the element it happened at. A request is no outcome: a
consumer that reaches one has no host loop to answer it, so recording it is a harness failure. -/
def Failure.recorded (failure : Failure) : Except String RecordedFailure :=
  match failure.failure? with
  | some (_, stop) => .ok stop.recorded
  | none => .error "host-request-unanswered"

/-- The code a failure carries; a request is no failure and carries none. -/
def Halt.code? (halt : Halt) : Option String := halt.failure?.map (·.2.stopCode)

/-- The stop with a semantic failure turned into a rollback of the same code, as a profile that rolls the operation back
reads it (`Feature.MultiInstance.entryInput`); any other stop unchanged. -/
def Halt.rollBack : Halt → Halt
  | .failure stop => .failure stop.rollBack
  | .located element stop => .located element stop.rollBack
  | .request asked => .request asked

end Kernel
