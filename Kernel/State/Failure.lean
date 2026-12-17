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

/-- Guarded type: besides `Kernel.Step`, its readers ask the queries below, so a stop gains a form without a change at
each of them. Why a step stops without committing: a failure, or a request its host must answer first, which is no
outcome. -/
inductive Halt where
  | failure (failure : FailureOf SemanticCause)
  | request (request : HostRequest)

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

/-- `failure` without its cause, and a rejection without its `stale` flag, which no contract records yet. A request is
no outcome: a consumer that reaches one has no host loop to answer it, so recording it is a harness failure. -/
def Failure.recorded : Failure → Except String RecordedFailure
  | .rejected code _ => .ok (.rejected code)
  | .rolledBack code => .ok (.rolledBack code)
  | .semanticFailure _ code => .ok (.semanticFailure () code)
  | .unsupported code => .ok (.unsupported code)
  | .request _ => .error "host-request-unanswered"

/-- The code a failure carries; a request is no failure and carries none. -/
def Halt.code? : Halt → Option String
  | .rejected code _ | .rolledBack code | .semanticFailure _ code | .unsupported code => some code
  | .request _ => none

/-- The stop with a semantic failure turned into a rollback of the same code, as a profile that rolls the operation back
reads it (`Feature.MultiInstance.entryInput`); any other stop unchanged. -/
def Halt.rollBack : Halt → Halt
  | .semanticFailure _ code => .rolledBack code
  | .rejected code stale => .rejected code stale
  | .rolledBack code => .rolledBack code
  | .unsupported code => .unsupported code
  | .request asked => .request asked

end Kernel
