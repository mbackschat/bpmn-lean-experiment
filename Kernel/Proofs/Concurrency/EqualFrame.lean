module

public import Kernel.Laws.Step.Contract
public import Kernel.Laws.Work.Frame
import all Kernel.Step.Begin
import all Kernel.State

/-! # Spike (K5b M3): frame presence where a decision task's behaviour asks for it

`Feature.Work.evaluateDecision`, which `Hooks.behaveActivity` runs for a Business Rule Task, first checks that a framed
task's frame stands (`Ctx.requireFrame`, `own-frame-gone`). This module proves the check passes at that visit: an
Activity's entry that proceeds enters the frame (`Laws.Work.enterActivity_framed`), and the begin's later stages hand
the behaviour a state with the scope occurrences the entry left (`afterEntry_guarded`, from `HookContract`'s existing
`BeginFrame` clauses). A held occurrence never reaches the behaviour, and it is the only begun framed occurrence without
a frame in the B5 deletion witnesses. -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal

open Kernel Kernel.Step Kernel.Laws.State Kernel.Laws.Step Kernel.Laws.Work

/-- **The begin's later stages keep what the entry left the scope occurrences**: running an Activity's begin after its
entry is running it with a behaviour guarded by any `P` that equal scope occurrences give, from `HookContract`'s
`BeginFrame` clauses of `openBegun`, `openTimers`, `listen` and `evaluateBegun` alone. -/
theorem afterEntry_guarded {hooks : Hooks} {hookWrites : PipelineWrites} {inv : Program → State → Prop}
    (contract : HookContract hooks hookWrites inv) {ctx : Ctx} {header : Header} {payload : ActivityPayload} {occurrence : Occurrence}
    {entered : State} (holds : inv ctx.program entered) (member : occurrence ∈ entered.occurrences) (begun : occurrence.begun = true)
    (stands : ScopeStands entered occurrence.scope) (found : (ctx.program.element? occurrence.element).bind (·.activity?) = some (header, payload))
    (indexed : ∀ c, inv ctx.program c → OwnersIndexedBy c.owners c.scopeMap) (B : State → Outcome) (P : State → Prop) [DecidablePred P]
    (keep : ∀ b, b.scopes = entered.scopes → OwnersIndexedBy b.owners b.scopeMap → P b) (e : Failure) :
    afterEntry hooks ctx occurrence { boundaries := opensBoundaries payload.envelope, timers := hooks.openTimers ctx payload occurrence, behave := B } entered =
      afterEntry hooks ctx occurrence
        { boundaries := opensBoundaries payload.envelope, timers := hooks.openTimers ctx payload occurrence, behave := fun b => if P b then B b else .error e }
        entered := by
  unfold afterEntry openStage
  simp only [bind, Except.bind]
  -- Stage 2: the boundaries the begin opens.
  have opened : ∀ o, (if !opensBoundaries payload.envelope && (none : Option ScopeOccurrenceId).isNone then Except.ok entered
      else hooks.openBegun ctx occurrence (opensBoundaries payload.envelope) none entered) = .ok o →
      inv ctx.program o ∧ o.scopes = entered.scopes ∧ occurrence ∈ o.occurrences := by
    intro o ran
    split at ran
    · cases ran; exact ⟨holds, rfl, member⟩
    · obtain ⟨kept, frame, _⟩ := contract.openBegun _ _ _ _ _ _ holds member begun stands (fun _ h => by cases h) ran
      exact ⟨kept, frame.scopes, frame.occurrences _ member⟩
  cases h1 : (if !opensBoundaries payload.envelope && (none : Option ScopeOccurrenceId).isNone then Except.ok entered
      else hooks.openBegun ctx occurrence (opensBoundaries payload.envelope) none entered) with
  | error _ => rfl
  | ok o =>
    obtain ⟨holdsO, scopesO, memberO⟩ := opened o h1
    dsimp only
    cases h2 : hooks.openTimers ctx payload occurrence o with
    | error _ => rfl
    | ok tm =>
      obtain ⟨holdsT, frameT, _⟩ := contract.openTimers _ _ _ _ _ _ holdsO memberO begun
        (by obtain ⟨x, inside, named⟩ := stands; exact ⟨x, scopesO ▸ inside, named⟩) found h2
      dsimp only
      cases h3 : hooks.listen ctx occurrence none [] tm with
      | error _ => rfl
      | ok r =>
        obtain ⟨heard, listened⟩ := r
        obtain ⟨holdsH, framing⟩ := contract.listen _ _ _ _ _ _ _ holdsT (frameT.occurrences _ memberO) begun h3
        dsimp only
        by_cases raised : (listened == .raised) = true
        · simp [raised]
        · have frameH := (framing (by simpa using raised)).1
          have scopesH : heard.scopes = entered.scopes := by rw [frameH.scopes, frameT.scopes, scopesO]
          simp only [raised, Bool.false_eq_true, ite_false]
          split
          · simp [keep _ scopesH (indexed _ holdsH)]
          · cases h4 : hooks.evaluateBegun ctx occurrence (opensBoundaries payload.envelope) none
                ([] ++ List.drop heard.draft.offered heard.writes) heard with
            | error _ => rfl
            | ok r' =>
              obtain ⟨evaluated, interrupted⟩ := r'
              obtain ⟨holdsE, frameE, _⟩ := contract.evaluateBegun _ _ _ _ _ _ _ _ holdsH h4
              dsimp only
              split
              · rfl
              · have : ({ evaluated with draft := { evaluated.draft with offered := heard.writes.length } } : State).scopes = entered.scopes := by
                  rw [← scopesH, ← frameE.scopes]
                have index : OwnersIndexedBy
                    ({ evaluated with draft := { evaluated.draft with offered := heard.writes.length } } : State).owners
                    ({ evaluated with draft := { evaluated.draft with offered := heard.writes.length } } : State).scopeMap :=
                  indexed evaluated holdsE
                simp [keep _ this index]

/-- **Frame presence at a framed Activity's behaviour** (M3's first result, the one `evaluateDecision`'s
`Ctx.requireFrame` asks for): where the entry left the occurrence its frame, its begin runs the behaviour only on states
where `localScope?` finds it, so the begin is the one whose behaviour fails `own-frame-gone` wherever the frame is gone. -/
theorem behave_framed {hooks : Hooks} {hookWrites : PipelineWrites} {inv : Program → State → Prop}
    (contract : HookContract hooks hookWrites inv) {ctx : Ctx} {header : Header} {payload : ActivityPayload} {occurrence : Occurrence}
    {entered : State} (holds : inv ctx.program entered) (member : occurrence ∈ entered.occurrences) (begun : occurrence.begun = true)
    (stands : ScopeStands entered occurrence.scope) (found : (ctx.program.element? occurrence.element).bind (·.activity?) = some (header, payload))
    (indexed : ∀ c, inv ctx.program c → OwnersIndexedBy c.owners c.scopeMap) (framed : FrameIn entered occurrence.id)
    (B : State → Outcome) (e : Failure) :
    afterEntry hooks ctx occurrence { boundaries := opensBoundaries payload.envelope, timers := hooks.openTimers ctx payload occurrence, behave := B } entered =
      afterEntry hooks ctx occurrence
        { boundaries := opensBoundaries payload.envelope, timers := hooks.openTimers ctx payload occurrence
          behave := fun b => if (b.localScope? occurrence.id).isSome then B b else .error e }
        entered :=
  afterEntry_guarded contract holds member begun stands found indexed B _ (fun _ same index => (framed.congr same).localScope index) e

end Kernel.Proofs.Concurrency.Equal
