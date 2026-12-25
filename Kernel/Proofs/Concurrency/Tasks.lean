module

public import Kernel.Laws.Hooks

/-! # What a User Task's begin asks of the hooks

The premises the concurrency proofs take of the hooks a plain User Task's begin calls, over any hooks: `TaskHooks` for
the Activity's own, `QuietHooks` for those that end any unit. Each says what a hook does to the state it is given, and none
names the feature that fills it. `Kernel.Proofs.Step` proves them of the registered hooks from `Laws.Work`,
`Laws.Listeners` and `Laws.Subscriptions`. -/

public section

namespace Kernel.Proofs.Concurrency

open Kernel Kernel.Laws.IL

/-- What a User Task without properties, input mappings, a loop or a frame of its own asks of the hooks its begin calls. -/
structure TaskHooks (hooks : Hooks) (ctx : Ctx) : Prop where
  /-- Its entry changes nothing and yields no inputs. -/
  enters : ∀ {header : Header} {payload : ActivityPayload} {work : UserWork}, payload.work = .user work → work.properties = [] →
    payload.envelope.inputs = [] → payload.envelope.multiInstance = none → ctx.program.framesElement (.activity header payload) = false →
    ∀ occurrence state, hooks.enterActivity ctx header payload occurrence state = .ok (state, some [])
  /-- Without a timeout listener it opens no Timer. -/
  timers : ∀ {payload : ActivityPayload} {work : UserWork}, payload.work = .user work → work.timeouts = [] →
    ∀ occurrence state, hooks.openTimers ctx payload occurrence state = .ok state
  /-- It opens one item and does nothing else. The item's detail is a function of what is visible in the occurrence's own
  scope occurrence, and of the variables there only those `userReads` names. The state the begin arrived in plays no part. -/
  behaves : ∀ {header : Header} {payload : ActivityPayload} {work : UserWork}, payload.work = .user work → ∀ occurrence inputs,
    ∃ detail : EvalContext → Except Failure UserTaskDetail,
      (∀ arrived state, hooks.behaveActivity ctx header payload occurrence inputs arrived state =
        (detail (state.evalContext ctx.program (state.ownScope occurrence.id occurrence.scope))).map fun made =>
          state.openItem (.userTask made) occurrence) ∧
      ∀ context variables, SameAt (userReads ctx.program.options work) context.variables variables →
        detail { context with variables } = detail context

/-- What an item of `subscription` announces: a Signal it waits for is the one the subscription declares. -/
@[expose] def Announces (ctx : Ctx) (subscription : Subscription) (kind : OpenKind) : Prop :=
  ∀ detail, kind.view.signal = some detail → ∃ signal, (triggerView subscription.trigger).signal = some signal ∧
    (ctx.program.options.signalNames = .identifier → signal.signalRef.map SignalAddress.qualified = some detail.address)

/-- What a catch Event's begin asks of the hook that opens its item, where no job priority is declared for the Event: it opens
one item and does nothing else. The item's kind is a function of what is visible in the occurrence's own scope occurrence, and of
the variables there only those `armingReads` names; it announces what the subscription declares. -/
structure CatchHook (hooks : Hooks) (ctx : Ctx) : Prop where
  opens : ∀ (subscription : Subscription) (occurrence : Occurrence), ctx.program.jobPrioritySource occurrence.element false = none →
    ∃ wait : EvalContext → Except Failure OpenKind,
      (∀ state, hooks.openCatch ctx subscription occurrence state =
        (wait (state.evalContext ctx.program (state.ownScope occurrence.id occurrence.scope))).map fun kind => state.openItem kind occurrence) ∧
      (∀ context variables, SameAt (armingReads subscription.trigger) context.variables variables → wait { context with variables } = wait context) ∧
      ∀ context kind, wait context = .ok kind → Announces ctx subscription kind

/-- What a unit asks of the hooks that end it, whatever its work: a program without listeners runs none, and nothing written
offers nothing. -/
structure QuietHooks (hooks : Hooks) (ctx : Ctx) : Prop where
  listen : ∀ occurrence leave carried state, hooks.listen ctx occurrence leave carried state = .ok (state, .silent)
  take : ∀ flow scope source state, hooks.take ctx flow scope source state = .ok (state, .silent)
  process : ∀ event root state, hooks.processListen ctx event root state = .ok state
  /-- A cancellation leaves all but the draft's removed frames, which an empty listener run writes back. -/
  cancelled : ∀ occurrence state, ∃ frames, hooks.cancelled ctx occurrence state = .ok { state with draft := { state.draft with frames } }
  written : ∀ state, hooks.written ctx [] state = .ok state

end Kernel.Proofs.Concurrency
