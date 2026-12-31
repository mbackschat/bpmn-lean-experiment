module

public import Kernel.Laws.Correlation
public import Kernel.Laws.Step.Inputs
public import Kernel.Laws.Step.Settled
import Kernel.Laws.State.Criteria

/-! # Proofs: no committed step makes a wait refuse a publication

A publication scans the open items of every instance, and one wait whose key cannot be used refuses it for all of them
(`Population.messageReceivers`). `ScansKept` states over all open items of a committed state, not over the waits the
commit's check lists (`Step.keyedWaits`), that a step leaves none refusing that did not refuse before it: so a key that
admission lets stand on another kind of element, or another refusal `Hooks.correlates` learns, fails here unless the
check asks for it too. It composes `Laws.Step.step_keys` with `Laws.Correlation.correlates_refused` over a hooks
parameter and closes when `Kernel.Proofs.Step` proves it of `Registry.hooks`. Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Proofs.Correlation

open Kernel

variable {hooks : Hooks} {program : Program}

/-- Every key a subscription of `program` models is read from a variable, all admission lets one be
(`message.correlation.value`). A key read otherwise could read the answers an input carries, which a publication has
none of. -/
def KeysBound (hooks : Hooks) (program : Program) : Prop :=
  ∀ ctx : Ctx, ctx.program = program → ctx.eventStart = hooks.eventStart →
    ∀ id subscription, subscription? ctx id = some subscription →
      ∀ criterion ∈ subscription.trigger.modeledKeys, ∃ name, criterion.value = .variable name

/-- The scan of a publication by `issuer` on `channel`, with `criteria` that refuse no command of their own
(`criteriaRefusal`), refuses for the open `item` of `state` with `failure`: the question `Population.messageReceivers`
asks of each open item its address and business key reach. -/
def ScanRefuses (hooks : Hooks) (program : Program) (state : State) (item : OpenItem) (issuer : Option Issuer)
    (channel : MessageChannel) (criteria : List CorrelationMatch) (failure : Failure) : Prop :=
  criteriaRefusal [program.options.messageCorrelation] false criteria = none ∧
    hooks.correlates (Step.issuerContext hooks program issuer []) item channel criteria state = .error failure

/-- **No committed step makes an open item refuse a publication that did not refuse it before**: an open item for which
the scan of a publication refuses after the step stood in the state before it and refused there every publication that
reached it. Over all open items, whatever waits the commit's check lists. Left out by name is the invariant failure of a
Message wait no element declares (`message-wait-without-subscription`), which no key causes. -/
def ScansKept (hooks : Hooks) : Prop :=
  ∀ (program : Program) (before : Option State) (input : Input) (after : State), KeysBound hooks program →
    (∀ was ∈ before, Laws.Step.AtRest hooks program was) → Step.step hooks program before input = .ok after →
    ∀ item ∈ itemList after.openItems, ∀ issuer channel criteria failure,
      ScanRefuses hooks program after item issuer channel criteria failure →
      failure ≠ .semanticFailure .invariant "message-wait-without-subscription" →
      ∃ was stood channel failure, before = some was ∧ was.openItems[item.id]? = some stood ∧
        stood.kind.view.channel = some channel ∧
        ∀ issuer criteria, criteriaRefusal [program.options.messageCorrelation] false criteria = none →
          ScanRefuses hooks program was stood issuer channel criteria failure

/-- A context of `program` that reads and evaluates as `hooks` do, for some issuer with some answers. -/
def Reads (hooks : Hooks) (program : Program) (ctx : Ctx) : Prop :=
  ctx.program = program ∧ ctx.eventStart = hooks.eventStart ∧
    ∃ issuer answers, ctx.evaluate = fun reads => hooks.evaluate issuer { reads with answers }

theorem reads_issuer (issuer : Option Issuer) : Reads hooks program (Step.issuerContext hooks program issuer []) :=
  ⟨Laws.Step.issuerContext_program .., (Laws.Step.issuerContext_queries ..).1, issuer, [],
    (Laws.Step.issuerContext_queries ..).2⟩

theorem reads_input (before : Option State) (input : Input) :
    Reads hooks program (Laws.Step.inputCtx hooks program before input) := by
  obtain ⟨issuer, answers, same⟩ := Laws.Step.inputCtx_evaluate hooks program before input
  exact ⟨Laws.Step.inputCtx_program, (Laws.Step.inputCtx_queries ..).2, issuer, answers,
    same.trans (Laws.Step.issuerContext_queries ..).2⟩

/-- Two contexts that read as `hooks` do read every wait's keys alike, where a variable read takes nothing from the
issuer and the answers. -/
theorem keysAlike (variables : ∀ issuer answers context name, hooks.evaluate issuer { context with answers } (.variable name) =
      hooks.evaluate none context (.variable name))
    (bound : KeysBound hooks program) {one other : Ctx} (first : Reads hooks program one)
    (second : Reads hooks program other) (id : ElementId) : Laws.Correlation.KeysAlike one other id := by
  obtain ⟨named, starts, issuer, evaluates⟩ := first
  obtain ⟨answers, evaluates⟩ := evaluates
  obtain ⟨named', starts', issuer', evaluates'⟩ := second
  obtain ⟨answers', evaluates'⟩ := evaluates'
  refine ⟨named.trans named'.symm, starts.trans starts'.symm, fun subscription found criterion inside context => ?_⟩
  obtain ⟨name, read⟩ := bound one named starts id subscription found criterion inside
  rw [evaluates, evaluates', read]
  exact (variables issuer answers context name).trans (variables issuer' answers' context name).symm

/-- `ScansKept` of hooks whose Correlation is the kernel's, whose variable reads take nothing from the issuer and the
answers, and whose committed states index their open items by element. -/
theorem scansKept (registered : hooks.correlates = Feature.Correlation.correlates)
    (variables : ∀ issuer answers context name, hooks.evaluate issuer { context with answers } (.variable name) =
      hooks.evaluate none context (.variable name))
    (indexed : ∀ program before input after, (∀ was ∈ before, Laws.Step.AtRest hooks program was) →
      Step.step hooks program before input = .ok after → Laws.State.ElementsIndexed after) :
    ScansKept hooks := by
  intro program before input after bound rest ran item stands issuer channel criteria failure refused declared
  obtain ⟨admitted, scanned⟩ := refused
  have scans : Reads hooks program (Step.issuerContext hooks program issuer []) := reads_issuer issuer
  have asks : Reads hooks program (Laws.Step.inputCtx hooks program before input) := reads_input before input
  have named : (Laws.Step.inputCtx hooks program before input).program = program := asks.1
  rw [registered] at scanned
  obtain ⟨waits, checked, keyed⟩ := Laws.Correlation.correlates_refused (second := [])
    (keysAlike variables bound scans asks item.element) (by rw [scans.1]; exact admitted)
    (Laws.State.criteriaRefusal_nil _ _) scanned
  obtain ⟨subscription, subscribed, keys⟩ := keyed.resolve_left declared
  rw [Laws.Hooks.subscription?_congr (scans.1.trans asks.1.symm) (scans.2.1.trans asks.2.1.symm)] at subscribed
  have asked := Laws.Step.keyedWaits_mem (indexed program before input after rest ran) stands subscribed keys
  rcases Laws.Step.step_keys ran item asked with usable | ⟨was, stood, first, found⟩
  · rw [Laws.Step.keyRefusal?_eq, waits] at usable
    simp only [Option.bind_some, registered, checked, reduceCtorEq] at usable
  · obtain ⟨same, standing, unusable⟩ := found
    rw [Laws.Step.keyRefusal?_eq] at unusable
    obtain ⟨channel', waited, answer⟩ := Option.bind_eq_some_iff.mp unusable
    split at answer
    · rename_i kept refusal
      rw [registered] at refusal
      refine ⟨was, stood, channel', kept, same, standing, waited, fun issuer criteria admitted => ⟨admitted, ?_⟩⟩
      rw [registered]
      exact (Laws.Correlation.correlates_refused (keysAlike variables bound asks (reads_issuer issuer) stood.element)
        (Laws.State.criteriaRefusal_nil _ _) (by rw [named]; exact admitted) refusal).2.1
    · cases answer

end Kernel.Proofs.Correlation
