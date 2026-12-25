module

public import Turns

/-! # Spike (K5b, checkpoint, point 6): what an open item waits for is what its element's subscription names

`Heard` (`Needs`) says of every open Signal item that it waits for the Signal its element names, where the law's visit anchors. No law of the state says
the address: `SubscriptionsOps.openSignal` and `.subscribeSignal` open an item of any address. The openers know it, and `K5bAccuracy.Sorts` carries it
(`Sorts.heard`), through every unit and every commit, so it holds here with no premise of its own. -/

@[expose] public section

namespace K5bHeard

open Kernel Kernel.Step Kernel.Proofs.Concurrency.Equal K5bGeneral
open Kernel.Laws.State (WellFormed mem_itemList)
open K5bAccuracy (Wired)
open Kernel.Proofs.Concurrency.Equal (begunTask)

local instance : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t : State} {v : UnitKey}

/-- **What the items hold gives `Heard`**: the item's kind, its element and the program say the address; the law of the state says where it hangs. -/
theorem heard_of (wired : Wired ctx) (formed : WellFormed ctx.program s) (sorts : K5bAccuracy.Sorts ctx s) : Heard ctx s := fun key item found detail waits => by
  have keyed := formed.distinct.items _ _ found
  subst keyed
  obtain ⟨subscription, signal, subscribed, named, address⟩ := sorts.heard item (mem_itemList.mpr ⟨_, found⟩) detail waits
  obtain ⟨visit, catching, -, anchors⟩ := K5bWaking.item_catching wired formed found subscribed (waits := fun subscription => (triggerView subscription.trigger).signal = some signal) named
  exact ⟨visit, signal, catching, address, anchors⟩

/-- At every state of a closure, whatever mix of units ran. -/
theorem whole_heard (wired : Wired ctx) (whole : Whole ctx s) : Heard ctx s := heard_of wired whole.mixed.absent.1 whole.mixed.rests.sorts

/-- **One step keeps it**: after the run of any known unit. -/
theorem step_heard (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (whole : Whole ctx s) {k : Kind} (known : k.Known ctx v s) (ran : k.next.run ctx v s = .ok t) : Heard ctx t :=
  whole_heard wired (whole.next wired asked known ran)

/-- **One commit keeps it**, with every unit of the input before it: at every state a run of a program of stage one commits. -/
theorem commit_heard {program : Program} (stage : Laws.AdmissionRegistry.StageOne program) (commits : K5bAccuracy.Commits program s) (wired : Wired ctx) (same : ctx.program = program) :
    Heard ctx s :=
  have handed := K5bAccuracy.commits_rest stage commits ctx wired same
  heard_of wired handed.beside.unframed.absence.1 handed.sorts

/-- **The caller that asked for it owes it no more**: whatever a token that begins a task with boundaries queues is a firing known where it waits
(`guard_born`), with `Heard` of the state it leaves and both facts of the program discharged. `Unconditional` stays asked. -/
theorem guard_heard (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (whole : Whole ctx s) {flow : FlowId} {scope : ScopeOccurrenceId} {source : Option FlowSource} {task : ElementId}
    {header : Header} {payload : ActivityPayload} {work : UserWork} {type_ : String} (known : (Kind.guard flow scope source task header payload work type_).Known ctx v s)
    (ran : (Kind.guard flow scope source task header payload work type_).next.run ctx v s = .ok t) (calm : Unconditional ctx t) {i : Nat} {next : Signal}
    (queued : t.queuedSignals[v.signalUnit i]? = some next) :
    ∃ item : OpenItem, next = .fire item.id (.condition none) ∧ (Kind.fire item (.condition none) (begunTask v flow task scope).id).Known ctx (v.signalUnit i) t :=
  guard_born wired asked whole known ran (step_heard wired asked whole known ran) calm wired.names.named (fun id found bound => by
    cases located : ctx.program.element? id with
    | none => rfl
    | some _ => rw [wired.names.unbound id (by rw [located]; rfl)] at bound; cases bound) queued

end K5bHeard
