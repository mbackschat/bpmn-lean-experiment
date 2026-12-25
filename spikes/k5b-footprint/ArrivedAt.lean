module

public import ArrivedOver
public import Arrived
import all Kernel.Laws.AdmissionRegistry
import all Kernel.Proofs.Step

/-! # Spike (K5b, pilot): `ArrivedOver` applied to the registered hooks

Its four results, stated as `Arrived` states them: what an admitted program and the registry owe the premises, and nothing else. -/

@[expose] public section

namespace K5bArrivedAt

open Kernel Kernel.Step Kernel.Proofs.Concurrency.Equal K5bOffered K5bWaking
open K5bAccuracy (Wired)
open K5bBegun (PlainTask beginEffect taskCells)

local instance : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t : State} {v : UnitKey} {flow : FlowId} {source : Option FlowSource} {task : ElementId} {scope : ScopeOccurrenceId} {header : Header} {payload : ActivityPayload}
  {work : UserWork} {type_ : String}

theorem given (wired : Wired ctx) : K5bArrivedOver.Given Registry.hooks ctx where
  tasks := Proofs.Step.registered_tasks wired.declared
  quiet := Proofs.Step.registered_quiet (Laws.AdmissionRegistry.silent_of_admit wired.stage.admitted) (Laws.AdmissionRegistry.takeSilent_of_admit wired.stage.admitted)
    (Laws.AdmissionRegistry.unheard_of_admit wired.stage.admitted).1 (Laws.AdmissionRegistry.unheard_of_admit wired.stage.admitted).2
  unmarked := K5bThrown.unmarked wired
  declared := wired.declared

theorem bare (wired : Wired ctx) (plain : PlainTask ctx task header payload work) : work.properties = [] :=
  Laws.AdmissionRegistry.unpropertied_of_admit wired.stage.admitted (Laws.IL.element?_mem plain.declared) plain.user

theorem unread (wired : Wired ctx) (plain : PlainTask ctx task header payload work) (name : String) : ¬ conditionReads ctx task name := by
  rintro ⟨trigger, condition, _⟩
  rw [Laws.Subscriptions.conditionOf?_activity plain.declared (wired.admits.unbound _ (by rw [plain.declared]; rfl))] at condition
  cases condition

theorem start_of (start : K5bArrived.ArriveStart ctx v flow scope source s) : K5bArrivedOver.ArriveStart ctx v flow scope source s := ⟨start.site, start.bound, start.runless⟩

example (wired : Wired ctx) (plain : PlainTask ctx task header payload work) (typed : ctx.program.sourceType? task = some type_) (target : ctx.program.target? flow = some task)
    (unmarked : (ctx.program.element? task).any (·.jobBefore) = false) (unseeded : v ≠ .ofRoot .seed) (start : K5bArrived.ArriveStart ctx v flow scope source s) :
    Runs (K5bArrived.ArriveStart ctx v flow scope source) (lift (tokenUnit Registry.hooks ctx v (.flow flow scope source))) (taskCells ctx v (.activity header payload) task scope s) s :=
  (K5bArrivedOver.arrive_held (given wired) plain (bare wired plain) typed target unmarked unseeded (start_of start)).on start (fun _ => start_of) fun _ _ => rfl

example (wired : Wired ctx) (plain : PlainTask ctx task header payload work) (typed : ctx.program.sourceType? task = some type_) (target : ctx.program.target? flow = some task)
    (unmarked : (ctx.program.element? task).any (·.jobBefore) = false) (unseeded : v ≠ .ofRoot .seed) (start : K5bArrived.ArriveStart ctx v flow scope source s)
    (ran : tokenUnit Registry.hooks ctx v (.flow flow scope source) s = .ok t) : t.scopeMap = s.scopeMap ∧ t.slots = s.slots :=
  let left := K5bArrivedOver.arrive_leaves (given wired) plain (bare wired plain) typed target unmarked unseeded (start_of start) ran
  ⟨left.1, left.2.1⟩

example (wired : Wired ctx) (plain : PlainTask ctx task header payload work) (stands : scope ∈ s.scopeMap) :
    Told (conditionReads ctx) ctx.program v s (beginEffect ctx (.activity header payload) task scope) (taskCells ctx v (.activity header payload) task scope s) :=
  K5bArrivedOver.arrive_told (unread wired plain) plain stands

end K5bArrivedAt

#print axioms K5bArrivedOver.arrive_held
#print axioms K5bArrivedAt.given
