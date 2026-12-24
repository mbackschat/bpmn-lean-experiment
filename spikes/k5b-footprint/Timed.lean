module

public import Needs

/-! # Spike (K5b, third step): a timeout's item waits at no Conditional subscription

The half of `Unconditional` that the state's laws give: a timeout listener's Timer stands at its User Task (`SiteFits`), an Activity, which no
subscription names. The other half, a Signal delivery's job, no law gives. -/

@[expose] public section

namespace K5bGeneral

open Kernel Kernel.Laws.State

local instance : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s : State}

theorem timeout_unconditional (formed : WellFormed ctx.program s) (apart : ∀ id, (ctx.program.element? id).isSome = true → ctx.program.boundary? id = none)
    {key : ItemKey} {item : OpenItem} (found : s.openItems[key]? = some item) {task : OccurrenceId} {listener : String} (site : item.site = .timeout task listener) :
    Kernel.Feature.Subscriptions.conditionOf? ctx item.element = none := by
  obtain ⟨-, -, -, fits⟩ := formed.sited item (mem_itemList.mpr ⟨_, found⟩)
  rw [site] at fits
  obtain ⟨-, listed⟩ := fits
  cases activity : (ctx.program.element? item.element).bind (·.activity?) with
  | none => rw [Laws.IL.timeoutsOf, activity] at listed; cases listed
  | some typed => exact K5bAccuracy.activity_conditionless apart activity

end K5bGeneral
