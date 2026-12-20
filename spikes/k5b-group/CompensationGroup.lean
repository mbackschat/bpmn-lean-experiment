module

public import Kernel.Feature.Compensation
public import Kernel.Laws.State
import all Kernel.Feature.Compensation

/-! # K5b calibration spike: the compensation group square (review gate 1)

Two handlers of one compensation run, whose contexts `cX` and `cY` are the run's only running ones and nothing of the run
pending (the review's #98 and the probe's `comp-sub2`): each handler's completion `release`s its context. The first to
complete leaves its context and `advance`s; the second, which leaving its context would end the run, keeps that context
held and queues the run's end as readiness work (`endsRun`, `holdEnd`). So the two orders do NOT agree after two units:
the run still holds `cY` after `X;Y` and `cX` after `Y;X` (`held_apart`, the probe's `slots.compensation` difference).
They agree only after the readiness root runs, which unholds the held context (`Feature.Compensation.ready`): the square
is a three-step square, the root included (`ThreeStepSquare`, stated, not proved here). What is proved: the second
release in either order is the readiness signal, the same signal whichever handler completed last
(`readiness_order_free`), and the two-step run cells differ (`held_apart`); both applied on the probe's shape (`Comp2`). -/

@[expose] public section

namespace K5bGroup.CompensationGroup

open Kernel

/-- Under `orderInvariant`, a context whose leaving leaves nothing of its run pending or running ends the run. -/
theorem endsRun_last (ctx : Ctx) (context : ScopeOccurrenceId) (owner : CompensationRun)
    (invariant : ctx.program.options.branchSchedule = .orderInvariant) (idle : owner.pending.isEmpty = true)
    (alone : (owner.running.erase context).isEmpty = true) : Feature.Compensation.endsRun ctx context owner = true := by
  unfold Feature.Compensation.endsRun; rw [invariant]; simp [idle, alone]

/-- A context beside another running one of its run never ends the run. -/
theorem endsRun_beside (ctx : Ctx) (owner : CompensationRun) {c d : ScopeOccurrenceId} (hd : d ∈ owner.running)
    (distinct : c ≠ d) : Feature.Compensation.endsRun ctx c owner = false := by
  unfold Feature.Compensation.endsRun
  split
  · rfl
  · have still : d ∈ owner.running.erase c := Std.ExtTreeMap.mem_erase.mpr
      ⟨fun h => distinct (Std.LawfulEqCmp.compare_eq_iff_eq.mp h), hd⟩
    have : (owner.running.erase c).isEmpty = false := Std.ExtTreeMap.isEmpty_eq_false_iff.mpr fun empty =>
      (Std.ExtTreeMap.eq_empty_iff_forall_not_mem.mp empty) d still
    simp [this]

/-- The release that ends the run is `holdEnd`: the context left, the readiness signal queued, the context still held. -/
theorem release_last (ctx : Ctx) (context : ScopeOccurrenceId) (owner : CompensationRun) (state : State) (fuel : Nat)
    (ends : Feature.Compensation.endsRun ctx context owner = true) :
    Feature.Compensation.release ctx context owner state (fuel + 1) =
      .ok { state.leaveScope ctx.positionLe context with
        batchSignals := (state.leaveScope ctx.positionLe context).batchSignals ++
          [.compensationReady owner.scope owner.trigger owner.joins.size] } := by
  rw [Feature.Compensation.release]
  simp only [ends, if_true, Feature.Compensation.holdEnd, Laws.State.signal_eq]

/-- The record a first release stores keeps the run's identity and joins: `marked` and the record edit `advance` makes
touch only `pending`, `running` and `readied`. -/
theorem marked_keeps (ctx : Ctx) (run : CompensationRun) :
    (Feature.Compensation.marked ctx run).scope = run.scope ∧ (Feature.Compensation.marked ctx run).trigger = run.trigger ∧
      (Feature.Compensation.marked ctx run).joins = run.joins := ⟨rfl, rfl, rfl⟩

/-- **The readiness root is order-free.** Whichever handler completes last, its release queues one signal, the readiness
of the run at the joins' length, given that the owner it reads after the other's release kept the run's scope, trigger
and joins (`marked_keeps`). -/
theorem readiness_order_free (ctx : Ctx) (oX oY : CompensationRun) (cX cY : ScopeOccurrenceId) (sX sY : State) (fuel : Nat)
    (endsX : Feature.Compensation.endsRun ctx cX oX = true) (endsY : Feature.Compensation.endsRun ctx cY oY = true)
    (scope : oX.scope = oY.scope) (trigger : oX.trigger = oY.trigger) (joins : oX.joins = oY.joins) :
    ∃ signal : Signal, signal = .compensationReady oY.scope oY.trigger oY.joins.size ∧
      Feature.Compensation.release ctx cX oX sX (fuel + 1) =
        .ok { sX.leaveScope ctx.positionLe cX with batchSignals := (sX.leaveScope ctx.positionLe cX).batchSignals ++ [signal] } ∧
      Feature.Compensation.release ctx cY oY sY (fuel + 1) =
        .ok { sY.leaveScope ctx.positionLe cY with batchSignals := (sY.leaveScope ctx.positionLe cY).batchSignals ++ [signal] } := by
  refine ⟨_, rfl, ?_, release_last ctx cY oY sY fuel endsY⟩
  rw [release_last ctx cX oX sX fuel endsX, scope, trigger, joins]

/-- `newlyReady` of a run with nothing pending is empty: no join waits. -/
theorem newlyReady_idle (ctx : Ctx) (run : CompensationRun) (idle : run.pending.isEmpty = true) :
    Feature.Compensation.newlyReady ctx run = [] := by
  have : run.pending.values = [] := by
    rw [Std.ExtTreeMap.isEmpty_iff] at idle; rw [idle]; rfl
  unfold Feature.Compensation.newlyReady
  split <;> simp [this]

/-- **The first release of two stores the run less its context** (the cell `held_apart` compares): `advance` on a state
whose run has nothing pending and another context running begins nothing and stores the run as it found it, `readied`
unchanged. The premise `found` is the run lookup after `leaveContext`, which `Proofs.Compensation.release_found` gives as
`isSome` under `Tame` and the context standing. -/
theorem advance_beside (ctx : Ctx) (scope : ScopeOccurrenceId) (trigger : OccurrenceName) (state : State) (fuel : Nat)
    (run : CompensationRun)
    (found : (state.slots.compensation.runMap[({ scope, trigger } : RunKey)]?).map (·.toRun { scope, trigger }) = some run)
    (idle : run.pending.isEmpty = true) (busy : run.running.isEmpty = false) :
    Feature.Compensation.advance ctx scope trigger state (fuel + 1) =
      .ok (state.storeRun { Feature.Compensation.marked ctx run with
        pending := (Feature.Compensation.marked ctx run).pending.filter fun _ record =>
          !(!(Feature.Compensation.marked ctx run).readied.contains record.completion &&
            !((Feature.Compensation.marked ctx run).pending.values ++ (Feature.Compensation.marked ctx run).running.values).any
              (Feature.Compensation.precedes ctx record ·)) }) := by
  have none_ : (Feature.Compensation.marked ctx run).pending.values = [] := by
    have : run.pending = ∅ := Std.ExtTreeMap.isEmpty_iff.mp idle
    simp only [Feature.Compensation.marked, this]; rfl
  rw [Feature.Compensation.advance]
  simp only [found, bind, Except.bind]
  have values : run.pending.values = [] := by
    rw [Std.ExtTreeMap.isEmpty_iff] at idle; rw [idle]; rfl
  simp [Feature.Compensation.marked, newlyReady_idle ctx run idle, idle, busy, values]
  rfl

/-- **The two-step cells differ** (the review's group class, the probe's `comp-sub2`): after `X;Y` the run holds what
its running contexts were less `cX`, after `Y;X` less `cY`, and these differ wherever both ran. -/
theorem held_apart (running : TreeMap ScopeOccurrenceId Compensable compare) {cX cY : ScopeOccurrenceId}
    (hx : cX ∈ running) (distinct : cX ≠ cY) : running.erase cY ≠ running.erase cX := by
  intro same
  have := congrArg (cX ∈ ·) same
  simp only [Std.ExtTreeMap.mem_erase, ne_eq] at this
  have keep : ¬compare cY cX = .eq := fun h => distinct (Std.LawfulEqCmp.compare_eq_iff_eq.mp h).symm
  have gone : compare cX cX = .eq := Std.ReflCmp.compare_self
  simp_all

/-- The three-step square the probe closes (`comp-sub2`, `comp-sub3`: 2/2 and 15/15 after the readiness root, normalized):
the two handler completions in either order, then the readiness root at the joins' length, give one state up to the
journal's order. Stated for the record, not proved: its proof crosses `advance`'s run end and `onEnd`. -/
def ThreeStepSquare (ctx : Ctx) (x y : Occurrence) (scope : ScopeOccurrenceId) (trigger : OccurrenceName) (ordinal : Nat)
    (Same : State → State → Prop) (state : State) : Prop :=
  match ((Feature.Compensation.handlerCompleted ctx x state).bind (Feature.Compensation.handlerCompleted ctx y)).bind
      (Feature.Compensation.ready ctx scope trigger ordinal),
    ((Feature.Compensation.handlerCompleted ctx y state).bind (Feature.Compensation.handlerCompleted ctx x)).bind
      (Feature.Compensation.ready ctx scope trigger ordinal) with
  | .ok a, .ok b => Same a b
  | .error a, .error b => a = b
  | _, _ => False

/-! ## C9: applied on the probe's `comp-sub2` shape

Two handler contexts entered by one unit `u` at its first and second issue under the run's scope occurrence `p`, both
running, nothing pending. -/

section Comp2
variable (u : UnitKey) (p : ScopeOccurrenceId) (hX hY : ElementId) (rx ry : Compensable)

abbrev cX : ScopeOccurrenceId := p.child hX (.fresh u 1)
abbrev cY : ScopeOccurrenceId := p.child hY (.fresh u 2)

theorem cX_ne_cY : cX u p hX ≠ cY u p hY := by
  intro same
  have := congrArg (fun s : ScopeOccurrenceId => s.segments.head?.map (·.ordinal)) same
  simp at this

/-- The run's running contexts on the probe's shape. -/
abbrev running2 : TreeMap ScopeOccurrenceId Compensable compare :=
  ((∅ : TreeMap ScopeOccurrenceId Compensable compare).insert (cX u p hX) rx).insert (cY u p hY) ry

theorem comp2_first_beside (ctx : Ctx) (run : CompensationRun) (shape : run.running = running2 u p hX hY rx ry) :
    Feature.Compensation.endsRun ctx (cX u p hX) run = false ∧ Feature.Compensation.endsRun ctx (cY u p hY) run = false :=
  ⟨endsRun_beside ctx run (by rw [shape]; simp) (cX_ne_cY u p hX hY),
    endsRun_beside ctx run (by rw [shape]; simp) (cX_ne_cY u p hX hY).symm⟩

theorem comp2_second_last (ctx : Ctx) (run : CompensationRun) (invariant : ctx.program.options.branchSchedule = .orderInvariant)
    (idle : run.pending.isEmpty = true) (shape : run.running = (running2 u p hX hY rx ry).erase (cX u p hX)) :
    Feature.Compensation.endsRun ctx (cY u p hY) run = true := by
  refine endsRun_last ctx _ run invariant idle ?_
  rw [shape]
  apply Std.ExtTreeMap.isEmpty_iff.mpr
  apply Std.ExtTreeMap.eq_empty_iff_forall_not_mem.mpr
  intro k mem
  simp only [Std.ExtTreeMap.mem_erase, Std.ExtTreeMap.mem_insert, Std.ExtTreeMap.not_mem_empty, or_false] at mem
  obtain ⟨notY, notX, either⟩ := mem
  rcases either with h | h
  · exact notY h
  · exact notX h

theorem comp2_held_apart :
    (running2 u p hX hY rx ry).erase (cY u p hY) ≠ (running2 u p hX hY rx ry).erase (cX u p hX) :=
  held_apart _ (by simp) (cX_ne_cY u p hX hY)

/-- After `X` left, the run still runs `cY`. -/
theorem comp2_busy : ((running2 u p hX hY rx ry).erase (cX u p hX)).isEmpty = false :=
  Std.ExtTreeMap.isEmpty_eq_false_iff.mpr fun empty =>
    (Std.ExtTreeMap.eq_empty_iff_forall_not_mem.mp empty) (cY u p hY)
      (Std.ExtTreeMap.mem_erase.mpr ⟨fun h => cX_ne_cY u p hX hY (Std.LawfulEqCmp.compare_eq_iff_eq.mp h), by simp⟩)

/-- `advance_beside` on the probe's shape after `X` left: the run it finds still runs `cY`, so it begins nothing and
stores the run holding `cY` alone. The lookup premise `found` stays open (`release_found` gives it under `Tame`). -/
theorem comp2_advance_beside (ctx : Ctx) (scope : ScopeOccurrenceId) (trigger : OccurrenceName) (state : State) (fuel : Nat)
    (run : CompensationRun)
    (found : (state.slots.compensation.runMap[({ scope, trigger } : RunKey)]?).map (·.toRun { scope, trigger }) = some run)
    (idle : run.pending.isEmpty = true) (shape : run.running = (running2 u p hX hY rx ry).erase (cX u p hX)) :
    type_of% (advance_beside ctx scope trigger state fuel run found idle (shape ▸ comp2_busy u p hX hY rx ry)) :=
  advance_beside ctx scope trigger state fuel run found idle (shape ▸ comp2_busy u p hX hY rx ry)

end Comp2

end K5bGroup.CompensationGroup
