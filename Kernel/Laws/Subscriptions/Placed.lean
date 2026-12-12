module

public import Kernel.Laws.Step.Contract
public import Kernel.Laws.Hooks
public import Kernel.Laws.State.Wait

/-! # Laws of subscriptions: where an armed subscription stands

What `Kernel.Laws.Subscriptions` reads of an arming without opening a body: where an Event-Based Gateway's arm and a
boundary stand in the program (`Laws.IL.Reservable`, `Laws.State.Declares`, `Laws.Flow.Lists`), and that the item an
evaluation rekinds stands open as a Conditional (`Stored`). Split from `Kernel.Laws.Subscriptions` along that contract
(guard 10). Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.Subscriptions

open Kernel

/-- An Event-Based Gateway's arm subscribes a catch Event, a catching element without an envelope. -/
theorem gatewayArm_reservable {program : Program} {flow : FlowId} {element : ElementId} {subscription : Subscription}
    (found : ((program.target? flow).bind program.element?).bind (fun target =>
      target.event?.bind fun (header, event) => event.catch?.map (header.id, ·)) = some (element, subscription)) :
    Laws.IL.Reservable program element := by
  obtain ⟨target, located, typed⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨id, -, finds⟩ := Option.bind_eq_some_iff.mp located
  obtain ⟨⟨header, event⟩, isEvent, caught⟩ := Option.bind_eq_some_iff.mp typed
  obtain ⟨_, held, same⟩ := Option.map_eq_some_iff.mp caught
  obtain ⟨headed, bare⟩ := Laws.Step.event?_bare isEvent
  have named : header.id = element := congrArg Prod.fst same
  have catches : Laws.IL.Catches target := .inl (by rw [isEvent]; simp [held])
  exact .inr ⟨target, Laws.IL.element?_mem finds, headed ▸ named, bare, catches⟩

/-- An Event-Based Gateway's arm subscribes the catch Event its flow targets. -/
theorem gatewayArm_target {program : Program} {flow : FlowId} {element : ElementId} {subscription : Subscription}
    (found : ((program.target? flow).bind program.element?).bind (fun target =>
      target.event?.bind fun (header, event) => event.catch?.map (header.id, ·)) = some (element, subscription)) :
    program.target? flow = some element := by
  obtain ⟨target, located, typed⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨id, targeted, finds⟩ := Option.bind_eq_some_iff.mp located
  obtain ⟨⟨header, event⟩, isEvent, caught⟩ := Option.bind_eq_some_iff.mp typed
  obtain ⟨_, -, same⟩ := Option.map_eq_some_iff.mp caught
  have named : header.id = element := congrArg Prod.fst same
  rw [targeted, ← named, ← (Laws.Step.event?_bare isEvent).1, Laws.IL.element?_header finds]

/-- An Event-Based Gateway's arm subscribes a catch Event that `Program.element?` finds under its identifier. -/
theorem gatewayArm_declared {program : Program} {flow : FlowId} {element : ElementId} {subscription : Subscription}
    {gateway : OccurrenceId}
    (found : ((program.target? flow).bind program.element?).bind (fun target =>
      target.event?.bind fun (header, event) => event.catch?.map (header.id, ·)) = some (element, subscription)) :
    Laws.State.Declares program (.arm gateway) element := by
  obtain ⟨target, located, typed⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨id, -, finds⟩ := Option.bind_eq_some_iff.mp located
  obtain ⟨⟨header, event⟩, isEvent, caught⟩ := Option.bind_eq_some_iff.mp typed
  obtain ⟨_, held, same⟩ := Option.map_eq_some_iff.mp caught
  have named : header.id = element := congrArg Prod.fst same
  have finds' : program.element? element = some target := by
    rw [← named, ← (Laws.Step.event?_bare isEvent).1, Laws.IL.element?_header finds]; exact finds
  show ((((program.element? element).bind (·.event?)).bind (·.2.catch?)).isSome = true)
  rw [finds']
  simp [isEvent, held]

/-- An outgoing flow of the boundary `Program.boundary?` finds is one its identifier lists. -/
theorem boundary_lists {program : Program} {id : ElementId} {host : Element} {boundary : Boundary} {flow : FlowId}
    (found : program.boundary? id = some (host, boundary)) (inside : flow ∈ boundary.outgoing) :
    Laws.Flow.Lists program id flow := by
  obtain ⟨member, envelope, declaration⟩ := Laws.IL.boundary?_declared found
  obtain ⟨has, declared, named⟩ := declaration
  exact .inr ⟨host, member, envelope, has, boundary, declared, named, inside⟩

/-- An item `evaluateItem` reads, when a Conditional, stands open under its identifier as one, so the rekind of its last
value rekinds a Conditional (`SubscriptionsOps.rekindConditional`). -/
def Stored (state : State) (item : OpenItem) : Prop :=
  item.kind.view.conditional.isSome = true →
    ∃ stored ∈ itemList state.openItems, stored.id = item.id ∧ stored.kind.view.conditional.isSome = true

/-- An open item is stored. -/
theorem Stored.of_mem {state : State} {item : OpenItem} (member : item ∈ itemList state.openItems) : Stored state item :=
  fun conditional => ⟨item, member, rfl, conditional⟩

/-- A Conditional's rekind keeps every item stored: it rekinds a Conditional's under its key, if any, to a Conditional. -/
theorem Stored.rekind {state : State} {id : ItemKey} {detail : ConditionalWaitDetail} {item : OpenItem}
    (stored : Stored state item) : Stored (state.rekindItem id (.conditional detail)) item := fun conditional => by
  obtain ⟨found, member, same, waits⟩ := stored conditional
  obtain ⟨key, at_⟩ := Laws.State.mem_itemList.mp member
  rw [Laws.State.rekindItem_eq]
  have lookup := Std.ExtTreeMap.getElem?_modify (t := state.openItems) (k := id) (k' := key)
    (f := fun item => { item with kind := .conditional detail })
  split at lookup
  · rename_i hit
    obtain rfl : id = key := Std.LawfulEqOrd.eq_of_compare hit
    rw [at_] at lookup
    exact ⟨{ found with kind := .conditional detail }, Laws.State.mem_itemList.mpr ⟨id, by simpa using lookup⟩, same,
      by simp [Laws.State.conditional_view]⟩
  · rw [at_] at lookup
    exact ⟨found, Laws.State.mem_itemList.mpr ⟨key, lookup⟩, same, waits⟩

end Kernel.Laws.Subscriptions
