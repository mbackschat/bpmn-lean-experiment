module

public import Kernel.Laws.Subscriptions
public import Kernel.Laws.State.Fire
public import Kernel.Laws.State.Removal

/-! # Proofs: the draft, transitions and write log Subscriptions' operations leave

What a micro-step journals is its draft, the transitions of the units that ran and the write log (`journalOf`); Subscriptions'
operations keep whatever holds of them, which `Kernel.Proofs.Cancellation.Registered` reads for the registered hooks.
Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Proofs.Cancellation

open Kernel

/-- A draft without the two facts Subscriptions writes: the firings it dropped (`State.recordDropped`) and the items it
opened (`State.putItem`). -/
abbrev untraced (draft : Draft) : Draft := { draft with dropped := [], opened := [] }

/-- What a micro-step journals: its draft, but for the dropped firings and the opened items (`untraced`), the transitions of the units that
ran and the writes it logged. -/
abbrev journalOf (s : State) : Draft × TreeMap UnitKey Transition compare × List WriteEvent :=
  (untraced s.draft, s.transitions, s.writes)

private theorem signal_journal (s : State) (signal : Signal) : journalOf (s.signal signal) = journalOf s := by
  rw [Laws.State.signal_eq]

private theorem closeItem_journal (s : State) (id : ItemKey) : journalOf (s.closeItem id) = journalOf s := by
  rw [Laws.State.closeItem_eq]

private theorem disarm_journal (s : State) (host : OccurrenceId) : journalOf (s.disarm host) = journalOf s := by
  rw [Laws.State.disarm_def]

private theorem withdrawInside_journal (s : State) (scope : ScopeOccurrenceId) : journalOf (s.withdrawInside scope) = journalOf s := by
  rw [Laws.State.withdrawInside_eq]

private theorem withdrawOccurrence_journal (s : State) (id : OccurrenceId) : journalOf (s.withdrawOccurrence id) = journalOf s := by
  have kept := Laws.State.withdrawAll_kept (s.ownedBy id) ((s.closeOwnItems id).disarm id)
  rw [Laws.State.withdrawOccurrence_def]
  exact Prod.ext (congrArg untraced <| kept.draft.trans (by rw [Laws.State.disarm_def, Laws.State.closeOwnItems_def]))
    (Prod.ext (kept.transitions.trans (by rw [Laws.State.disarm_def, Laws.State.closeOwnItems_def]))
      (kept.writes.trans (by rw [Laws.State.disarm_def, Laws.State.closeOwnItems_def])))

private theorem withdrawHeld_journal (s : State) (scope : ScopeOccurrenceId) : journalOf (s.withdrawHeld scope) = journalOf s := by
  rw [Laws.State.withdrawHeld_eq]

private theorem withdrawHeldOf_journal (s : State) (id : OccurrenceId) : journalOf (s.withdrawHeldOf id) = journalOf s :=
  Laws.State.withdrawHeldOf_induction (fun t => journalOf t = journalOf s)
    (fun t scope same => (withdrawHeld_journal t scope).trans same) s id rfl

/-- Opening a subscription journals the item alone: its reservation journals nothing (`Laws.State.Reserves`). -/
private theorem openSubscription_journal (s : State) (kind : OpenKind)
    (element : ElementId) (scope : ScopeOccurrenceId) (site : ItemSite) :
    journalOf (s.openSubscription kind element scope site).1 = journalOf s := by
  rw [Laws.State.openSubscription_eq, Laws.State.putItem_eq]
  have reserves := Laws.State.reserve_reserves s element scope site.role
  refine Prod.ext ?_ (Prod.ext reserves.transitions reserves.writes)
  show untraced (s.reserve element scope site.role).1.draft = untraced s.draft
  rw [reserves.draft]

/-- Subscriptions' operations keep whatever holds of the draft, the transitions and the write log: they queue firings and completions, open, close,
withdraw and rekind items and disarm hosts, and a subscription reserves its occurrence, which journals nothing. -/
theorem subscriptionsOps_journal (program : Program) (keeps : Draft × TreeMap UnitKey Transition compare × List WriteEvent → Prop) :
    Laws.Subscriptions.SubscriptionsOps program fun s => keeps (journalOf s) where
  fire s _ _ same _ := by rw [signal_journal]; exact same
  recordDropped _ _ same := by rw [Laws.State.recordDropped_eq]; exact same
  rekindJob _ _ _ same _ _ := by rw [Laws.State.rekindItem_eq]; exact same
  rekindTimer _ _ _ same _ _ := by rw [Laws.State.rekindItem_eq]; exact same
  rekindConditional _ _ _ same _ := by rw [Laws.State.rekindItem_eq]; exact same
  disarm s host same := by rw [disarm_journal]; exact same
  openTimer s _ occurrence same _ _ _ _ _ _ _ := by rw [Laws.State.openItem_eq, Laws.State.putItem_eq]; exact same
  openMessage s _ occurrence same _ _ _ _ _ _ := by rw [Laws.State.openItem_eq, Laws.State.putItem_eq]; exact same
  openSignal s _ occurrence same _ _ _ _ _ _ := by rw [Laws.State.openItem_eq, Laws.State.putItem_eq]; exact same
  openConditional s _ occurrence same _ _ _ _ _ := by rw [Laws.State.openItem_eq, Laws.State.putItem_eq]; exact same
  subscribeTimer s _ _ _ _ same _ _ _ _ _ _ _ _ := by rw [openSubscription_journal]; exact same
  subscribeMessage s _ _ _ _ same _ _ _ _ _ _ _ := by rw [openSubscription_journal]; exact same
  subscribeSignal s _ _ _ _ same _ _ _ _ _ _ _ _ := by rw [openSubscription_journal]; exact same
  subscribeConditional s _ _ _ _ same _ _ _ _ _ _ _ := by rw [openSubscription_journal]; exact same
  follow s _ _ _ same _ _ := by
    rw [Laws.State.rekindItem_eq, openSubscription_journal]
    exact same
  subscribed s kind element scope site _ := by
    have reserves := Laws.State.reserve_reserves s element scope site.role
    rw [Laws.State.openSubscription_eq, Laws.State.putItem_eq]
    exact ⟨reserves.scopes, fun o inside => reserves.mem_of inside,
      by rw [Laws.State.reserve_slots (role := _)]⟩
  closeComplete s _ _ _ same _ _ _ := by rw [signal_journal, closeItem_journal]; exact same
  jobRelease s _ _ same _ _ _ _ _ := by rw [signal_journal, closeItem_journal]; exact same
  gatewayComplete s _ _ _ _ same _ _ _ := by rw [signal_journal, signal_journal, disarm_journal, closeItem_journal]; exact same
  interruptComplete s _ _ _ _ same _ _ _ := by
    rw [signal_journal, signal_journal, withdrawHeldOf_journal, withdrawOccurrence_journal, closeItem_journal]
    exact same
  reopenComplete s _ _ _ _ same _ _ _ _ _ _ := by rw [signal_journal, openSubscription_journal, closeItem_journal]; exact same
  occur s _ _ _ _ same _ _ _ _ := by rw [signal_journal]; exact same
  insideBegin s item _ _ _ same _ _ _ _ := by
    rw [signal_journal, withdrawHeld_journal, withdrawInside_journal]
    rcases Laws.State.withdrawHost_cases (s.closeItem item.id) item.scope with eq | ⟨host, eq⟩ <;> rw [eq]
    · rw [closeItem_journal]; exact same
    · rw [disarm_journal, closeItem_journal]; exact same
  insideStand s item _ _ _ same _ _ _ := by
    rw [signal_journal, withdrawHeld_journal, withdrawInside_journal]
    rcases Laws.State.withdrawHost_cases (s.closeItem item.id) item.scope with eq | ⟨host, eq⟩ <;> rw [eq]
    · rw [closeItem_journal]; exact same
    · rw [disarm_journal, closeItem_journal]; exact same
  insideInterrupt s item _ _ _ same _ := by
    rw [signal_journal, signal_journal, withdrawHeld_journal, withdrawInside_journal]
    rcases Laws.State.withdrawHost_cases (s.closeItem item.id) item.scope with eq | ⟨host, eq⟩ <;> rw [eq]
    · rw [closeItem_journal]; exact same
    · rw [disarm_journal, closeItem_journal]; exact same
  closeBegin s _ _ _ _ same _ _ _ _ := by rw [signal_journal, closeItem_journal]; exact same
  reopenBegin s _ _ _ _ _ same _ _ _ _ _ _ _ := by rw [signal_journal, openSubscription_journal, closeItem_journal]; exact same
  bareBegin s _ _ _ _ same _ _ := by rw [signal_journal]; exact same
  jobBegin s _ _ same _ _ _ := by rw [signal_journal, signal_journal, closeItem_journal]; exact same
  jobHandler s _ _ _ same _ _ _ _ := by rw [signal_journal, signal_journal, closeItem_journal]; exact same
  jobOccur s _ _ _ same _ _ _ := by rw [signal_journal, signal_journal, closeItem_journal]; exact same
  withdrawCancel s _ same := by rw [signal_journal, withdrawHeldOf_journal, withdrawOccurrence_journal]; exact same
  write s _ _ _ same := by rw [signal_journal]; exact same
  closeCancel s _ same _ := by rw [signal_journal, closeItem_journal]; exact same
  reopenCancel s _ _ same _ _ _ _ _ := by rw [signal_journal, openSubscription_journal, closeItem_journal]; exact same
  closeCancelBegin s _ _ _ _ same _ _ _ := by rw [signal_journal, signal_journal, closeItem_journal]; exact same
  reopenCancelBegin s _ _ _ _ _ same _ _ _ _ _ _ := by
    rw [signal_journal, signal_journal, openSubscription_journal, closeItem_journal]; exact same
  schedule s _ _ _ same _ _ _ _ _ := by rw [openSubscription_journal]; exact same
  deliver s _ _ _ _ same _ _ _ _ := by rw [signal_journal, signal_journal, closeItem_journal]; exact same

/-- Subscriptions' operations keep whatever holds of the draft but for the dropped firings and the opened items. -/
theorem subscriptionsOps_draft (program : Program) (keeps : Draft → Prop) :
    Laws.Subscriptions.SubscriptionsOps program fun s => keeps (untraced s.draft) :=
  subscriptionsOps_journal program fun journal => keeps journal.1

/-- Subscriptions' operations keep the transitions. -/
theorem subscriptionsOps_transitions (program : Program) (transitions : TreeMap UnitKey Transition compare) :
    Laws.Subscriptions.SubscriptionsOps program fun s => s.transitions = transitions :=
  subscriptionsOps_journal program fun journal => journal.2.1 = transitions

/-- Subscriptions' operations log no write. -/
theorem subscriptionsOps_writes (program : Program) (writes : List WriteEvent) :
    Laws.Subscriptions.SubscriptionsOps program fun s => s.writes = writes :=
  subscriptionsOps_journal program fun journal => journal.2.2 = writes

end Kernel.Proofs.Cancellation
