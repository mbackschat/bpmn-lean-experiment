module

public import Kernel.State.Slots

/-! # Open items

The open-item map (KD1): an item's structural key and its order, the item itself, the map keyed by it, and the two
readings of the map, as a set in key order (`itemList`) and in the order the items opened (`itemsInOrder`). Part
of `Kernel.State`, which re-exports it.
-/

public section

namespace Kernel

/-- The role an open item plays for its occurrence (KD1's item role). -/
inductive ItemRole where
  /-- What a begun occurrence waits on (`State.openItem`). -/
  | wait
  /-- A subscription holding its occurrence's reservation (`State.openSubscription`). -/
  | subscription
  deriving DecidableEq

/-- The role's place in `ItemKey`'s order. -/
def ItemRole.index : ItemRole → Nat
  | .wait => 0
  | .subscription => 1

/-- An open item's structural key (KD1): the occurrence it waits for or reserves, its role and a per-occurrence
ordinal, issued by `State.itemOrdinals`. -/
structure ItemKey where
  occurrence : OccurrenceId
  role : ItemRole
  ordinal : Issue
  deriving DecidableEq

/-- The occurrence, then the role, then the issue, oriented (`orientCmp`). -/
instance : Ord ItemKey where
  compare := compareLex (compareOn (·.occurrence)) (orientCmp <| compareLex (compareOn (·.role.index)) (compareOn (·.ordinal))).val

/-- `OpenItems` needs a transitive order; the map's lemmas also need a lawful one. Both stay beside the order they
are about, proved inline, since an executable module holds no theorem (guard 6). -/
instance : Std.TransOrd ItemKey := inferInstanceAs <| Std.TransCmp (compareLex _ (orientCmp (compareLex _ _)).val)

instance : Std.LawfulEqOrd ItemKey where
  eq_of_compare {a b} h := by
    have h : compareLex (compareOn fun key : ItemKey => key.occurrence) (orientCmp <|
        compareLex (compareOn fun key : ItemKey => key.role.index) (compareOn fun key : ItemKey => key.ordinal)).val a b =
        .eq := h
    rw [compareLex_eq_eq] at h
    have rest := ((orientCmp <| compareLex (compareOn fun key : ItemKey => key.role.index)
        (compareOn fun key : ItemKey => key.ordinal)).property a b).mp h.2
    rw [compareLex_eq_eq] at rest
    obtain ⟨occurrence, role, ordinal⟩ := a
    obtain ⟨occurrence', role', ordinal'⟩ := b
    have roles : role.index = role'.index := Std.LawfulEqOrd.eq_of_compare rest.1
    simp only [ItemKey.mk.injEq]
    refine ⟨Std.LawfulEqOrd.eq_of_compare h.1, ?_, Std.LawfulEqOrd.eq_of_compare rest.2⟩
    cases role <;> cases role' <;> simp_all [ItemRole.index]

/-- Why an open item stands where it does, chosen by the one opener that makes it (hub classes H5 and H19): every
reading of an item's attachment, passivity or reservation counter is a reading of its site, so a new reason to open an
item is a new case each reader must decide, never a flag a reader takes for another reason. A guarded type: its owners
match it, and every other module reads it through `host?`, `passive` and `role`. -/
inductive ItemSite where
  /-- What a begun occurrence waits on (`State.openItem`). -/
  | wait
  /-- A boundary's subscription on its host occurrence (`Feature.Subscriptions.openHost`). -/
  | boundary (host : OccurrenceId)
  /-- An Event-Based Gateway arm's subscription on the gateway's occurrence (`Feature.Subscriptions.gatewayArms`). -/
  | arm (gateway : OccurrenceId)
  /-- An Event Sub-Process start's subscription in the scope occurrence it may interrupt (`Feature.Subscriptions.openStarts`):
  it keeps no scope occurrence alive and is removed when its scope completes. -/
  | start
  /-- An asynchronous continuation's job, on its element's job counter (`Feature.Flow.openJob`). -/
  | job
  /-- A Multi-Instance instance's job (R-01), on the instance's own reservation on its element's counter
  (`State.openInstanceJob`): its run begins that reservation. -/
  | staged
  /-- The Timer of the timeout listener `listener` on the User Task occurrence `task` (R-N4), on the task's job counter
  (`Feature.Work.openTimers`): CIB's job of the task's activity, which leaves the task waiting when it runs
  (`TimerTaskListenerJobHandler.java:38-54`) and goes with it. -/
  | timeout (task : OccurrenceId) (listener : String)
  /-- A Signal delivery job (R-35) on the catch's job counter, hanging on `host`, the catch's begun occurrence or its
  Event-Based Gateway's, and going with it (`Feature.Subscriptions.scheduleDelivery`). -/
  | delivery (host : OccurrenceId)

/-- What a site says of its item, read in one place. -/
structure SiteView where
  /-- The occurrence an item hangs on and goes with: a boundary's host, an arm's gateway, a timeout's task. -/
  host : Option OccurrenceId := none
  /-- Whether the item keeps no scope occurrence alive: an Event Sub-Process start's alone. No occurrence of its own holds
  it, but the scope occurrence it waits in, whose variables are therefore its local ones to a correlation criterion
  (`Feature.Correlation.waitScope?`). -/
  passive : Bool := false
  /-- The counter a subscription's reservation numbers on (`State.openSubscription`): a job's or a timeout's on its
  element's job counter, any other on the element's own. -/
  role : ActivationRole := .element
  /-- The timeout listener the item's Timer is of. -/
  listener : Option String := none
  /-- Whether a failed run of the item's job reads its element's retry cycle (`Hooks.retryCycleOf`): a timeout's Timer and
  a Signal delivery job read none, CIB's job handlers of both being outside `DefaultJobRetryCmd.SUPPORTED_TYPES`. -/
  retryCycle : Bool := true

def ItemSite.siteView : ItemSite → SiteView
  | .boundary host => { host := some host }
  | .arm gateway => { host := some gateway }
  | .start => { passive := true }
  | .job => { role := .job }
  | .timeout task listener => { host := some task, role := .job, listener := some listener, retryCycle := false }
  | .delivery host => { host := some host, role := .job, retryCycle := false }
  | .wait | .staged => {}

def ItemSite.host? (site : ItemSite) : Option OccurrenceId := site.siteView.host
def ItemSite.passive (site : ItemSite) : Bool := site.siteView.passive
def ItemSite.role (site : ItemSite) : ActivationRole := site.siteView.role

/-- The site with its host renamed by `f` (`State.Rename`). -/
def ItemSite.mapHost (f : OccurrenceId → OccurrenceId) : ItemSite → ItemSite
  | .boundary host => .boundary (f host)
  | .arm gateway => .arm (f gateway)
  | .wait => .wait
  | .start => .start
  | .job => .job
  | .staged => .staged
  | .timeout task listener => .timeout (f task) listener
  | .delivery host => .delivery (f host)

/-- One open interaction. `id.occurrence` is the occurrence it waits for, or a subscription's reservation; the public
identity is the occurrence's activation of `element`. `site` says why it stands there (`ItemSite`). -/
structure OpenItem where
  id : ItemKey
  /-- The order position the item took when it opened (`State.issuePosition`, DC13): pending under the unit that opened it
  until the commit numbers it, which every site that reads the items in order reads (`itemsInOrder`), never the map's key
  order (KD1). -/
  position : Issue
  kind : OpenKind
  element : ElementId
  scope : ScopeOccurrenceId
  site : ItemSite := .wait

/-- The occurrence the item hangs on (`ItemSite.host?`): the boundary's host, the Event-Based Gateway of an arm. -/
def OpenItem.attachedTo (item : OpenItem) : Option OccurrenceId := item.site.host?

/-- Whether the item keeps no scope occurrence alive (`ItemSite.passive`), an Event Sub-Process start's. -/
def OpenItem.passive (item : OpenItem) : Bool := item.site.passive

/-- The flow an open item's token is committed to, read off its kind: an `after` job's (`JobPhaseView.flow`); none
for any other item. -/
def OpenItem.committedFlow (item : OpenItem) : Option FlowId := item.kind.view.job.bind (·.phase.view.flow)

/-- The open items, keyed by their structural key; a value's `id` is its key (`State.openItem`,
`State.openSubscription`). -/
abbrev OpenItems := TreeMap ItemKey OpenItem compare

/-- The open items of `items` in key order. -/
def itemList (items : OpenItems) : List OpenItem := items.toList.map (·.2)

/-- `items` in the order they opened, by `OpenItem.position` under the position order `le` (`Issue.notAfter`), a stable
sort of the key order they come in: for a part of the open items read off an index, which then reads in the order the
whole map's sort (`itemsInOrder`) gives that part, since a stable sort under a total preorder commutes with a filter. -/
def inOpenOrder (le : Issue → Issue → Bool) (items : List OpenItem) : List OpenItem :=
  items.mergeSort fun a b => le a.position b.position

/-- The open items of `items` in the order they opened (`inOpenOrder`): for every reading that depends on order. -/
def itemsInOrder (le : Issue → Issue → Bool) (items : OpenItems) : List OpenItem :=
  inOpenOrder le (itemList items)

end Kernel
