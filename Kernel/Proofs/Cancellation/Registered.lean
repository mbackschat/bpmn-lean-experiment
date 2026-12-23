module

public import Kernel.Proofs.Cancellation
public import Kernel.Proofs.Cancellation.Draft
public import Kernel.Proofs.Step.Contract
public import Kernel.Proofs.State
public import Kernel.Proofs.Frame.Both
public import Kernel.Laws.State.Fire
public import Kernel.Laws.Registry
import Kernel.Laws.State.Counters
import Kernel.Laws.State.Attached

/-! # Proofs: cancellation over the registered hooks

The registered hooks keep a property carried beside `Laws.State.WellFormed` when the state operations they apply keep
it (`Alongside`): each feature's operations record of `WellFormed` and the property follows from its record of
`WellFormed` and `Alongside`, and the registered hooks' contract follows from the feature records
(`Proofs.Step.registered_contract`). The cancellation lane instantiates it at the before-state's scope occurrences
(`KeepsScopes`), which gives `SubtreeRemoved Registry.hooks`, and at an input's end facts from its start
(`Laws.Step.EndsKept`), which gives `RemovedEndOnce Registry.hooks`. Both take the records and phases of `WellFormed`
as arguments, which `Kernel.Proofs.Step` fills, since that module imports this one. Nothing executable imports this
module.
-/

@[expose] public section

namespace Kernel.Proofs.Cancellation

variable {le : Issue → Issue → Bool}

open Kernel
open Kernel.Laws.State (WellFormed)
open Kernel.Laws.Step (Operations)
open Kernel.Proofs.Frame

/-! ## Each feature's operations record beside `WellFormed` -/

section Alongside

variable {rel : State → Prop}

theorem operations_alongside {rel : Program → State → Prop} (side : ∀ program, FrameAlongside program (rel program))
    (ops : Operations WellFormed) : Operations fun program s => WellFormed program s ∧ rel program s where
  variablesHoused program s holds := ops.variablesHoused program s holds.1
  rootStands program s holds := ops.rootStands program s holds.1
  setVariable program s target name value holds stands := ⟨ops.setVariable program s target name value holds.1 stands,
    (side program).setVariable s target name value holds.1 holds.2⟩
  setUnoffered program s target name value holds stands := ⟨ops.setUnoffered program s target name value holds.1 stands,
    by rw [Laws.State.setUnoffered_eq]; exact (side program).frame s _ .same holds.2⟩
  removeVariable program s target name holds :=
    ⟨ops.removeVariable program s target name holds.1, (side program).removeVariable s target name holds.1 holds.2⟩
  recordWrites program s facts holds := ⟨ops.recordWrites program s facts holds.1, (side program).recordWrites facts holds.2⟩
  holdTransient program s target name holds :=
    ⟨ops.holdTransient program s target name holds.1, by rw [Laws.State.holdTransient_eq]; exact (side program).frame s _ .same holds.2⟩
  rewriteFrames program s chain holds :=
    ⟨ops.rewriteFrames program s chain holds.1, by rw [Laws.State.rewriteFrames_eq]; exact (side program).frame s _ .same holds.2⟩

/-- Closing an item keeps every occurrence. -/
private theorem closed_occurrences {s : State} {id : ItemKey} :
    ∀ occurrence ∈ s.occurrences, occurrence ∈ (s.closeItem id).occurrences :=
  fun _ inside => by rw [Laws.State.closeItem_eq]; exact inside

/-- An open item's scope occurrence stands once any item is closed, which keeps the scope occurrences. -/
theorem item_stands {program : Program} {s : State} {item : OpenItem} (formed : WellFormed program s)
    (member : item ∈ itemList s.openItems) {id : ItemKey} : Laws.Step.ScopeStands (s.closeItem id) item.scope := by
  rw [Laws.State.closeItem_eq]
  exact List.mem_map.mp (formed.owned.itemScopes item member)

/-- Work linked to what an open item of a well-formed state waits on is anchored in the item's scope occurrence of
any state that keeps the item's occurrences: the item's reservation lies there (`Owned.itemOccurrences`). -/
theorem item_anchored {inv : State → Prop} {program : Program} {s t : State} {item : OpenItem} {element : ElementId}
    (formed : WellFormed program s) (member : item ∈ itemList s.openItems)
    (kept : ∀ occurrence ∈ s.occurrences, occurrence ∈ t.occurrences)
    (linked : Laws.Flow.Linked program item.element element) : Laws.Flow.Anchored inv program t element item.scope := by
  obtain ⟨occurrence, inside, facts⟩ := formed.owned.itemOccurrences item member
  exact ⟨item.element, linked, .inl (.inl ⟨occurrence, kept _ inside, facts.2.2, facts.2.1⟩)⟩

theorem workOps_alongside {program : Program} (side : FrameAlongside program rel) (occurs : OccursAlongside program rel)
    (ops : Laws.Work.WorkOps program (WellFormed program)) :
    Laws.Work.WorkOps program fun s => WellFormed program s ∧ rel s where
  write s scope writes rule holds := ⟨ops.write s scope writes rule holds.1, side.signal holds.2 _⟩
  complete s item leave writes rule holds open_ kind unstarted unnamed :=
    ⟨ops.complete s item leave writes rule holds.1 open_ kind unstarted unnamed, side.signal holds.2 _ (unplacing := Laws.Step.placing_complete unnamed)⟩
  completeOwner s scope occurrence leave writes rule holds member owned link unnamed :=
    ⟨ops.completeOwner s scope occurrence leave writes rule holds.1 member owned link unnamed,
      side.signal holds.2 _ (unplacing := Laws.Step.placing_complete unnamed)⟩
  raise s item owner code message patch holds member effect present same :=
    ⟨ops.raise s item owner code message patch holds.1 member effect present same, by
      rw [Laws.State.raiseCarrying_eq]
      exact side.raise _ _ _ (Laws.State.offered_wellFormed holds.1 _) (Laws.State.isCancel_error _ _)
        (.inl ((holds.1.owned.itemOccurrences item member).imp fun _ ⟨inside, _, rest⟩ => ⟨inside, rest⟩))
        (side.frame _ _ (Proofs.Frame.offered_unmoved s _) holds.2)⟩
  cancel s holds := ⟨ops.cancel s holds.1, side.signal holds.2 _⟩
  decide s fact holds := ⟨ops.decide s fact holds.1, by rw [Laws.State.recordDecision_eq]; exact side.frame s _ .same holds.2⟩
  rekindEffect s id detail holds keep :=
    ⟨ops.rekindEffect s id detail holds.1 keep, by rw [Laws.State.rekindItem_eq]; exact side.frame s _ (.same (reachStep := .shift _ _ rfl rfl rfl)) holds.2⟩
  rekindIncident s id detail holds keep :=
    ⟨ops.rekindIncident s id detail holds.1 keep, by rw [Laws.State.rekindItem_eq]; exact side.frame s _ (.same (reachStep := .shift _ _ rfl rfl rfl)) holds.2⟩
  rekindUserTask s id detail holds keep :=
    ⟨ops.rekindUserTask s id detail holds.1 keep, by rw [Laws.State.rekindItem_eq]; exact side.frame s _ (.same (reachStep := .shift _ _ rfl rfl rfl)) holds.2⟩
  workKind s item holds member waits := ops.workKind s item holds.1 member waits
  activity := ops.activity
  distinct s holds := ops.distinct s holds.1
  queued := ops.queued
  kept := ops.kept
  completeBegun s occurrence leave writes rule holds member begun unnamed :=
    ⟨ops.completeBegun s occurrence leave writes rule holds.1 member begun unnamed, side.signal holds.2 _ (unplacing := Laws.Step.placing_complete unnamed)⟩
  housed s occurrence holds member := ops.housed s occurrence holds.1 member
  recordWrites s facts holds := ⟨ops.recordWrites s facts holds.1, side.recordWrites facts holds.2⟩
  hold s held holds member begun := ⟨ops.hold s held holds.1 member begun, side.hold holds.1 holds.2 member begun⟩
  bind s locals occurrence holds member :=
    ⟨ops.bind s locals occurrence holds.1 member, by rw [Laws.State.bindLocals_eq]; exact side.frame s _ .same holds.2⟩
  enter s element locals occurrence holds member begun named unscoped unowned :=
    have entered := ops.enter s element locals occurrence holds.1 member begun named unscoped unowned
    ⟨⟨entered.1, side.enterScope s _ _ _ _ holds.1 (holds.1.owned.occurrenceScopes _ member)
      (named ▸ Laws.Flow.Anchored.occurrence member) (.inl ⟨occurrence, member, rfl, begun, named.symm, rfl, unowned⟩)
      (fun _ => unscoped) holds.2⟩,
      entered.2⟩
  openUserTask s detail occurrence holds member begun unstarted role activity :=
    have opened := ops.openUserTask s detail occurrence holds.1 member begun unstarted role activity
    ⟨⟨opened.1, side.openItem holds.2 holds.1.issuer _ occurrence⟩, opened.2⟩
  openTimeout s detail occurrence listener holds member begun declared :=
    have opened := ops.openTimeout s detail occurrence listener holds.1 member begun declared
    ⟨⟨opened.1, side.openTimer occurs holds.1 holds.2 _ _ _ _ (.inr ⟨_, _, rfl⟩)
      (List.mem_map.mp (holds.1.owned.occurrenceScopes _ member)) (Laws.Flow.Anchored.occurrence member)⟩, opened.2⟩
  closeTimeout s item holds member timed :=
    ⟨ops.closeTimeout s item holds.1 member timed, side.signal (side.closeItem holds.2 item.id) _
      (unplacing := Laws.Step.placing_complete fun _ same => by cases same; rfl)⟩
  followTimeout s item next holds member timed :=
    have isTimer : item.kind.view.timer.isSome = true := by obtain ⟨_, found, _⟩ := timed; rw [found]; rfl
    ⟨ops.followTimeout s item next holds.1 member timed, side.signal (side.openTimer occurs
      (Laws.State.closeItem_fired holds.1 member).1 (side.closeItem holds.2 item.id) _ _ _ _
      ((holds.1.sited item member).2.2.1 isTimer) (item_stands holds.1 member)
      (item_anchored holds.1 member closed_occurrences (.inl rfl))) _
      (unplacing := Laws.Step.placing_complete fun _ same => by cases same; rfl)⟩
  openMessage s detail occurrence holds member begun unstarted role activity :=
    have opened := ops.openMessage s detail occurrence holds.1 member begun unstarted role activity
    ⟨⟨opened.1, side.openItem holds.2 holds.1.issuer _ occurrence⟩, opened.2⟩
  openEffect s detail occurrence holds member begun unstarted role activity :=
    have opened := ops.openEffect s detail occurrence holds.1 member begun unstarted role activity
    ⟨⟨opened.1, side.openItem holds.2 holds.1.issuer _ occurrence⟩, opened.2⟩
  crossJob s occurrence holds member :=
    ⟨ops.crossJob s occurrence holds.1 member, by
      rw [Laws.State.crossJob_eq]
      split
      · exact side.activate holds.2 holds.1.issuer _ _ _
      · exact holds.2⟩
  enterCalled s call variables definition businessKey holds member begun role activity unowned :=
    have entered := ops.enterCalled s call variables definition businessKey holds.1 member begun role activity unowned
    ⟨⟨entered.1, occurs.enterCalled s call variables definition businessKey holds.1 member begun role activity unowned holds.2⟩,
      entered.2⟩
  begin s element scope holds stands called :=
    ⟨ops.begin s element scope holds.1 stands called, side.signalBegin _ _ holds.1 (.fresh rfl rfl)
      ⟨⟨element, .inl rfl, .inl (.inr (.inr (.inr (.inl called))))⟩, fun _ _ none => (by cases none),
        fun _ none => by cases none⟩ holds.2⟩

/-- A job opened beside `WellFormed` in a scope occurrence that stands, for an element the scope occurrence declares or
a boundary of one, keeps `rel`. -/
private theorem openJob_alongside {srel : State → Prop} {program : Program} (side : FrameAlongside program rel srel)
    (occurs : OccursAlongside program rel) {s : State} (holds : WellFormed program s ∧ rel s) (detail : JobDetail)
    {element : ElementId} {scope : ScopeOccurrenceId} (stands : ∃ entry ∈ s.scopes, entry.id = scope)
    (declared : ∃ child ∈ s.childrenOf program scope, ∃ host, program.element? child.header.id = some host ∧
      host.declares element = true) (released : Option FlowSource := none) :
    rel (s.openSubscription (.job detail) element scope .job released).1 :=
  side.openJob (released := released) occurs holds.1 holds.2 _ element scope .job (by simp)
    (by obtain ⟨entry, inside, named⟩ := stands; exact ⟨entry, inside, named⟩) (by
      obtain ⟨child, member, hosted⟩ := declared
      obtain ⟨host, found, declares⟩ := hosted
      have same := Laws.IL.element?_header found
      -- A boundary is anchored by its host, the scope occurrence's child, through the host's envelope.
      rcases Laws.IL.declares_eq_true.mp declares with named | ⟨envelope, has, within⟩
      · exact ⟨element, .inl rfl, .inl (.inr (.inr (.inl ⟨stands, child, member, same.symm.trans named⟩)))⟩
      · obtain ⟨boundary, inside, named⟩ := within
        exact ⟨child.header.id, .inr (.inr (.inr (.inl ⟨host, envelope, found, has, boundary, inside, named⟩))),
          .inl (.inr (.inr (.inl ⟨stands, child, member, rfl⟩)))⟩)

/-- Flow's record beside `WellFormed`, an outflow's flows read off states that kept `srel` beside it. -/
theorem flowOps_alongside {srel : State → Prop} {program : Program} (side : FrameAlongside program rel srel)
    (occurs : OccursAlongside program rel) (ops : Laws.Flow.FlowOps program (WellFormed program)) :
    Laws.Flow.FlowOps program (fun s => WellFormed program s ∧ rel s) fun s => WellFormed program s ∧ srel s where
  emit s occurrence flows source holds stands flowing continues :=
    ⟨ops.emit s occurrence flows source holds.1 stands flowing (continues.mono fun _ held => held.1),
      side.emit s occurrence flows source holds.1 stands flowing continues holds.2⟩
  complete s occurrence leave writes rule holds member begun offered :=
    ⟨ops.complete s occurrence leave writes rule holds.1 member begun (offered.mono fun _ held => held.1),
      side.complete s _ leave writes rule (.inl offered) holds.2⟩
  openBefore s element scope incoming dueMs priority holds stands declared ends :=
    ⟨ops.openBefore s element scope incoming dueMs priority holds.1 stands declared ends,
      openJob_alongside side occurs holds _ stands declared⟩
  openAfter s element scope flow source dueMs priority holds stands declared numbered :=
    ⟨ops.openAfter s element scope flow source dueMs priority holds.1 stands declared numbered,
      openJob_alongside side occurs holds _ stands declared source⟩
  openFinish s element scope dueMs priority holds stands declared outflowless :=
    ⟨ops.openFinish s element scope dueMs priority holds.1 stands declared outflowless,
      openJob_alongside side occurs holds _ stands declared⟩

theorem joinOps_alongside {program : Program} (side : FrameAlongside program rel)
    (ops : Laws.Flow.JoinOps program (WellFormed program) Laws.State.Settled) :
    Laws.Flow.JoinOps program (fun s => WellFormed program s ∧ rel s) Laws.State.Settled where
  park s waiting holds waits target := ⟨ops.park s waiting holds.1 waits target, side.park s waiting holds.1 waits holds.2⟩
  unpark s consumed holds :=
    ⟨ops.unpark s consumed holds.1, side.frame s _ (by
      have reported := unpark_parkedStep s consumed
      rw [Laws.State.unpark_eq] at reported ⊢
      exact .same (parked := fun _ kept => Laws.State.mem_parkedList_unconsumed kept)
        (idle := .unmark (marked := [])
          (by rw [Laws.State.busyMark_nil] <;> rfl) rfl fun _ inside => inside) (parkedStep := reported)
          (reachStep := .shift [] _ (by simp only [Laws.State.reachMark_nil] <;> rfl) rfl rfl)) holds.2⟩
  parked s waiting holds member := ops.parked s waiting holds.1 member
  begun s occurrence holds member begun := ops.begun s occurrence holds.1 member begun
  reparked := ops.reparked
  unparked := ops.unparked
  keyed s occurrence holds member := ops.keyed s occurrence holds.1 member
  elementKeyed s occurrence holds member := ops.elementKeyed s occurrence holds.1 member
  complete s id leave writes rule holds settled offered :=
    ⟨ops.complete s id leave writes rule holds.1 settled (offered.mono fun _ held => held.1),
      side.complete s id leave writes rule (.inl offered) holds.2⟩
  completed := ops.completed

/-- Leaving a scope occurrence keeps no instance entry it did not have. -/
private theorem leaveScope_entries (s : State) (scope : ScopeOccurrenceId) :
    Laws.State.Keyed.Sub (s.leaveScope le scope).slots.instances s.slots.instances := by
  rw [Laws.State.leaveScope_slots_eq]
  obtain ⟨_, shape⟩ := Laws.State.clearInside_eq (le := le) s scope []
  rw [shape]
  exact (Laws.State.Keyed.Sub.filter _ _).trans (Laws.State.Keyed.Sub.erase _ _)

/-- The bodies' slot records after `next` is set in a state `t`: each held in `t`, or `next`, anchored in `t`. -/
private theorem setRun_anchored {inv : State → Prop} {program : Program} {t : State} {next : MultiInstanceRun}
    (anchored : Laws.Flow.Anchored inv program t next.element next.scope) :
    ∀ run ∈ (Feature.MultiInstance.setRun t next).slots.multiInstances,
      Laws.Flow.Anchored inv program t run.element run.scope := fun run member => by
  rcases Proofs.MultiInstance.mem_setRun member with ⟨old, _⟩ | rfl
  · exact ⟨run.element, .inl rfl, .inl (.inr (.inr (.inr (.inr (.inl ⟨run, old, rfl, rfl⟩)))))⟩
  · exact anchored

/-- Multi-Instance's record beside `WellFormed`, through `Alongside`'s instance leave and run replacement. -/
theorem multiInstanceOps_alongside {program : Program} (side : Alongside program rel)
    (instances : InstancesAlongside program rel)
    (ops : Laws.MultiInstance.BodyOps program (WellFormed program) Laws.State.Settled) :
    Laws.MultiInstance.BodyOps program (fun s => WellFormed program s ∧ rel s) Laws.State.Settled where
  issued s holds := ops.issued s holds.1
  keyed s holds := ops.keyed s holds.1
  slotScopesIssued s holds := ops.slotScopesIssued s holds.1
  record le s run index scope how results holds member slot stands fits := by
    have recorded := ops.record le s run index scope how results holds.1 member slot stands fits
    have parentOf := fun entry inside named =>
      ((holds.1.settled.placed run member _ (List.mem_of_getElem? slot)).2 entry inside named).1
    obtain ⟨entry, inside, named⟩ := List.mem_map.mp stands
    subst named
    obtain ⟨left, -, frame⟩ := Laws.State.leaveChild_wellFormed holds.1 inside (parentOf entry inside rfl)
    have held : Laws.Flow.Anchored (fun t => WellFormed program t ∧ rel t) program (s.leaveScope le entry.id)
        run.element run.scope :=
      Laws.Flow.Anchored.weaken holds ⟨run.element, .inl rfl, .inl (.inr (.inr (.inr (.inr (.inl ⟨run, member, rfl,
        rfl⟩)))))⟩ (Laws.State.leaveScope_grows holds.1.distinct.scopesKeyed entry.id)
        (fun _ present => frame.scopesSubset present) (leaveScope_entries s entry.id)
    refine ⟨⟨recorded.1, ?_⟩, recorded.2⟩
    rw [Laws.MultiInstance.leftWith, Laws.MultiInstance.setRun_eq]
    exact side.runs _ _ _ left (setRun_anchored held) (side.leaveInstance le s run entry.id holds.1 member
      (List.mem_of_getElem? slot) stands holds.2)
  bodies s run holds member := ops.bodies s run holds.1 member
  placed s run holds member := ops.placed s run holds.1 member
  coherent s run holds member := ops.coherent s run holds.1 member
  complete s id leave writes rule holds settled unnamed :=
    ⟨ops.complete s id leave writes rule holds.1 settled unnamed, side.signal holds.2 _ (unplacing := Laws.Step.placing_complete unnamed)⟩
  begun s occurrence holds member begun := ops.begun s occurrence holds.1 member begun
  housed s occurrence holds member := ops.housed s occurrence holds.1 member
  keys s occurrence holds member := ops.keys s occurrence holds.1 member
  linked s run holds member := ops.linked s run holds.1 member
  recordWrites s facts holds :=
    have recorded := ops.recordWrites s facts holds.1
    ⟨⟨recorded.1, side.recordWrites facts holds.2⟩, recorded.2⟩
  hold s held holds member begun := ⟨ops.hold s held holds.1 member begun, side.hold holds.1 holds.2 member begun⟩
  enterBody s occurrence holds member begun unowned := ⟨ops.enterBody s occurrence holds.1 member begun unowned,
    side.enterScope s _ _ _ _ holds.1 (holds.1.owned.occurrenceScopes _ member) (.occurrence member)
      (.inl ⟨occurrence, member, rfl, begun, rfl, rfl, unowned⟩) nofun holds.2⟩
  stage s element scope body dueMs priority holds stands unslotted settled looping anchored :=
    have staged := ops.stage s element scope body dueMs priority holds.1 stands unslotted settled looping
      (anchored.mono fun _ held => held.1)
    ⟨⟨staged.1, side.openInstanceJob holds.1 dueMs priority element scope body (instances s element scope body .element holds.1
      (.staged settled.1 looping unslotted) (List.mem_map.mp stands) anchored holds.2)⟩,
      staged.2⟩
  standAfter s run index scope writes priority holds member slot standing anchored := by
    have stood := ops.standAfter s run index scope writes priority holds.1 member slot standing
      (anchored.mono fun _ => And.left)
    -- The record keeping the writes is anchored where the body's is; the anchor where the instance was entered for it.
    have set : rel (Feature.MultiInstance.setRun s { run with awaiting := run.awaiting.insert index writes }) := by
      rw [Laws.MultiInstance.setRun_eq]
      exact side.runs _ _ _ holds.1 (setRun_anchored (next := { run with awaiting := run.awaiting.insert index writes })
        ⟨run.element, .inl rfl, .inl (.inr (.inr (.inr (.inr (.inl ⟨run, member, rfl, rfl⟩)))))⟩) holds.2
    obtain ⟨entry, inside, named⟩ := List.mem_map.mp standing
    have frame : (Feature.MultiInstance.setRun s { run with awaiting := run.awaiting.insert index writes }).scopes =
        s.scopes := by rw [Laws.MultiInstance.setRun_eq]
    have issued : Laws.State.OccurrenceIssued
        (Feature.MultiInstance.setRun s { run with awaiting := run.awaiting.insert index writes }) run.occurrence := by
      rw [Laws.MultiInstance.setRun_eq]; exact (ops.bodies s run holds.1 member).1
    refine ⟨⟨stood.1, set⟩, ⟨stood.2.1, ?_⟩, stood.2.2⟩
    rw [Laws.MultiInstance.stand_eq]
    have awaits : Laws.MultiInstance.SlotAwaits
        (Feature.MultiInstance.setRun s { run with awaiting := run.awaiting.insert index writes }) scope run.occurrence :=
      ⟨{ run with awaiting := run.awaiting.insert index writes }, by
        rw [Laws.State.multiInstances_eq, Laws.MultiInstance.setRun_runs, Laws.State.mem_multiInstanceList_insert]
        exact .inl (Eq.refl _), Eq.refl _, index, by rw [Laws.State.activeIndex_def] at slot ⊢; exact slot, by simp only [Std.ExtTreeMap.getElem?_insert_self, Option.isSome_some]⟩
    exact side.openInstanceAfterJob stood.1 _ _ _ _ _ (instances _ _ _ _ .job stood.1 (.awaited issued awaits)
      ⟨entry, frame ▸ inside, named⟩ anchored set)
  enter s element parent locals holds stands source anchored :=
    have entered := ops.enter s element parent locals holds.1 stands source (anchored.mono fun _ => And.left)
    ⟨⟨entered.1, side.enterScope s element parent locals none holds.1 stands anchored source nofun holds.2⟩, entered.2⟩
  bind s scope locals holds stands counters :=
    have bound := ops.bind s scope locals holds.1 stands counters
    ⟨⟨bound.1, by rw [Laws.State.bindLocals_eq]; exact side.frame s _ .same holds.2⟩, bound.2⟩
  begin s request holds bare light stands continued unheld looped anchored :=
    have begun := ops.begin s request holds.1 bare light stands continued unheld looped (anchored.mono fun _ => And.left)
    ⟨⟨begun.1, side.instanceBegin s request holds.1 ⟨unheld, looped, Laws.MultiInstance.unreserved_of_names bare⟩ anchored holds.2⟩, begun.2⟩
  defer s requests holds schedule bare anchored :=
    have deferred := ops.defer s requests holds.1 schedule bare fun request member => (anchored request member).mono
      fun _ => And.left
    ⟨⟨deferred.1, side.defer s requests holds.1 (fun request member => (bare request member).2.2.2) anchored holds.2⟩,
      deferred.2⟩
  runs s base next loop holds settled placed coherent opens anchored linked parented stored :=
    have ran := ops.runs s base next loop holds.1 settled placed coherent opens (anchored.mono fun _ => And.left) linked
      parented stored
    ⟨⟨ran.1, by
      rw [Laws.MultiInstance.setRun_eq]
      exact side.runs _ _ _ holds.1 (setRun_anchored anchored) holds.2⟩, ran.2⟩
  write s scope writes rule holds offered :=
    have written := ops.write s scope writes rule holds.1 offered
    ⟨⟨written.1, side.signal holds.2 _⟩, written.2⟩

theorem startsOps_alongside {program : Program} (side : FrameAlongside program rel)
    (ops : Laws.Starts.StartsOps (WellFormed program)) :
    Laws.Starts.StartsOps fun s => WellFormed program s ∧ rel s where
  complete s occurrence leave writes rule holds member begun unnamed :=
    ⟨ops.complete s occurrence leave writes rule holds.1 member begun unnamed, side.signal holds.2 _ (unplacing := Laws.Step.placing_complete unnamed)⟩

theorem scopesOps_alongside {program : Program} (side : FrameAlongside program rel)
    (ops : Laws.Scopes.ScopesOps program (WellFormed program)) :
    Laws.Scopes.ScopesOps program fun s => WellFormed program s ∧ rel s where
  recordWrites s facts holds := ⟨ops.recordWrites s facts holds.1, side.recordWrites facts holds.2⟩
  hold s held holds member begun := ⟨ops.hold s held holds.1 member begun, side.hold holds.1 holds.2 member begun⟩
  cancel s id holds := ⟨ops.cancel s id holds.1, side.signal holds.2 _⟩
  owner s scope occurrence holds member owned link := ops.owner s scope occurrence holds.1 member owned link
  complete s occurrence leave writes rule holds member begun unnamed :=
    ⟨ops.complete s occurrence leave writes rule holds.1 member begun unnamed, side.signal holds.2 _ (unplacing := Laws.Step.placing_complete unnamed)⟩
  disarm s host holds := ⟨ops.disarm s host holds.1, side.disarm s host holds.1 holds.2⟩
  clear le s occurrence inner holds member begun ready :=
    have cleared := ops.clear le s occurrence inner holds.1 member begun ready
    have kept : ∀ o ∈ s.occurrences, o.id ∈ occurrence.id :: inner.toList →
        ¬ Laws.State.StrictlyWithin s o.scope occurrence.scope := fun o inside keeps strictly => by
      rcases List.mem_cons.mp keeps with same | reserved
      · exact strictly.2 (congrArg Occurrence.scope (Laws.State.nodup_map_eq holds.1.distinct.occurrences inside member same))
      · exact strictly.2 ((ready o.id reserved).2.2 o inside rfl)
    ⟨⟨cleared.1, side.clearInside le s _ _ holds.1 (holds.1.owned.occurrenceScopes occurrence member) kept holds.2⟩,
      cleared.2⟩
  clearFired le s scope holds present :=
    have cleared := ops.clearFired le s scope holds.1 present
    ⟨⟨cleared.1, side.clearInside le s scope [] holds.1 present (fun _ _ none => by simp at none) holds.2⟩, cleared.2⟩
  enter s element locals occurrence inner holds member begun named unowned ready :=
    have entered := ops.enter s element locals occurrence inner holds.1 member begun named unowned ready
    ⟨⟨entered.1, side.enterScope s _ _ _ _ holds.1 (holds.1.owned.occurrenceScopes _ member)
      (named ▸ Laws.Flow.Anchored.occurrence member) (.inl ⟨occurrence, member, rfl, begun, named.symm, rfl, unowned⟩) nofun holds.2⟩,
      entered.2⟩
  begin s request holds stands inner flows owned nodup admitted anchored :=
    ⟨ops.begin s request holds.1 stands inner flows owned nodup admitted (anchored.mono fun _ => And.left),
      side.signalBegin _ _ holds.1 (.flows flows owned) anchored holds.2⟩
  endInstance s status failure holds recorded := ⟨ops.endInstance s status failure holds.1 recorded, side.signal holds.2 _⟩
  handling s handledError holds := ⟨ops.handling s handledError holds.1, side.frame s _ .same holds.2⟩
  interrupt s interrupted holds := ⟨ops.interrupt s interrupted holds.1, side.frame s _ .same holds.2⟩
  signalScopes := ops.signalScopes

/-- A clearing keeps no scope occurrence and no instance entry it did not have. -/
private theorem cleared_within (s : State) (scope : ScopeOccurrenceId) (keep : List OccurrenceId) :
    (∀ entry ∈ (s.clearInside le scope keep).scopes, entry ∈ s.scopes) ∧
      Laws.State.Keyed.Sub (s.clearInside le scope keep).slots.instances s.slots.instances := by
  obtain ⟨_, shape⟩ := Laws.State.clearInside_eq (le := le) s scope keep
  exact ⟨fun _ inside => (Laws.State.clearInside_shrinks s scope keep).1.subset inside, by
    rw [shape]; exact Laws.State.Keyed.Sub.filter _ _⟩

theorem propagationOps_alongside {program : Program} (side : FrameAlongside program rel)
    (occurs : OccursAlongside program rel)
    (ops : Laws.Propagation.PropagationOps program (WellFormed program)) :
    Laws.Propagation.PropagationOps program fun s => WellFormed program s ∧ rel s where
  complete s occurrence leave writes rule holds member begun unnamed :=
    ⟨ops.complete s occurrence leave writes rule holds.1 member begun unnamed, side.signal holds.2 _ (unplacing := Laws.Step.placing_complete unnamed)⟩
  hostLeave s host holds settled :=
    ⟨ops.hostLeave s host holds.1 settled, side.signal holds.2 _ (unplacing := Laws.Step.placing_complete fun _ => nofun)⟩
  raise s raised occurrence holds member begun raises cancels :=
    ⟨ops.raise s raised occurrence holds.1 member begun (raises.imp fun _ => And.left) cancels,
      occurs.raise s raised occurrence holds.1 ⟨raises, cancels⟩ holds.2⟩
  fire s item address reach variables holds member signalled :=
    ⟨ops.fire s item address reach variables holds.1 member signalled, side.signal holds.2 _⟩
  batchIntents s batchIntents holds :=
    ⟨ops.batchIntents s batchIntents holds.1, side.frame s _ .same holds.2⟩
  compensate s occurrence scope activity trigger leave holds member begun begunFrom unnamed named throws :=
    ⟨ops.compensate s occurrence scope activity trigger leave holds.1 member begun (begunFrom.imp fun _ => And.left)
      unnamed named throws, occurs.throwCompensate s occurrence scope activity trigger leave holds.1 ⟨begunFrom, throws⟩ named unnamed
        holds.2⟩
  failScope le s level owner code message decided holds found standing compensates :=
    ⟨ops.failScope le s level owner code message decided holds.1 found standing compensates, by
      obtain ⟨entry, inside, named, -⟩ := (Laws.State.exitOwner?_some found).2
      have disarmed := Laws.State.disarm_wellFormed holds.1 owner.id
      have stands : level ∈ Laws.State.scopeIds (s.disarm owner.id) := by
        have kept : (s.disarm owner.id).scopes = s.scopes := by rw [Laws.State.disarm_def]
        unfold Laws.State.scopeIds; rw [kept]; exact List.mem_map.mpr ⟨entry, inside, named⟩
      have clearedWell := Laws.State.clearAll_wellFormed (le := le) disarmed stands
      have clearedRel := side.clearInside le (s.disarm owner.id) level [] disarmed stands
        (fun _ _ none => by simp at none) (side.disarm s owner.id holds.1 holds.2)
      rw [Laws.State.failExit_eq]
      dsimp only
      refine occurs.errorCompensate _ level _ code message decided ?_ ⟨⟨rfl, _, ⟨clearedWell, clearedRel⟩, rfl⟩, compensates⟩
        (side.activate clearedRel clearedWell.issuer _ _ _)
      rw [Laws.State.activate_eq, Laws.State.issue_eq]
      exact Laws.State.issue_wellFormed clearedWell _ fun _ same => by
        cases same; exact Laws.State.instanceOf_tabled clearedWell.issued _⟩
  terminate le s occurrence holds member begun :=
    have cleared := ops.terminate le s occurrence holds.1 member begun
    ⟨⟨cleared.1, side.clearInside le s _ _ holds.1 (holds.1.owned.occurrenceScopes occurrence member)
      (fun _ inside keeps strictly => strictly.2 (congrArg Occurrence.scope (Laws.State.nodup_map_eq
        holds.1.distinct.occurrences inside member (List.mem_singleton.mp keeps)))) holds.2⟩, cleared.2⟩
  openEffect s detail occurrence holds member begun unstarted role event :=
    ⟨ops.openEffect s detail occurrence holds.1 member begun unstarted role event,
      side.openItem holds.2 holds.1.issuer (.effect detail) occurrence⟩
  signalOccurrences := ops.signalOccurrences
  signalItems := ops.signalItems
  signalFrame := ops.signalFrame
  begin s element scope handled offers holds stands anchored :=
    ⟨ops.begin s element scope handled offers holds.1 stands (anchored.mono fun _ => And.left), side.signalBegin _ _ holds.1
      (.fresh rfl rfl) ⟨anchored, fun _ _ none => (by cases none), fun _ none => by cases none⟩ holds.2⟩
  cancel s id holds := ⟨ops.cancel s id holds.1, side.signal holds.2 _⟩
  withdrawHeld s scope holds := ⟨ops.withdrawHeld s scope holds.1, side.withdrawHeld holds.2 scope⟩
  carry s carried holds := ⟨ops.carry s carried holds.1, by
    rw [Laws.State.carryUnoffered_eq]; exact side.frame s _ (Proofs.Frame.offered_unmoved s _) holds.2⟩
  occur s element scope leave writes rule offers holds bounded anchored :=
    ⟨ops.occur s element scope leave writes rule offers holds.1 bounded (anchored.mono fun _ => And.left),
      occurs.occur _ _ _ _ _ _ _ holds.1 (.inl bounded) anchored holds.2⟩
  write s scope writes rule holds := ⟨ops.write s scope writes rule holds.1, side.signal holds.2 _⟩
  endInstance s status failure holds recorded := ⟨ops.endInstance s status failure holds.1 recorded, side.signal holds.2 _⟩
  disarm s host holds :=
    have disarmed := ops.disarm s host holds.1
    ⟨⟨disarmed.1, side.disarm s host holds.1 holds.2⟩, disarmed.2⟩
  rollBack le s scope trigger leave element parent flows holds stands host bounded rolls anchored listed :=
    ⟨ops.rollBack le s scope trigger leave element parent flows holds.1 stands
        (host.imp fun _ found => ⟨found.1, found.2.1, found.2.2.1, found.2.2.2.mono fun _ => And.left⟩) bounded (rolls.imp fun _ => And.left)
      (anchored.mono fun _ => And.left) listed,
      occurs.compensate _ _ _ _ _ _ _ _ (.inl bounded) ⟨s, le, rfl, holds.1, List.mem_map.mpr stands, rolls⟩
        (.inl ⟨anchored.weaken holds (Laws.State.clearInside_grows holds.1.distinct.scopesKeyed scope [])
          (cleared_within s scope []).1 (cleared_within s scope []).2, listed⟩)
        (side.clearInside le s scope [] holds.1 (List.mem_map.mpr stands) (fun _ _ none => by simp at none) holds.2)⟩

/-- Compensation runs' record beside `WellFormed`: a context `Laws.Compensation.RunsOps` leaves is a running one
(`LeavesOwned`), the runs it stores resume by pending reservations (`ResumesPending`), and an ended run's resume is
pending. -/
theorem runsOps_alongside {program : Program} (side : StoresAlongside program rel)
    (occurs : OccursAlongside program rel)
    (ops : Laws.Compensation.RunsOps program (WellFormed program) Laws.State.Settled) :
    Laws.Compensation.RunsOps program (fun s => WellFormed program s ∧ rel s) Laws.State.Settled where
  fits s run holds member := ops.fits s run holds.1 member
  stands s run holds member := ops.stands s run holds.1 member
  triggered s scope activity trigger leave resume holds queued := ops.triggered s scope activity trigger leave resume holds.1 queued
  issued s holds := ops.issued s holds.1
  keyed s holds := ops.keyed s holds.1
  slotScopesIssued s holds := ops.slotScopesIssued s holds.1
  tabled s holds := ops.tabled s holds.1
  retainedIndexed s holds := ops.retainedIndexed s holds.1
  store s compensation reporting holds kept contexts resumes provenance indexed retainedIn counted triggered tabled committed
      reported :=
    have stored := ops.store s compensation reporting holds.1 kept contexts (fun run member element at_ leave resumed =>
      (resumes run member element at_ leave resumed).imp fun _ => And.imp_left And.left)
      (provenance.weaken fun _ => And.left) indexed retainedIn counted triggered tabled committed reported
    ⟨⟨stored.1, side.storeRuns s compensation holds.1
      (fun run member element at_ leave resumed => .inr ((resumes run member element at_ leave resumed).imp
        fun _ => And.imp_left And.right)) provenance holds.2 reporting reported⟩, stored.2⟩
  enter s element parent locals holds stands anchor :=
    have entered := ops.enter s element parent locals holds.1 stands anchor
    ⟨⟨entered.1, side.enterScope s element parent locals none holds.1 stands
      ⟨element, .inl rfl, .inl (.inr (.inr (.inr (.inr (.inr anchor)))))⟩ (.inr ⟨rfl, .inr (.inr anchor)⟩) nofun holds.2⟩, entered.2⟩
  recordWrites s facts holds :=
    have recorded := ops.recordWrites s facts holds.1
    ⟨⟨recorded.1, side.recordWrites facts holds.2⟩, recorded.2⟩
  entered := ops.entered
  fresh s element parent locals holds stands := ops.fresh s element parent locals holds.1 stands
  signalled := ops.signalled
  signalGrows := ops.signalGrows
  cancel s id holds := have queued := ops.cancel s id holds.1; ⟨⟨queued.1, side.signal holds.2 _⟩, queued.2⟩
  raise s scope owner code message decided holds found :=
    have queued := ops.raise s scope owner code message decided holds.1 found
    ⟨⟨queued.1, side.raise s _ _ holds.1 (Laws.State.isCancel_error _ _) (.inl ⟨owner, (Laws.State.exitOwner?_some found).1,
      by rw [Laws.State.exitOrigin_def], by rw [Laws.State.exitOrigin_def]⟩) holds.2⟩, queued.2⟩
  ready s scope trigger ordinal holds :=
    have queued := ops.ready s scope trigger ordinal holds.1; ⟨⟨queued.1, side.signal holds.2 _⟩, queued.2⟩
  complete s id leave writes rule holds settled resumed :=
    have queued := ops.complete s id leave writes rule holds.1 settled (resumed.imp fun _ => And.imp_left And.left)
    ⟨⟨queued.1, side.complete s id leave writes rule (.inr (resumed.imp fun _ held => ⟨held.1.1, held.1.2, held.2⟩))
      holds.2⟩, queued.2⟩
  occur s element scope leave writes rule holds pending resumed :=
    have queued := ops.occur s element scope leave writes rule holds.1 (pending.imp fun _ => And.imp_left And.left)
      (resumed.imp fun _ held => ⟨held.1.1, held.2⟩)
    ⟨⟨queued.1, occurs.occur _ _ _ _ _ _ _ holds.1 (.inr (pending.imp fun _ => And.imp_left And.right)) (.inr resumed) holds.2⟩,
      queued.2⟩
  begin s handler context scope holds stands entered standing :=
    have queued := ops.begin s handler context scope holds.1 stands entered standing
    have ⟨entry, member, facts⟩ := entered
    ⟨⟨queued.1, side.signalBegin _ _ holds.1 (.handler rfl rfl)
      ⟨⟨handler, .inl rfl, .inl (.inr (.inl ⟨entry, member, facts.2.1, .inr ⟨facts.1, facts.2.2⟩⟩))⟩,
        fun _ _ none => (by cases none), fun _ none => by cases none⟩ holds.2⟩, queued.2⟩
  stand s handler context scope dueMs priority holds stands entered keyed stood :=
    have opened := ops.stand s handler context scope dueMs priority holds.1 stands entered keyed stood
    have ⟨entry, member, facts⟩ := entered
    ⟨⟨opened.1, by
      rw [Laws.State.openHandlerJob_eq]
      exact side.openJob occurs holds.1 holds.2 _ handler context .job (by simp) ⟨entry, member, facts.1⟩
        ⟨handler, .inl rfl, .inl (.inr (.inl ⟨entry, member, facts.2.1, .inr ⟨facts.1, facts.2.2⟩⟩))⟩⟩, opened.2⟩
  leave le s entry parent holds member link running :=
    have left := ops.leave le s entry parent holds.1 member link running
    ⟨⟨left.1, side.leaveScope le s entry.id holds.1 (List.mem_map.mpr ⟨entry, member, rfl⟩) (.inr running)
      holds.2⟩, left.2⟩

/-- A fired item's completion by flows its element lists is offered where its occurrence lies, in the state the item
was open in, which holds every occurrence of that identity the completion is queued beside. -/
private theorem item_completesFrom {program : Program} {s t : State} (formed : WellFormed program s) (kept : rel s)
    {item : OpenItem} (member : item ∈ itemList s.openItems)
    (occurrences : ∀ o ∈ t.occurrences, o.id = item.id.occurrence → o ∈ s.occurrences) (scopes : t.scopes = s.scopes)
    (instances : t.slots.instances = s.slots.instances) {leave : Leave}
    (named : ∀ selected, leave = .flows selected → ∀ flow ∈ selected, Laws.Flow.Lists program item.element flow) :
    CompletesFrom rel program t item.id.occurrence leave :=
  .inl fun selected same flow inside => by
    obtain ⟨occurrence, present, waits⟩ := formed.owned.itemOccurrences item member
    obtain ⟨identity, element, -⟩ := waits
    exact ⟨s, ⟨formed, kept⟩, occurrences, fun _ inside => scopes ▸ inside, fun _ _ found => instances ▸ found,
      .inl ⟨occurrence, present, identity, occurrence, present, rfl, .inl (element ▸ named selected same flow inside)⟩⟩

/-- Reopening a fired item's subscription reserves a fresh occurrence, so the occurrences of the item's identity are
those the item's state held. -/
private theorem reopened_occurrences {program : Program} {s : State} (formed : WellFormed program s) {item : OpenItem}
    (member : item ∈ itemList s.openItems) {kind : OpenKind} {element : ElementId} {scope : ScopeOccurrenceId}
    (stands : scope ∈ Laws.State.scopeIds s) {site : ItemSite} {o : Occurrence}
    (inside : o ∈ ((s.closeItem item.id).openSubscription kind element scope site).1.occurrences)
    (same : o.id = item.id.occurrence) : o ∈ s.occurrences := by
  have reserves := Laws.State.reserve_reserves (s.closeItem item.id) element scope site.role
  rw [Laws.State.openSubscription_eq, Laws.State.putItem_eq] at inside
  rcases reserves.mem_occurrences inside with old | fresh
  · rwa [Laws.State.closeItem_eq] at old
  · obtain ⟨waiting, present, identity, -⟩ := formed.owned.itemOccurrences item member
    have below := formed.issued.occurrences waiting present
    rw [fresh, ← identity] at same
    rw [← same] at below
    have issuer : Laws.State.IssuerFresh (s.closeItem item.id) :=
      formed.issuer.same (by rw [Laws.State.closeItem_eq]) (by rw [Laws.State.closeItem_eq])
        (by rw [Laws.State.closeItem_eq]) (by rw [Laws.State.closeItem_eq])
    refine (reserves.fresh issuer (by rw [reserves.placed, Laws.State.closeItem_eq]; exact stands) ?_).elim
    exact Laws.State.OccurrenceGrows.of_same (s := s) (t := s.closeItem item.id) (by rw [Laws.State.closeItem_eq])
      (by rw [Laws.State.closeItem_eq]) (by rw [Laws.State.closeItem_eq]) (.of_eq (by rw [Laws.State.closeItem_eq])) _ below

/-- `item_begins` when only the occurrences in the item's own scope occurrence named by its reservation stay, as an
interrupting Event Sub-Process start's withdrawal of its host's boundaries keeps them (`disarm_keeps_owned`). -/
theorem item_begins_reserved {inv : State → Prop} {program : Program} {s t : State} {item : OpenItem} {element : ElementId}
    {writes locals : List (String × Value)} {inner : Option OccurrenceId} (formed : WellFormed program s)
    (member : item ∈ itemList s.openItems)
    (kept : ∀ occurrence ∈ s.occurrences, occurrence.id = item.id.occurrence → occurrence.scope = item.scope →
      occurrence ∈ t.occurrences)
    (linked : Laws.Flow.Linked program item.element element) :
    Laws.Flow.BeginAnchored inv program t { element, scope := item.scope, writes, inner, locals } := by
  obtain ⟨occurrence, inside, facts⟩ := formed.owned.itemOccurrences item member
  exact ⟨⟨item.element, linked, .inl (.inl ⟨occurrence, kept _ inside facts.1 facts.2.2, facts.2.2, facts.2.1⟩)⟩,
    fun _ _ none => (by cases none), fun _ none => by cases none⟩

/-- A begin in an open item's scope occurrence, of an element linked to what the item waits on, naming no reservation
and no incoming flow, comes from the item's reservation. -/
theorem item_begins {inv : State → Prop} {program : Program} {s t : State} {item : OpenItem} {element : ElementId}
    {writes locals : List (String × Value)} {inner : Option OccurrenceId} (formed : WellFormed program s)
    (member : item ∈ itemList s.openItems)
    (kept : ∀ occurrence ∈ s.occurrences, occurrence ∈ t.occurrences)
    (linked : Laws.Flow.Linked program item.element element) :
    Laws.Flow.BeginAnchored inv program t { element, scope := item.scope, writes, inner, locals } :=
  ⟨item_anchored formed member kept linked, fun _ _ none => (by cases none), fun _ none => by cases none⟩

/-- Disarming the occurrence `host` that owns `scope` keeps every occurrence standing in `scope`: an item attached to
`host` reserves an occurrence in `host`'s own scope occurrence, which `scope` lies below (`OwnedBelow`). -/
theorem disarm_keeps_owned {program : Program} {s : State} (formed : WellFormed program s) {host o : Occurrence}
    (hostIn : host ∈ s.occurrences) {scope : ScopeOccurrence} (scopeIn : scope ∈ s.scopes)
    (owned : scope.occurrence = some host.id) (member : o ∈ s.occurrences) (placed : o.scope = scope.id) :
    o ∈ (s.disarm host.id).occurrences := by
  have apart : ∀ item ∈ itemList s.openItems, item.attachedTo = some host.id → item.id.occurrence ≠ o.id := by
    intro item held attached same
    obtain ⟨found, foundIn, hosting⟩ := formed.owned.attachments item held host.id attached
    obtain ⟨reserved, reservedIn, reserving⟩ := formed.owned.itemOccurrences item held
    have reservedSame : reserved = o :=
      Laws.State.nodup_map_eq formed.distinct.occurrences reservedIn member (reserving.1.trans same)
    have foundSame : found = host := Laws.State.nodup_map_eq formed.distinct.occurrences foundIn hostIn hosting.1
    subst reservedSame foundSame
    exact Laws.State.parent_not_within formed scopeIn (formed.ownedBelow scope scopeIn found hostIn owned)
      (by rw [← placed, reserving.2.2, ← hosting.2.2]; exact .refl _)
  rw [Laws.State.disarm_eq formed.rangeKeyed formed.attached, Laws.State.occurrences_eq,
    Laws.State.mem_occurrenceList_filter_val]
  refine ⟨member, ?_⟩
  cases begun : o.begun
  · simp only [Bool.false_or, Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false, List.mem_filter, beq_iff_eq]
    rintro item ⟨held, attached⟩ same
    exact apart item held (by simpa using attached) (by simpa using same)
  · rfl

theorem subscriptionsOps_alongside {program : Program} (side : FrameAlongside program rel)
    (occurs : OccursAlongside program rel)
    (ops : Laws.Subscriptions.SubscriptionsOps program (WellFormed program)) :
    Laws.Subscriptions.SubscriptionsOps program fun s => WellFormed program s ∧ rel s where
  fire s id write holds fireable := ⟨ops.fire s id write holds.1 fireable, side.signal holds.2 _⟩
  recordDropped s facts holds := ⟨ops.recordDropped s facts holds.1, side.recordDropped facts holds.2⟩
  rekindJob s item detail holds member phased :=
    ⟨ops.rekindJob s item detail holds.1 member phased, by rw [Laws.State.rekindItem_eq]; exact side.frame s _ (.same (reachStep := .shift _ _ rfl rfl rfl)) holds.2⟩
  rekindTimer s item detail holds member kept :=
    ⟨ops.rekindTimer s item detail holds.1 member kept, by rw [Laws.State.rekindItem_eq]; exact side.frame s _ (.same (reachStep := .shift _ _ rfl rfl rfl)) holds.2⟩
  rekindConditional s id detail holds stored :=
    ⟨ops.rekindConditional s id detail holds.1 stored, by rw [Laws.State.rekindItem_eq]; exact side.frame s _ (.same (reachStep := .shift _ _ rfl rfl rfl)) holds.2⟩
  disarm s host holds := ⟨ops.disarm s host holds.1, side.disarm s host holds.1 holds.2⟩
  openTimer s detail occurrence holds member begun unstarted role reservable caught repeating :=
    ⟨ops.openTimer s detail occurrence holds.1 member begun unstarted role reservable caught repeating,
      side.openItem holds.2 holds.1.issuer _ occurrence⟩
  openMessage s detail occurrence holds member begun unstarted role reservable caught :=
    ⟨ops.openMessage s detail occurrence holds.1 member begun unstarted role reservable caught,
      side.openItem holds.2 holds.1.issuer _ occurrence⟩
  openSignal s detail occurrence holds member begun unstarted role reservable caught :=
    ⟨ops.openSignal s detail occurrence holds.1 member begun unstarted role reservable caught,
      side.openItem holds.2 holds.1.issuer _ occurrence⟩
  openConditional s detail occurrence holds member begun unstarted role caught :=
    ⟨ops.openConditional s detail occurrence holds.1 member begun unstarted role caught,
      side.openItem holds.2 holds.1.issuer _ occurrence⟩
  subscribeTimer s detail element scope site holds role stands hangs reservable declared repeating anchored placed :=
    ⟨ops.subscribeTimer s detail element scope site holds.1 role stands hangs reservable declared repeating
      (anchored.mono fun _ => And.left) placed,
      side.openSubscription occurs holds.1 holds.2 _ element scope site role stands reservable anchored⟩
  subscribeMessage s detail element scope site holds role stands hangs reservable declared anchored placed :=
    ⟨ops.subscribeMessage s detail element scope site holds.1 role stands hangs reservable declared
      (anchored.mono fun _ => And.left) placed,
      side.openSubscription occurs holds.1 holds.2 _ element scope site role stands reservable anchored⟩
  subscribeSignal s detail element scope site holds role unwaited stands hangs reservable declared anchored placed :=
    ⟨ops.subscribeSignal s detail element scope site holds.1 role unwaited stands hangs reservable declared
      (anchored.mono fun _ => And.left) placed,
      side.openSubscription occurs holds.1 holds.2 _ element scope site role stands reservable anchored⟩
  subscribeConditional s detail element scope site holds role stands hangs reservable declared anchored placed :=
    ⟨ops.subscribeConditional s detail element scope site holds.1 role stands hangs reservable declared
      (anchored.mono fun _ => And.left) placed,
      side.openSubscription occurs holds.1 holds.2 _ element scope site role stands reservable anchored⟩
  follow s item next failed holds member recurring :=
    have timed : item.kind.view.timer.isSome = true := by obtain ⟨_, found, _⟩ := recurring; rw [found]; rfl
    ⟨ops.follow s item next failed holds.1 member recurring, by
      rw [Laws.State.rekindItem_eq]
      refine side.frame _ _ (.same (reachStep := .shift _ _ rfl rfl rfl)) ?_
      exact side.openTimer occurs holds.1 holds.2 _ _ _ _ ((holds.1.sited item member).2.2.1 timed)
        (List.mem_map.mp (holds.1.owned.itemScopes item member)) (item_anchored holds.1 member (fun _ => id) (.inl rfl))⟩
  subscribed s kind element scope site holds := ops.subscribed s kind element scope site holds.1
  closeComplete s item leave writes holds member unstaged named :=
    ⟨ops.closeComplete s item leave writes holds.1 member unstaged named, side.complete _ _ _ _ _
      (item_completesFrom holds.1 holds.2 member (fun _ inside _ => by rwa [Laws.State.closeItem_eq] at inside)
        (by rw [Laws.State.closeItem_eq]) (by rw [Laws.State.closeItem_eq]) named) (side.closeItem holds.2 item.id)⟩
  gatewayComplete s item gateway leave writes holds member attached named :=
    ⟨ops.gatewayComplete s item gateway leave writes holds.1 member attached named, side.complete _ _ _ _ _
      (item_completesFrom holds.1 holds.2 member
        (fun _ inside _ => by
          rw [Laws.State.signal_eq] at inside
          have was := (Laws.State.disarm_occurrences _ gateway).subset inside
          rwa [Laws.State.closeItem_eq] at was)
        (by rw [Laws.State.signal_eq, Laws.State.disarm_def, Laws.State.closeItem_eq])
        (by rw [Laws.State.signal_eq, Laws.State.disarm_def, Laws.State.closeItem_eq]) named)
      (side.signal (side.disarm _ gateway (Laws.State.closeItem_fired holds.1 member).1
        (side.closeItem holds.2 item.id)) _)⟩
  interruptComplete s item host leave writes holds member unstaged named :=
    have kept := Laws.State.withdrawOccurrence_kept (s.closeItem item.id) host
    ⟨ops.interruptComplete s item host leave writes holds.1 member unstaged named, side.complete _ _ _ _ _
      (item_completesFrom holds.1 holds.2 member
        (fun _ inside _ => by
          rw [Laws.State.signal_eq, (Laws.State.withdrawHeldOf_steady _ host).occurrences] at inside
          have held := kept.1 _ inside
          rwa [Laws.State.closeItem_eq] at held)
        (by rw [Laws.State.signal_eq, (Laws.State.withdrawHeldOf_steady _ host).scopes, kept.2.1, Laws.State.closeItem_eq])
        (by rw [Laws.State.signal_eq, Laws.State.withdrawHeldOf_instances, kept.2.2, Laws.State.closeItem_eq]) named)
      (side.signal (side.withdrawHeldOf (side.withdrawOccurrence (Laws.State.closeItem_fired holds.1 member).1
        (side.closeItem holds.2 item.id) host) host) _)⟩
  reopenComplete s item detail leave writes holds member timed role reservable repeatable named :=
    ⟨ops.reopenComplete s item detail leave writes holds.1 member timed role reservable repeatable named, side.complete _ _ _ _ _
      (item_completesFrom holds.1 holds.2 member
        (fun o inside same => reopened_occurrences holds.1 member (holds.1.owned.itemScopes item member) inside same)
        (by rw [Laws.State.openSubscription_eq, Laws.State.putItem_eq, (Laws.State.reserve_reserves _ _ _ _).scopes, Laws.State.closeItem_eq])
        (by rw [Laws.State.openSubscription_eq, Laws.State.putItem_eq, Laws.State.reserve_slots (role := _), Laws.State.closeItem_eq]) named)
      (side.openSubscription occurs (Laws.State.closeItem_fired holds.1 member).1 (side.closeItem holds.2 item.id) _ _ _ _ role
        (item_stands holds.1 member) reservable (item_anchored holds.1 member closed_occurrences (.inl rfl)))⟩
  occur s item element leave writes holds member bounded named listed :=
    ⟨ops.occur s item element leave writes holds.1 member bounded named listed, occurs.occur _ _ _ _ _ _ _ holds.1 (.inl bounded)
      (.inl ⟨item_anchored holds.1 member (fun _ => id) (.inl named), fun selected same => named ▸ listed selected same⟩)
      holds.2⟩
  insideBegin s item element writes locals holds member site start linked :=
    have ⟨closed, fired⟩ := Laws.State.closeItem_fired holds.1 member
    have hosted : WellFormed program ((s.closeItem item.id).withdrawHost item.scope) ∧
        Laws.State.Fired program ((s.closeItem item.id).withdrawHost item.scope) item ∧
        rel ((s.closeItem item.id).withdrawHost item.scope) ∧
        ∀ o ∈ (s.closeItem item.id).occurrences, o.scope = item.scope →
          o ∈ ((s.closeItem item.id).withdrawHost item.scope).occurrences := by
      rw [Laws.State.withdrawHost_def]
      split
      · exact ⟨closed, fired, side.closeItem holds.2 item.id, fun _ inside _ => inside⟩
      · split
        · rename_i host found
          obtain ⟨entry, looked, named⟩ := Option.bind_eq_some_iff.mp found
          have stands := Laws.State.scopeOf?_some looked
          obtain ⟨owner, ownerIn, ownerId, _⟩ := closed.owned.scopeOwners entry stands.1 host named
          subst ownerId
          refine ⟨Laws.State.disarm_wellFormed closed _, Laws.State.disarm_fired fired _,
            side.disarm _ _ closed (side.closeItem holds.2 item.id),
            fun o inside placed => disarm_keeps_owned closed ownerIn stands.1 named inside ?_⟩
          rw [placed, stands.2]
        · exact ⟨closed, fired, side.closeItem holds.2 item.id, fun _ inside _ => inside⟩
    ⟨ops.insideBegin s item element writes locals holds.1 member site start linked,
      side.signalBegin _ _ (Laws.State.withdrawHeld_wellFormed
          (Laws.State.withdrawInside_fired hosted.1 hosted.2.1 item.scope).1 item.scope) (.fresh rfl rfl)
        (item_begins_reserved holds.1 member (fun o inside named placed => by
          rw [(Laws.State.withdrawHeld_steady _ item.scope).occurrences, Laws.State.withdrawInside_eq]
          exact hosted.2.2.2 o (by rw [Laws.State.closeItem_eq]; exact inside) placed) linked)
        (side.withdrawHeld (side.withdrawInside hosted.2.2.1 item.scope) item.scope)⟩
  insideStand s item element writes locals holds member site linked :=
    have ⟨closed, fired⟩ := Laws.State.closeItem_fired holds.1 member
    have hosted : WellFormed program ((s.closeItem item.id).withdrawHost item.scope) ∧
        Laws.State.Fired program ((s.closeItem item.id).withdrawHost item.scope) item ∧
        rel ((s.closeItem item.id).withdrawHost item.scope) ∧
        ∀ o ∈ (s.closeItem item.id).occurrences, o.scope = item.scope →
          o ∈ ((s.closeItem item.id).withdrawHost item.scope).occurrences := by
      rw [Laws.State.withdrawHost_def]
      split
      · exact ⟨closed, fired, side.closeItem holds.2 item.id, fun _ inside _ => inside⟩
      · split
        · rename_i host found
          obtain ⟨entry, looked, named⟩ := Option.bind_eq_some_iff.mp found
          have stands := Laws.State.scopeOf?_some looked
          obtain ⟨owner, ownerIn, ownerId, _⟩ := closed.owned.scopeOwners entry stands.1 host named
          subst ownerId
          refine ⟨Laws.State.disarm_wellFormed closed _, Laws.State.disarm_fired fired _,
            side.disarm _ _ closed (side.closeItem holds.2 item.id),
            fun o inside placed => disarm_keeps_owned closed ownerIn stands.1 named inside ?_⟩
          rw [placed, stands.2]
        · exact ⟨closed, fired, side.closeItem holds.2 item.id, fun _ inside _ => inside⟩
    ⟨ops.insideStand s item element writes locals holds.1 member site linked,
      side.signalBegin _ _ (Laws.State.withdrawHeld_wellFormed
          (Laws.State.withdrawInside_fired hosted.1 hosted.2.1 item.scope).1 item.scope) (.fresh rfl rfl)
        (item_begins_reserved holds.1 member (fun o inside named placed => by
          rw [(Laws.State.withdrawHeld_steady _ item.scope).occurrences, Laws.State.withdrawInside_eq]
          exact hosted.2.2.2 o (by rw [Laws.State.closeItem_eq]; exact inside) placed) linked)
        (side.withdrawHeld (side.withdrawInside hosted.2.2.1 item.scope) item.scope)⟩
  closeBegin s item element writes locals holds member site start linked :=
    ⟨ops.closeBegin s item element writes locals holds.1 member site start linked,
      side.signalBegin _ _ (Laws.State.closeItem_fired holds.1 member).1 (.fresh rfl rfl)
        (item_begins holds.1 member closed_occurrences linked) (side.closeItem holds.2 item.id)⟩
  reopenBegin s item detail element writes locals holds member timed site start reservable repeatable linked :=
    have role : item.site.role = .element := by rw [site, Laws.State.role_start]
    have ⟨closed, fired⟩ := Laws.State.closeItem_fired holds.1 member
    have sited := Laws.State.timer_sited detail (.inl reservable) fun _ => repeatable
    ⟨ops.reopenBegin s item detail element writes locals holds.1 member timed site start reservable repeatable linked,
      side.signalBegin _ _ (Laws.State.openSubscription_fired closed fired (.timer detail) item.element fired.1
          (fun id attached => by
            rw [Laws.State.closeItem_eq]
            exact holds.1.owned.attachments item member id (by rwa [Laws.State.openItem_attachedTo_def]))
          (Laws.State.triggers_await.1 detail) sited.1 sited.2
          (fun _ => .inl ⟨role, reservable⟩) (Laws.State.SiteFits.rekindTimer (holds.1.sited item member).2.2.2 timed detail)).1 (.fresh rfl rfl)
        (item_begins holds.1 member (fun _ inside => (ops.subscribed _ _ _ _ _ closed).2.1 _
          (closed_occurrences _ inside)) linked)
        (side.openSubscription occurs closed (side.closeItem holds.2 item.id) _ _ _ _ role
          (item_stands holds.1 member) reservable
          (item_anchored holds.1 member closed_occurrences (.inl rfl)))⟩
  bareBegin s item element writes locals holds member linked :=
    ⟨ops.bareBegin s item element writes locals holds.1 member linked,
      side.signalBegin _ _ holds.1 (.fresh rfl rfl) (item_begins holds.1 member (fun _ => id) linked) holds.2⟩
  jobRelease s item held holds member site present named first :=
    have released := BeginFits.released holds.1 member site present named first
    ⟨ops.jobRelease s item held holds.1 member site present named first,
      side.signalBegin _ _ (Laws.State.closeItem_fired holds.1 member).1 released.1
        ⟨item_anchored holds.1 member (fun _ inside => by rw [Laws.State.closeItem_eq]; exact inside) (.inl rfl),
          fun o inside id => .inl (released.2 o inside id), fun _ none => by cases none⟩
        (side.closeItem holds.2 item.id)⟩
  jobBegin s item incoming holds member site ends :=
    have completed := ops.closeComplete s item (.flows []) (.values []) holds.1 member (Laws.State.job_unstaged site)
      fun _ same _ inside => by cases same; cases inside
    ⟨ops.jobBegin s item incoming holds.1 member site ends,
      side.signalBegin _ _ completed (.fresh rfl rfl)
        ⟨item_anchored holds.1 member (fun _ inside => by
            rw [Laws.State.signal_eq, Laws.State.closeItem_eq]; exact inside) (.inl rfl),
          fun _ _ none => (by cases none), ends⟩
        (side.complete _ _ _ _ _
          (item_completesFrom holds.1 holds.2 member (fun _ inside _ => by rwa [Laws.State.closeItem_eq] at inside)
            (by rw [Laws.State.closeItem_eq]) (by rw [Laws.State.closeItem_eq]) fun _ same _ inside => by
              cases same; cases inside) (side.closeItem holds.2 item.id))⟩
  jobOccur s item host boundary holds member site found :=
    have completed := ops.closeComplete s item (.flows []) (.values []) holds.1 member (Laws.State.job_unstaged site)
      fun _ same _ inside => by cases same; cases inside
    ⟨ops.jobOccur s item host boundary holds.1 member site found,
      occurs.occur _ _ _ _ _ _ _ completed (.inl (Laws.IL.boundary?_boundaryOf found).1)
        (.inl ⟨item_anchored holds.1 member (fun _ inside => by
            rw [Laws.State.signal_eq, Laws.State.closeItem_eq]; exact inside) (.inl rfl),
          fun _ same _ inside => by cases same; exact Laws.Subscriptions.boundary_lists found inside⟩)
        (side.complete _ _ _ _ _
          (item_completesFrom holds.1 holds.2 member (fun _ inside _ => by rwa [Laws.State.closeItem_eq] at inside)
            (by rw [Laws.State.closeItem_eq]) (by rw [Laws.State.closeItem_eq]) fun _ same _ inside => by
              cases same; cases inside) (side.closeItem holds.2 item.id))⟩
  withdrawCancel s host holds :=
    ⟨ops.withdrawCancel s host holds.1, side.signal (side.withdrawHeldOf (side.withdrawOccurrence holds.1 holds.2 host) host) _⟩
  write s scope values writer holds := ⟨ops.write s scope values writer holds.1, side.signal holds.2 _⟩
  closeCancel s item holds member :=
    ⟨ops.closeCancel s item holds.1 member, side.signal (side.closeItem holds.2 item.id) _⟩
  reopenCancel s item detail holds member timed role reservable repeatable :=
    ⟨ops.reopenCancel s item detail holds.1 member timed role reservable repeatable,
      side.signal (side.openSubscription occurs (Laws.State.closeItem_fired holds.1 member).1 (side.closeItem holds.2 item.id)
        _ _ _ _ role (item_stands holds.1 member) reservable (item_anchored holds.1 member closed_occurrences (.inl rfl))) _⟩
  closeCancelBegin s item element writes locals holds member site linked :=
    ⟨ops.closeCancelBegin s item element writes locals holds.1 member site linked,
      side.signalBegin _ _ (ops.closeCancel s item holds.1 member) (.fresh rfl rfl)
        (item_begins holds.1 member (fun _ inside => by rw [Laws.State.signal_eq]; exact closed_occurrences _ inside) linked)
        (side.signal (side.closeItem holds.2 item.id) _)⟩
  reopenCancelBegin s item detail element writes locals holds member timed site reservable repeatable linked :=
    have role : item.site.role = .element := by rw [site, Laws.State.role_start]
    have closed := (Laws.State.closeItem_fired holds.1 member).1
    ⟨ops.reopenCancelBegin s item detail element writes locals holds.1 member timed site reservable repeatable linked,
      side.signalBegin _ _ (ops.reopenCancel s item detail holds.1 member timed role reservable repeatable) (.fresh rfl rfl)
        (item_begins holds.1 member (fun _ inside => by
          rw [Laws.State.signal_eq]
          exact (ops.subscribed _ _ _ _ _ closed).2.1 _ (closed_occurrences _ inside)) linked)
        (side.signal (side.openSubscription occurs closed (side.closeItem holds.2 item.id) _ _ _ _ role
          (item_stands holds.1 member) reservable (item_anchored holds.1 member closed_occurrences (.inl rfl))) _)⟩
  jobHandler s item run home holds member site parented published :=
    have completed := ops.closeComplete s item (.flows []) (.values []) holds.1 member (Laws.State.job_unstaged site)
      fun _ same _ inside => by cases same; cases inside
    ⟨ops.jobHandler s item run home holds.1 member site parented published,
      side.signalBegin _ _ completed (.handler rfl rfl)
        ⟨item_anchored holds.1 member (fun _ inside => by
            rw [Laws.State.signal_eq, Laws.State.closeItem_eq]; exact inside) (.inl rfl),
          fun _ _ none => (by cases none), fun _ none => by cases none⟩
        (side.complete _ _ _ _ _
          (item_completesFrom holds.1 holds.2 member (fun _ inside _ => by rwa [Laws.State.closeItem_eq] at inside)
            (by rw [Laws.State.closeItem_eq]) (by rw [Laws.State.closeItem_eq]) fun _ same _ inside => by
              cases same; cases inside) (side.closeItem holds.2 item.id))⟩
  schedule s item held detail holds member phase present begun placed :=
    ⟨ops.schedule s item held detail holds.1 member phase present begun placed,
      side.openJob occurs holds.1 holds.2 _ item.element item.scope _ (Laws.State.role_delivery _)
        (List.mem_map.mp (holds.1.owned.itemScopes item member)) (item_anchored holds.1 member (fun _ => id) (.inl rfl))⟩
  deliver s item host target address holds member site present signalled :=
    ⟨ops.deliver s item host target address holds.1 member site present signalled,
      side.signal (side.complete _ _ _ _ _
        (item_completesFrom holds.1 holds.2 member (fun _ inside _ => by rwa [Laws.State.closeItem_eq] at inside)
          (by rw [Laws.State.closeItem_eq]) (by rw [Laws.State.closeItem_eq]) fun _ same _ inside => by
            cases same; cases inside) (side.closeItem holds.2 item.id)) _⟩

theorem compensationOps_alongside {program : Program} (side : StoresAlongside program rel)
    (ops : Laws.Compensation.CompensationOps program (WellFormed program)) :
    Laws.Compensation.CompensationOps program fun s => WellFormed program s ∧ rel s where
  tabled s holds := ops.tabled s holds.1
  retainedIndexed s holds := ops.retainedIndexed s holds.1
  keyTabled s holds := ops.keyTabled s holds.1
  linkedIssued s holds := ops.linkedIssued s holds.1
  store s compensation reporting holds runs provenance indexed retainedIn counted triggered tabled committed reported :=
    ⟨ops.store s compensation reporting holds.1 runs provenance indexed retainedIn counted triggered tabled committed reported,
      side.storeRuns s compensation holds.1
      (fun run member _ at_ leave resumed => .inl (.inr (.inr ⟨run, runs run member, at_, leave, resumed⟩)))
      (provenance.mono fun _ => False.elim) holds.2 reporting reported⟩
  issuePosition s holds := ⟨ops.issuePosition s holds.1, side.issuePosition holds.2 holds.1.issuer⟩
  issued := ops.issued
  fail s failure holds := ⟨ops.fail s failure holds.1, side.signal holds.2 _⟩

end Alongside

/-! ## The registered hooks' feature records beside `WellFormed` -/

/-- The feature records but Multi-Instance's and Compensation's of `WellFormed` and a property beside it, which may
read the step's program, from those of `WellFormed`, `FrameAlongside` and `OccursAlongside` alone
(`Proofs.Step.registered_contract_of` turns them and what the Multi-Instance and compensation hooks keep into the
registered hooks' contract). -/
theorem featureOps_frame {rel : Program → State → Prop} (ops : Proofs.Step.FeatureOps WellFormed)
    (side : ∀ program, FrameAlongside program (rel program))
    (occurs : ∀ program, OccursAlongside program (rel program)) :
    Proofs.Step.FeatureOps fun program s => WellFormed program s ∧ rel program s where
  operations := operations_alongside side ops.operations
  issuer program s holds := ops.issuer program s holds.1
  indexed program s holds := ops.indexed program s holds.1
  work _ := workOps_alongside (side _) (occurs _) (ops.work _)
  flow _ := flowOps_alongside (side _) (occurs _) (ops.flow _)
  join _ := joinOps_alongside (side _) (ops.join _)
  starts _ := startsOps_alongside (side _) (ops.starts _)
  scopes _ := scopesOps_alongside (side _) (ops.scopes _)
  subscriptions _ := subscriptionsOps_alongside (side _) (occurs _) (ops.subscriptions _)
  propagation _ := propagationOps_alongside (side _) (occurs _) (ops.propagation _)
  listeners program := {
    raise := fun s occurrence code message marked carried holds member begun =>
      ⟨(ops.listeners program).raise s occurrence code message marked carried holds.1 member begun, by
        rw [Laws.State.raiseCarrying_eq]
        cases marked
        · exact (side program).raise _ _ _ (Laws.State.offered_wellFormed holds.1 _) (Laws.State.isCancel_error _ _)
            (.inl ⟨occurrence, member, rfl, rfl⟩) ((side program).frame _ _ (Proofs.Frame.offered_unmoved s _) holds.2)
        · exact (side program).raise _ _ _ (Laws.State.offered_wellFormed (Laws.State.markEndRaised_wellFormed holds.1 _) _)
            (Laws.State.isCancel_error _ _) (.inl ⟨occurrence, (Laws.State.markEndRaised_occurrences s _).symm ▸ member, rfl, rfl⟩)
            ((side program).frame _ _ (Proofs.Frame.offered_unmoved _ _)
              ((side program).frame _ _ (Proofs.Frame.markEndRaised_unmoved s _) holds.2))⟩
    raiseTaken := fun s flow record scope activation code message holds found ⟨stands, taken⟩ =>
      ⟨(ops.listeners program).raiseTaken s flow record scope activation code message holds.1 found
          ⟨stands, taken.mono fun _ => And.left⟩, by
        rw [Laws.State.raiseCarrying_eq]
        exact (side program).raise _ _ _ (Laws.State.offered_wellFormed holds.1 _) (Laws.State.isCancel_error _ _)
          (.inr ⟨flow, record, _, found, rfl, stands, taken⟩) ((side program).frame _ _ (Proofs.Frame.offered_unmoved s _) holds.2)⟩ }

/-- What the registered compensation hooks keep of `WellFormed` and a property beside it that storing runs keeps, from
the compensation records of `WellFormed`. -/
theorem compensationKeeps_frame {rel : Program → State → Prop} (ops : Proofs.Step.RegisteredOps WellFormed)
    (side : ∀ program, StoresAlongside program (rel program)) (occurs : ∀ program, OccursAlongside program (rel program)) :
    Proofs.Step.CompensationKeeps fun program s => WellFormed program s ∧ rel program s :=
  Proofs.Step.compensationKeeps_of (fun _ => compensationOps_alongside (side _) (ops.compensation _))
    (fun _ => runsOps_alongside (side _) (occurs _) (ops.runs _))

/-- The feature records of `WellFormed` and a property beside it that `Alongside` and `StoresAlongside` gather, from
those of `WellFormed`. -/
theorem registeredOps_alongside {rel : Program → State → Prop} (ops : Proofs.Step.RegisteredOps WellFormed)
    (side : ∀ program, Alongside program (rel program)) (stores : ∀ program, StoresAlongside program (rel program))
    (occurs : ∀ program, OccursAlongside program (rel program)) :
    Proofs.Step.RegisteredOps fun program s => WellFormed program s ∧ rel program s :=
  { featureOps_frame ops.toFeatureOps (fun program => (side program).toFrameAlongside) occurs with
    multiInstance := fun _ => multiInstanceOps_alongside (side _) (occurs _).instances (ops.multiInstance _)
    compensation := fun _ => compensationOps_alongside (stores _) (ops.compensation _)
    runs := fun _ => runsOps_alongside (stores _) (occurs _) (ops.runs _) }

/-! ## Subtree removal of the registered hooks -/

/-- Reservations and queued occurrences keep the scope occurrences of any before-state: a reservation issues one
identity and enters none. -/
theorem scopesKept_occursAlongside (before : State) (program : Program) :
    OccursAlongside program (ScopesKept before) where
  reserve s element scope role continuation released formed _ _ _ kept :=
    have reserves := Laws.State.reserve_reserves s element scope role continuation released
    kept.same reserves.scopes reserves.scopeOrdinals (reserves.table formed.issuer)
  occur s _ _ _ _ _ _ _ _ _ kept := by
    rw [Laws.State.signal_eq]
    exact kept
  compensate s _ _ _ _ _ _ _ _ _ _ kept := by
    rw [Laws.State.signal_eq]
    exact kept
  throwCompensate s _ _ _ _ _ _ _ _ _ kept := by
    rw [Laws.State.signal_eq]
    exact kept
  errorCompensate s _ _ _ _ _ _ _ kept := by
    rw [Laws.State.signal_eq]
    exact kept
  raise s _ _ _ _ kept := by
    rw [Laws.State.signal_eq]
    exact kept
  enterCalled s call variables definition businessKey formed member _ _ _ _ kept := by
    have fresh := Laws.State.enterCalled_fresh formed program (formed.owned.occurrenceScopes call member) variables
      definition businessKey
    rw [Laws.State.enterCalled_eq _ _ _ _ _] at fresh ⊢
    exact kept.enter fresh fun entry member => (Laws.State.mem_scopeList_insert_cases member).imp_right fun new => by
      rw [new]

/-- The registered hooks keep the scope occurrences of any before-state beside `WellFormed`. -/
theorem keepsScopes_contract (ops : Proofs.Step.RegisteredOps WellFormed) (before : State) :
    Laws.Step.HookContract Registry.hooks Proofs.Step.registeredWrites (KeepsScopes before) :=
  Proofs.Step.registered_contract (registeredOps_alongside ops (scopesKept_alongside before)
    (scopesKept_stores before) (scopesKept_occursAlongside before)) Proofs.State.stateFacts

/-- The registered hooks and `Step`'s phases keep beside `WellFormed` the transitions and the issuer a micro-step's body
starts from (`Laws.Step.Framing`, DC12) and the keys it may queue tokens under (DC21), from `Proofs.Frame.FramedBy`. -/
theorem framing_registered (ops : Proofs.Step.RegisteredOps WellFormed) (phases : Laws.Step.ClosurePhases WellFormed)
    (pipeline : Laws.Step.PipelinePhases WellFormed) : Laws.Step.Framing Registry.hooks Proofs.Step.registeredWrites WellFormed :=
  have contract := fun b => Proofs.Step.registered_contract (registeredOps_alongside ops (framedBy_alongside b)
    (framedBy_stores b) (framedBy_occurs b)) Proofs.State.stateFacts
  have body := fun b => bodyPhases_alongside phases.toBodyPhases fun program => framedBy_body b program
  { phases, contract, body
    pipeline := fun b => Laws.Step.complete_keeps (contract b) (body b) (framedBy_pipelinePhases b pipeline)
      Proofs.State.stateFacts
    queueBatch := fun s unit grouped => (by constructor <;> rw [Laws.State.queueBatch_grouped_eq]), queueIdle := fun _ _ _ _ held => idleReported_queueBatch held,
    queueParked := fun _ _ _ _ held => parkedReported_queueBatch held,
    queueReach := fun _ _ _ _ held => (reported_queueBatch held).2, formed := fun _ _ formed => formed,
    queueUnbatched := fun s unit grouped => Laws.State.queueBatch_unbatched s unit grouped, offers := Proofs.Step.registered_offerStable }

/-- The registered hooks and `Step`'s phases keep beside `WellFormed` the counters of the state a closure starts from
(`Laws.State.CountersFrom`, DC12) and every occurrence keyed in its scope occurrence (`Proofs.Frame.Keyed`, DC26), for
every start (`Laws.Step.StartKeeps`). -/
theorem keysAux_registered (ops : Proofs.Step.RegisteredOps WellFormed) (phases : Laws.Step.ClosurePhases WellFormed)
    (pipeline : Laws.Step.PipelinePhases WellFormed) : Laws.Step.StartKeeps Registry.hooks Proofs.Step.registeredWrites Proofs.State.KeysAux :=
  have contract := fun start => Proofs.Step.registered_contract (registeredOps_alongside ops
    (fun program => alongside_both (countersFrom_alongside start program) (keyed_alongside program))
    (fun program => storesAlongside_both (countersFrom_stores start program) (keyed_stores program))
    (fun program => occursAlongside_both (countersFrom_occurs start program) (keyed_occurs program))) Proofs.State.stateFacts
  have closure := fun start => closurePhases_alongside phases
    (fun program => closureAlongside_both (countersFrom_closure start program) (keyed_closure program))
    countersKeyed_reissue
  ⟨contract, closure, fun start => Laws.Step.complete_keeps (contract start) (closure start).toBodyPhases
    (pipelinePhases_both (countersFrom_pipelinePhases start pipeline) (keyed_pipelinePhases pipeline))
    Proofs.State.stateFacts⟩

/-- The walk of `KeepsScopes` under the registered hooks, from the records and phases of `WellFormed`: an input's start
keeps it of a committed before-state (`KeepsScopes.self`). -/
theorem keepsScopesWalk_registered (ops : Proofs.Step.RegisteredOps WellFormed) (phases : Laws.Step.Phases WellFormed)
    (pipeline : Laws.Step.PipelinePhases WellFormed) : KeepsScopesWalk Registry.hooks :=
  fun _ _ before _ ⟨formed, committed, rested⟩ ran =>
    (Proofs.State.running_keeps (keepsScopes_contract ops before) (keepsScopes_phases phases before formed committed)
      (Laws.Step.complete_keeps (keepsScopes_contract ops before) (keepsScopes_phases phases before formed committed).toBodyPhases
        (keepsScopes_pipelinePhases pipeline before) Proofs.State.stateFacts)
      (framing_registered ops phases.toClosurePhases pipeline) (keysAux_registered ops phases.toClosurePhases pipeline)
      (fun _ _ holds => holds.1) committed rested
      ⟨Laws.State.reset_wellFormed formed committed, (KeepsScopes.self formed).2⟩ ran).1

/-- `SubtreeRemoved` of the registered hooks, from the records and phases of `WellFormed`. -/
theorem subtreeRemoved_registered (ops : Proofs.Step.RegisteredOps WellFormed) (phases : Laws.Step.Phases WellFormed)
    (pipeline : Laws.Step.PipelinePhases WellFormed) : SubtreeRemoved Registry.hooks :=
  subtreeRemoved_of_keeps (keepsScopesWalk_registered ops phases pipeline)

/-! ## End facts of the registered hooks -/

/-- The state operations the hooks apply keep an input's end facts from its start under any exemption, since each frames
them (`Kernel.Laws.Step.EndsFrames`): the hooks then keep `Laws.Step.EndsInv` by their feature lemmas
(`endsInv_contract`). -/
theorem endsKept_alongside (b : State) (x : Option (OccurrenceId × OccurrenceKey)) (program : Program) {srel : State → Prop} :
    Alongside program (Laws.Step.EndsKept b x) srel where
  frame _ _ moved kept := kept.unmoved moved.occurrences moved.activations ⟨moved.scopeMap, moved.instanceId⟩
    (.of_same (congrArg (List.map ScopeOccurrence.id) moved.scopes) moved.scopeOrdinals moved.occurrenceOrdinals moved.table)
    (.of_eq (by simp only [Laws.Step.endKeys, moved.transitions, moved.ended])) moved.table
  emit s _ _ _ _ _ _ _ kept := by
    rw [Laws.State.emit_eq]
    exact kept.unmoved rfl rfl ⟨rfl, rfl⟩ (.refl _) (.refl _)
  complete s _ _ _ _ _ kept := by
    rw [Laws.State.signal_eq]
    exact kept.unmoved rfl rfl ⟨rfl, rfl⟩ (.refl _) (.refl _)
  park _ _ _ _ kept := by rw [Laws.State.park_eq]; exact kept.unmoved rfl rfl ⟨rfl, rfl⟩ (.refl _) (.refl _)
  raise s _ _ _ _ _ kept := by
    rw [Laws.State.signal_eq]
    exact kept.unmoved rfl rfl ⟨rfl, rfl⟩ (.refl _) (.refl _)
  signalBegin s _ _ _ _ kept := by
    rw [Laws.State.signal_eq]
    exact kept.unmoved rfl rfl ⟨rfl, rfl⟩ (.refl _) (.refl _)
  enterScope s element parent locals owner formed stands _ _ _ kept :=
    kept.step formed (Laws.Step.enterScope_frame formed element stands locals owner)
  reserve _ element _ formed stands _ _ kept := kept.step formed (Laws.Step.reserve_frame formed element stands.mem)
  leaveScope le _ _ formed present _ kept := kept.step formed (Laws.Step.leaveScope_frame formed present)
  clearInside le _ _ _ formed present inside kept := kept.step formed (Laws.Step.clearInside_frame formed present inside)
  disarm s host formed kept := kept.step formed (Laws.Step.disarm_frame s host)
  setVariable s target name value formed kept := kept.step formed (Laws.Step.setVariable_frame s target name value)
  removeVariable s target name formed kept := kept.step formed (Laws.Step.removeVariable_frame s target name)
  instanceBegin s _ _ _ _ kept := by
    rw [Laws.State.signal_eq]
    exact kept.unmoved rfl rfl ⟨rfl, rfl⟩ (.refl _) (.refl _)
  defer s _ _ _ _ kept := by
    rw [Laws.State.deferBegins_eq]
    exact kept.unmoved rfl rfl ⟨rfl, rfl⟩ (.refl _) (.refl _)
  leaveInstance le _ _ _ formed _ _ present kept := kept.step formed (Laws.Step.leaveScope_frame formed present)
  runs _ _ _ _ _ kept := kept.unmoved rfl rfl ⟨rfl, rfl⟩ (.refl _) (.refl _)

/-- Storing compensation runs keeps an input's end facts from its start. -/
theorem endsKept_stores (b : State) (x : Option (OccurrenceId × OccurrenceKey)) (program : Program) :
    StoresAlongside program (Laws.Step.EndsKept b x) :=
  { (endsKept_alongside b x program).toFrameAlongside with
    storeRuns := fun _ _ _ _ _ kept _ _ => kept.unmoved rfl rfl ⟨rfl, rfl⟩ (.refl _) (.refl _) }

/-- The closure's phases keep an input's end facts from its start: journalling the draft as its unit's transition
permutes them, and beginning and cancelling frame them (`Kernel.Laws.Step.EndsFrames`). Ordering the journal at the
commit is no closure phase: it moves the end facts out of the input in progress, so `removedEndOnce` reads them off the
settled closure. -/
theorem endsKept_closureAlongside (b : State) (program : Program) :
    ClosureAlongside program (Laws.Step.EndsKept b none) where
  toFrameAlongside := (endsKept_alongside b none program).toFrameAlongside
  unreport s kept := Laws.Step.EndsKept.unreport s kept
  journal s _ transition _ kept fresh _ ended := kept.unmoved rfl rfl ⟨rfl, rfl⟩ (.refl _) (by
    simp only [Laws.Step.endKeys]
    refine List.Perm.map _ ((List.Perm.append_right _ ((Laws.State.values_insert_perm fresh).flatMap_right _)).trans ?_)
    simp only [List.flatMap_cons, ended]
    simpa using List.perm_append_comm)
  queueBatch s unit _ _ _ kept := by rw [Laws.State.queueBatch_grouped_eq]; exact kept.unmoved rfl rfl ⟨rfl, rfl⟩ (.refl _) (.refl _)
  dequeue _ _ _ _ kept := kept.unmoved rfl rfl ⟨rfl, rfl⟩ (.refl _) (.refl _)
  unqueue _ _ _ kept := kept.unmoved rfl rfl ⟨rfl, rfl⟩ (.refl _) (.refl _)
  untoken _ _ _ _ kept := by rw [Laws.State.takeToken_eq]; exact kept.unmoved rfl rfl ⟨rfl, rfl⟩ (.refl _) (.refl _)
  begin _ _ role sourceType formed stands admitted _ _ kept :=
    kept.step formed (Laws.Step.beginOccurrence_frame formed stands admitted role sourceType)
  cancel le _ id formed kept := kept.step formed (Laws.Step.cancelOccurrence_frame formed id)

/-- Reservations and queued occurrences keep an input's end facts from its start, which they frame
(`Kernel.Laws.Step.EndsFrames`). -/
theorem endsKept_occursAlongside (b : State) (x : Option (OccurrenceId × OccurrenceKey)) (program : Program) :
    OccursAlongside program (Laws.Step.EndsKept b x) where
  reserve _ element _ role continuation released formed stands _ _ kept :=
    kept.step formed (Laws.Step.reserve_frame formed element stands.mem role continuation released)
  occur s _ _ _ _ _ _ _ _ _ kept := by
    rw [Laws.State.signal_eq]
    exact kept.unmoved rfl rfl ⟨rfl, rfl⟩ (.refl _) (.refl _)
  compensate s _ _ _ _ _ _ _ _ _ _ kept := by
    rw [Laws.State.signal_eq]
    exact kept.unmoved rfl rfl ⟨rfl, rfl⟩ (.refl _) (.refl _)
  throwCompensate s _ _ _ _ _ _ _ _ _ kept := by
    rw [Laws.State.signal_eq]
    exact kept.unmoved rfl rfl ⟨rfl, rfl⟩ (.refl _) (.refl _)
  errorCompensate s _ _ _ _ _ _ _ kept := by
    rw [Laws.State.signal_eq]
    exact kept.unmoved rfl rfl ⟨rfl, rfl⟩ (.refl _) (.refl _)
  raise s _ _ _ _ kept := by
    rw [Laws.State.signal_eq]
    exact kept.unmoved rfl rfl ⟨rfl, rfl⟩ (.refl _) (.refl _)
  enterCalled s call variables definition businessKey formed member _ _ _ _ kept :=
    kept.step formed (Laws.Step.enterCalled_frame formed program (formed.owned.occurrenceScopes call member) variables
      definition businessKey)

/-- The registered hooks keep an input's end facts from its start beside `WellFormed`, under any exemption
(`Laws.Step.EndsInv`), the hook contract `Laws.Step.complete_ends` and `MicroStepsKeepEnds` rest on. -/
theorem endsInv_contract (ops : Proofs.Step.RegisteredOps WellFormed) (b : State) (x : Option (OccurrenceId × OccurrenceKey)) :
    Laws.Step.HookContract Registry.hooks Proofs.Step.registeredWrites (Laws.Step.EndsInv b x) :=
  Proofs.Step.registered_contract (registeredOps_alongside ops (fun program => endsKept_alongside b x program) (endsKept_stores b x)
    (endsKept_occursAlongside b x))
    Proofs.State.stateFacts

/-- The registered hooks keep an input's end facts under any exemption, an outflow's flows read off states that kept
`WellFormed` alone (`Laws.Step.complete_ends`): the end facts read no flow token. -/
theorem endsInv_sourced (ops : Proofs.Step.RegisteredOps WellFormed) (b : State) (x : Option (OccurrenceId × OccurrenceKey)) :
    Laws.Step.HookContract Registry.hooks Proofs.Step.registeredWrites (Laws.Step.EndsInv b x) fun program s => WellFormed program s ∧ True :=
  Proofs.Step.registered_sourced (endsInv_contract ops b x) fun program =>
    flowOps_alongside (endsKept_alongside b x program (srel := fun _ => True)).toFrameAlongside
      (endsKept_occursAlongside b x program) (ops.flow program)

/-! ## The draft the registered hooks leave -/

/-- The registered hooks keep whatever holds of the draft, but for the dropped firings and the opened items
(`untraced`), when told of a cancellation, which no feature hears, or of variable writes, which Subscriptions offers to Conditional items by
queueing the firings they decide and recording the others (`Laws.Subscriptions`). -/
theorem registered_keeps (keeps : Draft → Prop) :
    ∀ ctx writes state after, keeps (untraced state.draft) → Registry.hooks.written ctx writes state = .ok after →
      keeps (untraced after.draft) :=
  fun ctx _ _ _ kept ran => by
    rw [Laws.Registry.hooks_written] at ran
    exact Laws.Subscriptions.offerWrites_keeps (subscriptionsOps_draft ctx.program keeps) kept ran

/-- The registered hooks log no write when told of variable writes. -/
theorem registered_writes (log : List WriteEvent) :
    ∀ ctx writes state after, state.writes = log → Registry.hooks.written ctx writes state = .ok after →
      after.writes = log :=
  fun ctx _ _ _ kept ran => by
    rw [Laws.Registry.hooks_written] at ran
    exact Laws.Subscriptions.offerWrites_keeps (subscriptionsOps_writes ctx.program log) kept ran

/-- The registered hooks journal no end when told of variable writes (`registered_keeps`), so
each micro-step leaves the draft without end facts (`Laws.Step.microStep_drafts`). -/
theorem registered_quiet :
    ∀ ctx writes state after, state.draft.ended = [] → Registry.hooks.written ctx writes state = .ok after →
      after.draft.ended = [] :=
  registered_keeps (·.ended = [])

/-- PD2: every committed micro-step of the registered hooks leaves the draft's Ready list empty, so the Ready list the
next micro-step journals names only the occurrences it holds (`Laws.Hooks.hold_ready`). -/
theorem registered_ready {ctx : Ctx} {unit : UnitKey} {cause : Cause} {element : Option ElementId} {owner : ScopeOccurrenceId}
    {body : State → Outcome} {state after : State}
    (ran : Step.microStep Registry.hooks ctx unit cause element owner body state = .ok after) : after.draft.ready = [] :=
  Laws.Step.microStep_ready (registered_keeps (·.ready = [])) ran

/-- `MicroStepsKeepEnds` of the registered hooks, from the records and phases of `WellFormed`; `removedEndOnce` then
gives `RemovedEndOnce`. -/
theorem microStepsKeepEnds_registered (ops : Proofs.Step.RegisteredOps WellFormed)
    (phases : Laws.Step.Phases WellFormed) (pipeline : Laws.Step.PipelinePhases WellFormed) :
    MicroStepsKeepEnds Registry.hooks := by
  have kept := fun b => microStepsKeep_alongside (rel := fun _ => Laws.Step.EndsKept b none) (endsInv_contract ops b none)
    phases.toClosurePhases (endsKept_closureAlongside b)
    (fun _ => Laws.Step.EndsKept.reissue) Proofs.State.stateFacts
    (Laws.Step.complete_ends (endsInv_sourced ops b) (fun _ _ holds => ⟨holds.1, trivial⟩) phases pipeline
      Proofs.State.stateFacts)
    (framing_registered ops phases.toClosurePhases pipeline)
  refine ⟨fun ctx unit cause transition b state after runs holds between first ran =>
    ⟨(kept b).1 ctx unit cause transition state after runs holds between first ran,
      Laws.Step.microStep_drafts registered_quiet ran⟩,
    fun ctx log unit b state after holds between step => ⟨(kept b).2 ctx log unit state after holds between step, ?_⟩⟩
  obtain ⟨_, _, _, ⟨_, _, ran⟩⟩ := step.microStep
  exact Laws.Step.microStep_drafts registered_quiet ran

/-- `RemovedEndOnce` of the registered hooks, from the records and phases of `WellFormed`. -/
theorem removedEndOnce_registered (ops : Proofs.Step.RegisteredOps WellFormed) (phases : Laws.Step.Phases WellFormed)
    (pipeline : Laws.Step.PipelinePhases WellFormed) : RemovedEndOnce Registry.hooks :=
  removedEndOnce (microStepsKeepEnds_registered ops phases pipeline) (keysAux_registered ops phases.toClosurePhases pipeline)
    Proofs.State.stateFacts (framing_registered ops phases.toClosurePhases pipeline) (fun _ _ _ held => held.1)
    (fun _ _ formed keys => ⟨formed, .refl _, keys⟩) (fun _ _ _ held => held.2.1)
    (Laws.Step.settlesFrom_of (Proofs.Step.registered_contract ops Proofs.State.stateFacts) phases.toClosurePhases
      Proofs.State.stateFacts (Laws.Step.complete_keeps (Proofs.Step.registered_contract ops Proofs.State.stateFacts)
        phases.toBodyPhases pipeline Proofs.State.stateFacts)
      (framing_registered ops phases.toClosurePhases pipeline) fun _ _ held => held) Proofs.Step.registered_offerStable

/-! ## The clearings of the registered hooks

A Terminate End's and an interrupting Event Sub-Process start's clearings are `Laws.State.ClearsInside` transitions of a
well-formed state (`Laws.Scopes.clearInside_clears`). -/

/-- `Laws.Scopes.TerminateClears` of the registered hooks: a Terminate End arriving as an occurrence of a well-formed
state clears its scope occurrence, keeping only that occurrence, and queues its completion, which the clearing does not
read (TEND-REGION-01, BPMN 2.0.2 §13.5.6). -/
theorem registered_terminateClears {ctx : Ctx} {header : Header} {payload : EventPayload} {occurrence : Occurrence}
    {state after : State} (formed : WellFormed ctx.program state) (member : occurrence ∈ state.occurrences)
    (ran : Registry.hooks.arriveThrow ctx header payload .terminate occurrence state = .ok after) :
    Laws.Scopes.TerminateClears true occurrence.scope occurrence.id state after := fun _ => by
  rw [Laws.Registry.hooks_arriveThrow, Laws.Propagation.arriveThrow_terminate] at ran
  cases ran
  have left := Laws.Scopes.clearsInside_signal
    (Laws.Scopes.clearInside_clears (le := ctx.positionLe) formed (formed.owned.occurrenceScopes occurrence member) [occurrence.id])
    (.complete occurrence.id (.flows []) (.values []) .outward)
  split
  · exact Laws.Scopes.clearsInside_signal left _
  · exact left

/-- `Laws.Scopes.InterruptingStart` of the registered hooks: an Event Sub-Process entered as an occurrence of a
well-formed state, in a context reading its start as the registered hooks do (every Step context,
`Laws.Step.inputCtx_queries`), enters its Scope on the clearing of its parent scope occurrence that keeps only its own
occurrence and its start Event's reservation when its start interrupts (`Feature.Subscriptions.startInterrupts`), and on
the arrival's state otherwise (§13.5.4, IMESP). The declared flag is the one its owner reads (`Feature.Scopes.eventStart`,
KD7's raw-flag rule). -/
theorem registered_interruptingStart {ctx : Ctx} {header : Header} {payload : ScopePayload} {occurrence : Occurrence}
    {entry : ScopeEntry} {state after : State} {result : Option ScopeOccurrenceId} {start : Subscription}
    {declared : Bool} (formed : WellFormed ctx.program state) (member : occurrence ∈ state.occurrences)
    (reads : ctx.eventStart = Registry.hooks.eventStart) (started : Feature.Scopes.eventStart payload = some (start, declared))
    (unstood : ctx.program.standsParent header.id = false)
    (ran : Registry.hooks.enterSubProcess ctx header payload occurrence entry state = .ok (after, result)) :
    ∃ cleared, Laws.Scopes.InterruptingStart (Feature.Subscriptions.startInterrupts start declared) occurrence.scope
      (occurrence.id :: entry.inner.toList) state cleared ∧
      (Feature.Subscriptions.startInterrupts start declared = false → cleared = state) ∧
      Feature.Scopes.enter ctx header payload occurrence (.ok (Feature.Scopes.heldStart occurrence entry.inner cleared, none))
        cleared = .ok (after, result) := by
  rw [Laws.Registry.hooks_enterSubProcess] at ran
  refine Laws.Scopes.enterSubProcess_interrupts (read := start) formed (Laws.State.disarm_wellFormed formed) member (Laws.Scopes.eventStart_kind started) ?_ unstood ran
  simp only [reads, Laws.Registry.hooks_eventStart, started, Option.map_some]

/-- A Compensation Event Sub-Process arriving through the registered hooks, in a context reading its start as they do,
enters its Scope on the arrival's state whatever `isInterrupting` the IL carries: its start interrupts nothing (BPMN
2.0.2 Table 10.87), so its arrival leaves its parent scope occurrence's contents as they were. -/
theorem registered_compensationStart {ctx : Ctx} {header : Header} {payload : ScopePayload} {occurrence : Occurrence}
    {entry : ScopeEntry} {state after : State} {result : Option ScopeOccurrenceId} {start : Subscription}
    {declared : Bool} (reads : ctx.eventStart = Registry.hooks.eventStart)
    (kind : payload.kind = .eventSubProcess start declared) (compensates : start.trigger = .compensation)
    (ran : Registry.hooks.enterSubProcess ctx header payload occurrence entry state = .ok (after, result)) :
    Feature.Scopes.enter ctx header payload occurrence (.ok (Feature.Scopes.heldStart occurrence entry.inner state, none))
      state = .ok (after, result) := by
  rw [Laws.Registry.hooks_enterSubProcess] at ran
  refine Laws.Scopes.enterSubProcess_uninterrupted (read := start) kind ?_ ran
  simp only [reads, Laws.Registry.hooks_eventStart, Laws.Scopes.eventStart_of_kind kind, Option.map_some,
    Laws.Subscriptions.startInterrupts_compensation compensates]

end Kernel.Proofs.Cancellation
