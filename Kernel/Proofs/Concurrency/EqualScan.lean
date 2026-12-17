module

public import Kernel.Proofs.Concurrency.EqualHook
import all Kernel.State
import all Kernel.State.Busy
import all Kernel.Hooks
import all Kernel.Feature.Propagation.Throws

/-! # Spike: a hook that scans every open item is a local step

The Signal throw reads the items of one address, wherever they wait. Its footprint names them by the predicate it filters
with (`Cell.itemsWhere`), so another unit's item is apart from it exactly when that predicate refuses the item. -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal

open Kernel Kernel.Laws.State Kernel.Feature.Propagation

/-! ## The writer's side -/

/-- What putting `item` writes. -/
inductive PutWrites (item : OpenItem) (s : State) : Cell → Prop where
  | item : PutWrites item s (.item item.id)
  | scanned {p} : (p item = true ∨ ∃ old, s.openItems[item.id]? = some old ∧ p old = true) → PutWrites item s (.itemsWhere p)
  | attached {host} : (((s.openItems[item.id]?).bind (·.attachedTo)) = some host ∨ item.attachedTo = some host) →
      PutWrites item s (.attached host)
  | idled : PutWrites item s (.idled s.issuing)

/-- What it reads: those cells, and whose reports it writes. -/
inductive PutReads (item : OpenItem) (s : State) : Cell → Prop where
  | own {c} : PutWrites item s c → PutReads item s c
  | running : PutReads item s .running

theorem scan_insert {m m' : OpenItems} (item : OpenItem) (p : OpenItem → Bool)
    (same : (m'.filter fun _ i => p i) = m.filter fun _ i => p i) :
    ((m'.insert item.id item).filter fun _ i => p i) = (m.insert item.id item).filter fun _ i => p i := by
  refine Std.ExtTreeMap.ext_getElem? fun k => ?_
  have at_ : (m'.filter fun _ i => p i)[k]? = (m.filter fun _ i => p i)[k]? := by rw [same]
  simp only [Std.ExtTreeMap.getElem?_filter, Std.ExtTreeMap.getElem?_insert] at at_ ⊢
  by_cases hit : compare item.id k = .eq
  · simp [hit]
  · simpa [hit] using at_

theorem scan_other {m : OpenItems} (item : OpenItem) (p : OpenItem → Bool) (no : p item = false)
    (old : ∀ i, m[item.id]? = some i → p i = false) :
    ((m.insert item.id item).filter fun _ i => p i) = m.filter fun _ i => p i := by
  refine Std.ExtTreeMap.ext_getElem? fun k => ?_
  simp only [Std.ExtTreeMap.getElem?_filter, Std.ExtTreeMap.getElem?_insert]
  by_cases hit : compare item.id k = .eq
  · have := Std.LawfulEqCmp.eq_of_compare hit
    subst this
    cases found : m[item.id]? with
    | none => simp [no]
    | some i => simp [Option.filter, no, old i found]
  · simp [hit]

/-! ## The scanning hook -/

/-- The predicate a Signal throw of `address` filters the open items with. -/
def Waits (address : SignalAddress) (item : OpenItem) : Bool := item.kind.view.signal.any (address.matches ·.address)

/-- What choosing the receivers of `address` reads: the items waiting for it, and the chain that names each one's process
instance. -/
inductive ReceiverReads (address : SignalAddress) (s : State) : Cell → Prop where
  | waiting : ReceiverReads address s (.itemsWhere (Waits address))
  | seen {key : ItemKey} {item c} : s.openItems[key]? = some item → Waits address item = true → Chain item.scope c → ReceiverReads address s c
  | instanceId : ReceiverReads address s .instanceId

theorem itemList_filter (m : OpenItems) (p : OpenItem → Bool) : (itemList m).filter p = itemList (m.filter fun _ i => p i) := by
  simp only [itemList_toList, Std.ExtTreeMap.toList_filter, List.filter_map]
  rfl

theorem ownReceivers_congr {ctx : Ctx} (invariant : ctx.program.options.branchSchedule = .orderInvariant) {address : SignalAddress}
    {s s' : State} (agree : ∀ c, ReceiverReads address s c → c.Agree s s') : ownReceivers ctx s' address = ownReceivers ctx s address := by
  have waiting := agree _ .waiting
  simp only [Cell.Agree] at waiting
  have list : (itemList s'.openItems).filter (Waits address) = (itemList s.openItems).filter (Waits address) := by
    rw [itemList_filter, itemList_filter, waiting]
  have named : ∀ item ∈ (itemList s.openItems).filter (Waits address), s'.instanceOf item.scope = s.instanceOf item.scope := by
    intro item inside
    obtain ⟨held, waits⟩ := List.mem_filter.mp inside
    obtain ⟨key, found⟩ : ∃ key, s.openItems[key]? = some item := by
      rw [itemList_toList, List.mem_map] at held
      obtain ⟨⟨key, _⟩, entry, rfl⟩ := held
      exact ⟨key, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp entry⟩
    exact instanceOf_seen (fun c seen => agree c (.seen found waits seen)) (agree _ .instanceId)
  unfold ownReceivers
  simp only [invariant]
  change List.mergeSort ((itemList s'.openItems).filter (Waits address)) _ = List.mergeSort ((itemList s.openItems).filter (Waits address)) _
  rw [list]
  refine (List.map_id _).symm.trans ((List.map_mergeSort fun a ina b inb => ?_).trans (by rw [List.map_id]))
  simp only [id, named a ina, named b inb]

/-- What a Signal throw reads: the running micro-step, its own scope occurrence's chain and the clock, and the receivers of
the address it evaluates there. -/
inductive ThrowReads (ctx : Ctx) (record : SignalThrow) (origin : Origin) (occurrence : Occurrence) (s : State) : Cell → Prop where
  | running : ThrowReads ctx record origin occurrence s .running
  | evaluated {c} : EvalReads occurrence.scope c → ThrowReads ctx record origin occurrence s c
  | thrower {c} : Chain origin.scope c → ThrowReads ctx record origin occurrence s c
  | receivers {address c} : thrownAddress ctx (s.evalContext ctx.program occurrence.scope) record = .ok address →
      ReceiverReads address s c → ThrowReads ctx record origin occurrence s c
  | instanceId : ThrowReads ctx record origin occurrence s .instanceId

/-- The cells of a Signal throw: it writes its own batches and nothing else. -/
def throwCells (ctx : Ctx) (record : SignalThrow) (origin : Origin) (occurrence : Occurrence) (s : State) : Footprint :=
  ⟨ThrowReads ctx record origin occurrence s, (· = .running)⟩

theorem signals_fold (items : List OpenItem) (made : OpenItem → Signal) (s : State) :
    items.foldl (fun state item => state.signal (made item)) s = { s with batchSignals := s.batchSignals ++ items.map made } := by
  induction items generalizing s with
  | nil => simp
  | cons item rest ih =>
    rw [List.foldl_cons, ih, signal_eq]
    simp only [List.map_cons, List.append_assoc, List.singleton_append]

/-- **The registered Signal throw is a local step**, for every payload, context and state of a program that crosses no mark
(every admitted `orderInvariant` program, `Laws.AdmissionRegistry.unmarked_of_admit`): the whole scan included. -/
theorem throwSignal_local {Holds : State → Prop} (ctx : Ctx) (payload : EventPayload) (record : SignalThrow) (origin : Origin)
    (occurrence : Occurrence) (invariant : ctx.program.options.branchSchedule = .orderInvariant) (unmarked : Unmarked ctx.program) :
    Local Holds (fun s => (throwSignal ctx payload record origin occurrence s).map (·, ())) (throwCells ctx record origin occurrence) := by
  intro s s' _ _ agree
  have context := evalContext_seen (program := ctx.program) (scope := occurrence.scope) fun c seen => agree c (.evaluated seen)
  have visible := visible_seen (program := ctx.program) (base := occurrence.scope) fun c seen => agree c (.evaluated (.seen seen))
  have thrower : throwerRef s' origin = throwerRef s origin := by
    simp only [throwerRef, instanceOf_seen (fun c seen => agree c (.thrower seen)) (agree _ .instanceId)]
  have run := agree _ .running
  simp only [Cell.Agree, runningOf, Prod.mk.injEq] at run
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := run
  have issuers : ctx.recordedIssuer s' record.asynchronous = ctx.recordedIssuer s record.asynchronous := by
    simp only [Ctx.recordedIssuer, crossed_unmarked unmarked]
  simp only [throwSignal, context, visible, crossed_unmarked unmarked, thrower, issuers, bind, Except.bind, Bool.and_false,
    Bool.false_eq_true, ite_false, signals_fold]
  cases ctx.evaluateBusinessKey (s.evalContext ctx.program occurrence.scope) "signal-business-key-type" record.businessKey with
  | error e => exact ⟨fun _ _ => ⟨e, rfl⟩, fun _ _ ran => (nomatch ran)⟩
  | ok businessKey =>
    cases signalPayload ctx (s.evalContext ctx.program occurrence.scope) (s.visible ctx.program occurrence.scope) record with
    | error e => exact ⟨fun _ _ => ⟨e, rfl⟩, fun _ _ ran => (nomatch ran)⟩
    | ok variables =>
      cases addressed : thrownAddress ctx (s.evalContext ctx.program occurrence.scope) record with
      | error e => exact ⟨fun _ _ => ⟨e, rfl⟩, fun _ _ ran => (nomatch ran)⟩
      | ok address =>
        have receivers := ownReceivers_congr invariant fun c reads => agree c (.receivers addressed reads)
        simp only [receivers]
        cases ctx.recordedIssuer s record.asynchronous with
        | error e => exact ⟨fun _ _ => ⟨e, rfl⟩, fun _ _ ran => (nomatch ran)⟩
        | ok issuer =>
          refine ⟨fun _ failed => (nomatch failed), fun t a ran => ?_⟩
          obtain rfl := congrArg Prod.fst (Except.ok.inj ran)
          refine ⟨_, rfl, fun c => ?_⟩
          by_cases own : c = .running
          · subst own
            refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
            simp [Cell.Agree, runningOf, signal_eq, r1, r2, r3, r4, r5, r6, r7]
          · refine ⟨fun h => absurd h own, fun _ => ?_⟩
            cases c <;> first | exact absurd rfl own | exact ⟨rfl, rfl⟩

/-! ## Putting an item is local, scans included -/

theorem attached_congr {index index' : ItemIndex OccurrenceId} (scope : ItemKey) (old new : Option OccurrenceId) {owner : OccurrenceId}
    (same : ∀ o, Moved old new o → index'[o]? = index[o]?) (moved : Moved old new owner) :
    (itemsPut (itemsDrop index' scope old) scope new)[owner]? = (itemsPut (itemsDrop index scope old) scope new)[owner]? := by
  have put : ∀ (i : ItemIndex OccurrenceId) a, itemsPut i scope (some a) = settled i a ((i.getD a ∅).insert scope ()) := fun i a => by
    simp only [itemsPut, insert_settled]
  have drop : ∀ (i : ItemIndex OccurrenceId) a, itemsDrop i scope (some a) = settled i a ((i.getD a ∅).erase scope) := fun i a => rfl
  have atOwner := same owner moved
  cases old with
  | none =>
    cases new with
    | none => rcases moved with h | h <;> cases h
    | some b =>
      have atB := same b (.inr rfl)
      simp only [put, itemsDrop, settled_getElem?, Std.ExtTreeMap.getD_eq_getD_getElem?, atOwner, atB]
  | some a =>
    have atA := same a (.inl rfl)
    cases new with
    | none => simp only [itemsPut, drop, settled_getElem?, Std.ExtTreeMap.getD_eq_getD_getElem?, atOwner, atA]
    | some b =>
      have atB := same b (.inr rfl)
      simp only [put, drop, settled_getElem?, Std.ExtTreeMap.getD_eq_getD_getElem?, atOwner, atA, atB]

theorem attached_other (index : ItemIndex OccurrenceId) (scope : ItemKey) (old new : Option OccurrenceId) {owner : OccurrenceId}
    (unmoved : ¬ Moved old new owner) : (itemsPut (itemsDrop index scope old) scope new)[owner]? = index[owner]? := by
  have put : ∀ (i : ItemIndex OccurrenceId) a, itemsPut i scope (some a) = settled i a ((i.getD a ∅).insert scope ()) := fun i a => by
    simp only [itemsPut, insert_settled]
  have drop : ∀ (i : ItemIndex OccurrenceId) a, itemsDrop i scope (some a) = settled i a ((i.getD a ∅).erase scope) := fun i a => rfl
  have apart : ∀ a, a ≠ owner → ¬ compare a owner = .eq := fun a h same => h (Std.LawfulEqCmp.eq_of_compare same)
  cases old with
  | none =>
    cases new with
    | none => rfl
    | some b => simp only [put, itemsDrop, settled_getElem?, apart b fun h => unmoved (.inr (by rw [h])), ite_false]
  | some a =>
    cases new with
    | none => simp only [itemsPut, drop, settled_getElem?, apart a fun h => unmoved (.inl (by rw [h])), ite_false]
    | some b =>
      simp only [put, drop, settled_getElem?, apart a fun h => unmoved (.inl (by rw [h])),
        apart b fun h => unmoved (.inr (by rw [h])), ite_false]

theorem putItem_local {Holds : State → Prop} (item : OpenItem) :
    Local Holds (fun s => .ok (s.putItem item, ())) fun s => ⟨PutReads item s, PutWrites item s⟩ := by
  refine Local.write fun s s' _ _ agree => ?_
  have run := agree _ .running
  simp only [Cell.Agree, runningOf, Prod.mk.injEq] at run
  obtain ⟨issuing, next, r3, r4, r5, r6, r7⟩ := run
  have at_ := agree _ (.own .item)
  simp only [Cell.Agree] at at_
  have report := agree _ (.own .idled)
  simp only [Cell.Agree] at report
  rw [putItem_eq, putItem_eq]
  simp only [issuing, at_]
  refine ⟨trivial, fun c => ?_⟩
  cases c
  case item key =>
    by_cases same : item.id = key
    · subst same; exact ⟨fun _ => by simp [Cell.Agree], fun h => absurd .item h⟩
    · refine ⟨fun h => (by cases h; exact absurd rfl same), fun _ => ⟨?_, ?_⟩⟩ <;>
        simp [Cell.Agree, Std.ExtTreeMap.getElem?_insert, same]
  case itemsWhere p =>
    by_cases hit : p item = true ∨ ∃ old, s.openItems[item.id]? = some old ∧ p old = true
    · exact ⟨fun _ => scan_insert item p (agree _ (.own (.scanned hit))), fun h => absurd (.scanned hit) h⟩
    · have no : p item = false := by simpa using fun h => hit (.inl h)
      have old : ∀ i, s.openItems[item.id]? = some i → p i = false := fun i found => by
        simpa using fun h => hit (.inr ⟨i, found, h⟩)
      exact ⟨fun h => (by cases h; contradiction),
        fun _ => ⟨scan_other item p no old, scan_other item p no fun i found => old i (at_ ▸ found)⟩⟩
  case attached host =>
    by_cases inside : Moved ((s.openItems[item.id]?).bind (·.attachedTo)) item.attachedTo host
    · exact ⟨fun _ => attached_congr _ _ _ (fun o (moved : Moved _ _ o) => agree (.attached o) (.own (.attached moved))) inside, fun h => absurd (.attached inside) h⟩
    · exact ⟨fun h => (by cases h; contradiction), fun _ => ⟨attached_other _ _ _ _ inside, attached_other _ _ _ _ inside⟩⟩
  case idled unit =>
    by_cases same : s.issuing = unit
    · subst same
      exact ⟨fun _ => idleReport_congr _ report, fun h => absurd .idled h⟩
    · exact ⟨fun h => (by cases h; exact absurd rfl same),
        fun _ => ⟨idleReport_other _ _ same, idleReport_other _ _ same⟩⟩
  case running =>
    exact ⟨fun h => (nomatch h), fun _ => ⟨rfl, by simp [Cell.Agree, runningOf, issuing]⟩⟩
  all_goals exact ⟨fun h => (nomatch h), fun _ => ⟨rfl, rfl⟩⟩

end Kernel.Proofs.Concurrency.Equal
