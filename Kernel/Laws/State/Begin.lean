module

public import Kernel.Laws.State.Opens

/-! # Laws of the kernel state: beginning occurrences and the closure's heads

That beginning an admitted request, reserving an occurrence and starting a reservation keep `WellFormed`, and what the
closure reads of a well-formed state when it takes the next signal or token off its queue: a begin is admitted, a
completion completes nothing a queued begin names, a compensation may end as it asks and a raise finds what it names.
Composed from `Kernel.Laws.State.Keeps`; it reads no body. `Kernel.Proofs.Step` assembles them into `Laws.Step.Phases`.
Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.State

variable {le : Issue → Issue → Bool}

variable {program : Program}

open Kernel

/-! ## Beginning occurrences -/

/-- The begin of a request whose reservations are beginnable and unclaimed, in a scope occurrence that stands, under a
role that is the element's for an Event and a body's only for an element with a Multi-Instance envelope. -/
theorem begin_wellFormed {state : State} (formed : WellFormed program state) (request : BeginRequest) (role : ActivationRole)
    (sourceType : String) (stands : request.scope ∈ scopeIds state)
    (admitted : ∀ id ∈ names request, Startable state request.scope id ∧ Unclaimed state id)
    (roled : ((program.element? request.element).bind (·.event?)).isSome = true → role = .element ∨ role = .job)
    (bodied : role = .multiInstanceBody →
      (((program.element? request.element).bind (·.envelope?)).bind (·.multiInstance)).isSome = true)
    (covered : BeginCovered state request) : WellFormed program (state.beginOccurrence request role sourceType).1 :=
  (beginOccurrence_begins (state := state) request (fun _ => formed.distinct.occurrencesKeyed) role sourceType).wellFormed formed stands admitted roled bodied
    covered
    (beginOccurrence_busy formed.busy formed.distinct.occurrencesKeyed request role sourceType)
    (beginOccurrence_busyCompact formed.busyCompact formed.distinct.occurrencesKeyed request role sourceType)
    (beginOccurrence_reach formed.reach request role sourceType)
    (beginOccurrence_refs formed.refs formed.distinct.apart request role sourceType)

/-- The occurrence a request whose reservations are beginnable begins in a scope occurrence that stands owns no scope
occurrence: a fresh one is issued there under a key never issued, and a reservation is unbegun, while a scope
occurrence's owner is begun (`Owned.scopeOwners`). -/
theorem begin_unowned {state : State} (formed : WellFormed program state) (request : BeginRequest)
    (role : ActivationRole) (sourceType : String) (stands : request.scope ∈ scopeIds state)
    (admitted : ∀ id ∈ names request, Startable state request.scope id ∧ Unclaimed state id) :
    ∀ scope ∈ (state.beginOccurrence request role sourceType).1.scopes,
      scope.occurrence ≠ some (state.beginOccurrence request role sourceType).2.id := by
  intro scope member owned
  have begins := beginOccurrence_begins (state := state) request (fun _ => formed.distinct.occurrencesKeyed) role sourceType
  rw [begins.scopes] at member
  obtain ⟨owner, present, named, begun⟩ := formed.owned.scopeOwners scope member _ owned
  have below := formed.issued.occurrences owner present
  rw [named] at below
  rcases begins.source with ⟨reserved, facts⟩ | ⟨_, rekeyed⟩ | issued
  · have unbegun := ((admitted reserved.id (by simp [names, facts.named])).1.2 owner present (named.trans facts.id)).1
    rw [begun] at unbegun
    cases unbegun
  · exact rekeyed.fresh formed.issuer stands below
  · exact issued.fresh formed.issuer stands below

/-- An admitted request's start Event reservation stays beginnable, unclaimed and placed after its begin in a scope
occurrence that stands, in the scope occurrence the begun occurrence runs in. -/
theorem Begins.entry {before after : State} {request : BeginRequest} {role : ActivationRole} {sourceType : String}
    {begun : Occurrence} (begins : Begins before after request role sourceType begun) (issuer : IssuerFresh before)
    (stands : request.scope ∈ scopeIds before) (nodup : (names request).Nodup)
    (admitted : ∀ id ∈ names request, Startable before request.scope id ∧ Unclaimed before id)
    (placed : InnerPlaced before request) (fits : ∀ id ∈ names request, NamedFits before request id) :
    ∀ id ∈ request.inner.toList, Beginnable after begun.scope id ∧ Unclaimed after id ∧
      ∀ occurrence ∈ after.occurrences, occurrence.id = id → occurrence.scope = begun.scope := by
  intro id inner
  have named : id ∈ names request := List.mem_append_right _ inner
  obtain ⟨⟨below, facts⟩, unclaimed⟩ := admitted id named
  have other : begun.id ≠ id := by
    rcases begins.source with ⟨reserved, reservation⟩ | ⟨_, rekeyed⟩ | issued
    · intro equal
      have apart := (List.nodup_append.mp nodup).2.2
      exact apart reserved.id (by simp [reservation.named]) id inner (reservation.id ▸ equal)
    · exact fun equal => rekeyed.fresh issuer stands (by rw [equal]; exact below)
    · exact fun equal => issued.fresh issuer stands (by rw [equal]; exact below)
  have issued : OccurrenceGrows before after := by
    rcases begins.source with ⟨_, reservation⟩ | ⟨_, rekeyed⟩ | issued
    · exact .of_same (congrArg (List.map ScopeOccurrence.id) begins.scopes) begins.scopeOrdinals
        reservation.occurrenceOrdinals (begins.table issuer)
    · exact rekeyed.occurrenceGrows issuer
    · exact issued.occurrenceGrows issuer
  refine ⟨⟨⟨issued _ below, fun occurrence member same => ?_⟩, fun occurrence member same staged => ?_⟩, ?_,
    fun occurrence member same => ?_⟩
  · rcases begins.mem_occurrences member with old | rfl
    · obtain ⟨unbegun, free, instance_, unjob⟩ := facts occurrence old same
      refine ⟨unbegun, by simpa [begins.items] using free, fun present => ?_, unjob⟩
      rw [begins.instances, begins.instances, begins.scope]
      exact instance_ (by simpa [scopeIds, begins.scopes, begins.scope] using present)
    · exact absurd same other
  · rcases begins.mem_occurrences member with old | rfl
    · have reserved := (fits id named occurrence old same staged).1
      have apart := (List.nodup_append.mp nodup).2.2
      exact apart id (by simp [reserved]) id inner rfl
    · exact absurd same other
  · exact ⟨by simpa [Queued, begins.signals, begins.tokens] using unclaimed.1,
      by simpa [begins.signals] using unclaimed.2.1,
      fun completes => unclaimed.2.2
        (SlotCompletes.shrink (before := before) begins.slots (fun _ member => begins.signals ▸ member) completes)⟩
  · rcases begins.mem_occurrences member with old | rfl
    · rw [begins.scope]
      exact placed id inner occurrence old same
    · exact absurd same other

/-- Such a begin leaves the request's start Event reservation beginnable and unclaimed where its occurrence runs. -/
theorem begin_entry {state : State} (formed : WellFormed program state) (request : BeginRequest) (role : ActivationRole)
    (sourceType : String) (stands : request.scope ∈ scopeIds state) (nodup : (names request).Nodup)
    (admitted : ∀ id ∈ names request, Startable state request.scope id ∧ Unclaimed state id)
    (placed : InnerPlaced state request) (fits : ∀ id ∈ names request, NamedFits state request id) :
    ∀ id ∈ request.inner.toList, Beginnable (state.beginOccurrence request role sourceType).1
        (state.beginOccurrence request role sourceType).2.scope id ∧
      Unclaimed (state.beginOccurrence request role sourceType).1 id ∧
      ∀ occurrence ∈ (state.beginOccurrence request role sourceType).1.occurrences, occurrence.id = id →
        occurrence.scope = (state.beginOccurrence request role sourceType).2.scope :=
  (beginOccurrence_begins (state := state) request (fun _ => formed.distinct.occurrencesKeyed) role sourceType).entry formed.issuer stands nodup admitted placed fits

/-- The Event Sub-Process start reservation a begin names is, after the begin, of a start under the begun occurrence's
element: it stood before (it stays unbegun, `begin_entry`), and the begin names no reservation of its own
(`InnerStarted`), so it begins a fresh occurrence of its element (`beginOccurrence_fresh`). -/
theorem begin_innerStarted {state : State} (formed : WellFormed program state) (request : BeginRequest)
    (role : ActivationRole) (sourceType : String) (stands : request.scope ∈ scopeIds state) (nodup : (names request).Nodup)
    (admitted : ∀ id ∈ names request, Startable state request.scope id ∧ Unclaimed state id)
    (placed : InnerPlaced state request) (fits : ∀ id ∈ names request, NamedFits state request id)
    (started : InnerStarted program state request) :
    ∀ id ∈ request.inner.toList, ∀ found ∈ (state.beginOccurrence request role sourceType).1.occurrences, found.id = id →
      StartsUnder program found.element (state.beginOccurrence request role sourceType).2.element := by
  intro id inside found member same
  have begins := beginOccurrence_begins (state := state) request (fun _ => formed.distinct.occurrencesKeyed) role sourceType
  have unbegun := ((begin_entry formed request role sourceType stands nodup admitted placed fits id inside).1.1.2
    found member same).1
  rcases begins.mem_occurrences member with old | rfl
  · obtain ⟨fresh, under⟩ := started id inside found old same
    rw [(beginOccurrence_fresh fresh).1]
    exact under
  · rw [begins.isBegun] at unbegun
    cases unbegun

/-- A queued begin taken off the signals keeps what its Event Sub-Process start reservation is of. -/
theorem innerStarted_signal {state : State} (formed : WellFormed program state) {request : BeginRequest} {unit : UnitKey}
    (found : state.queuedSignals[unit]? = some (.begin request)) :
    InnerStarted program { state with queuedSignals := state.queuedSignals.erase unit } request :=
  formed.innerStarted request (.inl (mem_allSignals_of found))

/-- A queued deferred begin taken off its queue keeps what its Event Sub-Process start reservation is of. -/
theorem innerStarted_token {state : State} (formed : WellFormed program state) {request : BeginRequest} {unit : UnitKey}
    (found : state.queuedTokens[unit]? = some (.begin request)) : InnerStarted program (state.takeToken unit) request := by
  have started := formed.innerStarted request (.inr (mem_allQueuedTokens_of found))
  rw [takeToken_eq]
  exact started

/-- A reservation in a scope occurrence that stands, which nothing queued names. -/
theorem reserve_wellFormed {state : State} (formed : WellFormed program state) (element : ElementId)
    (scope : ScopeOccurrenceId) (stands : scope ∈ scopeIds state) :
    WellFormed program (state.reserve element scope).1 ∧
      ∀ request, Queued (state.reserve element scope).1 request → (state.reserve element scope).2.id ∉ names request :=
  (reserve_reserves state element scope).wellFormed formed .flow stands
    ((reserve_reserves state element scope).busy formed.busy formed.distinct.occurrencesKeyed)
    ((reserve_reserves state element scope).busyCompact formed.busyCompact)
    ((reserve_reserves state element scope).reach formed.reach) (reserve_refs formed.refs element scope)
    (fun _ => .inl rfl) nofun

/-- Starting an occurrence that no queued begin names and no open item waits on. -/
theorem startReserved_wellFormed {state : State} (formed : WellFormed program state) {occurrence : Occurrence}
    (sourceType : String) (member : occurrence ∈ state.occurrences)
    (unnamed : ∀ request, Queued state request → occurrence.id ∉ names request)
    (waitless : ∀ item ∈ itemList state.openItems, item.id.occurrence ≠ occurrence.id) :
    WellFormed program (state.startReserved occurrence sourceType).1 := by
  cases begun : occurrence.begun
  · exact (startReserved_starts state sourceType begun).wellFormed formed member begun unnamed waitless
      (startReserved_busy formed.busy formed.distinct.occurrencesKeyed occurrence sourceType)
      (startReserved_busyCompact formed.busyCompact occurrence sourceType)
      (startReserved_reach formed.reach occurrence sourceType)
  · rw [startReserved_begun state sourceType begun]
    exact formed

/-- Closing the items that wait for an occurrence commutes with starting a reservation, which reads no item. -/
theorem StartsReserved.closeOwnItems {before after : State} {occurrence : Occurrence} {sourceType : String}
    (starts_ : StartsReserved before after occurrence sourceType) (id : OccurrenceId) :
    StartsReserved (before.closeOwnItems id) (after.closeOwnItems id) occurrence sourceType := by
  have instances : ∀ x, (after.closeOwnItems id).instanceOf x = (before.closeOwnItems id).instanceOf x := fun x => by
    rw [instanceOf_congr (by rw [closeOwnItems_def] : (after.closeOwnItems id).scopeMap = after.scopeMap)
        (by rw [closeOwnItems_def]),
      instanceOf_congr (by rw [closeOwnItems_def] : (before.closeOwnItems id).scopeMap = before.scopeMap)
        (by rw [closeOwnItems_def]), starts_.instances x]
  have keyed : key (after.closeOwnItems id) occurrence = key after occurrence :=
    key_congr (instanceOf_congr (by rw [closeOwnItems_def] : (after.closeOwnItems id).scopeMap = after.scopeMap)
      (by rw [closeOwnItems_def]) _)
  have started : (after.closeOwnItems id).draft.started = (before.closeOwnItems id).draft.started ++
      [{ occurrence := key (after.closeOwnItems id) occurrence
         parent := (before.closeOwnItems id).parentKey occurrence.scope, sourceType }] := by
    have parented : (before.closeOwnItems id).parentKey occurrence.scope = before.parentKey occurrence.scope :=
      parentKey_congr (by rw [closeOwnItems_def]) (by rw [closeOwnItems_def]) (by rw [closeOwnItems_def]) _
    rw [keyed, parented, closeOwnItems_def, closeOwnItems_def]; exact starts_.started
  rw [closeOwnItems_def, closeOwnItems_def] at instances started ⊢
  exact { starts_ with
    instances, started, itemMap := ⟨(by rw [starts_.itemMap.1]), starts_.itemMap.2⟩
    queues := ⟨starts_.queues.signals, starts_.queues.tokens, starts_.queues.queuedSignals, starts_.queues.queuedTokens⟩
    attachedIndex := by rw [starts_.itemMap.1, starts_.attachedIndex]
    elementsIndex := by rw [starts_.itemMap.1, starts_.elementsIndex]
    reachIndex := by rw [starts_.itemMap.1, starts_.reachIndex] }

/-- Starting an occurrence that no queued begin names, then closing the items that wait for it, as the completion
pipeline does: the closing leaves no item on what began, so the start begins nothing an item holds. -/
theorem startReserved_closeOwnItems_wellFormed {state : State} (formed : WellFormed program state)
    {occurrence : Occurrence} (sourceType : String) (member : occurrence ∈ state.occurrences)
    (unnamed : ∀ request, Queued state request → occurrence.id ∉ names request) :
    WellFormed program ((state.startReserved occurrence sourceType).1.closeOwnItems occurrence.id) := by
  have closed := closeOwnItems_wellFormed formed occurrence.id
  obtain ⟨_, occurrences, _, waitless⟩ := closeOwnItems_facts state occurrence.id formed.distinct.items
  cases begun : occurrence.begun
  · refine ((startReserved_starts state sourceType begun).closeOwnItems occurrence.id).wellFormed closed
      (occurrences ▸ member) begun (fun request queued => unnamed request ?_) waitless
      (closeOwnItems_busy (startReserved_busy formed.busy formed.distinct.occurrencesKeyed occurrence sourceType)
        (by rw [(startReserved_starts state sourceType begun).itemMap.1]; exact formed.distinct.items) _)
      (closeOwnItems_busyCompact (startReserved_busyCompact formed.busyCompact occurrence sourceType)
        (by rw [(startReserved_starts state sourceType begun).itemMap.1]; exact formed.distinct.items) _)
      (closeOwnItems_reach (startReserved_reach formed.reach occurrence sourceType)
        (by rw [(startReserved_starts state sourceType begun).itemMap.1]; exact formed.distinct.items) _)
    rw [closeOwnItems_def] at queued
    exact queued
  · rw [startReserved_begun state sourceType begun]
    exact closed

/-- A queued begin may begin once it leaves the queue: what it names is beginnable, and nothing left queued claims it. -/
theorem admitted_signal {state : State} (formed : WellFormed program state) {request : BeginRequest} {unit : UnitKey}
    (found : state.queuedSignals[unit]? = some (.begin request)) :
    (names request).Nodup ∧ (∀ id ∈ names request,
      Startable { state with queuedSignals := state.queuedSignals.erase unit } request.scope id ∧
        Unclaimed { state with queuedSignals := state.queuedSignals.erase unit } id) ∧
      InnerPlaced { state with queuedSignals := state.queuedSignals.erase unit } request ∧
      BeginCovered { state with queuedSignals := state.queuedSignals.erase unit } request ∧
      ∀ id ∈ names request, NamedFits { state with queuedSignals := state.queuedSignals.erase unit } request id := by
  have queued : Queued state request := .inl (mem_allSignals_of found)
  have taken : (allSignals state).Perm
      (.begin request :: allSignals { state with queuedSignals := state.queuedSignals.erase unit }) :=
    (values_erase_perm found).append_right _
  obtain ⟨nodup, beginnable⟩ := formed.claimed.named request queued
  refine ⟨nodup, fun id named => ⟨(beginnable id named).1.congr (.refl _) rfl (Laws.State.items_congr rfl) rfl (instanceOf_congr rfl rfl), ?_, ?_,
    fun completes => formed.settled.free queued named (SlotCompletes.shrink (before := state)
      (after := { state with queuedSignals := state.queuedSignals.erase unit }) rfl allSignals_unqueue completes)⟩,
    formed.claimed.innerPlaced request queued, formed.covered.begins request queued,
    fun id named => (beginnable id named).2⟩
  · intro other (claimed : Signal.begin other ∈ allSignals { state with queuedSignals := state.queuedSignals.erase unit } ∨
      Token.begin other ∈ allQueuedTokens state)
    rcases claimed with signal | token
    · exact apart_fewer (.of_perm taken.symm) formed.claimed.signalsApart request other
        (List.cons_sublist_cons.mpr (List.singleton_sublist.mpr signal)) id named
    · exact formed.claimed.queuesApart request other (mem_allSignals_of found) token id named
  · intro leave writes rule completed
    exact formed.claimed.uncompleted request id leave writes rule queued named (allSignals_unqueue _ completed)

/-- A queued deferred begin may begin once it leaves the queue. -/
theorem admitted_token {state : State} (formed : WellFormed program state) {request : BeginRequest} {unit : UnitKey}
    (found : state.queuedTokens[unit]? = some (.begin request)) :
    (names request).Nodup ∧ (∀ id ∈ names request,
      Startable (state.takeToken unit) request.scope id ∧
        Unclaimed (state.takeToken unit) id) ∧
      InnerPlaced (state.takeToken unit) request ∧ BeginCovered (state.takeToken unit) request ∧
      ∀ id ∈ names request, NamedFits (state.takeToken unit) request id := by
  have member : Token.begin request ∈ allQueuedTokens state := mem_allQueuedTokens_of found
  have queued : Queued state request := .inr member
  have taken : (allQueuedTokens state).Perm (.begin request :: allQueuedTokens (state.takeToken unit)) := by
    rw [takeToken_eq]; exact (values_erase_perm found).append_right _
  rw [takeToken_eq] at taken ⊢
  obtain ⟨nodup, beginnable⟩ := formed.claimed.named request queued
  refine ⟨nodup, fun id named => ⟨(beginnable id named).1.congr (.refl _) rfl (Laws.State.items_congr rfl) rfl (instanceOf_congr rfl rfl), ?_, ?_,
    fun completes => formed.settled.free queued named
      (SlotCompletes.shrink (before := state) (after := _) rfl
        (fun _ member => member) completes)⟩,
    formed.claimed.innerPlaced request queued, formed.covered.begins request queued,
    fun id named => (beginnable id named).2⟩
  · intro other (claimed : Signal.begin other ∈ allSignals state ∨
      Token.begin other ∈ allQueuedTokens _) inOther
    rcases claimed with signal | token
    · exact formed.claimed.queuesApart other request signal member id inOther named
    · exact apart_fewer (.of_perm taken.symm) formed.claimed.tokensApart request other
        (List.cons_sublist_cons.mpr (List.singleton_sublist.mpr token)) id named inOther
  · intro leave writes rule completed
    exact formed.claimed.uncompleted request id leave writes rule queued named completed

/-- A queued completion completes nothing a queued begin names. -/
theorem complete_unnamed {state : State} (formed : WellFormed program state) {id : OccurrenceId} {leave : Leave}
    {writes : Outputs} {rule : WriteRule}
    (completed : Signal.complete id leave writes rule ∈ allSignals state) :
    ∀ request, Queued state request → id ∉ names request :=
  fun request queued named => formed.claimed.uncompleted request id leave writes rule queued named completed

/-- A queued completion completes nothing a queued begin names, and no staged instance (R-01). -/
theorem complete_completable {state : State} (formed : WellFormed program state) {id : OccurrenceId} {leave : Leave}
    {writes : Outputs} {rule : WriteRule}
    (completed : Signal.complete id leave writes rule ∈ allSignals state) :
    (∀ request, Queued state request → id ∉ names request) ∧
      ∀ occurrence ∈ state.occurrences, occurrence.id = id → ¬ StagedInstance occurrence :=
  ⟨complete_unnamed formed completed, (formed.queue.completes id leave writes rule completed).2⟩

/-- A queued compensation may end as it asks once it leaves the queue. -/
theorem resumable_signal {state : State} (formed : WellFormed program state) {scope : ScopeOccurrenceId}
    {activity : Option ElementId} {trigger : OccurrenceName} {leave : Option OccurrenceId} {resume : Resume} {unit : UnitKey}
    (found : state.queuedSignals[unit]? = some (.compensate scope activity trigger leave (some resume))) :
    Resumable { state with queuedSignals := state.queuedSignals.erase unit } resume :=
  ⟨fun occurrence _ same => by
    subst same
    exact (formed.settled.queued scope activity trigger leave occurrence _ (mem_allSignals_of found)).transport
      (.refl _) (fun _ member _ => .inl member) fun _ queued =>
        queued.shrink (before := state) (after := { state with queuedSignals := state.queuedSignals.erase unit })
          allSignals_unqueue (fun _ member => member),
    (formed.queue.compensates scope activity trigger leave _ (mem_allSignals_of found)).1⟩

/-- A queued raise finds what its origin names and a settled host once it leaves the queue. -/
theorem raisable_signal {state : State} (formed : WellFormed program state) {raised : Raised} {origin : Origin}
    {unit : UnitKey} (found : state.queuedSignals[unit]? = some (.raise raised origin)) :
    Raisable program { state with queuedSignals := state.queuedSignals.erase unit } origin ∧
      ∀ host, origin.host = some host → Settled { state with queuedSignals := state.queuedSignals.erase unit } host := by
  have member : Signal.raise raised origin ∈ allSignals state := mem_allSignals_of found
  have queued : ∀ request, Queued { state with queuedSignals := state.queuedSignals.erase unit } request →
      Queued state request := fun _ queued =>
    queued.shrink (before := state) (after := { state with queuedSignals := state.queuedSignals.erase unit })
      allSignals_unqueue (fun _ member => member)
  refine ⟨fun event => ?_, fun host named => (formed.settled.raised raised origin host member named).transport
    (.refl _) (fun _ present _ => .inl present) queued⟩
  exact formed.raises raised origin member event

/-- An occurrence's scope occurrence stands. -/
theorem housed_wellFormed {s : State} (formed : WellFormed program s) {occurrence : Occurrence}
    (member : occurrence ∈ s.occurrences) : ∃ entry ∈ s.scopes, entry.id = occurrence.scope :=
  List.mem_map.mp (formed.owned.occurrenceScopes occurrence member)

/-- Clearing a present scope occurrence keeps a state well-formed under `Cleared.wellFormed`'s conditions on what it
keeps and what it leaves hanging. -/
theorem clearInside_wellFormed {s : State} (formed : WellFormed program s) {scope : ScopeOccurrenceId} {keep : List OccurrenceId}
    (present : scope ∈ scopeIds s)
    (kept : ∀ occurrence ∈ s.occurrences, occurrence.id ∈ keep → ¬ StrictlyWithin s occurrence.scope scope)
    (attached : ∀ item ∈ itemList s.openItems, (¬ Within s item.scope scope ∨ item.id.occurrence ∈ keep) → ∀ host,
      item.attachedTo = some host → ∀ occurrence ∈ s.occurrences, occurrence.id = host →
        ¬ Within s occurrence.scope scope ∨ host ∈ keep) :
    WellFormed program (s.clearInside le scope keep) :=
  (clearInside_cleared formed present keep).wellFormed formed present kept attached (clearInside_busy formed.busy formed.tokensIn formed.rangeKeyed scope keep)
    (clearInside_busyCompact formed.busyCompact formed.rangeKeyed scope keep)
    (clearInside_indexes formed.indexes scope keep) (clearInside_indexed formed.holders scope keep) (clearInside_registry formed.registryCompact scope keep) (clearInside_retainedIn formed.retainedIn scope keep) (clearInside_tokensIn formed.tokensIn scope keep)
    (clearInside_owners formed.rangeKeyed formed.owners scope keep)
    (clearInside_attached formed.rangeKeyed formed.attached scope keep)
    (clearInside_elements formed.rangeKeyed formed.elements scope keep) (clearInside_resumes formed.resumes scope keep)
    (clearInside_reach formed.reach formed.tokensIn formed.rangeKeyed scope keep)
    (clearInside_called formed.called formed.rangeKeyed scope keep)
    (clearInside_refs formed.refs formed.distinct.apart le scope keep) (clearInside_triggers formed.triggers scope keep)

/-- Clearing everything inside a present scope occurrence keeps a state well-formed: what hangs on an occurrence lies in
its scope occurrence, so nothing left outside hangs on one removed. -/
theorem clearAll_wellFormed {s : State} (formed : WellFormed program s) {scope : ScopeOccurrenceId}
    (present : scope ∈ scopeIds s) : WellFormed program (s.clearInside le scope) :=
  clearInside_wellFormed formed present (fun _ _ none => by simp at none) fun item member outside host hangs found
      standing named => by
    obtain ⟨hostOccurrence, hostIn, hostId, placed⟩ := formed.owned.attachments item member host hangs
    rw [nodup_map_eq formed.distinct.occurrences standing hostIn (named.trans hostId.symm), placed.2]
    exact .inl (outside.resolve_right (by simp))

/-- `Step.endInstance`: the instance root cleared, with a failure exactly when the instance fails. Every scope
occurrence lies within the root, so nothing is kept and nothing is left hanging. -/
theorem endInstance_wellFormed {s : State} (formed : WellFormed program s) {status : InstanceStatus}
    {failure : Option InstanceFailure} (recorded : failure.isSome = true ↔ status = .failed) :
    WellFormed program { s.clearInside le State.root with status, failure } := by
  obtain ⟨rootPresent, _, reach⟩ := formed.rooted
  refine (clearInside_wellFormed formed rootPresent (fun _ _ none => by simp at none) ?_).withStatus (fun _ => by apply instanceOf_congr <;> rfl) recorded
    ((clearInside_busy formed.busy formed.tokensIn formed.rangeKeyed State.root []).frame rfl (busyScopes_congr rfl rfl rfl rfl rfl))
    ((clearInside_reach formed.reach formed.tokensIn formed.rangeKeyed State.root []).kept rfl rfl rfl rfl rfl rfl)
  intro item member left
  obtain ⟨entry, inside, named⟩ := List.mem_map.mp (formed.owned.itemScopes item member)
  rcases left with outside | none
  · exact absurd (named ▸ reach entry inside) outside
  · simp at none

end Kernel.Laws.State
