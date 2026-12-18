module

public import Kernel.Proofs.Concurrency.EqualKind
public import Kernel.Proofs.Concurrency.Paired
import all Kernel.State
import all Kernel.Step.Order
import all Kernel.Proofs.Concurrency.EqualWrite

/-! # Spike: what a unit's birth owes the ghost

The ghost carries its invariant over a unit by the unit's birth (`Ghost.Birth.Valid`), which no unit owed until now. What a unit must say
for it is which items stand live after it. -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal

open Kernel Kernel.Step Kernel.Laws.State Kernel.Laws.Step Kernel.Proofs.Concurrency.Ghost Kernel.Proofs.Concurrency.Paired
open Kernel.Laws.Hooks (Declared)

/-- What keeps a scope occurrence busy keeps it busy where all of it stands. -/
theorem busy_stays {s t : State} (scopes : t.scopeMap = s.scopeMap) (slots : t.slots.keptAlive = s.slots.keptAlive) (batch : s.batchTokens = [])
    (items : ∀ (key : ItemKey) item, s.openItems[key]? = some item → t.openItems[key]? = some item ∨ item.scope ∈ t.busyScopes)
    (records : ∀ (id : OccurrenceId) occurrence, s.occurrenceMap[id]? = some occurrence → t.occurrenceMap[id]? = some occurrence ∨ occurrence.scope ∈ t.busyScopes)
    (tokens : ∀ (key : UnitKey) token, s.queuedTokens[key]? = some token → t.queuedTokens[key]? = some token ∨ token.busyScope ∈ t.busyScopes) :
    ∀ x ∈ s.busyScopes, x ∈ t.busyScopes := by
  intro x busy
  unfold State.busyScopes at busy
  simp only [List.mem_append] at busy
  rcases busy with (((token | item) | record) | scope) | slot
  · obtain ⟨token, member, rfl⟩ := List.mem_map.mp token
    simp only [State.allTokens, batch, List.append_nil] at member
    obtain ⟨⟨key, _⟩, listed, rfl⟩ := List.mem_map.mp member
    have queued := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp listed
    rcases tokens key _ queued with stays | busy
    · unfold State.busyScopes
      simp only [List.mem_append]
      refine .inl (.inl (.inl (.inl (List.mem_map.mpr ⟨_, ?_, rfl⟩))))
      simp only [State.allTokens, List.mem_append]
      exact .inl (List.mem_map.mpr ⟨_, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr stays, rfl⟩)
    · exact busy
  · obtain ⟨item, member, rfl⟩ := List.mem_map.mp item
    obtain ⟨member, active⟩ := List.mem_filter.mp member
    obtain ⟨key, held⟩ := mem_itemList.mp member
    rcases items key _ held with stays | busy
    case inr => exact busy
    unfold State.busyScopes
    simp only [List.mem_append]
    exact .inl (.inl (.inl (.inr (List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨mem_itemList.mpr ⟨key, stays⟩, active⟩, rfl⟩))))
  · obtain ⟨occurrence, member, rfl⟩ := List.mem_map.mp record
    obtain ⟨member, begun⟩ := List.mem_filter.mp member
    obtain ⟨id, held⟩ := mem_occurrenceList.mp (occurrences_eq s ▸ member)
    rcases records id _ held with stays | busy
    case inr => exact busy
    unfold State.busyScopes
    simp only [List.mem_append]
    exact .inl (.inl (.inr (List.mem_map.mpr ⟨occurrence, List.mem_filter.mpr ⟨occurrences_eq t ▸ mem_occurrenceList.mpr ⟨id, stays⟩, begun⟩, rfl⟩)))
  · unfold State.busyScopes
    simp only [List.mem_append]
    rw [show t.scopes = s.scopes by rw [scopes_eq, scopes_eq, scopes]]
    exact .inl (.inr scope)
  · unfold State.busyScopes
    simp only [List.mem_append]
    rw [slots]
    exact .inr slot

/-- A micro-step that wrote nothing and queued nothing ends with the queues it had. -/
theorem writeEnded_queues {ctx : Ctx} {unit : UnitKey} {cause : Cause} {element : Option ElementId} {owner : ScopeOccurrenceId} {b : State}
    (tokens : b.batchTokens = []) (unwritten : b.writes = []) :
    let t := writeEnded ctx unit cause element owner b
    t.queuedTokens = b.queuedTokens ∧ t.queuedSignals = b.queuedSignals ∧ t.scopeMap = b.scopeMap ∧ t.occurrenceMap = b.occurrenceMap ∧
      t.openItems = b.openItems ∧ t.slots = b.slots := by
  have none_ : releases ctx ([] : List WriteEvent) b = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro o member
    simp [releases, releasable] at member
  simp [writeEnded, queueBatch_grouped_eq, journalDraft_eq, tokens, unwritten, none_]

/-- A birth that bears nothing. -/
def barren (program : Program) : Birth program Item where
  born _ := False
  keep _ lineage := lineage.length
  ext _ := []
  rerooted _ := False
  roots _ _ := False

/-- **A unit that leaves live only what was live owes the ghost nothing** but that the covers stand. -/
theorem barren_valid {program : Program} {live live' : Item → Prop} {cover cover' : Laws.Flow.Account → Item → Prop} {g : Lineage program} {parent : Item}
    (consumed : live parent ∧ ¬ live' parent) (lives : ∀ y, live' y → live y) (covers : ∀ y A, live y → live' y → cover A y → cover' A y) :
    (barren program).Valid live live' cover cover' g parent where
  consumed := consumed
  survives y active _ := ⟨lives y active, fun A => covers y A (lives y active) active⟩
  descends _ _ _ _ born := born.elim
  kept := Birth.provenance_whole _ fun _ _ _ => Nat.le_refl _
  siblings _ _ _ _ _ _ _ born := born.elim
  rerootRooted _ _ rooted := rooted.elim
  rerootParted _ _ _ _ rooted := rooted.elim

/-- What a catch's unit leaves live was live: its token is gone, and its scope occurrence, busy with the token, is busy with the Event. -/
theorem catch_lives {hooks : Hooks} (binds : Binds hooks) {ctx : Ctx} (unmarked : Unmarked ctx.program) (unoffered : Unoffered hooks ctx) {v : UnitKey} {g : FlowId}
    {e : ElementId} {τ : ScopeOccurrenceId} {header : Header} {payload : EventPayload} {subscription : Subscription}
    (plain : PlainCatch ctx g e header payload subscription) {type_ : String} (typed : ctx.program.sourceType? e = some type_) {s t : State}
    (at_ : Settled ctx.program s) (formed' : WellFormed ctx.program t) (queued : s.queuedTokens[v]? = some (.flow g τ))
    (ran : tokenUnit hooks ctx v (.flow g τ) s = .ok t) (grows : ∀ u, s.transitions.contains u = true → t.transitions.contains u = true) :
    ¬ Active t (.token v) ∧ ∀ y, Active t y → Active s y := by
  obtain ⟨fresh, unseeded⟩ := ran_fresh ran
  have ran' : catchRun ctx v g e τ type_ subscription s = .ok (t, ()) := tokenUnit_catch binds at_.toResting unmarked unoffered unseeded fresh plain typed
    (stands_of at_.formed (queued_stands at_.formed queued)) ▸ lift_ok.mpr ran
  have issuing : s.issuing = .ofRoot .seed := congrArg Prod.fst at_.running
  have untabled := untabled_of at_.formed issuing fresh unseeded
  have absent := absent_record at_.formed untabled (id := (begunTask v g e τ).id) ⟨0, rfl⟩
  obtain ⟨a, _, opened, ran⟩ := andThen_split ran'
  obtain ⟨a', kind, read, ran⟩ := andThen_split ran
  obtain ⟨c, _, opens, ran⟩ := andThen_split ran
  obtain ⟨b, _, ended, last⟩ := andThen_split ran
  obtain rfl := congrArg Prod.fst (Except.ok.inj opened)
  obtain ⟨rfl, -⟩ := read_split read
  obtain ⟨scopes, _, _, _, items, _, _, _, writes, _, _, slots, _⟩ := openedTask_kept (u := v) (f := g) (d := e) (σ := τ) (type_ := type_) s
  obtain ⟨records, tokens, batch, _, signals⟩ := openedTask_maps (u := v) (f := g) (d := e) (σ := τ) (type_ := type_) s
  have batched : s.batchTokens = [] := congrArg (·.2.2.1) at_.running
  have unwritten : s.writes = [] := congrArg (·.2.2.2.2.2.1) at_.running
  have opens := ok_state opens
  have ended := ok_state ended
  have last := ok_state last
  dsimp only at opens ended last
  have queues := writeEnded_queues (ctx := ctx) (unit := v) (cause := .arrive g) (element := some e) (owner := τ) (b := c)
    (by rw [opens]; simp [openItem_eq, putItem_eq, batch, batched]) (by rw [opens]; simp [openItem_eq, putItem_eq, writes, unwritten])
  rw [← ended] at queues
  obtain ⟨tokens', signals', scopes', records', items', slots'⟩ := queues
  subst last
  have opened_ : c.queuedTokens = (openedTask v g e τ type_ s).1.queuedTokens ∧ c.queuedSignals = (openedTask v g e τ type_ s).1.queuedSignals ∧
      c.scopeMap = (openedTask v g e τ type_ s).1.scopeMap ∧ c.occurrenceMap = (openedTask v g e τ type_ s).1.occurrenceMap ∧ c.slots = (openedTask v g e τ type_ s).1.slots := by
    rw [opens]; simp [openItem_eq, putItem_eq]
  have waits : ∀ (key : ItemKey) item, s.openItems[key]? = some item → c.openItems[key]? = some item := fun key item held => by
    rw [opens]
    simp only [openItem_eq, putItem_eq, Std.ExtTreeMap.getElem?_insert, items]
    split
    · next same =>
      have named := Std.LawfulEqCmp.compare_eq_iff_eq.mp same
      have keyed := at_.formed.distinct.items _ _ held
      exact absurd ((congrArg ItemKey.occurrence keyed).trans (congrArg ItemKey.occurrence named).symm) (unwaited at_.formed absent _ (mem_itemList.mpr ⟨_, held⟩)).1
    · exact held
  have tokens_ : b.queuedTokens = s.queuedTokens.erase v := tokens'.trans (opened_.1.trans tokens)
  have signals_ : b.queuedSignals = s.queuedSignals := signals'.trans (opened_.2.1.trans signals)
  have records_ : b.occurrenceMap = s.occurrenceMap.insert ⟨τ, e, .fresh v 0⟩ (begunTask v g e τ) := records'.trans (opened_.2.2.2.1.trans records)
  have scopes_ : b.scopeMap = s.scopeMap := scopes'.trans (opened_.2.2.1.trans scopes)
  have slots_ : b.slots = s.slots := slots'.trans (opened_.2.2.2.2.trans slots)
  refine ⟨fun ⟨token, held⟩ => ?_, fun y active => ?_⟩
  · simp [tokens_] at held
  · cases y with
    | parked => exact active
    | signal key => exact active.imp fun _ held => signals_ ▸ held
    | token key =>
      obtain ⟨token, held⟩ := active
      have held : b.queuedTokens[key]? = some token := held
      rw [tokens_, Std.ExtTreeMap.getElem?_erase] at held
      split at held
      · cases held
      · exact ⟨token, held⟩
    | idle scope =>
      obtain ⟨⟨checked, listed, named⟩, unrun⟩ := active
      refine ⟨⟨checked, ?_, named⟩, fun u key => ?_⟩
      rotate_left
      · cases h : s.transitions.contains u with
        | false => rfl
        | true => exact absurd (grows u h) (by rw [unrun u key]; decide)
      unfold idleChecks at listed ⊢
      obtain ⟨member, idle⟩ := List.mem_filter.mp listed
      refine List.mem_filter.mpr ⟨by rw [scopes_eq] at member ⊢; exact scopes_ ▸ member, ?_⟩
      simp only [Bool.and_eq_true] at idle ⊢
      refine ⟨⟨idle.1.1, ?_⟩, idle.2⟩
      have still := idle.1.2
      rw [idle_busyScopes formed'.busy] at still
      rw [idle_busyScopes at_.formed.busy]
      simp only [Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem] at still ⊢
      refine fun busy => still (busy_stays (s := s) scopes_ (by rw [show _ = s.slots from slots_]) batched (fun key item held => ?_) (fun id occurrence held => ?_)
        (fun key token held => ?_) _ busy)
      · exact .inl (items' ▸ waits key item held)
      · refine .inl ?_
        show b.occurrenceMap[id]? = some occurrence
        rw [records_, Std.ExtTreeMap.getElem?_insert]
        split
        · next same => rw [← Std.LawfulEqCmp.compare_eq_iff_eq.mp same, absent] at held; cases held
        · exact held
      · by_cases same : key = v
        · subst same
          rw [queued] at held
          cases held
          refine .inr ?_
          rw [busyScope_flow]
          unfold State.busyScopes
          simp only [List.mem_append]
          refine .inl (.inl (.inr (List.mem_map.mpr ⟨begunTask key g e τ, List.mem_filter.mpr ⟨?_, rfl⟩, rfl⟩)))
          rw [occurrences_eq]
          exact mem_occurrenceList.mpr ⟨⟨τ, e, .fresh key 0⟩, by show b.occurrenceMap[_]? = _; rw [records_]; simp⟩
        · refine .inl ?_
          show b.queuedTokens[key]? = some token
          rw [tokens_, Std.ExtTreeMap.getElem?_erase]
          simp [Ne.symm same, held]

/-! ## A unit that queues one item -/

/-- A birth that bears one item, at its parent's place. -/
def heir (program : Program) (child : Item) : Birth program Item where
  born y := y = child
  keep _ lineage := lineage.length
  ext _ := []
  rerooted _ := False
  roots _ _ := False

/-- **A unit that queues one item owes the ghost that item's place**: where its own lies, the item lies. -/
theorem heir_valid {program : Program} {live live' : Item → Prop} {cover cover' : Laws.Flow.Account → Item → Prop} {g : Lineage program} {parent child : Item}
    (consumed : live parent ∧ ¬ live' parent) (lives : ∀ y, live' y → live y ∨ y = child) (covers : ∀ y A, live y → live' y → cover A y → cover' A y)
    (lies : ∀ A, cover A parent → cover' A child) : (heir program child).Valid live live' cover cover' g parent where
  consumed := consumed
  survives y active survives := by
    have was := (lives y active).resolve_right survives.2
    exact ⟨was, fun A => covers y A was active⟩
  descends y lu _ _ born _ a _ b covered := by cases born; exact lies _ covered
  kept := Birth.provenance_whole _ fun _ _ _ => Nat.le_refl _
  siblings _ _ _ _ _ _ _ one other apart := absurd (one.trans other.symm) apart
  rerootRooted _ _ rooted := rooted.elim
  rerootParted _ _ _ _ rooted := rooted.elim

/-- What the unit of a firing leaves live: what was, but itself, and the token on the catch's way out. -/
theorem fire_lives {ctx : Ctx} (unmarked : Unmarked ctx.program) (unoffered : Unoffered Registry.hooks ctx) {w batch : UnitKey} (absorbs : Absorbs ctx w)
    {item : OpenItem} {occurrence : Occurrence} {firing : SignalFiring} {header : Header} {payload : EventPayload} {subscription : Subscription}
    {out : FlowId} (plain : PlainFire ctx item occurrence firing header payload subscription out) {type_ : String}
    (typed : ctx.program.sourceType? item.element = some type_) {s t : State} (at_ : Settled ctx.program s) (waiting : Waiting item occurrence s)
    (queued : s.queuedSignals[w]? = some (.fire item.id (.signal firing)))
    (ran : unitRun Registry.hooks ctx (.signal w (.fire item.id (.signal firing)) batch) s = .ok t)
    (grows : ∀ u, s.transitions.contains u = true → t.transitions.contains u = true) :
    ¬ Active t (.signal w) ∧ t.queuedTokens[w.tokenUnit 0]? = some (.flow out occurrence.scope) ∧ ∀ y, Active t y → Active s y ∨ y = .token (w.tokenUnit 0) := by
  obtain ⟨⟨formed', _⟩, fresh, unseeded⟩ := signalRun_formed at_.formed at_.between queued ran
  have ran' : fireRun w item occurrence out s = .ok (t, ()) := unitRun_fire at_.toResting unmarked unoffered unseeded fresh absorbs plain typed waiting batch ▸ lift_ok.mpr ran
  obtain ⟨a, _, leaves, ran⟩ := andThen_split ran'
  obtain ⟨b, _, ended, last⟩ := andThen_split ran
  have leaves := ok_state leaves
  have ended := ok_state ended
  have last := ok_state last
  dsimp only at leaves ended last
  have batched : s.batchTokens = [] := congrArg (·.2.2.1) at_.running
  have signalled : s.batchSignals = [] := congrArg (·.2.2.2.1) at_.running
  obtain ⟨scope, _⟩ := waiting.lies at_.formed
  rw [resumed_shape at_.formed waiting plain.site] at leaves
  have tokens_ : b.queuedTokens = s.queuedTokens.insert (w.tokenUnit 0) (.flow out occurrence.scope) := by
    rw [ended, leaves]; simp [batchEnded, queueBatch_grouped_eq, journalDraft_eq, batched]
  have signals_ : b.queuedSignals = s.queuedSignals.erase w := by rw [ended, leaves]; simp [batchEnded, queueBatch_grouped_eq, journalDraft_eq, signalled]
  have records_ : b.occurrenceMap = s.occurrenceMap.erase item.id.occurrence := by rw [ended, leaves]; simp [batchEnded, queueBatch_grouped_eq, journalDraft_eq]
  have items_ : b.openItems = s.openItems.erase item.id := by rw [ended, leaves]; simp [batchEnded, queueBatch_grouped_eq, journalDraft_eq]
  have scopes_ : b.scopeMap = s.scopeMap := by rw [ended, leaves]; simp [batchEnded, queueBatch_grouped_eq, journalDraft_eq]
  have slots_ : b.slots = s.slots := by rw [ended, leaves]; simp [batchEnded, queueBatch_grouped_eq, journalDraft_eq]
  subst last
  have token : b.queuedTokens[w.tokenUnit 0]? = some (.flow out occurrence.scope) := by rw [tokens_]; simp
  refine ⟨fun ⟨signal, held⟩ => ?_, token, fun y active => ?_⟩
  · simp [signals_] at held
  · cases y with
    | parked => exact active.elim
    | signal key =>
      obtain ⟨signal, held⟩ := active
      have held : b.queuedSignals[key]? = some signal := held
      rw [signals_, Std.ExtTreeMap.getElem?_erase] at held
      split at held
      · cases held
      · exact .inl ⟨signal, held⟩
    | token key =>
      obtain ⟨token, held⟩ := active
      have held : b.queuedTokens[key]? = some token := held
      rw [tokens_, Std.ExtTreeMap.getElem?_insert] at held
      split at held
      · next same => exact .inr (by rw [Std.LawfulEqCmp.compare_eq_iff_eq.mp same])
      · exact .inl ⟨token, held⟩
    | idle other =>
      refine .inl ?_
      obtain ⟨⟨checked, listed, named⟩, unrun⟩ := active
      refine ⟨⟨checked, ?_, named⟩, fun u key => ?_⟩
      rotate_left
      · cases h : s.transitions.contains u with
        | false => rfl
        | true => exact absurd (grows u h) (by rw [unrun u key]; decide)
      unfold idleChecks at listed ⊢
      obtain ⟨member, idle⟩ := List.mem_filter.mp listed
      refine List.mem_filter.mpr ⟨by rw [scopes_eq] at member ⊢; exact scopes_ ▸ member, ?_⟩
      simp only [Bool.and_eq_true] at idle ⊢
      refine ⟨⟨idle.1.1, ?_⟩, idle.2⟩
      have still := idle.1.2
      rw [idle_busyScopes formed'.busy] at still
      rw [idle_busyScopes at_.formed.busy]
      simp only [Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem] at still ⊢
      have out_ : occurrence.scope ∈ ({ b with reporting := [] } : State).busyScopes := by
        unfold State.busyScopes
        simp only [List.mem_append]
        refine .inl (.inl (.inl (.inl (List.mem_map.mpr ⟨.flow out occurrence.scope, ?_, busyScope_flow _ _⟩))))
        simp only [State.allTokens, List.mem_append]
        exact .inl (List.mem_map.mpr ⟨_, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr token, rfl⟩)
      refine fun busy => still (busy_stays (s := s) scopes_ (by rw [show _ = s.slots from slots_]) batched (fun key other held => ?_) (fun id other held => ?_)
        (fun key token held => ?_) _ busy)
      · by_cases same : item.id = key
        · subst same
          obtain rfl := Option.some.inj (waiting.stands.symm.trans held)
          obtain ⟨owner, inside, same, _, here⟩ := at_.formed.owned.itemOccurrences _ (mem_itemList.mpr ⟨_, held⟩)
          have keyed := at_.formed.owned.occurrenceKeys _ inside
          rw [same] at keyed
          exact .inr (here ▸ keyed ▸ scope ▸ out_)
        · refine .inl ?_
          show b.openItems[key]? = some other
          rw [items_, Std.ExtTreeMap.getElem?_erase]
          simp [same, held]
      · by_cases same : item.id.occurrence = id
        · subst same
          obtain rfl := Option.some.inj (waiting.record.symm.trans held)
          exact .inr out_
        · refine .inl ?_
          show b.occurrenceMap[id]? = some other
          rw [records_, Std.ExtTreeMap.getElem?_erase]
          simp [same, held]
      · refine .inl ?_
        show b.queuedTokens[key]? = some token
        rw [tokens_, Std.ExtTreeMap.getElem?_insert]
        split
        · next same =>
          rw [← Std.LawfulEqCmp.compare_eq_iff_eq.mp same] at held
          rcases at_.formed.queues.1 w 0 (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [held]; rfl)) with ran | seed
          · rw [fresh] at ran; cases ran
          · exact absurd seed unseeded
        · exact held

/-- **Where a completed catch lies, the token it leaves on lies**: one step of the law's walk. -/
theorem fire_descends {ctx : Ctx} {item : OpenItem} {occurrence : Occurrence} {firing : SignalFiring} {header : Header} {payload : EventPayload}
    {subscription : Subscription} {out : FlowId} (plain : PlainFire ctx item occurrence firing header payload subscription out) {target : Element}
    (targets : Laws.Flow.Targets ctx.program out target) {unit : Laws.Flow.WorkUnit} {chain : List ElementId}
    (walked : Laws.Flow.Walked ctx.program unit (.completes (.event header payload)) chain) : ∃ chain, Laws.Flow.Walked ctx.program unit (.enters target) chain := by
  have onward : Laws.Flow.Continuing ctx.program (.event header payload) target :=
    ⟨out, .inl (by rw [show (Element.event header payload).outgoing = payload.outgoing from Laws.IL.outgoing_event header payload, plain.outgoing]; exact List.mem_singleton.mpr rfl), targets⟩
  cases chain with
  | nil => exact ⟨_, .completes walked (.inl (.blind (.next onward)))⟩
  | cons => exact ⟨_, .completes walked (.inl (.next onward))⟩

end Kernel.Proofs.Concurrency.Equal
