module

public import Solo
public import Instances
public import Kernel.Proofs.Former.LevelFrame

/-! # Spike (K5b, checkpoint 1, point 4): a loop's begin carries its own nesting

The level lane needs, of a loop's begins and stagings, that each is of an instance of its own loop, in a scope occurrence nothing owns. The
feature's code has that fact and its law record does not pass it on. Here the begin of the body carries the lane from the state it leaves. -/

@[expose] public section

namespace K5bLooped

open Kernel Kernel.Step Kernel.Proofs.Former
open Kernel.Laws.State hiding ordered HangsOn Placed
open Kernel.Feature.MultiInstance
open K5bInstances (Sited growAll firstRun countRead looping starting)
open K5bOpens (Opening)
open K5bQueues (queue)
open K5bAccuracy (Wired)

local instance : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {program : Program} {s t u : State} {v : UnitKey} {e : ElementId} {base : ScopeOccurrenceId} {first : Nat}

/-- An instance's scope occurrence: of the loop's element, below the body's, owned by nothing, under an issue made since. -/
structure Room (e : ElementId) (base : ScopeOccurrenceId) (v : UnitKey) (first : Nat) (y : ScopeOccurrence) : Prop where
  element : y.element = some e
  bare : y.occurrence = none
  uncalled : y.calledInstance = none
  place : ∃ index, first ≤ index ∧ y.id = base.child e (.fresh v index)

/-- Work that begins an instance: it continues into the loop, in an instance's scope occurrence. -/
structure Works (e : ElementId) (base : ScopeOccurrenceId) (v : UnitKey) (first : Nat) (element : ElementId) (continuation : Continuation) (scope : ScopeOccurrenceId) : Prop where
  element : element = e
  into : continuation.body?.isSome = true
  place : ∃ index, first ≤ index ∧ scope = base.child e (.fresh v index)

/-- What the behaviour of a loop's body queues: its instances' begins. -/
def Asks (e : ElementId) (base : ScopeOccurrenceId) (v : UnitKey) (first : Nat) (signal : Signal) : Prop :=
  ∃ request, signal = .begin request ∧ request.reserved = none ∧ Works e base v first request.element request.continuation request.scope

/-- What it adds, all told. -/
structure Filled (e : ElementId) (base : ScopeOccurrenceId) (v : UnitKey) (first : Nat) (s t : State) : Prop where
  scopes : ∀ y ∈ t.scopes, y ∈ s.scopes ∨ Room e base v first y
  records : ∀ o ∈ t.occurrences, o ∈ s.occurrences ∨ o.role ≠ .multiInstanceBody ∧ Works e base v first o.element o.continuation o.scope
  stay : ∀ o ∈ s.occurrences, o ∈ t.occurrences
  runs : ∀ run ∈ t.slots.multiInstances, run ∈ s.slots.multiInstances ∨ run.element = e ∧ run.scope = base
  tokens : ∀ token ∈ allQueuedTokens t, token ∈ allQueuedTokens s
  signals : ∀ signal ∈ allSignals t, signal ∈ allSignals s ∨ Asks e base v first signal
  batch : ∀ signal ∈ t.batchSignals, signal ∈ s.batchSignals ∨ Asks e base v first signal
  writes : t.writes = s.writes

theorem Room.later {y : ScopeOccurrence} {earlier : Nat} (room : Room e base v first y) (le : earlier ≤ first) : Room e base v earlier y :=
  ⟨room.element, room.bare, room.uncalled, room.place.imp fun _ at_ => ⟨Nat.le_trans le at_.1, at_.2⟩⟩

theorem Works.later {element : ElementId} {continuation : Continuation} {scope : ScopeOccurrenceId} {earlier : Nat}
    (works : Works e base v first element continuation scope) (le : earlier ≤ first) : Works e base v earlier element continuation scope :=
  ⟨works.element, works.into, works.place.imp fun _ at_ => ⟨Nat.le_trans le at_.1, at_.2⟩⟩

theorem Asks.later {signal : Signal} {earlier : Nat} (asks : Asks e base v first signal) (le : earlier ≤ first) : Asks e base v earlier signal :=
  let ⟨request, same, bare, works⟩ := asks; ⟨request, same, bare, works.later le⟩

theorem Filled.trans {later : Nat} (one : Filled e base v first s t) (two : Filled e base v later t u) (le : first ≤ later) : Filled e base v first s u where
  scopes y inside := (two.scopes y inside).elim (one.scopes y) fun room => .inr (room.later le)
  records o inside := (two.records o inside).elim (one.records o) fun ⟨role, works⟩ => .inr ⟨role, works.later le⟩
  stay o inside := two.stay o (one.stay o inside)
  runs run inside := (two.runs run inside).elim (one.runs run) .inr
  tokens token inside := one.tokens token (two.tokens token inside)
  signals signal inside := (two.signals signal inside).elim (one.signals signal) fun asks => .inr (asks.later le)
  batch signal inside := (two.batch signal inside).elim (one.batch signal) fun asks => .inr (asks.later le)
  writes := two.writes.trans one.writes

/-- What moves none of it. -/
theorem Filled.still (scopes : t.scopeMap = s.scopeMap) (records : t.occurrenceMap = s.occurrenceMap) (runs : t.slots.multiInstanceMap = s.slots.multiInstanceMap)
    (tokens : ∀ token ∈ allQueuedTokens t, token ∈ allQueuedTokens s) (signals : ∀ signal ∈ allSignals t, signal ∈ allSignals s)
    (batch : t.batchSignals = s.batchSignals) (writes : t.writes = s.writes) : Filled e base v first s t where
  scopes y inside := .inl (scopes_congr scopes ▸ inside)
  records o inside := .inl (occurrences_congr records ▸ inside)
  stay o inside := occurrences_congr records ▸ inside
  runs run inside := .inl (by unfold FeatureSlots.multiInstances at inside ⊢; rw [runs] at inside; exact inside)
  tokens := tokens
  signals signal inside := .inl (signals signal inside)
  batch signal inside := .inl (batch ▸ inside)
  writes := writes

/-- **What a loop's body adds keeps the level lane**, from its element's own loop and the scope occurrence its entry made. -/
theorem Filled.lane (filled : Filled e base v first s t) (formed : WellFormed program s) (placed : PlacedLane program s) (lane : LevelLane program s)
    (loops : Loops program e) (stands : base ∈ scopeIds s) (own : ∀ holder ∈ s.scopes, holder.id = base → OfOwn holder e)
    (unissued : ∀ index, first ≤ index → s.issued[Issue.fresh v index]? = none) : LevelLane program t := by
  have new : ∀ index, first ≤ index → ¬ ScopeIssued s (base.child e (.fresh v index)) := fun index le => entered_unissued base e (unissued index le)
  have under : ∀ {scope}, ScopeIssued s scope → Under s t scope := fun issued holder inside at_ => by
    rcases filled.scopes holder inside with old | room
    · exact old
    · obtain ⟨index, le, named⟩ := room.place
      exact absurd (named ▸ at_ ▸ issued) (new index le)
  have at_ : ∀ {element : ElementId} {continuation : Continuation} {scope : ScopeOccurrenceId}, Works e base v first element continuation scope →
      LiesAt program t continuation element scope := fun works holder inside named => by
    obtain ⟨index, le, place⟩ := works.place
    rcases filled.scopes holder inside with old | room
    · exact absurd (place ▸ named ▸ formed.issued.scopes holder old) (new index le)
    · exact .inr ⟨works.into, works.element ▸ loops, ⟨works.element ▸ room.element, by rw [room.uncalled]; rfl⟩, room.bare⟩
  have inner : ∀ index, base.child e (.fresh v index) ≠ base := fun index same => by
    have := congrArg (·.segments.length) same; simp at this
  have carried : ∀ {holder : ScopeOccurrence} {id owner}, EntryAt program s holder id owner → EntryAt program t holder id owner := by
    intro holder id owner at_
    cases owner with
    | none => exact at_
    | some owner => obtain ⟨o, member, rest⟩ := at_; exact ⟨o, filled.stay o member, rest⟩
  refine ⟨fun child inside holder held linked => ?_, fun o inside => ?_, fun o inside body => ?_, fun run inside => ?_, fun flow scope source inside target ends => ?_,
    fun request queued => ?_, fun element scope leave writes rule offers inside => ?_, fun id selected writes rule inside o member named flows flow listed target ends => ?_,
    fun raised origin inside => ?_⟩
  · rcases filled.scopes child inside with old | room
    · have above := parent_present formed old linked
      obtain ⟨id, was, lies⟩ := lane.split child old holder (under (present_issued formed above) holder held rfl) linked
      exact ⟨id, was, carried lies⟩
    · obtain ⟨index, _, place⟩ := room.place
      have up : holder.id = base := by
        rw [ScopeOccurrence.parent_eq, place, ScopeOccurrenceId.parent?_child] at linked
        exact (Option.some.inj linked).symm
      have old := under (present_issued formed stands) holder held up
      exact ⟨e, room.element, by rw [room.bare]; exact own holder old up⟩
  · rcases filled.records o inside with old | ⟨_, works⟩
    · exact (lane.lies o old).under (under (present_issued formed (formed.owned.occurrenceScopes o old)))
    · exact at_ works
  · rcases filled.records o inside with old | ⟨role, _⟩
    · exact lane.bodies o old body
    · exact absurd body role
  · rcases filled.runs run inside with old | ⟨element, scope⟩
    · exact (lane.runs run old).under (under (placed.issued _ (.inr (.inr (.inr (.inr ⟨run, old, rfl⟩))))))
    · refine ⟨element ▸ loops, fun holder held named => ?_⟩
      rw [scope] at named
      rw [element]
      exact own holder (under (present_issued formed stands) holder held named) named
  · have old := filled.tokens _ inside
    exact (lane.tokens flow scope source old target ends).under (under (present_issued formed (flow_present formed old)))
  · rcases queued with signalled | deferred
    · rcases filled.signals _ signalled with old | ⟨_, same, bare, works⟩
      · exact (lane.begins request (.inl old)).under (under (formed.claimed.scopesIssued request (.inl old)))
      · cases same; exact ⟨at_ works, fun id named => by rw [bare] at named; cases named⟩
    · have old := filled.tokens _ deferred
      exact (lane.begins request (.inr old)).under (under (formed.claimed.scopesIssued request (.inr old)))
  · rcases filled.signals _ inside with old | ⟨_, same, _⟩
    · exact (lane.occurs element scope leave writes rule offers old).under (under (placed.issued _ (.inl ⟨element, leave, .inl ⟨writes, rule, offers, old⟩⟩)))
    · cases same
  · rcases filled.signals _ inside with old | ⟨_, same, _⟩
    · rcases filled.records o member with kept | ⟨_, works⟩
      · exact (lane.completes id selected writes rule old o kept named flows flow listed target ends).under (under (present_issued formed (formed.owned.occurrenceScopes o kept)))
      · have into := works.into; rw [flows] at into; simp at into
    · cases same
  · rcases filled.signals _ inside with old | ⟨_, same, _⟩
    · exact (lane.raises raised origin old).under (under (placed.issued _ (.inr (.inl ⟨raised, origin, old, rfl⟩))))
    · cases same

/-! ## What the behaviour adds -/

theorem filled_signal {signal : Signal} (asks : Asks e base v first signal) (s : State) : Filled e base v first s (s.signal signal) := by
  rw [signal_eq]
  refine ⟨fun _ => .inl, fun _ => .inl, fun _ => id, fun _ => .inl, fun _ => id, fun x inside => ?_, fun x inside => ?_, rfl⟩
  · rw [allSignals_append] at inside
    rcases List.mem_append.mp inside with old | new
    · exact .inl old
    · rw [List.mem_singleton.mp new]; exact .inr asks
  · rcases List.mem_append.mp inside with old | new
    · exact .inl old
    · rw [List.mem_singleton.mp new]; exact .inr asks

theorem filled_queue : ∀ {signals : List Signal}, (∀ signal ∈ signals, Asks e base v first signal) → ∀ s : State, Filled e base v first s (queue signals s)
  | [], _, _ => .still rfl rfl rfl (fun _ => id) (fun _ => id) rfl rfl
  | signal :: rest, asks, s => (filled_signal (asks signal (.head _)) s).trans (filled_queue (fun x inside => asks x (.tail _ inside)) (s.signal signal)) (Nat.le_refl _)

/-- An instance entered. -/
theorem filled_enter (locals : List (String × Value)) (at_ : Sited v s) : Filled e base v s.issueNext s (s.enterScope e base locals none).1 := by
  rw [enterScope_eq]
  refine ⟨fun y inside => ?_, fun _ => .inl, fun _ => id, fun _ => .inl, fun _ => id, fun _ => .inl, fun _ => .inl, rfl⟩
  rw [scopes_eq] at inside ⊢
  rcases mem_scopeList_insert_sub inside with rfl | old
  · exact .inr ⟨rfl, rfl, rfl, _, Nat.le_refl _, by rw [at_.opening.issuing]⟩
  · exact .inl old

/-- An instance staged. -/
theorem filled_stage (at_ : Opening v s) (dueMs : Nat) (priority : Option Int) {scope : ScopeOccurrenceId} {body : OccurrenceId}
    (place : ∃ index, first ≤ index ∧ scope = base.child e (.fresh v index)) : Filled e base v first s (s.openInstanceJob dueMs priority e scope body).1 := by
  rw [K5bInstances.openInstanceJob_opens]
  obtain ⟨_, _, _, _, shape⟩ := K5bOpens.opensAt_shape .element (.multiInstance body) at_ (.job { phase := .staged, dueMs, priority }) e scope .staged none
  rw [shape]
  refine ⟨fun _ => .inl, fun o inside => ?_, fun o inside => ?_, fun _ => .inl, fun _ => id, fun _ => .inl, fun _ => .inl, rfl⟩
  · rw [occurrences_eq] at inside ⊢
    rcases mem_occurrenceList_insert_sub inside with old | rfl
    · exact .inl old
    · exact .inr ⟨by simp, ⟨rfl, Continuation.body?_isSome.mpr ⟨_, rfl⟩, place⟩⟩
  · rw [occurrences_eq] at inside ⊢
    obtain ⟨key, found⟩ := mem_occurrenceList.mp inside
    refine mem_occurrenceList.mpr ⟨key, ?_⟩
    have other : (⟨scope, e, .fresh v s.issueNext⟩ : OccurrenceId) ≠ key := fun same => by
      rw [at_.unheld key s.issueNext (Nat.le_refl _) (same ▸ rfl)] at found; cases found
    simp only [Std.ExtTreeMap.getElem?_insert, Std.compare_eq_iff_eq, other, ite_false]
    exact found

theorem filled_stages {body : OccurrenceId} : ∀ {requests : List BeginRequest} {s : State}, Opening v s →
    (∀ request ∈ requests, Works e base v first request.element request.continuation request.scope) → Filled e base v first s (stageRequests body requests [] s)
  | [], s, _, _ => by rw [Laws.MultiInstance.stageRequests_nil]; exact .still rfl rfl rfl (fun _ => id) (fun _ => id) rfl rfl
  | request :: rest, s, at_, works => by
    have one := works request (.head _)
    have opening := (K5bInstances.stage_still (body := body) [request] s at_).1
    have step := filled_stage at_ s.logicalTimeMs (([] : List (Option Int)).head?.join) (body := body) one.place
    rw [Laws.MultiInstance.stageRequests_cons, Laws.MultiInstance.stageRequests_nil] at opening
    rw [Laws.MultiInstance.stageRequests_cons]
    rw [one.element] at opening ⊢
    exact step.trans (filled_stages opening fun x inside => works x (.tail _ inside)) (Nat.le_refl _)

/-- The instances entered, each with its begin. -/
theorem filled_grow (loop : MultiInstance) (items : Array Value) (run : MultiInstanceRun) :
    ∀ (indices : List Nat) (made : K5bInstances.Entries) (t : State), Sited v t → first ≤ t.issueNext →
      (∀ request ∈ made.2, request.reserved = none ∧ Works run.element run.scope v first request.element request.continuation request.scope) →
      Filled run.element run.scope v first t (growAll ctx loop items run indices made t).1 ∧
        ((growAll ctx loop items run indices made t).2.1.element = made.1.element ∧ (growAll ctx loop items run indices made t).2.1.scope = made.1.scope) ∧
        ∀ request ∈ (growAll ctx loop items run indices made t).2.2, request.reserved = none ∧ Works run.element run.scope v first request.element request.continuation request.scope
  | [], made, t, _, _, before => ⟨.still rfl rfl rfl (fun _ => id) (fun _ => id) rfl rfl, ⟨rfl, rfl⟩, before⟩
  | index :: rest, made, t, at_, le, before => by
    obtain ⟨site, grown, named⟩ := K5bInstances.enter_sited (base := run.scope) (element := run.element) at_ (instanceLocals ctx loop items index)
    have step := filled_enter (e := run.element) (base := run.scope) (instanceLocals ctx loop items index) at_
    obtain ⟨tail, ⟨element, scope⟩, begins⟩ := filled_grow loop items run rest (made.1.beginAt index (t.enterScope run.element run.scope (instanceLocals ctx loop items index) none).2,
      { element := run.element, scope := (t.enterScope run.element run.scope (instanceLocals ctx loop items index) none).2, continuation := .multiInstance run.occurrence } :: made.2) _ site
      (Nat.le_trans le grown.issues) (fun request inside => by
        rcases List.mem_cons.mp inside with rfl | old
        · exact ⟨rfl, rfl, Continuation.body?_isSome.mpr ⟨_, rfl⟩, _, le, named⟩
        · exact before request old)
    refine ⟨(Filled.trans (first := first) ⟨fun y inside => (step.scopes y inside).imp_right (·.later le), fun o inside => (step.records o inside).imp_right fun ⟨role, works⟩ => ⟨role, works.later le⟩,
      step.stay, step.runs, step.tokens, fun x inside => (step.signals x inside).imp_right (·.later le),
      fun x inside => (step.batch x inside).imp_right (·.later le), step.writes⟩ tail (Nat.le_refl _)), ⟨element.trans ?_, scope.trans ?_⟩, begins⟩
    · rw [beginAt_def]
    · rw [beginAt_def]

/-- **The behaviour of a loop's body adds its own instances alone.** -/
theorem filled_looping (wired : Wired ctx) (header : Header) (loop : MultiInstance) (occurrence : Occurrence) (read : Bool × Array Value × Nat) (some_ : read.2.2 ≠ 0) (at_ : Sited v s) :
    Filled header.id base v s.issueNext s (looping ctx header loop occurrence base read s) := by
  obtain ⟨strings, items, count⟩ := read
  cases count with
  | zero => exact absurd rfl some_
  | succ n =>
    let run := firstRun header occurrence base (strings, items, n + 1)
    let bound := (s.bindLocals base []).recordWrites (openingFacts ctx loop items run (s.bindLocals base []))
    have same : bound = { s with variables := bound.variables, draft := bound.draft } := by simp only [bound, recordWrites_eq, bindLocals_eq]
    have site : Sited v bound := by rw [same]; exact ⟨⟨at_.opening.issuing, at_.opening.unheld, at_.opening.unwaited, at_.opening.unowning, at_.opening.unissued⟩, at_.unentered⟩
    have still : Filled header.id base v s.issueNext s bound := by rw [same]; exact .still rfl rfl rfl (fun _ => id) (fun _ => id) rfl rfl
    show Filled header.id base v s.issueNext s (generate ctx loop items run [] bound)
    rw [K5bInstances.generate_eq wired.stage.invariant]
    obtain ⟨grown, ⟨element, scope⟩, begins⟩ := filled_grow (ctx := ctx) (first := s.issueNext) loop items run (opening loop.mode run) (run, []) bound site (by rw [same]; exact Nat.le_refl _) (fun _ inside => by cases inside)
    have after := (K5bInstances.grow_runs (ctx := ctx) loop items run (opening loop.mode run) (run, []) bound site).2
    generalize growAll ctx loop items run (opening loop.mode run) (run, []) bound = g at grown element scope begins after ⊢
    refine (still.trans grown (Nat.le_refl _)).trans (Filled.trans (t := starting ctx run g.2.2 g.1) (later := s.issueNext) ?_ ?_ (Nat.le_refl _)) (Nat.le_refl _)
    · unfold starting
      split
      · exact filled_stages after.1.opening fun request inside => (begins request (List.mem_reverse.mp inside)).2
      · refine filled_queue (fun signal inside => ?_) _
        obtain ⟨request, asked, rfl⟩ := List.mem_map.mp inside
        exact ⟨request, rfl, begins request (List.mem_reverse.mp asked)⟩
    · refine ⟨fun _ inside => .inl (by rw [Laws.MultiInstance.setRun_eq] at inside; exact inside), fun _ inside => .inl (by rw [Laws.MultiInstance.setRun_eq] at inside; exact inside), fun _ inside => by rw [Laws.MultiInstance.setRun_eq]; exact inside, fun r inside => ?_, fun _ inside => by rw [Laws.MultiInstance.setRun_eq] at inside; exact inside,
        fun _ inside => .inl (by rw [Laws.MultiInstance.setRun_eq] at inside; exact inside), fun _ inside => .inl (by rw [Laws.MultiInstance.setRun_eq] at inside; exact inside),
        by rw [Laws.MultiInstance.setRun_eq]⟩
      have inside : r ∈ multiInstanceList (setRun (starting ctx run g.2.2 g.1) g.2.1).slots.multiInstanceMap := inside
      rw [mem_multiInstanceList, Laws.MultiInstance.setRun_runs, Std.ExtTreeMap.getElem?_insert] at inside
      split at inside
      · rename_i key
        have same : r = g.2.1 := by
          rw [← run_record r, ← Option.some.inj inside, ← Std.compare_eq_iff_eq.mp key, run_record]
        rw [same]; exact .inr ⟨element, scope⟩
      · exact .inl (mem_multiInstanceList.mpr inside)

/-! ## The unit -/

section Unit

variable {flow : FlowId} {source : Option FlowSource} {sub : ElementId} {scope : ScopeOccurrenceId} {owner : Element} {envelope : Envelope} {loop : MultiInstance} {type_ : String}

/-- An element that loops and whose begin opens nothing beside its instances. -/
structure PlainLoop (ctx : Ctx) (sub : ElementId) (owner : Element) (envelope : Envelope) (loop : MultiInstance) : Prop where
  declared : ctx.program.element? sub = some owner
  enveloped : owner.envelope? = some envelope
  loops : envelope.multiInstance = some loop
  unbound : envelope.boundaries = []

/-- The occurrence the begin makes: the loop's body. -/
abbrev bodyOf (v : UnitKey) (flow : FlowId) (sub : ElementId) (scope : ScopeOccurrenceId) : Occurrence :=
  { Kernel.Proofs.Concurrency.Equal.begunTask v flow sub scope with role := .multiInstanceBody }

/-- The state it is begun in. -/
abbrev bodied (v : UnitKey) (flow : FlowId) (sub : ElementId) (scope : ScopeOccurrenceId) (type_ : String) (s : State) : State :=
  ((K5bUnit.opened v s).beginOccurrence { element := sub, scope, incoming := some flow } .multiInstanceBody type_).1

theorem PlainLoop.looped (plain : PlainLoop ctx sub owner envelope loop) : Loops ctx.program sub := by
  unfold Loops; simp [plain.declared, plain.enveloped, plain.loops]

/-- The state the body's behaviour starts in: its scope occurrence entered. -/
abbrev seated (v : UnitKey) (flow : FlowId) (sub : ElementId) (scope : ScopeOccurrenceId) (type_ : String) (s : State) : State :=
  ((bodied v flow sub scope type_ s).enterScope sub scope [] (some (bodyOf v flow sub scope).id)).1

/-- **The begin of a loop is its body begun, its entry, and its behaviour**: the body is held, or its behaviour runs in the scope occurrence it
entered. -/
theorem loop_begins (wired : Wired ctx) (plain : PlainLoop ctx sub owner envelope loop) (target : ctx.program.target? flow = some sub)
    (unmarked : (ctx.program.element? sub).any (·.jobBefore) = false) (unwritten : (K5bUnit.opened v s).writes = []) (offered : (K5bUnit.opened v s).draft.offered = 0)
    (ran : arrive Registry.hooks ctx flow scope source (K5bUnit.opened v s) = .ok t) :
    ∃ type_, Laws.Step.ScopeStands (K5bUnit.opened v s) scope ∧ (t = (bodied v flow sub scope type_ s).hold (bodyOf v flow sub scope) ∨
        Feature.MultiInstance.behaveBody ctx owner.header envelope loop (bodyOf v flow sub scope) (scope.child sub (.fresh v 2)) (seated v flow sub scope type_ s) = .ok t) := by
  have unlistened := K5bSilent.silent wired.stage.admitted
  obtain ⟨target', found, taken, goes, ⟨stands, took⟩, went⟩ := Laws.Step.arrive_ok ran
  obtain rfl := Option.some.inj (target.symm.trans found)
  have through : taken = K5bUnit.opened v s ∧ goes = true := by
    simp only [unlistened.take, Except.ok.injEq, Prod.mk.injEq] at took
    rcases took with ⟨⟨_, no⟩, _⟩ | ⟨⟨same, _⟩, rfl⟩ | ⟨_, _, _, ⟨_, no⟩, _⟩
    · cases no
    · exact ⟨same.symm, rfl⟩
    · cases no
  obtain ⟨rfl, rfl⟩ := through
  rcases went with ⟨no, _⟩ | ⟨_, ⟨marked, _⟩ | ⟨_, began⟩⟩
  · cases no
  · rw [unmarked] at marked; cases marked
  obtain ⟨type_, begun, occurrence, typed, made, dispatched⟩ := Laws.Step.begin_ok began
  have role : roleOf ctx.program { element := sub, scope, incoming := some flow } = .multiInstanceBody :=
    Laws.Step.roleOf_body.mpr ⟨by simp [plain.declared, plain.enveloped, plain.loops], fun _ no => by cases no⟩
  rw [role] at made
  have made_ : (K5bUnit.opened v s).beginOccurrence { element := sub, scope, incoming := some flow } .multiInstanceBody type_ = (bodied v flow sub scope type_ s, bodyOf v flow sub scope) :=
    Prod.ext rfl (by rw [beginOccurrence_eq rfl]; rfl)
  rw [made_] at made
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj made
  have quiet : (bodied v flow sub scope type_ s).writes = [] ∧ (bodied v flow sub scope type_ s).draft.offered = 0 ∧ (bodied v flow sub scope type_ s).issuing = v ∧ (bodied v flow sub scope type_ s).issueNext = 2 := by
    unfold bodied; rw [beginOccurrence_eq rfl]; exact ⟨unwritten, offered, rfl, rfl⟩
  have named : owner.header.id = sub := Laws.IL.element?_header plain.declared
  refine ⟨type_, stands, ?_⟩
  obtain ⟨x, inner, entered, rest⟩ := K5bInner.body_dispatches wired plain.declared plain.enveloped plain.loops plain.unbound rfl dispatched
  rw [Laws.Registry.hooks_enterBody] at entered
  rcases Laws.MultiInstance.enterBody_spec entered with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases rest with ⟨_, rfl⟩ | ⟨_, no, _⟩
    · exact .inl rfl
    · cases no
  · rcases rest with ⟨no, _⟩ | ⟨y, chosen, rest⟩
    · cases no
    cases chosen
    rw [Laws.Registry.hooks_behaveBody, named] at rest
    have place : (seated v flow sub scope type_ s).writes = [] ∧ (seated v flow sub scope type_ s).draft.offered = 0 ∧
        ((bodied v flow sub scope type_ s).enterScope sub scope [] (some (bodyOf v flow sub scope).id)).2 = scope.child sub (.fresh v 2) := by
      unfold seated; rw [enterScope_eq, quiet.2.2.1, quiet.2.2.2]; exact ⟨quiet.1, quiet.2.1, rfl⟩
    have went := rest place.1 place.2.1
    rw [place.2.2] at went
    exact .inr went

/-- What neither lane reads apart: the same scope occurrences, records and loops, and no more queued. -/
structure Rest (s t : State) : Prop where
  scopes : t.scopeMap = s.scopeMap
  records : t.occurrenceMap = s.occurrenceMap
  runs : t.slots.multiInstanceMap = s.slots.multiInstanceMap
  tokens : ∀ token ∈ allQueuedTokens t, token ∈ allQueuedTokens s
  signals : ∀ signal ∈ allSignals t, signal ∈ allSignals s

theorem Rest.lane (rest : Rest s t) (lane : LevelLane program s) : LevelLane program t :=
  lane.shrink (fun _ inside => scopes_congr rest.scopes ▸ inside) (fun _ _ _ member _ => occurrences_congr rest.records ▸ member)
    (fun _ inside => occurrences_congr rest.records ▸ inside)
    (fun _ inside => by unfold FeatureSlots.multiInstances at inside ⊢; rw [rest.runs] at inside; exact inside) rest.tokens rest.signals

/-- The state a token's unit opens in keeps both lanes. -/
theorem opened_leveled (refs : Laws.IL.ReferencesPlaced ctx.program) (unseeded : v ≠ .ofRoot .seed) (site : K5bUnit.Site ctx v flow scope source s) (placed : PlacedLane ctx.program s) (lane : LevelLane ctx.program s) :
    WellFormed ctx.program (K5bUnit.opened v s) ∧ PlacedLane ctx.program (K5bUnit.opened v s) ∧ LevelLane ctx.program (K5bUnit.opened v s) := by
  have run := site.rest.running
  simp only [Kernel.Proofs.Concurrency.Equal.runningOf, Prod.mk.injEq] at run
  have formed' : WellFormed ctx.program { s with issuing := v, issueNext := 0 } := enterUnit_wellFormed site.rest.formed site.unrun fun index => by
    cases found : s.issued[Issue.fresh s.issuing index]? with
    | none => rfl
    | some slot => have := site.rest.formed.issuer.below index slot found; omega
  have before : PlacedLane ctx.program { s with issuing := v, issueNext := 0 } :=
    placed.queue rfl rfl rfl (.refl _) (fun _ inside => inside) rfl rfl listKept
  have taken := (placedStepAlongside ctx.program).untoken { s with issuing := v, issueNext := 0 } v rfl formed' (fun _ => before) refs
  refine ⟨K5bUnit.opened_formed unseeded site, (congrArg (PlacedLane ctx.program) (takeToken_issuing s v v 0)).mpr taken, ?_⟩
  refine Rest.lane (s := s) ?_ lane
  have fewer := allQueuedTokens_untoken (s := s) (unit := v)
  unfold K5bUnit.opened
  rw [takeToken_eq] at fewer ⊢
  exact ⟨rfl, rfl, rfl, fun token inside => fewer token inside, fun _ => id⟩

/-- **The body begun and its scope occurrence entered keep both lanes.** The loop's own place is its token's. -/
theorem seated_leveled (refs : Laws.IL.ReferencesPlaced ctx.program) (plain : PlainLoop ctx sub owner envelope loop) (target : ctx.program.target? flow = some sub)
    (unseeded : v ≠ .ofRoot .seed) (start : K5bArrived.ArriveStart ctx v flow scope source s) (silent : ∀ key : UnitKey, s.queuedSignals[key]? = none)
    (placed : PlacedLane ctx.program s) (lane : LevelLane ctx.program s) (type_ : String) :
    Leveled ctx.program (bodied v flow sub scope type_ s) ∧ Leveled ctx.program (seated v flow sub scope type_ s) := by
  obtain ⟨formed0, placed0, lane0⟩ := opened_leveled refs unseeded start.site placed lane
  have open_ := K5bUnit.opened_open unseeded start.site
  have stands : Laws.Step.ScopeStands (K5bUnit.opened v s) scope := by
    obtain ⟨entry, found⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp open_.stands)
    exact ⟨entry, by rw [scopes_eq]; exact mem_scopeList.mpr ⟨_, found⟩, formed0.distinct.scopesKeyed _ _ found⟩
  let request : BeginRequest := { element := sub, scope, incoming := some flow }
  have admitted : Laws.Step.Admitted (K5bUnit.opened v s) request := by
    refine ⟨by simp [names, request], fun id inside => by simp [names, request] at inside, fun id inside => by simp [request] at inside, ⟨?_, fun no => by cases no⟩, fun id inside => by simp [names, request] at inside⟩
    exact ⟨fun _ no => (by simp [request] at no), fun _ no => (by simp [request] at no)⟩
  have taken : Laws.Step.TakenFlow (fun t => WellFormed ctx.program t ∧ Placing ctx.program t) ctx.program flow scope source (K5bUnit.opened v s) :=
    ⟨s, s.takeToken v, ⟨start.site.rest.formed, fun _ => placed⟩, ⟨Laws.Step.firstBreadth_eq_none.mpr (by rw [show s.queuedSignals = ∅ from Std.ExtTreeMap.ext_getElem? fun key => by simp [silent key]]; simp), v, start.site.queued, rfl⟩,
      by simp only [K5bUnit.opened, takeToken_eq, scopes_eq], by simp only [K5bUnit.opened, takeToken_eq]⟩
  have looped := plain.looped
  have lies : BeginLies ctx.program (K5bUnit.opened v s) request := by
    refine ⟨OnLevel.lies ?_, fun _ named => by cases named⟩
    exact (lane.tokens flow scope source (mem_allQueuedTokens_of start.site.queued) sub target).under fun _ inside _ => by
      simp only [K5bUnit.opened, takeToken_eq, scopes_eq] at inside ⊢; exact inside
  have formed1 : WellFormed ctx.program (bodied v flow sub scope type_ s) := by
    refine begin_wellFormed formed0 request .multiInstanceBody type_ stands.mem (fun id inside => by simp [names, request] at inside) (fun event => ?_) (fun _ => looped) admitted.2.2.2.1
    have role := Laws.Step.roleOf_event event
    rw [(Laws.Step.roleOf_body (program := ctx.program) (request := request)).mpr ⟨looped, fun _ no => by cases no⟩] at role
    cases role
  have placed1 : PlacedLane ctx.program (bodied v flow sub scope type_ s) :=
    placed0.begun refs formed0 stands admitted (.inl ⟨rfl, rfl, .inl ⟨flow, source, ⟨target, rfl⟩, taken⟩⟩)
  have lane1 : LevelLane ctx.program (bodied v flow sub scope type_ s) := lane0.begunAt formed0 stands admitted (fun _ _ no => by cases no) lies
  have made : ((K5bUnit.opened v s).beginOccurrence request .multiInstanceBody type_).2 = bodyOf v flow sub scope := by rw [beginOccurrence_eq rfl]; rfl
  have mem := beginOccurrence_mem (K5bUnit.opened v s) request .multiInstanceBody type_
  rw [made] at mem
  have unowned := begin_unowned formed0 request .multiInstanceBody type_ stands.mem (fun id inside => by simp [names, request] at inside)
  rw [made] at unowned
  have stands1 : scope ∈ scopeIds (bodied v flow sub scope type_ s) := by
    obtain ⟨entry, inside, named⟩ := stands
    exact List.mem_map.mpr ⟨entry, by rw [mem.2.2.2]; exact inside, named⟩
  have uncompensated : (bodied v flow sub scope type_ s).slots.compensation.runs = [] := by
    have none_ := start.runless
    unfold bodied
    rw [beginOccurrence_eq rfl]
    simp only [K5bUnit.opened, takeToken_eq, Compensations.runs, none_]
    exact List.eq_nil_iff_forall_not_mem.mpr fun run inside => by rw [mem_runList] at inside; simp at inside
  refine ⟨⟨formed1, placed1, lane1⟩, enterScope_wellFormed formed1 sub stands1 [] (fun id named => ?_), placed1.entered refs formed1 stands1 (.occurrence (occurrence := bodyOf v flow sub scope) mem.1),
    lane1.enteredScope formed1 placed1 uncompensated stands1 (.inl ⟨_, mem.1, rfl, rfl, rfl, rfl, unowned⟩) []⟩
  cases named
  exact ⟨_, mem.1, rfl, rfl, rfl⟩

/-- **What a loop's begin leaves before its unit ends keeps the level lane**, from its own element and token: no record of a feature is asked. -/
theorem loop_lane (wired : Wired ctx) (refs : Laws.IL.ReferencesPlaced ctx.program) (plain : PlainLoop ctx sub owner envelope loop) (target : ctx.program.target? flow = some sub)
    (unmarked : (ctx.program.element? sub).any (·.jobBefore) = false) (unseeded : v ≠ .ofRoot .seed) (start : K5bArrived.ArriveStart ctx v flow scope source s)
    (silent : ∀ key : UnitKey, s.queuedSignals[key]? = none) (placed : PlacedLane ctx.program s) (lane : LevelLane ctx.program s)
    (nonempty : ∀ type_ read, countRead ctx loop (bodyOf v flow sub scope) (seated v flow sub scope type_ s) = .ok read → read.2.2 ≠ 0)
    (ran : arrive Registry.hooks ctx flow scope source (K5bUnit.opened v s) = .ok t) :
    LevelLane ctx.program t ∧ t.writes = [] ∧ ∀ signal ∈ t.batchSignals, ∃ request, signal = .begin request := by
  have run := start.site.rest.running
  simp only [Kernel.Proofs.Concurrency.Equal.runningOf, Prod.mk.injEq] at run
  obtain ⟨_, _, _, batch, _, writes, draft⟩ := run
  have bare : (K5bUnit.opened v s).writes = [] ∧ (K5bUnit.opened v s).draft.offered = 0 ∧ (K5bUnit.opened v s).batchSignals = [] := by
    simp [K5bUnit.opened, takeToken_eq, writes, draft, batch]
  obtain ⟨type_, _, went⟩ := loop_begins wired plain target unmarked bare.1 bare.2.1 ran
  obtain ⟨one, two⟩ := seated_leveled refs plain target unseeded start silent placed lane type_
  rcases went with rfl | behaves
  · refine ⟨Rest.lane ?_ one.2.2, ?_⟩
    · rw [Laws.Hooks.hold_eq, putHeld_eq]; exact ⟨rfl, rfl, rfl, fun _ => id, fun _ => id⟩
    · rw [Laws.Hooks.hold_eq, putHeld_eq]
      unfold bodied
      rw [beginOccurrence_eq rfl]
      exact ⟨bare.1, fun signal inside => by rw [show _ = [] from bare.2.2] at inside; cases inside⟩
  · rw [K5bInstances.behaveBody_eq wired] at behaves
    cases counted : countRead ctx loop (bodyOf v flow sub scope) (seated v flow sub scope type_ s) with
    | error e => rw [counted] at behaves; cases behaves
    | ok read =>
      rw [counted] at behaves
      cases behaves
      have shape : (seated v flow sub scope type_ s).issuing = v ∧ (seated v flow sub scope type_ s).writes = [] ∧ (seated v flow sub scope type_ s).batchSignals = [] ∧
          ∃ entry : ScopeOccurrence, entry ∈ (seated v flow sub scope type_ s).scopes ∧ entry.id = scope.child sub (.fresh v 2) ∧ entry.element = some sub ∧ entry.calledInstance = none := by
        unfold seated bodied
        rw [enterScope_eq, beginOccurrence_eq rfl]
        exact ⟨rfl, bare.1, bare.2.2, _, by rw [scopes_eq]; exact mem_scopeList.mpr ⟨_, Std.ExtTreeMap.getElem?_insert_self⟩, rfl, rfl, rfl⟩
      obtain ⟨issuing, unwritten, unbatched, entry, stands, named, element, uncalled⟩ := shape
      have id_ : owner.header.id = sub := Laws.IL.element?_header plain.declared
      have site : Sited v (seated v flow sub scope type_ s) := by have made := Sited.of two.1; rwa [issuing] at made
      have filled := filled_looping (base := scope.child sub (.fresh v 2)) wired owner.header loop (bodyOf v flow sub scope) read (nonempty _ _ counted) site
      rw [id_] at filled
      refine ⟨filled.lane two.1 two.2.1 two.2.2 plain.looped (List.mem_map.mpr ⟨entry, stands, named⟩) (fun holder inside at_ => ?_) fun index le => site.opening.unissued index le, filled.writes.trans unwritten, fun signal inside => ?_⟩
      · obtain rfl := nodup_map_eq two.1.distinct.scopes inside stands (at_.trans named.symm)
        exact ⟨element, by rw [uncalled]; rfl⟩
      · rcases filled.batch signal inside with old | ⟨request, same, _⟩
        · rw [unbatched] at old; cases old
        · exact ⟨request, same⟩

/-- A unit that wrote nothing concludes with its queue alone. -/
theorem conclude_rests (unlistened : Kernel.Proofs.Concurrency.Equal.Unlistened ctx) {cause : Cause} {element : Option ElementId} {holder : ScopeOccurrenceId} (unwritten : s.writes = [])
    (ran : conclude Registry.hooks ctx v cause element holder s = .ok t) : Rest s t := by
  obtain ⟨folded, written, grouped, notified, ⟨offered, offers, rfl⟩, _, rfl⟩ := Laws.Step.conclude_ok ran
  obtain ⟨cancelled, fold, ends⟩ := notified.parts
  have frames : ∀ (gone : List Occurrence) (u w : State), gone.foldlM (fun state occurrence => Registry.hooks.cancelled ctx occurrence state) u = .ok w → ∃ d, w = { u with draft := d } := fun gone => by
    induction gone with
    | nil => exact fun u w same => ⟨u.draft, by cases same; rfl⟩
    | cons o rest ih =>
      intro u w same
      obtain ⟨frames, one⟩ := unlistened.cancelled o u
      rw [List.foldlM_cons, one] at same
      obtain ⟨d, rfl⟩ := ih _ _ same
      exact ⟨d, rfl⟩
  obtain ⟨d, rfl⟩ := frames _ _ _ fold
  rw [unlistened.processEnd] at ends
  cases ends
  simp only [unwritten, List.drop_nil] at offers
  rw [Laws.Registry.hooks_written, Laws.Subscriptions.offerWrites_nil] at offers
  cases offers
  simp only [unwritten, Laws.Step.queueReleases_nil]
  have tokens := allQueuedTokens_queueBatch { s with transitions := s.transitions.insert v (d.transition cause element holder), offerRounds := s.offerCounted v, draft := {}, writes := [] } v grouped
  have signals := allSignals_queueBatch { s with transitions := s.transitions.insert v (d.transition cause element holder), offerRounds := s.offerCounted v, draft := {}, writes := [] } v grouped
  rw [queueBatch_grouped_eq] at tokens signals ⊢
  exact ⟨rfl, rfl, rfl, fun _ inside => tokens.subset inside, fun _ inside => signals.subset inside⟩

/-- **A token that begins a loop keeps the level lane**: the whole unit, with its body, its instances' scope occurrences, their begins or stagings and
its run. `nonempty`: a loop of no items completes its body in the same unit (`Step.absorb`), which is a completion's work. `silent`: a token is due
only once no signal is queued. -/
theorem loop_keeps (wired : Wired ctx) (refs : Laws.IL.ReferencesPlaced ctx.program) (plain : PlainLoop ctx sub owner envelope loop) (target : ctx.program.target? flow = some sub)
    (unmarked : (ctx.program.element? sub).any (·.jobBefore) = false) (unseeded : v ≠ .ofRoot .seed) (start : K5bArrived.ArriveStart ctx v flow scope source s)
    (silent : ∀ key : UnitKey, s.queuedSignals[key]? = none) (placed : PlacedLane ctx.program s) (lane : LevelLane ctx.program s)
    (nonempty : ∀ type_ read, countRead ctx loop (bodyOf v flow sub scope) (seated v flow sub scope type_ s) = .ok read → read.2.2 ≠ 0)
    (ran : Kernel.Proofs.Concurrency.Equal.tokenUnit Registry.hooks ctx v (.flow flow scope source) s = .ok t) : LevelLane ctx.program t := by
  unfold Kernel.Proofs.Concurrency.Equal.tokenUnit at ran
  cases moved : moveToken Registry.hooks ctx v (.flow flow scope source) (s.takeToken v) with
  | error e => rw [moved] at ran; cases ran
  | ok w =>
    rw [moved] at ran
    cases ran
    obtain ⟨_, _, next, absorbed, arrived, absorbs, concluded⟩ := Laws.Step.microStep_ok (Laws.Step.moveToken_flow moved)
    obtain ⟨kept, unwritten, begins⟩ := loop_lane wired refs plain target unmarked unseeded start silent placed lane nonempty arrived
    have same : absorbed = next := by
      rcases Laws.Step.absorb_ok absorbs with same | ⟨_, _, _, _, sole, _⟩
      · exact same
      · obtain ⟨request, no⟩ := begins _ (List.mem_of_mem_drop (by rw [sole]; exact List.mem_singleton_self _))
        cases no
    subst same
    have rest := conclude_rests (K5bSilent.silent wired.stage.admitted) unwritten concluded
    exact Rest.lane ⟨rest.scopes, rest.records, rest.runs, rest.tokens, rest.signals⟩ kept

end Unit

end K5bLooped
