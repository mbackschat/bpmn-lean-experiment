module

public import Kernel.Proofs.Concurrency.EqualWaking
public import Kernel.Proofs.Concurrency.EqualRecorded
public import Kernel.Laws.Scopes
public import Kernel.Laws.IL.Nested
import all Kernel.State
import all Kernel.State.Busy
import all Kernel.State.Tree
import all Kernel.Hooks
import all Kernel.Step
import all Kernel.Step.Commit
import all Kernel.Step.Release
import all Kernel.Feature.Data
import all Kernel.Feature.Subscriptions.Conditions
import all Kernel.IL.Footprint
import all Kernel.IL.Reads
import all Kernel.Laws.IL.Reads
import all Kernel.Laws.Flow.Walk

/-! # Spike: two writing Tasks that each wake open Conditionals commute

Each unit's write is offered to every open Conditional its scope occurrence reaches, the other unit's among them. The law
keeps the written names apart from what the other reads and from every condition the other decides; the recorded values keep
each unit from firing what the other woke. -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal

open Kernel Kernel.Step Kernel.Laws.State Kernel.Laws.Step Kernel.Feature.Subscriptions
open Kernel.Laws.Hooks (Declared)
open Kernel.Laws.IL (Holds)

/-! ## The footprints keep apart -/

theorem waker_covers {ctx : Ctx} {u : UnitKey} {σ : ScopeOccurrenceId} {outputs : List Mapping} {s : State} :
    ∀ c, WakerWrites ctx u σ outputs s c → ¬ c.Scan → WakerReads ctx u σ outputs s c := fun c written keyed => by
  cases written with
  | writer written => cases written with
    | own owned => exact .writer (.own owned)
    | binding above held => exact .writer (.landing (.chain (.binding above held)))
  | woken written => cases written with
    | item found held => exact .woken (.item found held)
    | scan _ _ _ => exact absurd trivial keyed

section Apart

variable {ctx : Ctx} {s : State}

/-- Where an open item is read from stands before either unit ran. -/
theorem seat_unowned (formed : WellFormed ctx.program s) {w : UnitKey} (untabled : Untabled w s) {k : ItemKey} {item : OpenItem}
    (found : s.openItems[k]? = some item) {c : Cell} (reads : SeatReads ctx s item c) : ¬ Owns w c := by
  have member := mem_itemList.mpr ⟨k, found⟩
  have home : homeScope s item ∈ s.scopeMap := by
    unfold homeScope State.ownScope
    cases own : s.localScope? (homeOwner item) with
    | none => exact scopeMap_of_ids formed.distinct (formed.owned.itemScopes item member)
    | some scope =>
      obtain ⟨entry, stands, same⟩ := localScope?_stands own
      exact scopeMap_of_ids formed.distinct (List.mem_map.mpr ⟨entry, stands, same⟩)
  cases reads with
  | owners =>
    intro own
    cases own with
    | owners own =>
      have at_ : ∃ occurrence ∈ s.occurrences, occurrence.id = homeOwner item := by
        unfold homeOwner
        cases attached : item.attachedTo with
        | none => obtain ⟨o, inside, same, _⟩ := formed.owned.itemOccurrences item member; exact ⟨o, inside, same⟩
        | some host => obtain ⟨o, inside, same, _⟩ := formed.owned.attachments item member host attached; exact ⟨o, inside, same⟩
      obtain ⟨o, inside, same⟩ := at_
      obtain ⟨key, stands⟩ := mem_occurrenceList.mp inside
      exact record_untabled formed untabled stands (by rw [← formed.distinct.occurrencesKeyed _ _ stands, same]; exact own)
  | @owned x inside =>
    refine above_unowned formed untabled ?_ (List.suffix_refl _) (.inl rfl)
    have := (formed.owners.members _ _).mp inside
    unfold ownerIn at this
    cases at_ : s.scopeMap[x]? with
    | none => rw [at_] at this; cases this
    | some entry => exact Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [at_]; rfl)
  | above above => exact above_unowned formed untabled (scopeMap_of_ids formed.distinct (formed.owned.itemScopes item member)) above (.inl rfl)
  | home above => exact above_unowned formed untabled home above (.inl rfl)
  | reads _ reads => exact eval_unowned formed untabled home reads

theorem item_unowned (formed : WellFormed ctx.program s) {w : UnitKey} (untabled : Untabled w s) {k : ItemKey} {item : OpenItem}
    (found : s.openItems[k]? = some item) : ¬ Owns w (.item k) := by
  intro own
  cases own with
  | item own =>
    obtain ⟨index, same⟩ := own
    have keyed := formed.distinct.items _ _ found
    have tabled := (formed.issued.items item (mem_itemList.mpr ⟨_, found⟩)).2.2 w index (by rw [keyed]; exact same)
    rw [untabled index] at tabled; cases tabled

/-- **What one writing Task writes the other does not read**, where the names it writes are none the other's outputs read or
write and no open Conditional reads a name of both. -/
theorem wakers_apart (formed : WellFormed ctx.program s) {u v : UnitKey} (unrelated : Unrelated u v)
    (newU : Untabled u s) (newV : Untabled v s) {σ τ : ScopeOccurrenceId} (standsU : σ ∈ s.scopeMap) (standsV : τ ∈ s.scopeMap)
    {outputs outputs' : List Mapping} (read : ∀ name, Holds (targetsOf outputs) name → ¬ Holds (mappingReads outputs') name)
    (written : ∀ name, Holds (targetsOf outputs) name → ¬ Holds (targetsOf outputs') name)
    (condition : ∀ e, woken ctx (targetsOf outputs) e = true → woken ctx (targetsOf outputs') e = true → False) {c : Cell}
    (writes : WakerWrites ctx u σ outputs s c) (moving : c ≠ .running) : ¬ WakerReads ctx v τ outputs' s c := by
  intro reads
  cases writes with
  | writer writes => cases writes with
    | own owned => cases reads with
      | writer reads => cases reads with
        | own owns => exact moving (owns_apart unrelated owned owns)
        | placed placed => exact placed_unowned formed newU standsV placed owned
        | source reads => exact eval_unowned formed newU standsV reads owned
        | landing reads => exact landing_unowned formed newU standsV reads owned
        | releases _ reads => exact release_unowned formed newU reads owned
      | woken reads => cases reads with
        | items => cases owned
        | item found _ => exact item_unowned formed newU found owned
        | seat found _ seat => exact seat_unowned formed newU found seat owned
    | binding above held => cases reads with
      | writer reads => cases reads with
        | own owns => exact above_unowned formed newV standsU above (.inr (.inl ⟨_, rfl⟩)) owns
        | placed placed => cases placed
        | source reads => cases reads with | seen reads => cases reads with | binding _ held' => exact read _ held held'
        | landing reads => cases reads with | chain reads => cases reads with | binding _ held' => exact written _ held held'
        | releases _ reads => cases reads
      | woken reads => cases reads with
        | seat found wakes seat => cases seat with
          | reads conditioned reads => cases reads with
            | seen reads => cases reads with
              | binding _ held' =>
                refine condition _ ?_ wakes
                unfold itemCondition? at conditioned
                simp only [woken, conditioned, Option.any_some]
                exact Laws.IL.NameSet.meets_of_holds held' held
  | woken writes => cases writes with
    | item found held => cases reads with
      | writer reads => cases reads with
        | own owns => exact item_unowned formed newV found owns
        | placed placed => cases placed
        | source reads => cases reads with | seen reads => cases reads
        | landing reads => cases reads with | chain reads => cases reads
        | releases _ reads => cases reads
      | woken reads => cases reads with
        | item found' held' => rw [found] at found'; cases found'; exact condition _ held held'
        | seat _ _ seat => cases seat with | reads _ reads => cases reads with | seen reads => cases reads
    | scan found held hit => cases reads with
      | writer reads => cases reads with
        | own owns => cases owns
        | placed placed => cases placed
        | source reads => cases reads with | seen reads => cases reads
        | landing reads => cases reads with | chain reads => cases reads
        | releases _ reads => cases reads
      | woken reads => cases reads with
        | items => exact condition _ held hit
        | seat _ _ seat => cases seat with | reads _ reads => cases reads with | seen reads => cases reads

end Apart

/-! ## The unit leaves what it found between units -/

section Kept

variable {ctx : Ctx}

theorem offerWrites_compact {writes : List WriteEvent} {s t : State} (at_ : Compact s) (ran : offerWrites ctx writes s = .ok t) : Compact t := by
  have one : ∀ {s t : State} {earlier later : List OpenItem} {write : WriteEvent}, Compact s → offerOne ctx (s, earlier) write = .ok (t, later) → Compact t := by
    intro s t earlier later write at_ ran
    unfold offerOne at ran
    obtain ⟨⟨u, fired⟩, inner, ran⟩ := Laws.Step.bind_ok ran
    obtain ⟨firings, _, ran⟩ := Laws.Step.bind_ok ran
    cases ran
    have : Compact u := by
      refine Laws.foldlM_holds (holds := fun pair : State × List OpenItem => Compact pair.1) _ (fun pair p next _ held stepped => ?_) _ _ at_ inner
      unfold offerStep at stepped
      obtain ⟨⟨evaluated, fires⟩, evaluation, stepped⟩ := Laws.Step.bind_ok stepped
      cases stepped
      unfold evaluateItem at evaluation
      simp only [bind, Except.bind] at evaluation
      repeat' split at evaluation
      all_goals cases evaluation
      all_goals first | exact held | (rw [rekindItem_eq]; compacts held)
    rw [fireAll_eq]; exact this.congr rfl rfl rfl rfl rfl
  rw [offerWrites_eq] at ran
  cases folded : writes.foldlM (offerOne ctx) (s, []) with
  | error e => rw [folded] at ran; cases ran
  | ok last =>
    rw [folded] at ran; cases ran
    exact Laws.foldlM_holds (holds := fun pair : State × List OpenItem => Compact pair.1) _ (fun pair p next _ held stepped => one held stepped) _ _ at_ folded

theorem writeOutputs_awaited (unfiltered : Unfiltered ctx) {base : ScopeOccurrenceId} {writes : List (String × Value)} {s t : State}
    (awaited : Awaited ctx s.writes s) (ran : Registry.hooks.writeOutputs ctx base writes .outward s = .ok t) : Awaited ctx t.writes t := by
  rw [Laws.Registry.hooks_writeOutputs] at ran
  unfold Feature.Data.writeOutputs at ran
  induction writes generalizing s with
  | nil => cases ran; exact awaited
  | cons entry rest ih =>
    rw [List.foldlM_cons] at ran
    obtain ⟨mid, one, ran⟩ := Laws.Step.bind_ok ran
    refine ih ?_ ran
    obtain ⟨name, value⟩ := entry
    rw [write_landing] at one
    cases lands : landing ctx base name s with
    | error e => rw [lands] at one; cases one
    | ok target =>
      rw [lands] at one; cases one
      obtain ⟨event, log, held⟩ := setVariable_awaited (target := target) unfiltered awaited name value
      rw [log]; exact held

/-- An open Conditional is recorded alike in a state that changes none of what it is read from. -/
theorem Awaited.still {writes : List WriteEvent} {s t : State} (awaited : Awaited ctx writes s) (items : t.openItems = s.openItems)
    (owners : t.owners = s.owners) (scopes : t.scopeMap = s.scopeMap) (variables : t.variables = s.variables) (clock : t.logicalTimeMs = s.logicalTimeMs) :
    Awaited ctx writes t := by
  intro k item found names
  rcases awaited k item (items ▸ found) names with recorded | ⟨write, inside, offered⟩
  · refine .inl fun trigger detail conditioned held => ?_
    obtain ⟨value, last, read⟩ := recorded trigger detail conditioned held
    exact ⟨value, last, (reading_congr owners scopes variables clock item trigger).trans read⟩
  · refine .inr ⟨write, inside, ?_⟩
    have subtree : ∀ owner x, t.inSubtree owner x = s.inSubtree owner x := fun owner x => inSubtree_seen (fun y _ => by simp only [Cell.Agree, scopes]) owner
    simp only [offer, homeScope_congr owners scopes, subtree] at offered ⊢; exact offered

/-- **The unit leaves every open Conditional's recorded value the one its condition has**, and the rest of what holds between units. -/
theorem waker_current (edge : ctx.program.options.conditionalRetrigger = .edge) (unfiltered : Unfiltered ctx) (unmarked : Unmarked ctx.program)
    {u : UnitKey} (absorbs : Absorbs ctx u) {f : FlowId} {σ : ScopeOccurrenceId} {d : ElementId} {outputs : List Mapping}
    {out : FlowId} (plain : PlainWriter ctx f d outputs out) {type_ : String} (typed : ctx.program.sourceType? d = some type_) {s t : State}
    (at_ : Current ctx s) (queued : s.queuedTokens[u]? = some (.flow f σ)) (ran : tokenUnit Registry.hooks ctx u (.flow f σ) s = .ok t) : Current ctx t := by
  obtain ⟨formed, between⟩ := tokenUnit_formed at_.formed at_.between queued ran
  obtain ⟨fresh, unseeded⟩ := ran_fresh ran
  have given : Given ctx u f σ s := { toCurrent := at_, fresh, queued }
  have staged : wakerRun ctx u f d σ type_ outputs out s = .ok (t, ()) :=
    tokenUnit_waker at_.formed unmarked at_.running unseeded fresh absorbs plain typed given.stands ▸ lift_ok.mpr ran
  unfold wakerRun at staged
  obtain ⟨a, _, opened, staged⟩ := andThen_split staged
  obtain ⟨a', ws, read, staged⟩ := andThen_split staged
  obtain ⟨b, _, wrote, staged⟩ := andThen_split staged
  obtain ⟨e, _, leaves, staged⟩ := andThen_split staged
  obtain ⟨z, _, ended, last⟩ := andThen_split staged
  obtain rfl := congrArg Prod.fst (Except.ok.inj opened)
  obtain ⟨rfl, made⟩ := read_split read
  have wrote := lift_ok.mp wrote
  have leaves := ok_state leaves
  have last := ok_state last
  have ended := lift_ok.mp ended
  dsimp only at leaves last
  subst leaves last
  have landed : Landed ctx u f d σ type_ outputs b := ⟨_, ws, ⟨s, given, rfl⟩, made, wrote⟩
  have wellLeft := left_formed (out := out) unmarked unseeded absorbs plain typed landed (cause := .arrive f) (element := some d) (owner := σ)
  obtain ⟨scopes, variables, clock, owners, items, _, _, _, log, _⟩ := openedTask_kept (u := u) (f := f) (d := d) (σ := σ) (type_ := type_) s
  have unlogged : s.writes = [] := congrArg (·.2.2.2.2.2.1) at_.running
  have undrafted : s.draft = {} := congrArg (·.2.2.2.2.2.2) at_.running
  have first : Awaited ctx (openedTask u f d σ type_ s).1.writes (openedTask u f d σ type_ s).1 := by
    rw [log, unlogged]; exact (Awaited.nil.mpr at_.recorded).still items owners scopes variables clock
  have second := writeOutputs_awaited unfiltered first wrote
  have left := leftTask_kept (occurrence := begunTask u f d σ) (out := out) b
  have offeredNone : (leftTask (begunTask u f d σ) out b).draft.offered = 0 := by
    obtain ⟨_, _, rfl⟩ := writeOutputs_shape wrote
    simp [leftTask, recordEnd_eq, emit_eq, withoutRecord_eq, openedTask, beginOccurrence_eq, takeToken_eq, undrafted]
  have third : Awaited ctx b.writes (journalDraft u (.arrive f) (some d) σ (leftTask (begunTask u f d σ) out b)) :=
    second.still (by simp [journalDraft_eq, leftTask, recordEnd_eq, emit_eq, withoutRecord_eq])
      (by simp [journalDraft_eq, leftTask, recordEnd_eq, emit_eq, withoutRecord_eq]) (by simp [journalDraft_eq, leftTask, recordEnd_eq, emit_eq, withoutRecord_eq])
      (by simp [journalDraft_eq, leftTask, recordEnd_eq, emit_eq, withoutRecord_eq]) (by simp [journalDraft_eq, leftTask, recordEnd_eq, emit_eq, withoutRecord_eq])
  have written := leftTask_written (occurrence := begunTask u f d σ) (out := out) landed.midway.toWritten
  have compactB : Compact b := by
    have := openedTask_compact at_.compact u f d σ type_
    obtain ⟨_, _, rfl⟩ := writeOutputs_shape wrote
    exact this.congr rfl rfl rfl rfl rfl
  have compactE : Compact (leftTask (begunTask u f d σ) out b) :=
    recordEnd_compact (emit_compact (withoutRecord_compact compactB _) _ _) _ _
  unfold wokenEnded at ended
  rw [offeredNone, List.drop_zero, left.2.1] at ended
  cases offered : offerWrites ctx b.writes (journalDraft u (.arrive f) (some d) σ (leftTask (begunTask u f d σ) out b)) with
  | error e => rw [offered] at ended; cases ended
  | ok x =>
    rw [offered] at ended
    have recorded := offerWrites_records edge wellLeft third offered
    have kin := (offered_shape offered).1
    have compactX := offerWrites_compact (journalDraft_compact compactE _ _ _ _) offered
    have shape : ∀ signals, endedWith u (.arrive f) (some d) σ (leftTask (begunTask u f d σ) out b) x.openItems x.reachIn x.reporting signals =
        { (({ x with batchSignals := signals } : State).queueBatch u) with issuing := .ofRoot .seed, issueNext := 0 } := fun signals => by
      unfold endedWith
      conv => rhs; rw [kin.rest]
    obtain rfl := (Except.ok.inj ended).symm.trans (shape _)
    have xWritten : x.batchIntents = [] ∧ x.draft = {} ∧ x.writes = [] := by rw [kin.rest]; simp [journalDraft_eq, written.intents]
    exact
      { formed, between
        compact := by
          refine (queueBatch_compact (s := { x with batchSignals := x.batchSignals ++ (releases ctx b.writes (leftTask (begunTask u f d σ) out b)).map (.release ·.id) })
            ?_ u fun _ => none).congr rfl rfl rfl rfl rfl
          exact compactX.congr rfl rfl rfl rfl rfl
        quiet := rfl
        running := by simp [runningOf, queueBatch_grouped_eq, xWritten.1, xWritten.2.1, xWritten.2.2]
        bound := by
          have : VarsBound x := (landed.midway.sound.bound).frame (by rw [kin.rest]; simp [journalDraft_eq, leftTask, recordEnd_eq, emit_eq, withoutRecord_eq])
            (by rw [kin.rest]; simp [journalDraft_eq, leftTask, recordEnd_eq, emit_eq, withoutRecord_eq])
          exact this.frame (by simp [queueBatch_grouped_eq]) (by simp [queueBatch_grouped_eq])
        recorded := Awaited.nil.mp ((Awaited.nil.mpr recorded).still (by simp [queueBatch_grouped_eq]) (by simp [queueBatch_grouped_eq])
          (by simp [queueBatch_grouped_eq]) (by simp [queueBatch_grouped_eq]) (by simp [queueBatch_grouped_eq])) }

end Kept

/-! ## What the law keeps apart -/

section Law

variable {ctx : Ctx}

/-- The context reads an Event Sub-Process's start, and whether it interrupts, as the law does. -/
structure ReadsStarts (ctx : Ctx) : Prop where
  start : ∀ payload : ScopePayload, (ctx.eventStart payload).map (·.1) = payload.kind.start?
  interrupts : ∀ element header payload subscription, element.scope? = some (header, payload) → ctx.eventStart payload = some (subscription, true) →
    Laws.Flow.Interrupts element

/-- An identifier names one element or one boundary, as admission requires. -/
structure IdsApart (program : Program) : Prop where
  element : ∀ element ∈ program.elements, program.element? element.header.id = some element
  boundary : ∀ id element, program.element? id = some element → program.boundary? id = none

theorem either {α : Type} {a b : Option α} {x : α} (found : (a <|> b) = some x) : a = some x ∨ b = some x := by
  cases a <;> simp_all

/-- A condition an element waits for is a subscription's some visit resumes. -/
theorem conditioned_catching (starts : ReadsStarts ctx) {id : ElementId}
    {trigger : ConditionTrigger} (conditioned : conditionOf? ctx id = some trigger) :
    ∃ visit subscription, Laws.Flow.ProgramCatching ctx.program Laws.Flow.Conditional visit ∧ Laws.Flow.visitSubscription visit = some subscription ∧
      subscription.trigger.condition? = some trigger := by
  obtain ⟨subscription, found, condition⟩ := Option.bind_eq_some_iff.mp (show (subscription? ctx id).bind (·.trigger.condition?) = some trigger from conditioned)
  have picks : Laws.Flow.Conditional subscription := by unfold Laws.Flow.Conditional; rw [condition]; rfl
  unfold subscription? at found
  split at found
  · rename_i host boundary at_
    cases found
    obtain ⟨member, envelope, has, inside, _⟩ := Laws.IL.boundary?_declared at_
    exact ⟨.fires boundary, _, ⟨host, member, .attached has inside picks⟩, rfl, condition⟩
  · dsimp only at found
    rcases either found with caught | started
    · obtain ⟨⟨header, payload⟩, event, caught⟩ := Option.bind_eq_some_iff.mp caught
      obtain ⟨element, at_, event⟩ := Option.bind_eq_some_iff.mp event
      exact ⟨.completes element, _, ⟨element, Laws.IL.element?_mem at_, .caught event caught picks⟩, by simp [Laws.Flow.visitSubscription, event, caught], condition⟩
    · obtain ⟨⟨header, payload⟩, scope, started⟩ := Option.bind_eq_some_iff.mp started
      obtain ⟨element, at_, scope⟩ := Option.bind_eq_some_iff.mp scope
      obtain ⟨_, _, at_⟩ := Option.bind_eq_some_iff.mp at_
      rw [starts.start] at started
      exact ⟨.enters element, _, ⟨element, Laws.IL.element?_mem at_, .started ⟨header, payload, scope, started⟩ picks⟩, by simp [Laws.Flow.visitSubscription, scope, started], condition⟩

/-- What a unit that runs through a Task accounts for of its outputs. -/
theorem run_outputs {program : Program} {header : Header} {payload : ActivityPayload} {outputs : List Mapping} (same : payload.envelope.outputs = outputs) :
    (∀ name, Holds (targetsOf outputs) name → Holds (Laws.Flow.runFootprint program (.activity header payload)).writes name) ∧
      ∀ name, Holds (mappingReads outputs) name → Holds (Laws.Flow.runFootprint program (.activity header payload)).reads name := by
  refine ⟨fun name held => ?_, fun name held => ?_⟩
  · refine Laws.IL.NameSet.union_holds (.inl ?_)
    rcases held with all | named
    · cases all
    · refine .inr (List.mem_append_left _ ?_)
      simpa [Laws.IL.envelope?_activity, same, targetsOf] using named
  · refine Laws.IL.NameSet.union_holds (.inl (Laws.IL.NameSet.union_holds (.inr ?_)))
    simpa [Laws.IL.envelope?_activity, same, Holds] using held

/-- **The admission law keeps two concurrent writers' names apart**: what one writes the other neither reads nor writes, and no
open Conditional reads a name of each. -/
theorem writers_names (edge : ctx.program.options.conditionalRetrigger = .edge) (unfiltered : Unfiltered ctx)
    (starts : ReadsStarts ctx) (law : Laws.Flow.Apart ctx.program)
    {mechanism : QueuingMechanism} {unit unit' : Laws.Flow.WorkUnit}
    (concurrent : Laws.Flow.Concurrent ctx.program mechanism (unit.account ctx.program) (unit'.account ctx.program))
    {header header' : Header} {payload payload' : ActivityPayload} {outputs outputs' : List Mapping}
    (same : payload.envelope.outputs = outputs) (same' : payload'.envelope.outputs = outputs')
    {chain chain' : List ElementId} (walked : Laws.Flow.Walked ctx.program unit (.enters (.activity header payload)) chain)
    (runs : ¬ Laws.Flow.Stops unit.walk (.activity header payload)) (walked' : Laws.Flow.Walked ctx.program unit' (.enters (.activity header' payload')) chain')
    (runs' : ¬ Laws.Flow.Stops unit'.walk (.activity header' payload')) :
    (∀ name, Holds (targetsOf outputs) name → ¬ Holds (mappingReads outputs') name ∧ ¬ Holds (targetsOf outputs') name) ∧
      (∀ name, Holds (targetsOf outputs') name → ¬ Holds (mappingReads outputs) name) ∧
      ∀ e, woken ctx (targetsOf outputs) e = true → woken ctx (targetsOf outputs') e = true → False := by
  have unraced := (law.1 mechanism (Laws.Flow.mechanism_mem_all mechanism) _ _ concurrent).1
  obtain ⟨writes, reads⟩ := run_outputs (program := ctx.program) (header := header) same
  obtain ⟨writes', reads'⟩ := run_outputs (program := ctx.program) (header := header') same'
  have own : (unit.account ctx.program).footprint (Laws.Flow.runFootprint ctx.program (.activity header payload)) :=
    ⟨_, _, walked, .inl (.inr ⟨runs, rfl⟩)⟩
  have other : (unit'.account ctx.program).footprint (Laws.Flow.runFootprint ctx.program (.activity header' payload')) :=
    ⟨_, _, walked', .inl (.inr ⟨runs', rfl⟩)⟩
  have quiet : (Laws.Flow.runFootprint ctx.program (.activity header payload)).races (Laws.Flow.runFootprint ctx.program (.activity header' payload')) = false := by
    cases raced : (Laws.Flow.runFootprint ctx.program (.activity header payload)).races (Laws.Flow.runFootprint ctx.program (.activity header' payload')) with
    | false => rfl
    | true => exact absurd ⟨_, _, own, other, raced⟩ unraced
  unfold Footprint.races at quiet
  obtain ⟨forward, backward⟩ := Bool.or_eq_false_iff.mp quiet
  refine ⟨fun name held => ⟨fun read => ?_, fun write => ?_⟩, fun name held read => ?_, fun e one two => ?_⟩
  · rw [Laws.IL.NameSet.meets_of_holds (writes name held) (Laws.IL.NameSet.union_holds (.inl (reads' name read)))] at forward; cases forward
  · rw [Laws.IL.NameSet.meets_of_holds (writes name held) (Laws.IL.NameSet.union_holds (.inr (writes' name write)))] at forward; cases forward
  · rw [Laws.IL.NameSet.meets_of_holds (writes' name held) (reads name read)] at backward; cases backward
  · unfold woken at one two
    cases conditioned : conditionOf? ctx e with
    | none => rw [conditioned] at one; cases one
    | some trigger =>
      rw [conditioned, Option.any_some] at one two
      obtain ⟨visit, subscription, catching, resumes, condition⟩ := conditioned_catching starts conditioned
      refine unraced ⟨{ reads := expressionReads trigger.condition }, _, ⟨_, _, walked, .inr ⟨_, .inr ⟨_, visit, subscription, trigger,
        .inr ⟨runs, rfl⟩, catching, ⟨subscription, trigger, resumes, condition, fun name filter => ?_, .inr ?_⟩, resumes, condition, rfl⟩, rfl⟩⟩, other, ?_⟩
      · rw [(unfiltered e trigger conditioned).1] at filter; cases filter
      · exact Laws.IL.NameSet.meets_mono (fun all => by cases all) writes one
      · unfold Footprint.races
        refine Bool.or_eq_true_iff.mpr (.inr ?_)
        rw [Laws.IL.NameSet.meets_comm]
        exact Laws.IL.NameSet.meets_mono (fun all => by cases all) writes' two

/-- A unit that writes reaches every Conditional's resumption, so a condition one of those resumptions ends is read by it: no
unit concurrent with it writes a name that condition reads. -/
theorem lifetime_unwoken (edge : ctx.program.options.conditionalRetrigger = .edge) {left right : Laws.Flow.WorkUnit} {written : NameSet}
    (unraced : ¬ Laws.Flow.Races (left.account ctx.program) (right.account ctx.program))
    (writes : ∃ found, (left.account ctx.program).footprint found ∧ (∀ name, Holds written name → Holds found.writes name)) (some_ : written.all = false)
    {visit : Laws.Flow.Visit} {trigger : ConditionTrigger} (walked : Laws.Flow.Walked ctx.program right visit [])
    (ends : Laws.Flow.Lifetime ctx.program right.walk [] visit (conditionNames ctx.program.options.conditionalRetrigger false trigger)) :
    (expressionReads trigger.condition).meets written = false := by
  cases met : (expressionReads trigger.condition).meets written with
  | false => rfl
  | true =>
    obtain ⟨found, own, covers⟩ := writes
    rw [edge] at ends
    refine absurd ⟨found, { reads := expressionReads trigger.condition }, own, ⟨_, _, walked, .inr ⟨_, .inl ends, rfl⟩⟩, Laws.IL.races_symm ?_⟩ unraced
    unfold Footprint.races
    refine Bool.or_eq_true_iff.mpr (.inr ?_)
    rw [Laws.IL.NameSet.meets_comm]
    exact Laws.IL.NameSet.meets_mono (fun all => by rw [some_] at all; cases all) covers met

/-- **No open Conditional a writer wakes beside a concurrent writer withdraws anything when it fires**: an interrupting one ends a
subscription to the names it reads, which the other writer may cause. -/
theorem quiet_of_lifetime (starts : ReadsStarts ctx) (ids : IdsApart ctx.program) (il : Laws.IL.ILNested ctx.program) {names : NameSet} {walk : Laws.Flow.Walk}
    (unwoken : ∀ visit trigger, Laws.Flow.ProgramCatching ctx.program Laws.Flow.Conditional visit →
      Laws.Flow.Lifetime ctx.program walk [] visit (conditionNames ctx.program.options.conditionalRetrigger false trigger) →
      (expressionReads trigger.condition).meets names = false) {s : State} (formed : WellFormed ctx.program s)
    (item : OpenItem) (asked : AskedIn (woken ctx names) s item) : withdrawal ctx item = none := by
  obtain ⟨wakes, k, was, found, seat⟩ := asked
  have fits := (formed.sited was (mem_itemList.mpr ⟨k, found⟩)).2.2.2
  rw [seat.site, seat.element] at fits
  unfold woken at wakes
  cases conditioned : conditionOf? ctx item.element with
  | none => rw [conditioned] at wakes; cases wakes
  | some trigger =>
  rw [conditioned, Option.any_some] at wakes
  have never : ∀ visit, Laws.Flow.ProgramCatching ctx.program Laws.Flow.Conditional visit →
      ¬ Laws.Flow.Lifetime ctx.program walk [] visit (conditionNames ctx.program.options.conditionalRetrigger false trigger) := fun visit catching ends => by
    rw [unwoken visit trigger catching ends] at wakes; cases wakes
  obtain ⟨subscription, opened, condition⟩ := Option.bind_eq_some_iff.mp (show (subscription? ctx item.element).bind (·.trigger.condition?) = some trigger from conditioned)
  have picks : Laws.Flow.Conditional subscription := by unfold Laws.Flow.Conditional; rw [condition]; rfl
  have catches : Laws.State.Declares ctx.program .wait item.element → False := fun declares => by
    obtain ⟨caught, resumed⟩ := Option.isSome_iff_exists.mp declares
    obtain ⟨⟨header, payload⟩, event, resumed⟩ := Option.bind_eq_some_iff.mp resumed
    obtain ⟨element, at_, event⟩ := Option.bind_eq_some_iff.mp event
    have : caught = subscription := by
      unfold subscription? at opened
      rw [ids.boundary _ _ at_] at opened
      simpa [at_, event, resumed] using opened
    subst this
    exact never (.completes element) ⟨element, Laws.IL.element?_mem at_, .caught event resumed picks⟩ (.completes (.caught event resumed) condition)
  unfold withdrawal
  cases site : item.site with
  | boundary host =>
    dsimp only
    cases at_ : ctx.program.boundary? item.element with
    | none => rfl
    | some pair =>
      obtain ⟨holder, boundary⟩ := pair
      dsimp only
      by_cases interrupting : boundary.interrupting = true
      · exfalso
        obtain ⟨member, envelope, has, inside, named⟩ := Laws.IL.boundary?_declared at_
        have : boundary.subscription = subscription := by
          unfold subscription? at opened; rw [at_] at opened; exact Option.some.inj opened
        subst this
        exact never (.fires boundary) ⟨holder, member, .attached has inside picks⟩
          (.removes (region := { source := holder.header.id, root := some holder.header.id, inclusive := true }) ⟨interrupting, holder, boundary, named ▸ at_, rfl⟩
            (.removes (.host rfl rfl (ids.element _ member))) (ids.element _ member) (.inl ⟨envelope, boundary, has, inside, rfl⟩) condition)
      · rw [if_neg interrupting]
  | arm gateway => rw [site] at fits; exact (catches fits.2).elim
  | start =>
    dsimp only
    split
    · rename_i interrupting
      exfalso
      have interrupting := beq_iff_eq.mp interrupting
      obtain ⟨⟨header, payload⟩, inner_, started⟩ := Option.bind_eq_some_iff.mp interrupting
      obtain ⟨esp, at_, inner_⟩ := Option.bind_eq_some_iff.mp inner_
      obtain ⟨parent, above, at_⟩ := Option.bind_eq_some_iff.mp at_
      obtain ⟨⟨subscription', flag⟩, started, rfl⟩ := Option.map_eq_some_iff.mp started
      obtain ⟨begins, startAt, above⟩ := Option.bind_eq_some_iff.mp above
      obtain ⟨first, at₀, startAt⟩ := Option.bind_eq_some_iff.mp startAt
      have : subscription' = subscription := by
        unfold subscription? at opened
        rw [ids.boundary _ _ at₀] at opened
        rcases either opened with caught | begun
        · exfalso
          obtain ⟨⟨_, _⟩, event, caught⟩ := Option.bind_eq_some_iff.mp caught
          exact catches (by simp only [Laws.State.Declares, event, Option.bind_some, caught, Option.isSome_some])
        · simpa [at₀, startAt, above, at_, inner_, started] using begun
      subst this
      have kind : Laws.Flow.EventSubProcessStart esp subscription' := ⟨header, payload, inner_, by rw [← starts.start, started]; rfl⟩
      have self := Laws.IL.element?_self at_
      refine never (.enters esp) ⟨esp, Laws.IL.element?_mem at_, .started kind picks⟩
        (.removes (region := { source := esp.header.id, root := esp.header.parent, inclusive := false })
          (.inl ⟨.inl (starts.interrupts _ _ _ _ inner_ started), rfl⟩) (.removes ?_) self (.inr (.inr kind)) condition)
      cases outer : esp.header.parent with
      | none => exact .level rfl self self rfl
      | some root =>
        obtain ⟨scope, stands, _⟩ := il.parentsScoped _ _ _ self outer
        exact .inside rfl self stands (.parent self outer)
    · rfl
  | wait => rfl
  | job => rfl
  | staged => rfl
  | timeout => rfl

/-- What a concurrent pair of writers owes `quiet_of_lifetime`, for the first. -/
theorem writers_quiet (edge : ctx.program.options.conditionalRetrigger = .edge) (starts : ReadsStarts ctx) (ids : IdsApart ctx.program)
    (il : Laws.IL.ILNested ctx.program) {unit unit' : Laws.Flow.WorkUnit} (unraced : ¬ Laws.Flow.Races (unit.account ctx.program) (unit'.account ctx.program))
    {header header' : Header} {payload payload' : ActivityPayload} {outputs outputs' : List Mapping}
    (same : payload.envelope.outputs = outputs) (some_ : outputs' ≠ []) (same' : payload'.envelope.outputs = outputs')
    {chain chain' : List ElementId} (walked : Laws.Flow.Walked ctx.program unit (.enters (.activity header payload)) chain)
    (runs : ¬ Laws.Flow.Stops unit.walk (.activity header payload)) (walked' : Laws.Flow.Walked ctx.program unit' (.enters (.activity header' payload')) chain')
    (runs' : ¬ Laws.Flow.Stops unit'.walk (.activity header' payload')) {s : State} (formed : WellFormed ctx.program s) (item : OpenItem)
    (asked : AskedIn (woken ctx (targetsOf outputs)) s item) : withdrawal ctx item = none := by
  refine quiet_of_lifetime (walk := unit'.walk) starts ids il (fun visit trigger catching ends => ?_) formed item asked
  refine lifetime_unwoken edge unraced ⟨_, ⟨_, _, walked, .inl (.inr ⟨runs, rfl⟩)⟩, (run_outputs same).1⟩ rfl (.arms walked' (.inl (.inr ⟨runs', rfl⟩)) ?_ catching) ends
  cases outputs' with
  | nil => exact absurd rfl some_
  | cons mapping rest =>
    rcases (run_outputs (program := ctx.program) (header := header') same').1 mapping.target (.inr (List.mem_map_of_mem (.head _))) with all | named
    · exact .inr all
    · exact .inl (List.ne_nil_of_mem named)

end Law

/-! ## The pair -/

/-- **Two writing Tasks that begin concurrently and each wake open Conditionals commute, from the admission law.** Neither program
nor state need be free of conditions: every open Conditional is offered both writes in either order, and each fires under the key of
the unit that wrote a name it reads. -/
theorem waker_waker_commute {ctx : Ctx} [Std.TransCmp ctx.issuerOrder] (edge : ctx.program.options.conditionalRetrigger = .edge)
    (declared : Declared ctx) (unfiltered : Unfiltered ctx) (starts : ReadsStarts ctx) (ids : IdsApart ctx.program) (il : Laws.IL.ILNested ctx.program)
    (law : Laws.Flow.Apart ctx.program) (unmarked : Unmarked ctx.program) {mechanism : QueuingMechanism} {unit unit' : Laws.Flow.WorkUnit}
    (concurrent : Laws.Flow.Concurrent ctx.program mechanism (unit.account ctx.program) (unit'.account ctx.program))
    {f g : FlowId} {σ τ : ScopeOccurrenceId} {d e : ElementId} {outputs outputs' : List Mapping} {out out' : FlowId}
    (plain : PlainWriter ctx f d outputs out) (plain' : PlainWriter ctx g e outputs' out')
    {header header' : Header} {payload payload' : ActivityPayload} (found : ctx.program.element? d = some (.activity header payload))
    (found' : ctx.program.element? e = some (.activity header' payload'))
    {chain chain' : List ElementId} (walked : Laws.Flow.Walked ctx.program unit (.enters (.activity header payload)) chain)
    (runs : ¬ Laws.Flow.Stops unit.walk (.activity header payload)) (walked' : Laws.Flow.Walked ctx.program unit' (.enters (.activity header' payload')) chain')
    (runs' : ¬ Laws.Flow.Stops unit'.walk (.activity header' payload'))
    {typeD typeE : String} (typedD : ctx.program.sourceType? d = some typeD) (typedE : ctx.program.sourceType? e = some typeE)
    {s t t' : State} (at_ : Current ctx s) {p q : UnitKey} {i j : Nat} (distinct : p.tokenUnit i ≠ q.tokenUnit j)
    (queued : s.queuedTokens[p.tokenUnit i]? = some (.flow f σ)) (queued' : s.queuedTokens[q.tokenUnit j]? = some (.flow g τ))
    (ran : tokenUnit Registry.hooks ctx (p.tokenUnit i) (.flow f σ) s = .ok t) (ran' : tokenUnit Registry.hooks ctx (q.tokenUnit j) (.flow g τ) s = .ok t') :
    ∃ x, tokenUnit Registry.hooks ctx (q.tokenUnit j) (.flow g τ) t = .ok x ∧ tokenUnit Registry.hooks ctx (p.tokenUnit i) (.flow f σ) t' = .ok x ∧
      Current ctx x := by
  obtain ⟨fresh, unseeded⟩ := ran_fresh ran
  obtain ⟨fresh', unseeded'⟩ := ran_fresh ran'
  have idle : s.issuing = .ofRoot .seed := congrArg Prod.fst at_.running
  have unrelated := queued_unrelated at_.formed distinct queued queued' ⟨fresh, unseeded⟩ ⟨fresh', unseeded'⟩
  have back := queued_unrelated at_.formed (Ne.symm distinct) queued' queued ⟨fresh', unseeded'⟩ ⟨fresh, unseeded⟩
  have newU := untabled_of at_.formed idle fresh unseeded
  have newV := untabled_of at_.formed idle fresh' unseeded'
  have standsU := queued_stands at_.formed queued
  have standsV := queued_stands at_.formed queued'
  have outs : payload.envelope.outputs = outputs := by
    obtain ⟨_, _, element, _, _, same, _⟩ := plain.found; rw [found] at element; cases element; exact same
  have outs' : payload'.envelope.outputs = outputs' := by
    obtain ⟨_, _, element, _, _, same, _⟩ := plain'.found; rw [found'] at element; cases element; exact same
  obtain ⟨forward, backward, conditions⟩ := writers_names edge unfiltered starts law concurrent outs outs' walked runs walked' runs'
  have unraced := (law.1 mechanism (Laws.Flow.mechanism_mem_all mechanism) _ _ concurrent).1
  have localF := waker_local edge declared unmarked unseeded (absorbs_token ctx p i) plain typedD
    (s := s) (writers_quiet edge starts ids il unraced outs plain'.writes outs' walked runs walked' runs' at_.formed) { toCurrent := at_, fresh, queued }
  have localG := waker_local edge declared unmarked unseeded' (absorbs_token ctx q j) plain' typedE
    (s := s) (writers_quiet edge starts ids il
    (fun ⟨one, two, own, other, races⟩ => unraced ⟨two, one, other, own, Laws.IL.races_symm races⟩) outs' plain.writes outs walked' runs' walked runs at_.formed)
    { toCurrent := at_, fresh := fresh', queued := queued' }
  have apart : ∀ c, WakerWrites ctx (p.tokenUnit i) σ outputs s c → c ≠ .running → ¬ WakerReads ctx (q.tokenUnit j) τ outputs' s c := fun c writes moving =>
    wakers_apart at_.formed unrelated newU newV standsU standsV (fun name held => (forward name held).1) (fun name held => (forward name held).2) conditions writes moving
  have apart' : ∀ c, WakerWrites ctx (q.tokenUnit j) τ outputs' s c → c ≠ .running → ¬ WakerReads ctx (p.tokenUnit i) σ outputs s c := fun c writes moving =>
    wakers_apart at_.formed back newV newU standsV standsU backward (fun name held written => (forward name written).2 held) (fun e one two => conditions e two one) writes moving
  have atT := waker_current edge unfiltered unmarked (absorbs_token ctx p i) plain typedD at_ queued ran
  have atU := waker_current edge unfiltered unmarked (absorbs_token ctx q j) plain' typedE at_ queued' ran'
  -- Each unit's token still stands queued after the other ran.
  have still : t.queuedTokens[q.tokenUnit j]? = some (.flow g τ) := by
    obtain ⟨_, _, cells⟩ := localF s at_ (fun c _ => .refl c s) t () (lift_ok.mpr ran)
    have := ((cells (.token (q.tokenUnit j))).2 fun writes => apart _ writes (by simp) (.writer (.own .taken))).1
    simpa only [Cell.Agree, queued'] using this
  have still' : t'.queuedTokens[p.tokenUnit i]? = some (.flow f σ) := by
    obtain ⟨_, _, cells⟩ := localG s at_ (fun c _ => .refl c s) t' () (lift_ok.mpr ran')
    have := ((cells (.token (p.tokenUnit i))).2 fun writes => apart' _ writes (by simp) (.writer (.own .taken))).1
    simpa only [Cell.Agree, queued] using this
  obtain ⟨x, one, two⟩ := units_commute_at (program := ctx.program) (a := ()) (b := ()) (fun _ at_ => at_.toRested) localF localG at_ atT atU
    (fun x _ ran => waker_current edge unfiltered unmarked (absorbs_token ctx q j) plain' typedE atT still (lift_ok.mp ran))
    (fun x _ ran => waker_current edge unfiltered unmarked (absorbs_token ctx p i) plain typedD atU still' (lift_ok.mp ran))
    (lift_ok.mpr ran) (lift_ok.mpr ran')
    (fun c writes moving => ⟨apart c writes moving, fun keyed writes' => apart c writes moving (waker_covers c writes' keyed)⟩) apart'
  exact ⟨x, lift_ok.mp one, lift_ok.mp two, waker_current edge unfiltered unmarked (absorbs_token ctx q j) plain' typedE atT still (lift_ok.mp one)⟩

end Kernel.Proofs.Concurrency.Equal
