module

public import Closers
public import Tells
import all Closers
import all Tells
import all Tallied
import all Writes
import all Strangers
import all Siblings
import all Passes
import all Counts
import all Settles
import all Removes
import all Works
import all Cancels
import all Crosses
import all Fired
import all Signalled
import all Stages
import all Unit
import all Leaves
import all Mixed
import all Lineage
import all EqualWrite
import all EqualNames
import all Kernel.State
import all Kernel.State.Items
import all Kernel.State.Wait
import all Kernel.State.Token
import all Kernel.State.Removal
import all Kernel.State.Busy
import all Kernel.State.Draft
import all Kernel.Hooks
import all Kernel.IL.Types
import all Kernel.Step
import all Kernel.Step.Begin
import all Kernel.Step.Stale
import all Kernel.Step.Outputs
import all Kernel.Step.Release
import all Kernel.Registry
import all Kernel.Feature.Flow
import all Kernel.Feature.Data
import all Kernel.Feature.Compensation
import all Kernel.Feature.Subscriptions
import all Kernel.Laws.Step
import all Kernel.Step.Finish
import all Kernel.State.Tree
import all Kernel.Feature.Scopes
import all Kernel.Laws.Hooks

/-! # Spike (K5b, third pilot): the cells of the idle check that completes a Sub-Process with outputs -/

@[expose] public section

namespace K5bClosers

open Kernel Kernel.Step Kernel.Feature.Flow Kernel.Proofs.Concurrency.Equal K5bOffered K5bUnit K5bTallied
open Kernel.Laws.State hiding ordered HangsOn Fired
open Kernel.State (atOrBelow below)
open K5bCancels (cancelArea cancelCells cancel_covers without_runs Gone Departed)
open K5bBegins (runs_answer)
open K5bWipes (WipeWrites WipeReads)
open K5bSignalled (Rim Brim Filled)
open K5bWrites (targets held_targets)
open K5bAccuracy (Wired)

local instance waitsScribes : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t u m : State} {v w : UnitKey} {x : ScopeOccurrenceId} {entry : ScopeOccurrence} {o : Occurrence} {header : Header} {payload : ScopePayload} {type_ : String}
  {writes : List (String × Value)} {flows : List FlowId} {ref : OccurrenceKey}

/-- What the unit leaves by: its own key's cells, the record of the Sub-Process, and what stands of its scope occurrence. -/
inductive Leaving (v : UnitKey) (id : OccurrenceId) (ref : OccurrenceKey) (x : ScopeOccurrenceId) : Cell → Prop where
  | brim {c} : Brim v c → Leaving v id ref x c
  | reported : Leaving v id ref x (.parkedBy v)
  | record : Leaving v id ref x (.record id)
  | itemOrdinal : Leaving v id ref x (.itemOrdinal id)
  | endRaised : Leaving v id ref x (.endRaised id)
  | ref : Leaving v id ref x (.ref ref)
  | attached : Leaving v id ref x (.attached id)
  | owners : Leaving v id ref x (.owners id)
  | inner {c} : Kept x c → Leaving v id ref x c

/-- What names it, around its scope occurrence. -/
inductive Naming (x : ScopeOccurrenceId) : Cell → Prop where
  | instanceId : Naming x .instanceId
  | scope {z} : Above x z → Naming x (.scope z)

/-- **What the unit touches**: what it leaves by, what names it, and what writing its outputs asks and changes. -/
def closerCells (v : UnitKey) (o : Occurrence) (x : ScopeOccurrenceId) (writes : List (String × Value)) (s : State) : Kernel.Proofs.Concurrency.Equal.Footprint where
  reads c := Leaving v o.id (key s o) x c ∨ Naming x c ∨ NameReads o.scope (targets writes) s c
  writes c := Leaving v o.id (key s o) x c ∨ NameWrites o.scope (targets writes) c

theorem closer_covers (c : Cell) (written : (closerCells v o x writes s).writes c) (_ : ¬ c.Scan) : (closerCells v o x writes s).reads c :=
  written.imp id fun written => .inr written.read

/-- The states the unit runs in, `s` being the one its cells are named at. -/
structure At (ctx : Ctx) (v : UnitKey) (x : ScopeOccurrenceId) (entry : ScopeOccurrence) (o : Occurrence) (s u : State) : Prop where
  closes : Closes ctx v x entry o u
  seat : u.scopeMap[x]? = s.scopeMap[x]?

theorem Closes.around (closes : Closes ctx v x entry o s) : Above x o.scope := by
  obtain ⟨entry', found, owns, _⟩ := closes.bare.entry
  have seat : o.id.scope = o.scope := closes.rest.formed.owned.occurrenceKeys _ (mem_occurrenceList.mpr ⟨_, closes.idles.record⟩)
  exact seat ▸ K5bGeneral.owner_around closes.rest.formed found owns

theorem Closes.region (closes : Closes ctx v x entry o s) : ∀ y ∈ s.owners.getD o.id ∅, y = x := fun y inside => by
  have owned := closes.idles.owned
  rw [K5bWipes.owned_ids closes.rest.formed] at owned
  have := Std.ExtTreeMap.mem_keys.mpr inside
  rw [owned] at this; simpa using this

theorem Closes.waits (closes : Closes ctx v x entry o s) (key : ItemKey) (item : OpenItem) (found : s.openItems[key]? = some item) : key.occurrence ≠ o.id ∧ item.attachedTo ≠ some o.id := by
  have one := closes.idles.bare item (mem_itemList.mpr ⟨key, found⟩)
  have keyed := closes.rest.formed.distinct.items key item found
  exact ⟨fun same => one.1 (by rw [keyed]; exact same), one.2⟩

/-! ## The state its removal starts in -/

/-- A state between: `m` is what writing left of a state the unit starts from. -/
structure Wet (ctx : Ctx) (v : UnitKey) (x : ScopeOccurrenceId) (entry : ScopeOccurrence) (o : Occurrence) (writes : List (String × Value)) (ref : OccurrenceKey) (s : State) (m : State) : Prop where
  from_ : ∃ u, At ctx v x entry o s u ∧ wrote ctx o writes ref (begins v u) = .ok m

structure Dry (v : UnitKey) (x : ScopeOccurrenceId) (o : Occurrence) (s m : State) : Prop where
  bare : Bare x (some o.id) m
  region : ∀ y ∈ m.owners.getD o.id ∅, y = x
  waits : ∀ (key : ItemKey) item, m.openItems[key]? = some item → key.occurrence ≠ o.id ∧ item.attachedTo ≠ some o.id
  record : m.occurrenceMap[o.id]? = some o
  indexed : Indexed m
  issuing : m.issuing = v
  seat : m.scopeMap[x]? = s.scopeMap[x]?
  signals : m.batchSignals = []
  tokens : m.batchTokens = []
  intents : m.batchIntents = []
  around : Above x o.scope

theorem Wet.dry (wet : Wet ctx v x entry o writes ref s m) : Dry v x o s m := by
  obtain ⟨u, at_, ran⟩ := wet.from_
  obtain ⟨variables, events, facts, rfl⟩ := (wrote_penned ran).same
  have bare := at_.closes.bare
  have indexed := Indexed.of at_.closes.rest.formed
  have run := at_.closes.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  exact ⟨⟨bare.1, bare.2, bare.3, bare.4, bare.5, bare.6, bare.7, bare.8, bare.9, bare.10, bare.11⟩, at_.closes.region, at_.closes.waits, at_.closes.idles.record,
    ⟨⟨indexed.ready.1, indexed.ready.2, indexed.ready.3, indexed.ready.4, indexed.ready.5, indexed.ready.6⟩, indexed.tokens, indexed.records, indexed.holders⟩, rfl, at_.seat, run.2.2.2.1, run.2.2.1, run.2.2.2.2.1, at_.closes.around⟩

/-- The key it is named by there. -/
theorem Wet.key (wet : Wet ctx v x entry o writes ref s m) (one : ∀ u, At ctx v x entry o s u → key u o = ref) : key m o = ref := by
  obtain ⟨u, at_, ran⟩ := wet.from_
  obtain ⟨variables, events, facts, rfl⟩ := (wrote_penned ran).same
  rw [← one u at_]
  exact key_congr (instanceOf_seen (base := o.scope) (fun c chain => by cases chain; rfl) rfl)

/-- Its removal writes what it leaves by alone. -/
theorem Dry.lost (dry : Dry v x o s m) (named : key m o = ref) {c : Cell} (written : (cancelCells o.id x o m).writes c) : Leaving v o.id ref x c := by
  have owned : ∀ {id}, some o.id = some id → Cell.owners id = Cell.owners o.id := fun same => by cases same; rfl
  have issuing := dry.issuing
  cases written with
  | withdrawn written =>
    cases written with
    | running => exact .brim (.rim .running)
    | idled => rw [issuing]; exact .brim (.rim .idled)
    | item found closes | itemsWhere found closes _ | attached found closes _ =>
      rcases closes with own | ⟨x, inside, within⟩
      · exact absurd own (dry.waits _ _ found).1
      · cases dry.region _ inside; exact absurd within (dry.bare.items _ _ found)
    | hosted host disarms =>
      cases host
      cases disarms with
      | idled => rw [issuing]; exact .brim (.rim .idled)
      | attached => exact .attached
      | item hung | itemsWhere hung _ | record hung | itemOrdinal hung | ref hung _ => exact absurd hung.2 (dry.waits _ _ hung.1).2
    | held inside gone =>
      cases dry.region _ inside
      cases gone with
      | held within found | scanned within found _ => exact absurd within (dry.bare.held _ _ found)
      | idled => rw [issuing]; exact .brim (.rim .idled)
  | gone gone =>
    cases gone with
    | record => exact .record
    | itemOrdinal => exact .itemOrdinal
    | endRaised => exact .endRaised
    | ref => rw [named]; exact .ref
  | leaves leaves =>
    rcases dry.bare.leaves leaves with rfl | rfl | rfl | ⟨id, same, rfl⟩ | kept
    · exact .brim (.rim .running)
    · rw [issuing]; exact .brim (.rim .idled)
    · rw [issuing]; exact .reported
    · rw [owned same]; exact .owners
    · exact .inner kept

theorem Dry.asked (dry : Dry v x o s m) (named : key m o = ref) {c : Cell} (read : (cancelCells o.id x o m).reads c) : Leaving v o.id ref x c ∨ Naming x c := by
  cases read with
  | withdrawn read =>
    cases read with
    | own written _ => exact .inl (dry.lost named (.withdrawn written))
    | hosted host disarms =>
      cases host
      cases disarms with
      | own written _ => exact .inl (dry.lost named (.withdrawn (.hosted rfl written)))
      | running => exact .inl (.brim (.rim .running))
      | chain hung _ _ => exact absurd hung.2 (dry.waits _ _ hung.1).2
      | instanceId => exact .inr .instanceId
    | asks asked => cases asked; exact .inl .owners
  | gone gone => exact .inl (dry.lost named (.gone gone))
  | leaves read =>
    cases read with
    | left leaves _ => exact .inl (dry.lost named (.leaves leaves))
    | above above => exact .inr (.scope above)
    | instanceId => exact .inr .instanceId

/-- Its record gone, its scope occurrence still holds nothing. -/
theorem Dry.forgets (dry : Dry v x o s m) : Bare x (some o.id) (m.withoutRecord o.id) := by
  have bare := dry.bare
  have less := without_less m o.id
  rw [withoutRecord_eq] at less ⊢
  exact ⟨bare.1, bare.2, fun i r found => bare.3 i r (less.records i r found), bare.4, bare.5, bare.6, bare.7, bare.8, bare.9, bare.10, bare.11⟩

theorem Dry.clears (dry : Dry v x o s m) {m' : State} (dry' : Dry v x o s m') : Clearable x (m.withoutRecord o.id) (m'.withoutRecord o.id) := by
  have indexed := dry'.indexed.forgets o.id
  have bare := dry.forgets
  have bare' := dry'.forgets
  refine ⟨indexed.ready, indexed.tokens, indexed.records, ?_, bare.same bare' ?_, indexed.holders⟩
  · obtain ⟨e, found, _⟩ := bare'.entry; rw [found]; rfl
  · rw [withoutRecord_eq, withoutRecord_eq]; exact dry'.seat.trans dry.seat.symm

/-! ## Its end -/

/-- What stands of the draft before the tokens leave. -/
structure Quieted (v : UnitKey) (t : State) : Prop where
  signals : t.batchSignals = []
  tokens : t.batchTokens = []
  intents : t.batchIntents = []
  issuing : t.issuing = v

theorem finishes_runs (quiet : Quieted v t) : Runs (Quieted v) (fun u => .ok (finishes ctx v x entry o flows ref u, ())) ⟨Brim v, Brim v⟩ t := by
  refine ⟨fun t' quiet' agree u a ran => ?_, fun _ _ _ _ failed => by cases failed⟩
  cases ran
  have run := agree _ (.rim .running)
  simp only [Cell.Agree, runningOf, Prod.mk.injEq] at run
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := run
  have report := agree _ (.rim .idled)
  have replaced : ∀ index : Nat, t'.queuedTokens[v.tokenUnit index]? = t.queuedTokens[v.tokenUnit index]? := fun index => agree _ (.token index)
  refine ⟨_, rfl, fun c => ?_⟩
  simp only [finishes, recordEnd_eq, emit_eq, K5bTallied.closing, queueBatch_grouped_eq, Laws.Step.journalDraft_eq, quiet.signals, quiet'.signals, quiet.tokens, quiet'.tokens, quiet.intents, quiet'.intents, List.isEmpty_nil, ite_true,
    List.nil_append, replaced]
  generalize (queued ctx false flows).map (Token.flow · o.scope (leaveSource o)) = tokens
  cases c
  case running => exact ⟨fun _ _ => rfl, fun h => absurd (.rim .running) h⟩
  case transition key =>
    by_cases same : v = key
    · subst same; exact ⟨fun _ _ => by simp [Cell.Agree, r7], fun h => absurd (.rim .transition) h⟩
    · exact ⟨fun h => (by cases h with | rim h => cases h; exact absurd rfl same), fun _ => by simp [Cell.Agree, Std.ExtTreeMap.getElem?_insert, same]⟩
  case token key =>
    refine ⟨fun h _ => (inserted_getElem? _ _ _).1 (agree _ h), fun unwritten => ?_⟩
    have apart : ∀ x ∈ tokens.zipIdx, v.tokenUnit x.2 ≠ key := fun x _ same => unwritten (same ▸ .token _)
    exact ⟨(inserted_getElem? (m' := t.queuedTokens) _ _ _).2 apart, (inserted_getElem? (m' := t'.queuedTokens) _ _ _).2 apart⟩
  case idled key =>
    by_cases same : v = key
    · subst same; exact ⟨fun _ _ => by simp only [Cell.Agree, quiet.issuing, quiet'.issuing]; exact idleReport_congr _ report, fun h => absurd (.rim .idled) h⟩
    · exact ⟨fun h => (by cases h with | rim h => cases h; exact absurd rfl same), fun _ => by simp only [Cell.Agree, quiet.issuing, quiet'.issuing]; exact ⟨idleReport_other _ _ same, idleReport_other _ _ same⟩⟩
  all_goals exact ⟨fun h _ => agree _ h, fun _ => ⟨rfl, rfl⟩⟩

/-! ## The unit -/

theorem closer_key (closes : Closes ctx v x entry o s) (agree : ∀ c, (closerCells v o x writes s).reads c → c.Agree s u) : key u o = key s o :=
  key_congr (instanceOf_seen (base := o.scope) (fun c chain => by cases chain with | scope above => exact agree _ (.inr (.inl (.scope (List.IsSuffix.trans above closes.around))))) (agree _ (.inr (.inl .instanceId))))

/-- The unit's removal, once it wrote, and how it ends. -/
abbrev parting {α : Type} (ctx : Ctx) (x : ScopeOccurrenceId) (o : Occurrence) (last : State → Except Failure (State × α)) : State → Except Failure (State × α) :=
  andThen (fun u => .ok (u.withoutRecord o.id, ())) fun _ => andThen (fun u => .ok (u.leaveScope ctx.positionLe x, ())) fun _ => last

abbrev removal (ctx : Ctx) (v : UnitKey) (x : ScopeOccurrenceId) (entry : ScopeOccurrence) (o : Occurrence) (flows : List FlowId) (ref : OccurrenceKey) : State → Except Failure (State × Unit) :=
  parting ctx x o fun u => .ok (finishes ctx v x entry o flows ref u, ())

theorem Dry.quieted (dry : Dry v x o s m) (le : Issue → Issue → Bool) : Quieted v ((m.withoutRecord o.id).leaveScope le x) := by
  rw [leave_erased]
  obtain ⟨signals, tokens, intents, writes, issues⟩ := K5bCancels.clear_batches (x := x) le (m.withoutRecord o.id)
  rw [withoutRecord_eq] at signals tokens intents issues ⊢
  exact ⟨signals.trans dry.signals, tokens dry.tokens, intents.trans dry.intents, issues.trans dry.issuing⟩

theorem parting_runs {α : Type} {last : State → Except Failure (State × α)} (ends : ∀ t, Quieted v t → Runs (Quieted v) last ⟨Brim v, Brim v⟩ t) (dry : Dry v x o s m) (named : key m o = key s o) :
    Runs (Dry v x o s) (parting ctx x o last) (closerCells v o x writes s) m := by
  have forgets := (without_runs (s := m) (t := m) (x := x) (o := o) (id := o.id) dry.around dry.record rfl rfl).widen (G := closerCells v o x writes s) (fun _ read => (dry.asked named read).imp id .inl)
    (fun _ written => .inl (dry.lost named written)) closer_covers
  refine Runs.next (Then := fun w => ∃ m', Dry v x o s m' ∧ w = m'.withoutRecord o.id) closer_covers (forgets.on dry (fun _ held => held.record) fun _ _ => rfl) dry (fun t _ ran => ?_) fun u t a held _ ran => by cases ran; exact ⟨u, held, rfl⟩
  cases ran
  have issuing : (m.withoutRecord o.id).issuing = v := by rw [withoutRecord_eq]; exact dry.issuing
  have mine : ∀ {c}, Leaves x (m.withoutRecord o.id) c → Leaving v o.id (key s o) x c := fun leaves => by
    rcases dry.forgets.leaves leaves with rfl | rfl | rfl | ⟨id, same, rfl⟩ | kept
    · exact .brim (.rim .running)
    · rw [issuing]; exact .brim (.rim .idled)
    · rw [issuing]; exact .reported
    · cases same; exact .owners
    · exact .inner kept
  have leaves := Runs.mk (leaveScope_local (le := ctx.positionLe) (dry.clears dry) (F := closerCells v o x writes s) closer_covers (fun _ read => by
    cases read with
    | left leaves _ => exact .inl (mine leaves)
    | above above => exact .inr (.inl (.scope above))
    | instanceId => exact .inr (.inl .instanceId)) fun _ written => .inl (mine written)) (fun _ _ _ _ failed => by cases failed)
  refine Runs.next (Then := Quieted v) closer_covers (leaves.on ⟨m, dry, rfl⟩ (fun _ ⟨_, held, same⟩ => same ▸ dry.clears held) fun _ _ => rfl) ⟨m, dry, rfl⟩ (fun t _ ran => ?_) fun u t a held _ ran => ?_
  · cases ran
    exact (ends _ (dry.quieted ctx.positionLe)).widen (fun _ read => .inl (.brim read)) (fun _ written => .inl (.brim written)) closer_covers
  · obtain ⟨m', held, rfl⟩ := held; cases ran; exact held.quieted ctx.positionLe

theorem opened_sound (rest : Rested ctx.program s) (bound : VarsBound s) : Proofs.Concurrency.Equal.Sound (begins v s) :=
  Sound.congr (.of rest.formed bound) rfl rfl

theorem opened_reads {base : ScopeOccurrenceId} {names : NameSet} : NameReads base names (begins v s) = NameReads base names s := writeCells_congr rfl rfl rfl

/-- **What the unit does until it ends runs in its cells**, writes and removal together, in success and in failure, however it ends. -/
theorem closer_through {α : Type} {last : OccurrenceKey → State → Except Failure (State × α)} (ends : ∀ ref t, Quieted v t → Runs (Quieted v) (last ref) ⟨Brim v, Brim v⟩ t) (closes : Closes ctx v x entry o s) :
    Runs (At ctx v x entry o s) (andThen (fun u => .ok (u, key u o)) fun ref => andThen (fun u => .ok (begins v u, ())) fun _ => andThen (lift (wrote ctx o writes ref)) fun _ => parting ctx x o (last ref)) (closerCells v o x writes s) s := by
  have at_ : At ctx v x entry o s s := ⟨closes, rfl⟩
  refine Runs.next (Then := At ctx v x entry o s) closer_covers (runs_answer closer_covers fun u _ agree => closer_key closes agree) at_ (fun t ref ran => ?_) fun u t _ held _ ran => by cases ran; exact held
  cases ran
  refine Runs.next (Then := fun w => ∃ u, At ctx v x entry o s u ∧ w = begins v u) closer_covers ⟨LocalAt.step closer_covers fun u _ agree => ⟨rfl, fun c => ?_⟩, fun _ _ _ _ failed => by cases failed⟩ at_ (fun t _ ran => ?_)
    fun u t _ held _ ran => by cases ran; exact ⟨u, held, rfl⟩
  · by_cases run : c = .running
    · subst run
      refine .inl ⟨.inl (.brim (.rim .running)), fun _ => ?_⟩
      have := agree _ (.inl (.brim (.rim .running)))
      simp only [Cell.Agree, runningOf, Prod.mk.injEq] at this ⊢; exact ⟨trivial, trivial, this.2.2⟩
    · exact .inr (by cases c <;> first | exact absurd rfl run | exact ⟨rfl, rfl⟩)
  · cases ran
    have writing := (K5bWrites.runs_of_local (writeOutputs_local ctx o.scope (penned_plain (key s o)) fun entry inside => held_targets.mpr (List.mem_map_of_mem inside)) (opened_sound (v := v) closes.rest closes.bound)).widen
      (G := closerCells v o x writes s) (fun c read => .inr (.inr (opened_reads (v := v) ▸ read))) (fun _ written => .inr written) closer_covers
    refine Runs.next (Then := Dry v x o s) closer_covers (writing.on ⟨s, at_, rfl⟩ (fun _ ⟨_, held, same⟩ => same ▸ opened_sound held.closes.rest held.closes.bound) fun _ _ => rfl) ⟨s, at_, rfl⟩ (fun t _ ran => ?_) fun u t a held _ ran => ?_
    · have wet : Wet ctx v x entry o writes (key s o) s t := ⟨s, at_, lift_ok.mp ran⟩
      refine parting_runs (ends _) wet.dry ?_
      obtain ⟨variables, events, facts, rfl⟩ := (wrote_penned (lift_ok.mp ran)).same
      exact key_congr (instanceOf_seen (base := o.scope) (fun c chain => by cases chain; rfl) rfl)
    · obtain ⟨u', held, rfl⟩ := held
      exact (Wet.mk ⟨u', held, lift_ok.mp ran⟩ : Wet ctx v x entry o writes (key s o) s t).dry

/-- **The whole unit runs in its cells**, where no condition hears what it writes. -/
theorem closer_held (wired : Wired ctx) (model : Model ctx o header payload type_ writes flows) (closes : Closes ctx v x entry o s) :
    Runs (At ctx v x entry o s) (lift (tally ctx v x entry)) (closerCells v o x writes s) s := by
  refine Runs.relabel (closer_through (last := fun ref u => .ok (finishes ctx v x entry o flows ref u, ())) (fun _ _ => finishes_runs) closes) ⟨closes, rfl⟩ fun u held => ?_
  obtain ⟨h, same⟩ := closer_eq (v := v) wired model held.closes.idles
  refine ⟨h, ?_⟩
  unfold lift
  rw [same]
  cases ran : wrote ctx o writes (key u o) (begins v u) <;> simp [andThen, closed, ran, bind, Except.bind, Except.map, Except.mapError]

end K5bClosers
