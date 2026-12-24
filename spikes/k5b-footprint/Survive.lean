module

public import Kinds
import all Kinds
import all Bared
import all Standing
import all Arrived
import all Hosts
import all Guarded
import all Pair
import all Unit
import all Tells
import all Batches
import all Grid
import all Strangers
import all Passes
import all Begun
import all Settles
import all Removes
import all Cancels
import all Crosses
import all Fired
import all Signalled
import all Stages
import all Unit
import all Stays
import all Mixed
import all Lineage
import all Counts
import all Exchange
import all Kernel.State
import all Kernel.State.Items
import all Kernel.State.Removal
import all Kernel.Laws.Step

/-! # Spike (K5b, second trial): survival once, not per pair

A pending unit asks two things of a state: what some cells hold, and that nothing new stands in the region it ends or beside the occurrence it
goes on with. The first is what `tells_apart` keeps from every other unit. A footprint cannot say the second, since it names only entries that
stand; `Adds` does, one short fact of the unit that runs. `Known.survives` is then one theorem for every two kinds, and `kinds_meet` and
`batches_meet` follow from it. -/

@[expose] public section

namespace K5bGeneral

open Kernel Kernel.Step Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bOffered K5bUnit K5bSignalled K5bStages K5bPlain K5bWaking K5bWipes K5bBreaks K5bFires K5bDisarms K5bInterrupts K5bFired K5bCarried K5bCancels
open Kernel.Laws.State hiding ordered HangsOn Fired
open Kernel.State (atOrBelow below)
open K5bAccuracy (Wired)
open K5bMixed (Mixed MixedStep)
open K5bPasses (Passer PassStart passes passUnit pass_leaves)
open K5bBegun (BeginStart PlainTask asks beginCells beginEffect made begin_adds begin_leaves)
open K5bBared (BareStart BareReads)

local instance : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t u : State} {v w : UnitKey} {p q : Own}

/-! ## What a unit adds -/

/-- Something new at `z` lies where the unit works, or in a scope occurrence it entered. -/
def Lies (own : Own) (s : State) (z : ScopeOccurrenceId) : Prop := ∀ y ∈ s.scopeMap, Above z y → Above own.home y

/-- `h` is an occurrence the unit made or goes on with. -/
def Mine' (own : Own) (s : State) (h : OccurrenceId) : Prop := s.occurrenceMap[h]? = none ∨ own.acts = some h

/-- **What is new after a unit is the unit's own, and lies where it works.** -/
structure Adds (own : Own) (s t : State) : Prop where
  compact : Compact t
  quiet : t.reporting = []
  running : runningOf t = (.ofRoot .seed, 0, [], [], [], [], {})
  runless : s.slots.compensation.runMap = ∅ → t.slots.compensation.runMap = ∅
  bound : VarsBound s → VarsBound t
  items : ∀ (key : ItemKey) item, t.openItems[key]? = some item → (∃ before, s.openItems[key]? = some before ∧ before.attachedTo = item.attachedTo) ∨
    Lies own s key.occurrence.scope ∧ Mine' own s key.occurrence ∧ ∀ h, item.attachedTo = some h → Mine' own s h
  records : ∀ (id : OccurrenceId) o, t.occurrenceMap[id]? = some o → (∃ before, s.occurrenceMap[id]? = some before) ∨ Lies own s id.scope
  scopes : ∀ (y : ScopeOccurrenceId) entry, t.scopeMap[y]? = some entry → s.scopeMap[y]? = some entry ∨ Lies own s y ∧ ∀ h, entry.occurrence = some h → Mine' own s h
  steady : ∀ (y : ScopeOccurrenceId) entry, t.scopeMap[y]? = some entry → s.scopeMap[y]? = some entry ∨ ∀ h, entry.occurrence = some h → s.occurrenceMap[h]? = none
  held : ∀ (id : OccurrenceId) entry, t.slots.heldMap[id]? = some entry → (∃ before, s.slots.heldMap[id]? = some before) ∨ Lies own s id.scope ∧ Mine' own s id
  parked : ∀ (id : OccurrenceId) flow, t.slots.parkedMap[id]? = some flow → (∃ before, s.slots.parkedMap[id]? = some before) ∨ Lies own s id.scope
  tokens : ∀ (unit : UnitKey) token, t.queuedTokens[unit]? = some token → s.queuedTokens[unit]? = some token ∨ Lies own s token.busyScope
  retained : ∀ (issue : Issue) record, t.slots.compensation.retained[issue]? = some record → (∃ before, s.slots.compensation.retained[issue]? = some before ∧ before.scope = record.scope) ∨ Lies own s record.scope
  bodies : ∀ (id : OccurrenceId) run, t.slots.multiInstanceMap[id]? = some run → (∃ before, s.slots.multiInstanceMap[id]? = some before ∧ before.scope = run.scope) ∨ Lies own s run.scope ∧ Mine' own s id

theorem Lies.here (z : ScopeOccurrenceId) {acts ends} : Lies ⟨z, acts, ends⟩ s z := fun _ _ above => above

theorem Kind.Known.still (wired : Wired ctx) {k : Kind} (known : k.Known ctx v s) (ran : k.next.run ctx v s = .ok t) {c : Cell} (unwritten : ¬ (k.foot ctx v s).writes c) : c.Agree s t := by
  obtain ⟨_, _, agree⟩ := (known.runs wired).located s known.holds (fun c _ => .refl c s) t () (lift_ok.mpr ran)
  exact ((agree c).2 unwritten).1

/-- An insertion's new entries are the inserted. -/
theorem inserted_tokens {token : Token} {unit v : UnitKey} : ∀ (l : List (Token × Nat)) {m : TreeMap UnitKey Token compare},
    (l.foldl (fun queued (token, index) => queued.insert (v.tokenUnit index) token) m)[unit]? = some token → m[unit]? = some token ∨ ∃ index, (token, index) ∈ l
  | [], _, found => .inl found
  | (a, i) :: rest, m, found => by
    rcases inserted_tokens rest found with there | ⟨index, inside⟩
    · rw [Std.ExtTreeMap.getElem?_insert] at there
      split at there
      · cases there; exact .inr ⟨i, .head _⟩
      · exact .inl there
    · exact .inr ⟨index, .tail _ inside⟩

/-- Which cells a firing leaves alone. -/
theorem fire_plain {item : OpenItem} {host : OccurrenceId} {c : Cell} (which : (∃ i, c = .parked i) ∨ (∃ i, c = .retained i) ∨ ∃ y, c = .bound y) : ¬ (fireCells v item host s).writes c := fun written => by
  rcases written with rim | written
  · rcases which with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases rim
  · cases written with
    | hosted _ written => rcases which with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases written
    | held _ written => rcases which with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases written
    | _ => rcases which with ⟨_, no⟩ | ⟨_, no⟩ | ⟨_, no⟩ <;> cases no

theorem Kind.fire_adds (wired : Wired ctx) {item : OpenItem} {fired : Fired} {host : OccurrenceId} (known : (Kind.fire item fired host).Known ctx v s) (ran : (Kind.fire item fired host).next.run ctx v s = .ok t) : Adds (Kind.fire item fired host).own s t := by
  have still := fun {c} => known.still wired ran (c := c)
  obtain ⟨firing, ready⟩ := known
  obtain ⟨fewer, ⟨compact, quiet, running⟩, runless, bodies, tokens⟩ := fire_leaves wired firing ready.start ran
  have plain : ∀ {c : Cell}, ((∃ i, c = .parked i) ∨ (∃ i, c = .retained i) ∨ ∃ y, c = .bound y) → c.Agree s t := fun {c} which => still (fire_plain which)
  refine { compact, quiet, running, runless := fun _ => runless, bound := fun bound y stands => ?_, items := fun key item found => .inl ⟨item, fewer.items _ _ found, rfl⟩, records := fun id o found => .inl ⟨o, fewer.records _ _ found⟩,
           scopes := fun y entry found => .inl (fewer.scopes ▸ found), steady := fun y entry found => .inl (fewer.scopes ▸ found), held := fun id entry found => .inl ⟨entry, fewer.held _ _ found⟩, parked := fun id flow found => .inl ⟨flow, ?_⟩,
           tokens := fun unit token found => .inl (tokens ▸ found), retained := fun issue record found => .inl ⟨record, ?_, rfl⟩, bodies := fun id run found => .inl ⟨run, bodies ▸ found, rfl⟩ }
  · have := plain (.inr (.inr ⟨y, rfl⟩))
    simp only [Cell.Agree] at this
    exact Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (this.trans (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp (bound y (fewer.scopes ▸ stands))))
  · have := plain (.inl ⟨id, rfl⟩); simp only [Cell.Agree] at this; exact this ▸ found
  · have := plain (.inr (.inl ⟨issue, rfl⟩)); simp only [Cell.Agree] at this; exact this ▸ found

/-- Withdrawing what hangs on a host and forgetting its record enters and leaves no scope occurrence, and writes no variable. -/
theorem withdrawn_frame {id : OccurrenceId} {e : ScopeOccurrence} (listed : s.ownedBy id = [e]) :
    ((s.withdrawOccurrence id).withoutRecord id).scopeMap = s.scopeMap ∧ ((s.withdrawOccurrence id).withoutRecord id).variables = s.variables := by
  have one : ∀ u : State, (u.closeOwnItems id).scopeMap = u.scopeMap ∧ (u.closeOwnItems id).variables = u.variables := fun u => by rw [closeOwnItems_def]; exact ⟨rfl, rfl⟩
  have two : ∀ u : State, (u.disarm id).scopeMap = u.scopeMap ∧ (u.disarm id).variables = u.variables := fun u => by rw [disarm_def]; exact ⟨rfl, rfl⟩
  have three : ∀ (u : State) x, (u.withdrawInside x).scopeMap = u.scopeMap ∧ (u.withdrawInside x).variables = u.variables := fun u x => by rw [withdrawInside_eq]; exact ⟨rfl, rfl⟩
  have four : ∀ u : State, (u.withoutRecord id).scopeMap = u.scopeMap ∧ (u.withoutRecord id).variables = u.variables := fun u => by rw [withoutRecord_eq]; exact ⟨rfl, rfl⟩
  rw [(four _).1, (four _).2, withdrawOccurrence_def, listed]
  simp only [List.foldl_cons, List.foldl_nil, (three _ _).1, (three _ _).2, (two _).1, (two _).2, (one _).1, (one _).2, and_self]

theorem ended_frame {next : Signal} : (K5bSignalled.ended v next s).scopeMap = s.scopeMap ∧ (K5bSignalled.ended v next s).variables = s.variables := by
  constructor <;> simp [K5bSignalled.ended, queueBatch_grouped_eq, Kernel.Laws.Step.journalDraft_eq]

theorem Kind.cancel_bound (wired : Wired ctx) {id : OccurrenceId} {x : ScopeOccurrenceId} {o : Occurrence} (known : (Kind.cancel id x o).Known ctx v s) (ran : (Kind.cancel id x o).next.run ctx v s = .ok t) : VarsBound s → VarsBound t := by
  intro bound
  obtain ⟨unseeded, site, ending, _, _⟩ := known
  have start : CancelStart ctx v id x o s s := ⟨site, ending.cancelable⟩
  obtain ⟨left, dispatched, -, rfl⟩ := act_ended wired unseeded (cancel_works ending.keyed (taken v s)) site start.body ran
  have body := start.body.held
  rw [dispatch_cancel body.record ending.keyed, cancel_eq body.record ending.keyed body.alike.formed body.owned] at dispatched
  cases dispatched
  obtain ⟨e, listed, rfl⟩ := List.map_eq_singleton_iff.mp body.owned
  obtain ⟨scopes, variables⟩ := withdrawn_frame (s := taken v s) listed
  have after := leaveScope_bound (le := ctx.positionLe) (bound.frame scopes variables) (by rw [scopes]; exact site.rest.formed.distinct.scopesKeyed) e.id
  exact after.frame (ended_frame.1.trans (by rw [noted])) (ended_frame.2.trans (by rw [noted]))

theorem Kind.cancel_adds (wired : Wired ctx) {id : OccurrenceId} {x : ScopeOccurrenceId} {o : Occurrence} (known : (Kind.cancel id x o).Known ctx v s) (ran : (Kind.cancel id x o).next.run ctx v s = .ok t) : Adds (Kind.cancel id x o).own s t := by
  have still := fun {c} => known.still wired ran (c := c)
  have ⟨unseeded, site, ending, _, _⟩ := known
  have shrunk := K5bBatches.removal_shrunk wired unseeded ending site ran
  obtain ⟨_, helds, _, _, runless, compact, quiet, running⟩ := cancel_absent wired unseeded ending site ran
  obtain ⟨tokens, retained, bodies⟩ := removal_shrinks wired unseeded ending site ran
  obtain ⟨_, records, parked, _⟩ := removal_fewer wired unseeded ending site ran
  have there : ∀ {κ α : Type} [Ord κ] [Std.TransOrd κ] {a b : TreeMap κ α compare} {k : κ} {e : α}, (a[k]? = none → b[k]? = none) → b[k]? = some e → ∃ before, a[k]? = some before := fun {κ α _ _ a b k e} absent found => by
    cases before : a[k]? with
    | none => rw [absent before] at found; cases found
    | some e' => exact ⟨e', rfl⟩
  refine { compact, quiet, running, runless := fun _ => runless, bound := Kind.cancel_bound wired known ran, items := fun key item found => .inl ⟨item, shrunk.items _ _ found, rfl⟩, records := fun id o found => .inl (there (records id) found),
           scopes := fun y entry found => .inl (shrunk.scopes _ _ found), steady := fun y entry found => .inl (shrunk.scopes _ _ found), held := fun id entry found => .inl (there (helds id) found), parked := fun id flow found => .inl (there (parked id) found),
           tokens := fun unit token found => .inl (tokens _ _ found), retained := fun issue record found => .inl ⟨record, retained _ _ found, rfl⟩, bodies := fun id run found => .inl ⟨run, bodies _ _ found, rfl⟩ }

theorem Kind.bare_adds (wired : Wired ctx) {id : OccurrenceId} {o : Occurrence} (known : (Kind.bare id o).Known ctx v s) (ran : (Kind.bare id o).next.run ctx v s = .ok t) : Adds (Kind.bare id o).own s t := by
  obtain ⟨unseeded, site, baring, _, _⟩ := known
  obtain ⟨fewer, slots, tokens, variables, compact, quiet, running⟩ := K5bBared.bare_leaves wired unseeded baring site ran
  have scopes : t.scopeMap = s.scopeMap := fewer.scopes
  exact { compact, quiet, running, runless := fun runless => by rw [slots]; exact runless, bound := fun bound => bound.frame scopes variables,
          items := fun key item found => .inl ⟨item, fewer.items _ _ found, rfl⟩, records := fun id o found => .inl ⟨o, fewer.records _ _ found⟩, scopes := fun y entry found => .inl (scopes ▸ found), steady := fun y entry found => .inl (scopes ▸ found),
          held := fun id entry found => .inl ⟨entry, slots ▸ found⟩, parked := fun id flow found => .inl ⟨flow, slots ▸ found⟩, tokens := fun unit token found => .inl (tokens ▸ found),
          retained := fun issue record found => .inl ⟨record, slots ▸ found, rfl⟩, bodies := fun id run found => .inl ⟨run, slots ▸ found, rfl⟩ }

theorem Kind.pass_adds (wired : Wired ctx) {o : Occurrence} {flows : List FlowId} {type_ : String} (known : (Kind.pass o flows type_).Known ctx v s) (ran : (Kind.pass o flows type_).next.run ctx v s = .ok t) : Adds (Kind.pass o flows type_).own s t := by
  have still := fun {c} => known.still wired ran (c := c)
  obtain ⟨unseeded, passer, start, _, _, _⟩ := known
  obtain ⟨items, slots, scopes, _, compact, quiet, running⟩ := pass_leaves wired unseeded passer start ran
  have at_ : K5bPasses.Passing ctx v o flows (taken v s) := ⟨s, start, rfl⟩
  obtain ⟨h, same⟩ := settled_stages wired unseeded (K5bPasses.pass_settles (v := v) (flows := flows) wired passer) start.site at_
  have ran' : act ctx v (passes o flows) s = .ok t := ran
  rw [lift_ok (a := ()) |>.mpr ran'] at same
  simp only [andThen, lift, K5bPasses.dispatch_pass wired passer at_, Except.map, Except.mapError, Except.ok.injEq, Prod.mk.injEq] at same
  obtain ⟨rfl, _⟩ := same
  obtain ⟨_, _, _, shape⟩ := K5bPasses.passed_shape (ctx := ctx) (flows := flows) (type_ := type_) (u := taken v s) passer.reserved start.record
  refine { compact, quiet, running, runless := fun runless => by rw [slots]; exact runless, bound := fun bound => ?_, items := fun key item found => .inl ⟨item, items ▸ found, rfl⟩, records := fun id o' found => .inl ?_,
           scopes := fun y entry found => .inl (scopes ▸ found), steady := fun y entry found => .inl (scopes ▸ found), held := fun id entry found => .inl ⟨entry, slots ▸ found⟩, parked := fun id flow found => .inl ⟨flow, slots ▸ found⟩,
           tokens := fun unit token found => ?_, retained := fun issue record found => .inl ⟨record, slots ▸ found, rfl⟩, bodies := fun id run found => .inl ⟨run, slots ▸ found, rfl⟩ }
  · refine bound.frame scopes ?_
    rw [shape]; simp [K5bSignalled.ended, queueBatch_grouped_eq, Kernel.Laws.Step.journalDraft_eq, taken]
  · rw [ended_same.2.2.2.2.1, shape] at found
    dsimp only at found
    rw [Std.ExtTreeMap.getElem?_erase] at found
    split at found
    · cases found
    · rw [Std.ExtTreeMap.getElem?_insert] at found
      split at found
      · contradiction
      · exact ⟨o', found⟩
  · rw [shape] at found
    simp only [K5bSignalled.ended, queueBatch_grouped_eq, Kernel.Laws.Step.journalDraft_eq] at found
    rcases inserted_tokens _ found with old | ⟨index, inside⟩
    · exact .inl old
    · refine .inr ?_
      have listed := (List.mem_zipIdx inside).2.2
      have among : token ∈ (taken v s).batchTokens ++ (Kernel.Feature.Flow.queued ctx false flows).map (Token.flow · o.scope (Kernel.Feature.Flow.leaveSource (K5bPasses.entered o))) := by rw [listed]; exact List.getElem_mem _
      have run := start.site.rest.running
      simp only [runningOf, Prod.mk.injEq] at run
      rcases List.mem_append.mp among with no | among
      · rw [show (taken v s).batchTokens = [] from run.2.2.1] at no; cases no
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp among; exact Lies.here _

theorem Kind.begin_adds (wired : Wired ctx) {task : ElementId} {scope : ScopeOccurrenceId} {header : Header} {payload : ActivityPayload} {work : UserWork} {type_ : String} (known : (Kind.begin task scope header payload work type_).Known ctx v s) (ran : (Kind.begin task scope header payload work type_).next.run ctx v s = .ok t) : Adds (Kind.begin task scope header payload work type_).own s t := by
  have still := fun {c} => known.still wired ran (c := c)
  obtain ⟨unseeded, plain, typed, start, _⟩ := known
  obtain ⟨_, slots, tokens, compact, quiet, running⟩ := begin_leaves wired unseeded plain typed start ran
  obtain ⟨scopes, _, variables, _, records, new, own, free, items⟩ := K5bBegun.begin_adds wired unseeded plain typed start ran
  have absent : s.occurrenceMap[(⟨scope, task, .fresh v 0⟩ : OccurrenceId)]? = none := of_new start.site.rest.formed (start.untabled unseeded) ⟨0, rfl⟩
  refine { compact, quiet, running, runless := fun runless => by rw [slots]; exact runless, bound := fun bound => bound.frame scopes variables, items := fun key item found => ?_, records := fun id o found => ?_,
           scopes := fun y entry found => .inl (scopes ▸ found), steady := fun y entry found => .inl (scopes ▸ found), held := fun id entry found => .inl ⟨entry, slots ▸ found⟩, parked := fun id flow found => .inl ⟨flow, slots ▸ found⟩,
           tokens := fun unit token found => .inl (tokens ▸ found), retained := fun issue record found => .inl ⟨record, slots ▸ found, rfl⟩, bodies := fun id run found => .inl ⟨run, slots ▸ found, rfl⟩ }
  · rw [items, Std.ExtTreeMap.getElem?_insert] at found
    split at found
    · rename_i same; cases Std.LawfulEqCmp.eq_of_compare same; cases found
      exact .inr ⟨by rw [own]; exact Lies.here _, .inl (by rw [own]; exact absent), fun h at_ => by rw [free] at at_; cases at_⟩
    · exact .inl ⟨item, found, rfl⟩
  · rw [records, Std.ExtTreeMap.getElem?_insert] at found
    split at found
    · rename_i same; cases Std.LawfulEqCmp.eq_of_compare same; exact .inr (Lies.here _)
    · exact .inl ⟨o, found⟩

theorem Kind.job_adds (wired : Wired ctx) {flow : FlowId} {scope : ScopeOccurrenceId} {source : Option FlowSource} {element : ElementId} (known : (Kind.job flow scope source element).Known ctx v s) (ran : (Kind.job flow scope source element).next.run ctx v s = .ok t) : Adds (Kind.job flow scope source element).own s t := by
  obtain ⟨unseeded, target, marked, _, site, _⟩ := known
  obtain ⟨scopes, slots, variables, tokens, ⟨new, own, free, items⟩, ⟨_, records⟩, compact, quiet, running⟩ := K5bStanding.job_stood wired unseeded target marked site ran
  have absent : s.occurrenceMap[(⟨scope, element, .fresh v 0⟩ : OccurrenceId)]? = none := of_new site.rest.formed (untabled_of site.rest.formed (Kind.idle_of site.rest) site.unrun unseeded) ⟨0, rfl⟩
  refine { compact, quiet, running, runless := fun runless => by rw [slots]; exact runless, bound := fun bound => bound.frame scopes variables, items := fun key item found => ?_, records := fun id o found => ?_,
           scopes := fun y entry found => .inl (scopes ▸ found), steady := fun y entry found => .inl (scopes ▸ found), held := fun id entry found => .inl ⟨entry, slots ▸ found⟩, parked := fun id flow found => .inl ⟨flow, slots ▸ found⟩,
           tokens := fun unit token found => .inl ?_, retained := fun issue record found => .inl ⟨record, slots ▸ found, rfl⟩, bodies := fun id run found => .inl ⟨run, slots ▸ found, rfl⟩ }
  · rw [items, Std.ExtTreeMap.getElem?_insert] at found
    split at found
    · rename_i same; cases Std.LawfulEqCmp.eq_of_compare same; cases found
      exact .inr ⟨by rw [own]; exact Lies.here _, .inl (by rw [own]; exact absent), fun h at_ => by rw [free] at at_; cases at_⟩
    · exact .inl ⟨item, found, rfl⟩
  · rw [records, Std.ExtTreeMap.getElem?_insertIfNew] at found
    split at found
    · rename_i same; cases Std.LawfulEqCmp.eq_of_compare same.1; exact .inr (Lies.here _)
    · exact .inl ⟨o, found⟩
  · rw [tokens, Std.ExtTreeMap.getElem?_erase] at found
    split at found
    · cases found
    · exact found

theorem Kind.enter_adds (wired : Wired ctx) {flow : FlowId} {scope : ScopeOccurrenceId} {source : Option FlowSource} {task : ElementId} {header : Header} {payload : ActivityPayload} {work : UserWork} {type_ : String} (known : (Kind.enter flow scope source task header payload work type_).Known ctx v s) (ran : (Kind.enter flow scope source task header payload work type_).next.run ctx v s = .ok t) : Adds (Kind.enter flow scope source task header payload work type_).own s t := by
  obtain ⟨unseeded, target, unmarked, plain, typed, start⟩ := known
  obtain ⟨scopes, slots, variables, tokens, ⟨new, own, free, items⟩, records, compact, quiet, running⟩ := K5bArrived.arrive_leaves wired plain typed target unmarked unseeded start ran
  have absent := start.absent (task := task) unseeded
  refine { compact, quiet, running, runless := fun runless => by rw [slots]; exact runless, bound := fun bound => bound.frame scopes variables, items := fun key item found => ?_, records := fun id o found => ?_,
           scopes := fun y entry found => .inl (scopes ▸ found), steady := fun y entry found => .inl (scopes ▸ found), held := fun id entry found => .inl ⟨entry, slots ▸ found⟩, parked := fun id flow found => .inl ⟨flow, slots ▸ found⟩,
           tokens := fun unit token found => .inl ?_, retained := fun issue record found => .inl ⟨record, slots ▸ found, rfl⟩, bodies := fun id run found => .inl ⟨run, slots ▸ found, rfl⟩ }
  · rw [items, Std.ExtTreeMap.getElem?_insert] at found
    split at found
    · rename_i same; cases Std.LawfulEqCmp.eq_of_compare same; cases found
      exact .inr ⟨by rw [own]; exact Lies.here _, .inl (by rw [own]; exact absent), fun h at_ => by rw [free] at at_; cases at_⟩
    · exact .inl ⟨item, found, rfl⟩
  · rw [records, Std.ExtTreeMap.getElem?_insert] at found
    split at found
    · rename_i same; cases Std.LawfulEqCmp.eq_of_compare same; exact .inr (Lies.here _)
    · exact .inl ⟨o, found⟩
  · rw [tokens, Std.ExtTreeMap.getElem?_erase] at found
    split at found
    · cases found
    · exact found

theorem Kind.guard_adds (wired : Wired ctx) {flow : FlowId} {scope : ScopeOccurrenceId} {source : Option FlowSource} {task : ElementId} {header : Header} {payload : ActivityPayload} {work : UserWork} {type_ : String} (known : (Kind.guard flow scope source task header payload work type_).Known ctx v s)
    (ran : (Kind.guard flow scope source task header payload work type_).next.run ctx v s = .ok t) : Adds (Kind.guard flow scope source task header payload work type_).own s t := by
  obtain ⟨unseeded, target, unmarked, plain, typed, start⟩ := known
  obtain ⟨w, trail, rfl, _⟩ := K5bHosts.guard_leaves wired plain typed target unmarked unseeded start ran
  obtain ⟨scopes, items, records, slots, variables, tokens, quiet, running⟩ := K5bHosts.fires_ended (v := v) (flow := flow) (scope := scope) (task := task) trail.batch
  have untabled := start.untabled unseeded
  have absent := start.absent (task := task) unseeded
  have formed := start.site.rest.formed
  refine { compact := K5bHosts.fires_compact trail.compact, quiet, running, runless := fun runless => by rw [slots, trail.slots]; exact runless,
           bound := fun bound => bound.frame (scopes.trans trail.scopes) (variables.trans trail.variables), items := fun key item found => ?_, records := fun id o found => ?_,
           scopes := fun y entry found => .inl (trail.scopes ▸ scopes ▸ found), steady := fun y entry found => .inl (trail.scopes ▸ scopes ▸ found), held := fun id entry found => .inl ⟨entry, trail.slots ▸ slots ▸ found⟩, parked := fun id flow found => .inl ⟨flow, trail.slots ▸ slots ▸ found⟩,
           tokens := fun unit token found => .inl ?_, retained := fun issue record found => .inl ⟨record, trail.slots ▸ slots ▸ found, rfl⟩, bodies := fun id run found => .inl ⟨run, trail.slots ▸ slots ▸ found, rfl⟩ }
  · rw [items] at found
    refine (trail.items key item found).imp (fun old => ⟨item, old, rfl⟩) fun ⟨_, own, at_, hung⟩ => ⟨by rw [at_]; exact Lies.here _, .inl (K5bCarried.of_new formed untabled own), fun h same => ?_⟩
    rw [hung h same]; exact .inl absent
  · rw [records] at found
    exact (trail.records id o found).imp (fun old => ⟨o, old⟩) fun ⟨_, at_⟩ => by rw [at_]; exact Lies.here _
  · rw [tokens, trail.tokens, Std.ExtTreeMap.getElem?_erase] at found
    split at found
    · cases found
    · exact found

/-- A token that begins a Sub-Process adds a scope occurrence: it lies where the unit works, and its owner is new. -/
theorem Kind.nest_adds (wired : Wired ctx) {flow : FlowId} {scope : ScopeOccurrenceId} {source : Option FlowSource} {sub : ElementId} {header : Header} {payload : ScopePayload} {start : ElementId} {type_ : String} (known : (Kind.nest flow scope source sub header payload start type_).Known ctx v s)
    (ran : (Kind.nest flow scope source sub header payload start type_).next.run ctx v s = .ok t) : Adds (Kind.nest flow scope source sub header payload start type_).own s t := by
  obtain ⟨unseeded, target, unmarked, plain, typed, start_⟩ := known
  obtain ⟨slots, items, tokens, _, records, variables, ⟨entry, _, owns, _, _, scopes⟩, compact, quiet, running⟩ := K5bInner.nest_leaves wired plain typed target unmarked unseeded start_ ran
  have formed := start_.site.rest.formed
  have absent := start_.absent (task := sub) unseeded
  have new : scope.child sub (.fresh v 2) ∉ s.scopeMap := fun stood => K5bPlain.unentered formed (start_.untabled unseeded) stood ⟨_, _, _, rfl, ⟨2, rfl⟩⟩
  have lies : Lies ⟨scope, none, false⟩ s (scope.child sub (.fresh v 2)) := fun y stands above => by
    unfold Above at above ⊢
    rw [ScopeOccurrenceId.child_segments, List.suffix_cons_iff] at above
    exact above.resolve_left fun same => new (by rw [show scope.child sub (.fresh v 2) = y from ScopeOccurrenceId.ext ((ScopeOccurrenceId.child_segments ..).trans same.symm)]; exact stands)
  have entered : ∀ (y : ScopeOccurrenceId) e, t.scopeMap[y]? = some e → s.scopeMap[y]? = some e ∨ y = scope.child sub (.fresh v 2) ∧ e = entry := fun y e found => by
    rw [scopes, Std.ExtTreeMap.getElem?_insert] at found
    split at found
    · rename_i same; cases found; exact .inr ⟨(Std.LawfulEqCmp.eq_of_compare same).symm, rfl⟩
    · exact .inl found
  refine { compact, quiet, running, runless := fun runless => by rw [slots]; exact runless, bound := fun bound y stands => ?bound, items := fun key item found => .inl ⟨item, items ▸ found, rfl⟩, records := fun id o found => ?_,
           scopes := fun y e found => (entered y e found).imp id fun ⟨at_, is⟩ => ⟨at_ ▸ lies, fun h own => .inl ?_⟩, steady := fun y e found => (entered y e found).imp id fun ⟨_, is⟩ h own => ?_,
           held := fun id entry found => .inl ⟨entry, slots ▸ found⟩, parked := fun id flow found => .inl ⟨flow, slots ▸ found⟩,
           tokens := fun unit token found => .inl ?_, retained := fun issue record found => .inl ⟨record, slots ▸ found, rfl⟩, bodies := fun id run found => .inl ⟨run, slots ▸ found, rfl⟩ }
  case bound =>
    rw [variables, Std.ExtTreeMap.mem_insert]
    rw [scopes, Std.ExtTreeMap.mem_insert] at stands
    exact stands.imp_right (bound y)
  · rw [records, Std.ExtTreeMap.getElem?_insert] at found
    split at found
    · rename_i same; cases Std.LawfulEqCmp.eq_of_compare same; exact .inr (Lies.here _)
    · exact .inl ⟨o, found⟩
  · subst is; rw [owns] at own; cases own; exact absent
  · subst is; rw [owns] at own; cases own; exact absent
  · rw [tokens, Std.ExtTreeMap.getElem?_erase] at found
    split at found
    · cases found
    · exact found

/-- A token that begins a Call adds the called instance's root: it lies where the unit works, and its owner is new. -/
theorem Kind.dial_adds (wired : Wired ctx) {flow : FlowId} {scope : ScopeOccurrenceId} {source : Option FlowSource} {task : ElementId} {header : Header} {payload : ActivityPayload} {work : CallWork} {called : K5bCalls.Calling} {type_ : String} (known : (Kind.dial flow scope source task header payload work called type_).Known ctx v s)
    (ran : (Kind.dial flow scope source task header payload work called type_).next.run ctx v s = .ok t) : Adds (Kind.dial flow scope source task header payload work called type_).own s t := by
  obtain ⟨unseeded, target, unmarked, plain, typed, start_⟩ := known
  obtain ⟨slots, items, tokens, _, records, variables, ⟨entry, _, _, owns, _, _, scopes⟩, compact, quiet, running⟩ := K5bDialed.dial_leaves wired plain typed target unmarked unseeded start_ ran
  have formed := start_.site.rest.formed
  have absent := start_.absent (task := task) unseeded
  have new : scope.child task (.fresh v 2) ∉ s.scopeMap := fun stood => K5bPlain.unentered formed (start_.untabled unseeded) stood ⟨_, _, _, rfl, ⟨2, rfl⟩⟩
  have lies : Lies ⟨scope, none, false⟩ s (scope.child task (.fresh v 2)) := fun y stands above => by
    unfold Above at above ⊢
    rw [ScopeOccurrenceId.child_segments, List.suffix_cons_iff] at above
    exact above.resolve_left fun same => new (by rw [show scope.child task (.fresh v 2) = y from ScopeOccurrenceId.ext ((ScopeOccurrenceId.child_segments ..).trans same.symm)]; exact stands)
  have entered : ∀ (y : ScopeOccurrenceId) e, t.scopeMap[y]? = some e → s.scopeMap[y]? = some e ∨ y = scope.child task (.fresh v 2) ∧ e = entry := fun y e found => by
    rw [scopes, Std.ExtTreeMap.getElem?_insert] at found
    split at found
    · rename_i same; cases found; exact .inr ⟨(Std.LawfulEqCmp.eq_of_compare same).symm, rfl⟩
    · exact .inl found
  refine { compact, quiet, running, runless := fun runless => by rw [slots]; exact runless, bound := fun bound y stands => ?bound, items := fun key item found => .inl ⟨item, items ▸ found, rfl⟩, records := fun id o found => ?_,
           scopes := fun y e found => (entered y e found).imp id fun ⟨at_, is⟩ => ⟨at_ ▸ lies, fun h own => .inl ?_⟩, steady := fun y e found => (entered y e found).imp id fun ⟨_, is⟩ h own => ?_,
           held := fun id entry found => .inl ⟨entry, by rw [slots] at found; exact found⟩, parked := fun id flow found => .inl ⟨flow, by rw [slots] at found; exact found⟩,
           tokens := fun unit token found => .inl ?_, retained := fun issue record found => .inl ⟨record, by rw [slots] at found; exact found, rfl⟩, bodies := fun id run found => .inl ⟨run, by rw [slots] at found; exact found, rfl⟩ }
  case bound =>
    rw [variables, Std.ExtTreeMap.mem_insert]
    rw [scopes, Std.ExtTreeMap.mem_insert] at stands
    exact stands.imp_right (bound y)
  · rw [records, Std.ExtTreeMap.getElem?_insert] at found
    split at found
    · rename_i same; cases Std.LawfulEqCmp.eq_of_compare same; exact .inr (Lies.here _)
    · exact .inl ⟨o, found⟩
  all_goals first
    | (subst_vars; rw [owns] at own; cases own; exact absent)
    | (rw [tokens, Std.ExtTreeMap.getElem?_erase] at found; split at found; cases found; exact found)

theorem Kind.Known.adds (wired : Wired ctx) {k : Kind} (known : k.Known ctx v s) (ran : k.next.run ctx v s = .ok t) : Adds k.own s t := by
  cases k with
  | fire => exact Kind.fire_adds wired known ran
  | cancel => exact Kind.cancel_adds wired known ran
  | bare => exact Kind.bare_adds wired known ran
  | pass => exact Kind.pass_adds wired known ran
  | begin => exact Kind.begin_adds wired known ran
  | job => exact Kind.job_adds wired known ran
  | enter => exact Kind.enter_adds wired known ran
  | guard => exact Kind.guard_adds wired known ran
  | nest => exact Kind.nest_adds wired known ran
  | dial => exact Kind.dial_adds wired known ran

/-- A unit of either sort keeps what holds between two stretches. -/
theorem Kind.Known.mixed (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (mixed : Mixed ctx s) {k : Kind} (known : k.Known ctx v s) (ran : k.next.run ctx v s = .ok t) : Mixed ctx t := by
  have queued := known.site.queued
  cases work : k.next with
  | signal next =>
    rw [work] at queued ran
    obtain ⟨raw, step, rfl⟩ := act_steps queued ran
    exact Mixed.unreport wired (mixed.step wired asked known.clear (.fired step))
  | token flow scope source =>
    rw [work] at queued ran
    unfold Work.run tokenUnit at ran
    dsimp only at ran
    cases moved : moveToken Registry.hooks ctx v (.flow flow scope source) (s.takeToken v) with
    | error e => rw [moved] at ran; cases ran
    | ok a => rw [moved] at ran; cases ran; exact Mixed.unreport wired (mixed.step wired asked known.clear (.token queued moved))

/-! ## What stands stays known -/

section Beyond

variable (adds : Adds q s t)
include adds

theorem Adds.item_old {h : OccurrenceId} (record : ∃ o, s.occurrenceMap[h]? = some o) (idle : q.acts ≠ some h) {key : ItemKey} {item : OpenItem} (found : t.openItems[key]? = some item)
    (on : key.occurrence = h ∨ item.attachedTo = some h) : ∃ before, s.openItems[key]? = some before ∧ before.attachedTo = item.attachedTo :=
  (adds.items key item found).resolve_right fun ⟨_, new, hung⟩ => by
    obtain ⟨o, record⟩ := record
    have none_ : Mine' q s h := on.elim (fun same => same ▸ new) (hung h)
    exact none_.elim (fun no => by rw [record] at no; cases no) idle

theorem Adds.scope_old {h : OccurrenceId} (record : ∃ o, s.occurrenceMap[h]? = some o) (idle : q.acts ≠ some h) {y : ScopeOccurrenceId} {entry : ScopeOccurrence} (found : t.scopeMap[y]? = some entry)
    (owns : entry.occurrence = some h) : s.scopeMap[y]? = some entry :=
  (adds.scopes y entry found).resolve_right fun ⟨_, new⟩ => by
    obtain ⟨o, record⟩ := record
    exact (new h owns).elim (fun no => by rw [record] at no; cases no) idle

/-- An occurrence another unit goes on with owns nothing more than it did. -/
theorem Adds.region_old {program : Program} (formed : WellFormed program s) (formed' : WellFormed program t) {h : OccurrenceId} (record : ∃ o, s.occurrenceMap[h]? = some o) (idle : q.acts ≠ some h)
    {y : ScopeOccurrenceId} (inside : y ∈ t.owners.getD h ∅) : y ∈ s.owners.getD h ∅ := by
  have owned := (formed'.owners.members _ _).mp inside
  unfold ownerIn at owned
  obtain ⟨entry, found, owns⟩ := Option.bind_eq_some_iff.mp owned
  exact (formed.owners.members _ _).mpr (by unfold ownerIn; rw [adds.scope_old record idle found owns]; exact owns)

end Beyond

/-- The cells a unit that ends what `host` waits for and owns asks of the host. -/
inductive HostAsks (host : OccurrenceId) (s : State) : Cell → Prop where
  | record : HostAsks host s (.record host)
  | scope : HostAsks host s (.scope host.scope)
  | owned {item : OpenItem} : s.openItems[item.id]? = some item → item.id.occurrence = host → HostAsks host s (.item item.id)
  | hung {item : OpenItem} : Hung host s item → HostAsks host s (.item item.id)
  | hangs {item : OpenItem} : Hung host s item → HostAsks host s (.record item.id.occurrence)

/-- **A host stays seized beside any other unit**, whatever that one adds or removes. -/
theorem seized_beside (formed : WellFormed ctx.program s) (formed' : WellFormed ctx.program t) (adds : Adds q s t) {host : OccurrenceId} (idle : q.acts ≠ some host)
    (waits : ∀ item : OpenItem, s.openItems[item.id]? = some item → q.acts = some item.id.occurrence → item.attachedTo = none) (same : ∀ c, HostAsks host s c → c.Agree s t) (seized : Seized ctx s host) : Seized ctx t host := by
  have keyed : ∀ {r : State}, WellFormed ctx.program r → ∀ {key : ItemKey} {item : OpenItem}, r.openItems[key]? = some item → item.id = key := fun formed _ _ found => formed.distinct.items _ _ found
  have item_same : ∀ {item before : OpenItem}, t.openItems[item.id]? = some item → s.openItems[item.id]? = some before → HostAsks host s (.item item.id) → s.openItems[item.id]? = some item := fun {item before} found _ asks => by
    have := same _ asks; simp only [Cell.Agree] at this; exact this ▸ found
  have hung_old : ∀ {other}, Hung host t other → Hung host s other := fun {other} hung => by
    obtain ⟨before, found, on⟩ := adds.item_old seized.record idle hung.1 (.inr hung.2)
    have named := keyed formed found
    refine ⟨item_same hung.1 found ?_, hung.2⟩
    rw [← named]; exact .hung ⟨by rw [named]; exact found, on.trans hung.2⟩
  have record_same : ∀ {id : OccurrenceId}, HostAsks host s (.record id) → (∃ o, s.occurrenceMap[id]? = some o) → ∃ o, t.occurrenceMap[id]? = some o := fun asks there => by
    have := same _ asks; simp only [Cell.Agree] at this; rw [this]; exact there
  have quiet : ∀ {other}, Hung host s other → q.acts ≠ some other.id.occurrence := fun hung acts => by have := waits _ hung.1 acts; rw [hung.2] at this; cases this
  have unowning : ∀ {id : OccurrenceId}, (∃ o, s.occurrenceMap[id]? = some o) → q.acts ≠ some id → (∀ (x : ScopeOccurrenceId) (entry : ScopeOccurrence), s.scopeMap[x]? = some entry → entry.occurrence ≠ some id) →
      ∀ (x : ScopeOccurrenceId) (entry : ScopeOccurrence), t.scopeMap[x]? = some entry → entry.occurrence ≠ some id := fun record idle none_ x entry found owns => none_ x entry (adds.scope_old record idle found owns) owns
  refine ⟨record_same .record seized.record, ?_, fun other hung => ?_, fun other found at_ => ?_⟩
  · have := same _ .scope; simp only [Cell.Agree] at this
    exact Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (this ▸ Std.ExtTreeMap.mem_iff_isSome_getElem?.mp seized.stands)
  · have before := hung_old hung
    have still := fun there => record_same (.hangs before) there
    rcases seized.hung other before with ⟨fires, used⟩ | rides
    · refine .inl ⟨⟨still fires.record, fires.addressed, fun key one found on => ?_, fun key one found on => ?_, unowning fires.record (quiet before) fires.unowning⟩, used⟩
      · obtain ⟨_, found, _⟩ := adds.item_old fires.record (quiet before) found (.inl on); exact fires.alone key _ found on
      · obtain ⟨_, found, hangs⟩ := adds.item_old fires.record (quiet before) found (.inr on)
        have := (fires.bare key _ found (hangs.trans on)).1; rw [before.2] at this; cases this
    · refine .inr ⟨rides.timed, rides.unnamed, rides.calm, still rides.record, fun key one found on => ?_, fun key one found on => ?_, unowning rides.record (quiet before) rides.unowning⟩
      · obtain ⟨_, found, _⟩ := adds.item_old rides.record (quiet before) found (.inl on); exact rides.alone key _ found on
      · obtain ⟨_, found, hangs⟩ := adds.item_old rides.record (quiet before) found (.inr on); exact rides.bare key _ found (hangs.trans on)
  · obtain ⟨before, there, _⟩ := adds.item_old seized.record idle found (.inl at_)
    have named := keyed formed there
    exact seized.waits other (item_same found there (by rw [← named]; exact .owned (by rw [named]; exact there) (by rw [named]; exact at_))) at_

theorem interior_beside (formed : WellFormed ctx.program s) (formed' : WellFormed ctx.program t) (adds : Adds q s t) {host : OccurrenceId} (record : ∃ o, s.occurrenceMap[host]? = some o) (idle : q.acts ≠ some host)
    (interior : ∀ y ∈ s.owners.getD host ∅, ∀ entry, s.scopeMap[y]? = some entry → Interior ctx.program entry) : ∀ y ∈ t.owners.getD host ∅, ∀ entry, t.scopeMap[y]? = some entry → Interior ctx.program entry := fun y inside entry found => by
  have owned := (formed'.owners.members _ _).mp inside
  unfold ownerIn at owned
  rw [found] at owned
  exact interior y (adds.region_old formed formed' record idle inside) entry (adds.scope_old record idle found owned)

/-- What a region holds stands as it did, where its entries' cells do. -/
theorem region_same {κ α : Type} [Ord κ] [Std.TransOrd κ] {a b : TreeMap κ α compare} {k : κ} (old : ∀ e, b[k]? = some e → ∃ before, a[k]? = some before) (same : ∀ e, a[k]? = some e → b[k]? = a[k]?) : b[k]? = a[k]? := by
  cases before : a[k]? with
  | some e => exact (same e before).trans before
  | none =>
    cases after : b[k]? with
    | none => rfl
    | some e => obtain ⟨_, no⟩ := old e after; rw [before] at no; cases no

/-- **The inside of a region stays**, where the cells of its ending do and nothing new lies in it. -/
theorem inside_beside (adds : Adds q s t) {id : OccurrenceId} {x : ScopeOccurrenceId} {o : Occurrence} (unlies : ∀ {z}, Above z x → ¬ Lies q s z) (runless' : t.slots.compensation.runMap = ∅) (runless : s.slots.compensation.runMap = ∅)
    (reads : ∀ c, CancelReads id x o (taken v s) c → c ≠ .running → c.Agree s t) (closed : ∀ key : ItemKey, atOrBelow x key.occurrence.scope = true → t.openItems[key]? = s.openItems[key]?)
    (helds' : ∀ i : OccurrenceId, atOrBelow x i.scope = true → t.slots.heldMap[i]? = s.slots.heldMap[i]?) : SameInside x s t := by
  have clears : ∀ c, Clears x (taken v s) c → ¬ c.Scan → c ≠ .running → c.Agree s t := fun c clears keyed own => reads c (.leaves (.left (.cleared clears) keyed)) own
  exact {
  scopes := fun y below => region_same (fun e found => (adds.scopes y e found).elim (fun there => ⟨e, there⟩) fun new => absurd new.1 (unlies (atOrBelow_suffix.mp below))) fun e stood => by
    by_cases root : y = x
    · subst root; have := reads (.scope y) (.leaves (.left .scope fun no => no)) nofun; simpa only [Cell.Agree] using this
    · have := clears (.scope y) (.scope (entry := e) (by simpa [atOrBelow_def, root, Ne.symm root] using below) stood) (fun no => no) nofun; simpa only [Cell.Agree] using this
  records := fun i below => region_same (fun e found => (adds.records i e found).elim _root_.id fun new => absurd new (unlies (atOrBelow_suffix.mp below))) fun e stood => by
    have := clears (.record i) (.record below stood) (fun no => no) nofun; simpa only [Cell.Agree] using this
  items := closed
  tokens := fun unit token below => by
    refine ⟨fun found => (adds.tokens unit token found).resolve_right (unlies (atOrBelow_suffix.mp below)), fun stood => ?_⟩
    have := clears (.token unit) (.token below stood) (fun no => no) nofun; simp only [Cell.Agree] at this; exact this.trans stood
  parked := fun i below => region_same (fun e found => (adds.parked i e found).elim _root_.id fun new => absurd new (unlies (atOrBelow_suffix.mp below))) fun e stood => by
    have := clears (.parked i) (.parked below stood) (fun no => no) nofun; simpa only [Cell.Agree] using this
  held := helds'
  runs := fun key _ => by rw [runless', runless]
  retained := fun issue record below => by
    have cell : ∀ r : Compensable, r.scope = record.scope → s.slots.compensation.retained[issue]? = some r → t.slots.compensation.retained[issue]? = s.slots.compensation.retained[issue]? := fun r lies stood => by
      have := reads (.retained issue) (.leaves (.left (if root : record.scope = x then .retained stood (lies.trans root) else .cleared (.retained (record := r) (by rw [lies]; simpa [atOrBelow_def, root, Ne.symm root] using below) stood)) fun no => no)) nofun
      simpa only [Cell.Agree] using this
    refine ⟨fun found => ?_, fun stood => (cell record rfl stood).trans stood⟩
    rcases adds.retained issue record found with ⟨before, there, lies⟩ | new
    · exact (cell before lies there).symm.trans found
    · exact absurd new (unlies (atOrBelow_suffix.mp below))
  bodies := fun i run below => by
    have cell : ∀ r : MultiInstanceRecord, r.scope = run.scope → s.slots.multiInstanceMap[i]? = some r → t.slots.multiInstanceMap[i]? = s.slots.multiInstanceMap[i]? := fun r lies stood => by
      have := clears (.body i) (.body (run := r) (by rw [lies]; exact below) stood) (fun no => no) nofun; simpa only [Cell.Agree] using this
    refine ⟨fun found => ?_, fun stood => (cell run rfl stood).trans stood⟩
    rcases adds.bodies i run found with ⟨before, there, lies⟩ | ⟨new, _⟩
    · exact (cell before lies there).symm.trans found
    · exact absurd new (unlies (atOrBelow_suffix.mp below)) }

namespace Kind

/-- **What stands of a unit's state after another that lies apart**, before its kind is looked at. -/
structure Spared (ctx : Ctx) (v : UnitKey) (k : Kind) (q : Own) (s t : State) : Prop where
  formed : WellFormed ctx.program s
  rest : Rested ctx.program t
  adds : Adds q s t
  idles : ∀ id, k.own.acts = some id → q.acts ≠ some id
  same : ∀ {c}, (k.wide ctx v s).reads c → c ≠ .running → c.Agree s t
  waits : ∀ item : OpenItem, s.openItems[item.id]? = some item → q.acts = some item.id.occurrence → item.attachedTo = none
  unlies : ∀ {x z}, k.own.region s x → Above z x → ¬ Lies q s z
  site : ∀ {next : Signal}, k.next = .signal next → (k.foot ctx v s).reads (.signal v) → (k.foot ctx v s).reads (.transition v) → Site ctx v next t
  untokened : s.queuedTokens[v]? = none → t.queuedTokens[v]? = none
  home : k.own.home ∈ t.scopeMap
  helds : ∀ (i : OccurrenceId), (∃ x, k.own.region s x ∧ Above i.scope x) → (∀ e, s.slots.heldMap[i]? = some e → (k.wide ctx v s).reads (.held i)) → t.slots.heldMap[i]? = s.slots.heldMap[i]?
  unheld : ∀ {i : OccurrenceId}, k.own.acts = some i → (∃ o, s.occurrenceMap[i]? = some o) → s.slots.heldMap[i]? = none → t.slots.heldMap[i]? = none

theorem fire_survives {item : OpenItem} {fired : Fired} {host : OccurrenceId} {q : Own} (bound : VarsBound s) (a : (Kind.fire item fired host).Known ctx v s) (spared : Spared ctx v (Kind.fire item fired host) q s t) : (Kind.fire item fired host).Known ctx v t ∧ (Kind.fire item fired host).Holds ctx v s t := by
  have ⟨formed, rest', adds, _, same, waits, unlies, site, untokened, home, helds, unheld⟩ := spared
  have formed' := rest'.formed
  obtain ⟨firing, ready⟩ := a
  have seized := ready.seized
  have idle : q.acts ≠ some host := spared.idles host rfl
  have start := ready.start
  have inArea : ∀ c, WipeWrites (boundaryArea item host (taken v s)) (taken v s) c → ¬ c.Scan → c ≠ .running → c.Agree s t := fun c written keyed own => same (.inl (.inr (.own written keyed))) own
  have seizedT : Seized ctx t host := seized_beside formed formed' adds idle waits (fun c asks => by
    cases asks with
    | record => exact same (.inr (.inr (.inr ⟨_, _, _, rfl, rfl⟩))) nofun
    | scope => exact same (.inr (.inr (.inl rfl))) nofun
    | owned found at_ => exact inArea _ (.item found (.inl (.inr at_))) (fun no => no) nofun
    | hung hung => exact inArea _ (.hosted rfl (.item hung)) (fun no => no) nofun
    | hangs hung => exact inArea _ (.hosted rfl (.record hung)) (fun no => no) nofun) seized
  have stands : t.openItems[item.id]? = some item := by
    have := inArea (.item item.id) (.item start.stands (.inl (.inl rfl))) (fun no => no) nofun
    simp only [Cell.Agree] at this; exact this.trans start.stands
  have closed : ∀ key, (boundaryArea item host s).closes key → t.openItems[key]? = s.openItems[key]? := fun key closes => by
    have cell : ∀ e, s.openItems[key]? = some e → t.openItems[key]? = s.openItems[key]? := fun e stood => by have := inArea (.item key) (.item (item := e) stood closes) (fun no => no) nofun; simpa only [Cell.Agree] using this
    refine region_same (fun e found => ?_) cell
    rcases closes with (rfl | at_) | ⟨y, inside, below⟩
    · exact ⟨_, start.stands⟩
    · obtain ⟨before, there, _⟩ := adds.item_old seized.record idle found (.inl at_); exact ⟨before, there⟩
    · exact (adds.items key e found).elim (fun ⟨b, there, _⟩ => ⟨b, there⟩) fun new => absurd new.1 (unlies ⟨host, rfl, inside⟩ (atOrBelow_suffix.mp below))
  have record : (∃ o, s.occurrenceMap[item.id.occurrence]? = some o) := (seized.hung item ⟨start.stands, firing.hangs⟩).elim (·.1.record) (·.record)
  have unlooped : Unlooped item t := by
    unfold Unlooped
    cases found : t.slots.multiInstanceMap[item.id.occurrence]? with
    | none => rfl
    | some run =>
      rcases adds.bodies _ _ found with ⟨_, no, _⟩ | ⟨_, new⟩
      · rw [show s.slots.multiInstanceMap[item.id.occurrence]? = none from start.unlooped] at no; cases no
      · obtain ⟨o, record⟩ := record
        rcases new with no | no
        · rw [record] at no; cases no
        · have := waits item start.stands no; rw [firing.hangs] at this; cases this
  have started : Start ctx v item fired host s t := ⟨site rfl (.inl .taking) (.inl .transition), stands,
    ⟨formed', adds.runless start.alike.runless, closed, fun y inside i below => helds i ⟨y, ⟨host, rfl, inside⟩, atOrBelow_suffix.mp below⟩ fun e stood => .inl (.inr (.own (.held (x := y) inside (.held (entry := e) below stood)) fun no => no))⟩, unlooped⟩
  exact ⟨⟨firing, started.self, seizedT, interior_beside formed formed' adds seized.record idle ready.interior, untokened ready.untokened⟩, started⟩

theorem cancel_survives {id : OccurrenceId} {x : ScopeOccurrenceId} {o : Occurrence} {q : Own} (bound : VarsBound s) (a : (Kind.cancel id x o).Known ctx v s) (spared : Spared ctx v (Kind.cancel id x o) q s t) : (Kind.cancel id x o).Known ctx v t ∧ (Kind.cancel id x o).Holds ctx v s t := by
  have ⟨formed, rest', adds, _, same, waits, unlies, site, untokened, home, helds, unheld⟩ := spared
  have formed' := rest'.formed
  obtain ⟨unseeded, site', ending, held, free⟩ := a
  have seized := ending.seized
  have idle : q.acts ≠ some id := spared.idles id rfl
  have cancelable := ending.cancelable
  have inside : Own.region (Kind.cancel id x o).own s x := ⟨id, rfl, ending.region⟩
  have reads : ∀ c, CancelReads id x o (taken v s) c → c ≠ .running → c.Agree s t := fun c read own => same (.inl (.inr read)) own
  have inArea : ∀ c, WipeWrites (cancelArea id (taken v s)) (taken v s) c → ¬ c.Scan → c ≠ .running → c.Agree s t := fun c written keyed own => reads c (.withdrawn (.own written keyed)) own
  have clears : ∀ c, Clears x (taken v s) c → ¬ c.Scan → c ≠ .running → c.Agree s t := fun c clears keyed own => reads c (.leaves (.left (.cleared clears) keyed)) own
  have seizedT : Seized ctx t id := seized_beside formed formed' adds idle waits (fun c asks => by
    cases asks with
    | record => exact reads _ (.gone .record) nofun
    | scope => exact same (.inr (.inr (.inl rfl))) nofun
    | owned found at_ => exact inArea _ (.item found (.inl at_)) (fun no => no) nofun
    | hung hung => exact inArea _ (.hosted rfl (.item hung)) (fun no => no) nofun
    | hangs hung => exact inArea _ (.hosted rfl (.record hung)) (fun no => no) nofun) seized
  have owned := cancelable.owned
  rw [owned_ids formed] at owned
  have only : ∀ y ∈ s.owners.getD id ∅, y = x := fun y within => List.mem_singleton.mp (owned ▸ Std.ExtTreeMap.mem_keys.mpr within)
  have closed : ∀ key, (cancelArea id s).closes key → t.openItems[key]? = s.openItems[key]? := fun key closes => by
    have cell : ∀ e, s.openItems[key]? = some e → t.openItems[key]? = s.openItems[key]? := fun e stood => by have := inArea (.item key) (.item (item := e) stood closes) (fun no => no) nofun; simpa only [Cell.Agree] using this
    refine region_same (fun e found => ?_) cell
    rcases closes with at_ | ⟨y, within, below⟩
    · obtain ⟨before, there, _⟩ := adds.item_old seized.record idle found (.inl at_); exact ⟨before, there⟩
    · exact (adds.items key e found).elim (fun ⟨b, there, _⟩ => ⟨b, there⟩) fun new => absurd new.1 (unlies ⟨id, rfl, within⟩ (atOrBelow_suffix.mp below))
  have helds' : ∀ i : OccurrenceId, atOrBelow x i.scope = true → t.slots.heldMap[i]? = s.slots.heldMap[i]? := fun i below =>
    helds i ⟨x, inside, atOrBelow_suffix.mp below⟩ fun e stood => .inl (.inr (.leaves (.left (.cleared (.held below stood)) fun no => no)))
  have recordT : t.occurrenceMap[id]? = some o := by have := reads (.record id) (.gone .record) nofun; simp only [Cell.Agree] at this; exact this.trans cancelable.record
  have ownedT : (t.ownedBy id).map (·.id) = [x] := by
    have := reads (.owners id) (.withdrawn (.asks rfl)) nofun
    simp only [Cell.Agree] at this
    rw [owned_ids formed', Std.ExtTreeMap.getD_eq_getD_getElem?, this, ← Std.ExtTreeMap.getD_eq_getD_getElem?]; exact owned
  have inner : SameInside x s t := inside_beside adds (fun above => unlies inside above) (adds.runless cancelable.alike.runless) cancelable.alike.runless reads (fun key below => closed key (.inr ⟨x, ending.region, below⟩)) helds'
  have started : CancelStart ctx v id x o s t := ⟨site rfl (.inl .taking) (.inl .transition),
    ⟨formed', adds.runless cancelable.alike.runless, closed, fun y within i below => helds' i (only y within ▸ below)⟩, recordT, ownedT, inner⟩
  exact ⟨⟨unseeded, started.site, ⟨started.self.held, ending.keyed, seizedT, interior_beside formed formed' adds seized.record idle ending.interior⟩, unheld rfl ⟨o, cancelable.record⟩ held, untokened free⟩, started⟩

theorem bare_survives {id : OccurrenceId} {o : Occurrence} {q : Own} (bound : VarsBound s) (a : (Kind.bare id o).Known ctx v s) (spared : Spared ctx v (Kind.bare id o) q s t) : (Kind.bare id o).Known ctx v t ∧ (Kind.bare id o).Holds ctx v s t := by
  have ⟨formed, rest', adds, _, same, waits, unlies, site, untokened, home, helds, unheld⟩ := spared
  have formed' := rest'.formed
  obtain ⟨unseeded, site', baring, held, free⟩ := a
  have seized := baring.seized
  have idle : q.acts ≠ some id := spared.idles id rfl
  have bareable := baring.bareable
  have none_ := K5bBared.unowned formed bareable.owned
  have reads : ∀ c, BareReads id o (taken v s) c → c ≠ .running → c.Agree s t := fun c read own => same (.inl (.inr read)) own
  have inArea : ∀ c, WipeWrites (cancelArea id (taken v s)) (taken v s) c → ¬ c.Scan → c ≠ .running → c.Agree s t := fun c written keyed own => reads c (.withdrawn (.own written keyed)) own
  have seizedT : Seized ctx t id := seized_beside formed formed' adds idle waits (fun c asks => by
    cases asks with
    | record => exact reads _ (.gone .record) nofun
    | scope => exact same (.inr (.inr (.inl rfl))) nofun
    | owned found at_ => exact inArea _ (.item found (.inl at_)) (fun no => no) nofun
    | hung hung => exact inArea _ (.hosted rfl (.item hung)) (fun no => no) nofun
    | hangs hung => exact inArea _ (.hosted rfl (.record hung)) (fun no => no) nofun) seized
  have closed : ∀ key, (cancelArea id s).closes key → t.openItems[key]? = s.openItems[key]? := fun key closes => by
    rcases closes with at_ | ⟨y, within, _⟩
    · exact region_same (fun e found => (adds.item_old seized.record idle found (.inl at_)).imp fun _ there => there.1) fun e stood => by
        have := inArea (.item key) (.item (item := e) stood (.inl at_)) (fun no => no) nofun; simpa only [Cell.Agree] using this
    · exact (none_ y within).elim
  have recordT : t.occurrenceMap[id]? = some o := by have := reads (.record id) (.gone .record) nofun; simp only [Cell.Agree] at this; exact this.trans bareable.record
  have ownedT : (t.ownedBy id).map (·.id) = [] := by
    have := reads (.owners id) (.withdrawn (.asks rfl)) nofun
    simp only [Cell.Agree] at this
    have owned := bareable.owned
    rw [owned_ids formed] at owned
    rw [owned_ids formed', Std.ExtTreeMap.getD_eq_getD_getElem?, this, ← Std.ExtTreeMap.getD_eq_getD_getElem?]; exact owned
  have started : BareStart ctx v id o s t := ⟨site rfl (.inl .taking) (.inl .transition),
    ⟨formed', adds.runless bareable.alike.runless, closed, fun y within i below => (none_ y within).elim⟩, recordT, ownedT⟩
  exact ⟨⟨unseeded, started.site, ⟨started.self.held, baring.keyed, seizedT⟩, unheld rfl ⟨o, bareable.record⟩ held, untokened free⟩, started⟩

theorem pass_survives {o : Occurrence} {flows : List FlowId} {type_ : String} {q : Own} (bound : VarsBound s) (a : (Kind.pass o flows type_).Known ctx v s) (spared : Spared ctx v (Kind.pass o flows type_) q s t) : (Kind.pass o flows type_).Known ctx v t ∧ (Kind.pass o flows type_).Holds ctx v s t := by
  have ⟨formed, rest', adds, _, same, waits, unlies, site, untokened, home, helds, unheld⟩ := spared
  have formed' := rest'.formed
  obtain ⟨unseeded, passer, start, stands, held, free⟩ := a
  have idle : q.acts ≠ some o.id := spared.idles o.id rfl
  have record : ∃ r, s.occurrenceMap[o.id]? = some r := ⟨o, start.record⟩
  have started : PassStart ctx v o flows t := by
    refine ⟨site rfl (.inl (.rim .taking)) (.inl (.rim .transition)), ?_, fun other inside => ?_, ?_, ?_⟩
    · have := same (.inl (.inr (.gone .record))) nofun; simp only [Cell.Agree] at this; exact this.trans start.record
    · obtain ⟨key, found⟩ := mem_itemList.mp inside
      have named := formed'.distinct.items _ _ found
      have old : ∀ {on : key.occurrence = o.id ∨ other.attachedTo = some o.id}, False := fun {on} => by
        obtain ⟨before, there, hangs⟩ := adds.item_old record idle found on
        have named' := formed.distinct.items _ _ there
        obtain ⟨no, no'⟩ := start.bare before (mem_itemList.mpr ⟨_, there⟩)
        exact on.elim (fun same => no (by rw [named']; exact same)) fun same => no' (hangs.trans same)
      exact ⟨fun at_ => old (on := .inl (named ▸ at_)), fun at_ => old (on := .inr at_)⟩
    · refine Std.ExtTreeMap.ext_getElem? fun y => ?_
      cases found : (t.owners.getD o.id ∅)[y]? with
      | none => simp
      | some a =>
        have := adds.region_old formed formed' record idle (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl))
        rw [start.unowning] at this; simp at this
    · cases found : t.slots.multiInstanceMap[o.id]? with
      | none => rfl
      | some run =>
        rcases adds.bodies _ _ found with ⟨_, no, _⟩ | ⟨_, new⟩
        · rw [start.unlooped] at no; cases no
        · exact new.elim (fun no => by rw [start.record] at no; cases no) fun no => absurd no idle
  exact ⟨⟨unseeded, passer, started, home, unheld rfl record held, untokened free⟩, started⟩

theorem begin_survives {task : ElementId} {scope : ScopeOccurrenceId} {header : Header} {payload : ActivityPayload} {work : UserWork} {type_ : String} {q : Own} (bound : VarsBound s) (a : (Kind.begin task scope header payload work type_).Known ctx v s) (spared : Spared ctx v (Kind.begin task scope header payload work type_) q s t) : (Kind.begin task scope header payload work type_).Known ctx v t ∧ (Kind.begin task scope header payload work type_).Holds ctx v s t := by
  have ⟨formed, rest', adds, _, same, waits, unlies, site, untokened, home, helds, unheld⟩ := spared
  have formed' := rest'.formed
  obtain ⟨unseeded, plain, typed, start, free⟩ := a
  have started : BeginStart ctx v task scope t := ⟨site rfl (.inl .taking) (.inl .transition), home, adds.bound bound, adds.runless start.runless⟩
  exact ⟨⟨unseeded, plain, typed, started, untokened free⟩, started⟩

theorem job_survives {flow : FlowId} {scope : ScopeOccurrenceId} {source : Option FlowSource} {element : ElementId} {q : Own} (bound : VarsBound s) (a : (Kind.job flow scope source element).Known ctx v s) (spared : Spared ctx v (Kind.job flow scope source element) q s t) : (Kind.job flow scope source element).Known ctx v t ∧ (Kind.job flow scope source element).Holds ctx v s t := by
  have ⟨formed, rest', adds, _, same, waits, unlies, site, untokened, home, helds, unheld⟩ := spared
  have formed' := rest'.formed
  obtain ⟨unseeded, target, marked, goes, start, runless⟩ := a
  have started : K5bUnit.Site ctx v flow scope source t := by
    refine ⟨rest', ?_, ?_⟩
    · have := same (.inr (.inl rfl)) nofun; simp only [Cell.Agree] at this; exact this.trans start.queued
    · have := same (c := .transition v) (.inl (.inl .transition)) nofun; simp only [Cell.Agree] at this
      exact (Std.ExtTreeMap.contains_eq_isSome_getElem?.trans (this ▸ rfl)).trans (Std.ExtTreeMap.contains_eq_isSome_getElem?.symm.trans start.unrun)
  exact ⟨⟨unseeded, target, marked, goes, started, adds.runless runless⟩, started⟩

theorem enter_survives {flow : FlowId} {scope : ScopeOccurrenceId} {source : Option FlowSource} {task : ElementId} {header : Header} {payload : ActivityPayload} {work : UserWork} {type_ : String} {q : Own} (bound : VarsBound s) (a : (Kind.enter flow scope source task header payload work type_).Known ctx v s) (spared : Spared ctx v (Kind.enter flow scope source task header payload work type_) q s t) : (Kind.enter flow scope source task header payload work type_).Known ctx v t ∧ (Kind.enter flow scope source task header payload work type_).Holds ctx v s t := by
  have ⟨formed, rest', adds, _, same, waits, unlies, site, untokened, home, helds, unheld⟩ := spared
  have formed' := rest'.formed
  obtain ⟨unseeded, target, unmarked, plain, typed, start⟩ := a
  have started : K5bArrived.ArriveStart ctx v flow scope source t := by
    refine ⟨⟨rest', ?_, ?_⟩, adds.bound bound, adds.runless start.runless⟩
    · have := same (.inr (.inl rfl)) nofun; simp only [Cell.Agree] at this; exact this.trans start.site.queued
    · have := same (c := .transition v) (.inl (.own .transition)) nofun; simp only [Cell.Agree] at this
      exact (Std.ExtTreeMap.contains_eq_isSome_getElem?.trans (this ▸ rfl)).trans (Std.ExtTreeMap.contains_eq_isSome_getElem?.symm.trans start.site.unrun)
  exact ⟨⟨unseeded, target, unmarked, plain, typed, started⟩, started⟩

theorem guard_survives {flow : FlowId} {scope : ScopeOccurrenceId} {source : Option FlowSource} {task : ElementId} {header : Header} {payload : ActivityPayload} {work : UserWork} {type_ : String} {q : Own} (bound : VarsBound s) (a : (Kind.guard flow scope source task header payload work type_).Known ctx v s) (spared : Spared ctx v (Kind.guard flow scope source task header payload work type_) q s t) : (Kind.guard flow scope source task header payload work type_).Known ctx v t ∧ (Kind.guard flow scope source task header payload work type_).Holds ctx v s t := by
  have ⟨formed, rest', adds, _, same, waits, unlies, site, untokened, home, helds, unheld⟩ := spared
  have formed' := rest'.formed
  obtain ⟨unseeded, target, unmarked, plain, typed, start⟩ := a
  have started : K5bArrived.ArriveStart ctx v flow scope source t := by
    refine ⟨⟨rest', ?_, ?_⟩, adds.bound bound, adds.runless start.runless⟩
    · have := same (.inr (.inl rfl)) nofun; simp only [Cell.Agree] at this; exact this.trans start.site.queued
    · have := same (c := .transition v) (.inl ⟨.inl (.own .transition), nofun⟩) nofun; simp only [Cell.Agree] at this
      exact (Std.ExtTreeMap.contains_eq_isSome_getElem?.trans (this ▸ rfl)).trans (Std.ExtTreeMap.contains_eq_isSome_getElem?.symm.trans start.site.unrun)
  exact ⟨⟨unseeded, target, unmarked, plain, typed, started⟩, started⟩

theorem nest_survives {flow : FlowId} {scope : ScopeOccurrenceId} {source : Option FlowSource} {sub : ElementId} {header : Header} {payload : ScopePayload} {start : ElementId} {type_ : String} {q : Own} (bound : VarsBound s) (a : (Kind.nest flow scope source sub header payload start type_).Known ctx v s) (spared : Spared ctx v (Kind.nest flow scope source sub header payload start type_) q s t) : (Kind.nest flow scope source sub header payload start type_).Known ctx v t ∧ (Kind.nest flow scope source sub header payload start type_).Holds ctx v s t := by
  have ⟨formed, rest', adds, _, same, waits, unlies, site, untokened, home, helds, unheld⟩ := spared
  have formed' := rest'.formed
  obtain ⟨unseeded, target, unmarked, plain, typed, start_⟩ := a
  have started : K5bArrived.ArriveStart ctx v flow scope source t := by
    refine ⟨⟨rest', ?_, ?_⟩, adds.bound bound, adds.runless start_.runless⟩
    · have := same (.inr (.inl rfl)) nofun; simp only [Cell.Agree] at this; exact this.trans start_.site.queued
    · have := same (c := .transition v) (.inl (.own .transition)) nofun; simp only [Cell.Agree] at this
      exact (Std.ExtTreeMap.contains_eq_isSome_getElem?.trans (this ▸ rfl)).trans (Std.ExtTreeMap.contains_eq_isSome_getElem?.symm.trans start_.site.unrun)
  exact ⟨⟨unseeded, target, unmarked, plain, typed, started⟩, started⟩

theorem dial_survives {flow : FlowId} {scope : ScopeOccurrenceId} {source : Option FlowSource} {task : ElementId} {header : Header} {payload : ActivityPayload} {work : CallWork} {called : K5bCalls.Calling} {type_ : String} {q : Own} (bound : VarsBound s) (a : (Kind.dial flow scope source task header payload work called type_).Known ctx v s) (spared : Spared ctx v (Kind.dial flow scope source task header payload work called type_) q s t) : (Kind.dial flow scope source task header payload work called type_).Known ctx v t ∧ (Kind.dial flow scope source task header payload work called type_).Holds ctx v s t := by
  have ⟨formed, rest', adds, _, same, waits, unlies, site, untokened, home, helds, unheld⟩ := spared
  have formed' := rest'.formed
  obtain ⟨unseeded, target, unmarked, plain, typed, start_⟩ := a
  have started : K5bArrived.ArriveStart ctx v flow scope source t := by
    refine ⟨⟨rest', ?_, ?_⟩, adds.bound bound, adds.runless start_.runless⟩
    · have := same (.inr (.inl rfl)) nofun; simp only [Cell.Agree] at this; exact this.trans start_.site.queued
    · have := same (c := .transition v) (.inl (.own .transition)) nofun; simp only [Cell.Agree] at this
      exact (Std.ExtTreeMap.contains_eq_isSome_getElem?.trans (this ▸ rfl)).trans (Std.ExtTreeMap.contains_eq_isSome_getElem?.symm.trans start_.site.unrun)
  exact ⟨⟨unseeded, target, unmarked, plain, typed, started⟩, started⟩

/-- **Survival, once for every two kinds**: a pending unit is known after any other that lies apart, by its cells and by what the other adds. -/
theorem Known.survives (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (mixed : Mixed ctx s) (called : CalledOnce s) (bound : VarsBound s) {k j : Kind} (a : k.Known ctx v s) (c : j.Known ctx w s)
    (sep : Sep s k.own j.own) (unrelated : Unrelated v w) (ran : j.next.run ctx w s = .ok t) : k.Known ctx v t ∧ k.Holds ctx v s t := by
  have rest := c.site.rest
  have formed := rest.formed
  have formed' := (c.mixed wired asked mixed ran).placed.1
  have adds := c.adds wired ran
  have tells := a.tells wired
  have tells' := c.tells wired
  have apart := (tells_apart formed (idle_of rest) called tells tells' sep unrelated a.seat c.seat).2
  have same : ∀ {c}, (k.wide ctx v s).reads c → c ≠ .running → c.Agree s t := fun reads own => c.still wired ran fun written => apart _ written own reads
  have rest' : Rested ctx.program t := ⟨formed', adds.compact, adds.quiet, adds.running⟩
  have waits := tells'.waits
  have unlies : ∀ {x z}, k.own.region s x → Above z x → ¬ Lies j.own s z := fun inside above lies => (sep.clear _ inside).1 (lies _ (region_stands formed inside).1 above)
  have site : ∀ {next : Signal}, k.next = .signal next → (k.foot ctx v s).reads (.signal v) → (k.foot ctx v s).reads (.transition v) → Site ctx v next t := fun {next} work one two => by
    have queued : s.queuedSignals[v]? = some next := by have := a.site.queued; rw [work] at this; exact this
    refine ⟨rest', ?_, ?_⟩
    · have := same (.inl one) nofun; simp only [Cell.Agree] at this; exact this.trans queued
    · have := same (.inl two) nofun; simp only [Cell.Agree] at this
      exact (Std.ExtTreeMap.contains_eq_isSome_getElem?.trans (this ▸ rfl)).trans (Std.ExtTreeMap.contains_eq_isSome_getElem?.symm.trans a.site.unrun)
  have untokened : s.queuedTokens[v]? = none → t.queuedTokens[v]? = none := fun none_ => by have := same (.inr (.inl rfl)) nofun; simp only [Cell.Agree] at this; exact this.trans none_
  have home : k.own.home ∈ t.scopeMap := by
    have := same (.inr (.inr (.inl rfl))) nofun; simp only [Cell.Agree] at this
    exact Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (this ▸ Std.ExtTreeMap.mem_iff_isSome_getElem?.mp tells.calm.homes)
  have helds : ∀ (i : OccurrenceId), (∃ x, k.own.region s x ∧ Above i.scope x) → (∀ e, s.slots.heldMap[i]? = some e → (k.wide ctx v s).reads (.held i)) → t.slots.heldMap[i]? = s.slots.heldMap[i]? := fun i ⟨x, inside, above⟩ reads =>
    region_same (fun e found => (adds.held i e found).elim id fun new => absurd new.1 (unlies inside above)) fun e stood => by have := same (reads e stood) nofun; simpa only [Cell.Agree] using this
  have unheld : ∀ {i : OccurrenceId}, k.own.acts = some i → (∃ o, s.occurrenceMap[i]? = some o) → s.slots.heldMap[i]? = none → t.slots.heldMap[i]? = none := fun {i} acts ⟨o, record⟩ none_ => by
    cases found : t.slots.heldMap[i]? with
    | none => rfl
    | some e =>
      rcases adds.held i e found with ⟨_, no⟩ | ⟨_, new⟩
      · rw [none_] at no; cases no
      · exact new.elim (fun no => by rw [record] at no; cases no) fun no => absurd no (sep.acts i acts)
  have spared : Spared ctx v k j.own s t := ⟨formed, rest', adds, sep.acts, same, waits, unlies, site, untokened, home, helds, unheld⟩
  cases k with
  | fire => exact fire_survives bound a spared
  | cancel => exact cancel_survives bound a spared
  | bare => exact bare_survives bound a spared
  | pass => exact pass_survives bound a spared
  | begin => exact begin_survives bound a spared
  | job => exact job_survives bound a spared
  | enter => exact enter_survives bound a spared
  | guard => exact guard_survives bound a spared
  | nest => exact nest_survives bound a spared
  | dial => exact dial_survives bound a spared

end Kind

end K5bGeneral
