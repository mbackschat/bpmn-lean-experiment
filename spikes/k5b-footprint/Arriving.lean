module

public import Meeting
public import Closes
public import Paths
public import Mingling
public import Passers
public import Homing

import all Homing
import all Mingling
import all Passers
import all Neighbours
import all Mixing
import all EqualLeave
import all EqualEffect
import all Tended
import all Broods
import all Meeting
import all Paths
import all Closes
import all Queued
import all Lanes
import all Allots
import all Passages
import all Throughs
import all Crossing
import all Exits
import all Closers
import all Born
import all Lines
import all Kinds
import all Batch
import all Survive
import all Inner
import all Solo
import all Signalled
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
import all Accounts
import all Fork
import all Alone
import all Twins
import all Ties
import all Exchange
import all Growing
import all Due
import all Heirs
import all Tells
import all Bared
import all Arrived
import all Begun
import all Strands
import all Kernel.State.ParkedOrder
import all Kernel.Laws.State
import all Kernel.Step.Order
import all Kernel.Step.Offer

/-!
# Spike (K5b, eleventh pilot): a token that arrives at a plain User Task

The unit queues nothing: it leaves an occurrence and an item that wait for a completion. A state of the class stays one, and the lineage loses an item.
-/

@[expose] public section

namespace K5bArrived

open Kernel Kernel.Step Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bOffered K5bUnit K5bStages K5bPlain K5bWaking K5bWipes K5bCarried K5bLeaves K5bOpens
open Kernel.Laws.State hiding ordered HangsOn Fired
open Kernel.Laws.Step (journalDraft_eq groupsFresh_nil queueReleases_eq)
open K5bAccuracy (Wired)
open K5bBegun (PlainTask beginEffect TaskReads TaskWrites taskCells task_covers)

local instance waitsArriving : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t : State} {v : UnitKey} {flow : FlowId} {source : Option FlowSource} {task : ElementId} {scope : ScopeOccurrenceId} {header : Header} {payload : ActivityPayload} {work : UserWork} {type_ : String}

theorem waits_new (state : State) (kind : OpenKind) (o : Occurrence) : (state.openItem kind o).queuedSignals = state.queuedSignals ∧ (state.openItem kind o).interrupted = state.interrupted ∧
    ((state.openItem kind o).transitions = state.transitions ∧ (state.openItem kind o).status = state.status) ∧
    ∃ item : OpenItem, item.site = .wait ∧ item.scope = o.scope ∧ (state.openItem kind o).openItems = state.openItems.insert item.id item := by
  rw [openItem_eq, putItem_eq]
  exact ⟨rfl, rfl, ⟨rfl, rfl⟩, _, rfl, rfl, rfl⟩

theorem ended_rest {w : State} (quiet : releases ctx w.writes w = []) : (ended ctx v flow scope task w).queuedSignals = w.queuedSignals ∧ (ended ctx v flow scope task w).interrupted = w.interrupted ∧ (ended ctx v flow scope task w).openItems = w.openItems ∧
    (ended ctx v flow scope task w).status = w.status ∧ ∀ x : UnitKey, x ≠ v → (ended ctx v flow scope task w).transitions[x]? = w.transitions[x]? := by
  refine ⟨?_, ?_, ?_, ?_, fun x other => ?_⟩
  iterate 4 simp [ended, writeEnded, quiet, queueBatch_grouped_eq, Laws.Step.journalDraft_eq]
  simp only [ended, writeEnded, quiet, queueBatch_grouped_eq, Laws.Step.journalDraft_eq]
  rw [Std.ExtTreeMap.getElem?_insert, ite_eq_right (fun same => other (Std.LawfulEqCmp.eq_of_compare same).symm)]

theorem opened_rest (s : State) : (openedTask v flow task scope type_ s).1.queuedSignals = s.queuedSignals ∧ (openedTask v flow task scope type_ s).1.interrupted = s.interrupted ∧
    (openedTask v flow task scope type_ s).1.transitions = s.transitions ∧ (openedTask v flow task scope type_ s).1.status = s.status := by
  simp [openedTask, beginOccurrence_eq, takeToken_eq]

/-- What `arrive_leaves` does not say: no signal queued, no mark, the other units' past, and the item its own occurrence's wait. -/
theorem arrive_rest (wired : Wired ctx) (plain : PlainTask ctx task header payload work) (typed : ctx.program.sourceType? task = some type_) (target : ctx.program.target? flow = some task)
    (unmarked : (ctx.program.element? task).any (·.jobBefore) = false) (unseeded : v ≠ .ofRoot .seed) (start : ArriveStart ctx v flow scope source s)
    (ran : tokenUnit Registry.hooks ctx v (.flow flow scope source) s = .ok t) :
    t.queuedSignals = s.queuedSignals ∧ t.interrupted = s.interrupted ∧ (t.status = s.status ∧ ∀ w : UnitKey, w ≠ v → t.transitions[w]? = s.transitions[w]?) ∧
      ∃ item : OpenItem, item.site = .wait ∧ item.scope = scope ∧ t.openItems = s.openItems.insert item.id item := by
  obtain ⟨_, stages⟩ := arrive_stages wired plain typed target unmarked unseeded s start
  have whole : lift (tokenUnit Registry.hooks ctx v (.flow flow scope source)) s = .ok (t, ()) := lift_ok.mpr ran
  rw [stages] at whole
  cases made : behaves ctx v flow task scope header payload (openedTask v flow task scope type_ s).1 with
  | error e => simp [andThen, lift, made, Except.map, Except.mapError] at whole
  | ok w =>
    have quiet := Arrives.quiet plain ⟨s, start, rfl⟩ made
    simp only [andThen, lift, made, Except.map, Except.mapError, Except.ok.injEq, Prod.mk.injEq, and_true] at whole
    subst whole
    obtain ⟨detail, shape⟩ := behaves_opens plain made
    obtain ⟨_, _, _, _, items, _⟩ := openedTask_kept (u := v) (f := flow) (d := task) (σ := scope) (type_ := type_) s
    have kept := opened_rest (v := v) (flow := flow) (task := task) (scope := scope) (type_ := type_) s
    obtain ⟨n1, n2, n4, item, wait, at_, n3⟩ := waits_new (openedTask v flow task scope type_ s).1 (.userTask detail) (begunTask v flow task scope)
    rw [← shape] at n1 n2 n3 n4
    have none_ : releases ctx w.writes w = [] := by rw [quiet.unwritten]; simp [releases]
    obtain ⟨f1, f2, f3, f4, f5⟩ := ended_rest (v := v) (flow := flow) (scope := scope) (task := task) none_
    exact ⟨f1.trans (n1.trans kept.1), f2.trans (n2.trans kept.2.1), ⟨f4.trans (n4.2.trans kept.2.2.2), fun x other => (f5 x other).trans (by rw [n4.1, kept.2.2.1])⟩, item, wait, at_, f3.trans (n3.trans (by rw [items]))⟩

end K5bArrived

namespace K5bLanes

open Kernel Kernel.Step Kernel.Proofs.Concurrency.Equal
open Kernel.Laws.State hiding ordered HangsOn Fired
open Kernel.Laws.Flow (WorkUnit Account Shared Walked Targets AwaitsStimulus SplitClosing Continuing Handler)
open Kernel.Proofs.Concurrency.Ghost
open Kernel.Proofs.Concurrency.Paired (Item Lineage)
open K5bGeneral (Whole)
open K5bAccuracy (Wired)
open K5bTwins (Busies)

local instance waitsArrivals : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {R : ElementId → Prop} {s t : State} {v : UnitKey}

/-- **A plain User Task a token stops at.** What its begin reads is nothing: a write beside it changes nothing there. -/
structure Halts (ctx : Ctx) (e : ElementId) (header : Header) (payload : ActivityPayload) (work : UserWork) (type_ : String) : Prop where
  plain : K5bBegun.PlainTask ctx e header payload work
  typed : ctx.program.sourceType? e = some type_
  unmarked : (ctx.program.element? e).any (·.jobBefore) = false
  unread : ∀ name, ¬ Laws.IL.Holds (beginReads ctx.program (.activity header payload)) name

/-- What such a unit leaves. -/
structure Halted (v : UnitKey) (scope : ScopeOccurrenceId) (o : Occurrence) (item : OpenItem) (s t : State) : Prop where
  slots : t.slots = s.slots
  scopes : t.scopeMap = s.scopeMap
  tokens : t.queuedTokens = s.queuedTokens.erase v
  signals : t.queuedSignals = s.queuedSignals
  records : t.occurrenceMap = s.occurrenceMap.insert o.id o
  items : t.openItems = s.openItems.insert item.id item
  marks : t.interrupted = s.interrupted
  ran : ∀ w : UnitKey, w ≠ v → t.transitions[w]? = s.transitions[w]?
  status : t.status = s.status
  named : item.id.occurrence = o.id
  waits : item.site = .wait
  within : item.scope = scope
  /-- The occurrence is new. -/
  absent : s.occurrenceMap[o.id]? = none
  own : o.begun = true ∧ o.scope = scope ∧ o.role = .element ∧ o.continuation = .flow

theorem halted_of (wired : Wired ctx) {e : ElementId} {header : Header} {payload : ActivityPayload} {work : UserWork} {type_ : String} (halts : Halts ctx e header payload work type_) {flow : FlowId} {scope : ScopeOccurrenceId} {source : Option FlowSource}
    (target : ctx.program.target? flow = some e) (unseeded : v ≠ .ofRoot .seed) (start : K5bArrived.ArriveStart ctx v flow scope source s) (ran : tokenUnit Registry.hooks ctx v (.flow flow scope source) s = .ok t) :
    ∃ item, Halted v scope (begunTask v flow e scope) item s t := by
  obtain ⟨scopes, slots, -, tokens, ⟨item, named, -, items⟩, records, -, -, -⟩ := K5bArrived.arrive_leaves wired halts.plain halts.typed target halts.unmarked unseeded start ran
  obtain ⟨signals, marks, ⟨status, past⟩, item', waits, within, items'⟩ := K5bArrived.arrive_rest wired halts.plain halts.typed target halts.unmarked unseeded start ran
  have same : item' = item := by
    have formed := start.site.rest.formed
    have here : t.openItems[item.id]? = some item := by rw [items]; simp
    rw [items', Std.ExtTreeMap.getElem?_insert] at here
    split at here
    · exact Option.some.inj here
    · obtain ⟨r, inside, is_, _⟩ := formed.owned.itemOccurrences item (mem_itemList.mpr ⟨_, here⟩)
      obtain ⟨k, found⟩ := mem_occurrenceList.mp inside
      have keyed := formed.distinct.occurrencesKeyed _ _ found
      rw [← keyed, is_, named, start.absent unseeded] at found; cases found
  subst same
  exact ⟨item', slots, scopes, tokens, signals, records, items, marks, past, status, named, waits, within, start.absent unseeded, rfl, rfl, rfl, rfl⟩

variable {scope : ScopeOccurrenceId} {o : Occurrence} {item : OpenItem}

theorem Halted.fewer (halted : Halted v scope o item s t) {key : UnitKey} {token : Token} (found : t.queuedTokens[key]? = some token) : s.queuedTokens[key]? = some token ∧ key ≠ v := by
  rw [halted.tokens, Std.ExtTreeMap.getElem?_erase] at found
  split at found
  · cases found
  · rename_i other; exact ⟨found, fun same => other (by simp [same])⟩

theorem Halted.record (halted : Halted v scope o item s t) {id : OccurrenceId} {r : Occurrence} (found : t.occurrenceMap[id]? = some r) : r = o ∧ id = o.id ∨ s.occurrenceMap[id]? = some r := by
  rw [halted.records, Std.ExtTreeMap.getElem?_insert] at found
  split at found
  · rename_i same; cases found; exact .inl ⟨rfl, (Std.LawfulEqCmp.eq_of_compare same).symm⟩
  · exact .inr found

theorem Halted.opened_ (halted : Halted v scope o item s t) {key : ItemKey} {one : OpenItem} (found : t.openItems[key]? = some one) : one = item ∨ s.openItems[key]? = some one := by
  rw [halted.items, Std.ExtTreeMap.getElem?_insert] at found
  split at found
  · cases found; exact .inl rfl
  · exact .inr found

theorem Halted.keeps (halted : Halted v scope o item s t) {id : OccurrenceId} {r : Occurrence} (found : s.occurrenceMap[id]? = some r) : t.occurrenceMap[id]? = some r := by
  rw [halted.records, Std.ExtTreeMap.getElem?_insert, ite_eq_right (fun same => ?_)]
  · exact found
  · rw [← Std.LawfulEqCmp.eq_of_compare same, halted.absent] at found; cases found

theorem Halted.free (halted : Halted v scope o item s t) : item.passive = false ∧ item.attachedTo = none := by
  rw [openItem_passive_def, openItem_attachedTo_def, halted.waits]; exact ⟨rfl, rfl⟩

theorem Halted.ownerless (halted : Halted v scope o item s t) (formed : WellFormed ctx.program s) {y : ScopeOccurrenceId} {e : ScopeOccurrence} (found : s.scopeMap[y]? = some e) : e.occurrence ≠ some o.id := fun named => by
  obtain ⟨r, inside, same, _⟩ := formed.owned.scopeOwners e (mem_scopeList.mpr ⟨y, found⟩) _ named
  obtain ⟨k, there⟩ := mem_occurrenceList.mp inside
  rw [← formed.distinct.occurrencesKeyed _ _ there, same, halted.absent] at there; cases there

/-- What stands of the Sub-Processes is as it was. -/
theorem Seated.halts (seated : Seated ctx.program s) (formed : WellFormed ctx.program s) (halted : Halted v scope o item s t) : Seated ctx.program t := fun x entry r element outer found owns record declared rootless around => by
  rw [halted.scopes] at found around
  rcases halted.record record with ⟨same, _⟩ | old
  · rw [same] at owns; exact (halted.ownerless formed found owns).elim
  · exact seated x entry r element outer found owns old declared rootless around

/-- **The state's facts are kept.** -/
theorem Flat.halts (flat : Flat ctx R s) (whole : Whole ctx t) (rest : Rested ctx.program t) (halted : Halted v scope o item s t) (shaped : ∃ (p : UnitKey) (i : Nat), v = p.tokenUnit i) : Flat ctx R t := by
  refine ⟨whole, rest, halted.slots ▸ flat.unlooped, halted.slots ▸ flat.runless, halted.slots ▸ flat.unretained, halted.slots ▸ flat.unheld, halted.slots ▸ flat.unparked, halted.marks ▸ flat.unmarked, fun key one found => ?_, fun id r found => ?_, fun key token found => flat.tokens _ _ (halted.fewer found).1,
    halted.signals ▸ flat.signals, fun x entry w found rootless keyed => ?_, fun x entry found rootless => ?_, fun x entry h found named one inside => ?_, fun key flow σ source found target lands entry stands rootless => ?_, by rw [halted.scopes, halted.signals]; exact flat.starts, by rw [halted.scopes, halted.signals]; exact flat.stands, by rw [halted.scopes]; exact flat.sole⟩
  · rcases halted.opened_ found with rfl | old
    · exact halted.free.1
    · exact flat.itemless _ _ old
  · rcases halted.record found with ⟨rfl, _⟩ | old
    · exact halted.own.1
    · exact flat.begun _ _ old
  · rw [halted.scopes] at found
    obtain ⟨-, noToken, -, -⟩ := idleUnit_other (ctx := ctx) keyed
    obtain ⟨p, i, is_⟩ := shaped
    rw [halted.ran w fun same => noToken p i (same.trans is_)]
    exact flat.unrun x entry w found rootless keyed
  · rw [halted.scopes] at found
    obtain ⟨a, b, r, c, d, more⟩ := flat.rooms _ _ found rootless
    exact ⟨a, b, r, c, halted.keeps d, more⟩
  · rw [halted.scopes] at found
    obtain ⟨key, there⟩ := mem_itemList.mp inside
    rcases halted.opened_ there with rfl | old
    · refine ⟨fun same => halted.ownerless flat.rest.formed found (by rw [← halted.named, same]; exact named), fun same => ?_⟩
      rw [halted.free.2] at same; cases same
    · exact flat.unhosted _ _ _ found named _ (mem_itemList.mpr ⟨key, old⟩)
  · rw [halted.scopes] at stands
    exact flat.level _ _ _ _ (halted.fewer found).1 _ lands _ stands rootless

/-- **It takes its item from the lineage**, and makes none idle. -/
theorem Lined.halts (flat : Flat ctx R s) (flat' : Flat ctx R t) (halted : Halted v scope o item s t) {flow : FlowId} {source : Option FlowSource} (queued : s.queuedTokens[v]? = some (.flow flow scope source)) {g : Lineage ctx.program} (lined : Lined ctx.program R s g) :
    ∃ g', Lined ctx.program R t g' := by
  have batchless : ∀ {u : State}, Rested ctx.program u → u.batchTokens = [] := fun rest => by have run := rest.running; simp only [runningOf, Prod.mk.injEq] at run; exact run.2.2.1
  refine lined.carried (x := .token v) (born := fun _ => False) (ext := fun _ => []) ⟨_, queued⟩ (fun ⟨_, still⟩ => (halted.fewer still).2 rfl) (fun y there _ => ?_) (fun _ _ no => no.elim) (fun _ _ no => nomatch no) fun _ _ _ _ no => no.elim
  cases y with
  | parked => exact there.elim
  | token key =>
    obtain ⟨token, found⟩ := there
    have was := (halted.fewer found).1
    exact ⟨⟨token, was⟩, fun unit ⟨flow, scope, src, at_, reached⟩ => ⟨flow, scope, src, by rw [found, ← was]; exact at_, reached⟩⟩
  | signal key =>
    obtain ⟨signal, found⟩ := there
    rw [halted.signals] at found
    exact ⟨⟨signal, found⟩, fun unit ⟨request, el, at_, reached⟩ => ⟨request, el, halted.signals ▸ at_, reached⟩⟩
  | idle y =>
    obtain ⟨idle, clear⟩ := there
    obtain ⟨entry, found, stands, free⟩ := (K5bTwins.idle_iff flat'.rest.formed (batchless flat'.rest)).mp idle
    have apart : y ≠ scope := fun same => free _ (.record (by rw [halted.records]; exact Std.ExtTreeMap.getElem?_insert_self) halted.own.1 (halted.own.2.1.trans same.symm))
    refine ⟨⟨(K5bTwins.idle_iff flat.rest.formed (batchless flat.rest)).mpr ⟨entry, halted.scopes ▸ found, stands, fun c busy => ?_⟩, halted.signals ▸ clear⟩, fun unit ⟨e', id, el, at_, more⟩ => ⟨e', id, el, halted.scopes ▸ at_, more⟩⟩
    cases busy with
    | @token k token at_ is_ =>
      refine free (.token k) (.token ?_ is_)
      rw [halted.tokens, Std.ExtTreeMap.getElem?_erase, ite_eq_right (fun eq => ?_)]
      · exact at_
      · rw [← Std.LawfulEqCmp.eq_of_compare eq, queued] at at_; cases at_; exact apart is_.symm
    | @item key one at_ waits is_ =>
      by_cases same : key = item.id
      · obtain ⟨r, inside, eq, _⟩ := flat.rest.formed.owned.itemOccurrences one (mem_itemList.mpr ⟨_, at_⟩)
        obtain ⟨k, there⟩ := mem_occurrenceList.mp inside
        rw [← flat.rest.formed.distinct.occurrencesKeyed _ _ there, eq, flat.rest.formed.distinct.items _ _ at_, same, halted.named, halted.absent] at there; cases there
      · refine free (.item key) (.item ?_ waits is_)
        rw [halted.items, Std.ExtTreeMap.getElem?_insert, ite_eq_right (fun eq => same (Std.LawfulEqCmp.eq_of_compare eq).symm)]; exact at_
    | record at_ begun is_ => exact free _ (.record (halted.keeps at_) begun is_)
    | scope at_ is_ => exact free _ (.scope (halted.scopes ▸ at_) is_)
    | parked at_ _ => rw [flat.unparked] at at_; simp at at_
    | held at_ _ => rw [flat.unheld] at at_; simp at at_

end K5bLanes

#print axioms K5bArrived.arrive_rest
#print axioms K5bLanes.Flat.halts
#print axioms K5bLanes.Lined.halts
