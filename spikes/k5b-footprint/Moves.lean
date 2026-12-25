module

public import Meeting
public import Closes
public import Paths
public import Mingling
public import Passers
public import Homing
public import Arriving

import all Homing
import all Arriving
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
# Spike (K5b, eleventh pilot): what one waiting unit does to a state of a path, and to what waits beside it

`Laid` is what a program owes: where a flow of the class leads, the element is run through or is a Sub-Process entered, and all that goes on from there
is of the class again. `Along` is what a state carries. Each waiting unit leaves such a state (`unit_moves`), and leaves every other waiting unit waiting
(`Shifted.waits`). No state is run here and no bound on the program is asked.
-/

@[expose] public section

namespace K5bLanes

open Kernel Kernel.Step Kernel.Laws.Step Kernel.Proofs.Concurrency Kernel.Proofs.Concurrency.Equal
open Kernel.Laws.State hiding ordered HangsOn Fired
open Kernel.Laws.Flow (Shared Targets Continuing Handler)
open Kernel.Proofs.Concurrency.Paired (Item Lineage)
open K5bGeneral K5bClosers
open K5bThroughs (queuing Through Sends)
open K5bTallied (tally Less)
open K5bAccuracy (Wired)
open K5bInner (inward)
open K5bTwins (Busies)
open Kernel.Feature.Flow (queued leaveSource)

local instance waitsMoves : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {R opens : ElementId → Prop} {good : FlowId → Prop} {s t : State} {v w : UnitKey} {x : ScopeOccurrenceId} {entry : ScopeOccurrence} {o : Occurrence}

/-! ## What stands -/

/-- An element where a token waits for a completion. -/
def Halting (ctx : Ctx) (e : ElementId) : Prop := ∃ header payload work type_, Halts ctx e header payload work type_

/-- **What the next opening reads of what stands**: each occurrence is a Sub-Process entered or a User Task that waits, at the level of its scope occurrence. -/
structure Stays (ctx : Ctx) (R : ElementId → Prop) (s : State) : Prop where
  levels : ∀ (id : OccurrenceId) o, s.occurrenceMap[id]? = some o → ∀ element, ctx.program.element? o.element = some element → o.scope ≠ State.root → ∀ outer, s.scopeMap[o.scope]? = some outer → element.header.parent = outer.element
  unattached : ∀ (key : ItemKey) item, s.openItems[key]? = some item → item.attachedTo = none
  uncalled : ∀ (x : ScopeOccurrenceId) entry, s.scopeMap[x]? = some entry → entry.calledInstance = none
  named : ∀ (id : OccurrenceId) o, s.occurrenceMap[id]? = some o → o.role = .element ∧ o.continuation = .flow ∧ (R o.element ∨ Halting ctx o.element)

/-- A unit keeps it whose new occurrence is such a one. -/
theorem Stays.next (stays : Stays ctx R s) (formed : WellFormed ctx.program s) (scopes : ∀ (z : ScopeOccurrenceId) e, t.scopeMap[z]? = some e → s.scopeMap[z]? = some e ∨ s.scopeMap[z]? = none ∧ e.calledInstance = none)
    (items : ∀ (key : ItemKey) item, t.openItems[key]? = some item → s.openItems[key]? = some item ∨ item.attachedTo = none)
    (records : ∀ (id : OccurrenceId) o, t.occurrenceMap[id]? = some o → s.occurrenceMap[id]? = some o ∨ (o.role = .element ∧ o.continuation = .flow ∧ (R o.element ∨ Halting ctx o.element)) ∧ o.scope ∈ scopeIds s ∧
      ∀ element, ctx.program.element? o.element = some element → o.scope ≠ State.root → ∀ outer, s.scopeMap[o.scope]? = some outer → element.header.parent = outer.element) : Stays ctx R t where
  levels id o found element declared rootless outer around := by
    have old : o.scope ∈ scopeIds s → s.scopeMap[o.scope]? = some outer := fun stands => by
      rcases scopes _ _ around with was | ⟨new, _⟩
      · exact was
      · obtain ⟨e, inside, same⟩ := List.mem_map.mp stands
        obtain ⟨k, there⟩ := mem_scopeList.mp inside
        rw [← formed.distinct.scopesKeyed _ _ there, same, new] at there; cases there
    rcases records _ _ found with was | ⟨_, stands, level⟩
    · exact stays.levels id o was element declared rootless outer (old (formed.owned.occurrenceScopes _ (mem_occurrenceList.mpr ⟨_, was⟩)))
    · exact level element declared rootless outer (old stands)
  unattached key item found := (items _ _ found).elim (stays.unattached key item) id
  uncalled x entry found := (scopes _ _ found).elim (stays.uncalled x entry) And.right
  named id o found := (records _ _ found).elim (stays.named id o) And.left

/-- What a token's unit begins stands at the token's level. -/
theorem token_level (flat : Flat ctx R s) {flow : FlowId} {scope : ScopeOccurrenceId} {source : Option FlowSource} {e : ElementId} (queued_ : s.queuedTokens[v]? = some (.flow flow scope source)) (target : ctx.program.target? flow = some e) :
    scope ∈ scopeIds s ∧ ∀ element, ctx.program.element? e = some element → scope ≠ State.root → ∀ outer, s.scopeMap[scope]? = some outer → element.header.parent = outer.element :=
  ⟨flat.rest.formed.owned.tokenScopes _ (List.mem_append_left _ (Laws.State.mem_values.mpr ⟨_, queued_⟩)), fun element declared rootless outer around => flat.level _ _ _ _ queued_ _ ⟨e, target, declared⟩ outer around rootless⟩

/-! ## The program -/

/-- An element that a token or a queued begin runs through in one unit. -/
structure Passes (ctx : Ctx) (R : ElementId → Prop) (good : FlowId → Prop) (e : ElementId) (element : Element) (type_ : String) (leave : Leave) (flows : List FlowId) : Prop where
  through : Through ctx e type_ leave flows
  passing : Passing ctx R e element (queued ctx false flows)
  onward : ∀ flow ∈ queued ctx false flows, good flow

/-- A Sub-Process that is entered, whose start is of the class. -/
structure Enters (ctx : Ctx) (R opens : ElementId → Prop) (sub : ElementId) (header : Header) (payload : ScopePayload) (start : ElementId) (type_ : String) : Prop where
  nesting : Nesting ctx R sub header payload start type_
  opens_ : opens start

/-- **What the program owes.** -/
structure Laid (ctx : Ctx) (R opens : ElementId → Prop) (good : FlowId → Prop) : Prop where
  onto : ∀ flow, good flow → ∃ e, ctx.program.target? flow = some e ∧
    ((∃ element type_ leave flows, Passes ctx R good e element type_ leave flows ∧ element.jobBefore = false ∧ ∀ v scope u, Sends ctx leave (begunTask v flow e scope) u) ∨ (∃ header payload start type_, Enters ctx R opens e header payload start type_) ∨ Halting ctx e)
  starts : ∀ e, opens e → ∃ element type_ leave flows, Passes ctx R good e element type_ leave flows ∧ ∀ v scope u, startsInstance u scope = false → Sends ctx leave (K5bBegun.made v e scope) u
  homes : Homeward ctx R
  leaves : ∀ (o : Occurrence) header payload type_ writes flows, R o.element → Model ctx o header payload type_ writes flows → ∀ flow ∈ queued ctx false flows, good flow

/-! ## The state -/

/-- **What a state carries.** -/
structure Along (ctx : Ctx) (R opens : ElementId → Prop) (good : FlowId → Prop) (s : State) : Prop where
  flat : Flat ctx R s
  lined : ∃ g, Lined ctx.program R s g
  seated : Seated ctx.program s
  tokens : ∀ (key : UnitKey) token, s.queuedTokens[key]? = some token → ∃ flow scope source, token = .flow flow scope source ∧ good flow
  signals : ∀ (key : UnitKey) signal, s.queuedSignals[key]? = some signal → ∃ e scope, signal = .begin (K5bBegun.asks e scope) ∧ opens e
  stays : Stays ctx R s

/-- That a unit waits, whether or not it is offered. -/
def Waits (s : State) : Enabled → Prop
  | .token key token => s.queuedTokens[key]? = some token
  | .signal key signal batch => s.queuedSignals[key]? = some signal ∧ batch = batchOf key
  | .idle entry => entry ∈ idleChecks s ∧ ∀ (key : UnitKey) request, s.queuedSignals[key]? = some (.begin request) → request.scope ≠ entry.id

def Keyed (v : UnitKey) : Enabled → Prop
  | .token key _ => key = v
  | .signal key _ _ => key = v
  | .idle entry => UnitKey.idleUnit? entry.id = some v

/-- The scope occurrence a unit ends. -/
def Closed (e : Enabled) (z : ScopeOccurrenceId) : Prop := ∃ entry, e = .idle entry ∧ z = entry.id

/-- The unit enters a Sub-Process of the class, and `begin_` is what it queues. -/
def Nests (ctx : Ctx) (R opens : ElementId → Prop) (e begin_ : Enabled) : Prop := ∃ v flow scope source sub header payload start type_, e = .token v (.flow flow scope source) ∧ ctx.program.target? flow = some sub ∧ Enters ctx R opens sub header payload start type_ ∧
  begin_ = .signal (v.signalUnit 0) (inward sub start v scope) (batchOf (v.signalUnit 0))

/-- **What a unit under `v` makes of what stands**: it works at one scope occurrence, which was busy. -/
structure Shifted (v : UnitKey) (e : Enabled) (s t : State) : Prop where
  ran : ∀ w : UnitKey, w ≠ v → t.transitions[w]? = s.transitions[w]?
  tokens : ∀ (key : UnitKey) token, key ≠ v → s.queuedTokens[key]? = some token → t.queuedTokens[key]? = some token
  signals : ∀ (key : UnitKey) signal, key ≠ v → s.queuedSignals[key]? = some signal → t.queuedSignals[key]? = some signal
  begins : ∀ (key : UnitKey) request, t.queuedSignals[key]? = some (.begin request) → s.queuedSignals[key]? = some (.begin request) ∨ s.scopeMap[request.scope]? = none
  stands : ∀ (z : ScopeOccurrenceId) entry, ¬ Closed e z → s.scopeMap[z]? = some entry → t.scopeMap[z]? = some entry
  status : t.status = s.status
  busies : ∀ y c, (∀ entry, Waits s (.idle entry) → ¬ Closed e entry.id → entry.id = y → ¬ Busies t y c)

theorem queuing_other {tokens : List Token} {m : TreeMap UnitKey Token compare} {key : UnitKey} (other : ∀ i, key ≠ v.tokenUnit i) : (queuing v tokens m)[key]? = m[key]? := by
  suffices h : ∀ (tokens : List Token) (k : Nat) (m : TreeMap UnitKey Token compare), ((tokens.zipIdx k).foldl (fun queued (token, index) => queued.insert (v.tokenUnit index) token) m)[key]? = m[key]? from h tokens 0 m
  intro tokens
  induction tokens with
  | nil => intro k m; simp
  | cons token rest ih =>
    intro k m
    simp only [List.zipIdx_cons, List.foldl_cons]
    rw [ih, Std.ExtTreeMap.getElem?_insert, ite_eq_right (fun same => other k (Std.LawfulEqCmp.eq_of_compare same).symm)]

theorem queuing_back {tokens : List Token} {m : TreeMap UnitKey Token compare} {key : UnitKey} {token : Token} (found : (queuing v tokens m)[key]? = some token) : m[key]? = some token ∨ token ∈ tokens := by
  rcases K5bSolo.inserted_tokens _ found with old | ⟨i, inside, _⟩
  · exact .inl old
  · exact .inr (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp inside))

/-- **Every other waiting unit still waits.** -/
theorem Shifted.waits (flat : Flat ctx R s) (flat' : Flat ctx R t) {e e' : Enabled} (moved : Shifted v e s t) (waits : Waits s e') (other : ¬ Keyed v e') (open_ : ∀ entry, e' = .idle entry → ¬ Closed e entry.id) : Waits t e' := by
  cases e' with
  | token key token => exact moved.tokens key token other waits
  | signal key signal batch => exact ⟨moved.signals key signal other waits.1, waits.2⟩
  | idle entry =>
    have found := entry_at flat waits.1
    have stands := moved.stands _ _ (open_ entry rfl) found
    have run := flat.rest.running
    have run' := flat'.rest.running
    simp only [runningOf, Prod.mk.injEq] at run run'
    have plain : (entry.id != State.root && !entry.frame) = true := by
      obtain ⟨_, there, plain, _⟩ := (K5bTwins.idle_iff flat.rest.formed run.2.2.1).mp ⟨entry, waits.1, rfl⟩
      cases there.symm.trans found; exact plain
    obtain ⟨last, inside, named⟩ := (K5bTwins.idle_iff flat'.rest.formed run'.2.2.1).mpr ⟨entry, stands, plain, fun c => moved.busies _ c entry waits (open_ entry rfl) rfl⟩
    have at_ := entry_at flat' inside
    rw [named, stands] at at_
    cases at_
    refine ⟨inside, fun key request queued same => ?_⟩
    rcases moved.begins key request queued with was | new
    · exact waits.2 key request was same
    · rw [same, found] at new; cases new

/-- What makes nothing busy but the scope occurrence `σ`, which was busy already. -/
theorem still_idle (flat : Flat ctx R s) {σ : ScopeOccurrenceId} {e : Enabled} (away : ∀ entry, Waits s (.idle entry) → entry.id ≠ σ)
    (tokens : ∀ (key : UnitKey) token, t.queuedTokens[key]? = some token → s.queuedTokens[key]? = some token ∨ token.busyScope = σ) (records : ∀ (id : OccurrenceId) r, t.occurrenceMap[id]? = some r → s.occurrenceMap[id]? = some r ∨ r.scope = σ)
    (scopes : ∀ (z : ScopeOccurrenceId) e, t.scopeMap[z]? = some e → s.scopeMap[z]? = some e ∨ e.parent = some σ) (items : ∀ (key : ItemKey) one, t.openItems[key]? = some one → s.openItems[key]? = some one ∨ one.scope = σ)
    (parked : t.slots.parkedMap = ∅) (held : t.slots.heldMap = ∅) : ∀ y c, (∀ entry, Waits s (.idle entry) → ¬ Closed e entry.id → entry.id = y → ¬ Busies t y c) := by
  rintro _ c entry waits - rfl busy
  have run := flat.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  obtain ⟨_, _, _, free⟩ := (K5bTwins.idle_iff flat.rest.formed run.2.2.1).mp ⟨entry, waits.1, rfl⟩
  have apart := away entry waits
  cases busy with
  | token found at_ => rcases tokens _ _ found with was | new; exact free _ (.token was at_); exact apart (at_.symm.trans new)
  | item found waits at_ => rcases items _ _ found with was | new; exact free _ (.item was waits at_); exact apart (at_.symm.trans new)
  | record found begun at_ => rcases records _ _ found with was | new; exact free _ (.record was begun at_); exact apart (at_.symm.trans new)
  | scope found up => rcases scopes _ _ found with was | new; exact free _ (.scope was up); exact apart (Option.some.inj (up.symm.trans new))
  | parked found _ => rw [parked] at found; simp at found
  | held found _ => rw [held] at found; simp at found

/-- An idle check that waits stands nowhere a token, a begun occurrence or a queued begin does. -/
theorem idle_away (flat : Flat ctx R s) {σ : ScopeOccurrenceId} (busy : ∃ c, Busies s σ c) {entry : ScopeOccurrence} (waits : Waits s (.idle entry)) : entry.id ≠ σ := fun same => by
  have run := flat.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  obtain ⟨_, _, _, free⟩ := (K5bTwins.idle_iff flat.rest.formed run.2.2.1).mp ⟨entry, waits.1, rfl⟩
  obtain ⟨c, busy⟩ := busy
  exact free c (same ▸ busy)

theorem no_child (flat : Flat ctx R s) (unrun : s.transitions.contains v = false) (unseeded : v ≠ .ofRoot .seed) : (∀ i, s.queuedTokens[v.tokenUnit i]? = none) ∧ ∀ i, s.queuedSignals[v.signalUnit i]? = none := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · cases there : s.queuedTokens[v.tokenUnit i]? with
    | none => rfl
    | some _ =>
      have hung := flat.whole.mixed.rooted.tokens _ (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [there]; rfl))
      exact ((hung v _ rfl).elim (fun ran => by rw [unrun] at ran; cases ran) unseeded).elim
  · cases there : s.queuedSignals[v.signalUnit i]? with
    | none => rfl
    | some _ =>
      have hung := flat.whole.mixed.rooted.signals _ (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [there]; rfl))
      exact ((hung v _ rfl).elim (fun ran => by rw [unrun] at ran; cases ran) unseeded).elim

/-- What the unit leaves queued of signals: no new one. -/
def Fewer (v : UnitKey) (s t : State) : Prop := ∀ (key : UnitKey) signal, t.queuedSignals[key]? = some signal → key ≠ v ∧ s.queuedSignals[key]? = some signal

theorem erased_other {β : Type} {m : TreeMap UnitKey β compare} {key : UnitKey} (other : key ≠ v) : (m.erase v)[key]? = m[key]? := by
  rw [Std.ExtTreeMap.getElem?_erase, ite_eq_right (fun same => other (Std.LawfulEqCmp.eq_of_compare same).symm)]

theorem erased_back {β : Type} {m : TreeMap UnitKey β compare} {key : UnitKey} {b : β} (found : (m.erase v)[key]? = some b) : key ≠ v ∧ m[key]? = some b := by
  rw [Std.ExtTreeMap.getElem?_erase] at found
  split at found
  · cases found
  · rename_i other; exact ⟨fun same => other (by rw [same]; exact Std.ReflCmp.compare_self), found⟩

/-- A unit that runs an element through. -/
theorem passed_moves (along : Along ctx R opens good s) (flat' : Flat ctx R t) (lined' : ∃ g, Lined ctx.program R t g) {flows : List FlowId} {σ : ScopeOccurrenceId} {source : Option FlowSource} (onward : ∀ flow ∈ flows, good flow)
    (passed : K5bThroughs.Passed v (flows.map (Token.flow · σ source)) s t) (unrun : s.transitions.contains v = false) (unseeded : v ≠ .ofRoot .seed) (away : ∀ entry, Waits s (.idle entry) → entry.id ≠ σ) {e : Enabled} :
    Along ctx R opens good t ∧ Shifted v e s t ∧ Fewer v s t := by
  have childless := no_child along.flat unrun unseeded
  have back : ∀ (key : UnitKey) token, t.queuedTokens[key]? = some token → s.queuedTokens[key]? = some token ∨ ∃ flow ∈ flows, token = .flow flow σ source := fun key token found => by
    rw [passed.tokens] at found
    rcases queuing_back found with was | new
    · exact .inl (erased_back was).2
    · obtain ⟨flow, inside, same⟩ := List.mem_map.mp new; exact .inr ⟨flow, inside, same.symm⟩
  have fewer : Fewer v s t := fun key signal found => erased_back (passed.signals ▸ found)
  refine ⟨⟨flat', lined', along.seated.still passed.scopes passed.records, fun key token found => ?_, fun key signal found => along.signals key signal (fewer key signal found).2, along.stays.next along.flat.rest.formed (fun z e found => .inl (passed.scopes ▸ found)) (fun key one found => .inl (passed.items ▸ found)) fun id r found => .inl (passed.records ▸ found)⟩, ⟨passed.ran, fun key token other found => ?_, fun key signal other found => ?_, fun key request found => .inl (fewer key _ found).2,
    fun z e _ found => by rw [passed.scopes]; exact found, passed.durable.2, ?_⟩, fewer⟩
  · rcases back key token found with was | ⟨flow, inside, same⟩
    · exact along.tokens key token was
    · exact ⟨flow, σ, source, same, onward flow inside⟩
  · rw [passed.tokens, queuing_other fun i same => (by rw [same, childless.1 i] at found; cases found), erased_other other]; exact found
  · rw [passed.signals, erased_other other]; exact found
  · exact still_idle along.flat away (fun key token found => (back key token found).imp id fun ⟨_, _, same⟩ => by rw [same]; rfl) (fun id r found => .inl (passed.records ▸ found)) (fun z e found => .inl (passed.scopes ▸ found)) (fun key one found => .inl (passed.items ▸ found)) flat'.unparked flat'.unheld

/-- A token that runs its element through. -/
theorem token_moves (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (laid : Laid ctx R opens good) (along : Along ctx R opens good s) {flow : FlowId} {scope : ScopeOccurrenceId} {source : Option FlowSource} {e : ElementId} {element : Element} {type_ : String} {leave : Leave} {flows : List FlowId}
    (queued_ : s.queuedTokens[v]? = some (.flow flow scope source)) (target : ctx.program.target? flow = some e) (passes : Passes ctx R good e element type_ leave flows) (unmarked : element.jobBefore = false) (sends : ∀ u, Sends ctx leave (begunTask v flow e scope) u)
    (ran : tokenUnit Registry.hooks ctx v (.flow flow scope source) s = .ok t) {e' : Enabled} : Along ctx R opens good t ∧ Shifted v e' s t ∧ Fewer v s t := by
  have flat := along.flat
  obtain ⟨unran, unseeded⟩ := token_unran ran
  have shaped := flat.tokens _ _ queued_
  have unsignalled : s.queuedSignals[v]? = none := by
    cases found : s.queuedSignals[v]? with
    | none => rfl
    | some _ => obtain ⟨p, i, one⟩ := shaped; obtain ⟨q, j, two⟩ := flat.signals _ _ found; exact (unlike (one.symm.trans two)).elim
  obtain ⟨g, lined⟩ := along.lined
  obtain ⟨flat', lined'⟩ := step_token wired asked laid.homes.modelled flat queued_ target unmarked passes.through passes.passing sends ran lined
  have passed := K5bThroughs.token_passes wired passes.through target (by rw [passes.passing.declared]; exact unmarked) unseeded (by obtain ⟨p, i, rfl⟩ := shaped; exact tokenUnit_unoffered) ⟨⟨flat.rest, queued_, unran⟩, flat.whole.bound, flat.runless⟩ flat.unlooped unsignalled sends ran
  exact passed_moves along flat' lined' passes.onward passed unran unseeded fun entry waits => idle_away flat ⟨_, .token queued_ rfl⟩ waits

/-- A queued begin that runs its element through. -/
theorem begin_moves (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (laid : Laid ctx R opens good) (along : Along ctx R opens good s) {e : ElementId} {scope : ScopeOccurrenceId} (queued_ : s.queuedSignals[v]? = some (.begin (K5bBegun.asks e scope))) (inside : opens e)
    (ran : K5bSignalled.act ctx v (.begin (K5bBegun.asks e scope)) s = .ok t) {e' : Enabled} : Along ctx R opens good t ∧ Shifted v e' s t ∧ Fewer v s t := by
  have flat := along.flat
  obtain ⟨element, type_, leave, flows, passes, sends⟩ := laid.starts e inside
  obtain ⟨raw, step, same⟩ := K5bSignalled.act_steps queued_ ran
  obtain ⟨unran, unseeded⟩ := Laws.Step.fireStep_fresh step
  have shaped := flat.signals _ _ queued_
  have untokened : s.queuedTokens[v]? = none := by
    cases found : s.queuedTokens[v]? with
    | none => rfl
    | some _ => obtain ⟨p, i, one⟩ := shaped; obtain ⟨q, j, two⟩ := flat.tokens _ _ found; exact (unlike (two.symm.trans one)).elim
  obtain ⟨rootless, entry, stands⟩ := flat.stands _ _ queued_
  obtain ⟨g, lined⟩ := along.lined
  obtain ⟨flat', lined'⟩ := step_begin wired asked laid.homes.modelled flat queued_ passes.through passes.passing (sends v scope) ran lined
  have passed := K5bThroughs.signal_passes wired passes.through unseeded (by obtain ⟨p, i, rfl⟩ := shaped; exact signalUnit_unoffered) ⟨⟨flat.rest, queued_, unran⟩, Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [stands]; rfl), flat.whole.bound, flat.runless⟩ flat.unlooped untokened (fun u alike => sends v scope u (inner_start flat stands rootless alike)) ran
  exact passed_moves along flat' lined' passes.onward passed unran unseeded fun entry waits same => waits.2 _ _ queued_ same.symm

open K5bInner in
theorem nest_status (wired : Wired ctx) {sub start : ElementId} {header : Header} {payload : ScopePayload} {type_ : String} (nesting : Nesting ctx R sub header payload start type_) {flow : FlowId} {scope : ScopeOccurrenceId} {source : Option FlowSource}
    (target : ctx.program.target? flow = some sub) (unseeded : v ≠ .ofRoot .seed) (start_ : K5bArrived.ArriveStart ctx v flow scope source s) (ran : tokenUnit Registry.hooks ctx v (.flow flow scope source) s = .ok t) : t.status = s.status := by
  obtain ⟨_, same⟩ := nest_stages wired nesting.plain nesting.typed target nesting.unmarked unseeded s start_
  have whole_ : lift (tokenUnit Registry.hooks ctx v (.flow flow scope source)) s = .ok (t, ()) := lift_ok.mpr ran
  rw [same] at whole_
  simp only [andThen, Except.mapError, Except.ok.injEq, Prod.mk.injEq, and_true] at whole_
  subst whole_
  have shape : (nests sub start (begunTask v flow sub scope) (openedTask v flow sub scope type_ s).1).status = s.status := by
    unfold nests; rw [recordOwned_nil]; simp [enterScope_eq, State.signal, openedTask, beginOccurrence_eq, takeToken_eq]
  refine .trans ?_ shape
  simp [K5bHosts.firesEnded, queueBatch_grouped_eq, Laws.Step.journalDraft_eq]

/-- A token that enters a Sub-Process. -/
theorem nest_moves (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (along : Along ctx R opens good s) {flow : FlowId} {scope : ScopeOccurrenceId} {source : Option FlowSource} {sub start : ElementId} {header : Header} {payload : ScopePayload} {type_ : String}
    (queued_ : s.queuedTokens[v]? = some (.flow flow scope source)) (target : ctx.program.target? flow = some sub) (enters : Enters ctx R opens sub header payload start type_) (ran : tokenUnit Registry.hooks ctx v (.flow flow scope source) s = .ok t) {e' : Enabled} :
    Along ctx R opens good t ∧ Shifted v e' s t ∧ t.queuedSignals = s.queuedSignals.insert (v.signalUnit 0) (inward sub start v scope) := by
  have flat := along.flat
  have nesting := enters.nesting
  obtain ⟨unran, unseeded⟩ := token_unran ran
  have childless := no_child flat unran unseeded
  obtain ⟨g, lined⟩ := along.lined
  obtain ⟨flat', lined'⟩ := step_nest wired asked flat queued_ target nesting ran lined
  have start_ : K5bArrived.ArriveStart ctx v flow scope source s := ⟨⟨flat.rest, queued_, unran⟩, flat.whole.bound, flat.runless⟩
  obtain ⟨slots, items, tokens, signals, records, _, ⟨entry, id_, owns, element, uncalled, scopes⟩, _⟩ := K5bInner.nest_leaves wired nesting.plain nesting.typed target nesting.unmarked unseeded start_ ran
  obtain ⟨marks, past⟩ := nest_marks wired nesting target unseeded start_ ran
  have unhosted := start_.absent (task := sub) unseeded
  have unentered : s.scopeMap[(scope.child sub (.fresh v 2) : ScopeOccurrenceId)]? = none := by
    cases found : s.scopeMap[(scope.child sub (.fresh v 2) : ScopeOccurrenceId)]? with
    | none => rfl
    | some _ => exact (K5bPlain.unentered flat.rest.formed (start_.untabled unseeded) (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl)) ⟨_, _, _, rfl, ⟨_, rfl⟩⟩).elim
  have nested : Nested v scope sub start (begunTask v flow sub scope) entry s t := ⟨slots, items, tokens, signals, records, scopes, marks, past, owns, element, uncalled, unhosted, unentered, rfl, rfl, rfl, rfl⟩
  have seated' := along.seated.nests flat.rest.formed nested rfl fun element outer declared around rootless => flat.level _ _ _ _ queued_ _ ⟨sub, target, declared⟩ outer around rootless
  have stays' : Stays ctx R t := by
    have level := token_level flat queued_ target
    refine along.stays.next flat.rest.formed (fun z e found => ?_) (fun key one found => .inl (items ▸ found)) fun id r found => ?_
    · rw [scopes, Std.ExtTreeMap.getElem?_insert] at found
      split at found
      · rename_i same; cases found; exact .inr ⟨by rw [← Std.LawfulEqCmp.eq_of_compare same]; exact unentered, uncalled⟩
      · exact .inl found
    · rw [records, Std.ExtTreeMap.getElem?_insert] at found
      split at found
      · cases found; exact .inr ⟨⟨rfl, rfl, .inl nesting.room⟩, level.1, level.2⟩
      · exact .inl found
  have running := nest_status wired nesting target unseeded start_ ran
  refine ⟨⟨flat', lined', seated', fun key token found => along.tokens key token (erased_back (tokens ▸ found)).2, fun key signal found => ?_, stays'⟩, ⟨past, fun key token other found => ?_, fun key signal other found => ?_, fun key request found => ?_, fun z e _ found => ?_, running, ?_⟩, signals⟩
  · rw [signals, Std.ExtTreeMap.getElem?_insert] at found
    split at found
    · cases found; exact ⟨start, _, rfl, enters.opens_⟩
    · exact along.signals key signal found
  · rw [tokens, erased_other other]; exact found
  · rw [signals, Std.ExtTreeMap.getElem?_insert]
    split
    · rename_i same; rw [← Std.LawfulEqCmp.eq_of_compare same, childless.2 0] at found; cases found
    · exact found
  · rw [signals, Std.ExtTreeMap.getElem?_insert] at found
    split at found
    · cases found; exact .inr unentered
    · exact .inl found
  · rw [scopes, Std.ExtTreeMap.getElem?_insert]
    split
    · rename_i same; rw [← Std.LawfulEqCmp.eq_of_compare same, unentered] at found; cases found
    · exact found
  · refine still_idle flat (σ := scope) (fun entry waits => idle_away flat ⟨_, .token queued_ rfl⟩ waits) (fun key token found => .inl (erased_back (tokens ▸ found)).2) (fun id r found => ?_) (fun z e found => ?_) (fun key one found => .inl (items ▸ found)) flat'.unparked flat'.unheld
    · rw [records, Std.ExtTreeMap.getElem?_insert] at found
      split at found
      · cases found; exact .inr rfl
      · exact .inl found
    · rw [scopes, Std.ExtTreeMap.getElem?_insert] at found
      split at found
      · cases found; exact .inr (by rw [ScopeOccurrence.parent_eq, id_]; simp)
      · exact .inl found

/-- A token that stops at a User Task. -/
theorem halt_moves (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (along : Along ctx R opens good s) {flow : FlowId} {scope : ScopeOccurrenceId} {source : Option FlowSource} {e : ElementId} {header : Header} {payload : ActivityPayload} {work : UserWork} {type_ : String}
    (queued_ : s.queuedTokens[v]? = some (.flow flow scope source)) (target : ctx.program.target? flow = some e) (halts : Halts ctx e header payload work type_) (ran : tokenUnit Registry.hooks ctx v (.flow flow scope source) s = .ok t) {e' : Enabled} :
    Along ctx R opens good t ∧ Shifted v e' s t ∧ Fewer v s t := by
  have flat := along.flat
  obtain ⟨unran, unseeded⟩ := token_unran ran
  have shaped := flat.tokens _ _ queued_
  have start : K5bArrived.ArriveStart ctx v flow scope source s := ⟨⟨flat.rest, queued_, unran⟩, flat.whole.bound, flat.runless⟩
  obtain ⟨item, halted⟩ := halted_of wired halts target unseeded start ran
  have known : (K5bGeneral.Kind.enter flow scope source e header payload work type_).Known ctx v s := ⟨unseeded, target, halts.unmarked, halts.plain, halts.typed, start⟩
  have flat' := flat.halts (flat.whole.next wired asked known ran) (known.rested wired asked flat.whole ran) halted shaped
  obtain ⟨g, lined⟩ := along.lined
  have unsignalled : ∀ signal, s.queuedSignals[v]? ≠ some signal := fun _ found => by obtain ⟨p, i, one⟩ := shaped; obtain ⟨q, j, two⟩ := flat.signals _ _ found; exact unlike (one.symm.trans two)
  have fewer : Fewer v s t := fun key signal found => by
    rw [halted.signals] at found
    exact ⟨fun same => unsignalled signal (same ▸ found), found⟩
  have level := token_level flat queued_ target
  refine ⟨⟨flat', lined.halts flat flat' halted queued_, along.seated.halts flat.rest.formed halted, fun key token found => along.tokens key token (halted.fewer found).1, fun key signal found => along.signals key signal (fewer key signal found).2,
      along.stays.next flat.rest.formed (fun z e found => .inl (halted.scopes ▸ found)) (fun key one found => (halted.opened_ found).symm.imp id fun same => by rw [same]; exact halted.free.2) fun k r found => (halted.record found).symm.imp id fun ⟨same, _⟩ => by
        subst same; exact ⟨⟨rfl, rfl, .inr ⟨_, _, _, _, halts⟩⟩, level.1, level.2⟩⟩,
    ⟨halted.ran, fun key token other found => ?_, fun key signal other found => by rw [halted.signals]; exact found, fun key request found => .inl (fewer key _ found).2, fun z e _ found => by rw [halted.scopes]; exact found, halted.status, ?_⟩, fewer⟩
  · rw [halted.tokens, erased_other other]; exact found
  · exact still_idle flat (σ := scope) (fun entry waits => idle_away flat ⟨_, .token queued_ rfl⟩ waits) (fun key token found => .inl (halted.fewer found).1) (fun k r found => (halted.record found).symm.imp id fun ⟨same, _⟩ => by rw [same]) (fun z e found => .inl (halted.scopes ▸ found))
      (fun key one found => (halted.opened_ found).symm.imp id fun same => by rw [same]; exact halted.within) flat'.unparked flat'.unheld

/-- An idle Sub-Process's completion. -/
theorem idle_moves (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (laid : Laid ctx R opens good) (along : Along ctx R opens good s) (waits : Waits s (.idle entry)) (unit : UnitKey.idleUnit? entry.id = some v) (ran : tally ctx v entry.id entry s = .ok t) :
    Along ctx R opens good t ∧ Shifted v (.idle entry) s t ∧ Fewer v s t := by
  have flat := along.flat
  have found := entry_at flat waits.1
  obtain ⟨g, lined⟩ := along.lined
  obtain ⟨flat', seated', lined', o, flows, source, room, record, homed, header, payload, type_, writes, model⟩ := step_idle wired asked laid.homes flat along.seated lined ⟨⟨_, waits.1, rfl⟩, waits.2⟩ unit found ran
  obtain ⟨unseeded, untoken, unsignal, _⟩ := idleUnit_other (ctx := ctx) unit
  have rootless : entry.id ≠ State.root := (idle_free flat.rest.formed ⟨_, waits.1, rfl⟩).2.1
  have unrun : s.transitions.contains v = false := by rw [Std.ExtTreeMap.contains_eq_isSome_getElem?, flat.unrun _ _ v found rootless unit]; rfl
  have childless := no_child flat unrun unseeded
  have back : ∀ (key : UnitKey) token, t.queuedTokens[key]? = some token → s.queuedTokens[key]? = some token ∨ ∃ flow ∈ queued ctx false flows, token = .flow flow o.scope source := fun key token found => by
    by_cases new : ∃ i, key = v.tokenUnit i
    · obtain ⟨i, rfl⟩ := new
      rw [homed.born i (childless.1 i), List.getElem?_map] at found
      obtain ⟨flow, taken, made⟩ := Option.map_eq_some_iff.mp found
      exact .inr ⟨flow, List.mem_of_getElem? taken, made.symm⟩
    · exact .inl ((homed.queue key fun i same => new ⟨i, same⟩).symm.trans found)
  have fewer : Fewer v s t := fun key signal found => by
    rw [homed.signals] at found
    obtain ⟨p, i, same⟩ := flat.signals _ _ found
    exact ⟨fun is_ => unsignal p i (is_.symm.trans same), found⟩
  refine ⟨⟨flat', lined', seated', fun key token found => ?_, fun key signal found => along.signals key signal (fewer key signal found).2, along.stays.next flat.rest.formed (fun z e found => .inl (homed.stood found).2) (fun key one found => .inl (by rw [← homed.items]; exact found)) fun id r found => .inl (homed.recorded found).2⟩, ⟨homed.ran, fun key token _ found => ?_, fun key signal _ found => by rw [homed.signals]; exact found, fun key request found => .inl (fewer key _ found).2,
    fun z e apart found => (homed.scopes z fun same => apart ⟨entry, rfl, same⟩).trans found, homed.status, ?_⟩, fewer⟩
  · rcases back key token found with was | ⟨flow, inside, same⟩
    · exact along.tokens key token was
    · exact ⟨flow, _, _, same, laid.leaves o header payload type_ writes flows room model flow inside⟩
  · exact (homed.queue key fun i same => by rw [same, childless.1 i] at found; cases found).trans found
  · exact still_idle flat (σ := o.scope) (fun entry' waits' => idle_away flat ⟨_, .record record (flat.begun _ _ record) rfl⟩ waits') (fun key token found => (back key token found).imp id fun ⟨_, _, same⟩ => by rw [same]; rfl)
      (fun id r found => .inl (homed.recorded found).2) (fun z e found => .inl (homed.stood found).2) (fun key one found => .inl (by rw [← homed.items]; exact found)) flat'.unparked flat'.unheld

end K5bLanes

#print axioms K5bLanes.Shifted.waits
#print axioms K5bLanes.token_moves
#print axioms K5bLanes.begin_moves
#print axioms K5bLanes.nest_moves
#print axioms K5bLanes.halt_moves
#print axioms K5bLanes.idle_moves
