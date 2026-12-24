module

public import Unit
public import Enters
public import Leads
import all Kernel.State
import all Kernel.State.Items
import all Kernel.State.Wait
import all Kernel.State.Removal
import all Kernel.Hooks
import all Kernel.IL.Types
import all Kernel.Step
import all Kernel.Step.Begin
import all Kernel.Step.Stale
import all Kernel.Registry
import all Kernel.Feature.Flow
import all Kernel.Feature.Work

/-! # Spike (K5b, measurement 1 of the repricing): a unit of several hooks

A token begins a catch Event: the begin, `openCatch`, `enterEvent`, `behaveCatch`. The unit's footprint is what its effect tells at the
state it starts in (`whole`), so no unit names its cells again and each hook's own theorem fits as it stands. -/

@[expose] public section

namespace K5bStages

open Kernel Kernel.Step Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bOffered K5bWaking K5bLeaves K5bOpens K5bHung K5bCarried K5bPlain K5bUnit K5bCaught K5bBegins K5bEnters
open Kernel.Laws.State hiding ordered HangsOn
open K5bAccuracy (Wired)

local instance : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t t' : State} {v : UnitKey} {names : ElementId → String → Prop} {program : Program} {effect : Effect}

/-! ## Generic -/

/-- What the effect tells at `s`, as a footprint. -/
def whole (names : ElementId → String → Prop) (program : Program) (v : UnitKey) (s : State) (effect : Effect) : Foot where
  reads c := Read names program v s effect c ∨ Wrote names program v s effect c ∧ ¬ c.Scan
  writes := Wrote names program v s effect

theorem whole_covers (c : Cell) (wrote : (whole names program v s effect).writes c) (keyed : ¬ c.Scan) : (whole names program v s effect).reads c := .inr ⟨wrote, keyed⟩

/-- A hook that tells its cells runs within what the effect tells. -/
theorem fits {α : Type} {Holds : State → Prop} {f : State → Except Failure (State × α)} {F : Foot} (runs : Runs Holds f F t) (tells : Told names program v s effect F) :
    Runs Holds f (whole names program v s effect) t := runs.widen (fun c read => .inl (tells.reads c read)) tells.writes whole_covers

/-- What a run changed it wrote. -/
theorem _root_.K5bOffered.Runs.changed {α : Type} {Holds : State → Prop} {f : State → Except Failure (State × α)} {F : Foot} (runs : Runs Holds f F t) (holds : Holds t) {a : α} (ran : f t = .ok (t', a))
    (c : Cell) (changed : ¬ c.Agree t t') : F.writes c := Classical.byContradiction fun unwritten => by
  obtain ⟨_, _, cells⟩ := runs.located t holds (fun c _ => .refl c t) t' a ran
  exact changed ((cells c).2 unwritten).1

/-- Where the unit stands between two hooks. -/
structure Between (names : ElementId → String → Prop) (program : Program) (v : UnitKey) (s : State) (effect : Effect) (t : State) : Prop where
  formed : WellFormed program t
  issuing : t.issuing = v
  told : ∀ c, ¬ c.Agree s t → Wrote names program v s effect c
  seated : Seated names program v s effect t

/-- What a unit of the plain class starts from. -/
structure Starts (program : Program) (v : UnitKey) (s : State) (effect : Effect) : Prop where
  plain : Plain v s effect
  formed : WellFormed program s
  untabled : Untabled v s
  idle : s.issuing = .ofRoot .seed
  runless : s.slots.compensation.runMap = ∅ ∧ ∀ x, s.slots.compensation.holders.getD x ∅ = ∅

/-- **One hook more**: it runs within what the effect tells at the start, and so does all the unit changed once it ran. -/
theorem Between.hook (between : Between names program v s effect t) (starts : Starts program v s effect) {α : Type} {Holds : State → Prop} {f : State → Except Failure (State × α)}
    {F : Foot} (holds : Holds t) (runs : Runs Holds f F t) (tells : Told names program v t effect F) :
    Runs Holds f (whole names program v s effect) t ∧ ∀ t' a, f t = .ok (t', a) → ∀ c, ¬ c.Agree s t' → Wrote names program v s effect c := by
  have made := starts.plain.made starts.formed starts.untabled between.told between.formed starts.runless between.seated
  exact ⟨fits runs (made.tells starts.plain starts.formed starts.untabled between.told between.issuing starts.idle tells),
    fun t' a ran => (made.next starts.plain starts.formed starts.untabled between.told between.issuing starts.idle holds runs tells ran).2⟩

/-- An effect that writes no name and works nowhere alone wakes and releases nothing. -/
structure Mute (effect : Effect) : Prop where
  writes : ∀ cell, ¬ effect.writes cell
  sole : ∀ x, ¬ effect.sole x

/-- What a unit that writes no name owes of a state between its hooks: where its occurrences and scope occurrences lie, and that it kept every wait. -/
theorem Mute.seated (mute : Mute effect) (record : ∀ (id : OccurrenceId) o, t.occurrenceMap[id]? = some o → Of v id.ordinal → Seat v s effect t id.scope)
    (inner : ∀ (x : ScopeOccurrenceId) entry, t.scopeMap[x]? = some entry → entry.occurrence = none → Entered v x → False)
    (kept : ∀ (key : ItemKey) i, s.openItems[key]? = some i → t.openItems[key]? = some i) : Seated names program v s effect t where
  record := record
  inner x entry found none_ entered := (inner x entry found none_ entered).elim
  kept key i found := ⟨i, kept key i found, .inl rfl⟩
  woken i own wakes := wakes.written.elim (fun ⟨_, _, _, writes⟩ => absurd writes (mute.writes _)) fun first => absurd first.sole (mute.sole _)
  holds id entry found own releases := by obtain ⟨_, _, _, writes⟩ := releases.written; exact mute.writes _ writes

/-! ## The unit -/

variable {flow : FlowId} {scope : ScopeOccurrenceId} {source : Option FlowSource} {element : ElementId} {type_ : String} {owner : Element} {header : Header} {payload : EventPayload}
  {subscription : Subscription}

/-- The begin of a catch Event at its element: it opens what the Event waits for and reads its inputs. -/
def catchEffect (ctx : Ctx) (owner : Element) (place : Place) : Effect :=
  { openingEffect ctx owner place with reads := fun cell => (openingEffect ctx owner place).reads cell ∨ Laws.IL.Holds (beginReads ctx.program owner) cell.2 }

theorem catch_mute {place : Place} : Mute (catchEffect ctx owner place) := ⟨fun _ no => no, fun _ no => no⟩
theorem catch_plain {place : Place} : Plain v s (catchEffect ctx owner place) := ⟨fun _ no => absurd no id, fun _ no => absurd no id, fun _ no => no, fun _ no => absurd no id⟩
theorem catch_covers {place : Place} : Covers ctx owner place (catchEffect ctx owner place) := ⟨fun _ => id, fun _ => .inl, rfl⟩
theorem catch_entered {place : Place} : K5bEnters.Entered ctx owner place (catchEffect ctx owner place) := ⟨fun _ held _ => .inr held, rfl⟩

/-- What a replay of the unit finds before `openCatch` runs. -/
structure Fresh (ctx : Ctx) (v : UnitKey) (o : Occurrence) (t : State) : Prop where
  formed : WellFormed ctx.program t
  catching : Catching v o t
  owned : Laws.Flow.OwnsNone t o.id
  bare : ∀ (key : ItemKey) item, t.openItems[key]? = some item → item.id.occurrence ≠ o.id

/-- What it finds before `enterEvent` runs. -/
structure Subscribed (ctx : Ctx) (v : UnitKey) (o : Occurrence) (t : State) : Prop where
  waiting : Waiting ctx v o t
  issuing : t.issuing = v
  owned : Laws.Flow.OwnsNone t o.id

/-- What the unit made so far: its occurrence `o` alone, scope occurrences entered for one, and items of its own. -/
structure Grown (s : State) (o : Occurrence) (t : State) : Prop where
  records : ∀ (id : OccurrenceId) o', t.occurrenceMap[id]? = some o' → id = o.id ∨ s.occurrenceMap[id]? = some o'
  scopes : ∀ (x : ScopeOccurrenceId) entry, t.scopeMap[x]? = some entry → entry.occurrence.isSome = true ∨ s.scopeMap[x]? = some entry
  kept : ∀ (key : ItemKey) i, s.openItems[key]? = some i → t.openItems[key]? = some i

theorem Grown.seated {o : Occurrence} (grown : Grown s o t) (mute : Mute effect) (formed : WellFormed program s) (untabled : Untabled v s)
    (seat : ∃ place, effect.places place ∧ place.scope ∈ s.scopeMap ∧ place.scope = o.id.scope) : Seated names program v s effect t :=
  mute.seated (fun id o' found own => by
      rcases grown.records id o' found with rfl | old
      · exact .inr seat
      · rw [of_new formed untabled own] at old; cases old)
    (fun x entry found none_ entered => by
      rcases grown.scopes x entry found with some_ | old
      · rw [none_] at some_; cases some_
      · exact unentered formed untabled (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [old]; rfl)) entered)
    grown.kept

theorem Grown.trans {o : Occurrence} (grown : Grown s o t) (records : t'.occurrenceMap = t.occurrenceMap)
    (scopes : ∀ (x : ScopeOccurrenceId) entry, t'.scopeMap[x]? = some entry → entry.occurrence.isSome = true ∨ t.scopeMap[x]? = some entry)
    (kept : ∀ (key : ItemKey) i, t.openItems[key]? = some i → t'.openItems[key]? = some i) : Grown s o t' where
  records id o' found := grown.records id o' (records ▸ found)
  scopes x entry found := (scopes x entry found).elim .inl (grown.scopes x entry)
  kept key i found := kept key i (grown.kept key i found)

/-- The unit at rest before it runs. -/
structure CatchSite (ctx : Ctx) (v : UnitKey) (flow : FlowId) (scope : ScopeOccurrenceId) (source : Option FlowSource) (s : State) : Prop extends Site ctx v flow scope source s where
  bound : VarsBound s

theorem evented_of (typed : owner.event? = some (header, payload)) : owner = .event header payload := by
  cases owner <;> simp_all [Element.event?]

section unit

variable (declared : ctx.program.element? element = some owner) (typed : owner.event? = some (header, payload)) (catches : payload.catch? = some subscription) (unseeded : v ≠ .ofRoot .seed)
include declared typed catches unseeded

theorem begun_formed (site : CatchSite ctx v flow scope source s) : WellFormed ctx.program (openedTask v flow element scope type_ s).1 := by
  have open_ := opened_open unseeded site.toSite
  refine begin_wellFormed (opened_formed unseeded site.toSite) (request element scope flow) .element type_ ?_ (fun id inside => by cases inside) (fun _ => .inl rfl) (fun no => by cases no) ⟨?_, fun no => by cases no⟩
  · obtain ⟨entry, found⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp open_.stands)
    exact List.mem_map.mpr ⟨entry, by rw [scopes_eq]; exact mem_scopeList.mpr ⟨_, found⟩, (opened_formed unseeded site.toSite).distinct.scopesKeyed _ _ found⟩
  · exact ⟨fun _ no => (by simp [request] at no), fun _ no => (by simp [request] at no)⟩

theorem begun_fresh (site : CatchSite ctx v flow scope source s) : Fresh ctx v (begunTask v flow element scope) (openedTask v flow element scope type_ s).1 ∧ Grown s (begunTask v flow element scope) (openedTask v flow element scope type_ s).1 := by
  have run := site.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  have untabled := untabled_of site.rest.formed run.1 site.unrun unseeded
  have absent : s.occurrenceMap[(begunTask v flow element scope).id]? = none := of_new site.rest.formed untabled ⟨0, rfl⟩
  obtain ⟨scopes, -, -, owners, items, -⟩ := openedTask_kept (u := v) (f := flow) (d := element) (σ := scope) (type_ := type_) s
  have formed := begun_formed (type_ := type_) declared typed catches unseeded site
  have owned : Laws.Flow.OwnsNone (openedTask v flow element scope type_ s).1 (begunTask v flow element scope).id := by
    intro entry inside
    rw [scopes_eq, scopes] at inside
    exact Kernel.Proofs.Concurrency.ownerless site.rest.formed absent entry inside
  refine ⟨⟨formed, ⟨openedTask_begun { site.rest with bound := site.bound }, ?_, fun index => ?_⟩, owned, fun key item found => ?_⟩, ?_, ?_, ?_⟩
  · intro x inside
    rw [owners] at inside
    have owner := (site.rest.formed.owners.members _ _).mp inside
    unfold ownerIn at owner
    obtain ⟨entry, found, named⟩ := Option.bind_eq_some_iff.mp owner
    exact absurd named (Kernel.Proofs.Concurrency.ownerless site.rest.formed absent entry (mem_scopeList.mpr ⟨_, found⟩))
  · rw [items]
    cases found : s.openItems[(⟨(begunTask v flow element scope).id, .wait, .fresh v index⟩ : ItemKey)]? with
    | none => rfl
    | some i => exact absurd ⟨index, rfl⟩ (item_old site.rest.formed untabled found)
  · exact (unwaited site.rest.formed absent item (mem_itemList.mpr ⟨key, items ▸ found⟩)).1
  · intro id o' found
    have records : (openedTask v flow element scope type_ s).1.occurrenceMap = s.occurrenceMap.insert (begunTask v flow element scope).id (begunTask v flow element scope) := by
      simp [openedTask, beginOccurrence_eq, takeToken_eq]
    rw [records, Std.ExtTreeMap.getElem?_insert] at found
    split at found
    · rename_i same; exact .inl (Std.LawfulEqCmp.eq_of_compare same).symm
    · exact .inr found
  · exact fun x entry found => .inr (scopes ▸ found)
  · exact fun key i found => items ▸ found

/-- `openCatch` leaves the occurrence waiting. -/
theorem fresh_subscribed {o : Occurrence} (named : o.element = element) (fresh : Fresh ctx v o t) (begun : o.begun = true) (role : o.role = .element) (ran : Registry.hooks.openCatch ctx subscription o t = .ok t') :
    Subscribed ctx v o t' ∧ ∀ s, Grown s o t → Grown s o t' := by
  subst named
  have evented : owner = .event header payload := evented_of typed
  have contract := Kernel.Proofs.Step.registered_contract Kernel.Proofs.Step.registeredOps_wellFormed Kernel.Proofs.State.stateFacts
  obtain ⟨formed, member, scopes⟩ := contract.openCatch ctx subscription o t t' fresh.formed (mem_occurrenceList.mpr ⟨_, fresh.catching.begun.stands⟩) begun (by rw [declared, evented]; rfl) role
    (.inr ⟨owner, Laws.IL.element?_mem declared, Laws.IL.element?_header declared, by rw [evented, Laws.IL.envelope?_event], .inl (by rw [typed]; simp [catches])⟩) (by rw [declared]; simp [typed, catches]) ran
  have waiting := K5bLeads.openCatch_waiting fresh.catching fresh.bare ran formed
  have untaken : ∀ index, t.openItems[(⟨o.id, .wait, .fresh v index⟩ : ItemKey)]? = none := fresh.catching.unwaiting
  rw [Laws.Registry.hooks_openCatch, openCatch_picks] at ran
  cases waits : catchWait ctx subscription o t with
  | error => rw [waits] at ran; cases ran
  | ok kind =>
  rw [waits] at ran
  cases ran
  refine ⟨⟨waiting, (fresh.catching.begun.openItem kind).issuing, fun entry inside => fresh.owned entry (scopes ▸ inside)⟩, fun s grown => grown.trans ?_ ?_ ?_⟩
  · simp [openItem_eq, putItem_eq]
  · intro x entry found; right; simpa [openItem_eq, putItem_eq] using found
  · intro key i found
    simp only [openItem_eq, putItem_eq, Std.ExtTreeMap.getElem?_insert]
    split
    · rename_i same
      cases Std.LawfulEqCmp.eq_of_compare same
      rw [fresh.catching.begun.issuing, untaken] at found; cases found
    · exact found

/-- `enterEvent` keeps it. -/
theorem subscribed_waiting {o : Occurrence} (named : o.element = element) (at_ : Subscribed ctx v o t) (begun : o.begun = true) (ran : Registry.hooks.enterEvent ctx header payload o t = .ok t') :
    (Waiting ctx v o t' ∧ t'.issuing = v) ∧ ∀ s, Grown s o t → Grown s o t' := by
  subst named
  have evented : owner = .event header payload := evented_of typed
  have contract := Kernel.Proofs.Step.registered_contract Kernel.Proofs.Step.registeredOps_wellFormed Kernel.Proofs.State.stateFacts
  obtain ⟨formed, member, -⟩ := contract.enterEvent ctx header payload o t t' at_.waiting.formed (mem_occurrenceList.mpr ⟨_, at_.waiting.stands⟩) begun
    (by rw [Laws.IL.element?_header (id := o.element) (element := owner) declared |>.symm, evented]; rfl) (by rw [declared, evented]; rfl) at_.owned ran
  rw [Laws.Registry.hooks_enterEvent] at ran
  unfold Feature.Work.enterEvent at ran
  cases picked : ctx.requireMappings (t.evalContext ctx.program o.scope) payload.envelope.inputs with
  | error => simp [picked, bind, Except.bind] at ran
  | ok inputs =>
  simp only [picked, bind, Except.bind, Except.ok.injEq] at ran
  subst ran
  rw [Laws.Work.enterInputs_eq] at formed member ⊢
  split
  · exact ⟨⟨at_.waiting, at_.issuing⟩, fun _ => id⟩
  · rename_i framed
    rw [ite_eq_right framed] at formed member
    have framing := framing_entered at_.waiting.formed at_.issuing at_.waiting.framing header.id inputs true
    refine ⟨⟨⟨formed, ?_, framing, ?_⟩, by have := at_.issuing; simpa [enterScope_eq, State.recordOwned, State.recordWrites] using this⟩, fun s grown => grown.trans ?_ ?_ ?_⟩
    · have := at_.waiting.stands; simpa [enterScope_eq, State.recordOwned, State.recordWrites] using this
    · have := at_.waiting.mine; simpa [enterScope_eq, State.recordOwned, State.recordWrites] using this
    · simp [enterScope_eq, State.recordOwned, State.recordWrites]
    · intro x entry found
      simp only [enterScope_eq, State.recordOwned, State.recordWrites, Std.ExtTreeMap.getElem?_insert] at found
      split at found
      · cases found; exact .inl rfl
      · exact .inr found
    · intro key i found; simpa [enterScope_eq, State.recordOwned, State.recordWrites] using found

/-- What a token does that begins a catch Event whose trigger is no Timer: the begin, `openCatch`, `enterEvent`, `behaveCatch`. -/
def body (ctx : Ctx) (v : UnitKey) (flow : FlowId) (scope : ScopeOccurrenceId) (element : ElementId) (type_ : String) (header : Header) (payload : EventPayload) (subscription : Subscription) :
    State → Except Failure (State × Unit) :=
  andThen (fun s => .ok ((openedTask v flow element scope type_ s).1, ())) fun _ =>
    andThen (lift (Registry.hooks.openCatch ctx subscription (begunTask v flow element scope))) fun _ =>
      andThen (lift (Registry.hooks.enterEvent ctx header payload (begunTask v flow element scope))) fun _ =>
        lift (Registry.hooks.behaveCatch ctx (begunTask v flow element scope))

/-- **A unit of three hooks, end to end**: its body runs within what its effect tells at the state it starts in, and changes nothing else. -/
theorem body_held (wired : Wired ctx) (site : CatchSite ctx v flow scope source s) (runless : s.slots.compensation.runMap = ∅ ∧ ∀ x, s.slots.compensation.holders.getD x ∅ = ∅) :
    let effect := catchEffect ctx owner ⟨scope, element⟩
    Runs (CatchSite ctx v flow scope source) (body ctx v flow scope element type_ header payload subscription) (whole (conditionReads ctx) ctx.program v s effect) s ∧
      ∀ t a, body ctx v flow scope element type_ header payload subscription s = .ok (t, a) → ∀ c, ¬ c.Agree s t → Wrote (conditionReads ctx) ctx.program v s effect c := by
  intro effect
  have run := site.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  have untabled := untabled_of site.rest.formed run.1 site.unrun unseeded
  have starts : Starts ctx.program v s effect := ⟨catch_plain, site.rest.formed, untabled, run.1, runless⟩
  have stands : scope ∈ s.scopeMap := queued_stands site.rest.formed site.queued
  have seat : ∃ place, effect.places place ∧ place.scope ∈ s.scopeMap ∧ place.scope = (begunTask v flow element scope).id.scope := ⟨⟨scope, element⟩, rfl, stands, rfl⟩
  have absent : s.occurrenceMap[(⟨scope, element, .fresh v 0⟩ : OccurrenceId)]? = none := of_new site.rest.formed untabled ⟨0, rfl⟩
  have own : Of v (begunTask v flow element scope).id.ordinal := ⟨0, rfl⟩
  have mute : Mute effect := catch_mute
  have first : Runs (CatchSite ctx v flow scope source) (fun s => .ok ((openedTask v flow element scope type_ s).1, ())) (whole (conditionReads ctx) ctx.program v s effect) s :=
    fits (names := conditionReads ctx) (program := ctx.program) (effect := effect)
      ((Runs.mk (openedTask_local absent) (fun _ _ _ e ran => by cases ran) : Runs _ (fun s => .ok (openedTask v flow element scope type_ s)) _ s).map (fun _ => ()) fun _ => rfl)
      ⟨fun _ own => .own own, fun c read => by cases read with | own own => exact .own own | placed placed => exact .placed (place := ⟨scope, element⟩) rfl stands placed⟩
  have between : ∀ t, WellFormed ctx.program t → t.issuing = v → (∀ c, ¬ c.Agree s t → Wrote (conditionReads ctx) ctx.program v s effect c) → Grown s (begunTask v flow element scope) t →
      Between (conditionReads ctx) ctx.program v s effect t := fun t formed issuing told grown => ⟨formed, issuing, told, grown.seated mute site.rest.formed untabled seat⟩
  have made := begun_fresh (type_ := type_) declared typed catches unseeded site
  have told := fun c => first.changed site rfl c
  have b1 := between _ made.1.formed made.1.catching.begun.issuing told made.2
  have stay : ∀ t, WellFormed ctx.program t → t.occurrenceMap[(begunTask v flow element scope).id]? = some (begunTask v flow element scope) → scope ∈ t.scopeMap := fun t formed found => by
    obtain ⟨entry, inside, same⟩ := List.mem_map.mp (formed.owned.occurrenceScopes _ (mem_occurrenceList.mpr ⟨_, found⟩))
    rw [scopes_eq] at inside
    obtain ⟨key, at_⟩ := mem_scopeList.mp inside
    have : key = scope := (formed.distinct.scopesKeyed _ _ at_).symm.trans same
    exact Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [← this, at_]; rfl)
  have h2 := openCatch_held wired declared typed catches own (stay _ made.1.formed made.1.catching.begun.stands) made.1.catching
  obtain ⟨second, tell2⟩ := b1.hook starts made.1 (h2.1.on made.1 (fun _ at_ => at_.catching) fun _ _ => rfl) (h2.2.1 _ catch_covers)
  have third : ∀ t2, Registry.hooks.openCatch ctx subscription (begunTask v flow element scope) (openedTask v flow element scope type_ s).1 = .ok t2 →
      Runs (Subscribed ctx v (begunTask v flow element scope)) (lift (Registry.hooks.enterEvent ctx header payload (begunTask v flow element scope))) (whole (conditionReads ctx) ctx.program v s effect) t2 ∧
        ∀ t3, Registry.hooks.enterEvent ctx header payload (begunTask v flow element scope) t2 = .ok t3 →
          Runs (Waiting ctx v (begunTask v flow element scope)) (lift (Registry.hooks.behaveCatch ctx (begunTask v flow element scope))) (whole (conditionReads ctx) ctx.program v s effect) t3 := fun t2 ran2 => by
    obtain ⟨sub, grow2⟩ := fresh_subscribed declared typed catches unseeded rfl made.1 rfl rfl ran2
    have b2 := between _ sub.waiting.formed sub.issuing (tell2 t2 () (lift_ok.mpr ran2)) (grow2 _ made.2)
    have h3 := enterEvent_held wired (occurrence := begunTask v flow element scope) typed sub.waiting.formed sub.issuing (stay _ sub.waiting.formed sub.waiting.stands)
    obtain ⟨run3, tell3⟩ := b2.hook starts sub (h3.1.on sub (fun _ _ => trivial) fun _ _ => rfl) (h3.2.1 _ catch_entered (.inl own))
    refine ⟨run3, fun t3 ran3 => ?_⟩
    obtain ⟨⟨wait, issuing3⟩, grow3⟩ := subscribed_waiting declared typed catches unseeded rfl sub rfl ran3
    have b3 := between _ wait.formed issuing3 (tell3 t3 () (lift_ok.mpr ran3)) (grow3 _ (grow2 _ made.2))
    have h4 := behaveCatch_held wired declared typed catches own (stay _ wait.formed wait.stands) wait
    exact (b3.hook starts wait h4.1 (h4.2.1 _ catch_covers)).1
  have whole_ : Runs (CatchSite ctx v flow scope source) (body ctx v flow scope element type_ header payload subscription) (whole (conditionReads ctx) ctx.program v s effect) s := by
    refine Runs.next (Then := Fresh ctx v (begunTask v flow element scope)) whole_covers first site ?_ ?_
    · intro t a ran; cases ran
      refine Runs.next (Then := Subscribed ctx v (begunTask v flow element scope)) whole_covers second made.1 ?_ ?_
      · intro t2 a ran2
        have ran2 := lift_ok.mp ran2
        obtain ⟨run3, run4⟩ := third t2 ran2
        refine Runs.next (Then := Waiting ctx v (begunTask v flow element scope)) whole_covers run3 (fresh_subscribed declared typed catches unseeded rfl made.1 rfl rfl ran2).1 ?_ ?_
        · exact fun t3 a ran3 => run4 t3 (lift_ok.mp ran3)
        · exact fun t' _ _ held _ ran3 => (subscribed_waiting declared typed catches unseeded rfl held rfl (lift_ok.mp ran3)).1.1
      · exact fun t' _ _ held _ ran2 => (fresh_subscribed declared typed catches unseeded rfl held rfl rfl (lift_ok.mp ran2)).1
    · intro s' t a site' _ ran; cases ran
      exact (begun_fresh declared typed catches unseeded site').1
  exact ⟨whole_, fun t a ran c => whole_.changed site ran c⟩

end unit

#print axioms body_held

end K5bStages
