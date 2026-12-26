module

public import Casting
import all Casting
import all Survive
import all Tells
import all Kinds
import all EqualEffect
import all Mixed
import all Stretch
import all Arrived
import all Batch
import all Begins
import all Begun
import all Cancels
import all Caught
import all Crosses
import all Enters
import all EqualBegin
import all EqualBound
import all EqualCompact
import all EqualHook
import all EqualScan
import all EqualSettled
import all EqualTask
import all EqualWrite
import all Fired
import all Guarded
import all Hosted
import all Hosts
import all Inner
import all Jobs
import all Joining
import all Kernel.Feature.Flow
import all Kernel.Feature.Propagation
import all Kernel.Feature.Propagation.Throws
import all Kernel.Feature.Scopes
import all Kernel.Feature.Subscriptions
import all Kernel.Feature.Subscriptions.Conditions
import all Kernel.Feature.Work
import all Kernel.Hooks
import all Kernel.IL.Types
import all Kernel.Laws.Hooks
import all Kernel.Laws.IL.Reads
import all Kernel.Laws.Step
import all Kernel.Registry
import all Kernel.State
import all Kernel.State.Busy
import all Kernel.State.Draft
import all Kernel.State.Items
import all Kernel.State.Removal
import all Kernel.State.Token
import all Kernel.State.Wait
import all Kernel.Step
import all Kernel.Step.Begin
import all Kernel.Step.Commit
import all Kernel.Step.Finish
import all Kernel.Step.Jobs
import all Kernel.Step.Order
import all Kernel.Step.Release
import all Kernel.Step.Stale
import all Leads
import all Lineage
import all Mixing
import all Neighbours
import all Opens
import all Own
import all Pair
import all Raised
import all Removes
import all Scoped
import all Signalled
import all Stages
import all Standing
import all Thrown
import all Unit
import all Works

/-!
# Spike (K5b, sixteenth pilot): a heard Signal throw exchanged with an arrival

One cell of the exchange: the throw's unit and a kind that goes on with no occurrence of its own. What the pair owes beside its places is `Apart'` of the two
effects, which admission decides from the model. No kind is named.
-/

@[expose] public section

namespace K5bCasting

open Kernel Kernel.Step Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bOffered K5bUnit K5bStages K5bWaking K5bThrown K5bGeneral K5bClosers
open Kernel.Laws.State hiding ordered HangsOn Fired
open K5bAccuracy (Wired)
open K5bArrived (ArriveStart)
open K5bMixed (Mixed ClearEnd)

local instance waitsCasts : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t u : State} {v w : UnitKey} {flow : FlowId} {source : Option FlowSource} {e : ElementId} {scope : ScopeOccurrenceId} {header : Header} {payload : EventPayload} {record : SignalThrow} {type_ : String}

/-- **What is known of a token that reaches a Signal throw**, heard as it waits. -/
structure CastKnown (ctx : Ctx) (v : UnitKey) (flow : FlowId) (scope : ScopeOccurrenceId) (source : Option FlowSource) (e : ElementId) (header : Header) (payload : EventPayload) (record : SignalThrow) (type_ : String) (s : State) : Prop where
  unseeded : v ≠ .ofRoot .seed
  target : ctx.program.target? flow = some e
  unmarked : (ctx.program.element? e).any (·.jobBefore) = false
  plain : PlainThrow ctx e header payload record
  typed : ctx.program.sourceType? e = some type_
  start : CastStart ctx v flow scope source e header payload record type_ s
  interior : ∀ entry, s.scopeMap[scope]? = some entry → Interior ctx.program entry

abbrev castRun (ctx : Ctx) (v : UnitKey) (flow : FlowId) (scope : ScopeOccurrenceId) (source : Option FlowSource) : State → Outcome := tokenUnit Registry.hooks ctx v (.flow flow scope source)

/-- It works where its token lies and goes on with nothing. -/
abbrev castOwn (scope : ScopeOccurrenceId) : Own := ⟨scope, none, false⟩

theorem CastKnown.adds (wired : Wired ctx) (known : CastKnown ctx v flow scope source e header payload record type_ s) (ran : castRun ctx v flow scope source s = .ok t) : Adds (castOwn scope) s t := by
  obtain ⟨unseeded, target, unmarked, plain, typed, start, -⟩ := known
  obtain ⟨_, _, _, _, w, -, threw, rfl⟩ := cast_leaves wired plain typed target unmarked unseeded start ran
  obtain ⟨scopes, items, records, slots, variables, tokens, quiet, running⟩ := K5bHosts.fires_ended (v := v) (flow := flow) (scope := scope) (task := e) threw.bare
  have scopes := scopes.trans threw.scopes
  have items := items.trans threw.items
  have records := records.trans threw.records
  have slots := slots.trans threw.slots
  have variables := variables.trans threw.variables
  have tokens := tokens.trans threw.tokens
  refine { compact := K5bHosts.fires_compact threw.compact, quiet, running, runless := fun runless => by rw [slots]; exact runless, bound := fun bound => bound.frame scopes variables, items := fun key item found => .inl ⟨item, items ▸ found, rfl⟩, records := fun id o found => ?_,
           scopes := fun y entry found => .inl (scopes ▸ found), steady := fun y entry found => .inl (scopes ▸ found), held := fun id entry found => .inl ⟨entry, slots ▸ found⟩, parked := fun id flow found => .inl ⟨flow, slots ▸ found⟩,
           tokens := fun unit token found => .inl ?_, retained := fun issue record found => .inl ⟨record, slots ▸ found, rfl⟩, bodies := fun id run found => .inl ⟨run, slots ▸ found, rfl⟩ }
  · rw [records, Std.ExtTreeMap.getElem?_insert] at found
    split at found
    · rename_i same; cases Std.LawfulEqCmp.eq_of_compare same; exact .inr (Lies.here _)
    · exact .inl ⟨o, found⟩
  · rw [tokens, Std.ExtTreeMap.getElem?_erase] at found
    split at found
    · cases found
    · exact found

theorem CastKnown.clear (known : CastKnown ctx v flow scope source e header payload record type_ s) : ClearEnd ctx s v := fun flow' scope' source' target queued lands ends => by
  rw [known.start.site.queued] at queued; cases queued
  rw [known.target] at lands; cases lands
  obtain ⟨header', payload', event, throws⟩ := ends
  rw [known.plain.declared] at event; cases event
  simp_all [EventPayload.throw?, known.plain.throws]

/-- The throw keeps every fact of the whole state. -/
theorem CastKnown.whole (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (whole : Whole ctx s) (known : CastKnown ctx v flow scope source e header payload record type_ s) (ran : castRun ctx v flow scope source s = .ok t) : Whole ctx t := by
  have adds := known.adds wired ran
  have queued := known.start.site.queued
  have clear := known.clear
  unfold castRun tokenUnit at ran
  cases moved : moveToken Registry.hooks ctx v (.flow flow scope source) (s.takeToken v) with
  | error e => rw [moved] at ran; cases ran
  | ok a =>
    rw [moved] at ran; cases ran
    exact ⟨K5bFired.Mixed.unreport wired (whole.mixed.step wired asked clear (.token queued moved)), unreported_calls (calls_mixed ⟨whole.mixed.placed.1, whole.calls⟩ whole.mixed.between (.token queued moved)), whole.references, whole.apart, adds.bound whole.bound⟩

theorem CastKnown.rested (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (whole : Whole ctx s) (known : CastKnown ctx v flow scope source e header payload record type_ s) (ran : castRun ctx v flow scope source s = .ok t) : Rested ctx.program t :=
  have adds := known.adds wired ran
  ⟨(known.whole wired asked whole ran).mixed.placed.1, adds.compact, adds.quiet, adds.running⟩

theorem CastKnown.runs (wired : Wired ctx) (known : CastKnown ctx v flow scope source e header payload record type_ s) :
    Runs (CastStart ctx v flow scope source e header payload record type_) (lift (castRun ctx v flow scope source)) (castCells ctx v flow e scope type_ header payload record s) s :=
  cast_held wired known.plain known.typed known.target known.unmarked known.unseeded known.start known.interior

/-- What the hook reads, told at the unit's start. -/
theorem CastKnown.reads (wired : Wired ctx) (known : CastKnown ctx v flow scope source e header payload record type_ s) {c : Cell}
    (read : (throwCells ctx v (.event header payload) (.signal record) (begunTask v flow e scope) (arrived v flow e scope type_ s)).reads c) : (castCells ctx v flow e scope type_ header payload record s).reads c := by
  have at_ := known.start.toArriveStart
  have run := at_.site.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  have untabled := at_.untabled known.unseeded
  have runless : s.slots.compensation.runMap = ∅ ∧ ∀ x, s.slots.compensation.holders.getD x ∅ = ∅ := ⟨at_.runless, K5bRaised.unheld_none at_.site.rest.formed at_.runless⟩
  have stands : scope ∈ s.scopeMap := queued_stands at_.site.rest.formed at_.site.queued
  have shape := arrived_shape (e := e) (type_ := type_) known.unseeded at_
  have own : Of v (begunTask v flow e scope).id.ordinal := ⟨0, rfl⟩
  have first : Runs (CastStart ctx v flow scope source e header payload record type_) (fun s => .ok (arrived v flow e scope type_ s, ())) (castCells ctx v flow e scope type_ header payload record s) s :=
    fits ((Runs.mk (openedTask_local (at_.absent known.unseeded)) (fun _ _ _ e ran => by cases ran) : Runs _ (fun s => .ok (openedTask v flow e scope type_ s)) _ s).map (fun _ => ()) fun _ => rfl)
      ⟨fun _ own => .own own, fun c read => by cases read with | own own => exact .own own | placed placed => exact .placed (place := ⟨scope, e⟩) (.inl rfl) stands placed⟩
  have told := first.changed known.start rfl
  have plain : K5bPlain.Plain v s (castEffect ctx v flow e scope type_ header payload record s) := cast_plain
  have made := plain.made at_.site.rest.formed untabled told (arrived_formed known.unseeded at_) runless ((arrived_grown known.unseeded at_).seated cast_mute at_.site.rest.formed untabled ⟨⟨scope, e⟩, .inl rfl, stands, rfl⟩)
  have hook := arriveThrow_held wired (header := header) (payload := payload) (thrown := .signal record) (occurrence := begunTask v flow e scope) (owner := .event header payload) (element := (·.element)) (s := arrived v flow e scope type_ s)
    known.plain.declared rfl (by unfold EventPayload.throw?; rw [known.plain.throws]) own (arrived_formed known.unseeded at_) (by rw [shape.1]; exact stands) (arrived_throwing known.unseeded at_) (fun entry found => known.interior entry (shape.1 ▸ found))
  exact .inl ((made.tells plain at_.site.rest.formed untabled told shape.2.2.2.2.2.2.2.2.2.1 run.1 (hook.2 _ ⟨fun _ => id, fun _ => id, fun _ => id, fun _ => id, fun _ => id⟩)).reads c read)

/-- **It still starts as it did after any unit** that adds what `Adds` says and leaves what the throw reads: who hears it included. -/
theorem CastKnown.lasts (wired : Wired ctx) (known : CastKnown ctx v flow scope source e header payload record type_ s) {q : Own} (adds : Adds q s u) (rest : Rested ctx.program u) (bound : VarsBound s)
    (same : ∀ c, (castCells ctx v flow e scope type_ header payload record s).reads c → c ≠ .running → c.Agree s u) : CastKnown ctx v flow scope source e header payload record type_ u := by
  have at_ := known.start.toArriveStart
  have mine : ∀ {c}, Owns v c → (castCells ctx v flow e scope type_ header payload record s).reads c := fun own => .inl (.own own)
  have stands : scope ∈ s.scopeMap := queued_stands at_.site.rest.formed at_.site.queued
  have seat : (Cell.scope scope).Agree s u := same _ (.inl (.placed (place := ⟨scope, e⟩) (.inl rfl) stands (.scope (List.suffix_refl _)))) nofun
  have start' : ArriveStart ctx v flow scope source u := by
    refine ⟨⟨rest, ?_, ?_⟩, adds.bound bound, adds.runless at_.runless⟩
    · have := same _ (mine .taken) nofun; simp only [Cell.Agree] at this; exact this.trans at_.site.queued
    · have := same _ (mine .transition) nofun; simp only [Cell.Agree] at this
      exact (Std.ExtTreeMap.contains_eq_isSome_getElem?.trans (this ▸ rfl)).trans (Std.ExtTreeMap.contains_eq_isSome_getElem?.symm.trans at_.site.unrun)
  have running : (Cell.running).Agree s u := rest.running.trans at_.site.rest.running.symm
  have agrees : ∀ c, (castCells ctx v flow e scope type_ header payload record s).reads c → c.Agree s u := fun c read => by
    by_cases own : c = .running
    · subst own; exact running
    · exact same c read own
  have opens : ∀ c, BroadcastReads ctx v (.event header payload) record (begunTask v flow e scope) (arrived v flow e scope type_ s) c → c.Agree (arrived v flow e scope type_ s) (arrived v flow e scope type_ u) := fun c read => by
    have within := known.reads wired read
    have first := (Runs.mk (openedTask_local (d := e) (type_ := type_) (at_.absent known.unseeded)) (fun _ _ _ e ran => by cases ran) : Runs (ArriveStart ctx v flow scope source) (fun s => .ok (openedTask v flow e scope type_ s)) _ s)
    obtain ⟨_, ran, cells⟩ := first.located u start' (fun c read => agrees c (by
      cases read with
      | own own => exact mine own
      | placed placed => exact .inl (.placed (place := ⟨scope, e⟩) (.inl rfl) stands placed))) _ _ rfl
    have same_ : arrived v flow e scope type_ u = _ := congrArg Prod.fst (Except.ok.inj ran)
    rw [same_]
    by_cases own : Owns v c
    · exact (cells c).1 own fun _ => agrees c within
    · have away := (cells c).2 own
      exact away.1.symm.trans ((agrees c within).trans away.2)
  have throws : payload.throw? = some (.signal record) := by unfold EventPayload.throw?; rw [known.plain.throws]
  have reads : throwReads (.event header payload) = (valuesRead record.name.toList).union ((copyReads record.payload).union ((record.businessKey.map expressionReads).getD {})) := by
    unfold throwReads; simp only [Element.event?, Option.bind_some, throws, throwView, Option.map_some, Option.getD_some]
  refine ⟨known.unseeded, known.target, known.unmarked, known.plain, known.typed, ⟨start', fun g picked => ?_⟩, fun entry found => known.interior entry (by simp only [Cell.Agree] at seat; exact seat ▸ found)⟩
  refine known.start.heard g ?_
  rw [← picked]
  exact (broadcasting_seen wired (thrown := .signal record) (owner := .event header payload) ⟨0, rfl⟩ rfl reads (arrived_throwing known.unseeded at_) opens).symm

/-- It changes no status. -/
theorem CastKnown.status (wired : Wired ctx) (known : CastKnown ctx v flow scope source e header payload record type_ s) (ran : castRun ctx v flow scope source s = .ok t) : t.status = s.status := by
  obtain ⟨_, _, kept⟩ := (known.runs wired).located s known.start (fun c _ => .refl c s) t () (lift_ok.mpr ran)
  have := ((kept .status).2 fun written => by
    cases written with
    | own owned => cases owned
    | solely _ _ named => obtain ⟨_, no⟩ := named; cases no
    | acted _ acted => cases acted
    | taken _ _ held => cases held
    | removed _ _ _ _ clears => cases clears
    | closing _ closed => cases closed
    | counting _ counted => cases counted
    | ended removes => cases removes.1
    | unhosted _ no => cases no
    | gone _ no => cases no
    | marked _ _ _ no => cases no).1
  simpa only [Cell.Agree] using this

/-! ## Beside an arrival -/

theorem regionless {q : Own} (idle : q.acts = none) (x : ScopeOccurrenceId) : ¬ q.region s x := fun ⟨_, acts, _⟩ => by rw [idle] at acts; cases acts

theorem unreached {q : Own} {e' : Effect} (calm : Calm ctx.program q e' s) (idle : q.acts = none) (base : ScopeOccurrenceId) : ¬ Reaches ctx.program s e' base := fun reaches =>
  let ⟨_, inside, _⟩ := calm.reaches reaches; regionless idle _ inside

/-- A unit that goes on with nothing leaves by no cell of its own. -/
theorem extraless {q : Own} (idle : q.acts = none) {c : Cell} (extra : Extra q s c) : False := by
  cases extra with
  | gone _ acts => rw [idle] at acts; cases acts
  | departed _ acts => rw [idle] at acts; cases acts
  | binding _ _ inside => exact regionless idle _ inside

/-- **A heard throw and an arrival touch no cell the other writes**, from their effects lying apart: `Apart'` keeps an arrival from opening what the throw resumes. -/
theorem cast_apart (wired : Wired ctx) (known : CastKnown ctx v flow scope source e header payload record type_ s) {q : Own} {e' : Effect} {G : Foot} (b : Tells (conditionReads ctx) ctx.program w q e' G s) (idle : q.acts = none) (rests : ∀ thing, ¬ e'.resumes thing)
    (unrelated : Unrelated v w) (apart : Apart' (castEffect ctx v flow e scope type_ header payload record s) e') :
    (∀ c, (castCells ctx v flow e scope type_ header payload record s).writes c → c ≠ .running → ¬ G.reads c ∧ (¬ c.Scan → ¬ G.writes c)) ∧
      ∀ c, G.writes c → c ≠ .running → ¬ (castCells ctx v flow e scope type_ header payload record s).reads c := by
  have rest := known.start.site.rest
  have formed := rest.formed
  have idle_ : s.issuing = .ofRoot .seed := congrArg Prod.fst rest.running
  have unreaching : ∀ base, ¬ Reaches ctx.program s (castEffect ctx v flow e scope type_ header payload record s) base := fun base ⟨_, _, _, _, removes, _⟩ => nomatch removes.1
  have told' : Told (conditionReads ctx) ctx.program w s e' G := ⟨fun c written => (b.writes c written).resolve_left (extraless idle), fun c read => (b.reads c read).resolve_left (extraless idle)⟩
  have acts' : ∀ id, ¬ e'.acts id := fun id acts => by have := b.calm.acts id acts; rw [idle] at this; cases this
  have splits := fun {F : Foot} (told : Told (conditionReads ctx) ctx.program v s (castEffect ctx v flow e scope type_ header payload record s) F) => told_apart formed idle_ unrelated ⟨known.start.site.unrun, known.unseeded⟩ ⟨b.unrun, b.unseeded⟩ apart told told'
    (fun ⟨base, reaches⟩ => (unreached b.calm idle base reaches).elim) (fun ⟨base, reaches⟩ => (unreaching base reaches).elim) (fun ⟨base, reaches⟩ => (unreaching base reaches).elim)
    ⟨fun used _ => rests used.thing, fun used uses => (b.calm.uses used uses).elim⟩ (fun id both => acts' id both.2) (fun x _ => ⟨fun sole => sole.elim, fun sole => (b.calm.sole x sole).elim⟩)
    (fun _ _ vacates => (nomatch vacates.ending.acts)) (fun id _ vacates => (acts' id vacates.ending.acts).elim) (fun base reaches => (unreaching base reaches).elim) b.calm.rooted
  have reading := splits ⟨fun _ no => no.elim, fun _ read => read⟩ (F := ⟨Read (conditionReads ctx) ctx.program v s (castEffect ctx v flow e scope type_ header payload record s), fun _ => False⟩)
  have writing := splits ⟨fun _ wrote => wrote, fun _ no => no.elim⟩ (F := ⟨fun _ => False, Wrote (conditionReads ctx) ctx.program v s (castEffect ctx v flow e scope type_ header payload record s)⟩)
  refine ⟨writing.1, fun c written own read => ?_⟩
  rcases read with read | ⟨wrote, keyed⟩
  · exact reading.2 c written own read
  · exact (writing.1 c wrote own).2 keyed written

/-- What a heard throw and an arrival owe of each other. -/
structure Beside_ (ctx : Ctx) (v : UnitKey) (flow : FlowId) (e : ElementId) (scope : ScopeOccurrenceId) (type_ : String) (header : Header) (payload : EventPayload) (record : SignalThrow) (w : UnitKey) (q : Own) (e' : Effect) (s : State) : Prop where
  idle : q.acts = none
  rests : ∀ thing, ¬ e'.resumes thing
  unrelated : Unrelated v w
  apart : Apart' (castEffect ctx v flow e scope type_ header payload record s) e'

theorem idle_sep {p q : Own} (one : p.acts = none) (two : q.acts = none) : Sep s p q :=
  ⟨fun _ acts => absurd (one.symm.trans acts) nofun, fun x inside => (regionless one x inside).elim, fun x inside => (regionless two x inside).elim⟩

section cell
variable (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (whole : Whole ctx s) (known : CastKnown ctx v flow scope source e header payload record type_ s)
  {q : Own} {e' : Effect} {G V : Foot} {run : State → Outcome} {Holds : State → Prop} (b : Neighbour ctx w q e' G V run Holds s) (beside : Beside_ ctx v flow e scope type_ header payload record w q e' s)
include wired asked whole known b beside

/-- What the pair's cells say of the states between. -/
theorem cast_between : (∀ t, castRun ctx v flow scope source s = .ok t → Holds t ∧ ∀ y, run t = .ok y → Rested ctx.program y) ∧
    ∀ u, run s = .ok u → CastKnown ctx v flow scope source e header payload record type_ u := by
  have cells := cast_apart wired known b.tells beside.idle beside.rests beside.unrelated beside.apart
  refine ⟨fun t ran => ?_, fun u made => ?_⟩
  · obtain ⟨_, _, kept⟩ := (known.runs wired).located s known.start (fun c _ => .refl c s) t () (lift_ok.mpr ran)
    exact b.lasts (castOwn scope) t (idle_sep rfl beside.idle) (fun _ _ no => nomatch no) (known.adds wired ran) (known.whole wired asked whole ran) fun c read own => ((kept c).2 fun written => (cells.1 c written own).1 read).1
  · exact known.lasts wired (b.adds u made) (b.rested made) whole.bound fun c read own => b.still made fun written => cells.2 c (b.writes c written) own read

/-- The arrival's token waits on. -/
theorem waits_on (reads : V.reads (.token w)) (ran : castRun ctx v flow scope source s = .ok t) : t.queuedTokens[w]? = s.queuedTokens[w]? := by
  have cells := cast_apart wired known b.tells beside.idle beside.rests beside.unrelated beside.apart
  obtain ⟨_, _, kept⟩ := (known.runs wired).located s known.start (fun c _ => .refl c s) t () (lift_ok.mpr ran)
  have := ((kept (.token w)).2 fun written => (cells.1 _ written nofun).1 reads).1
  simpa only [Cell.Agree] using this

/-- **The throw, then the arrival: they change places.** -/
theorem cast_then (ran : castRun ctx v flow scope source s = .ok t) {y : State} (ran' : run t = .ok y) : ∃ u, run s = .ok u ∧ castRun ctx v flow scope source u = .ok y := by
  have cells := cast_apart wired known b.tells beside.idle beside.rests beside.unrelated beside.apart
  have ⟨after, before⟩ := cast_between wired asked whole known b beside
  obtain ⟨u, one, two⟩ := units_meet (a := ()) (b := ()) (lift_ok.mpr ran) (lift_ok.mpr ran') (known.runs wired) b.runs known.start b.holds (after t ran).1 (fun u _ made => (before u (lift_ok.mp made)).start)
    known.start.site.rest (known.rested wired asked whole ran) (fun u _ made => b.rested (lift_ok.mp made)) (fun y _ made => (after t ran).2 y (lift_ok.mp made))
    (fun u _ y _ made then_ => (before u (lift_ok.mp made)).rested wired asked (b.whole u (lift_ok.mp made)) (lift_ok.mp then_))
    (fun c written own => ⟨fun read => (cells.1 c written own).1 (b.reads c read), fun keyed written' => (cells.1 c written own).2 keyed (b.writes c written')⟩) fun c written own => cells.2 c (b.writes c written) own
  exact ⟨u, (lift_ok (a := ())).mp one, (lift_ok (a := ())).mp two⟩

/-- **The arrival, then the throw: they change places.** -/
theorem then_cast (ran : run s = .ok u) {y : State} (ran' : castRun ctx v flow scope source u = .ok y) : ∃ t, castRun ctx v flow scope source s = .ok t ∧ run t = .ok y := by
  have cells := cast_apart wired known b.tells beside.idle beside.rests beside.unrelated beside.apart
  have ⟨after, before⟩ := cast_between wired asked whole known b beside
  obtain ⟨t, one, two⟩ := units_meet (a := ()) (b := ()) (lift_ok.mpr ran) (lift_ok.mpr ran') b.runs (known.runs wired) b.holds known.start (before u ran).start (fun t _ made => (after t (lift_ok.mp made)).1)
    known.start.site.rest (b.rested ran) (fun t _ made => known.rested wired asked whole (lift_ok.mp made)) (fun y _ made => (before u ran).rested wired asked (b.whole u ran) (lift_ok.mp made))
    (fun t _ y _ made then_ => (after t (lift_ok.mp made)).2 y (lift_ok.mp then_))
    (fun c written own => ⟨cells.2 c (b.writes c written) own, fun keyed written' => (cells.1 c written' own).2 keyed (b.writes c written)⟩) fun c written own read => (cells.1 c written own).1 (b.reads c read)
  exact ⟨t, (lift_ok (a := ())).mp one, (lift_ok (a := ())).mp two⟩
end cell

end K5bCasting

#print axioms K5bCasting.cast_then
#print axioms K5bCasting.then_cast
