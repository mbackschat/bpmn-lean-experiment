module

public import Crossing
import all Crossing
import all Closers
import all Scribes
import all Exits
import all Batch
import all Survive
import all Bound
import all Needs
import all Kinds
import all Raised
import all Tells
import all Stretch
import all EqualLeave
import all EqualBound
import all EqualIndex
import all Kernel.Proofs.Concurrency.Absence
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
import all Bared
import all Standing
import all Arrived
import all Hosts
import all Guarded
import all Pair
import all Batches
import all Grid
import all Begun
import all Stays
import all Exchange

/-!
# A completion that writes against the ten kinds that do not

One theorem for every pair of the writing completion and a built kind, in both orders: the two effects lie apart (`Apart'`), and the pair owes what two
kinds owe (`Sep`). `Calm`, `Own` and `Sep` stay as they are: the writer is told by its effect and needs no `Calm`.
-/

@[expose] public section

namespace K5bClosers

open Kernel Kernel.Step Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bGeneral K5bOffered K5bExchange K5bUnit K5bPlain K5bWipes
open Kernel.Laws.State hiding ordered HangsOn Fired
open Kernel.State (atOrBelow below)
open K5bCancels (Gone Departed Stranger Foreign)
open K5bWaking (conditionReads)
open K5bTallied (tally Bare)
open K5bSignalled (Rim Brim)
open K5bAccuracy (Wired)

local instance waitsMixing : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t u : State} {v w : UnitKey} {x : ScopeOccurrenceId} {entry : ScopeOccurrence} {o : Occurrence} {header : Header} {payload : ScopePayload} {type_ : String} {writes : List (String × Value)} {flows : List FlowId}
  {names : ElementId → String → Prop} {q : Own} {e' : Effect} {G : Foot} {reads : ScopeOccurrenceId × String → Prop} {uses : Laws.Flow.Use → Prop}

/-- What the completion owes a pair, in the vocabulary of the kinds. -/
def closerOwn (o : Occurrence) : Own := ⟨o.scope, some o.id, true⟩

theorem Closes.regions (closes : Closes ctx v x entry o s) {y : ScopeOccurrenceId} (inside : (closerOwn o).region s y) : y = x := by
  obtain ⟨_, acts, inside⟩ := inside
  cases acts; exact closes.region y inside

theorem Closes.regioned (closes : Closes ctx v x entry o s) : (closerOwn o).region s x := by
  obtain ⟨e, found, owns, _⟩ := closes.bare.entry
  exact region_of closes.rest.formed rfl found owns

/-- The writer wakes nothing and spends nothing: its effect uses nothing, reads no condition, and nothing waits for the Sub-Process. -/
theorem closer_wakes {item : OpenItem} : ¬ Wakened names ctx.program s (closerEffect o writes) item := fun wakened => by
  rcases wakened.written with ⟨name, scope, named, _⟩ | first
  · exact wakened.reads name named scope
  · exact first.sole

/-- **What a pair of a completion and a kind owes beside `Sep`, where conditions hear the completion.** `E` is the completion's effect. -/
structure Unwoken (names : ElementId → String → Prop) (program : Program) (s : State) (E e' : Effect) (q : Own) : Prop where
  /-- The kind goes on with nothing the writes wake. -/
  resumed : ∀ used, E.uses used → ¬ e'.resumes used.thing
  /-- What waits for the occurrence it ends hears nothing. -/
  quiet : ∀ item : OpenItem, s.openItems[item.id]? = some item → q.ends = true → q.acts = some item.id.occurrence → ¬ Spends names program E item ∧ ¬ Wakened names program s E item
  /-- What hears the writes looks at no scope occurrence that ends with it. -/
  away : ∀ item, Wakened names program s E item → ∀ x y, q.region s x → Above y x → ¬ (Above item.id.occurrence.scope y ∨ Hosts s item y)

/-- Where nothing hears the writes, nothing is owed. -/
theorem unwoken_deaf (closes : Closes ctx v x entry o s) (b : Tells names ctx.program w q e' G s) (sep : Sep s (closerOwn o) q) : Unwoken names ctx.program s (closerEffect o writes) e' q where
  resumed _ used := used.elim
  away _ wakened := absurd wakened closer_wakes
  quiet item stood ends acts := by
    refine ⟨fun spends => ?_, closer_wakes⟩
    have free := b.waits item stood acts
    cases spends with
    | takes _ uses => exact uses
    | ends _ ends => exact ends
    | resumes _ resumes _ => exact resumes
    | hung attached => rw [free] at attached; cases attached

/-- **What the kind leaves by, the writer tells nothing of.** -/
theorem kind_foreign (closes : Closes ctx v x entry o s) (b : Tells names ctx.program w q e' G s) (sep : Sep s (closerOwn o) q) (called : CalledOnce s) (unwoken : Unwoken names ctx.program s (hearing o writes reads uses) e' q) {c : Cell} (extra : Extra q s c) :
    ¬ Wrote names ctx.program v s (hearing o writes reads uses) c ∧ ¬ Read names ctx.program v s (hearing o writes reads uses) c := by
  have formed := closes.rest.formed
  have untabled := untabled_of formed (congrArg Prod.fst closes.rest.running) closes.idles.unrun closes.idles.unseeded
  have stranger : ∀ {id : OccurrenceId} {r : Occurrence}, q.ends = true → q.acts = some id → s.occurrenceMap[id]? = some r → Stranger names ctx.program v s (hearing o writes reads uses) id r := fun {id r} ends acts record =>
    { formed, untabled, record
      idle := fun no => sep.acts o.id rfl ((show id = o.id from no) ▸ acts)
      quiet := fun item stood at_ => unwoken.quiet item stood ends (at_ ▸ acts)
      unheld := b.unheld id ends acts
      outside := fun _ reaches => absurd reaches closer_reaches
      away := fun y e found owns place places => by cases places; exact (sep.clear' y (region_of formed acts found owns)).1 }
  cases extra with
  | gone ends acts record gone => exact (stranger ends acts record).gone gone
  | @departed id r y c ends acts inside record departed =>
    obtain ⟨_, id', e, acts', found, owns⟩ := region_stands formed inside
    cases acts.symm.trans acts'
    exact Foreign.departed { stranger ends acts record with owned := ⟨e, found, owns⟩, beyond := fun _ reaches => absurd reaches closer_reaches, called } departed
  | @binding x' y name ends stands inside above =>
    have own : ¬ Owns v (.binding y name) := fun own => by
      generalize at_ : Cell.binding y name = c at own
      cases own with
      | binding _ entered => cases at_; exact unentered formed untabled stands ⟨_, _, _, rfl, entered⟩
      | _ => cases at_
    have away : ¬ Above o.scope y := fun around => (sep.clear' x' inside).1 (List.IsSuffix.trans above around)
    have ending : ∀ {id z}, Ending s (hearing o writes reads uses) id z → z ≠ y := fun {id z} ending same => by
      obtain ⟨e, found, owns⟩ := ending.owned
      exact (sep.clear' x' inside).2 z (region_of formed (congrArg some ending.acts.symm) found owns) (same ▸ above)
    refine ⟨fun wrote => ?_, fun read => ?_⟩
    · generalize at_ : Cell.binding y name = c at wrote
      cases wrote with
      | own owned => exact own (at_ ▸ owned)
      | binding _ _ _ writes => cases at_; exact away writes.1
      | solely solely _ _ => exact solely.sole
      | acted _ at_c => cases at_c <;> cases at_
      | unhosted _ at_c => cases at_.trans at_c
      | taken _ _ at_c => cases at_c <;> cases at_
      | gone _ at_c => cases at_.trans at_c
      | removed reaches _ _ _ at_c => exact absurd reaches closer_reaches
      | recorded _ at_c => cases at_
      | marked _ _ _ at_c => cases at_.trans at_c
      | closing closing at_c =>
        cases at_c with
        | binding => cases at_; exact ending closing.toEnding rfl
        | _ => cases at_
      | counting counting _ => exact counting.sole
      | ended _ _ _ _ at_c => cases at_c <;> cases at_
      | _ => cases at_
    · generalize at_ : Cell.binding y name = c at read
      cases read with
      | own owned => exact own (at_ ▸ owned)
      | placed _ _ at_c => cases at_c <;> cases at_
      | binding places _ around _ => cases at_; cases places; exact away around
      | solely solely _ => exact solely.sole
      | rewritten _ _ _ writes => cases at_; exact away writes.1
      | woken wakened around =>
        cases around with
        | binding _ _ lies _ => cases at_; exact unwoken.away _ wakened _ _ inside above lies
        | _ => cases at_
      | acted _ at_c => cases at_c <;> cases at_
      | unhosting _ at_c => cases at_c <;> cases at_
      | known _ at_c => cases at_.trans at_c
      | released _ _ at_c => cases at_.trans at_c
      | held _ at_c => cases at_c <;> cases at_
      | gone _ at_c => cases at_.trans at_c
      | removing reaches _ _ _ _ at_c => exact absurd reaches closer_reaches
      | named _ _ _ _ at_c => exact named_unbound (at_ ▸ at_c)
      | marked _ _ _ at_c => cases at_.trans at_c
      | ended _ _ _ _ at_c => cases at_c <;> cases at_
      | closing closing at_c =>
        cases at_c with
        | binding => cases at_; exact ending closing.toEnding rfl
        | _ => cases at_
      | counting counting _ => exact counting.sole
      | leaving leaves _ at_c =>
        cases at_c with
        | binding => cases at_; exact ending leaves rfl
        | _ => cases at_
      | _ => cases at_

/-- Its cells, with its own token's, which it never takes. -/
def openly (v : UnitKey) (o : Occurrence) (x : ScopeOccurrenceId) (writes : List (String × Value)) (s : State) : Foot := ⟨fun c => (spoken v o x writes s).reads c ∨ c = .token v, (spoken v o x writes s).writes⟩

/-- What a completion touches beside its own cells where conditions hear it: its effect tells of it, and it reads for the items its writes wake. -/
structure Hearkens (names : ElementId → String → Prop) (program : Program) (v : UnitKey) (s : State) (E : Effect) (H : Foot) : Prop where
  told : Told names program v s E H
  named : ∀ scope name, H.reads (.binding scope name) → ∃ item, Wakened names program s E item ∧ Around names s item (.binding scope name)
  seen : ∀ p (key : ItemKey) item, H.reads (.itemsWhere p) → s.openItems[key]? = some item → p item = true → Wakened names program s E item

theorem hearkens_none {E : Effect} : Hearkens names ctx.program v s E ⟨fun _ => False, fun _ => False⟩ := ⟨⟨fun _ no => no.elim, fun _ no => no.elim⟩, fun _ _ no => no.elim, fun _ _ _ no => no.elim⟩

/-- The completion's cells with those, and its own token's. -/
def aloud (v : UnitKey) (o : Occurrence) (x : ScopeOccurrenceId) (writes : List (String × Value)) (s : State) (H : Foot) : Foot := ⟨fun c => (openly v o x writes s).reads c ∨ H.reads c, fun c => (openly v o x writes s).writes c ∨ H.writes c⟩

/-- What a kind's removal must know of the writer: where it works and which names it reads. -/
theorem closer_beside (closes : Closes ctx v x entry o s) (b : Tells names ctx.program w q e' G s) (sep : Sep s (closerOwn o) q) (untokened : s.queuedTokens[v]? = none) {H : Foot}
    (hears : Hearkens names ctx.program v s (hearing o writes reads uses) H) : Beside names ctx.program v s e' (hearing o writes reads uses) (aloud v o x writes s H) where
  stands place places := by cases places; exact closes.stands
  seat token found := by rw [untokened] at found; cases found
  named scope name stands reads := by
    rcases reads with ((⟨read, _⟩ | no) | heard) | written
    · rcases read with leaving | naming | read
      · cases leaving with
        | brim brim => cases brim with | rim rim => cases rim
        | inner kept =>
          cases kept
          obtain ⟨e, found, owns, _⟩ := closes.bare.entry
          exact .inl ⟨⟨o.scope, o.element⟩, rfl, .inr ((owned_parent closes.rest.formed found owns).trans (congrArg some closes.homed))⟩
      · cases naming
      · cases read with
        | named _ at_ => exact (named_unbound at_).elim
        | landing landing =>
          cases landing with
          | chain reads => cases reads with | binding above _ => exact .inl ⟨⟨o.scope, o.element⟩, rfl, .inl above⟩
    · cases no
    · exact .inr (hears.named scope name heard)
    · exact .inl ⟨⟨o.scope, o.element⟩, rfl, .inl written.1⟩
  seen p key item reads found hit := by
    rcases reads with (⟨read, _⟩ | no) | heard
    · rcases read with leaving | naming | read
      · cases leaving with
        | brim brim => cases brim with | rim rim => cases rim
        | inner kept => cases kept
      · cases naming
      · cases read with
        | named _ at_ => exact (named_unscanned at_).elim
        | landing landing => cases landing with | chain reads => cases reads
    · cases no
    · exact .inr (hears.seen p key item heard found hit)
  outside place places y _ reaches above _ _ := by cases places; exact (sep.outside b.calm reaches above).elim
  rooted := fun _ reaches => absurd reaches closer_reaches

/-- **A completion that writes and a kind that does not touch no cell the other writes, whoever hears the completion**, from their effects lying apart, `Sep` and
`Unwoken`. -/
theorem mixing_apart (closes : Closes ctx v x entry o s) (b : Tells names ctx.program w q e' G s) (sep : Sep s (closerOwn o) q) (unrelated : Unrelated v w) (called : CalledOnce s) (free : ∀ y, s.slots.compensation.holders.getD y ∅ = ∅)
    (unheld : s.slots.heldMap[o.id]? = none) (untokened : s.queuedTokens[v]? = none) (apart : Apart' (hearing o writes reads uses) e') (unwoken : Unwoken names ctx.program s (hearing o writes reads uses) e' q) {H : Foot}
    (hears : Hearkens names ctx.program v s (hearing o writes reads uses) H) :
    (∀ c, ((closerCells v o x writes s).writes c ∨ H.writes c) → c ≠ .running → ¬ G.reads c ∧ (¬ c.Scan → ¬ G.writes c)) ∧
      ∀ c, G.writes c → c ≠ .running → ¬ (((closerCells v o x writes s).reads c ∨ H.reads c) ∨ c = .token v) := by
  have formed := closes.rest.formed
  have told := closer_told (names := names) (writes := writes) (reads := reads) (uses := uses) closes free
  have told_ : Told names ctx.program v s (hearing o writes reads uses) (aloud v o x writes s H) :=
    ⟨fun c written => written.elim (told.writes c) (hears.told.writes c), fun c read => read.elim (·.elim (told.reads c) fun same => same ▸ .own .taken) (hears.told.reads c)⟩
  have inside := closes.regioned
  have mine := fun {c} => (Foreign.departed (names := names) (program := ctx.program) (w := w) (effect := e') (c := c) (id := o.id) (o := o) (x := x) (s := s)
    { formed, untabled := untabled_of formed (congrArg Prod.fst closes.rest.running) b.unrun b.unseeded, record := closes.idles.record, idle := fun no => sep.acts o.id rfl (b.calm.acts _ no),
      quiet := fun item stands same => absurd same (closes.waits _ item stands).1, unheld, outside := fun _ reaches => closes.homed ▸ sep.outside b.calm reaches,
      away := fun y e found owns place places => sep.unplaced b.calm (region_of formed rfl found owns) places, owned := let ⟨e, found, owns, _⟩ := closes.bare.entry; ⟨e, found, owns⟩,
      beyond := fun _ reaches => (sep.unreached b.calm inside reaches).1, called })
  have theirs := fun {c} => kind_foreign (writes := writes) closes b sep called unwoken (c := c)
  have both := fun {c} (one : Departed o.id x o s c) (two : Extra q s c) => extras_apart formed called sep (.departed (own := closerOwn o) rfl rfl inside closes.idles.record one) two
  obtain ⟨one, two⟩ := told_apart formed (congrArg Prod.fst closes.rest.running) unrelated ⟨closes.idles.unrun, closes.idles.unseeded⟩ ⟨b.unrun, b.unseeded⟩ apart told_ b.told
    (fun _ => closer_beside closes b sep untokened hears) (fun ⟨_, reaches⟩ => absurd reaches closer_reaches) (fun ⟨_, reaches⟩ => absurd reaches closer_reaches) ⟨fun used uses => unwoken.resumed used uses, fun _ used => (b.calm.uses _ used).elim⟩
    (fun id ⟨a, c⟩ => sep.acts o.id rfl ((show id = o.id from a) ▸ b.calm.acts _ c)) (fun y _ => ⟨fun sole => sole.elim, fun sole => (b.calm.sole y sole).elim⟩)
    (fun id y vacates place places => by
      obtain ⟨e, found, owns⟩ := vacates.ending.owned
      exact sep.unplaced b.calm (region_of formed (congrArg some vacates.ending.acts.symm) found owns) places)
    (fun id y vacates place places => by
      obtain ⟨e, found, owns⟩ := vacates.ending.owned
      cases places; exact (sep.clear' y (region_of formed (b.calm.acts _ vacates.ending.acts) found owns)).1)
    (fun _ reaches => absurd reaches closer_reaches) b.calm.rooted
  refine ⟨fun c written own => ?_, fun c written own read => ?_⟩
  · by_cases extra : Departed o.id x o s c
    · exact ⟨fun read => (b.reads c read).elim (both extra) (mine extra).2, fun _ written' => (b.writes c written').elim (both extra) (mine extra).1⟩
    · have spoke : (aloud v o x writes s H).writes c := written.imp (⟨·, extra⟩) id
      have := one c spoke own
      by_cases extra' : Extra q s c
      · exact absurd (told_.writes c spoke) (theirs extra').1
      · exact ⟨fun read => this.1 ⟨read, extra'⟩, fun keyed written' => this.2 keyed ⟨written', extra'⟩⟩
  · by_cases extra : Departed o.id x o s c
    · exact (b.writes c written).elim (both extra) (mine extra).1
    · have spoke : (aloud v o x writes s H).reads c := by
        rcases read with (read | heard) | same
        · exact .inl (.inl ⟨read, extra⟩)
        · exact .inr heard
        · exact .inl (.inr same)
      by_cases extra' : Extra q s c
      · exact (theirs extra').2 (told_.reads c spoke)
      · exact two c ⟨written, extra'⟩ own spoke

/-- **A completion that writes and a kind that does not touch no cell the other writes**, from their effects lying apart and `Sep`. -/
theorem mixed_apart (closes : Closes ctx v x entry o s) (b : Tells names ctx.program w q e' G s) (sep : Sep s (closerOwn o) q) (unrelated : Unrelated v w) (called : CalledOnce s) (free : ∀ y, s.slots.compensation.holders.getD y ∅ = ∅)
    (unheld : s.slots.heldMap[o.id]? = none) (untokened : s.queuedTokens[v]? = none) (apart : Apart' (closerEffect o writes) e') :
    (∀ c, (closerCells v o x writes s).writes c → c ≠ .running → ¬ G.reads c ∧ (¬ c.Scan → ¬ G.writes c)) ∧ ∀ c, G.writes c → c ≠ .running → ¬ ((closerCells v o x writes s).reads c ∨ c = .token v) := by
  obtain ⟨one, two⟩ := mixing_apart closes b sep unrelated called free unheld untokened apart (unwoken_deaf closes b sep) hearkens_none
  exact ⟨fun c written => one c (.inl written), fun c written own read => two c written own (read.imp .inl id)⟩

/-! ## Each still waits after the other -/

/-- What is new after a completion is its tokens, where the Sub-Process stands. -/
theorem Left.adds (left : Left o s t) : Adds (closerOwn o) s t := by
  obtain ⟨r, less, scopes, records, items, slots, queue⟩ := left.less
  exact {
    compact := left.compact, quiet := left.quiet, running := left.running, bound := fun _ => left.bound
    runless := fun none_ => Std.ExtTreeMap.ext_getElem? fun key => by
      cases found : t.slots.compensation.runMap[key]? with
      | none => simp
      | some run => have := less.runs key run (slots ▸ found); rw [none_] at this; simp at this
    items := fun key item found => .inl ((items key item found).elim fun kind there => ⟨_, less.items _ _ there, rfl⟩)
    records := fun id r found => .inl ⟨r, less.records _ _ (records ▸ found)⟩
    scopes := fun y e found => .inl (less.scopes _ _ (scopes ▸ found))
    steady := fun y e found => .inl (less.scopes _ _ (scopes ▸ found))
    held := fun id e found => .inl ⟨e, less.held _ _ (slots ▸ found)⟩
    parked := fun id flow found => .inl ⟨flow, less.parked _ _ (slots ▸ found)⟩
    tokens := fun unit token found => (queue unit token found).elim (fun old => .inl (less.tokens _ _ old)) fun new => .inr (new ▸ Lies.here _)
    retained := fun issue r found => .inl ⟨r, less.retained _ _ (slots ▸ found), rfl⟩
    bodies := fun id run found => .inl (less.bodies id run (slots ▸ found)) }

theorem closer_adds (wired : Wired ctx) (model : Model ctx o header payload type_ writes flows) (closes : Closes ctx v x entry o s) (ran : tally ctx v x entry s = .ok t) : Adds (closerOwn o) s t := (closer_left wired model closes ran).adds

/-- **A kind still starts as it did after any unit** that adds what `Adds` says, lies apart from it and leaves what the kind reads. -/
theorem kind_lasts (wired : Wired ctx) (bound : VarsBound s) {p : Own} {k : Kind} (a : k.Known ctx w s) (sep : Sep s p k.own) (waits : ∀ item : OpenItem, s.openItems[item.id]? = some item → p.acts = some item.id.occurrence → item.attachedTo = none)
    (adds : Adds p s t) (formed' : WellFormed ctx.program t) (same : ∀ {c}, (k.wide ctx w s).reads c → c ≠ .running → c.Agree s t) : k.Known ctx w t ∧ k.Holds ctx w s t := by
  have rest := a.site.rest
  have formed := rest.formed
  have tells := a.tells wired
  have rest' : Rested ctx.program t := ⟨formed', adds.compact, adds.quiet, adds.running⟩
  have unlies : ∀ {y z}, k.own.region s y → Above z y → ¬ Lies (p) s z := fun inside above lies => (sep.clear' _ inside).1 (lies _ (region_stands formed inside).1 above)
  have site : ∀ {next : Signal}, k.next = .signal next → (k.foot ctx w s).reads (.signal w) → (k.foot ctx w s).reads (.transition w) → K5bSignalled.Site ctx w next t := fun {next} work one two => by
    have queued : s.queuedSignals[w]? = some next := by have := a.site.queued; rw [work] at this; exact this
    refine ⟨rest', ?_, ?_⟩
    · have := same (.inl one) nofun; simp only [Cell.Agree] at this; exact this.trans queued
    · have := same (.inl two) nofun; simp only [Cell.Agree] at this
      exact (Std.ExtTreeMap.contains_eq_isSome_getElem?.trans (this ▸ rfl)).trans (Std.ExtTreeMap.contains_eq_isSome_getElem?.symm.trans a.site.unrun)
  have untokened' : s.queuedTokens[w]? = none → t.queuedTokens[w]? = none := fun none_ => by have := same (.inr (.inl rfl)) nofun; simp only [Cell.Agree] at this; exact this.trans none_
  have home : k.own.home ∈ t.scopeMap := by
    have := same (.inr (.inr (.inl rfl))) nofun; simp only [Cell.Agree] at this
    exact Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (this ▸ Std.ExtTreeMap.mem_iff_isSome_getElem?.mp tells.calm.homes)
  have helds : ∀ (i : OccurrenceId), (∃ x, k.own.region s x ∧ Above i.scope x) → (∀ e, s.slots.heldMap[i]? = some e → (k.wide ctx w s).reads (.held i)) → t.slots.heldMap[i]? = s.slots.heldMap[i]? := fun i ⟨x, inside, above⟩ reads =>
    region_same (fun e found => (adds.held i e found).elim id fun new => absurd new.1 (unlies inside above)) fun e stood => by have := same (reads e stood) nofun; simpa only [Cell.Agree] using this
  have unheld : ∀ {i : OccurrenceId}, k.own.acts = some i → (∃ o, s.occurrenceMap[i]? = some o) → s.slots.heldMap[i]? = none → t.slots.heldMap[i]? = none := fun {i} acts ⟨r, record⟩ none_ => by
    cases found : t.slots.heldMap[i]? with
    | none => rfl
    | some e =>
      rcases adds.held i e found with ⟨_, no⟩ | ⟨_, new⟩
      · rw [none_] at no; cases no
      · exact new.elim (fun no => by rw [record] at no; cases no) fun no => absurd acts (sep.acts i no)
  have spared : Kind.Spared ctx w k (p) s t := ⟨formed, rest', adds, fun id one two => sep.acts id two one, same, waits, unlies, site, untokened', home, helds, unheld⟩
  cases k with
  | fire => exact Kind.fire_survives bound a spared
  | cancel => exact Kind.cancel_survives bound a spared
  | bare => exact Kind.bare_survives bound a spared
  | pass => exact Kind.pass_survives bound a spared
  | begin => exact Kind.begin_survives bound a spared
  | job => exact Kind.job_survives bound a spared
  | enter => exact Kind.enter_survives bound a spared
  | guard => exact Kind.guard_survives bound a spared
  | nest => exact Kind.nest_survives bound a spared
  | dial => exact Kind.dial_survives bound a spared

/-- **The kind still starts as it did** after any end of the completion that adds what `Adds` says and leaves what the kind reads. -/
theorem kind_outlasts (wired : Wired ctx) (whole : Whole ctx s) (c : Pends ctx v x entry o s) {k : Kind} (a : k.Known ctx w s) (sep : Sep s (closerOwn o) k.own) (adds : Adds (closerOwn o) s t) (formed' : WellFormed ctx.program t)
    (same : ∀ {c}, (k.wide ctx w s).reads c → c ≠ .running → c.Agree s t) : k.Known ctx w t ∧ k.Holds ctx w s t :=
  kind_lasts wired whole.bound a sep (fun item stands acts => absurd (Option.some.inj acts).symm (c.closes.waits _ item stands).1) adds formed' same

/-- **The kind still starts as it did after the completion.** -/
theorem kind_survives (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (whole : Whole ctx s) (model : Model ctx o header payload type_ writes flows) (c : Pends ctx v x entry o s) (untokened : s.queuedTokens[v]? = none) {k : Kind} (a : k.Known ctx w s)
    (sep : Sep s (closerOwn o) k.own) (unrelated : Unrelated v w) (apart : Apart' (closerEffect o writes) (k.effect ctx s)) (ran : tally ctx v x entry s = .ok t) : k.Known ctx w t ∧ k.Holds ctx w s t := by
  have adds := closer_adds wired model c.closes ran
  have cells := (mixed_apart c.closes (a.tells wired) sep unrelated whole.called (free_of asked whole) c.unheld untokened apart).1
  obtain ⟨_, _, kept⟩ := (closer_held wired model c.closes).located s ⟨c.closes, rfl⟩ (fun c _ => .refl c s) t () (lift_ok.mpr ran)
  exact kind_outlasts wired whole c a sep adds (closer_whole wired asked whole c untokened (adds.bound whole.bound) ran).mixed.placed.1 fun reads own => ((kept _).2 fun written => (cells _ written own).1 reads).1

/-- **The completion still starts as it did after any unit** that adds what `Adds` says, lies apart from it and leaves what the completion reads. -/
theorem closer_lasts (asked : K5bDue.Asked ctx.program) (whole : Whole ctx s) (c : Pends ctx v x entry o s) (untokened : s.queuedTokens[v]? = none) {q : Own}
    (sep : Sep s (closerOwn o) q) (adds : Adds q s t) (rest : Rested ctx.program t) (kept : ∀ {c}, ((closerCells v o x writes s).reads c ∨ c = .token v) → c ≠ .running → c.Agree s t) : Pends ctx v x entry o t ∧ t.queuedTokens[v]? = none := by
  have closes := c.closes
  have formed := closes.rest.formed
  have formed' := rest.formed
  have same : ∀ {c}, (closerCells v o x writes s).reads c → c ≠ .running → c.Agree s t := fun reads own => kept (.inl reads) own
  have inside := closes.regioned
  have lies : ∀ {z}, atOrBelow x z = true → ¬ Lies q s z := fun above lies => (sep.clear x inside).1 (lies x (region_stands formed inside).1 (atOrBelow_suffix.mp above))
  have mine : ¬ Mine' q s o.id := fun new => new.elim (fun no => by rw [closes.idles.record] at no; cases no) (sep.acts o.id rfl)
  obtain ⟨e, found, owns, uncalled⟩ := closes.bare.entry
  have scopeT : t.scopeMap[x]? = s.scopeMap[x]? := same (.inl (.inner .scope)) nofun
  have recordT : t.occurrenceMap[o.id]? = s.occurrenceMap[o.id]? := same (.inl .record) nofun
  have ownersT : t.owners[o.id]? = s.owners[o.id]? := same (.inl .owners) nofun
  have markT : t.interrupted[x]? = s.interrupted[x]? := same (.inl (.inner .interrupted)) nofun
  have ranT : t.transitions[v]? = s.transitions[v]? := same (.inl (.brim (.rim .transition))) nofun
  have tokenT : t.queuedTokens[v]? = s.queuedTokens[v]? := kept (.inr rfl) nofun
  have bare := closes.bare
  have runless := adds.runless (Std.ExtTreeMap.ext_getElem? fun key => (Kernel.Proofs.Concurrency.Absence.no_run (whole.mixed.absent.2 asked.plain) key).trans Std.ExtTreeMap.getElem?_empty.symm)
  have deep : ∀ {z : ScopeOccurrenceId}, below x.segments z.segments = true → atOrBelow x z = true := fun inside => atOrBelow_below inside
  have bareT : Bare x (some o.id) t := {
    entry := ⟨e, scopeT.trans found, owns, uncalled⟩
    nested := fun z e h inside => (adds.scopes z e h).elim (fun old => bare.nested z e old inside) fun new => lies (deep inside) new.1
    records := fun z e h inside => (adds.records z e h).elim (fun ⟨r, old⟩ => bare.records z r old inside) fun new => lies inside new
    items := fun z e h inside => (adds.items z e h).elim (fun ⟨r, old, _⟩ => bare.items z r old inside) fun new => lies inside new.1
    tokens := fun unit token h inside => (adds.tokens unit token h).elim (fun old => bare.tokens unit token old inside) fun new => lies inside new
    parked := fun z e h inside => (adds.parked z e h).elim (fun ⟨r, old⟩ => bare.parked z r old inside) fun new => lies inside new
    held := fun z e h inside => (adds.held z e h).elim (fun ⟨r, old⟩ => bare.held z r old inside) fun new => lies inside new.1
    bodies := fun z e h inside => (adds.bodies z e h).elim (fun ⟨r, old, seat⟩ => bare.bodies z r old (seat ▸ inside)) fun new => lies inside new.1
    retained := fun z e h => (adds.retained z e h).elim (fun ⟨r, old, seat⟩ => seat ▸ bare.retained z r old) fun new => ⟨fun at_ => lies (atOrBelow_suffix.mpr (at_ ▸ List.suffix_refl _)) new, fun inside => lies (deep inside) new⟩
    runs := fun key r h => by rw [runless] at h; simp at h
    holders := fun context key member => by obtain ⟨run, old, _⟩ := (formed'.holders context key).mp member; rw [runless] at old; simp at old }
  have idles := closes.idles
  refine ⟨⟨⟨rest, ⟨⟨t, rest, rfl, rfl, rfl⟩, ?_, idles.unseeded, idles.unoffered, idles.named, idles.owner, idles.element, recordT.trans idles.record, fun item inside => ?_, ?_, ?_, ?_, ?_⟩, bareT, adds.bound closes.bound⟩, scopeT.trans c.found, c.unit, ?_⟩, tokenT.trans untokened⟩
  · have := idles.unrun
    rw [Std.ExtTreeMap.contains_eq_isSome_getElem?] at this ⊢
    rw [ranT]; exact this
  · obtain ⟨key, there⟩ := mem_itemList.mp inside
    have keyed := formed'.distinct.items _ _ there
    rcases adds.items key item there with ⟨before, old, hangs⟩ | ⟨_, own, hangs⟩
    · have := closes.waits key before old
      exact ⟨fun same_ => this.1 (keyed ▸ same_), fun same_ => this.2 (hangs.trans same_)⟩
    · exact ⟨fun same_ => mine ((show key.occurrence = o.id from keyed ▸ same_) ▸ own), fun same_ => mine (hangs o.id same_)⟩
  · have owned := idles.owned
    rw [K5bWipes.owned_ids formed] at owned
    refine (K5bWipes.owned_ids formed' o.id).trans (.trans ?_ owned)
    rw [Std.ExtTreeMap.getD_eq_getD_getElem?, Std.ExtTreeMap.getD_eq_getD_getElem?, ownersT]
  · have := idles.uninterrupted
    rw [Std.ExtTreeMap.contains_eq_isSome_getElem?] at this ⊢
    rw [markT]; exact this
  · rw [Laws.State.retainedWithin_eq (K5bTallied.Indexed.of formed').records]
    refine List.filter_eq_nil_iff.mpr fun r inside hit => ?_
    rw [Laws.State.Keyed.values_eq, Laws.State.Keyed.values] at inside
    obtain ⟨⟨issue, _⟩, listed, rfl⟩ := List.mem_map.mp inside
    exact (bareT.retained issue _ (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp listed)).1 (by simpa using hit)
  · cases there : t.slots.multiInstanceMap[o.id]? with
    | none => rfl
    | some run =>
      rcases adds.bodies _ _ there with ⟨_, old, _⟩ | ⟨_, new⟩
      · rw [idles.unlooped] at old; cases old
      · exact (mine new).elim
  · cases there : t.slots.heldMap[o.id]? with
    | none => rfl
    | some run =>
      rcases adds.held _ _ there with ⟨_, old⟩ | ⟨_, new⟩
      · rw [c.unheld] at old; cases old
      · exact (mine new).elim

/-- **The completion still starts as it did after the kind**, which writes nothing it reads. -/
theorem closer_outstays (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (whole : Whole ctx s) (c : Pends ctx v x entry o s) (untokened : s.queuedTokens[v]? = none) {k : Kind} (a : k.Known ctx w s)
    (sep : Sep s (closerOwn o) k.own) (cells : ∀ c, (k.foot ctx w s).writes c → c ≠ .running → ¬ ((closerCells v o x writes s).reads c ∨ c = .token v)) (ran : k.next.run ctx w s = .ok t) : Pends ctx v x entry o t ∧ t.queuedTokens[v]? = none :=
  closer_lasts (writes := writes) asked whole c untokened sep (a.adds wired ran) (a.rested wired asked whole ran) fun reads own => a.still wired ran fun written => cells _ written own reads

/-- **The completion still starts as it did after the kind.** -/
theorem closer_survives (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (whole : Whole ctx s) (c : Pends ctx v x entry o s) (untokened : s.queuedTokens[v]? = none) {k : Kind} (a : k.Known ctx w s)
    (sep : Sep s (closerOwn o) k.own) (unrelated : Unrelated v w) (apart : Apart' (closerEffect o writes) (k.effect ctx s)) (ran : k.next.run ctx w s = .ok t) : Pends ctx v x entry o t ∧ t.queuedTokens[v]? = none := by
  exact closer_outstays (writes := writes) wired asked whole c untokened a sep (mixed_apart c.closes (a.tells wired) sep unrelated whole.called (free_of asked whole) c.unheld untokened apart).2 ran

/-! ## The exchange, in both orders -/

/-- **The completion, then the kind.** -/
theorem closer_kind_meet (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (whole : Whole ctx s) (model : Model ctx o header payload type_ writes flows) (c : Pends ctx v x entry o s) (untokened : s.queuedTokens[v]? = none) {k : Kind} (a : k.Known ctx w s)
    (sep : Sep s (closerOwn o) k.own) (unrelated : Unrelated v w) (apart : Apart' (closerEffect o writes) (k.effect ctx s)) {y : State} (ran : tally ctx v x entry s = .ok t) (ran' : k.next.run ctx w t = .ok y) :
    ∃ u, k.next.run ctx w s = .ok u ∧ tally ctx v x entry u = .ok y := by
  have cells := mixed_apart c.closes (a.tells wired) sep unrelated whole.called (free_of asked whole) c.unheld untokened apart
  have left := fun {r r' : State} (whole : Whole ctx r) (c : Pends ctx v x entry o r) (bare : r.queuedTokens[v]? = none) (ran : tally ctx v x entry r = .ok r') =>
    have l := closer_left wired model c.closes ran
    have whole' := closer_whole wired asked whole c bare l.bound ran
    (⟨whole', whole'.mixed.placed.1, l.compact, l.quiet, l.running⟩ : Whole ctx r' ∧ Rested ctx.program r')
  have atT := kind_survives wired asked whole model c untokened a sep unrelated apart ran
  have atU := fun {u} (made : k.next.run ctx w s = .ok u) => closer_survives (writes := writes) wired asked whole c untokened a sep unrelated apart made
  obtain ⟨u, one, two⟩ := units_meet (a := ()) (b := ()) (lift_ok.mpr ran) (lift_ok.mpr ran') (closer_held wired model c.closes) (a.runs wired) ⟨c.closes, rfl⟩ a.holds atT.2 (fun u _ made => have at_ := (atU (lift_ok.mp made)).1; ⟨at_.closes, at_.found.trans c.found.symm⟩)
    c.closes.rest (left whole c untokened ran).2 (fun u _ made => a.rested wired asked whole (lift_ok.mp made)) (fun z _ made => atT.1.rested wired asked (left whole c untokened ran).1 (lift_ok.mp made))
    (fun u _ z _ made then_ => (left (whole.next wired asked a (lift_ok.mp made)) (atU (lift_ok.mp made)).1 (atU (lift_ok.mp made)).2 (lift_ok.mp then_)).2)
    (fun c written own => ⟨fun read => (cells.1 c written own).1 (.inl read), (cells.1 c written own).2⟩) fun c written own read => cells.2 c written own (.inl read)
  exact ⟨u, (lift_ok (a := ())).mp one, (lift_ok (a := ())).mp two⟩

/-- **The kind, then the completion.** -/
theorem kind_closer_meet (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (whole : Whole ctx s) (model : Model ctx o header payload type_ writes flows) (c : Pends ctx v x entry o s) (untokened : s.queuedTokens[v]? = none) {k : Kind} (a : k.Known ctx w s)
    (sep : Sep s (closerOwn o) k.own) (unrelated : Unrelated v w) (apart : Apart' (closerEffect o writes) (k.effect ctx s)) {y : State} (ran : k.next.run ctx w s = .ok t) (ran' : tally ctx v x entry t = .ok y) :
    ∃ u, tally ctx v x entry s = .ok u ∧ k.next.run ctx w u = .ok y := by
  have cells := mixed_apart c.closes (a.tells wired) sep unrelated whole.called (free_of asked whole) c.unheld untokened apart
  have left := fun {r r' : State} (whole : Whole ctx r) (c : Pends ctx v x entry o r) (bare : r.queuedTokens[v]? = none) (ran : tally ctx v x entry r = .ok r') =>
    have l := closer_left wired model c.closes ran
    have whole' := closer_whole wired asked whole c bare l.bound ran
    (⟨whole', whole'.mixed.placed.1, l.compact, l.quiet, l.running⟩ : Whole ctx r' ∧ Rested ctx.program r')
  have atT := closer_survives (writes := writes) wired asked whole c untokened a sep unrelated apart ran
  have atU := fun {u} (made : tally ctx v x entry s = .ok u) => kind_survives wired asked whole model c untokened a sep unrelated apart made
  obtain ⟨u, one, two⟩ := units_meet (a := ()) (b := ()) (lift_ok.mpr ran) (lift_ok.mpr ran') (a.runs wired) (closer_held wired model c.closes) a.holds ⟨c.closes, rfl⟩ ⟨atT.1.closes, atT.1.found.trans c.found.symm⟩ (fun u _ made => (atU (lift_ok.mp made)).2)
    c.closes.rest (a.rested wired asked whole ran) (fun u _ made => (left whole c untokened (lift_ok.mp made)).2) (fun z _ made => (left (whole.next wired asked a ran) atT.1 atT.2 (lift_ok.mp made)).2)
    (fun u _ z _ made then_ => (atU (lift_ok.mp made)).1.rested wired asked (left whole c untokened (lift_ok.mp made)).1 (lift_ok.mp then_))
    (fun c written own => ⟨fun read => cells.2 c written own (.inl read), fun keyed written' => (cells.1 c written' own).2 keyed written⟩) fun c written own read => (cells.1 c written own).1 (.inl read)
  exact ⟨u, (lift_ok (a := ())).mp one, (lift_ok (a := ())).mp two⟩

#print axioms closer_kind_meet
#print axioms kind_closer_meet

end K5bClosers
