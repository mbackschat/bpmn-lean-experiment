module

public import Kernel.Proofs.Concurrency.EqualNames
public import Kernel.Proofs.Concurrency.EqualPair
public import Kernel.Proofs.Concurrency.EqualClimb
public import Kernel.Laws.Step.Release
public import Kernel.Laws.Step.Finish
import all Kernel.State
import all Kernel.State.Tree
import all Kernel.Step
import all Kernel.Step.Commit
import all Kernel.Step.Finish
import all Kernel.Step.Release
import all Kernel.Step.Stale

/-! # Spike: the end of a unit that wrote is local, the releases it queues included

`conclude` after a write reads the held occurrences the write may release by predicate (`Cell.heldWhere`), and queues their
releases under the unit's own keys. That an open Conditional is offered the write is left out by a premise (`Unoffered`). -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal

open Kernel Kernel.Step Kernel.Laws.State Kernel.Laws.Step

/-! ## Local from one state -/

/-- A cell that is a view of keyed ones: what a scan finds. Two steps may both write one, each its own entry, since the
keyed cells settle it (`Cell.Agree.keyed`); only a step that reads one is at odds with a step that writes it. -/
def Cell.Scan : Cell → Prop
  | .itemsWhere _ => True
  | .heldWhere _ => True
  | _ => False

/-- States that agree on the keyed cells agree on every scan. -/
theorem Cell.Agree.keyed {s t : State} (agree : ∀ c : Cell, ¬ c.Scan → c.Agree s t) (c : Cell) : c.Agree s t := by
  by_cases scan : c.Scan
  · cases c <;> try exact absurd scan id
    · have same : t.openItems = s.openItems := Std.ExtTreeMap.ext_getElem? fun k => agree (.item k) id
      simp only [Cell.Agree, same]
    · have same : t.slots.heldMap = s.slots.heldMap := Std.ExtTreeMap.ext_getElem? fun k => agree (.held k) id
      simp only [Cell.Agree, same]
  · exact agree c scan

/-- `Local` from the one state `s` where the step ran: all the frame law takes. A scan it writes agrees after it where it
agreed before. -/
def LocalAt {α : Type} (Holds : State → Prop) (step : State → Except Failure (State × α)) (F : Footprint) (s : State) : Prop :=
  ∀ s', Holds s' → (∀ c, F.reads c → c.Agree s s') → ∀ t a, step s = .ok (t, a) → ∃ t', step s' = .ok (t', a) ∧
    ∀ c, (F.writes c → (c.Scan → c.Agree s s') → c.Agree t t') ∧ (¬ F.writes c → c.Agree s t ∧ c.Agree s' t')

theorem Local.at {α : Type} {Holds : State → Prop} {f : State → Except Failure (State × α)} {F : State → Footprint}
    (localF : Local Holds f F) {s : State} (holds : Holds s) : LocalAt Holds f (F s) s :=
  fun s' atS' agree t a ran =>
    let ⟨t', ran', cells⟩ := (localF s s' holds atS' agree).2 t a ran
    ⟨t', ran', fun c => ⟨fun written _ => (cells c).1 written, (cells c).2⟩⟩

/-- **The frame law to equality, from one state**: each unit is local where what it needs holds, at the start and after the
other ran; the four states the two orders pass are at rest. -/
theorem units_commute_beside {α β : Type} {program : Program} {HoldsF HoldsG : State → Prop}
    {f : State → Except Failure (State × α)} {g : State → Except Failure (State × β)} {F G : Footprint} {s : State}
    (localF : LocalAt HoldsF f F s) (localG : LocalAt HoldsG g G s)
    {t u : State} {a : α} {b : β} (holdsF : HoldsF s) (holdsG : HoldsG s) (atT : HoldsG t) (atU : HoldsF u)
    (rest : Rested program s) (restT : Rested program t) (restU : Rested program u)
    (endsG : ∀ x b, g t = .ok (x, b) → Rested program x) (endsF : ∀ x a, f u = .ok (x, a) → Rested program x) (ranF : f s = .ok (t, a)) (ranG : g s = .ok (u, b))
    (apart : ∀ c, F.writes c → c ≠ .running → ¬ G.reads c ∧ (¬ c.Scan → ¬ G.writes c)) (apart' : ∀ c, G.writes c → c ≠ .running → ¬ F.reads c) :
    ∃ x, g t = .ok (x, b) ∧ f u = .ok (x, a) := by
  have still : ∀ {s t : State}, Rested program s → Rested program t → Cell.running.Agree s t :=
    fun a b => b.running.trans a.running.symm
  obtain ⟨_, _, keptF⟩ := localF s holdsF (fun c _ => .refl c s) t a ranF
  obtain ⟨_, _, keptG⟩ := localG s holdsG (fun c _ => .refl c s) u b ranG
  obtain ⟨x, runs, atX⟩ := localG t atT (fun c reads => by
    by_cases own : c = .running
    · subst own; exact still rest restT
    · exact ((keptF c).2 fun writes => (apart c writes own).1 reads).1) u b ranG
  obtain ⟨y, runs', atY⟩ := localF u atU (fun c reads => by
    by_cases own : c = .running
    · subst own; exact still rest restU
    · exact ((keptG c).2 fun writes => apart' c writes own reads).1) t a ranF
  have restX := endsG x b runs
  have restY := endsF y a runs'
  have agree : ∀ c : Cell, c.Agree x y := Cell.Agree.keyed fun c keyed => by
    by_cases own : c = .running
    · subst own; exact still restX restY
    by_cases byF : F.writes c
    · have notG := (apart c byF own).2 keyed
      exact ((atX c).2 notG).2.symm.trans ((atY c).1 byF fun scan => absurd scan keyed)
    · by_cases byG : G.writes c
      · exact ((atX c).1 byG fun scan => absurd scan keyed).symm.trans ((atY c).2 byF).2
      · exact ((atX c).2 byG).2.symm.trans (((atY c).2 byF).1.symm.trans (((atX c).2 byG).1.trans ((atY c).2 byF).2))
  have same : y = x := Cell.ext agree
    (gathered_of restX.formed restY.formed restX.compact restY.compact agree restX.quiet restY.quiet)
  exact ⟨x, runs, same ▸ runs'⟩

/-- `units_commute_beside` with one property for both units, at the four states the two orders pass. -/
theorem units_commute_at {α β : Type} {program : Program} {Holds : State → Prop} (rests : ∀ s, Holds s → Rested program s)
    {f : State → Except Failure (State × α)} {g : State → Except Failure (State × β)} {F G : Footprint} {s : State}
    (localF : LocalAt Holds f F s) (localG : LocalAt Holds g G s)
    {t u : State} {a : α} {b : β} (holds : Holds s) (atT : Holds t) (atU : Holds u)
    (endsG : ∀ x b, g t = .ok (x, b) → Holds x) (endsF : ∀ x a, f u = .ok (x, a) → Holds x) (ranF : f s = .ok (t, a)) (ranG : g s = .ok (u, b))
    (apart : ∀ c, F.writes c → c ≠ .running → ¬ G.reads c ∧ (¬ c.Scan → ¬ G.writes c)) (apart' : ∀ c, G.writes c → c ≠ .running → ¬ F.reads c) :
    ∃ x, g t = .ok (x, b) ∧ f u = .ok (x, a) :=
  units_commute_beside localF localG holds holds atT atU (rests _ holds) (rests _ atT) (rests _ atU) (fun x b ran => rests _ (endsG x b ran))
    (fun x a ran => rests _ (endsF x a ran)) ranF ranG apart apart'

/-! ## The releases a write queues -/

/-- Whether a held entry is one the writes may release, as far as its own key and element say. -/
def releasableAt (ctx : Ctx) (writes : List WriteEvent) (id : OccurrenceId) : Bool :=
  writes.any fun write => State.atOrBelow write.scope id.scope && triggers ctx.program id.element write.name

/-- `releasableAt` as a predicate on held entries, which it reads only by key. -/
def releasable (ctx : Ctx) (writes : List WriteEvent) (id : OccurrenceId) (_ : HeldEntry) : Bool := releasableAt ctx writes id

/-- What finding them reads: the held entries they may be, those entries' records and the scope occurrences above the one
each waits in (`inSubtree_seen`). -/
inductive ReleaseReads (ctx : Ctx) (writes : List WriteEvent) (s : State) : Cell → Prop where
  | held : ReleaseReads ctx writes s (.heldWhere (releasable ctx writes))
  | record {id entry} : s.slots.heldMap[id]? = some entry → releasableAt ctx writes id = true → ReleaseReads ctx writes s (.record id)
  | scope {id entry x} : s.slots.heldMap[id]? = some entry → releasableAt ctx writes id = true → Above entry.scope x →
      ReleaseReads ctx writes s (.scope x)

theorem heldList_filter_entry (m : HeldMap) (p : OccurrenceId → Bool) :
    heldList (m.filter fun id _ => p id) = (heldList m).filter fun h => p h.occurrence := by
  simp only [heldList_toList, Std.ExtTreeMap.toList_filter, List.filter_map]; rfl

theorem held_entry {m : HeldMap} {h : Held} (listed : h ∈ heldList m) : ∃ entry, m[h.occurrence]? = some entry ∧ entry.scope = h.scope := by
  obtain ⟨entry, found, same⟩ := Option.map_eq_some_iff.mp (mem_heldList.mp listed)
  exact ⟨entry, found, same⟩

theorem flatMap_same {α β : Type} {f g : α → List β} : ∀ (xs : List α), (∀ x ∈ xs, f x = g x) → xs.flatMap f = xs.flatMap g
  | [], _ => rfl
  | x :: rest, same => by
    rw [List.flatMap_cons, List.flatMap_cons, same x (.head _), flatMap_same rest fun y inside => same y (.tail _ inside)]

theorem filterMap_same {α β : Type} {f g : α → Option β} : ∀ (xs : List α), (∀ x ∈ xs, f x = g x) → xs.filterMap f = xs.filterMap g
  | [], _ => rfl
  | x :: rest, same => by
    rw [List.filterMap_cons, List.filterMap_cons, same x (.head _), filterMap_same rest fun y inside => same y (.tail _ inside)]

theorem releases_names {ctx : Ctx} {writes : List WriteEvent} {s s' : State}
    (agree : ∀ c, ReleaseReads ctx writes s c → c.Agree s s') : releases ctx writes s' = releases ctx writes s := by
  have held : heldList (s'.slots.heldMap.filter (releasable ctx writes)) = heldList (s.slots.heldMap.filter (releasable ctx writes)) :=
    congrArg heldList (agree _ .held)
  rw [show releasable ctx writes = fun id _ => releasableAt ctx writes id from rfl, heldList_filter_entry, heldList_filter_entry] at held
  have subtree : ∀ h ∈ (heldList s.slots.heldMap).filter (fun h => releasableAt ctx writes h.occurrence), ∀ owner,
      s'.inSubtree owner h.scope = s.inSubtree owner h.scope := by
    intro h inside owner
    obtain ⟨listed, may⟩ := List.mem_filter.mp inside
    obtain ⟨entry, found, same⟩ := held_entry listed
    exact inSubtree_seen (fun y above => agree _ (.scope found may (same ▸ above))) owner
  have each : ∀ write ∈ writes, ∀ t : State, ((t.heldWithin write.scope).filter fun held =>
      t.inSubtree write.scope held.scope && triggers ctx.program held.occurrence.element write.name) =
      ((heldList t.slots.heldMap).filter fun h => releasableAt ctx writes h.occurrence).filter fun h =>
        State.atOrBelow write.scope h.occurrence.scope && (t.inSubtree write.scope h.scope && triggers ctx.program h.occurrence.element write.name) := by
    intro write inside t
    rw [heldWithin_eq, List.filter_filter, List.filter_filter]
    refine List.filter_congr fun h _ => ?_
    cases below : State.atOrBelow write.scope h.occurrence.scope <;> cases hit : triggers ctx.program h.occurrence.element write.name <;>
      simp only [Bool.and_false, Bool.false_and, Bool.and_true, Bool.true_and]
    have : releasableAt ctx writes h.occurrence = true := List.any_eq_true.mpr ⟨write, inside, by simp [below, hit]⟩
    simp [this]
  have found : (writes.flatMap fun write => ((s'.heldWithin write.scope).filter fun held =>
      s'.inSubtree write.scope held.scope && triggers ctx.program held.occurrence.element write.name).map (·.occurrence)) =
      writes.flatMap fun write => ((s.heldWithin write.scope).filter fun held =>
      s.inSubtree write.scope held.scope && triggers ctx.program held.occurrence.element write.name).map (·.occurrence) := by
    refine flatMap_same _ fun write inside => ?_
    rw [each write inside, each write inside, held]
    exact congrArg _ (List.filter_congr fun h member => by rw [subtree h member])
  have records : ∀ id ∈ (writes.flatMap fun write => ((s.heldWithin write.scope).filter fun held =>
      s.inSubtree write.scope held.scope && triggers ctx.program held.occurrence.element write.name).map (·.occurrence)),
      s'.occurrence? id = s.occurrence? id := by
    intro id inside
    obtain ⟨write, member, mapped⟩ := List.mem_flatMap.mp inside
    obtain ⟨h, kept, rfl⟩ := List.mem_map.mp mapped
    rw [each write member] at kept
    obtain ⟨kept, _⟩ := List.mem_filter.mp kept
    obtain ⟨listed, may⟩ := List.mem_filter.mp kept
    have := agree _ (.record (held_entry listed).choose_spec.1 may)
    simp only [Cell.Agree] at this
    simp only [State.occurrence?, this]
  simp only [releases, found]
  rw [filterMap_same (f := s'.occurrence?) (g := s.occurrence?) _ fun id inside => records id (List.mem_eraseDups.mp inside)]

/-! ## The end of a writing unit -/

/-- No open Conditional is offered a write: the part of `conclude` whose reads no account records. -/
def Unoffered (hooks : Hooks) (ctx : Ctx) : Prop := ∀ writes t, hooks.written ctx writes t = .ok t

/-- A state a writing body leaves: no signal or intent batched and nothing cancelled; tokens it may have emitted. -/
structure Written (s : State) : Prop where
  signals : s.batchSignals = []
  intents : s.batchIntents = []
  cancelled : s.draft.cancelled = []

/-- What `conclude` makes of it: the transition, the releases under the unit's own keys, and the parts at rest. -/
def writeEnded (ctx : Ctx) (unit : UnitKey) (cause : Cause) (element : Option ElementId) (owner : ScopeOccurrenceId) (s : State) : State :=
  { (({ journalDraft unit cause element owner s with batchSignals := (releases ctx s.writes s).map (.release ·.id) } : State).queueBatch unit)
    with issuing := .ofRoot .seed, issueNext := 0 }

theorem groupKey_release {hooks : Hooks} (ctx : Ctx) (s : State) (id : OccurrenceId) :
    groupKey? ctx s (signalWork hooks ctx (.release id)) = .ok none := by
  have : finishOf? ctx s (signalWork hooks ctx (.release id)) = none := by
    unfold finishOf? signalWork; cases ctx.program.options.branchSchedule <;> rfl
  have quiet : readyKey? s (signalWork hooks ctx (.release id)) = .ok none := by unfold readyKey? signalWork; rfl
  simp only [groupKey?, finishKey?, this, quiet, bind, Except.bind]

/-- A batch of releases changes no variable, so it never queues a change ahead of an end (`writeAheadOfEnd`). -/
theorem writeAheadOfEnd_releases {hooks : Hooks} (ctx : Ctx) (t : State) (found : List Occurrence) :
    writeAheadOfEnd t ((found.map fun o => Signal.release o.id).map (signalWork hooks ctx)) = false := by
  induction found with
  | nil => rfl
  | cons first rest ih => simp only [List.map_cons, writeAheadOfEnd, ih, Bool.or_false]; rfl

theorem conclude_written {hooks : Hooks} {ctx : Ctx} (unoffered : Unoffered hooks ctx) (unended : ∀ s, processEnd hooks ctx s = .ok s) {unit : UnitKey} {cause : Cause} {element : Option ElementId}
    {owner : ScopeOccurrenceId} {s : State} (written : Written s) :
    conclude hooks ctx unit cause element owner s = .ok (writeEnded ctx unit cause element owner s) := by
  obtain ⟨signals, intents, cancelled⟩ := written
  have same : releases ctx s.writes (journalDraft unit cause element owner s) = releases ctx s.writes s :=
    releases_names fun c reads => by cases reads <;> simp [Cell.Agree, journalDraft_eq]
  have grouped : ∀ (t : State) (found : List Occurrence), (found.map fun o => Signal.release o.id).mapM (fun signal =>
      groupKey? ctx t (signalWork hooks ctx signal)) = .ok (found.map fun _ => none) := by
    intro t found
    induction found with
    | nil => rfl
    | cons first rest ih => simp only [List.map_cons, List.mapM_cons, groupKey_release, ih, bind, Except.bind, pure, Except.pure]
  have fresh : ∀ (t : State) (found : List Occurrence), groupsFresh t (found.map fun _ => none) = true := by
    intro t found
    induction found with
    | nil => exact groupsFresh_nil t
    | cons first rest ih => rw [List.map_cons, groupsFresh_none]; exact ih
  have none_ : ∀ found : List Occurrence, (fun index : Nat => ((found.map fun _ => (none : Option UnitKey))[index]?).join) = fun _ => none := by
    intro found; funext index; rw [List.getElem?_map]; cases found[index]? <;> rfl
  have batch : (journalDraft unit cause element owner s).batchSignals = [] := by simp [journalDraft_eq, signals]
  unfold conclude
  simp only [cancelled, List.foldlM_nil, pure, Except.pure, bind, Except.bind, unended, unoffered _ _, queueReleases_eq, same, batch,
    List.nil_append, grouped, fresh, Bool.not_true, Bool.false_eq_true, ite_false, writeAheadOfEnd_releases, none_, writeEnded]

/-- The end of a writing unit writes its transition, the releases and the tokens under its own keys, its idle reports and
the running parts. -/
inductive EndWrites (unit : UnitKey) (s : State) : Cell → Prop where
  | running : EndWrites unit s .running
  | transition : EndWrites unit s (.transition unit)
  | release (index) : EndWrites unit s (.signal (batchKey unit (fun _ => none) index))
  | token (index) : EndWrites unit s (.token (unit.tokenUnit index))
  | idled : EndWrites unit s (.idled s.issuing)

inductive EndReads (ctx : Ctx) (unit : UnitKey) (s : State) : Cell → Prop where
  | own {c} : EndWrites unit s c → EndReads ctx unit s c
  | releases {c} : ReleaseReads ctx s.writes s c → EndReads ctx unit s c

theorem writeEnded_local {ctx : Ctx} {unit : UnitKey} {cause : Cause} {element : Option ElementId} {owner : ScopeOccurrenceId} :
    Local Written (fun s => .ok (writeEnded ctx unit cause element owner s, ())) fun s => ⟨EndReads ctx unit s, EndWrites unit s⟩ := by
  refine Local.write fun s s' written written' agree => ?_
  obtain ⟨signals, intents, _⟩ := written
  obtain ⟨signals', intents', _⟩ := written'
  have run := agree _ (.own .running)
  simp only [Cell.Agree, runningOf, Prod.mk.injEq] at run
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := run
  have report := agree _ (.own .idled)
  simp only [Cell.Agree] at report
  have tokens : ∀ index, s'.queuedTokens[unit.tokenUnit index]? = s.queuedTokens[unit.tokenUnit index]? :=
    fun index => agree _ (.own (.token index))
  have found : releases ctx s'.writes s' = releases ctx s.writes s := by
    rw [r6]; exact releases_names fun c reads => agree c (.releases reads)
  refine ⟨rfl, fun c => ?_⟩
  simp only [writeEnded, found, queueBatch_grouped_eq, journalDraft_eq, r1, r3, tokens, intents, intents', List.isEmpty_nil, ite_true]
  cases c
  case running => exact ⟨fun _ => rfl, fun h => absurd .running h⟩
  case transition key =>
    by_cases same : unit = key
    · subst same; exact ⟨fun _ => by simp [Cell.Agree, r7], fun h => absurd .transition h⟩
    · exact ⟨fun h => (by cases h; exact absurd rfl same), fun _ => by simp [Cell.Agree, Std.ExtTreeMap.getElem?_insert, same]⟩
  case signal key =>
    refine ⟨fun h => (inserted_getElem? _ _ _).1 (agree _ (.own h)), fun unwritten => ?_⟩
    have apart : ∀ x ∈ ((releases ctx s.writes s).map fun o => Signal.release o.id).zipIdx, batchKey unit (fun _ => none) x.2 ≠ key :=
      fun x _ same => unwritten (same ▸ .release x.2)
    exact ⟨(inserted_getElem? (m' := s.queuedSignals) _ _ _).2 apart, (inserted_getElem? (m' := s.queuedSignals) _ _ _).2 apart⟩
  case token key =>
    refine ⟨fun h => (inserted_getElem? _ _ _).1 (agree _ (.own h)), fun unwritten => ?_⟩
    have apart : ∀ x ∈ s.batchTokens.zipIdx, unit.tokenUnit x.2 ≠ key := fun x _ same => unwritten (same ▸ .token x.2)
    exact ⟨(inserted_getElem? (m' := s.queuedTokens) _ _ _).2 apart, (inserted_getElem? (m' := s.queuedTokens) _ _ _).2 apart⟩
  case idled key =>
    by_cases same : s.issuing = key
    · subst same; exact ⟨fun _ => idleReport_congr _ report, fun h => absurd .idled h⟩
    · exact ⟨fun h => (by cases h; exact absurd rfl same), fun _ => ⟨idleReport_other _ _ same, idleReport_other _ _ same⟩⟩
  all_goals exact ⟨fun h => (nomatch h), fun _ => ⟨rfl, rfl⟩⟩

end Kernel.Proofs.Concurrency.Equal
