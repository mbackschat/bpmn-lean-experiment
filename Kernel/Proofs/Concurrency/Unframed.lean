module

public import Kernel.Proofs.Concurrency.Absence
public import Kernel.Laws.IL.Nested

/-! # Proofs: no work lies in a frame

An Activity or Event with inputs enters a frame (`ScopeOccurrence.frame`), which holds the variables its occurrence maps
in and nothing else: every occurrence, queued begin, token, reservation and raise, every Multi-Instance run and every
scope occurrence lies in a scope occurrence that is no frame (`Unframed`). A Call's occurrence owns its frame beside its
called root, so K5b's walk reads this wherever it needs that an owner owns no other (`Sole`). Stated for the programs that
begin no compensation (`Absence.Plain`): a stored record's scope occurrence is named to `Laws.Compensation.RecordFrom` only
up to a link, which a frame has too. -/

@[expose] public section
namespace Kernel.Proofs.Concurrency.Unframed
open Kernel Kernel.Proofs.Frame
open Kernel.Laws.State (WellFormed scopeIds allSignals allQueuedTokens ScopeIssued ScopeGrows Queued)
open Kernel.Proofs.Concurrency.Absence

variable {program : Program} {s t : State} {x : ScopeOccurrenceId}

/-- `x` is the scope occurrence something of `s` lies in or will run in. -/
inductive Names (s : State) (x : ScopeOccurrenceId) : Prop where
  | occurrence {o : Occurrence} (inside : o ∈ s.occurrences) (lies : o.scope = x)
  | begins {request : BeginRequest} (queued : Queued s request) (lies : request.scope = x)
  | flow {flow : FlowId} {source : Option FlowSource} (queued : Token.flow flow x source ∈ allQueuedTokens s)
  | occur {element : ElementId} {leave : Leave} {writes : List (String × Value)} {rule : WriteRule} {offers : List WriteEvent}
      (queued : Signal.occur element x leave writes rule offers ∈ allSignals s)
  | raise {raised : Raised} {origin : Origin} (queued : Signal.raise raised origin ∈ allSignals s) (lies : origin.scope = x)
  | run {run : MultiInstanceRun} (inside : run ∈ s.slots.multiInstances) (lies : run.scope = x)
  | parent {entry : ScopeOccurrence} (inside : entry ∈ s.scopes) (link : entry.parent = some x)

/-- `x` was issued, and is no frame where it stands. -/
structure NoFrame (s : State) (x : ScopeOccurrenceId) : Prop where
  issued : ScopeIssued s x
  open_ : ∀ entry ∈ s.scopes, entry.id = x → entry.frame = false

/-- What a frame is: entered below another scope occurrence for an element that is no Scope, and no called root. -/
def FrameOf (program : Program) (entry : ScopeOccurrence) : Prop :=
  entry.calledInstance = none ∧ entry.parent.isSome = true ∧
    ∃ element, entry.element = some element ∧ (program.element? element).bind (·.scope?) = none

/-- Nothing lies in a frame. -/
structure Unframed (program : Program) (s : State) : Prop where
  names : ∀ x, Names s x → NoFrame s x
  frames : ∀ entry ∈ s.scopes, entry.frame = true → FrameOf program entry

/-- The property carried beside `WellFormed`: the absence of compensation, and under it that nothing lies in a frame. -/
def Kept (program : Program) (s : State) : Prop :=
  Absent program s ∧ (Plain program → Laws.IL.ILNested program → Unframed program s)

/-! ## Moving it -/

theorem NoFrame.move (free : NoFrame s x) (grows : ScopeGrows s t)
    (scopes : ∀ entry ∈ t.scopes, entry ∈ s.scopes ∨ ¬ ScopeIssued s entry.id) : NoFrame t x where
  issued := grows.issued free.issued
  open_ entry inside named := (scopes entry inside).elim (fun old => free.open_ entry old named)
    fun fresh => absurd (named ▸ free.issued) fresh

/-- Where the scope occurrence stands and a state with all its scope occurrences had it no frame. -/
theorem NoFrame.stands (formed : WellFormed program s) (stands : ∃ entry ∈ s.scopes, entry.id = x) (free : NoFrame t x)
    (scopes : ∀ entry ∈ s.scopes, entry ∈ t.scopes) : NoFrame s x :=
  have ⟨entry, inside, named⟩ := stands
  ⟨named ▸ formed.issued.scopes entry inside, fun other within => free.open_ other (scopes other within)⟩

theorem Names.fewer (names : Names t x) (occurrences : ∀ o ∈ t.occurrences, o ∈ s.occurrences)
    (begins : ∀ request, Queued t request → Queued s request)
    (flows : ∀ token ∈ allQueuedTokens t, (∀ request, token ≠ .begin request) → token ∈ allQueuedTokens s)
    (signals : ∀ signal ∈ allSignals t, Laws.Step.placing signal = true → signal ∈ allSignals s)
    (runs : ∀ run ∈ t.slots.multiInstances, run ∈ s.slots.multiInstances)
    (scopes : ∀ entry ∈ t.scopes, entry ∈ s.scopes) : Names s x := by
  cases names with
  | occurrence inside lies => exact .occurrence (occurrences _ inside) lies
  | begins queued lies => exact .begins (begins _ queued) lies
  | flow queued => exact .flow (flows _ queued (Laws.State.flow_ne_begin _ _ _))
  | occur queued => exact .occur (signals _ queued rfl)
  | raise queued lies => exact .raise (signals _ queued rfl) lies
  | run inside lies => exact .run (runs _ inside) lies
  | parent inside link => exact .parent (scopes _ inside) link

/-- A change that enters nothing keeps it, where what it adds names no frame. -/
theorem Unframed.step (kept : Unframed program s) (grows : ScopeGrows s t) (scopes : ∀ entry ∈ t.scopes, entry ∈ s.scopes)
    (names : ∀ x, Names t x → Names s x ∨ NoFrame s x) : Unframed program t where
  names x named := ((names x named).elim (kept.names x) id).move grows fun entry inside => .inl (scopes entry inside)
  frames entry inside := kept.frames entry (scopes entry inside)

/-- A change of nothing named. -/
theorem Unframed.fewer (kept : Unframed program s) (grows : ScopeGrows s t) (scopes : ∀ entry ∈ t.scopes, entry ∈ s.scopes)
    (occurrences : ∀ o ∈ t.occurrences, o ∈ s.occurrences) (signals : ∀ signal ∈ allSignals t, signal ∈ allSignals s)
    (tokens : ∀ token ∈ allQueuedTokens t, token ∈ allQueuedTokens s)
    (runs : ∀ run ∈ t.slots.multiInstances, run ∈ s.slots.multiInstances) : Unframed program t :=
  kept.step grows scopes fun _ names => .inl (names.fewer occurrences (fun _ queued => queued.shrink signals tokens)
    (fun token inside _ => tokens token inside) (fun signal inside _ => signals signal inside) runs scopes)

/-- A change that moves none of what it reads. -/
theorem Unframed.same (kept : Unframed program s) (scopeMap : t.scopeMap = s.scopeMap) (ordinals : t.scopeOrdinals = s.scopeOrdinals)
    (table : Laws.State.TableGrows s t) (occurrences : ∀ o ∈ t.occurrences, o ∈ s.occurrences)
    (signals : ∀ signal ∈ allSignals t, signal ∈ allSignals s) (tokens : ∀ token ∈ allQueuedTokens t, token ∈ allQueuedTokens s)
    (runs : ∀ run ∈ t.slots.multiInstances, run ∈ s.slots.multiInstances) : Unframed program t :=
  have scopes := Laws.State.scopes_congr scopeMap
  kept.fewer (.of_same (congrArg (List.map ScopeOccurrence.id) scopes) ordinals table) (fun _ inside => scopes ▸ inside) occurrences
    signals tokens runs

/-- One occurrence more, lying in no frame. -/
theorem Unframed.occurrence (kept : Unframed program s) (scopeMap : t.scopeMap = s.scopeMap) (ordinals : t.scopeOrdinals = s.scopeOrdinals)
    (table : Laws.State.TableGrows s t) {made : Occurrence} (occurrences : ∀ o ∈ t.occurrences, o ∈ s.occurrences ∨ o = made)
    (free : NoFrame s made.scope) (signals : allSignals t = allSignals s) (tokens : allQueuedTokens t = allQueuedTokens s)
    (slots : t.slots = s.slots) : Unframed program t := by
  have scopes := Laws.State.scopes_congr scopeMap
  refine kept.step (.of_same (congrArg (List.map ScopeOccurrence.id) scopes) ordinals table) (fun _ inside => scopes ▸ inside) fun x names => ?_
  cases names with
  | occurrence inside lies =>
    rcases occurrences _ inside with old | rfl
    · exact .inl (.occurrence old lies)
    · exact .inr (lies ▸ free)
  | begins queued lies => exact .inl (.begins (queued.shrink (fun _ inside => signals ▸ inside) fun _ inside => tokens ▸ inside) lies)
  | flow queued => exact .inl (.flow (tokens ▸ queued))
  | occur queued => exact .inl (.occur (signals ▸ queued))
  | raise queued lies => exact .inl (.raise (signals ▸ queued) lies)
  | run inside lies => exact .inl (.run (slots ▸ inside) lies)
  | parent inside link => exact .inl (.parent (scopes ▸ inside) link)

/-- One signal more, placing work in no frame. -/
theorem Unframed.signal (kept : Unframed program s) (signal : Signal)
    (free : ∀ x, ((∃ request, signal = .begin request ∧ request.scope = x) ∨
      (∃ element leave writes rule offers, signal = .occur element x leave writes rule offers) ∨
      ∃ raised origin, signal = .raise raised origin ∧ origin.scope = x) → NoFrame s x) : Unframed program (s.signal signal) := by
  rw [Laws.State.signal_eq]
  have split : ∀ {other}, other ∈ allSignals { s with batchSignals := s.batchSignals ++ [signal] } → other ∈ allSignals s ∨ other = signal :=
    fun inside => by rw [Laws.State.allSignals_append] at inside; simpa using inside
  refine kept.step (.of_same rfl rfl fun _ _ held => held) (fun _ inside => inside) fun x names => ?_
  cases names with
  | occurrence inside lies => exact .inl (.occurrence inside lies)
  | begins queued lies =>
    rcases queued with queued | queued
    · exact (split queued).imp (fun old => .begins (.inl old) lies) fun new => free x (.inl ⟨_, new.symm, lies⟩)
    · exact .inl (.begins (.inr queued) lies)
  | flow queued => exact .inl (.flow queued)
  | occur queued => exact (split queued).imp .occur fun new => free x (.inr (.inl ⟨_, _, _, _, _, new.symm⟩))
  | raise queued lies => exact (split queued).imp (.raise · lies) fun new => free x (.inr (.inr ⟨_, _, new.symm, lies⟩))
  | run inside lies => exact .inl (.run inside lies)
  | parent inside link => exact .inl (.parent inside link)

/-- One signal more that names no scope occurrence work runs in. -/
theorem Unframed.quiet (kept : Unframed program s) (signal : Signal) (begins : ∀ request, signal ≠ .begin request := by exact fun _ => nofun)
    (occurs : ∀ element x leave writes rule offers, signal ≠ .occur element x leave writes rule offers := by exact fun _ _ _ _ _ _ => nofun)
    (raises : ∀ raised origin, signal ≠ .raise raised origin := by exact fun _ _ => nofun) : Unframed program (s.signal signal) :=
  kept.signal signal fun _ named => by
    rcases named with ⟨_, same, -⟩ | ⟨_, _, _, _, _, same⟩ | ⟨_, _, same, -⟩
    · exact absurd same (begins _)
    · exact absurd same (occurs _ _ _ _ _ _)
    · exact absurd same (raises _ _)

/-- One scope occurrence more, fresh and entered in no frame. -/
theorem Unframed.entered (kept : Unframed program s) {new : ScopeOccurrence} (fresh : Laws.State.ScopeFresh s t new.id)
    (entries : ∀ entry ∈ t.scopes, entry ∈ s.scopes ∨ entry = new) (below : ∀ parent, new.parent = some parent → NoFrame s parent)
    (frame : new.frame = true → FrameOf program new) (occurrences : t.occurrences = s.occurrences) (signals : allSignals t = allSignals s)
    (tokens : allQueuedTokens t = allQueuedTokens s) (runs : t.slots.multiInstances = s.slots.multiInstances) : Unframed program t := by
  refine ⟨fun x names => ?_, fun entry inside framed => ?_⟩
  · have free : NoFrame s x := by
      cases names with
      | occurrence inside lies => exact kept.names x (.occurrence (occurrences ▸ inside) lies)
      | begins queued lies =>
        exact kept.names x (.begins (queued.shrink (fun _ inside => signals ▸ inside) fun _ inside => tokens ▸ inside) lies)
      | flow queued => exact kept.names x (.flow (tokens ▸ queued))
      | occur queued => exact kept.names x (.occur (signals ▸ queued))
      | raise queued lies => exact kept.names x (.raise (signals ▸ queued) lies)
      | run inside lies => exact kept.names x (.run (runs ▸ inside) lies)
      | parent inside link =>
        rcases entries _ inside with old | rfl
        · exact kept.names x (.parent old link)
        · exact below x link
    exact free.move fresh.2.2 fun entry inside => (entries entry inside).imp_right fun (same : entry = new) => same ▸ fresh.1
  · rcases entries entry inside with old | rfl
    · exact kept.frames entry old framed
    · exact frame framed

/-! ## Where work comes from -/

/-- What stands and declares an element is a Scope's, a called root or the process root, never a frame. -/
theorem declares_open (formed : WellFormed program s) (nested : Laws.IL.ILNested program) (kept : Unframed program s)
    {entry : ScopeOccurrence} (inside : entry ∈ s.scopes) {child : Element} (declared : child ∈ s.childrenOf program entry.id) :
    entry.frame = false := by
  cases framed : entry.frame with
  | false => rfl
  | true =>
    obtain ⟨uncalled, -, element, named, unscoped⟩ := kept.frames entry inside framed
    have found := Laws.State.scopeOf?_of_mem formed.distinct.scopesKeyed inside
    rcases Laws.State.childrenOf_cases declared with ⟨other, at_, called, -⟩ | ⟨-, listed⟩
    · obtain rfl := Option.some.inj (found.symm.trans at_)
      rw [uncalled] at called; cases called
    · rw [found, Option.bind_some, named] at listed
      obtain ⟨scope, known, isScope⟩ := nested.parentsScoped child (Laws.IL.mem_children listed) element (Laws.IL.children_parent listed)
      rw [known, Option.bind_some] at unscoped
      rw [unscoped] at isScope; cases isScope

/-- An anchor lies in no frame. -/
theorem anchoredBy_open (formed : WellFormed program s) (nested : Laws.IL.ILNested program) (free : Free s) (kept : Unframed program s)
    {anchor : ElementId} (anchored : Laws.Flow.AnchoredBy program s anchor x) : NoFrame s x := by
  have only : ∀ {entry}, entry ∈ s.scopes → entry.id = x → entry.frame = false → NoFrame s x := fun {entry} inside named open_ =>
    ⟨named ▸ formed.issued.scopes entry inside, fun other within same => by
      obtain rfl := Laws.State.nodup_map_eq formed.distinct.scopes within inside (same.trans named.symm); exact open_⟩
  rcases anchored with ⟨o, inside, lies, -⟩ | ⟨entry, inside, -, link | ⟨named, -, open_⟩⟩ | ⟨⟨entry, inside, rfl⟩, child, declared, -⟩ |
      ⟨⟨root, inside, named, called⟩, -⟩ | ⟨run, inside, -, lies⟩ | ⟨run, inside, -⟩
  · exact kept.names x (.occurrence inside lies)
  · exact kept.names x (.parent inside link)
  · exact only inside named open_
  · exact only inside rfl (declares_open formed nested kept inside declared)
  · refine only inside named ?_
    cases framed : root.frame with
    | false => rfl
    | true => rw [(kept.frames root inside framed).1] at called; cases called
  · exact kept.names x (.run inside lies)
  · rw [free.runs] at inside; cases inside

section Sources

variable (plain : Plain program) (nested : Laws.IL.ILNested program)
include plain nested

theorem anchored_open (formed : WellFormed program s) (held : Kept program s) {element : ElementId}
    (anchored : Laws.Flow.Anchored (fun t => WellFormed program t ∧ Kept program t) program s element x) : NoFrame s x := by
  obtain ⟨anchor, -, here | ⟨base, holds, grows, scopes, -, there⟩⟩ := anchored
  · exact anchoredBy_open formed nested (held.1 plain) (held.2 plain nested) here
  · refine NoFrame.move ?_ grows fun entry inside => .inl (scopes entry inside)
    rcases there with by_ | ⟨raised, origin, queued, -, lies⟩
    · exact anchoredBy_open holds.1 nested (holds.2.1 plain) (holds.2.2 plain nested) by_
    · exact (holds.2.2 plain nested).names x (.raise queued lies)

theorem occurAnchored_open (formed : WellFormed program s) (held : Kept program s) {element : ElementId} {leave : Leave}
    (anchored : Laws.Flow.OccurAnchored (fun t => WellFormed program t ∧ Kept program t) program s element x leave) : NoFrame s x := by
  rcases anchored with ⟨there, -⟩ | ⟨base, holds, -, -, -, run, inside, -⟩
  · exact anchored_open plain nested formed held there
  · rw [(holds.2.1 plain).runs] at inside; cases inside

/-- The scope occurrence of a flow token the closure took. -/
theorem taken_open (formed : WellFormed program s) (stands : ∃ entry ∈ s.scopes, entry.id = x) {flow : FlowId} {source : Option FlowSource}
    (taken : Laws.Step.TakenFlow (fun t => WellFormed program t ∧ Kept program t) program flow x source s) : NoFrame s x := by
  obtain ⟨queue, popped, holds, took, scopes, -⟩ := taken
  obtain ⟨_, found, same⟩ := took.found
  refine .stands formed stands ((holds.2.2 plain nested).names x (.flow (Laws.State.mem_allQueuedTokens_of found))) fun entry inside => ?_
  rw [scopes, same, Laws.State.takeToken_eq] at inside; exact inside

theorem begin_open (formed : WellFormed program s) (holdsAt : Unframed program s) {request : BeginRequest} (stands : ∃ entry ∈ s.scopes, entry.id = request.scope)
    (origin : Laws.Step.BeginOrigin .free (fun program' t => WellFormed program' t ∧ Kept program' t) program s request) :
    NoFrame s request.scope := by
  rcases origin with ⟨-, -, ⟨_, _, -, taken⟩ | ⟨root, -⟩⟩ | ⟨queue, holds, dequeued, -⟩
  · exact taken_open plain nested formed stands taken
  · obtain ⟨entry, inside, named⟩ := stands
    refine ⟨named ▸ formed.issued.scopes entry inside, fun other within same => ?_⟩
    cases framed : other.frame with
    | false => rfl
    | true =>
      have below := (holdsAt.frames other within framed).2.1
      rw [(formed.rooted.2.1 other within).mpr (same.trans root)] at below; cases below
  · have free := (holds.2.2 plain nested).names request.scope
    rcases dequeued.queued with ⟨_, found, rfl⟩ | ⟨_, found, rfl⟩
    · exact .stands formed stands (free (.begins (.inl (Laws.State.mem_allSignals_of found)) rfl)) fun _ inside => inside
    · exact .stands formed stands (free (.begins (.inr (Laws.State.mem_allQueuedTokens_of found)) rfl)) fun _ inside => by
        rw [Laws.State.takeToken_eq] at inside; exact inside

end Sources

/-! ## What the state operations keep -/

/-- A state with its occurrences, queues, runs and scope occurrences among another's, which issued no more. -/
theorem Kept.narrowed (held : Kept program s) (absent : Absent program t) (grows : ScopeGrows s t)
    (scopes : ∀ entry ∈ t.scopes, entry ∈ s.scopes) (occurrences : ∀ o ∈ t.occurrences, o ∈ s.occurrences)
    (signals : ∀ signal ∈ allSignals t, signal ∈ allSignals s) (tokens : ∀ token ∈ allQueuedTokens t, token ∈ allQueuedTokens s)
    (runs : ∀ run ∈ t.slots.multiInstances, run ∈ s.slots.multiInstances) : Kept program t :=
  ⟨absent, fun plain nested => (held.2 plain nested).fewer grows scopes occurrences signals tokens runs⟩

theorem unframed_left (formed : WellFormed program s) (kept : Unframed program s) {le : Issue → Issue → Bool} (present : x ∈ scopeIds s) :
    Unframed program (s.leaveScope le x) :=
  have left := Laws.State.leaveScope_left (le := le) formed present
  kept.fewer left.scopeGrows (fun entry inside => ((left.scopes entry).mp inside).1) (fun o inside => ((left.occurrences o).mp inside).1)
    (fun _ inside => left.signals ▸ inside) (fun token inside => ((left.tokens token).mp inside).1) left.slots.bodies

theorem unframed_cleared (formed : WellFormed program s) (kept : Unframed program s) {le : Issue → Issue → Bool} (present : x ∈ scopeIds s)
    (keep : List OccurrenceId) : Unframed program (s.clearInside le x keep) :=
  have cleared := Laws.State.clearInside_cleared (le := le) formed present keep
  kept.fewer cleared.scopeGrows (fun entry inside => ((cleared.scopes entry).mp inside).1)
    (fun o inside => ((cleared.occurrences o).mp inside).1) (fun _ inside => cleared.signals ▸ inside)
    (fun token inside => ((cleared.tokens token).mp inside).1) cleared.slots.bodies

theorem unframed_reserved (formed : WellFormed program s) (kept : Unframed program s) (element : ElementId) (role : ActivationRole)
    (continuation : Continuation) (released : Option FlowSource) (free : NoFrame s x) :
    Unframed program (s.reserve element x role continuation released).1 :=
  have reserves := Laws.State.reserve_reserves s element x role continuation released
  kept.occurrence reserves.scopeMap reserves.scopeOrdinals (reserves.table formed.issuer) (fun _ inside => reserves.mem_occurrences inside)
    (by rw [reserves.placed]; exact free) reserves.signals reserves.tokens reserves.slots

theorem sameBut (kept : Unframed program s) (same : Laws.State.SameButVariables s t) : Unframed program t :=
  kept.same same.scopeMap same.scopeOrdinals (.of_eq same.issued) (fun _ inside => same.occurrences ▸ inside)
    (fun _ inside => same.signals ▸ inside) (fun _ inside => same.tokens ▸ inside) fun _ inside => same.slots ▸ inside

/-- A begin queued from where `Laws.Flow.BeginAnchored` says. -/
theorem begun (plain : Plain program) (nested : Laws.IL.ILNested program) (formed : WellFormed program s) (held : Kept program s)
    {request : BeginRequest} (anchored : Laws.Flow.BeginAnchored (fun t => WellFormed program t ∧ Kept program t) program s request) :
    Unframed program (s.signal (.begin request)) :=
  (held.2 plain nested).signal _ fun x named => by
    rcases named with ⟨_, same, rfl⟩ | ⟨_, _, _, _, _, same⟩ | ⟨_, _, same, -⟩
    · cases same; exact anchored_open plain nested formed held anchored.element
    · cases same
    · cases same

/-- A change of what it does not read. -/
theorem still (kept : Unframed program s) (scopeMap : t.scopeMap = s.scopeMap := by exact rfl)
    (ordinals : t.scopeOrdinals = s.scopeOrdinals := by exact rfl) (table : Laws.State.TableGrows s t := by exact fun _ _ held => held)
    (occurrences : t.occurrences = s.occurrences := by exact rfl) (signals : allSignals t = allSignals s := by exact rfl)
    (tokens : allQueuedTokens t = allQueuedTokens s := by exact rfl)
    (runs : t.slots.multiInstances = s.slots.multiInstances := by exact rfl) : Unframed program t :=
  kept.same scopeMap ordinals table (fun _ inside => occurrences ▸ inside) (fun _ inside => signals ▸ inside)
    (fun _ inside => tokens ▸ inside) fun _ inside => runs ▸ inside

theorem without (kept : Unframed program s) (keyed : Laws.State.OccurrencesKeyed s.occurrenceMap) (id : OccurrenceId) : Unframed program (State.withoutRecord s id) := by
  rw [Laws.State.withoutRecord_eq]
  exact kept.same rfl rfl (fun _ _ held => held) (fun _ inside => ((Laws.State.mem_occurrenceList_erase keyed).mp inside).1)
    (fun _ inside => inside) (fun _ inside => inside) fun _ inside => inside

theorem kept_frame (program : Program) : FrameAlongside program (Kept program) :=
  have absent := absent_frame program
  { frame := fun s t moved held => ⟨absent.frame s t moved held.1, fun plain nested =>
      (held.2 plain nested).step (.of_same (congrArg (List.map ScopeOccurrence.id) moved.scopes) moved.scopeOrdinals moved.table)
        (fun _ inside => moved.scopes ▸ inside) fun _ names => .inl (names.fewer (fun _ inside => moved.occurrences ▸ inside)
          (fun request queued => queued.imp
            (fun inside => Laws.Step.mem_beginsOf.mp (moved.allBegins ▸ Laws.Step.mem_beginsOf.mpr inside))
            fun inside => Laws.Step.mem_deferredOf.mp (moved.allDeferred ▸ Laws.Step.mem_deferredOf.mpr inside))
          moved.unbegun moved.placings (fun _ inside => moved.multiInstances ▸ inside) fun _ inside => moved.scopes ▸ inside)⟩
    emit := fun s occurrence flows source formed stands flowing leaves held =>
      ⟨absent.emit s occurrence flows source formed stands flowing (leaves.mono fun _ base => ⟨base.1, base.2.1⟩) held.1, fun plain nested => by
        have free : NoFrame s occurrence.scope := by
          obtain ⟨base, holds, -, scopes, ⟨⟨o, inside, -, -, lies, -⟩, -⟩ | ⟨_, _, _, _, queued, -⟩⟩ := leaves
          · exact .stands formed stands ((holds.2.2 plain nested).names _ (.occurrence inside lies)) scopes
          · exact .stands formed stands ((holds.2.2 plain nested).names _ (.occur queued)) scopes
        have tokens := Laws.State.allQueuedTokens_emit s flows occurrence.scope source
        rw [Laws.State.emit_eq] at tokens ⊢
        refine (held.2 plain nested).step (.of_same rfl rfl fun _ _ kept => kept) (fun _ inside => inside) fun x names => ?_
        have split : ∀ {token}, token ∈ allQueuedTokens s ++ flows.map (Token.flow · occurrence.scope source) →
            token ∈ allQueuedTokens s ∨ ∃ flow, token = .flow flow occurrence.scope source := fun inside =>
          (List.mem_append.mp inside).imp_right fun new => have ⟨flow, _, same⟩ := List.mem_map.mp new; ⟨flow, same.symm⟩
        cases names with
        | occurrence inside lies => exact .inl (.occurrence inside lies)
        | begins queued lies =>
          rcases queued with queued | queued
          · exact .inl (.begins (.inl queued) lies)
          · rcases split (tokens ▸ queued) with old | ⟨_, same⟩
            · exact .inl (.begins (.inr old) lies)
            · cases same
        | flow queued =>
          rcases split (tokens ▸ queued) with old | ⟨_, same⟩
          · exact .inl (.flow old)
          · cases same; exact .inr free
        | occur queued => exact .inl (.occur queued)
        | raise queued lies => exact .inl (.raise queued lies)
        | run inside lies => exact .inl (.run inside lies)
        | parent inside link => exact .inl (.parent inside link)⟩
    complete := fun s id leave writes rule source held =>
      ⟨absent.complete s id leave writes rule (source.mono fun _ kept => kept.1) held.1, fun plain nested => (held.2 plain nested).quiet _⟩
    park := fun s waiting formed found held => ⟨absent.park s waiting formed found held.1, fun plain nested => by
      rw [Laws.State.park_eq]
      exact (held.2 plain nested).same rfl rfl (fun _ _ kept => kept) (fun _ inside => inside) (fun _ inside => inside) (fun _ inside => inside)
        fun _ inside => inside⟩
    raise := fun s raised origin formed uncancelled placed held =>
      ⟨absent.raise s raised origin formed uncancelled (placed.mono fun _ base => ⟨base.1, base.2.1⟩) held.1, fun plain nested =>
        (held.2 plain nested).signal _ fun x named => by
          rcases named with ⟨_, same, -⟩ | ⟨_, _, _, _, _, same⟩ | ⟨_, _, same, rfl⟩
          · cases same
          · cases same
          cases same
          rcases placed with ⟨o, inside, -, lies⟩ | ⟨_, _, _, -, -, stands, taken⟩
          · exact (held.2 plain nested).names _ (.occurrence inside lies)
          · exact taken_open plain nested formed stands taken⟩
    signalBegin := fun s request formed fits anchored held =>
      ⟨absent.signalBegin s request formed fits (anchored.mono fun _ base => ⟨base.1, base.2.1⟩) held.1, fun plain nested =>
        begun plain nested formed held anchored⟩
    enterScope := fun {frame} s element parent locals owner formed stands anchored source unscoped held =>
      ⟨absent.enterScope s element parent locals owner formed stands (anchored.mono fun _ base => ⟨base.1, base.2.1⟩) source unscoped held.1,
        fun plain nested => by
          have fresh := Laws.State.enterScope_fresh (frame := frame) formed.historic formed.issuer element stands locals owner
          have free := anchored_open plain nested formed held anchored
          rw [Laws.State.enterScope_eq] at fresh ⊢
          exact (held.2 plain nested).entered fresh (fun _ inside => Laws.State.mem_scopeList_insert_cases inside)
            (fun _ link => by
              simp only [Laws.State.ScopeOccurrence.parent_eq, Laws.State.ScopeOccurrenceId.parent?_child, Option.some.injEq] at link
              exact link ▸ free)
            (fun framed => ⟨rfl, by simp [Laws.State.ScopeOccurrence.parent_eq, Laws.State.ScopeOccurrenceId.parent?_child], element, rfl,
              unscoped framed⟩) rfl rfl rfl rfl⟩
    reserve := fun s element scope formed stands pending popped held =>
      ⟨absent.reserve s element scope formed stands (have ⟨base, kept, rest⟩ := pending; ⟨base, kept.1, rest⟩)
        (popped.imp fun _ => .imp fun _ => .imp fun _ => .imp fun _ ⟨queue, unit, base, rest⟩ => ⟨queue, unit, ⟨base.1, base.2.1⟩, rest⟩) held.1,
        fun plain nested => by
          obtain ⟨_, _, _, _, queue, _, base, found, same⟩ := popped
          exact unframed_reserved formed (held.2 plain nested) element .element .flow none (.stands formed stands
            ((base.2.2 plain nested).names _ (.occur (Laws.State.mem_allSignals_of found))) fun _ inside => by rw [same] at inside; exact inside)⟩
    leaveScope := fun le s scope formed present leaves held => ⟨absent.leaveScope le s scope formed present leaves held.1,
      fun plain nested => unframed_left formed (held.2 plain nested) present⟩
    clearInside := fun le s scope keep formed present outside held => ⟨absent.clearInside le s scope keep formed present outside held.1,
      fun plain nested => unframed_cleared formed (held.2 plain nested) present keep⟩
    disarm := fun s host formed held => ⟨absent.disarm s host formed held.1, fun plain nested => by
      have fewer := (Laws.State.disarm_occurrences s host).subset
      rw [Laws.State.disarm_def] at fewer ⊢
      exact (held.2 plain nested).same rfl rfl (fun _ _ kept => kept) (fun _ inside => fewer inside) (fun _ inside => inside)
        (fun _ inside => inside) fun _ inside => inside⟩
    setVariable := fun s target name value formed held => ⟨absent.setVariable s target name value formed held.1, fun plain nested =>
      sameBut (held.2 plain nested) (Laws.State.setVariable_same s target name value)⟩
    removeVariable := fun s target name formed held => ⟨absent.removeVariable s target name formed held.1, fun plain nested =>
      sameBut (held.2 plain nested) (Laws.State.removeVariable_same s target name)⟩ }

theorem kept_alongside (program : Program) : Alongside program (Kept program) :=
  { kept_frame program with
    instanceBegin := fun s request formed unstaged anchored held =>
      ⟨(absent_alongside program).instanceBegin s request formed unstaged (anchored.mono fun _ base => ⟨base.1, base.2.1⟩) held.1,
        fun plain nested => begun plain nested formed held anchored⟩
    defer := fun s requests formed unstaged anchored held =>
      ⟨(absent_alongside program).defer s requests formed unstaged
        (fun request inside => (anchored request inside).mono fun _ base => ⟨base.1, base.2.1⟩) held.1, fun plain nested => by
          have tokens := Laws.State.allQueuedTokens_deferBegins s requests
          rw [Laws.State.deferBegins_eq] at tokens ⊢
          have split : ∀ {token}, token ∈ allQueuedTokens s ++ (requests.map Token.begin).reverse →
              token ∈ allQueuedTokens s ∨ ∃ request ∈ requests, token = .begin request := fun inside =>
            (List.mem_append.mp inside).imp_right fun new =>
              have ⟨request, listed, same⟩ := List.mem_map.mp (List.mem_reverse.mp new); ⟨request, listed, same.symm⟩
          refine (held.2 plain nested).step (.of_same rfl rfl fun _ _ kept => kept) (fun _ inside => inside) fun x names => ?_
          cases names with
          | occurrence inside lies => exact .inl (.occurrence inside lies)
          | begins queued lies =>
            rcases queued with queued | queued
            · exact .inl (.begins (.inl queued) lies)
            · rcases split (tokens ▸ queued) with old | ⟨request, listed, same⟩
              · exact .inl (.begins (.inr old) lies)
              · cases same; exact .inr (lies ▸ anchored_open plain nested formed held (anchored _ listed).element)
          | flow queued =>
            rcases split (tokens ▸ queued) with old | ⟨_, _, same⟩
            · exact .inl (.flow old)
            · cases same
          | occur queued => exact .inl (.occur queued)
          | raise queued lies => exact .inl (.raise queued lies)
          | run inside lies => exact .inl (.run inside lies)
          | parent inside link => exact .inl (.parent inside link)⟩
    leaveInstance := fun le s run scope formed member active present held =>
      ⟨(absent_alongside program).leaveInstance le s run scope formed member active present held.1, fun plain nested =>
        unframed_left formed (held.2 plain nested) present⟩
    runs := fun s runs marks formed anchored held =>
      ⟨(absent_alongside program).runs s runs marks formed (fun run inside => (anchored run inside).mono fun _ base => ⟨base.1, base.2.1⟩) held.1,
        fun plain nested => by
          refine (held.2 plain nested).step (.of_same rfl rfl fun _ _ kept => kept) (fun _ inside => inside) fun x names => ?_
          cases names with
          | occurrence inside lies => exact .inl (.occurrence inside lies)
          | begins queued lies => exact .inl (.begins queued lies)
          | flow queued => exact .inl (.flow queued)
          | occur queued => exact .inl (.occur queued)
          | raise queued lies => exact .inl (.raise queued lies)
          | run inside lies => exact .inr (lies ▸ anchored_open plain nested formed held (anchored _ inside))
          | parent inside link => exact .inl (.parent inside link)⟩ }

/-- The occurrence a throw raises from stands. -/
theorem raisesFrom_stands {inv : State → Prop} {occurrence : Occurrence} (raises : Laws.State.RaisesFrom inv occurrence s) :
    occurrence ∈ s.occurrences := by
  obtain ⟨_, ⟨_, -, -, made⟩, rfl | ⟨_, rfl⟩⟩ := raises
  · exact made
  · rw [Laws.State.signal_eq]; exact made

theorem kept_occurs (program : Program) : OccursAlongside program (Kept program) :=
  have absent := absent_occurs program
  { reserve := fun s element scope role continuation released formed stands admitted anchored held =>
      ⟨absent.reserve s element scope role continuation released formed stands admitted (anchored.mono fun _ base => ⟨base.1, base.2.1⟩) held.1,
        fun plain nested => unframed_reserved formed (held.2 plain nested) element role continuation released
          (anchored_open plain nested formed held anchored)⟩
    occur := fun s element scope leave writes rule offers formed pending anchored held =>
      ⟨absent.occur s element scope leave writes rule offers formed
        (pending.imp_right fun ⟨base, kept, rest⟩ => ⟨base, kept.1, rest⟩) (anchored.mono fun _ base => ⟨base.1, base.2.1⟩) held.1,
        fun plain nested => (held.2 plain nested).signal _ fun x named => by
          rcases named with ⟨_, same, -⟩ | ⟨_, _, _, _, _, same⟩ | ⟨_, _, same, -⟩
          · cases same
          · cases same; exact occurAnchored_open plain nested formed held anchored
          · cases same⟩
    compensate := fun s scope activity trigger leave element at_ resumed pending rolled anchored held =>
      ⟨fun plain => by
        obtain ⟨_, _, -, -, -, base, raised, origin, searched, ⟨queue, unit, holds, popped⟩, rest⟩ := rolled
        exact (no_rollBack (program := program) plain ⟨base, raised, origin, searched, ⟨queue, unit, ⟨holds.1, holds.2.1⟩, popped⟩, rest⟩).elim,
        fun plain nested => (held.2 plain nested).quiet _⟩
    throwCompensate := fun s occurrence scope activity trigger leave formed from_ same unnamed held =>
      ⟨fun plain => have ⟨_, throws⟩ := from_.2; (plain.compensation _ _ throws).elim, fun plain nested => (held.2 plain nested).quiet _⟩
    errorCompensate := fun s level trigger code message decided formed exited held =>
      ⟨fun plain => (plain.exits exited.2).elim, fun plain nested => (held.2 plain nested).quiet _⟩
    raise := fun s raised occurrence formed raises held =>
      ⟨fun plain => (held.1 plain).signal _ (by
        rw [Laws.Step.triggersOf_raise]
        split
        · rename_i cancels; exact (plain.cancel _ (raises.2 cancels)).elim
        · rfl), fun plain nested => (held.2 plain nested).signal _ fun x named => by
          rcases named with ⟨_, same, -⟩ | ⟨_, _, _, _, _, same⟩ | ⟨_, _, same, rfl⟩
          · cases same
          · cases same
          · cases same; exact (held.2 plain nested).names _ (.occurrence (raisesFrom_stands raises.1) rfl)⟩
    enterCalled := fun s call variables definition businessKey formed member begun role binds owns held =>
      ⟨absent.enterCalled s call variables definition businessKey formed member begun role binds owns held.1, fun plain nested => by
        have fresh := Laws.State.enterCalled_fresh formed program (formed.owned.occurrenceScopes call member) variables definition businessKey
        rw [Laws.State.enterCalled_eq _ _ _ _ _] at fresh ⊢
        exact (held.2 plain nested).entered fresh (fun _ inside => Laws.State.mem_scopeList_insert_cases inside)
          (fun _ link => by
            simp only [Laws.State.ScopeOccurrence.parent_eq, Laws.State.ScopeOccurrenceId.parent?_child, Option.some.injEq] at link
            exact link ▸ (held.2 plain nested).names _ (.occurrence member rfl)) nofun rfl rfl rfl rfl⟩ }

/-! ## What a micro-step and the commit keep -/

/-- The commit renames a scope occurrence and what lies in it alike. -/
theorem unframed_committed {start after : State} {log : Step.RunLog} {schedule : BranchSchedule} (formed : WellFormed program s)
    (kept : Unframed program s) (counted : Laws.State.CountersFrom start s)
    (batches : s.batchSignals = [] ∧ s.batchTokens = [] ∧ s.batchIntents = [])
    (made : Step.orderJournal schedule start (.ok (s, log)) = .ok after) : Unframed program after := by
  have ran := Laws.Step.orderJournal_spec formed counted batches made
  have facts := Laws.Step.ordered_facts log formed counted batches
  have quiet := Laws.Step.compact_quiet ran ⟨facts.quietSignals, facts.quietTokens⟩
  have fixes : Laws.State.Fixes (Laws.Step.commitRenaming schedule start log (Laws.Step.ordered log s)) := Laws.Step.renameBy_fixes _
  have renamed : ∀ y, NoFrame s y → NoFrame after (Kernel.renameScope (Laws.Step.commitRenaming schedule start log (Laws.Step.ordered log s)) y) :=
    fun y free => ⟨Laws.Step.compact_scopeIssued ran facts.counted facts.rooted free.issued, fun entry inside named => by
      obtain ⟨old, was, mapped⟩ := Laws.Step.compact_scope_of ran inside
      rw [mapped.id] at named
      rw [mapped.frame]
      exact free.open_ old was (Laws.Step.renameScope_apart facts.counted facts.rooted free.issued (List.mem_map_of_mem was) named.symm).symm⟩
  have below : ∀ (old : ScopeOccurrence), old ∈ s.scopes →
      (Kernel.renameScope (Laws.Step.commitRenaming schedule start log (Laws.Step.ordered log s)) old.id).parent? =
        old.parent.map (Kernel.renameScope (Laws.Step.commitRenaming schedule start log (Laws.Step.ordered log s))) := fun old was => by
    rw [Laws.Step.renamed_parent fixes (Laws.Step.ScopeIssued.layered (formed.issued.scopes old was)), Laws.State.ScopeOccurrence.parent_eq]
  refine ⟨fun x names => ?_, fun entry inside framed => ?_⟩
  · cases names with
    | occurrence inside lies =>
      obtain ⟨old, was, mapped⟩ := Laws.Step.compact_occurrence_of ran inside
      rw [← lies, mapped.scope]; exact renamed _ (kept.names _ (.occurrence was rfl))
    | begins queued lies =>
      rcases queued with queued | queued
      · rw [quiet.1] at queued; cases queued
      · rw [quiet.2] at queued; cases queued
    | flow queued => rw [quiet.2] at queued; cases queued
    | occur queued => rw [quiet.1] at queued; cases queued
    | raise queued lies => rw [quiet.1] at queued; cases queued
    | run inside lies =>
      obtain ⟨old, was, rfl⟩ := Laws.Step.compact_bodies ran inside
      rw [← lies]; exact renamed _ (kept.names _ (.run was rfl))
    | parent inside link =>
      obtain ⟨old, was, mapped⟩ := Laws.Step.compact_scope_of ran inside
      rw [Laws.State.ScopeOccurrence.parent_eq, mapped.id, below old was] at link
      obtain ⟨parent, linked, rfl⟩ := Option.map_eq_some_iff.mp link
      exact renamed _ (kept.names _ (.parent was linked))
  · obtain ⟨old, was, mapped⟩ := Laws.Step.compact_scope_of ran inside
    obtain ⟨uncalled, parented, element, named, unscoped⟩ := kept.frames old was (mapped.frame ▸ framed)
    exact ⟨by rw [mapped.calledInstance, uncalled]; rfl, by
      rw [Laws.State.ScopeOccurrence.parent_eq, mapped.id, below old was, Option.isSome_map]; exact parented,
      element, mapped.element.trans named, unscoped⟩

theorem kept_step (program : Program) : StepAlongside program (Kept program) :=
  have absent := absent_step program
  { kept_frame program with
    journal := fun s unit transition formed held unjournalled started ended =>
      ⟨absent.journal s unit transition formed held.1 unjournalled started ended, fun plain nested => still (held.2 plain nested)⟩
    unreport := fun s held => ⟨absent.unreport s held.1, fun plain nested => still (held.2 plain nested)⟩
    queueBatch := fun s unit grouped groups formed held => ⟨absent.queueBatch s unit grouped groups formed held.1, fun plain nested => by
      have tokens := Laws.State.allQueuedTokens_queueBatch s unit grouped
      have signals := Laws.State.allSignals_queueBatch s unit grouped
      rw [Laws.State.queueBatch_grouped_eq] at tokens signals ⊢
      exact (held.2 plain nested).same rfl rfl (fun _ _ kept => kept) (fun _ inside => inside) (fun _ inside => signals.subset inside)
        (fun _ inside => tokens.subset inside) fun _ inside => inside⟩
    dequeue := fun s signals formed fewer held => ⟨absent.dequeue s signals formed fewer held.1, fun plain nested =>
      (held.2 plain nested).same rfl rfl (fun _ _ kept => kept) (fun _ inside => inside) (Laws.State.allSignals_batch fewer)
        (fun _ inside => inside) fun _ inside => inside⟩
    unqueue := fun s unit formed held => ⟨absent.unqueue s unit formed held.1, fun plain nested =>
      (held.2 plain nested).same rfl rfl (fun _ _ kept => kept) (fun _ inside => inside) Laws.State.allSignals_unqueue
        (fun _ inside => inside) fun _ inside => inside⟩
    untoken := fun s unit issuer formed held => ⟨absent.untoken s unit issuer formed held.1, fun plain nested => by
      have fewer := Laws.State.allQueuedTokens_untoken (s := s) (unit := unit)
      rw [Laws.State.takeToken_eq] at fewer ⊢
      exact (held.2 plain nested).same rfl rfl (fun _ _ kept => kept) (fun _ inside => inside) (fun _ inside => inside) fewer
        fun _ inside => inside⟩
    begin := fun s request role sourceType formed stands admitted roled origin held =>
      ⟨absent.begin s request role sourceType formed stands admitted roled (origin.mono fun _ base => ⟨base.1, base.2.1⟩) held.1,
        fun plain nested =>
          have begins := Laws.State.beginOccurrence_begins (state := s) request (fun _ => formed.distinct.occurrencesKeyed) role sourceType
          (held.2 plain nested).occurrence begins.scopeMap begins.scopeOrdinals (begins.table formed.issuer)
            (fun _ inside => begins.mem_occurrences inside) (by
              rw [begins.scope]; exact begin_open plain nested formed (held.2 plain nested) stands origin) begins.signals begins.tokens begins.slots⟩
    cancel := fun le _ _ formed held => (kept_frame program).cancelOccurrence le
      (fun t id keyed unowned held => ⟨fun plain => (held.1 plain).same (by rw [Laws.State.withoutRecord_eq]) (by rw [Laws.State.withoutRecord_eq]; rfl),
        fun plain nested => without (held.2 plain nested) keyed id⟩)
      (fun _ _ _ held => ⟨fun plain => (held.1 plain).same rfl rfl, fun plain nested => still (held.2 plain nested)⟩) formed held
    runOrder := fun start s log formed held counted batches keys after made =>
      ⟨absent.runOrder start s log formed held.1 counted batches keys after made, fun plain nested =>
        unframed_committed formed (held.2 plain nested) counted batches made⟩ }

/-! ## Of every reached state -/

/-- `WellFormed` with it beside. -/
def Held (program : Program) (s : State) : Prop := WellFormed program s ∧ Kept program s

theorem Held.absence (held : Held program s) : Absence.Held program s := ⟨held.1, held.2.1⟩

theorem kept_compensationKeeps (absent : Proofs.Step.CompensationKeeps Absence.Held) : Proofs.Step.CompensationKeeps Held where
  completed ctx occurrence state after holds member ran := by
    obtain ⟨⟨formed, none_⟩, frame⟩ := absent.completed ctx occurrence state after holds.absence member ran
    refine ⟨⟨formed, none_, fun plain nested => ?_⟩, frame⟩
    have kept := holds.2.2 plain nested
    rcases Laws.Compensation.completed_spec holds.1.retainedIn ran with
      ⟨_, rfl⟩ | ⟨_, _, _, ⟨_, _, _, ⟨_, rfl⟩ | ⟨_, _, _, ⟨_, _, _, ⟨_, rfl⟩⟩⟩⟩⟩
    · exact kept
    · rw [Laws.State.retain_eq]; exact still kept
    · rw [Laws.State.retain_eq, Laws.State.issuePosition_eq]
      exact still kept (table := .insert holds.1.issuer.next rfl)
  dropWithin ctx scope state holds := by
    obtain ⟨⟨formed, none_⟩, steady⟩ := absent.dropWithin ctx scope state holds.absence
    refine ⟨⟨formed, none_, fun plain nested => ?_⟩, steady⟩
    rw [Laws.Compensation.dropWithin_spec, Laws.State.dropRuns_eq]
    exact still (holds.2.2 plain nested)
  compensate ctx scope activity trigger leave resume state after holds stands resumable pending exits popped ran := by
    obtain ⟨queue, unit, base, rest⟩ := popped
    have pending' : ∀ element at_ resumed, resume = some (.occur element at_ resumed) → Laws.Step.PendingIn (Absence.Held ctx.program) element :=
      fun element at_ resumed named => have ⟨held, holds, queued⟩ := pending element at_ resumed named; ⟨held, holds.absence, queued⟩
    have kept := absent.compensate ctx scope activity trigger leave resume state after holds.absence stands resumable pending' exits
      ⟨queue, unit, base.absence, rest⟩ ran
    exact ⟨kept.1, kept.2, fun plain _ => (uncompensated plain ⟨queue, unit, base.absence, rest⟩).elim⟩
  handlerCompleted ctx occurrence state after holds stands ran :=
    have kept := absent.handlerCompleted ctx occurrence state after holds.absence stands ran
    ⟨kept.1, kept.2, fun plain _ => (unhandled plain holds.absence ran).elim⟩
  ready ctx scope trigger ordinal state after holds stands popped ran := by
    obtain ⟨queue, unit, base, rest⟩ := popped
    have kept := absent.ready ctx scope trigger ordinal state after holds.absence stands ⟨queue, unit, base.absence, rest⟩ ran
    exact ⟨kept.1, kept.2, fun plain _ => (unreadied plain holds.absence ran).elim⟩
  handlerEnded ctx occurrence state after holds stands ran :=
    have kept := absent.handlerEnded ctx occurrence state after holds.absence stands ran
    ⟨kept.1, kept.2, fun plain nested => unended plain holds.absence ran ▸ holds.2.2 plain nested⟩

theorem kept_contract : Laws.Step.HookContract Registry.hooks Proofs.Step.registeredWrites Held :=
  Proofs.Step.registered_contract_of
    (Proofs.Cancellation.featureOps_frame Proofs.Step.registeredOps_wellFormed.toFeatureOps kept_frame kept_occurs)
    (Proofs.Step.multiInstanceKeeps_of fun program => Proofs.Cancellation.multiInstanceOps_alongside
      (kept_alongside program) (kept_occurs program).instances (Proofs.Step.registeredOps_wellFormed.multiInstance program))
    (kept_compensationKeeps (absent_compensationKeeps (Proofs.Step.compensationKeeps_of Proofs.Step.registeredOps_wellFormed.compensation
      Proofs.Step.registeredOps_wellFormed.runs)))
    Proofs.State.stateFacts

theorem kept_phases : Laws.Step.Phases Held :=
  phases_alongside Proofs.Step.phases kept_step fun _ _ _ kept =>
    ⟨fun plain => (kept.1 plain).same rfl rfl, fun plain nested => still (kept.2 plain nested)⟩

theorem kept_pipeline (pipeline : Laws.Step.PipelinePhases WellFormed) : Laws.Step.PipelinePhases Held where
  startReserved program s occurrence sourceType holds member unnamed origin := by
    have absent := (absent_pipeline pipeline).startReserved _ _ occurrence sourceType holds.absence member unnamed
      (origin.mono fun _ held => held.absence)
    refine ⟨absent.1, absent.2, fun plain nested => ?_⟩
    have kept := holds.2.2 plain nested
    have started : Unframed program (s.startReserved occurrence sourceType).1 := by
      cases begun : occurrence.begun
      · have starts := Laws.State.startReserved_starts s sourceType begun
        refine kept.occurrence starts.scopeMap starts.scopeOrdinals (.of_eq starts.issued)
          (fun _ inside => starts.mem_occurrences inside) ?_ starts.signals starts.tokens starts.slots
        exact kept.names _ (.occurrence member rfl)
      · rw [Laws.State.startReserved_begun s sourceType begun]; exact kept
    rw [Laws.State.closeOwnItems_def]
    exact still started
  removeOccurrence _ le s occurrence holds member free :=
    have removed := pipeline.removeOccurrence _ le _ occurrence holds.1 member free
    ⟨⟨removed.1, (kept_frame _).removeOccurrence le (fun _ id keyed _ held =>
      ⟨fun plain => (held.1 plain).same (by rw [Laws.State.withoutRecord_eq]) (by rw [Laws.State.withoutRecord_eq]; rfl),
        fun plain nested => without (held.2 plain nested) keyed id⟩) holds.1 holds.2⟩, removed.2⟩
  recordEnd _ _ key terminal holds :=
    have absent := (absent_pipeline pipeline).recordEnd _ _ key terminal holds.absence
    ⟨absent.1, absent.2, fun plain nested => by rw [Laws.State.recordEnd_eq]; exact still (holds.2.2 plain nested)⟩

theorem kept_complete : Laws.Step.PipelineKeeps Registry.hooks Held :=
  Laws.Step.complete_keeps kept_contract kept_phases.toBodyPhases (kept_pipeline Proofs.Step.pipelinePhases) Proofs.State.stateFacts

theorem unframed_initial (instanceId : String) (variables : List (String × Value)) (businessKey : Option String) :
    Unframed program (State.initial instanceId variables businessKey) := by
  have formed := Proofs.Step.initial_wellFormed program instanceId variables businessKey
  have lone : ∀ entry ∈ (State.initial instanceId variables businessKey).scopes, entry.frame = false ∧ entry.id = State.root := by
    intro entry inside
    rw [Laws.State.initial_eq] at inside
    rcases Laws.State.mem_scopeList_insert_cases inside with old | rfl
    · obtain ⟨_, at_⟩ := Laws.State.mem_scopeList.mp old
      simp at at_
    · exact ⟨rfl, rfl⟩
  refine ⟨fun x names => ?_, fun entry inside framed => ?_⟩
  · cases names with
    | parent inside link => rw [(formed.rooted.2.1 _ inside).mpr (lone _ inside).2] at link; cases link
    | occurrence inside _ => rw [Laws.State.initial_eq] at inside; simp [Laws.State.occurrences_eq, Laws.State.occurrenceList_empty] at inside
    | begins queued _ => rw [Laws.State.initial_eq] at queued; simp [Queued, allSignals, allQueuedTokens] at queued
    | flow queued => rw [Laws.State.initial_eq] at queued; simp [allQueuedTokens] at queued
    | occur queued => rw [Laws.State.initial_eq] at queued; simp [allSignals] at queued
    | raise queued _ => rw [Laws.State.initial_eq] at queued; simp [allSignals] at queued
    | run inside _ => rw [Laws.State.initial_eq] at inside; simp at inside
  · rw [(lone entry inside).1] at framed; cases framed

/-- **A committed start or input leaves it**, from a state that has it. -/
theorem step_kept {before : Option State} {input : Input} {after : State}
    (entry : ∀ state, before = some state → Held program state ∧ Laws.State.Committed state ∧ Laws.Step.Rested Registry.hooks program state)
    (ran : Step.step Registry.hooks program before input = .ok after) :
    Held program after ∧ Laws.State.Committed after ∧ Laws.Step.Rested Registry.hooks program after :=
  Proofs.State.step_keeps kept_contract kept_phases kept_complete Proofs.Step.registered_framing
    Proofs.Step.registered_keysAux (fun _ _ holds => holds.1)
    (fun _ _ holds committed => ⟨Laws.State.reset_wellFormed holds.1 committed, fun plain => (holds.2.1 plain).same rfl rfl,
      fun plain nested => still (holds.2.2 plain nested)⟩)
    (fun instanceId variables businessKey => ⟨Proofs.Step.initial_wellFormed _ instanceId variables businessKey,
      fun _ => free_initial instanceId variables businessKey, fun _ _ => unframed_initial instanceId variables businessKey⟩)
    entry ran

/-- **Every state the closure relation reaches has it**, whichever enabled unit runs at each step. -/
theorem reaches_kept {ctx : Ctx} {d d' : Option UnitKey} {log log' : Step.RunLog} {state after : State}
    (reach : Proofs.Concurrency.Reaches Registry.hooks ctx d log state d' log' after) (holds : Held ctx.program state)
    (between : Laws.Step.Between state) : Held ctx.program after ∧ Laws.Step.Between after :=
  Proofs.Concurrency.reaches_carries kept_contract kept_phases.toClosurePhases Proofs.State.stateFacts kept_complete
    Proofs.Step.registered_framing (fun _ _ held => held.1) reach holds between

end Kernel.Proofs.Concurrency.Unframed
