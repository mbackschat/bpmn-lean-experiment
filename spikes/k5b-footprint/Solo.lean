module

public import Kernel.Proofs.Step
public import Kernel.Proofs.Former.LevelLane
public import Kernel.Proofs.Concurrency.Sole
public import Kernel.Laws.Flow.Concurrent
public import Kernel.Proofs.Former.LevelNests
public import Kernel.Laws.AdmissionRegistry
public import Nested
public import Batch
public import Owned

/-! # Spike (K5b, checkpoint point 1): a solitary level is entered once at a time

`Laws.Flow.Solitary` is read off the program alone. That such a level is never entered twice at once needs two facts of the state: `Sole`, one
piece of work at a time in a scope occurrence of a solitary level, and `Exact`, all work on its level exactly. `round_parted` concludes
`ParkedRejoin` for one join round from them. The units carry both, as three theorems show: a new instance has them, a token that enters a
Sub-Process keeps them (`nest_sole`, `nest_exact`), and the completion that turns an occurrence into a token keeps `Sole` (`pass_sole`), where the
program's level must allow one flow alone. `twice` shows why no record a feature fills today carries `Sole`. -/

@[expose] public section
namespace K5bSolo
open Kernel
open Kernel.Laws.State (WellFormed scopeIds)
open Kernel.Laws.Flow (Solitary Ancestor Top Within JoinHolder InclusiveJoin ParallelJoin Concurrent)
open Kernel.Proofs.Former (LevelLane)
open Kernel.Proofs.Frame (FrameAlongside)

variable {program : Program} {s : State}

/-- A solitary element that does not loop. -/
def Alone (program : Program) (e : Element) : Prop := Solitary program e ∧ (e.envelope?).bind (·.multiInstance) = none

/-- The Scope around a solitary element is solitary and does not loop. -/
theorem Alone.parent {e around : Element} {id : ElementId} (solitary : Solitary program e) (named : e.header.parent = some id)
    (declared : program.element? e.header.id = some e) (found : program.element? id = some around) (keyed : around.header.id = id) : Alone program around := by
  subst keyed
  obtain ⟨top, isTop, rooted, single, levels⟩ := solitary
  have up : ∀ {scope}, Ancestor program around scope → Ancestor program e scope := fun above => ⟨.trans (.parent declared named) above.1, above.2⟩
  have direct : Ancestor program e around := ⟨.parent declared named, found⟩
  refine ⟨⟨top, ?_, rooted, single, fun scope above => levels scope (up above)⟩, (levels around direct).1⟩
  rcases isTop with ⟨none_, -⟩ | ⟨⟨within, stands⟩, topmost⟩
  · rw [named] at none_; cases none_
  · have split : ∀ {inner outer : ElementId}, Within program inner outer → inner = e.header.id → outer = around.header.id ∨ Within program around.header.id outer := by
      intro inner outer within
      induction within with
      | parent at_ names =>
        intro same; subst same
        rw [declared] at at_; cases at_
        rw [named] at names; cases names; exact .inl rfl
      | trans _ second one _ =>
        intro same
        rcases one same with rfl | rest
        · exact .inr second
        · exact .inr (.trans rest second)
    rcases split within rfl with same | rest
    · rw [same, found] at stands; cases stands
      exact .inl ⟨topmost, rfl⟩
    · exact .inr ⟨⟨rest, stands⟩, topmost⟩

/-- A solitary element at a process's level is of the root process. -/
theorem Alone.rooted {e : Element} (solitary : Solitary program e) (named : e.header.parent = none) (declared : program.element? e.header.id = some e) : program.inCalledProcess e.header.id = false := by
  obtain ⟨top, isTop, rooted, -⟩ := solitary
  rcases isTop with ⟨-, rfl⟩ | ⟨⟨within, -⟩, -⟩
  · exact rooted
  · have up : ∀ {inner outer : ElementId}, Within program inner outer → ∃ element id, program.element? inner = some element ∧ element.header.parent = some id := by
      intro inner outer within
      induction within with
      | parent at_ names => exact ⟨_, _, at_, names⟩
      | trans _ _ one _ => exact one
    obtain ⟨element, id, at_, names⟩ := up within
    rw [declared] at at_; cases at_
    rw [named] at names; cases names

/-- So no called process holds it. -/
theorem Alone.unprocessed {e : Element} (solitary : Solitary program e) (named : e.header.parent = none) (declared : program.element? e.header.id = some e) : program.processOf e.header = none := by
  have rooted := Alone.rooted solitary named declared
  rw [Laws.IL.processOf_top (by rw [declared]; exact named)]
  cases process : program.processes.find? (·.children.contains e.header.id) with
  | none => rfl
  | some p =>
    have := Laws.IL.inCalledProcess_of (List.mem_of_find?_eq_some process) (List.contains_iff_mem.mp (by simpa using List.find?_some process))
    rw [rooted] at this; cases this

/-- **What of the state it needs.** `one`: two begun occurrences of one solitary element in one scope occurrence that each own a scope occurrence
are one. `level`: a begun occurrence that is no loop's instance lies in a scope occurrence of its own Scope, in the root at the root process's
level. `owned`: a solitary Scope's scope occurrence was entered by an occurrence, as only a loop's instances and handlers are not. -/
structure Single (program : Program) (s : State) : Prop where
  one : ∀ o ∈ s.occurrences, ∀ o' ∈ s.occurrences, o.scope = o'.scope → o.element = o'.element → ∀ e, program.element? o.element = some e → Alone program e →
    (∃ a ∈ s.scopes, a.occurrence = some o.id) → (∃ b ∈ s.scopes, b.occurrence = some o'.id) → o.id = o'.id
  level : ∀ o ∈ s.occurrences, o.begun = true → o.continuation = .flow → ∀ e, program.element? o.element = some e → ∀ holder ∈ s.scopes, holder.id = o.scope →
    match e.header.parent with
    | some around => holder.element = some around ∧ holder.calledInstance = none
    | none => program.processOf e.header = none → holder.id = State.root
  /-- An occurrence of a solitary element continues by its flows. -/
  flows : ∀ o ∈ s.occurrences, o.begun = true → ∀ e, program.element? o.element = some e → Alone program e → o.continuation = .flow
  owned : ∀ holder ∈ s.scopes, ∀ id e, holder.element = some id → program.element? id = some e → Alone program e → holder.occurrence.isSome = true

/-- **No record of a feature carries such a fact.** `Laws.Flow.OutflowOps.emit`, and `FrameAlongside.emit` behind it, let tokens leave an occurrence
that still stands, so whatever a record keeps it keeps when one occurrence has left twice. -/
theorem twice {rel : State → Prop} (side : FrameAlongside program rel) (formed : WellFormed program s) (kept : rel s) {o : Occurrence}
    (stands : o ∈ s.occurrences) (housed : ∃ entry ∈ s.scopes, entry.id = o.scope) (onward : o.continuation = .flow) {flow : FlowId}
    (listed : Laws.Flow.Lists program o.element flow) (source : Option FlowSource)
    (formed' : WellFormed program (s.emit [flow] o.scope source)) :
    rel ((s.emit [flow] o.scope source).emit [flow] o.scope source) := by
  have leaves : ∀ t : State, t.slots = s.slots → t.scopeMap = s.scopeMap → Laws.Flow.LeavesFrom (fun held => WellFormed program held ∧ rel held) program t o (.flows [flow]) :=
    fun t slots scopes => ⟨s, ⟨formed, kept⟩, by rw [slots]; exact fun _ _ found => found,
      fun entry inside => Laws.State.scopes_congr scopes ▸ inside, .inl ⟨⟨o, stands, rfl, rfl, rfl, rfl⟩, fun selected same other inside => by
        cases same; rw [List.mem_singleton.mp inside]; exact .inl listed⟩⟩
  have same : (s.emit [flow] o.scope source).slots = s.slots ∧ (s.emit [flow] o.scope source).scopeMap = s.scopeMap := by rw [Laws.State.emit_eq]; exact ⟨rfl, rfl⟩
  have first := side.emit s o [flow] source formed housed onward (leaves s rfl rfl) kept
  exact side.emit _ o [flow] source formed' (housed.imp fun _ held => ⟨Laws.State.scopes_congr same.2 ▸ held.1, held.2⟩) onward (leaves _ same.1 same.2) first

/-- What admission's laws give of a program's identifiers, read off its elements. -/
structure Read (program : Program) : Prop where
  parents : ∀ element ∈ program.elements, ∀ id, element.header.parent = some id → ∃ around, program.element? id = some around ∧ around.header.id = id ∧ around.scope?.isSome = true
  canonical : ∀ element ∈ program.elements, program.element? element.header.id = some element
  listed : ∀ id e, program.element? id = some e → e ∈ program.elements ∧ e.header.id = id

/-- An admitted program's identifiers read so. -/
theorem read_of_admit (admitted : AdmissionRegistry.admit program = none) : Read program where
  parents _ member id named := by
    obtain ⟨around, found, scoped_⟩ := (Laws.AdmissionRegistry.ilNested_of_admit admitted fun _ typed => Laws.Step.activity?_scope? typed).parentsScoped _ member id named
    exact ⟨around, found, Laws.IL.element?_header found, scoped_⟩
  canonical := (Laws.AdmissionRegistry.canonical_of_admit admitted).element
  listed _ _ found := ⟨Laws.IL.element?_mem found, Laws.IL.element?_header found⟩

/-- **A solitary Scope or Call is entered once at a time**: two standing scope occurrences of one solitary element that an occurrence entered were
entered by one occurrence. -/
theorem entered_once (formed : WellFormed program s) (single : Single program s) (enters : Proofs.Concurrency.Sole.EntersOnce program s) (owns : ∀ entry ∈ s.scopes, ∀ o, entry.occurrence = some o → entry.element = some o.element)
    (rootless : ∀ entry ∈ s.scopes, entry.id = State.root → entry.element = none) (read : Read program) :
    ∀ (n : Nat) (a : ScopeOccurrence), a.id.segments.length ≤ n → ∀ (b : ScopeOccurrence) (id : ElementId) (e : Element), a ∈ s.scopes → b ∈ s.scopes → a.element = some id → b.element = some id →
      program.element? id = some e → Alone program e → a.occurrence = b.occurrence := by
  intro n
  induction n with
  | zero =>
    intro a short b id e insideA _ elementA _ _ _
    have : a.id.segments = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp short)
    have root : a.id = State.root := (formed.rooted.2.1 a insideA).mp (by
      cases up : a.parent with
      | none => rfl
      | some parent => obtain ⟨segment, made⟩ := Laws.State.ScopeOccurrenceId.parent?_eq_some.mp up; rw [this] at made; cases made)
    rw [rootless a insideA root] at elementA; cases elementA
  | succ n ih =>
    intro a short b id e insideA insideB elementA elementB found alone
    obtain ⟨oa, ownsA⟩ := Option.isSome_iff_exists.mp (single.owned a insideA id e elementA found alone)
    obtain ⟨ob, ownsB⟩ := Option.isSome_iff_exists.mp (single.owned b insideB id e elementB found alone)
    obtain ⟨o, standsA, rfl, begunA⟩ := formed.owned.scopeOwners a insideA oa ownsA
    obtain ⟨o', standsB, rfl, begunB⟩ := formed.owned.scopeOwners b insideB ob ownsB
    have elem : o.element = id := by
      have := owns a insideA _ ownsA; rw [elementA, formed.owned.occurrenceElements o standsA] at this; exact (Option.some.inj this).symm
    have elem' : o'.element = id := by
      have := owns b insideB _ ownsB; rw [elementB, formed.owned.occurrenceElements o' standsB] at this; exact (Option.some.inj this).symm
    obtain ⟨pa, inPa, atA⟩ := List.mem_map.mp (formed.owned.occurrenceScopes o standsA)
    obtain ⟨pb, inPb, atB⟩ := List.mem_map.mp (formed.owned.occurrenceScopes o' standsB)
    have levelA := single.level o standsA begunA (single.flows o standsA begunA e (elem ▸ found) alone) e (elem ▸ found) pa inPa atA
    have levelB := single.level o' standsB begunB (single.flows o' standsB begunB e (elem' ▸ found) alone) e (elem' ▸ found) pb inPb atB
    have same : o.scope = o'.scope := by
      rw [← atA, ← atB]
      obtain ⟨member, keyed⟩ := read.listed id e found
      cases around : e.header.parent with
      | none => rw [around] at levelA levelB; have rooted := Alone.unprocessed alone.1 around (read.canonical e member); exact (levelA rooted).trans (levelB rooted).symm
      | some up =>
        rw [around] at levelA levelB
        obtain ⟨outer, foundUp, keyedUp, -⟩ := read.parents e member up around
        have aloneUp := Alone.parent alone.1 around (read.canonical e member) foundUp keyedUp
        have shorter : pa.id.segments.length ≤ n := by
          have link := formed.ownedBelow a insideA o standsA ownsA
          obtain ⟨segment, made⟩ := Laws.State.ScopeOccurrenceId.parent?_eq_some.mp (show a.id.parent? = _ from link)
          rw [atA]; rw [made] at short; simpa using short
        have owner := ih pa shorter pb up outer inPa inPb levelA.1 levelB.1 foundUp aloneUp
        obtain ⟨op, ownsP⟩ := Option.isSome_iff_exists.mp (single.owned pa inPa up outer levelA.1 foundUp aloneUp)
        exact enters.once pa inPa pb inPb op ownsP (owner ▸ ownsP) levelA.2 levelB.2
    have := single.one o standsA o' standsB same (elem.trans elem'.symm) e (elem ▸ found) alone ⟨a, insideA, ownsA⟩ ⟨b, insideB, ownsB⟩
    rw [ownsA, ownsB, this]

/-- **`ParkedRejoin` for one join**: a join inside a Scope that has parked arrivals in two scope occurrences at a rest has a holder telling them
apart, so `Concurrent.rejoinedItself` pairs what follows its two firings. -/
theorem parted_itself (read : Read program) (formed : WellFormed program s) (single : Single program s) (enters : Proofs.Concurrency.Sole.EntersOnce program s)
    (owns : ∀ entry ∈ s.scopes, ∀ o, entry.occurrence = some o → entry.element = some o.element) (rootless : ∀ entry ∈ s.scopes, entry.id = State.root → entry.element = none)
    {join : Element} (declared : join ∈ program.elements) (inclusive : InclusiveJoin join) (rooted : join.header.parent = none → program.processOf join.header = none)
    {o o' : Occurrence} (inside : o ∈ s.occurrences) (inside' : o' ∈ s.occurrences) (begun : o.begun = true) (begun' : o'.begun = true) (flows : o.continuation = .flow)
    (flows' : o'.continuation = .flow) (element : o.element = join.header.id) (element' : o'.element = join.header.id) (apart : o.scope ≠ o'.scope) :
    Concurrent program .rejoined (Laws.Flow.joinAgain program join) (Laws.Flow.joinAgain program join) := by
  obtain ⟨a, inA, atA⟩ := List.mem_map.mp (formed.owned.occurrenceScopes o inside)
  obtain ⟨b, inB, atB⟩ := List.mem_map.mp (formed.owned.occurrenceScopes o' inside')
  have levelA := single.level o inside begun flows join (element ▸ read.canonical join declared) a inA atA
  have levelB := single.level o' inside' begun' flows' join (element' ▸ read.canonical join declared) b inB atB
  cases around : join.header.parent with
  | none => rw [around] at levelA levelB; exact absurd (atA.symm.trans ((levelA (rooted around)).trans (levelB (rooted around)).symm) |>.trans atB) apart
  | some id =>
    rw [around] at levelA levelB
    obtain ⟨outer, found, keyed, -⟩ := read.parents join declared id around
    refine .rejoinedItself declared inclusive (holder := id) ⟨outer, .inl ⟨keyed ▸ around, keyed ▸ found⟩, Classical.byContradiction fun neither => ?_, keyed.symm⟩
    obtain ⟨still, lone⟩ := not_or.mp neither
    have alone : Alone program outer := ⟨Classical.not_not.mp lone, Classical.not_not.mp still⟩
    have owner := entered_once formed single enters owns rootless read _ a (Nat.le_refl _) b id outer inA inB levelA.1 levelB.1 found alone
    obtain ⟨x, ownsA⟩ := Option.isSome_iff_exists.mp (single.owned a inA id outer levelA.1 found alone)
    exact apart (atA.symm.trans ((enters.once a inA b inB x ownsA (owner ▸ ownsA) levelA.2 levelB.2).trans atB))

/-! ## The fact itself, carried by the units -/

section Sole
open Kernel.Laws.State
open Kernel.Proofs.Former (OfLevel scopeLevel Loops)
open Kernel.Step Kernel.Proofs.Concurrency Kernel.Proofs.Concurrency.Equal
open K5bAccuracy (Wired)
open K5bSignalled (act)
open Kernel.Feature.Flow (queued leaveSource)

local instance : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {v : UnitKey} {t : State}

/-- A solitary element, or a boundary of one. -/
def Normal (program : Program) (id : ElementId) : Prop :=
  ∃ e, (program.element? id = some e ∨ ∃ record, program.boundary? id = some (e, record)) ∧ Solitary program e

/-- A piece of work of a solitary level, by its key. -/
inductive Piece where
  | token (key : UnitKey)
  | begin (key : UnitKey)
  | occurrence (id : OccurrenceId)

/-- The piece stands in the scope occurrence. A reservation counts once its completion is queued. An
occurrence whose cancellation or completion without a flow is queued is none, as what ended it goes on already, and neither is the
queued begin of an Event Sub-Process, which ends what stands beside it. -/
def Stands (program : Program) (s : State) (x : ScopeOccurrenceId) : Piece → Prop
  | .token key => (∃ flow source target, s.queuedTokens[key]? = some (.flow flow x source) ∧ program.target? flow = some target ∧ Normal program target) ∨
      ∃ request, s.queuedTokens[key]? = some (.begin request) ∧ request.scope = x ∧ Normal program request.element
  | .begin key => ∃ request, s.queuedSignals[key]? = some (.begin request) ∧ request.scope = x ∧ Normal program request.element ∧
      ∀ e, program.element? request.element = some e → ¬ Laws.Flow.EventSubProcess e
  | .occurrence id => ∃ o, s.occurrenceMap[id]? = some o ∧ o.scope = x ∧ o.continuation = .flow ∧ Normal program o.element ∧
      (o.begun = true ∨ ∃ (key : UnitKey) (leave : Leave) (writes : Outputs) (rule : WriteRule), s.queuedSignals[key]? = some (.complete id leave writes rule)) ∧
      ∀ key : UnitKey, s.queuedSignals[key]? ≠ some (.cancel id) ∧ ∀ writes rule, s.queuedSignals[key]? ≠ some (.complete id (.flows []) writes rule)

/-- **One piece at a time.** -/
structure Sole (program : Program) (s : State) : Prop where
  one : ∀ x p q, Stands program s x p → Stands program s x q → p = q
  /-- A host whose cancellation is queued is still the only occurrence of its element, and so is an Event Sub-Process's. -/
  again : ∀ (i j : OccurrenceId) o o', s.occurrenceMap[i]? = some o → s.occurrenceMap[j]? = some o' → o.begun = true → o'.begun = true → o.continuation = .flow →
    o'.continuation = .flow → o.scope = o'.scope → o.element = o'.element → Normal program o.element → i = j

/-- **Work lies on its level exactly**, where `Proofs.Former.LevelLane` says on it or one below; and what a loop did not make has an owner and goes
on by its flows. -/
structure Exact (program : Program) (s : State) : Prop where
  occurrences : ∀ o ∈ s.occurrences, o.begun = true → o.continuation = .flow → ∀ holder ∈ s.scopes, holder.id = o.scope → OfLevel program holder o.element
  tokens : ∀ (key : UnitKey) flow x source target, s.queuedTokens[key]? = some (.flow flow x source) → program.target? flow = some target → ∀ holder ∈ s.scopes, holder.id = x → OfLevel program holder target
  begins : ∀ request, Laws.State.Queued s request → request.continuation = .flow → ∀ holder ∈ s.scopes, holder.id = request.scope → OfLevel program holder request.element
  looped : ∀ o ∈ s.occurrences, o.begun = true → o.continuation ≠ .flow → Loops program o.element
  owned : ∀ entry ∈ s.scopes, ∀ id, entry.element = some id → entry.occurrence = none → Loops program id
  binds : Proofs.Former.CalledBinds program s

/-- **A token that enters a Sub-Process keeps the levels.** -/
theorem nest_exact (wired : Wired ctx) {flow : FlowId} {scope : ScopeOccurrenceId} {source : Option FlowSource} {sub : ElementId} {header : Header}
    {payload : ScopePayload} {start : ElementId} {type_ : String} (plain : K5bInner.PlainScope ctx sub header payload start)
    (typed : ctx.program.sourceType? sub = some type_) (target : ctx.program.target? flow = some sub)
    (unmarked : (ctx.program.element? sub).any (·.jobBefore) = false) (unseeded : v ≠ .ofRoot .seed) (start_ : K5bArrived.ArriveStart ctx v flow scope source s)
    (ran : tokenUnit Registry.hooks ctx v (.flow flow scope source) s = .ok t) (canonical : ∀ element ∈ ctx.program.elements, ctx.program.element? element.header.id = some element)
    (exact_ : Exact ctx.program s) : Exact ctx.program t := by
  obtain ⟨slots, _, tokens, signals, records, _, ⟨entry, named, owner, element, uncalled, scopes⟩, _, _, running⟩ :=
    K5bInner.nest_leaves wired plain typed target unmarked unseeded start_ ran
  have rest := start_.site.rest
  have formed := rest.formed
  have issued : ¬ ScopeIssued s (scope.child sub (.fresh v 2)) := entered_unissued scope sub (start_.untabled unseeded 2)
  have batches : ∀ {u : State}, runningOf u = (.ofRoot .seed, 0, [], [], [], [], {}) → u.batchTokens = [] ∧ u.batchSignals = [] :=
    fun same => by simp only [runningOf, Prod.mk.injEq] at same; exact ⟨same.2.2.1, same.2.2.2.1⟩
  obtain ⟨noTokens, noSignals⟩ := batches running
  have holders : ∀ holder ∈ t.scopes, holder = entry ∨ holder ∈ s.scopes := fun holder inside => by
    rw [scopes_eq, scopes] at inside; exact mem_scopeList_insert_sub inside
  have fresh : ∀ {y}, y ∈ scopeIds s → y ≠ scope.child sub (.fresh v 2) := fun inside same => by
    obtain ⟨holder, held, at_⟩ := List.mem_map.mp inside
    exact issued (same ▸ at_ ▸ formed.issued.scopes holder held)
  have kept : ∀ {x id}, (∀ holder ∈ s.scopes, holder.id = x → OfLevel ctx.program holder id) → x ≠ scope.child sub (.fresh v 2) →
      ∀ holder ∈ t.scopes, holder.id = x → OfLevel ctx.program holder id := fun before other holder held at_ =>
    (holders holder held).elim (fun same => absurd (at_.symm.trans (same ▸ named)) other) (before holder · at_)
  have inner : ilParent ctx.program start = some sub := by
    obtain ⟨child, inside, rfl⟩ := Kernel.Laws.Scopes.innerStart?_child plain.starts
    rw [ilParent_of_element (canonical child (Kernel.Laws.IL.mem_children inside))]; exact Kernel.Laws.IL.children_parent inside
  have records_ : ∀ o ∈ t.occurrences, o ∈ s.occurrences ∨ o = begunTask v flow sub scope := fun o inside => by
    rw [occurrences_eq, records] at inside
    exact mem_occurrenceList_insert_sub inside
  refine ⟨fun o inside begun flows => ?_, fun key flow' x source' target' found lands => ?_, fun request queued flows => ?_, fun o inside begun other => ?_, fun holder held id at_ none_ => ?_, fun root held called => ?_⟩
  · rcases records_ o inside with old | rfl
    · exact kept (exact_.occurrences o old begun flows) (fresh (formed.owned.occurrenceScopes o old))
    · exact kept (exact_.tokens v flow scope source sub start_.site.queued target)
        (fun same => by have := congrArg (·.segments.length) same; simp at this)
  · rw [tokens, Std.ExtTreeMap.getElem?_erase] at found
    split at found
    · cases found
    · exact kept (exact_.tokens key flow' x source' target' found lands) (fresh (busyScope_flow flow' x source' ▸ formed.owned.tokenScopes _ (mem_allQueuedTokens_of found)))
  · have cases_ : Queued s request ∨ request = { element := start, scope := scope.child sub (.fresh v 2) } := by
      rcases queued with inside | inside
      · unfold allSignals at inside
        rw [noSignals, List.append_nil, signals] at inside
        rcases mem_values_insert inside with same | old
        · cases same; exact .inr rfl
        · exact .inl (.inl (List.mem_append_left _ old))
      · unfold allQueuedTokens at inside
        rw [noTokens, List.append_nil, tokens] at inside
        exact .inl (.inr (List.mem_append_left _ (mem_values_erase inside)))
    rcases cases_ with old | rfl
    · exact kept (exact_.begins request old flows) fun same => issued (same ▸ formed.claimed.scopesIssued request old)
    · intro holder held at_
      rcases holders holder held with rfl | old
      · unfold OfLevel scopeLevel; rw [uncalled, inner, element]; rfl
      · exact absurd at_ (fresh (List.mem_map.mpr ⟨holder, old, rfl⟩))
  · rcases records_ o inside with old | rfl
    · exact exact_.looped o old begun other
    · exact absurd rfl other
  · rcases holders holder held with rfl | old
    · rw [owner] at none_; cases none_
    · exact exact_.owned holder old id at_ none_
  · rcases holders root held with rfl | old
    · rw [uncalled] at called; cases called
    · rw [slots]; exact exact_.binds root old called

/-- **A token that enters a Sub-Process keeps it**, the one built kind that gives a scope occurrence of an element's own. `silent`: a token is due
only once no signal is queued (`Step.enabledUnits`). -/
theorem nest_sole (wired : Wired ctx) {flow : FlowId} {scope : ScopeOccurrenceId} {source : Option FlowSource} {sub : ElementId} {header : Header}
    {payload : ScopePayload} {start : ElementId} {type_ : String} (plain : K5bInner.PlainScope ctx sub header payload start)
    (typed : ctx.program.sourceType? sub = some type_) (target : ctx.program.target? flow = some sub)
    (unmarked : (ctx.program.element? sub).any (·.jobBefore) = false) (unseeded : v ≠ .ofRoot .seed) (start_ : K5bArrived.ArriveStart ctx v flow scope source s)
    (ran : tokenUnit Registry.hooks ctx v (.flow flow scope source) s = .ok t) (silent : ∀ key : UnitKey, s.queuedSignals[key]? = none)
    (sole : Sole ctx.program s) : Sole ctx.program t := by
  obtain ⟨_, _, tokens, signals, records, _, ⟨entry, named, _, element, uncalled, scopes⟩, _, _, running⟩ :=
    K5bInner.nest_leaves wired plain typed target unmarked unseeded start_ ran
  have formed := start_.site.rest.formed
  have untabled := start_.untabled unseeded
  have issued : ¬ ScopeIssued s (scope.child sub (.fresh v 2)) := entered_unissued scope sub (untabled 2)
  have fresh : ∀ {y}, y ∈ scopeIds s → y ≠ scope.child sub (.fresh v 2) := fun inside same => by
    obtain ⟨holder, held, at_⟩ := List.mem_map.mp inside
    exact issued (same ▸ at_ ▸ formed.issued.scopes holder held)
  have own : ∀ {q}, Stands ctx.program s scope q → Normal ctx.program sub → q = .token v := fun stood normal =>
    sole.one scope _ _ stood (.inl ⟨flow, source, sub, start_.site.queued, target, normal⟩)
  have quiet_ : ∀ {id : OccurrenceId} (key : UnitKey), s.queuedSignals[key]? ≠ some (.cancel id) ∧ ∀ writes rule, s.queuedSignals[key]? ≠ some (.complete id (.flows []) writes rule) :=
    fun key => by rw [silent key]; exact ⟨nofun, fun _ _ => nofun⟩
  -- What stands after it: what stood, the occurrence it began, or the inner start's begin alone in the new scope occurrence.
  have cases_ : ∀ y p, Stands ctx.program t y p → (Stands ctx.program s y p ∧ p ≠ .token v ∧ y ≠ scope.child sub (.fresh v 2)) ∨
      (y = scope ∧ Normal ctx.program sub ∧ p = .occurrence (begunTask v flow sub scope).id) ∨
      (y = scope.child sub (.fresh v 2) ∧ p = .begin (v.signalUnit 0)) := by
    intro y p stood
    cases p with
    | token key =>
      have erased : ∀ {token}, t.queuedTokens[key]? = some token → key ≠ v ∧ s.queuedTokens[key]? = some token := fun found => by
        rw [tokens, Std.ExtTreeMap.getElem?_erase] at found
        by_cases same : compare v key = .eq
        · rw [ite_eq_left same] at found; cases found
        · rw [ite_eq_right same] at found; exact ⟨fun eq => same (by simp [eq]), found⟩
      rcases stood with ⟨flow', source', target', found, lands, normal⟩ | ⟨request, found, at_, normal⟩
      · obtain ⟨other, before⟩ := erased found
        refine .inl ⟨.inl ⟨flow', source', target', before, lands, normal⟩, fun same => other (by cases same; rfl), fresh ?_⟩
        exact busyScope_flow flow' y source' ▸ formed.owned.tokenScopes _ (mem_allQueuedTokens_of before)
      · obtain ⟨other, before⟩ := erased found
        refine .inl ⟨.inr ⟨request, before, at_, normal⟩, fun same => other (by cases same; rfl), fun same => issued ?_⟩
        exact same ▸ at_ ▸ formed.claimed.scopesIssued request (.inr (mem_allQueuedTokens_of before))
    | begin key =>
      obtain ⟨request, found, at_, normal⟩ := stood
      rw [signals, Std.ExtTreeMap.getElem?_insert] at found
      by_cases same : compare (v.signalUnit 0) key = .eq
      · rw [ite_eq_left same] at found; cases found
        exact .inr (.inr ⟨at_.symm, by rw [Std.LawfulEqCmp.eq_of_compare same]⟩)
      · rw [ite_eq_right same, silent key] at found; cases found
    | occurrence id =>
      obtain ⟨o, found, at_, flows, normal, lives, live⟩ := stood
      rw [records, Std.ExtTreeMap.getElem?_insert] at found
      by_cases same : compare (begunTask v flow sub scope).id id = .eq
      · rw [ite_eq_left same] at found; cases found
        exact .inr (.inl ⟨at_.symm, normal, by rw [Std.LawfulEqCmp.eq_of_compare same]⟩)
      · rw [ite_eq_right same] at found
        have began : o.begun = true := lives.elim (fun begun => begun) fun ⟨key, _, _, _, queued⟩ => by
          rw [signals, Std.ExtTreeMap.getElem?_insert] at queued
          split at queued
          · cases queued
          · rw [silent key] at queued; cases queued
        refine .inl ⟨⟨o, found, at_, flows, normal, .inl began, quiet_⟩, (fun same => by cases same), fresh ?_⟩
        exact at_ ▸ formed.owned.occurrenceScopes o (by rw [occurrences_eq]; exact mem_occurrenceList.mpr ⟨_, found⟩)
  have below : scope ≠ scope.child sub (.fresh v 2) := fun same => by
    have := congrArg (·.segments.length) same; simp at this
  refine ⟨fun y p q first second => ?_, fun i j o o' at_ at' begun begun' flows flows' scopes_ same normal => ?_⟩
  · rcases cases_ y p first with ⟨old, other, away⟩ | ⟨there, normal, rfl⟩ | ⟨there, rfl⟩ <;>
      rcases cases_ y q second with ⟨old', other', away'⟩ | ⟨here, normal', rfl⟩ | ⟨here, rfl⟩
    · exact sole.one y p q old old'
    · exact absurd (own (here ▸ old) normal') other
    · exact absurd here away
    · exact absurd (own (there ▸ old') normal) other'
    · rfl
    · exact absurd (there.symm.trans here) below
    · exact absurd there away'
    · exact absurd (here.symm.trans there) below
    · rfl
  · have standing : ∀ {k : OccurrenceId} {c : Occurrence}, s.occurrenceMap[k]? = some c → c.scope = scope → c.begun = true → c.continuation = .flow → c.element = sub → Normal ctx.program sub → False :=
      fun found at_ begun flows element normal => by
        have stood : Stands ctx.program s scope (.occurrence _) := ⟨_, found, at_, flows, element ▸ normal, .inl begun, quiet_⟩
        cases own stood normal
    rw [records, Std.ExtTreeMap.getElem?_insert] at at_ at'
    by_cases one : compare (begunTask v flow sub scope).id i = .eq <;> by_cases two : compare (begunTask v flow sub scope).id j = .eq
    · exact (Std.LawfulEqCmp.eq_of_compare one).symm.trans (Std.LawfulEqCmp.eq_of_compare two)
    · rw [ite_eq_left one] at at_; rw [ite_eq_right two] at at'; cases at_
      exact (standing at' scopes_.symm begun' flows' same.symm normal).elim
    · rw [ite_eq_right one] at at_; rw [ite_eq_left two] at at'; cases at'
      exact (standing at_ scopes_ begun flows same (by rw [same] at normal; exact normal)).elim
    · rw [ite_eq_right one] at at_; rw [ite_eq_right two] at at'
      exact sole.again i j o o' at_ at' begun begun' flows flows' scopes_ same normal

/-- **What `ParkedRejoin` needs of the state**, from the two facts the units carry and what the closure's states have already. -/
theorem single_of (whole : K5bGeneral.Whole ctx s) (exact_ : Exact ctx.program s) (sole : Sole ctx.program s) :
    Single ctx.program s := by
  have formed := whole.mixed.placed.1
  have lane := whole.mixed.placed.2 whole.references
  have flows : ∀ o ∈ s.occurrences, o.begun = true → ∀ e, ctx.program.element? o.element = some e → Alone ctx.program e → o.continuation = .flow := fun o inside begun e found alone =>
    Classical.byContradiction fun other => by
      have := exact_.looped o inside begun other
      unfold Loops at this; rw [found] at this
      simp only [Option.bind_some, alone.2] at this; cases this
  refine ⟨fun o inside o' inside' at_ same e found alone ⟨a, inA, ownsA⟩ ⟨b, inB, ownsB⟩ => ?_, fun o inside begun onward e found holder held at_ => ?_,
    flows, fun holder held id e named found alone => ?_⟩
  · obtain ⟨c, standsC, idC, begunC⟩ := formed.owned.scopeOwners a inA _ ownsA
    obtain ⟨d, standsD, idD, begunD⟩ := formed.owned.scopeOwners b inB _ ownsB
    have keyed := formed.distinct.occurrencesKeyed
    have at1 := (mem_occurrenceList_keyed keyed).mp inside
    have at2 := (mem_occurrenceList_keyed keyed).mp inside'
    have at3 := (mem_occurrenceList_keyed keyed).mp standsC
    have at4 := (mem_occurrenceList_keyed keyed).mp standsD
    rw [idC, at1] at at3; cases at3
    rw [idD, at2] at at4; cases at4
    exact sole.again _ _ o o' at1 at2 begunC begunD (flows o inside begunC e found alone) (flows o' inside' begunD e (same ▸ found) alone) at_ same ⟨e, .inl found, alone.1⟩
  · have level := exact_.occurrences o inside begun onward holder held at_
    unfold OfLevel scopeLevel at level
    rw [ilParent_of_element found] at level
    split
    · rename_i around named
      rw [named] at level
      split at level
      · cases level
      · rename_i uncalled; exact ⟨level.symm, by simpa using uncalled⟩
    · rename_i named
      intro rooted
      rw [named] at level
      split at level
      · -- a called root's work is of the called process
        rename_i called
        refine Classical.byContradiction fun other => ?_
        obtain ⟨name, called⟩ := Option.isSome_iff_exists.mp called
        obtain ⟨data, entered⟩ := lane.placed.entered holder held (by rw [called]; rfl)
        have runs := lane.placed.occurrences o inside data (by
          rw [← at_, Proofs.Former.instanceRoot_called formed held called]; exact entered)
        have bound : data.definition ≠ none := fun none_ => other ((lane.rootDefinition _ data entered).mpr none_)
        rw [Laws.IL.definitionAt_processAt, Laws.IL.processAt_element found, rooted] at runs
        exact bound runs.symm
      · exact (formed.rooted.2.1 holder held).mp ((lane.rootBare holder held).mp level.symm)
  · cases none_ : holder.occurrence with
    | some _ => rfl
    | none =>
      have := exact_.owned holder held id named none_
      unfold Loops at this; rw [found] at this
      simp only [Option.bind_some, alone.2] at this; cases this

theorem inserted_tokens {token : Token} {unit v : UnitKey} : ∀ (l : List (Token × Nat)) {m : TreeMap UnitKey Token compare},
    (l.foldl (fun queued (token, index) => queued.insert (v.tokenUnit index) token) m)[unit]? = some token → m[unit]? = some token ∨ ∃ index, (token, index) ∈ l ∧ unit = v.tokenUnit index
  | [], _, found => .inl found
  | (first, index) :: rest, m, found => by
    rcases inserted_tokens rest found with old | ⟨i, inside, same⟩
    · rw [Std.ExtTreeMap.getElem?_insert] at old
      split at old
      · rename_i same
        cases old
        exact .inr ⟨index, .head _, (Std.LawfulEqCmp.eq_of_compare same).symm⟩
      · exact .inl old
    · exact .inr ⟨i, .tail _ inside, same⟩

/-- The Scope directly around an element is among those the solitary condition reads. -/
theorem within_first {inner outer : ElementId} (within : Within program inner outer) : ∃ element id, program.element? inner = some element ∧ element.header.parent = some id := by
  induction within with
  | parent at_ names => exact ⟨_, _, at_, names⟩
  | trans _ _ one _ => exact one

/-- **A boundary of a solitary host leaves on one flow at most.** -/
theorem leaves_once (read : Read ctx.program) {id : ElementId} {host : Element} {boundary : Boundary} (found : ctx.program.boundary? id = some (host, boundary)) (solitary : Solitary ctx.program host) :
    boundary.outgoing.length ≤ 1 := by
  obtain ⟨member, envelope, enveloped, inside, _⟩ := Laws.IL.boundary?_declared found
  refine Nat.le_of_lt_succ (Nat.lt_of_not_le fun many => ?_)
  obtain ⟨top, isTop, -, single, levels⟩ := solitary
  have crowded : ∀ level : List Element, host ∈ level → Laws.Flow.ConcurrentLevel false level := fun level here =>
    .inr (.inr ⟨host, here, .inr (.inr (.inr (.inl ⟨envelope, boundary, enveloped, inside, .inr many⟩)))⟩)
  cases around : host.header.parent with
  | some id =>
    have climb : ∃ scope, Ancestor ctx.program host scope ∧ scope.header.id = id := by
      rcases isTop with ⟨none_, -⟩ | ⟨⟨within, -⟩, -⟩
      · rw [around] at none_; cases none_
      · obtain ⟨scope, at_, keyed, _⟩ := read.parents host member id around
        exact ⟨scope, ⟨.parent (read.canonical host member) (keyed ▸ around), keyed ▸ at_⟩, keyed⟩
    obtain ⟨scope, above, keyed⟩ := climb
    exact (levels scope above).2 (crowded _ (keyed ▸ Laws.IL.children_mem member around))
  | none =>
    rcases isTop with ⟨-, rfl⟩ | ⟨⟨within, -⟩, -⟩
    · exact single (crowded _ (Laws.IL.siblings_self (read.canonical _ member)))
    · obtain ⟨_, _, at_, names⟩ := within_first within
      rw [read.canonical host member] at at_; cases at_
      rw [around] at names; cases names

/-- What the completion of a fired boundary's occurrence leaves queued and standing: a token on each flow, its own signal and its record gone. -/
theorem pass_shape (wired : Wired ctx) {o : Occurrence} {flows : List FlowId} {type_ : String} (unseeded : v ≠ .ofRoot .seed) (passer : K5bPasses.Passer ctx o type_)
    (start : K5bPasses.PassStart ctx v o flows s) (ran : act ctx v (K5bPasses.passes o flows) s = .ok t) :
    t.queuedTokens = (((queued ctx false flows).map (Token.flow · o.scope (leaveSource (K5bPasses.entered o)))).zipIdx.foldl (fun queued (token, index) => queued.insert (v.tokenUnit index) token) s.queuedTokens) ∧
      t.queuedSignals = s.queuedSignals.erase v ∧ t.occurrenceMap = (s.occurrenceMap.insert o.id (K5bPasses.entered o)).erase o.id := by
  have at_ : K5bPasses.Passing ctx v o flows (K5bSignalled.taken v s) := ⟨s, start, rfl⟩
  obtain ⟨h, same⟩ := K5bSignalled.settled_stages wired unseeded (K5bPasses.pass_settles (v := v) (flows := flows) wired passer) start.site at_
  rw [lift_ok (a := ()) |>.mpr ran] at same
  simp only [andThen, lift, K5bPasses.dispatch_pass wired passer at_, Except.map, Except.mapError, Except.ok.injEq, Prod.mk.injEq] at same
  obtain ⟨rfl, _⟩ := same
  obtain ⟨_, _, _, shape⟩ := K5bPasses.passed_shape (ctx := ctx) (flows := flows) (type_ := type_) (u := K5bSignalled.taken v s) passer.reserved start.record
  have run := start.site.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  have noTokens : s.batchTokens = [] := run.2.2.1
  have noSignals : s.batchSignals = [] := run.2.2.2.1
  simp only [K5bSignalled.ended, queueBatch_grouped_eq, Laws.Step.journalDraft_eq, shape]
  refine ⟨?_, ?_, rfl⟩ <;> simp [K5bSignalled.taken, noTokens, noSignals]

/-- **The completion of a fired boundary's occurrence keeps it**: the one piece of its level goes on as the one token its one flow takes. `level`
holds of an admitted program, whose flow ends on the level of the boundary's host. `alive`: no cancellation of it waits beside its completion. -/
theorem pass_sole (wired : Wired ctx) {o : Occurrence} {flows : List FlowId} {type_ : String} (unseeded : v ≠ .ofRoot .seed) (passer : K5bPasses.Passer ctx o type_)
    (start : K5bPasses.PassStart ctx v o flows s) (ran : act ctx v (K5bPasses.passes o flows) s = .ok t)
    (leads : ∃ owner boundary, ctx.program.boundary? o.element = some (owner, boundary) ∧ boundary.outgoing = flows)
    (read : Read ctx.program) (keeps : (queued ctx false flows).length = flows.length) (level : ∀ flow ∈ flows, ∀ target, ctx.program.target? flow = some target → Normal ctx.program target → Normal ctx.program o.element)
    (alive : ∀ key : UnitKey, s.queuedSignals[key]? ≠ some (.cancel o.id) ∧ ∀ writes rule, s.queuedSignals[key]? ≠ some (.complete o.id (.flows []) writes rule))
    (sole : Sole ctx.program s) : Sole ctx.program t := by
  have few : Normal ctx.program o.element → flows.length ≤ 1 := fun ⟨host, declared, solitary⟩ => by
    obtain ⟨owner, boundary, found, rfl⟩ := leads
    rcases declared with at_ | ⟨record, at_⟩
    · rw [passer.alien] at at_; cases at_
    · rw [found] at at_; cases at_; exact leaves_once read found solitary
  obtain ⟨tokens, signals, records⟩ := pass_shape wired unseeded passer start ran
  have older : ∀ {key : UnitKey} {sig}, t.queuedSignals[key]? = some sig → key ≠ v ∧ s.queuedSignals[key]? = some sig := fun {key} {sig} found => by
    rw [signals, Std.ExtTreeMap.getElem?_erase] at found
    split at found
    · cases found
    · rename_i other; exact ⟨fun eq => other (by simp [eq]), found⟩
  have stayed : ∀ {id : OccurrenceId} {q}, t.occurrenceMap[id]? = some q → id ≠ o.id ∧ s.occurrenceMap[id]? = some q := fun {id} {q} found => by
    rw [records, Std.ExtTreeMap.getElem?_erase] at found
    split at found
    · cases found
    · rename_i other
      have apart : id ≠ o.id := fun eq => other (by simp [eq])
      rw [Std.ExtTreeMap.getElem?_insert, ite_eq_right (fun same => apart (Std.LawfulEqCmp.eq_of_compare same).symm)] at found
      exact ⟨apart, found⟩
  -- A flow taken makes the completing occurrence the piece of its level.
  have leaving : ∀ {flow target}, flow ∈ flows → ctx.program.target? flow = some target → Normal ctx.program target → Normal ctx.program o.element ∧ Stands ctx.program s o.scope (.occurrence o.id) :=
    fun {flow target} member lands normal => ⟨level flow member target lands normal, o, start.record, rfl, passer.flowing, level flow member target lands normal, .inr ⟨v, _, _, _, start.site.queued⟩, alive⟩
  have cases_ : ∀ y p, Stands ctx.program t y p → (Stands ctx.program s y p ∧ p ≠ .occurrence o.id) ∨
      (y = o.scope ∧ (∃ flow ∈ flows, ∃ target, ctx.program.target? flow = some target ∧ Normal ctx.program target) ∧ ∃ i, i < flows.length ∧ p = .token (v.tokenUnit i)) := by
    intro y p stood
    cases p with
    | token key =>
      have either : ∀ {token}, t.queuedTokens[key]? = some token → s.queuedTokens[key]? = some token ∨ ∃ i flow, i < flows.length ∧ flow ∈ flows ∧ token = .flow flow o.scope (leaveSource (K5bPasses.entered o)) ∧ key = v.tokenUnit i := fun {token} found => by
        rw [tokens] at found
        rcases inserted_tokens _ found with old | ⟨i, inside, same⟩
        · exact .inl old
        · have at_i := List.mem_zipIdx_iff_getElem?.mp inside
          obtain ⟨flow, taken_, made⟩ := List.mem_map.mp (List.mem_of_getElem? at_i)
          have short := (List.getElem?_eq_some_iff.mp at_i).1
          rw [List.length_map, keeps] at short
          exact .inr ⟨i, flow, short, Laws.Flow.mem_queued.mp taken_, made.symm, same⟩
      rcases stood with ⟨flow', source', target', found, lands, normal⟩ | ⟨request, found, at_, normal⟩
      · rcases either found with old | ⟨i, flow, short, member, same, keyed⟩
        · exact .inl ⟨.inl ⟨flow', source', target', old, lands, normal⟩, nofun⟩
        · cases same; exact .inr ⟨rfl, ⟨flow', member, target', lands, normal⟩, i, short, by rw [keyed]⟩
      · rcases either found with old | ⟨_, _, _, _, same, _⟩
        · exact .inl ⟨.inr ⟨request, old, at_, normal⟩, nofun⟩
        · cases same
    | begin key =>
      obtain ⟨request, found, rest⟩ := stood
      exact .inl ⟨⟨request, (older found).2, rest⟩, nofun⟩
    | occurrence id =>
      obtain ⟨q, found, at_, flowing, normal, lives, live⟩ := stood
      obtain ⟨other, before⟩ := stayed found
      refine .inl ⟨⟨q, before, at_, flowing, normal, lives.imp_right fun ⟨key, leave, writes, rule, waits⟩ => ⟨key, leave, writes, rule, (older waits).2⟩, fun key => ?_⟩, fun same => other (Piece.occurrence.inj same)⟩
      by_cases own : key = v
      · subst own
        rw [start.site.queued]
        exact ⟨nofun, fun _ _ same => other (by cases same; rfl)⟩
      · have : t.queuedSignals[key]? = s.queuedSignals[key]? := by rw [signals, Std.ExtTreeMap.getElem?_erase, ite_eq_right (fun same => own (Std.LawfulEqCmp.eq_of_compare same).symm)]
        rw [← this]; exact live key
  refine ⟨fun y p q first second => ?_, fun i j a b at_ at' => sole.again i j a b (stayed at_).2 (stayed at').2⟩
  rcases cases_ y p first with ⟨old, other⟩ | ⟨here, ⟨flow, member, target, lands, normal⟩, i, short, rfl⟩ <;>
    rcases cases_ y q second with ⟨old', other'⟩ | ⟨here', ⟨flow', member', target', lands', normal'⟩, i', short', rfl⟩
  · exact sole.one y p q old old'
  · exact absurd (sole.one y p _ old (here' ▸ (leaving member' lands' normal').2)) other
  · exact absurd (sole.one y q _ old' (here ▸ (leaving member lands normal).2)) other'
  · have := few (leaving member lands normal).1
    rw [show i = i' by omega]

/-- A new instance has both, before anything of its input runs. -/
theorem initial_both (program : Program) (instanceId : String) (variables : List (String × Value)) (businessKey : Option String) :
    Sole program (State.initial instanceId variables businessKey) ∧ Exact program (State.initial instanceId variables businessKey) := by
  have entries : ∀ entry ∈ (State.initial instanceId variables businessKey).scopes, entry.element = none ∧ entry.calledInstance = none := by
    intro entry inside
    rw [Laws.State.initial_eq] at inside
    rcases Laws.State.mem_scopeList_insert_cases inside with old | rfl
    · obtain ⟨_, at_⟩ := Laws.State.mem_scopeList.mp old
      simp at at_
    · exact ⟨rfl, rfl⟩
  rw [Laws.State.initial_eq] at entries ⊢
  refine ⟨⟨fun x p q first _ => ?_, fun i j a b at_ => by simp at at_⟩, ⟨fun o inside => ?_, fun key flow x source target found => by simp at found, fun request queued => ?_, fun o inside => ?_,
    (fun entry inside id at_ => by rw [(entries entry inside).1] at at_; cases at_), (fun root inside called => by rw [(entries root inside).2] at called; cases called)⟩⟩
  · cases p with
    | token key => rcases first with ⟨_, _, _, found, _⟩ | ⟨_, found, _⟩ <;> simp at found
    | begin key => obtain ⟨_, found, _⟩ := first; simp at found
    | occurrence id => obtain ⟨_, found, _⟩ := first; simp at found
  · rw [occurrences_eq] at inside; obtain ⟨_, at_⟩ := mem_occurrenceList.mp inside; simp at at_
  · rcases queued with inside | inside
    · simp [allSignals] at inside
    · simp [allQueuedTokens] at inside
  · rw [occurrences_eq] at inside; obtain ⟨_, at_⟩ := mem_occurrenceList.mp inside; simp at at_

/-! ### At a called process's level -/

/-- A scope occurrence of the root process whose Scope, if any, is solitary and does not loop. -/
def Lone (program : Program) (s : State) (h : ScopeOccurrence) : Prop :=
  h ∈ s.scopes ∧ (h.id = State.root ∨ h.calledInstance = none ∧ ∃ e, h.element = some e.header.id ∧ program.element? e.header.id = some e ∧ Alone program e ∧ e.scope?.isSome = true)

/-- What one works in the levels: the states, the reading of the program and the two facts. -/
structure Levels (ctx : Ctx) (s : State) : Prop where
  read : Read ctx.program
  whole : K5bGeneral.Whole ctx s
  own_ : K5bOwned.EntersOwn ctx.program s
  exact_ : Exact ctx.program s
  sole : Sole ctx.program s

theorem Levels.single (at_ : Levels ctx s) : Single ctx.program s := single_of at_.whole at_.exact_ at_.sole

theorem Levels.rootless (at_ : Levels ctx s) : ∀ entry ∈ s.scopes, entry.id = State.root → entry.element = none := fun entry inside root =>
  ((at_.whole.mixed.placed.2 at_.whole.references).rootBare entry inside).mpr ((at_.whole.mixed.placed.1.rooted.2.1 entry inside).mpr root)

/-- The root names no segment. -/
theorem flat : State.root.segments.length = 0 := by rw [Laws.State.root_eq, Laws.State.ScopeOccurrenceId.ofSegments_segments]; rfl

/-- The occurrence of a solitary, unlooped element lies in a lone scope occurrence. -/
theorem Levels.seat (at_ : Levels ctx s) {o : Occurrence} (inside : o ∈ s.occurrences) (begun : o.begun = true) {e : Element} (found : ctx.program.element? o.element = some e)
    (alone : Alone ctx.program e) : ∃ h, Lone ctx.program s h ∧ h.id = o.scope := by
  obtain ⟨h, held, named⟩ := List.mem_map.mp (at_.whole.mixed.placed.1.owned.occurrenceScopes o inside)
  have level := at_.single.level o inside begun (at_.single.flows o inside begun e found alone) e found h held named
  obtain ⟨member, keyed⟩ := at_.read.listed _ e found
  refine ⟨h, ⟨held, ?_⟩, named⟩
  cases around : e.header.parent with
  | none => rw [around] at level; exact .inl (level (Alone.unprocessed alone.1 around (at_.read.canonical e member)))
  | some up =>
    rw [around] at level
    obtain ⟨outer, foundUp, keyedUp, scoped_⟩ := at_.read.parents e member up around
    exact .inr ⟨level.2, outer, keyedUp ▸ level.1, keyedUp ▸ foundUp, Alone.parent alone.1 around (at_.read.canonical e member) foundUp keyedUp, scoped_⟩

/-- A lone scope occurrence but the root was entered by an occurrence of its Scope, one lone scope occurrence up. -/
theorem Levels.above (at_ : Levels ctx s) {h : ScopeOccurrence} (lone : Lone ctx.program s h) (inner : h.id ≠ State.root) :
    ∃ o ∈ s.occurrences, h.occurrence = some o.id ∧ o.begun = true ∧ h.calledInstance = none ∧ ∃ e, ctx.program.element? o.element = some e ∧ Alone ctx.program e ∧ e.scope?.isSome = true ∧
      ∃ p, Lone ctx.program s p ∧ p.id = o.scope ∧ h.id.segments.length = p.id.segments.length + 1 := by
  obtain ⟨held, uncalled, e, element, found, alone, scoped_⟩ := show h ∈ s.scopes ∧ _ from ⟨lone.1, lone.2.resolve_left inner⟩
  have formed := at_.whole.mixed.placed.1
  obtain ⟨id, owns⟩ := Option.isSome_iff_exists.mp (at_.single.owned h held _ e element found alone)
  obtain ⟨o, stands, rfl, begun⟩ := formed.owned.scopeOwners h held id owns
  have elem : o.element = e.header.id := by
    have := at_.own_.element h held _ owns; rw [element, formed.owned.occurrenceElements o stands] at this; exact (Option.some.inj this).symm
  obtain ⟨p, lone', named⟩ := at_.seat stands begun (elem ▸ found) alone
  obtain ⟨segment, made⟩ := Laws.State.ScopeOccurrenceId.parent?_eq_some.mp (show h.id.parent? = some o.scope from formed.ownedBelow h held o stands owns)
  exact ⟨o, stands, owns, begun, uncalled, e, elem ▸ found, alone, scoped_, p, lone', named, by rw [named, made]; simp⟩

/-- Two begun occurrences of solitary, unlooped elements in one scope occurrence are one, where no signal waits. -/
theorem Levels.same (at_ : Levels ctx s) (silent : ∀ key : UnitKey, s.queuedSignals[key]? = none) {o o' : Occurrence} (inside : o ∈ s.occurrences) (inside' : o' ∈ s.occurrences)
    (begun : o.begun = true) (begun' : o'.begun = true) {e e' : Element} (found : ctx.program.element? o.element = some e) (found' : ctx.program.element? o'.element = some e')
    (alone : Alone ctx.program e) (alone' : Alone ctx.program e') (scope : o.scope = o'.scope) : o.id = o'.id := by
  have keyed := at_.whole.mixed.placed.1.distinct.occurrencesKeyed
  have stood : ∀ {q : Occurrence} {f : Element}, q ∈ s.occurrences → q.begun = true → ctx.program.element? q.element = some f → Alone ctx.program f → Stands ctx.program s q.scope (.occurrence q.id) :=
    fun {q f} within begins at_e lone => ⟨q, (mem_occurrenceList_keyed keyed).mp within, rfl, at_.single.flows q within begins f at_e lone, ⟨f, .inl at_e, lone.1⟩, .inl begins,
      fun key => by rw [silent key]; exact ⟨nofun, fun _ _ => nofun⟩⟩
  have := at_.sole.one o.scope _ _ (stood inside begun found alone) (scope ▸ stood inside' begun' found' alone')
  exact Piece.occurrence.inj this

/-- **At most one lone scope occurrence at each depth.** -/
theorem Levels.depth (at_ : Levels ctx s) (silent : ∀ key : UnitKey, s.queuedSignals[key]? = none) :
    ∀ (n : Nat) (h h' : ScopeOccurrence), Lone ctx.program s h → Lone ctx.program s h' → h.id.segments.length = n → h'.id.segments.length = n → h.id = h'.id := by
  intro n
  induction n with
  | zero =>
    intro h h' lone lone' zero zero'
    have : ∀ k : ScopeOccurrence, Lone ctx.program s k → k.id.segments.length = 0 → k.id = State.root := fun k lone short => Classical.byContradiction fun inner => by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, longer⟩ := at_.above lone inner
      omega
    exact (this h lone zero).trans (this h' lone' zero').symm
  | succ n ih =>
    intro h h' lone lone' long long'
    have inner : ∀ k : ScopeOccurrence, k.id.segments.length = n + 1 → k.id ≠ State.root := fun k long root => by have := flat; rw [root] at long; omega
    obtain ⟨o, stands, owns, begun, uncalled, e, found, alone, -, p, loneP, named, longer⟩ := at_.above lone (inner h long)
    obtain ⟨o', stands', owns', begun', uncalled', e', found', alone', -, p', loneP', named', longer'⟩ := at_.above lone' (inner h' long')
    have scope := ih p p' loneP loneP' (by omega) (by omega)
    have same := at_.same silent stands stands' begun begun' found found' alone alone' (named.symm.trans (scope.trans named'))
    exact at_.whole.mixed.beside.once.2.once h lone.1 h' lone'.1 o.id owns (same ▸ owns') uncalled uncalled'

/-- A lone scope occurrence has one around it at every smaller depth. -/
theorem Levels.ancestor (at_ : Levels ctx s) : ∀ (k : Nat) (h : ScopeOccurrence), Lone ctx.program s h → ∀ n, h.id.segments.length = n + k → ∃ y, Lone ctx.program s y ∧ y.id.segments.length = n
  | 0, h, lone, n, long => ⟨h, lone, long⟩
  | k + 1, h, lone, n, long => by
    have inner : h.id ≠ State.root := fun root => by have := flat; rw [root] at long; omega
    obtain ⟨_, _, _, _, _, _, _, _, _, p, loneP, _, longer⟩ := at_.above lone inner
    exact at_.ancestor k p loneP n (by omega)

/-- **Two solitary, unlooped Calls stand one at a time**: neither lies in the other, a Call being no Scope. -/
theorem Levels.calls (at_ : Levels ctx s) (silent : ∀ key : UnitKey, s.queuedSignals[key]? = none) {o o' : Occurrence} (inside : o ∈ s.occurrences) (inside' : o' ∈ s.occurrences)
    (begun : o.begun = true) (begun' : o'.begun = true) {e e' : Element} (found : ctx.program.element? o.element = some e) (found' : ctx.program.element? o'.element = some e')
    (alone : Alone ctx.program e) (alone' : Alone ctx.program e') (call : e.scope? = none) (call' : e'.scope? = none) : o.id = o'.id := by
  obtain ⟨h, lone, named⟩ := at_.seat inside begun found alone
  obtain ⟨h', lone', named'⟩ := at_.seat inside' begun' found' alone'
  have shallow : ∀ {q : Occurrence} {f : Element} {g g' : ScopeOccurrence}, q ∈ s.occurrences → q.begun = true → ctx.program.element? q.element = some f → Alone ctx.program f → f.scope? = none →
      Lone ctx.program s g → Lone ctx.program s g' → g.id = q.scope → ¬ g.id.segments.length < g'.id.segments.length := by
    intro q f g g' within begins at_f loneF unscoped loneG loneG' namedG less
    obtain ⟨y, loneY, long⟩ := at_.ancestor (g'.id.segments.length - (g.id.segments.length + 1)) g' loneG' (g.id.segments.length + 1) (by omega)
    obtain ⟨r, stands, owns, begunR, -, f', foundR, aloneR, scoped_, p, loneP, namedP, longer⟩ := at_.above loneY (fun root => by have := flat; rw [root] at long; omega)
    have scope := at_.depth silent _ p g loneP loneG (by omega) rfl
    have same := at_.same silent within stands begins begunR at_f foundR loneF aloneR (namedG.symm.trans (scope.symm.trans namedP))
    have keyed := at_.whole.mixed.placed.1.distinct.occurrencesKeyed
    have one := (mem_occurrenceList_keyed keyed).mp within
    rw [same, (mem_occurrenceList_keyed keyed).mp stands] at one
    cases one
    rw [at_f] at foundR; cases foundR
    rw [unscoped] at scoped_; cases scoped_
  have level : h.id.segments.length = h'.id.segments.length := by
    have := shallow inside begun found alone call lone lone' named
    have := shallow inside' begun' found' alone' call' lone' lone named'
    omega
  exact at_.same silent inside inside' begun begun' found found' alone alone' (named.symm.trans ((at_.depth silent _ h h' lone lone' level rfl).trans named'))

/-- **`ParkedRejoin` for one join round**, a pair with an Inclusive join: two join slots one round fires are two joins, or one join in two scope
occurrences that a holder tells apart. Two Parallel joins are parted by what their arrivals descend from. -/
theorem round_parted (at_L : Levels ctx s) (parked : Laws.Step.ParkedInv ctx.program s) (silent : ∀ key : UnitKey, s.queuedSignals[key]? = none) (invariant : ctx.program.options.branchSchedule = .orderInvariant) {round : List SlotKey}
    (ready : readyJoins Registry.hooks ctx s = .ok round) {x y : SlotKey} (inX : x ∈ round) (inY : y ∈ round) (other : x ≠ y) {join join' : Element}
    (at_ : ctx.program.element? x.element = some join) (at' : ctx.program.element? y.element = some join') (inclusive : InclusiveJoin join)
    (second : InclusiveJoin join' ∨ ParallelJoin join') :
    (x.element ≠ y.element ∧ Concurrent ctx.program .rejoined ((Laws.Flow.continuationOf ctx.program join).account ctx.program) ((Laws.Flow.continuationOf ctx.program join').account ctx.program)) ∨
      (x.element = y.element ∧ Concurrent ctx.program .rejoined (Laws.Flow.joinAgain ctx.program join) (Laws.Flow.joinAgain ctx.program join)) := by
  obtain ⟨read, whole, own_, exact_, sole⟩ := id at_L
  obtain ⟨declared, keyed⟩ := read.listed _ _ at_
  obtain ⟨declared', keyed'⟩ := read.listed _ _ at'
  by_cases element : x.element = y.element
  rotate_left
  · exact .inl ⟨element, .rejoined declared declared' inclusive second fun same => element (keyed.symm.trans (same.trans keyed'))⟩
  refine .inr ⟨element, ?_⟩
  have formed := whole.mixed.placed.1
  have lane := whole.mixed.placed.2 whole.references
  rw [Laws.Step.readyJoins_def] at ready
  -- Each slot's arrival has a record, which has begun and goes on by its flows, a gateway having no loop.
  have arrival : ∀ slot ∈ round, slot.element = x.element → ∃ o ∈ s.occurrences, o.begun = true ∧ o.continuation = .flow ∧ o.element = join.header.id ∧ o.scope = slot.scope := by
    intro slot inside same
    obtain ⟨_, found, fires⟩ := Laws.Step.roundOf_fires ready slot inside
    cases picked : slotPick ctx s slot with
    | none => rw [Laws.Step.offerSlot_none picked] at fires; cases fires
    | some w =>
      obtain ⟨inParked, atSlot⟩ := Laws.Step.slotPick_slot invariant formed.parkedIndexed picked
      obtain ⟨o, stands, named⟩ := parked.2.stands w inParked
      have begun := (formed.settled.parked w inParked).2.1 o stands named
      have elem : o.element = join.header.id := by
        rw [← formed.owned.occurrenceElements o stands, named, keyed, ← same, ← atSlot]; rfl
      refine ⟨o, stands, begun, Classical.byContradiction fun loops => ?_, elem, by rw [← formed.owned.occurrenceKeys o stands, named, ← atSlot]; rfl⟩
      have := exact_.looped o stands begun loops
      unfold Loops at this
      obtain ⟨header, payload, _, _, gateway, _⟩ := inclusive
      rw [elem, keyed, at_] at this
      simp only [Option.bind_some, (Laws.Step.gateway?_alone (by rw [gateway]; rfl)).2, Option.bind_none, Option.isSome_none, Bool.false_eq_true] at this
  obtain ⟨o, stands, begun, flows, elem, scope⟩ := arrival x inX rfl
  obtain ⟨o', stands', begun', flows', elem', scope'⟩ := arrival y inY element.symm
  have apart : o.scope ≠ o'.scope := fun same => other (by
    cases x; cases y; simp only at element scope scope'; subst element; rw [← scope, ← scope', same])
  by_cases rooted : join.header.parent = none → ctx.program.processOf join.header = none
  · exact parted_itself read formed at_L.single whole.mixed.beside.once.2 own_.element at_L.rootless declared inclusive rooted stands stands' begun begun' flows flows' elem elem' apart
  obtain ⟨top, among⟩ := Classical.not_imp.mp rooted
  obtain ⟨process, at_P⟩ := Option.ne_none_iff_exists'.mp among
  -- Each lies in a called root, whose Call binds the join's process.
  have root : ∀ q ∈ s.occurrences, q.begun = true → q.continuation = .flow → q.element = join.header.id → ∃ a ∈ s.scopes, a.id = q.scope ∧ a.calledInstance.isSome = true ∧
      ∃ around, a.element = some around.header.id ∧ ctx.program.element? around.header.id = some around ∧ around ∈ ctx.program.elements ∧ Laws.Flow.Calls ctx.program around process ∧ around.activity?.isSome = true := by
    intro q inside begins onward at_e
    obtain ⟨a, held, named⟩ := List.mem_map.mp (formed.owned.occurrenceScopes q inside)
    have level := exact_.occurrences q inside begins onward a held named
    have at_j : ctx.program.element? q.element = some join := by rw [at_e]; exact read.canonical join declared
    unfold OfLevel scopeLevel at level
    rw [ilParent_of_element at_j, top] at level
    have placed : ∀ data, s.slots.instances[s.instanceRoot q.scope]? = some data → some process.definition = data.definition := fun data entered => by
      have := lane.placed.occurrences q inside data entered
      rw [Laws.IL.definitionAt_processAt, Laws.IL.processAt_element at_j, at_P] at this; exact this
    cases called : a.calledInstance with
    | none =>
      rw [called] at level
      have bare := (formed.rooted.2.1 a held).mp ((lane.rootBare a held).mp level.symm)
      obtain ⟨data, entered⟩ := lane.placed.rooted
      have := placed data (by rw [← named, bare, Proofs.Former.instanceRoot_root formed]; exact entered)
      rw [(lane.rootDefinition _ data entered).mp rfl] at this; cases this
    | some name =>
      obtain ⟨call, around, header, payload, work, bound, data, ⟨at_a, found, typed, works⟩, chosen, entered, defined⟩ := exact_.binds a held (by rw [called]; rfl)
      obtain ⟨member, keyed_⟩ := read.listed _ _ found
      have same := placed data (by rw [← named, Proofs.Former.instanceRoot_called formed held called]; exact entered)
      rw [defined] at same
      exact ⟨a, held, named, by rw [called]; rfl, around, keyed_ ▸ at_a, keyed_ ▸ found, member, ⟨header, payload, work, typed, works, bound, chosen, (Option.some.inj same).symm⟩, by rw [typed]; rfl⟩
  obtain ⟨a, inA, atA, calledA, around, elA, foundA, memberA, callsA, typedA⟩ := root o stands begun flows elem
  obtain ⟨b, inB, atB, calledB, around', elB, foundB, memberB, callsB, typedB⟩ := root o' stands' begun' flows' elem'
  have holder : ∀ {c : Element}, c ∈ ctx.program.elements → Laws.Flow.Calls ctx.program c process → ¬ Alone ctx.program c → Laws.Flow.JoinHolder ctx.program join c.header.id := fun {c} member calls_ neither =>
    ⟨c, .inr ⟨top, process, at_P, member, calls_⟩, Classical.byContradiction fun both => by
      obtain ⟨still, lone⟩ := not_or.mp both
      exact neither ⟨Classical.not_not.mp lone, Classical.not_not.mp still⟩, rfl⟩
  by_cases aloneA : Alone ctx.program around
  rotate_left
  · exact .rejoinedItself declared inclusive (holder memberA callsA aloneA)
  by_cases aloneB : Alone ctx.program around'
  rotate_left
  · exact .rejoinedItself declared inclusive (holder memberB callsB aloneB)
  exfalso
  obtain ⟨p, inP, ownsP, -⟩ := Proofs.Former.Named.owner formed whole.calls.named inA calledA
  obtain ⟨q, inQ, ownsQ, -⟩ := Proofs.Former.Named.owner formed whole.calls.named inB calledB
  have own : ∀ {c : ScopeOccurrence} {r : Occurrence} {f : Element}, c ∈ s.scopes → r ∈ s.occurrences → c.occurrence = some r.id → c.element = some f.header.id → r.begun = true ∧ r.element = f.header.id := by
    intro c r f held inside owns at_f
    obtain ⟨r', inside', same, begun⟩ := formed.owned.scopeOwners c held _ owns
    have keyedO := formed.distinct.occurrencesKeyed
    have one := (mem_occurrenceList_keyed keyedO).mp inside'
    rw [same, (mem_occurrenceList_keyed keyedO).mp inside] at one
    cases one
    have := own_.element c held _ owns
    rw [at_f, formed.owned.occurrenceElements r inside] at this
    exact ⟨begun, (Option.some.inj this).symm⟩
  obtain ⟨begunP, elP⟩ := own inA inP ownsP elA
  obtain ⟨begunQ, elQ⟩ := own inB inQ ownsQ elB
  have one := at_L.calls silent inP inQ begunP begunQ (elP ▸ foundA) (elQ ▸ foundB) aloneA aloneB (Laws.Step.activity?_scope? typedA) (Laws.Step.activity?_scope? typedB)
  exact apart (atA.symm.trans ((whole.calls.ownersApart a inA b inB calledA calledB (by rw [ownsP, ownsQ, one])).trans atB))

end Sole

end K5bSolo
