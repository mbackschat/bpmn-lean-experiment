module

public import Fork
public import Born
import all Fork
import all Born
import all Twins
import all Queued
import all Broods
import all Growing
import all Heirs
import all Batch
import all Survive
import all Kinds
import all Tells
import all Bared
import all Cancels
import all Crosses
import all Fired
import all Passes
import all Strangers
import all Signalled
import all Stages
import all Unit
import all Arrived
import all Begun
import all Mixed
import all Lineage
import all Strands
import all Kernel.Laws.State
import all Kernel.Laws.Step
import all Kernel.Step
import all Kernel.Step.Order

/-! # Spike (K5b, second pilot): the lineage over the due relation

`Holds` over the units of the case that may run next, kept by every one of them. A completion queued behind its own cancellation is no live item: the
two are one stretch and part at no fan-out, so the invariant over all that is queued is out of reach (`Behind`). The first fork is the write's: the
firings are branches of `wakeFan`. -/

@[expose] public section

namespace K5bLines

open Kernel Kernel.Step Kernel.Laws.Step Kernel.Laws.State Kernel.Proofs.Concurrency.Equal
open Kernel.Proofs.Concurrency.Ghost Kernel.Proofs.Concurrency.Paired
open K5bGeneral K5bSignalled K5bDue K5bTwins
open K5bAccuracy (Wired)
open K5bMixed (Mixed)
open K5bPasses (passes)
open Kernel.Laws.Flow (WorkUnit Account Shared Targets Visit WriteWakes ProgramOwns Wakeable Together PendingApart CrossRegion Around pathOf SplitClosing Region)

local instance : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {program : Program} {s t : State} {v w : UnitKey} {jobs : List Job}

/-! ## The write's fan-out -/

theorem CrossRegion.symm {left right : Visit} {join : ElementId} (cross : CrossRegion program left right join) : CrossRegion program right left join := by
  obtain ⟨regions, closes, first, second, other, one, two⟩ := cross
  exact ⟨regions, closes, second, first, other.symm, two, one⟩

open Classical in
/-- One that has the property, if any does. -/
noncomputable def oneOf (P : ElementId → Prop) : Option ElementId := if some_ : ∃ join, P join then some some_.choose else none

/-- The join of a block that holds two resumptions' anchors in distinct regions, one chosen for the pair. -/
noncomputable def crossOf (program : Program) (visit other : Visit) : Option ElementId := oneOf (CrossRegion program visit other)

theorem crossOf_crossing (program : Program) : Crossing program (crossOf program) where
  comm visit other := by
    have same : CrossRegion program visit other = CrossRegion program other visit := funext fun _ => propext ⟨CrossRegion.symm, CrossRegion.symm⟩
    unfold crossOf; rw [same]
  closed visit other join joined := by
    unfold crossOf oneOf at joined
    split at joined
    · rename_i crossed; cases joined; exact crossed.choose_spec
    · cases joined
  open_ visit other none_ join crossed := by
    unfold crossOf oneOf at none_
    split at none_
    · cases none_
    · rename_i no; exact no ⟨join, crossed⟩

/-- Resumptions one write makes that no contest and no level keeps from waiting together. -/
structure Rivals (program : Program) (woken : Visit → Prop) : Prop where
  wakes : ∀ visit, woken visit → Wakeable program visit
  together : ∀ visit other, woken visit → woken other → visit ≠ other → Together program visit other ∧ ¬ PendingApart program visit other

def wakeTags (woken : Visit → Prop) : Tag → Prop
  | .resumed visit occurrence => woken visit ∧ occurrence = 0
  | _ => False

noncomputable def wakeArms (program : Program) : Tag → Tag → Account
  | .resumed visit _, .resumed other _ => rivalArm program (crossOf program) visit other
  | _, _ => Account.none

/-- **The fan-out of an external write**: `Paired.writeFan` names an element that writes, and a command's write has none. -/
noncomputable def wakeFan (program : Program) (woken : Visit → Prop) (rivals : Rivals program woken) : FanOut program where
  mechanism := .writes
  tags := wakeTags woken
  arm := wakeArms program
  ordered _ _ := False
  pairs a b distinct one two _ _ := by
    match a, b, one, two with
    | .resumed visit _, .resumed other _, ⟨one, rfl⟩, ⟨two, rfl⟩ =>
      have apart : visit ≠ other := fun same => distinct (by rw [same])
      obtain ⟨both, kept⟩ := rivals.together _ _ one two apart
      obtain ⟨written, wakes⟩ := rivals.wakes _ one
      obtain ⟨holder, held, catches⟩ := wakes.owned
      refine .inl ?_
      simp only [wakeArms, rivalArm]
      rw [(crossOf_crossing program).comm other visit]
      exact .writes held (.rivals catches (rivals.wakes _ two) both kept ((crossOf_crossing program).parted visit other))
    | .flow _, _, one, _ | .child _, _, one, _ | .index _, _, one, _ | .continuation, _, one, _ => exact one.elim
    | .resumed _ _, .flow _, _, two | .resumed _ _, .child _, _, two | .resumed _ _, .index _, _, two | .resumed _ _, .continuation, _, two => exact two.elim

/-! ## Live items and what covers them -/

/-- The completion that waits for its own stretch's cancellation. -/
def Behind (s : State) (key : UnitKey) : Prop := ∃ (p : UnitKey) (id : OccurrenceId), key = p.signalUnit 1 ∧ s.queuedSignals[p.signalUnit 0]? = some (.cancel id)

/-- The units that may run, now or after others that wait beside them. -/
def Live (s : State) : Item → Prop
  | .token key => ∃ token, s.queuedTokens[key]? = some token
  | .signal key => (∃ sig, s.queuedSignals[key]? = some sig) ∧ ¬ Behind s key
  | _ => False

/-- The boundary whose stretch the signal at `key` belongs to. A cancellation names its host only, so its boundary is read off the completion behind it. -/
inductive Stretch (s : State) (key : UnitKey) (id : ElementId) : Prop where
  | fire {item : ItemKey} {fired} : s.queuedSignals[key]? = some (.fire item fired) → item.occurrence.element = id → Stretch s key id
  | cancel {p : UnitKey} {host o flows writes rule} : key = p.signalUnit 0 → s.queuedSignals[key]? = some (.cancel host) → s.queuedSignals[p.signalUnit 1]? = some (.complete o (.flows flows) writes rule) → o.element = id → Stretch s key id
  | pass {o flows writes rule} : s.queuedSignals[key]? = some (.complete o (.flows flows) writes rule) → o.element = id → Stretch s key id

/-- That the walk of `unit` has reached what the item does next. -/
def Meets (program : Program) (s : State) (unit : WorkUnit) : Item → Prop
  | .token key => ∃ flow scope source, s.queuedTokens[key]? = some (.flow flow scope source) ∧ ∀ target, Targets program flow target → Shared program unit (.enters target)
  | .signal key => ∃ owner boundary, program.boundary? boundary.id = some (owner, boundary) ∧ Stretch s key boundary.id ∧ Shared program unit (.fires boundary)
  | _ => False

def Covers (program : Program) (s : State) (account : Account) (x : Item) : Prop := ∃ unit : WorkUnit, account = unit.account program ∧ Meets program s unit x

/-- No fan-out of a lineage orders its branches. -/
def Free (g : Lineage program) : Prop := ∀ x l, g x l → ∀ a ∈ l, ∀ p q, ¬ a.fan.ordered p q

/-- The completion `o` is of a boundary that interrupts `id`, and lies beside it. -/
structure Bears (program : Program) (id o : OccurrenceId) : Prop where
  hangs : ∃ owner boundary, program.boundary? o.element = some (owner, boundary) ∧ boundary.interrupting = true ∧ owner.header.id = id.element
  beside : o.scope = id.scope

/-- A stretch's completion waits behind its cancellation. -/
def Followed (program : Program) (s : State) : Prop := ∀ (k : UnitKey) (id : OccurrenceId), s.queuedSignals[k]? = some (.cancel id) → ∃ p : UnitKey, k = p.signalUnit 0 ∧ ∃ o flows writes rule, s.queuedSignals[p.signalUnit 1]? = some (.complete o (.flows flows) writes rule) ∧ Bears program id o

/-- A completion takes its boundary's flows. -/
def Drawn (program : Program) (s : State) : Prop := ∀ (k : UnitKey) o flows writes rule, s.queuedSignals[k]? = some (.complete o (.flows flows) writes rule) →
  ∃ owner boundary, program.boundary? o.element = some (owner, boundary) ∧ boundary.outgoing = flows

/-- What the queue says of its stretches. -/
structure Strung (program : Program) (s : State) : Prop where
  followed : Followed program s
  drawn : Drawn program s

/-- **The lineage of the case**: any two units that may run part at a fan-out's branches, none of them ordered. -/
structure Lined (program : Program) (s : State) (g : Lineage program) : Prop extends Strung program s where
  holds : Holds program (Live s) (Covers program s) g
  free : Free g

/-- What a step carries: the stretches, and any lineage there is. -/
def Passed (program : Program) (s t : State) : Prop :=
  Strung program t ∧ ∀ {g : Lineage program}, Holds program (Live s) (Covers program s) g → Free g → ∃ g', Holds program (Live t) (Covers program t) g' ∧ Free g'

/-! ## One step -/

theorem Behind.not_live {key : UnitKey} (behind : Behind s key) : ¬ Live s (.signal key) := fun live => live.2 behind

/-- A birth of the case: what a unit queues takes its whole lineage. -/
def birthOf (program : Program) (born : Item → Prop) (ext : Item → List (Branch program)) : Birth program Item := { born, keep := fun _ l => l.length, ext, rerooted := fun _ => False, roots := fun _ _ => False }

/-- **A step carries the lineage** where it takes its own unit from the queue, leaves the others as they are, and its births are reached by what reached it. -/
theorem carried {g : Lineage program} (holds : Holds program (Live s) (Covers program s) g) (free : Free g) {x : Item} {born : Item → Prop} {ext : Item → List (Branch program)}
    (live : Live s x) (gone : ¬ Live t x)
    (signals : ∀ (k : UnitKey) sig, t.queuedSignals[k]? = some sig → ¬ Behind t k → ¬ born (.signal k) → s.queuedSignals[k]? = some sig)
    (keeps : ∀ (k : UnitKey) sig, s.queuedSignals[k]? = some sig → .signal k ≠ x → t.queuedSignals[k]? = some sig)
    (tokens : ∀ (k : UnitKey) token, t.queuedTokens[k]? = some token → ¬ born (.token k) → s.queuedTokens[k]? = some token)
    (freed : ∀ (p : UnitKey) id, x = .signal (p.signalUnit 0) → s.queuedSignals[p.signalUnit 0]? = some (.cancel id) → born (.signal (p.signalUnit 1)))
    (descends : ∀ y, Live t y → born y → ∀ unit, Meets program s unit x → Meets program t unit y)
    (plain : ∀ y, ∀ a ∈ ext y, ∀ p q, ¬ a.fan.ordered p q)
    (siblings : ∀ y z, Live t y → Live t z → born y → born z → y ≠ z → ∀ lu : List (Branch program), ∃ a b, Parts (lu ++ ext y) (lu ++ ext z) a b ∧ Covers program t (a.against b) y ∧ Covers program t (b.against a) z) :
    ∃ g', Holds program (Live t) (Covers program t) g' ∧ Free g' := by
  have valid : (birthOf program born ext).Valid (Live s) (Live t) (Covers program s) (Covers program t) g x := by
    refine ⟨⟨live, gone⟩, fun y there ⟨_, old⟩ => ?_, fun y lu there _ is_ _ a _ b covered => ?_, Birth.provenance_whole _ fun _ _ _ => Nat.le_refl _, fun y z lu there there' _ _ one two other _ => ?_, fun _ _ no => no.elim, fun _ _ _ _ no => no.elim⟩
    · cases y with
      | token key =>
        obtain ⟨token, found⟩ := there
        have was := tokens _ _ found old
        refine ⟨⟨token, was⟩, fun A ⟨unit, same, flow, scope, source, at_, reached⟩ => ⟨unit, same, flow, scope, source, ?_, reached⟩⟩
        rw [was] at at_; rw [found]; exact at_
      | signal key =>
        obtain ⟨⟨sig, found⟩, clear⟩ := there
        have was := signals _ _ found clear old
        refine ⟨⟨⟨sig, was⟩, fun ⟨p, id, same, ahead⟩ => ?_⟩, fun A ⟨unit, same, owner, boundary, declared, stretch, reached⟩ => ⟨unit, same, owner, boundary, declared, ?_, reached⟩⟩
        · by_cases own : (.signal (p.signalUnit 0) : Item) = x
          · exact old (same ▸ freed p id own.symm ahead)
          · exact clear ⟨p, id, same, keeps _ _ ahead own⟩
        · have agree : t.queuedSignals[key]? = s.queuedSignals[key]? := found.trans was.symm
          cases stretch with
          | fire at_ named => exact .fire (agree.trans at_) named
          | cancel keyed at_ after named =>
            refine .cancel keyed (agree.trans at_) (keeps _ _ after fun own => ?_) named
            exact Behind.not_live ⟨_, _, rfl, keyed ▸ at_⟩ (own ▸ live)
          | pass at_ named => exact .pass (agree.trans at_) named
      | idle => exact there.elim
      | parked => exact there.elim
    · obtain ⟨unit, same, reached⟩ := covered
      exact ⟨unit, same, descends y there is_ unit reached⟩
    · obtain ⟨a, b, parts, covers⟩ := siblings y z there there' one two other lu
      exact ⟨a, b, by simpa [birthOf] using parts, covers⟩
  refine ⟨_, valid.carries holds, fun y l held a inside p q => ?_⟩
  rcases held with ⟨no, _⟩ | ⟨_, _, lu, was, rfl⟩ | ⟨_, _, was⟩
  · exact no.elim
  · rcases List.mem_append.mp inside with inside | inside
    · exact free _ _ was _ (List.mem_of_mem_take inside) p q
    · exact plain _ _ inside p q
  · exact free _ _ was _ inside p q

/-- What the queue and the program say of a boundary's flows (`Kernel.Admission.Flow.listReference`). -/
abbrev Listed (ctx : Ctx) : Prop := K5bBorn.Leaves ctx.program

/-- The item a job waits as. -/
def itemOf (job : Job) : Item :=
  match job.2.next with
  | .signal _ => .signal job.1
  | .token _ _ _ => .token job.1

theorem erased {m : TreeMap UnitKey Signal compare} {k : UnitKey} {sig : Signal} : (m.erase v)[k]? = some sig ↔ m[k]? = some sig ∧ k ≠ v := by
  rw [Std.ExtTreeMap.getElem?_erase]
  split
  · rename_i same; exact ⟨(nomatch ·), fun ⟨_, other⟩ => (other (Std.LawfulEqCmp.eq_of_compare same).symm).elim⟩
  · rename_i other; exact ⟨fun found => ⟨found, fun same => other (by rw [same]; exact Std.ReflCmp.compare_self)⟩, (·.1)⟩

theorem inserted {m : TreeMap UnitKey Signal compare} {k : UnitKey} {sig new : Signal} : (m.insert v new)[k]? = some sig ↔ k = v ∧ sig = new ∨ k ≠ v ∧ m[k]? = some sig := by
  rw [Std.ExtTreeMap.getElem?_insert]
  split
  · rename_i same
    have same := (Std.LawfulEqCmp.eq_of_compare same).symm
    exact ⟨fun found => .inl ⟨same, (Option.some.inj found).symm⟩, fun either => either.elim (fun ⟨_, new⟩ => new ▸ rfl) fun ⟨other, _⟩ => (other same).elim⟩
  · rename_i other
    have other : k ≠ v := fun same => other (by rw [same]; exact Std.ReflCmp.compare_self)
    exact ⟨fun found => .inr ⟨other, found⟩, fun either => either.elim (fun ⟨same, _⟩ => (other same).elim) (·.2)⟩

/-- **A removal frees its stretch's completion**: a cancellation, whether its host owned a scope occurrence or not. -/
theorem Strung.cancels (strung : Strung ctx.program s) {id : OccurrenceId} (queued : s.queuedSignals[v]? = some (.cancel id)) (live : Live s (.signal v))
    (signals : t.queuedSignals = s.queuedSignals.erase v) (tokens : ∀ (k : UnitKey) token, t.queuedTokens[k]? = some token → s.queuedTokens[k]? = some token) : Passed ctx.program s t := by
  obtain ⟨p, rfl, o, flows, writes, rule, after, _⟩ := strung.followed _ _ queued
  have at_ : ∀ {k : UnitKey} {sig}, t.queuedSignals[k]? = some sig ↔ s.queuedSignals[k]? = some sig ∧ k ≠ p.signalUnit 0 := by rw [signals]; exact erased
  have sides : p.signalUnit 1 ≠ p.signalUnit 0 := fun same => absurd (UnitKey.signalUnit_inj.mp same).2 (by decide)
  have carry : ∀ {g : Lineage ctx.program}, Holds ctx.program (Live s) (Covers ctx.program s) g → Free g → ∃ g', Holds ctx.program (Live t) (Covers ctx.program t) g' ∧ Free g' := fun holds free => carried (t := t) (born := (· = .signal (p.signalUnit 1))) (ext := fun _ => []) holds free live (fun ⟨⟨_, still⟩, _⟩ => (at_.mp still).2 rfl)
    (fun k sig found _ _ => (at_.mp found).1) (fun k sig found other => at_.mpr ⟨found, fun same => other (by rw [same])⟩) (fun k token found _ => tokens k token found)
    (fun q _ same _ => by rw [(UnitKey.signalUnit_inj.mp (Item.signal.inj same)).1])
    (fun y _ is_ unit reached => by
      subst is_
      obtain ⟨owner, boundary, declared, stretch, reached⟩ := reached
      refine ⟨owner, boundary, declared, ?_, reached⟩
      have after' := at_.mpr ⟨after, sides⟩
      cases stretch with
      | fire found _ => rw [queued] at found; cases found
      | cancel keyed _ there named => rw [← (UnitKey.signalUnit_inj.mp keyed).1, after] at there; cases there; exact .pass after' named
      | pass found _ => rw [queued] at found; cases found)
    (fun _ _ no => nomatch no) (fun y z _ _ one two other => (other (one.trans two.symm)).elim)
  refine ⟨⟨fun k id' found => ?_, fun k o flows writes rule found => strung.drawn k _ _ _ _ (at_.mp found).1⟩, carry⟩
  obtain ⟨found, other⟩ := at_.mp found
  obtain ⟨q, rfl, o', flows', writes', rule', then_, bears⟩ := strung.followed _ _ found
  exact ⟨q, rfl, o', flows', writes', rule', at_.mpr ⟨then_, fun same => absurd (UnitKey.signalUnit_inj.mp same).2 (by decide)⟩, bears⟩

/-- **A firing begets its stretch.** -/
theorem Strung.fires (wired : Wired ctx) (mixed : Mixed ctx s) (strung : Strung ctx.program s) {item : OpenItem} {fired : Fired} {host : OccurrenceId} {k : Kind} {o b : Occurrence} {flows : List FlowId} {type_ : String}
    (known : (Kind.fire item fired host).Known ctx v s) (heir : Heir ctx item host k o b flows type_ s) (live : Live s (.signal v)) (ran : (Kind.fire item fired host).next.run ctx v s = .ok t) : Passed ctx.program s t := by
  have queued : s.queuedSignals[v]? = some (.fire item.id fired) := known.site.queued
  have formed := mixed.placed.1
  have place : b.id.element = item.element := by
    obtain ⟨occurrence, inside, named, element, _⟩ := formed.owned.itemOccurrences _ (mem_itemList.mpr ⟨_, known.2.start.stands⟩)
    rw [heir.named, ← named, formed.owned.occurrenceElements _ inside, element]
  have bears : Bears ctx.program host b.id := by
    obtain ⟨owner, boundary, found, interrupts⟩ := known.1.found
    have hung : K5bDisarms.Hung host s item := ⟨known.2.start.stands, known.1.hangs⟩
    have lies : b.scope = host.scope := K5bDisarms.hung_scope formed hung (by rw [← heir.named]; exact heir.reserved)
    have keyed := formed.owned.occurrenceKeys _ (mem_occurrenceList.mpr ⟨_, heir.reserved⟩)
    exact ⟨⟨owner, boundary, place ▸ found, interrupts, (owner_host wired formed known.2.start.stands known.1.site found).1⟩, keyed.trans lies⟩
  have fresh := fun i => (childless mixed known.unseeded known.site.unrun i).2.2
  have sides : v.signalUnit 1 ≠ v.signalUnit 0 := fun same => absurd (UnitKey.signalUnit_inj.mp same).2 (by decide)
  have at_ : ∀ {k : UnitKey} {sig}, t.queuedSignals[k]? = some sig ↔ k = v.signalUnit 1 ∧ sig = passes b flows ∨ k ≠ v.signalUnit 1 ∧ (k = v.signalUnit 0 ∧ sig = .cancel host ∨ k ≠ v.signalUnit 0 ∧ s.queuedSignals[k]? = some sig ∧ k ≠ v) := by
    intro k sig
    rw [fire_signals wired known heir ran]
    simp only [inserted, erased]
  have one : t.queuedSignals[v.signalUnit 0]? = some (.cancel host) := at_.mpr (.inr ⟨sides.symm, .inl ⟨rfl, rfl⟩⟩)
  have two : t.queuedSignals[v.signalUnit 1]? = some (passes b flows) := at_.mpr (.inl ⟨rfl, rfl⟩)
  have stays : ∀ (k : UnitKey) sig, s.queuedSignals[k]? = some sig → k ≠ v → t.queuedSignals[k]? = some sig := fun k sig found other =>
    at_.mpr (.inr ⟨fun same => (by rw [same, fresh] at found; cases found), .inr ⟨fun same => (by rw [same, fresh] at found; cases found), found, other⟩⟩)
  have own := fun i => K5bStands.signalUnit_ne v i
  have carry : ∀ {g : Lineage ctx.program}, Holds ctx.program (Live s) (Covers ctx.program s) g → Free g → ∃ g', Holds ctx.program (Live t) (Covers ctx.program t) g' ∧ Free g' := fun holds free => carried (t := t) (born := (· = .signal (v.signalUnit 0))) (ext := fun _ => []) holds free live
    (fun ⟨⟨_, still⟩, _⟩ => by
      rcases at_.mp still with ⟨same, _⟩ | ⟨_, ⟨same, _⟩ | ⟨_, _, no⟩⟩
      · exact own 1 same.symm
      · exact own 0 same.symm
      · exact no rfl)
    (fun k sig found clear old => by
      rcases at_.mp found with ⟨same, _⟩ | ⟨_, ⟨same, _⟩ | ⟨_, was, _⟩⟩
      · exact (clear ⟨v, host, same, one⟩).elim
      · exact (old (by rw [same])).elim
      · exact was)
    (fun k sig found other => stays k sig found fun same => other (by rw [same]))
    (fun k token found _ => by rw [← (K5bFired.fire_leaves wired known.1 known.2.start ran).2.2.2.2]; exact found)
    (fun p _ same found => by rw [← Item.signal.inj same, queued] at found; cases found)
    (fun y _ is_ unit reached => by
      subst is_
      obtain ⟨owner, boundary, declared, stretch, reached⟩ := reached
      refine ⟨owner, boundary, declared, ?_, reached⟩
      cases stretch with
      | fire found named => rw [queued] at found; cases found; exact .cancel rfl one two (heir.named ▸ named)
      | cancel _ found _ _ => rw [queued] at found; cases found
      | pass found _ => rw [queued] at found; cases found)
    (fun _ _ no => nomatch no) (fun y z _ _ one two other => (other (one.trans two.symm)).elim)
  refine ⟨⟨fun k id' found => ?_, fun k o' flows' writes rule found => ?_⟩, carry⟩
  · rcases at_.mp found with ⟨_, no⟩ | ⟨_, ⟨rfl, same⟩ | ⟨_, was, other⟩⟩
    · cases no
    · cases same; exact ⟨v, rfl, _, _, _, _, two, bears⟩
    · obtain ⟨q, rfl, o', flows', writes', rule', then_, bears⟩ := strung.followed _ _ was
      refine ⟨q, rfl, o', flows', writes', rule', stays _ _ then_ fun same => ?_, bears⟩
      rw [same, queued] at then_; cases then_
  · rcases at_.mp found with ⟨_, same⟩ | ⟨_, ⟨_, no⟩ | ⟨_, was, _⟩⟩
    · cases same
      obtain ⟨owner, boundary, declared, leads⟩ := heir.leads
      exact ⟨owner, boundary, place ▸ declared, leads⟩
    · cases no
    · exact strung.drawn k _ _ _ _ was

/-- A boundary's split as a fan-out, by what a birth asks of it. -/
theorem boundary_fan (listed : Listed ctx) {source : ElementId} (alien : ctx.program.element? source = none) {owner : Element} {boundary : Boundary} (declared : ctx.program.boundary? source = some (owner, boundary)) :
    ∃ fan : FanOut ctx.program, (∀ flow ∈ boundary.outgoing, fan.tags (.flow flow)) ∧ (∀ p q, ¬ fan.ordered p q) ∧
      ∀ flow tag, ∃ unit : WorkUnit, fan.arm (.flow flow) tag = unit.account ctx.program ∧ ∀ target, Targets ctx.program flow target → Shared ctx.program unit (.enters target) := by
  obtain ⟨closing, closes⟩ := K5bBorn.closing_exists ctx.program source
  exact ⟨splitFan ctx.program source closing (.inl alien) closes (K5bBorn.boundary_resolved listed alien), fun flow inside => .inr ⟨alien, owner, boundary, declared, inside⟩, fun _ _ no => no,
    fun flow _ => ⟨_, rfl, fun target lands => .start ⟨target, lands, rfl⟩⟩⟩

/-- **A completion begets its boundary's branches**, which part at the boundary's split. -/
theorem Strung.passes (wired : Wired ctx) (whole : Whole ctx s) (listed : Listed ctx) (ordered : ctx.program.options.branchSchedule = .orderInvariant) (strung : Strung ctx.program s) {o : Occurrence} {flows : List FlowId} {type_ : String}
    (known : (Kind.pass o flows type_).Known ctx v s) (live : Live s (.signal v)) (ran : (Kind.pass o flows type_).next.run ctx v s = .ok t) : Passed ctx.program s t := by
  have queued : s.queuedSignals[v]? = some (K5bPasses.passes o flows) := known.start.site.queued
  have same : Feature.Flow.queued ctx false flows = flows := by unfold Feature.Flow.queued; rw [ordered]
  have signals := (K5bSolo.pass_shape wired known.unseeded known.passer known.start ran).2.1
  obtain ⟨waits, -, -, stand⟩ := K5bBorn.pass_waits wired whole known ran
  rw [same] at waits stand
  obtain ⟨owner, boundary, declared, leads⟩ := strung.drawn _ _ _ _ _ queued
  have keyed : o.id.element = o.element := whole.mixed.placed.1.owned.occurrenceElements _ (mem_occurrenceList.mpr ⟨_, known.start.record⟩)
  rw [keyed] at declared
  have at_ : ∀ {k : UnitKey} {sig}, t.queuedSignals[k]? = some sig ↔ s.queuedSignals[k]? = some sig ∧ k ≠ v := by rw [signals]; exact erased
  obtain ⟨fan, tags, unordered, arms⟩ := boundary_fan listed known.passer.alien declared
  have tagged : ∀ {i flow}, flows[i]? = some flow → fan.tags (.flow flow) := fun at_i => tags _ (leads ▸ List.mem_of_getElem? at_i)
  have born : ∀ {y : Item}, (∃ i, i < flows.length ∧ y = .token (v.tokenUnit i)) → ∃ i flow, y = .token (v.tokenUnit i) ∧ flows[i]? = some flow ∧
      t.queuedTokens[v.tokenUnit i]? = some (.flow flow o.scope (Feature.Flow.leaveSource (K5bPasses.entered o))) := fun ⟨i, short, is_⟩ => by
    have at_i := List.getElem?_eq_getElem short
    obtain ⟨token, there⟩ := stand i _ at_i
    rcases waits _ _ there with ⟨j, flow, at_j, keyed, rfl⟩ | ⟨_, no⟩
    · cases (UnitKey.tokenUnit_inj.mp keyed).2; exact ⟨i, flow, is_, at_j, there⟩
    · exact (no i rfl).elim
  have carry : ∀ {g : Lineage ctx.program}, Holds ctx.program (Live s) (Covers ctx.program s) g → Free g → ∃ g', Holds ctx.program (Live t) (Covers ctx.program t) g' ∧ Free g' := fun holds free => carried (t := t) (born := fun y => ∃ i, i < flows.length ∧ y = .token (v.tokenUnit i)) (ext := K5bBorn.branchOf fan v t) holds free live (fun ⟨⟨_, still⟩, _⟩ => (at_.mp still).2 rfl)
    (fun k sig found _ _ => (at_.mp found).1) (fun k sig found other => at_.mpr ⟨found, fun same => other (by rw [same])⟩)
    (fun k token found old => by
      rcases waits _ _ found with ⟨i, flow, at_i, rfl, _⟩ | ⟨was, _⟩
      · exact (old ⟨i, (List.getElem?_eq_some_iff.mp at_i).1, rfl⟩).elim
      · exact was)
    (fun p _ is_ found => by rw [← Item.signal.inj is_, queued] at found; cases found)
    (fun y _ is_ unit reached => by
      obtain ⟨i, flow, rfl, at_i, there⟩ := born is_
      obtain ⟨owner', boundary', declared', stretch, reached⟩ := reached
      have named : boundary'.id = o.element := by
        cases stretch with
        | fire found _ => rw [queued] at found; cases found
        | cancel _ found _ _ => rw [queued] at found; cases found
        | pass found named => rw [queued] at found; cases found; exact named.symm.trans keyed
      rw [named, declared] at declared'; cases declared'
      exact ⟨flow, _, _, there, fun target lands => .fires reached (leads ▸ List.mem_of_getElem? at_i) lands⟩)
    (fun y a inside p q => by rw [K5bBorn.branchOf_fan inside]; exact unordered p q)
    (fun y z _ _ one two other lu => by
      obtain ⟨i, flow, rfl, at_i, there⟩ := born one
      obtain ⟨j, flow', rfl, at_j, there'⟩ := born two
      have differ : flow ≠ flow' := fun same => by
        subst same
        have once : flows.Nodup := leads ▸ listed.once _ _ _ declared
        exact other (by rw [(List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp at_i).1 once).mp (at_i.trans at_j.symm)])
      refine ⟨⟨fan, v, .flow flow, tagged at_i⟩, ⟨fan, v, .flow flow', tagged at_j⟩, ⟨⟨rfl, rfl, fun same => differ (Tag.flow.inj same)⟩, lu, ⟨[], ?_⟩, [], ?_⟩, ?_, ?_⟩
      · simp only [K5bBorn.branchOf, there]; exact congrArg (lu ++ ·) (dite_eq_left (tagged at_i))
      · simp only [K5bBorn.branchOf, there']; exact congrArg (lu ++ ·) (dite_eq_left (tagged at_j))
      · obtain ⟨unit, same, reached⟩ := arms flow (.flow flow'); exact ⟨unit, same, flow, _, _, there, reached⟩
      · obtain ⟨unit, same, reached⟩ := arms flow' (.flow flow); exact ⟨unit, same, flow', _, _, there', reached⟩)
  refine ⟨⟨fun k id found => ?_, fun k _ _ _ _ found => strung.drawn k _ _ _ _ (at_.mp found).1⟩, carry⟩
  obtain ⟨found, other⟩ := at_.mp found
  obtain ⟨q, rfl, o', flows', writes', rule', then_, bears⟩ := strung.followed _ _ found
  exact ⟨q, rfl, o', flows', writes', rule', at_.mpr ⟨then_, fun same => live.2 ⟨q, id, same.symm, found⟩⟩, bears⟩

/-- An arrival begets nothing. -/
theorem Strung.enters (wired : Wired ctx) (strung : Strung ctx.program s) {flow : FlowId} {scope : ScopeOccurrenceId} {source : Option FlowSource} {task : ElementId} {header : Header} {payload : ActivityPayload} {work : UserWork} {type_ : String}
    (known : (Kind.enter flow scope source task header payload work type_).Known ctx v s) (ran : (Kind.enter flow scope source task header payload work type_).next.run ctx v s = .ok t) : Passed ctx.program s t := by
  have signals := enter_signals wired known ran
  have tokens := (K5bArrived.arrive_leaves wired known.plain known.typed known.target known.unmarked known.unseeded known.start ran).2.2.2.1
  have at_ : ∀ {k : UnitKey} {token}, t.queuedTokens[k]? = some token → s.queuedTokens[k]? = some token ∧ k ≠ v := fun {k token} found => by
    rw [tokens, Std.ExtTreeMap.getElem?_erase] at found
    split at found
    · cases found
    · rename_i other; exact ⟨found, fun same => other (by rw [same]; exact Std.ReflCmp.compare_self)⟩
  have carry : ∀ {g : Lineage ctx.program}, Holds ctx.program (Live s) (Covers ctx.program s) g → Free g → ∃ g', Holds ctx.program (Live t) (Covers ctx.program t) g' ∧ Free g' := fun holds free => carried (t := t) (x := .token v) (born := fun _ => False) (ext := fun _ => []) holds free ⟨_, known.start.site.queued⟩ (fun ⟨_, still⟩ => (at_ still).2 rfl)
    (fun k sig found _ _ => signals ▸ found) (fun k sig found _ => signals ▸ found) (fun k token found _ => (at_ found).1) (fun _ _ same => nomatch same) (fun _ _ no => no.elim) (fun _ _ no => nomatch no) (fun _ _ _ _ no => no.elim)
  exact ⟨⟨fun k id found => signals ▸ strung.followed k id (signals ▸ found), fun k _ _ _ _ found => strung.drawn k _ _ _ _ (signals ▸ found)⟩, carry⟩

/-- **Whatever is due keeps the stretches and the lineage of the case.** `live`: a due unit waits behind no cancellation of its own stretch. -/
theorem Strung.next (wired : Wired ctx) (asked : Asked ctx.program) (listed : Listed ctx) (inv : Inv ctx jobs s) (strung : Strung ctx.program s) {c : Job} (inside : c ∈ jobs) (known : c.2.Known ctx c.1 s) (live : Live s (itemOf c))
    (ran : c.2.next.run ctx c.1 s = .ok t) : Passed ctx.program s t := by
  cases inv.shaped c inside with
  | fire heir => exact strung.fires wired inv.whole.mixed known heir live ran
  | cancel => exact strung.cancels (id := _) known.site.queued live (cancel_signals wired known ran) (K5bCancels.removal_shrinks wired known.unseeded known.ending (Kind.CancelKnown.site known) ran).1
  | bare => exact strung.cancels (id := _) known.site.queued live (bare_signals wired known ran) fun k token found => (K5bBared.bare_leaves wired known.unseeded known.baring (Kind.BareKnown.site known) ran).2.2.1 ▸ found
  | pass => exact strung.passes wired inv.whole listed asked.ordered known live ran
  | enter => exact strung.enters wired known ran

theorem Lined.next (wired : Wired ctx) (asked : Asked ctx.program) (listed : Listed ctx) (inv : Inv ctx jobs s) {g : Lineage ctx.program} (lined : Lined ctx.program s g) {c : Job} (inside : c ∈ jobs) (known : c.2.Known ctx c.1 s) (live : Live s (itemOf c))
    (ran : c.2.next.run ctx c.1 s = .ok t) : ∃ g', Lined ctx.program t g' :=
  have ⟨strung, carry⟩ := lined.toStrung.next wired asked listed inv inside known live ran
  have ⟨g', holds, free⟩ := carry lined.holds lined.free
  ⟨g', strung, holds, free⟩

end K5bLines
