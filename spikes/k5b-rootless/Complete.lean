module

public import Kernel.Proofs.Concurrency.EqualEffect

/-! Scratch (K5b rootless calibration, D3): the one `Wrote` case an unabsorbed `complete` signal needs. Its unit completes
an occurrence a unit before it opened (a reservation a subscription's resume fired, `Hooks.boundaryFire`), so the record it
writes carries no issue of its own and no case of `Wrote` covers it. `Wrote'` is `Wrote` with that case; `wrote_unread'` and
`wrote_unwritten'` are the two disjointness lemmas over it, their old cases copied, the new ones closed by what the case
carries: the record stands (so no fresh unit owns it), nothing waits on the occurrence (so no unit takes its item), it owns no
scope (so it names no place), its completion is queued once, and the unit places its work in the occurrence's scope. -/

@[expose] public section

namespace K5bRootless.Complete

open Kernel Kernel.Laws.State Kernel.Proofs.Concurrency.Bridge Kernel.Proofs.Concurrency.Equal
open Kernel.Laws.Flow (Thing Use Contends)

/-- `sig` completes the occurrence `o`. -/
def Completes (sig : Signal) (o : OccurrenceId) : Prop := ∃ leave outputs rule, sig = .complete o leave outputs rule

/-- What a completion of `o` writes of its record. -/
inductive Ends (o : OccurrenceId) : Cell → Prop where
  | record : Ends o (.record o)
  | itemOrdinal : Ends o (.itemOrdinal o)
  | endRaised : Ends o (.endRaised o)
  | owners : Ends o (.owners o)

theorem ends_unowned {program : Program} {s : State} (formed : WellFormed program s) {w : UnitKey} (untabled : Untabled w s)
    {o : OccurrenceId} {record : Occurrence} (found : s.occurrenceMap[o]? = some record) {c : Cell} (ends : Ends o c) : ¬ Owns w c := by
  have none_ := record_untabled formed untabled found
  intro owned
  cases ends with
  | record => cases owned with | record own => exact none_ own
  | itemOrdinal => cases owned with | itemOrdinal own => exact none_ own
  | endRaised => cases owned with | endRaised own => exact none_ own
  | owners => cases owned with | owners own => exact none_ own

theorem ends_unplaced {s : State} {o : OccurrenceId} (unowning : ∀ (x : ScopeOccurrenceId) (entry : ScopeOccurrence), s.scopeMap[x]? = some entry → entry.occurrence ≠ some o)
    {τ : ScopeOccurrenceId} {c : Cell} (ends : Ends o c) : ¬ Placed s τ c := by
  intro placed
  cases ends with
  | record => cases placed with | owner _ found owned => exact unowning _ _ found owned
  | _ => cases placed

theorem ends_unheld {s : State} {o : OccurrenceId} (waits : ∀ (key : ItemKey) item, s.openItems[key]? = some item → key.occurrence ≠ o)
    {item : OpenItem} {occurrence : Occurrence} (stands : s.openItems[item.id]? = some item) {c : Cell} (held : Held s item occurrence c) (ends : Ends o c) : False := by
  cases ends <;> cases held <;> exact waits _ _ stands rfl

theorem ends_cleared {s : State} {o : OccurrenceId} (unowning : ∀ (x : ScopeOccurrenceId) (entry : ScopeOccurrence), s.scopeMap[x]? = some entry → entry.occurrence ≠ some o)
    {base : ScopeOccurrenceId} {c : Cell} (clears : Clears base s c) (ends : Ends o c) : Above o.scope base := by
  cases ends with
  | record => cases clears with | record within _ => exact above_of within
  | itemOrdinal => cases clears with | itemOrdinal within _ => exact above_of within
  | endRaised => cases clears with | endRaised within _ => exact above_of within
  | owners => cases clears with | owners _ found at_ => exact (unowning _ _ found at_).elim

inductive Wrote' (program : Program) (unit : UnitKey) (s : State) (effect : Effect) : Cell → Prop where
  | own {c} : Owns unit c → Wrote' program unit s effect c
  | binding {base scope name} : base ∈ s.scopeMap → Above base scope → effect.writes (scope, name) → Wrote' program unit s effect (.binding scope name)
  | opened {item : OpenItem} {p} : Of unit item.id.occurrence.ordinal → Addressed program item → (∃ id, HangsOn program item id ∧ effect.opens (.subscriptions id)) →
      p item = true → Wrote' program unit s effect (.itemsWhere p)
  | taken {item occurrence c} : Takes program s effect item occurrence → ¬ c.Scan → Held s item occurrence c → Wrote' program unit s effect c
  | closed {item occurrence p} : Takes program s effect item occurrence → p item = true → Wrote' program unit s effect (.itemsWhere p)
  | removed {base c} : Reaches program s effect base → c ≠ .idled s.issuing → c ≠ .parkedBy s.issuing → Clears base s c → Wrote' program unit s effect c
  /-- The instance's status and failure, which only a removal of everything writes (`Step.endInstance`). -/
  | ended {c removed place} : effect.removes removed → (∀ place : Place, place.scope ∈ s.scopeMap → removed place) → effect.places place →
      place.scope ∈ s.scopeMap → c = .status ∨ c = .failure → Wrote' program unit s effect c
  /-- A queued completion of an occurrence a unit before it opened and nothing waits on any more: what its record holds. -/
  | completed {o : OccurrenceId} {record : Occurrence} {sig : Signal} {c} : s.occurrenceMap[o]? = some record →
      s.queuedSignals[unit]? = some sig → Completes sig o → (∀ k sig', s.queuedSignals[k]? = some sig' → Completes sig' o → k = unit) →
      (∀ (key : ItemKey) item, s.openItems[key]? = some item → key.occurrence ≠ o) →
      (∀ (x : ScopeOccurrenceId) (entry : ScopeOccurrence), s.scopeMap[x]? = some entry → entry.occurrence ≠ some o) →
      (∃ place, effect.places place ∧ place.scope = o.scope) → Ends o c → Wrote' program unit s effect c

theorem wrote_unread' {program : Program} {s : State} (formed : WellFormed program s) (idle : s.issuing = .ofRoot .seed) {u v : UnitKey}
    (unrelated : Unrelated u v) (freshU : s.transitions.contains u = false ∧ u ≠ .ofRoot .seed)
    (freshV : s.transitions.contains v = false ∧ v ≠ .ofRoot .seed) {own other : Effect} {F G : Kernel.Proofs.Concurrency.Equal.Footprint}
    (footprint : ∀ cell, ¬ (own.writes cell ∧ other.reads cell))
    (handling : ∀ used, other.uses used → ¬ Contends used own.toHandling)
    (withdraws : ∀ removed place, ¬ (own.removes removed ∧ other.places place ∧ removed place))
    (withdraws' : ∀ removed place, ¬ (other.removes removed ∧ own.places place ∧ removed place))
    (besideV : (∃ base, Reaches program s own base) → Beside program v s other G) (besideU : (∃ base, Reaches program s other base) → Beside program u s own F)
    (called : (∃ base, Reaches program s own base) → (∃ base, Reaches program s other base) → CalledOnce s)
    {c : Cell} (shared : c ≠ .running) (reads : G.reads c) (wrote : Wrote' program u s own c) (read : Read program v s other c) : False := by
  have newU := untabled_of formed idle freshU.1 freshU.2
  have newV := untabled_of formed idle freshV.1 freshV.2
  cases wrote with
  | own owned =>
    cases read with
    | own owned' => exact shared (owns_apart unrelated owned owned')
    | clock => cases owned
    | handledError => cases owned
    | placed _ stands placed => exact placed_unowned formed newU stands placed owned
    | binding stands above _ => exact above_unowned formed newU stands above (.inr (.inl ⟨_, rfl⟩)) owned
    | scanned => cases owned
    | held takes held => exact held_unowned formed takes newU held owned
    | removing reaches _ _ _ clears =>
      have beside := besideU ⟨_, reaches⟩
      refine clears_unowned formed idle freshU clears shared (fun token queued => ?_) owned
      obtain ⟨place, places, same⟩ := beside.seat token queued
      exact same ▸ beside_clear beside withdraws' reaches places
    | ended _ _ _ _ is => rcases is with rfl | rfl <;> cases owned
  | binding stands above writes =>
    cases read with
    | own owned' => exact above_unowned formed newV stands above (.inr (.inl ⟨_, rfl⟩)) owned'
    | placed _ _ placed => cases placed
    | binding _ _ reads => exact footprint _ ⟨writes, reads⟩
    | held _ held => cases held
    | removing reaches _ _ _ clears =>
      have beside := besideU ⟨_, reaches⟩
      obtain ⟨place, places, above⟩ := beside.named _ (.inr writes)
      cases clears with
      | binding _ inside _ => exact beside_clear beside withdraws' reaches places ((above_of_below inside).trans above)
    | ended _ _ _ _ is => rcases is with h | h <;> cases h
  | opened anchored addressed opens hit =>
    obtain ⟨id, hangs, opens⟩ := opens
    cases read with
    | own owned' => cases owned'
    | placed _ _ placed => cases placed
    | scanned covers =>
      obtain ⟨used, uses, thing, unnamed⟩ := covers _ hit addressed id hangs
      exact handling used uses (.inr ⟨unnamed, .inl (thing ▸ opens)⟩)
    | held takes held => exact record_untabled formed newU takes.record (held_scan held hit ▸ anchored)
    | removing _ keyed => exact keyed trivial
    | ended _ _ _ _ is => rcases is with h | h <;> cases h
  | taken takes keyed held =>
    cases read with
    | own owned' => exact held_unowned formed takes newV held owned'
    | clock => cases held
    | handledError => cases held
    | placed _ _ placed => exact held_unplaced takes held placed
    | binding => cases held
    | scanned => exact keyed trivial
    | held takes' held' => exact held_apart formed handling takes takes' held held'
    | removing reaches _ _ _ clears =>
      obtain ⟨place, places, same⟩ := takes.placed
      exact beside_clear (besideU ⟨_, reaches⟩) withdraws' reaches places (same ▸ clears_held formed takes clears held)
    | ended _ _ _ _ is => rcases is with rfl | rfl <;> cases held
  | closed takes hit =>
    cases read with
    | own owned' => cases owned'
    | placed _ _ placed => cases placed
    | scanned covers =>
      obtain ⟨id, hangs, taken⟩ := takes.hangs
      obtain ⟨used, uses, thing, _⟩ := covers _ hit takes.addressed id hangs
      exact handling used uses (.inl ⟨_, taken, thing.symm, .inl rfl⟩)
    | held takes' held =>
      have one := takes'.alone _ _ takes.stands (held_scan held hit)
      obtain rfl := Option.some.inj (takes.stands.symm.trans (one ▸ takes'.stands))
      exact held_apart formed handling takes takes' .item .item
    | removing _ keyed => exact keyed trivial
    | ended _ _ _ _ is => rcases is with h | h <;> cases h
  | removed reaches idled reported clears =>
    have beside := besideV ⟨_, reaches⟩
    cases read with
    | own owned =>
      refine clears_unowned formed idle freshV clears shared (fun token queued => ?_) owned
      obtain ⟨place, places, same⟩ := beside.seat token queued
      exact same ▸ beside_clear beside withdraws reaches places
    | clock => cases clears
    | handledError => cases clears
    | placed places _ placed => exact beside_clear beside withdraws reaches places (clears_unplaced formed clears placed)
    | binding _ _ names =>
      obtain ⟨place, places, above⟩ := beside.named _ (.inl names)
      cases clears with
      | binding _ inside _ => exact beside_clear beside withdraws reaches places ((above_of_below inside).trans above)
    | scanned =>
      cases clears with
      | itemsWhere within found hit =>
        obtain ⟨place, places, same⟩ := beside.seen _ _ _ reads found hit
        exact beside_clear beside withdraws reaches places (same ▸ above_of within)
    | held takes held =>
      obtain ⟨place, places, same⟩ := takes.placed
      exact beside_clear beside withdraws reaches places (same ▸ clears_held formed takes clears held)
    | removing reaches' keyed _ _ clears' =>
      exact clears_apart formed (called ⟨_, reaches⟩ ⟨_, reaches'⟩) (removals_apart (besideU ⟨_, reaches'⟩) beside withdraws withdraws' reaches reaches') shared idled reported keyed clears clears'
    | ended _ _ _ _ is => rcases is with rfl | rfl <;> cases clears
  | ended removes all places stands is =>
    cases read with
    | own owned' => rcases is with rfl | rfl <;> cases owned'
    | clock => rcases is with h | h <;> cases h
    | handledError => rcases is with h | h <;> cases h
    | placed _ _ placed => rcases is with rfl | rfl <;> cases placed
    | binding => rcases is with h | h <;> cases h
    | scanned => rcases is with h | h <;> cases h
    | held _ held => rcases is with rfl | rfl <;> cases held
    | removing _ _ _ _ clears => rcases is with rfl | rfl <;> cases clears
    | ended removes' all' _ _ _ => exact withdraws' _ _ ⟨removes', places, all' _ stands⟩
  | completed found _ _ _ waits unowning placed ends =>
    cases read with
    | own owned' => exact ends_unowned formed newV found ends owned'
    | placed _ _ placed => exact ends_unplaced unowning ends placed
    | held takes held => exact ends_unheld waits takes.stands held ends
    | removing reaches _ _ _ clears =>
      obtain ⟨place, places, same⟩ := placed
      exact beside_clear (besideU ⟨_, reaches⟩) withdraws' reaches places (same ▸ ends_cleared unowning clears ends)
    | ended _ _ _ _ is => rcases is with rfl | rfl <;> cases ends
    | _ => cases ends


theorem wrote_unwritten' {program : Program} {s : State} (formed : WellFormed program s) (idle : s.issuing = .ofRoot .seed) {u v : UnitKey}
    (unrelated : Unrelated u v) (freshU : s.transitions.contains u = false ∧ u ≠ .ofRoot .seed)
    (freshV : s.transitions.contains v = false ∧ v ≠ .ofRoot .seed) {own other : Effect} {F G : Kernel.Proofs.Concurrency.Equal.Footprint}
    (footprint : ∀ cell, ¬ (own.writes cell ∧ other.writes cell)) (handling : ∀ used, other.uses used → ¬ Contends used own.toHandling)
    (withdraws : ∀ removed place, ¬ (own.removes removed ∧ other.places place ∧ removed place))
    (withdraws' : ∀ removed place, ¬ (other.removes removed ∧ own.places place ∧ removed place))
    (besideV : (∃ base, Reaches program s own base) → Beside program v s other G) (besideU : (∃ base, Reaches program s other base) → Beside program u s own F)
    (called : (∃ base, Reaches program s own base) → (∃ base, Reaches program s other base) → CalledOnce s)
    {c : Cell} (shared : c ≠ .running) (keyed : ¬ c.Scan) (wrote : Wrote' program u s own c) (wrote' : Wrote' program v s other c) : False := by
  have newU := untabled_of formed idle freshU.1 freshU.2
  have newV := untabled_of formed idle freshV.1 freshV.2
  cases wrote with
  | own owned =>
    cases wrote' with
    | own owned' => exact shared (owns_apart unrelated owned owned')
    | binding stands above _ => exact above_unowned formed newU stands above (.inr (.inl ⟨_, rfl⟩)) owned
    | opened | closed => cases owned
    | completed found _ _ _ _ _ _ ends => exact ends_unowned formed newU found ends owned
    | taken takes _ held => exact held_unowned formed takes newU held owned
    | removed reaches _ _ clears =>
      have beside := besideU ⟨_, reaches⟩
      refine clears_unowned formed idle freshU clears shared (fun token queued => ?_) owned
      obtain ⟨place, places, same⟩ := beside.seat token queued
      exact same ▸ beside_clear beside withdraws' reaches places
    | ended _ _ _ _ is => rcases is with rfl | rfl <;> cases owned
  | binding stands above writes =>
    cases wrote' with
    | own owned' => exact above_unowned formed newV stands above (.inr (.inl ⟨_, rfl⟩)) owned'
    | binding _ _ writes' => exact footprint _ ⟨writes, writes'⟩
    | taken _ _ held => cases held
    | completed _ _ _ _ _ _ _ ends => cases ends
    | removed reaches _ _ clears =>
      have beside := besideU ⟨_, reaches⟩
      obtain ⟨place, places, above⟩ := beside.named _ (.inr writes)
      cases clears with
      | binding _ inside _ => exact beside_clear beside withdraws' reaches places ((above_of_below inside).trans above)
    | ended _ _ _ _ is => rcases is with h | h <;> cases h
  | opened | closed => exact keyed trivial
  | taken takes _ held =>
    cases wrote' with
    | own owned' => exact held_unowned formed takes newV held owned'
    | binding => cases held
    | opened | closed => exact keyed trivial
    | taken takes' _ held' => exact held_apart formed handling takes takes' held held'
    | completed _ _ _ _ waits _ _ ends => exact ends_unheld waits takes.stands held ends
    | removed reaches _ _ clears =>
      obtain ⟨place, places, same⟩ := takes.placed
      exact beside_clear (besideU ⟨_, reaches⟩) withdraws' reaches places (same ▸ clears_held formed takes clears held)
    | ended _ _ _ _ is => rcases is with rfl | rfl <;> cases held
  | removed reaches idled reported clears =>
    have beside := besideV ⟨_, reaches⟩
    cases wrote' with
    | own owned =>
      refine clears_unowned formed idle freshV clears shared (fun token queued => ?_) owned
      obtain ⟨place, places, same⟩ := beside.seat token queued
      exact same ▸ beside_clear beside withdraws reaches places
    | binding _ _ writes =>
      obtain ⟨place, places, above⟩ := beside.named _ (.inr writes)
      cases clears with
      | binding _ inside _ => exact beside_clear beside withdraws reaches places ((above_of_below inside).trans above)
    | opened | closed => exact keyed trivial
    | taken takes _ held =>
      obtain ⟨place, places, same⟩ := takes.placed
      exact beside_clear beside withdraws reaches places (same ▸ clears_held formed takes clears held)
    | removed reaches' _ _ clears' =>
      exact clears_apart formed (called ⟨_, reaches⟩ ⟨_, reaches'⟩) (removals_apart (besideU ⟨_, reaches'⟩) beside withdraws withdraws' reaches reaches') shared idled reported keyed clears clears'
    | ended _ _ _ _ is => rcases is with rfl | rfl <;> cases clears
    | completed _ _ _ _ _ unowning placed ends =>
      obtain ⟨place, places, same⟩ := placed
      exact beside_clear beside withdraws reaches places (same ▸ ends_cleared unowning clears ends)
  | ended removes all places stands is =>
    cases wrote' with
    | own owned' => rcases is with rfl | rfl <;> cases owned'
    | binding => rcases is with h | h <;> cases h
    | opened | closed => exact keyed trivial
    | taken _ _ held => rcases is with rfl | rfl <;> cases held
    | removed _ _ _ clears => rcases is with rfl | rfl <;> cases clears
    | ended removes' all' _ _ _ => exact withdraws' _ _ ⟨removes', places, all' _ stands⟩
    | completed _ _ _ _ _ _ _ ends => rcases is with rfl | rfl <;> cases ends
  | completed found queued completes sole waits unowning placed ends =>
    cases wrote' with
    | own owned' => exact ends_unowned formed newV found ends owned'
    | taken takes _ held => exact ends_unheld waits takes.stands held ends
    | removed reaches _ _ clears =>
      obtain ⟨place, places, same⟩ := placed
      exact beside_clear (besideU ⟨_, reaches⟩) withdraws' reaches places (same ▸ ends_cleared unowning clears ends)
    | ended _ _ _ _ is => rcases is with rfl | rfl <;> cases ends
    | completed _ queued' completes' _ _ _ _ ends' => cases ends <;> cases ends' <;> exact unrelated.1 (sole _ _ queued' completes').symm
    | _ => cases ends

end K5bRootless.Complete

#print axioms K5bRootless.Complete.wrote_unread'
#print axioms K5bRootless.Complete.wrote_unwritten'
