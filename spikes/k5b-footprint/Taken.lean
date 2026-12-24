module

public import Signalled
import all Signalled
import all Kernel.State

/-! # Spike (K5b, repricing): what a signal's unit tells once its signal is taken, it tells at its start

Taking a signal moves no cell but the unit's own, so what an effect tells of the state the signal's work runs in it tells of the state the unit
starts in. `Unit.lean` had this for units that touch nothing an earlier unit made (`Plain`); a firing, a removal and a completion are none. -/

@[expose] public section

namespace K5bSignalled

open Kernel Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge

variable {names : ElementId → String → Prop} {program : Program} {s : State} {v : UnitKey} {effect : Effect} {c : Cell}

section restated

variable {item : OpenItem} {occurrence : Occurrence} {id host : OccurrenceId} {x base : ScopeOccurrenceId} {place : ScopeOccurrenceId}

theorem taken_key : Laws.State.key (taken v s) occurrence = Laws.State.key s occurrence := by rw [Laws.State.key_in, Laws.State.key_in]; rfl

theorem taken_clears (idled : c ≠ .idled v) (reported : c ≠ .parkedBy v) (h : Clears base (taken v s) c) : Clears base s c ∧ (∀ u, c ≠ .idled u) ∧ ∀ u, c ≠ .parkedBy u := by
  cases h
  case idled => exact absurd rfl idled
  case reported => exact absurd rfl reported
  case ref found inside => exact ⟨by rw [taken_key]; exact .ref found inside, by simp, by simp⟩
  all_goals exact ⟨by constructor <;> assumption, by simp, by simp⟩

theorem taken_acting (h : Acting program v (taken v s) effect id) : Acting program v s effect id := ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩
theorem taken_mine (h : Mine program v (taken v s) effect id) : Mine program v s effect id := h.imp_right taken_acting
theorem taken_solely (h : Solely (taken v s) effect x) : Solely s effect x := ⟨h.1, h.2, h.3⟩
theorem taken_unhosts (h : Unhosts names program (taken v s) effect host) : Unhosts names program s effect host := ⟨h.1, h.2, h.3, h.4⟩
theorem taken_takes (h : Takes names program (taken v s) effect item occurrence) : Takes names program s effect item occurrence := ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8⟩
theorem taken_ended (h : Ended names program (taken v s) effect item) : Ended names program s effect item := ⟨h.1, h.2, h.3, h.4⟩
theorem taken_wakened (h : Wakened names program (taken v s) effect item) : Wakened names program s effect item := ⟨h.1, h.2, h.3, h.4⟩
theorem taken_ending (h : Ending (taken v s) effect id x) : Ending s effect id x := ⟨h.1, h.2, h.3, h.4⟩
theorem taken_closing (h : Closing names program (taken v s) effect id x) : Closing names program s effect id x := ⟨taken_ending h.1, h.2, h.3⟩
theorem taken_counting (h : Counting names program (taken v s) effect id x) : Counting names program s effect id x := ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩
theorem taken_known (h : Known names program (taken v s) effect id) : Known names program s effect id := ⟨h.1, h.2, h.3, h.4⟩
theorem taken_releases (h : Releases program (taken v s) effect id) : Releases program s effect id := ⟨h.1, h.2, h.3⟩
theorem taken_hosts (h : Hosts (taken v s) item x) : Hosts s item x := ⟨h.1, h.2⟩
theorem taken_held (h : Held (taken v s) item occurrence c) : Held s item occurrence c := by
  cases h
  case ref => rw [taken_key]; exact .ref
  all_goals constructor
theorem taken_closed (h : Closed (taken v s) id x c) : Closed s id x c := by cases h <;> constructor <;> assumption
theorem taken_counted (h : Counted (taken v s) id x c) : Counted s id x c := by cases h <;> constructor <;> assumption
theorem taken_placed (h : Placed (taken v s) base c) : Placed s base c := Placed.congr (s := s) (t := taken v s) rfl (fun _ _ _ _ _ _ found => found) h
theorem taken_around (h : Around names (taken v s) item c) : Around names s item c := by
  cases h with
  | item => exact .item
  | record => exact .record
  | owners => exact .owners
  | scope stands above lies => exact .scope stands above (lies.imp_right taken_hosts)
  | binding stands above lies reads => exact .binding stands above (lies.imp_right taken_hosts) reads
theorem taken_named (h : NamedReads x (taken v s) c) : NamedReads x s c := h

end restated

theorem taken_wrote (told : Wrote names program v (taken v s) effect c) : Wrote names program v s effect c := by
  cases told with
  | own own => exact .own own
  | binding places stands above writes => exact .binding places stands above writes
  | solely alone bare named => exact .solely (taken_solely alone) bare named
  | acted acting acted => exact .acted (taken_acting acting) acted
  | unhosted ends same => exact .unhosted (taken_unhosts ends) same
  | opened mine addressed opens minds hit => exact .opened (taken_mine mine) addressed opens minds hit
  | stood own job hit => exact .stood own job hit
  | holding mine minds hit => exact .holding (taken_mine mine) minds hit
  | taken takes keyed held => exact .taken (taken_takes takes) keyed (taken_held held)
  | gone ended same => exact .gone (taken_ended ended) same
  | closed ended hit => exact .closed (taken_ended ended) hit
  | removed reaches ends idled reported clears =>
    obtain ⟨clears, no, no'⟩ := taken_clears idled reported clears
    exact .removed reaches ends (no _) (no' _) clears
  | recorded wakes same => exact .recorded (taken_wakened wakes) same
  | rescanned wakes waits hit => exact .rescanned (taken_wakened wakes) waits hit
  | marked reaches places same is => exact .marked reaches places same is
  | closing closing closed => exact .closing (taken_closing closing) (taken_closed closed)
  | counting counting counted => exact .counting (taken_counting counting) (taken_counted counted)
  | ended removes all places stands final => exact .ended removes all places stands final

theorem taken_read (told : Read names program v (taken v s) effect c) : Read names program v s effect c := by
  cases told with
  | own own => exact .own own
  | clock => exact .clock
  | handledError places stands => exact .handledError places stands
  | placed places stands placed => exact .placed places stands (taken_placed placed)
  | binding places stands above reads => exact .binding places stands above reads
  | solely alone named => exact .solely (taken_solely alone) named
  | rewritten places stands above writes => exact .rewritten places stands above writes
  | scanned bare used => exact .scanned bare used
  | wakened may each => exact .wakened may fun key item found hit => (each key item found hit).imp taken_wakened (.imp_left taken_ended)
  | woken wakes around => exact .woken (taken_wakened wakes) (taken_around around)
  | acted acting acted => exact .acted (taken_acting acting) acted
  | unhosting ends reads => exact .unhosting (taken_unhosts ends) reads
  | known known same => exact .known (taken_known known) same
  | releasing may each => exact .releasing may fun id entry found hit => (each id entry found hit).imp_left taken_releases
  | released found releases same => exact .released found (taken_releases releases) same
  | instanceId => exact .instanceId
  | held takes held => exact .held (taken_takes takes) (taken_held held)
  | tended own => exact .tended own
  | gone ended same => exact .gone (taken_ended ended) same
  | removing reaches ends keyed idled reported clears =>
    obtain ⟨clears, no, no'⟩ := taken_clears idled reported clears
    exact .removing reaches ends keyed (no _) (no' _) clears
  | transients => exact .transients
  | completionBase => exact .completionBase
  | named places stands above free reads => exact .named places stands above free (taken_named reads)
  | unheld free => exact .unheld free
  | marked places stands same is => exact .marked places stands same is
  | ended removes all places stands final => exact .ended removes all places stands final
  | closing closing closed => exact .closing (taken_closing closing) (taken_closed closed)
  | counting counting counted => exact .counting (taken_counting counting) (taken_counted counted)
  | leaving ending idle closed => exact .leaving (taken_ending ending) idle (taken_closed closed)

/-- **The unit of a signal tells at its start what the signal's work tells once it is taken.** -/
theorem around_told {F : K5bUnit.Foot} (told : Told names program v (taken v s) effect F) : Told names program v s effect (around v F) :=
  ⟨fun c wrote => wrote.elim (.own ·.owns) fun wrote => taken_wrote (told.writes c wrote), fun c read => read.elim (.own ·.owns) fun read => taken_read (told.reads c read)⟩

end K5bSignalled
