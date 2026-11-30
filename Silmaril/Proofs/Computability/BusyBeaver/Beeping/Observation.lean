module

public import Silmaril.Computability.BusyBeaver.Beeping.Defs
import Silmaril.Computability.BusyBeaver.Thms

public section

namespace Silmaril.Computability.BusyBeaver.BeepingMachine.Proofs

variable {Q Γ : Type} [Inhabited Γ] [DecidableEq Q] (m : BeepingMachine Q Γ)

private theorem beepAtFrom_succ_succ (start : Config Q Γ) (n : Nat) :
    m.beepAtFrom start (n + 2) =
      (m.machine.step start).any (fun next => m.beepAtFrom next (n + 1)) := by
  simp only [beepAtFrom, Machine.runFrom_succ _ n start]
  cases m.machine.step start <;> rfl

private def ScanSpec (beep : Nat → Bool) (fuel : Nat) : Option Nat → Prop
  | none => ∀ t ≤ fuel, beep t = false
  | some t => t ≤ fuel ∧ beep t = true ∧ ∀ later ≤ fuel, t < later → beep later = false

private theorem scan_spec (fuel : Nat) (start : Config Q Γ) :
    ScanSpec (m.beepAtFrom start) fuel (m.lastBeepWithinFrom fuel start) := by
  induction fuel generalizing start with
  | zero =>
    intro t ht
    obtain rfl : t = 0 := Nat.eq_zero_of_le_zero ht
    rfl
  | succ fuel ih =>
    let tail := (m.machine.step start).bind (m.lastBeepWithinFrom fuel)
    let shifted : Nat → Bool
      | 0 => false
      | n + 1 => m.beepAtFrom start (n + 2)
    have hshift (t : Nat) :
        shifted t = (m.machine.step start).any (fun next => m.beepAtFrom next t) := by
      cases t with
      | zero => cases m.machine.step start <;> rfl
      | succ n => exact beepAtFrom_succ_succ m start n
    have htail : ScanSpec shifted fuel tail := by
      cases hstep : m.machine.step start with
      | none =>
        simp [tail, hstep, ScanSpec, hshift]
      | some next =>
        have heq : shifted = m.beepAtFrom next := funext fun t => by simp [hshift, hstep]
        simpa [tail, hstep, heq] using ih next
    change ScanSpec _ _ ((tail.map Nat.succ).or (if m.beepAtFrom start 1 then some 1 else none))
    cases h : tail with
    | none =>
      rw [h] at htail
      have hquiet (n : Nat) (hn : n + 2 ≤ fuel + 1) : m.beepAtFrom start (n + 2) = false :=
        htail (n + 1) (by omega)
      cases hfirst : m.beepAtFrom start 1 with
      | false =>
        simp only [Bool.false_eq_true, ite_false, Option.map_none, Option.none_or, ScanSpec]
        intro t ht
        rcases t with _ | (_ | n)
        · rfl
        · exact hfirst
        · exact hquiet n ht
      | true =>
        simp only [hfirst, ite_true, Option.map_none, Option.none_or, ScanSpec, true_and]
        refine ⟨by omega, ?_⟩
        intro t ht hlt
        rcases t with _ | (_ | n)
        · omega
        · omega
        · exact hquiet n ht
    | some t =>
      rw [h] at htail
      obtain ⟨hle, hbeep, hquiet⟩ := htail
      rcases t with _ | n
      · cases hbeep
      · change n + 2 ≤ fuel + 1 ∧ m.beepAtFrom start (n + 2) = true ∧ _
        refine ⟨by omega, hbeep, ?_⟩
        intro later hlater hlt
        rcases later with _ | (_ | k)
        · omega
        · omega
        · exact hquiet (k + 1) (by omega) (by omega)

theorem lastBeepWithinFrom_eq_none_iff (fuel : Nat) (start : Config Q Γ) :
    m.lastBeepWithinFrom fuel start = none ↔ ∀ t ≤ fuel, m.beepAtFrom start t = false := by
  have hspec := scan_spec m fuel start
  cases hscan : m.lastBeepWithinFrom fuel start with
  | none =>
    rw [hscan] at hspec
    exact ⟨fun _ => hspec, fun _ => rfl⟩
  | some t =>
    rw [hscan] at hspec
    obtain ⟨hle, hbeep, _⟩ := hspec
    exact ⟨by simp, fun h => Bool.noConfusion (hbeep.symm.trans (h t hle))⟩

theorem lastBeepWithinFrom_eq_some_iff (fuel : Nat) (start : Config Q Γ) (t : Nat) :
    m.lastBeepWithinFrom fuel start = some t ↔
      t ≤ fuel ∧ m.beepAtFrom start t = true ∧
        ∀ later ≤ fuel, t < later → m.beepAtFrom start later = false := by
  have hspec := scan_spec m fuel start
  cases hscan : m.lastBeepWithinFrom fuel start with
  | none =>
    rw [hscan] at hspec
    exact ⟨by simp, fun ⟨hle, hbeep, _⟩ => Bool.noConfusion (hbeep.symm.trans (hspec t hle))⟩
  | some observed =>
    rw [hscan] at hspec
    refine ⟨fun h => Option.some.inj h ▸ hspec, fun ⟨hle, hbeep, hquiet⟩ => ?_⟩
    obtain ⟨hobsLe, hobsBeep, hobsQuiet⟩ := hspec
    congr 1
    rcases lt_trichotomy observed t with hlt | heq | hlt
    · exact Bool.noConfusion (hbeep.symm.trans (hobsQuiet t hle hlt))
    · exact heq
    · exact Bool.noConfusion (hobsBeep.symm.trans (hquiet observed hobsLe hlt))

variable [Inhabited Q]

theorem eventuallySilent_iff_not_infinitelyOften : m.EventuallySilent ↔ ¬ m.InfinitelyOften := by
  classical
  simp [EventuallySilent, InfinitelyOften, Bool.not_eq_true]

theorem finalBeep_unique {s t : Nat} (hs : m.FinalBeep s) (ht : m.FinalBeep t) : s = t := by
  rcases lt_trichotomy s t with hlt | heq | hlt
  · exact Bool.noConfusion (ht.1.symm.trans (hs.2 t hlt))
  · exact heq
  · exact Bool.noConfusion (hs.1.symm.trans (ht.2 s hlt))

theorem beepScore_unique {s t : Nat} (hs : m.BeepScore s) (ht : m.BeepScore t) : s = t := by
  rcases hs with hs | ⟨rfl, hs⟩ <;> rcases ht with ht | ⟨rfl, ht⟩
  · exact finalBeep_unique m hs ht
  · exact Bool.noConfusion (hs.1.symm.trans (ht s))
  · exact Bool.noConfusion (ht.1.symm.trans (hs t))
  · rfl

theorem mem_beepScore_iff (t : Nat) : t ∈ m.beepScore ↔ m.BeepScore t := by
  constructor
  · rintro ⟨h, rfl⟩
    exact Classical.choose_spec h
  · intro ht
    let h : ∃ s, m.BeepScore s := ⟨t, ht⟩
    exact ⟨h, beepScore_unique m (Classical.choose_spec h) ht⟩

theorem beepScore_of_quiet_after (cutoff : Nat) (hquiet : ∀ t > cutoff, m.beepAt t = false) :
    ((m.lastBeepWithin cutoff).getD 0) ∈ m.beepScore := by
  rw [mem_beepScore_iff]
  have hspec := scan_spec m cutoff Machine.initial
  change ScanSpec m.beepAt cutoff (m.lastBeepWithin cutoff) at hspec
  cases hscan : m.lastBeepWithin cutoff with
  | none =>
    rw [hscan] at hspec
    refine Or.inr ⟨rfl, fun t => ?_⟩
    rcases le_or_gt t cutoff with hle | hlt
    · exact hspec t hle
    · exact hquiet t hlt
  | some t =>
    rw [hscan] at hspec
    obtain ⟨_, hbeep, hbounded⟩ := hspec
    refine Or.inl ⟨hbeep, fun later ht => ?_⟩
    rcases le_or_gt later cutoff with hle | hlt
    · exact hbounded later hle ht
    · exact hquiet later hlt

theorem beepScore_dom_iff : m.beepScore.Dom ↔ m.EventuallySilent := by
  rw [Part.dom_iff_mem]
  constructor
  · rintro ⟨t, ht⟩
    rcases (mem_beepScore_iff m t).mp ht with hfinal | ⟨_, hnever⟩
    · exact ⟨t, hfinal.2⟩
    · exact ⟨0, fun t _ => hnever t⟩
  · rintro ⟨cutoff, hquiet⟩
    exact ⟨_, beepScore_of_quiet_after m cutoff hquiet⟩

theorem beepAt_false_after_halt {halt t : Nat} (h : halt ∈ m.machine.haltTime) (hlt : halt < t) :
    m.beepAt t = false := by
  have hhalt := (m.machine.mem_haltTime_iff halt).mp h
  have hnone := ((m.machine.firstHaltFrom_iff_first_none Machine.initial halt).mp hhalt).1
  cases t with
  | zero => rfl
  | succ n =>
    have hrun := m.machine.runFrom_none_of_le (Nat.le_of_lt_succ hlt) hnone
    simp [beepAt, beepAtFrom, hrun]

end Silmaril.Computability.BusyBeaver.BeepingMachine.Proofs
