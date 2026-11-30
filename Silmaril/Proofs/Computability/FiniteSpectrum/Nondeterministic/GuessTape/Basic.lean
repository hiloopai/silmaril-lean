module

public import Silmaril.Computability.FiniteSpectrum.Nondeterministic.Defs
public import Silmaril.Computability.FiniteSpectrum.Nondeterministic.GuessTape.Defs
import Silmaril.Computability.FiniteSpectrum.Nondeterministic.Thms

public section

namespace Silmaril.Computability.FiniteSpectrum.Nondeterministic.GuessTape.Proofs

open Turing Turing.MultiTapeNTM

variable {clock suffix : List Bool}

private theorem configuration_init (clock : List Bool) :
    configuration clock [] (some ()) (Nat.zero_le _) = machine.initCfg clock := by
  ext <;> rfl

private theorem write_apply (bit : Bool) (h : suffix.length < clock.length) :
    (write bit).apply (configuration clock suffix (some ()) h.le) =
      configuration clock (bit :: suffix) (some ()) h := by
  have hm := moveInputPos_pos_of_ne_right
    (configuration clock suffix (some ()) h.le).inputPos (by
      change suffix.length + 1 ≠ clock.length + 1
      omega)
  apply Cfg.ext
  · rfl
  · exact hm
  · rfl
  · funext i
    simp [write, configuration, SignType.cast]
    omega
  · rfl

private theorem stop_apply (h : suffix.length ≤ clock.length) :
    stop.apply (configuration clock suffix (some ()) h) = configuration clock suffix none h := by
  simp [stop, configuration, Action.apply, SignType.cast]

theorem step_iff (h : suffix.length ≤ clock.length) {next : Cfg 1 Bool Unit clock} :
    machine.Step (configuration clock suffix (some ()) h) next ↔
      (∃ bit, ∃ hw : (bit :: suffix).length ≤ clock.length,
        next = configuration clock (bit :: suffix) (some ()) hw) ∨
      (suffix.length = clock.length ∧ next = configuration clock suffix none h) := by
  change (∃ action, machine.Tr () (configuration clock suffix (some ()) h).inputSymbol _ action ∧
    next = action.apply (configuration clock suffix (some ()) h)) ↔ _
  by_cases hl : suffix.length < clock.length
  · have hread : (configuration clock suffix (some ()) h).inputSymbol =
        some clock[suffix.length] := inputSymbolInner _ (by simp [configuration, Nat.add_comm]) hl
    simp only [hread, machine, ne_of_lt hl, false_and, or_false]
    constructor
    · rintro ⟨_, ⟨bit, rfl⟩, rfl⟩
      exact ⟨bit, hl, write_apply bit hl⟩
    · rintro ⟨bit, _, rfl⟩
      exact ⟨write bit, ⟨bit, rfl⟩, (write_apply bit hl).symm⟩
  · have he : suffix.length = clock.length := Nat.le_antisymm h (Nat.le_of_not_gt hl)
    have hread : (configuration clock suffix (some ()) h).inputSymbol = none :=
      inputSymbol_eq_none_of_boundary (Or.inr (by simp [configuration, he]))
    simp only [hread, machine, exists_eq_left, stop_apply, he, true_and]
    exact ⟨Or.inr, fun hc => hc.elim (fun ⟨_, hw, _⟩ => by simp [he] at hw) id⟩

private theorem path_end {p : machine.RunPath clock} (h : p.head = machine.initCfg clock) :
    ∃ suffix, ∃ hs : suffix.length ≤ clock.length,
      (p.last = configuration clock suffix (some ()) hs ∧ suffix.length = p.length) ∨
      (p.last = configuration clock suffix none hs ∧ suffix.length = clock.length ∧
        clock.length + 1 ≤ p.length) := by
  induction p using RelSeries.inductionOn' with
  | singleton c =>
    exact ⟨[], Nat.zero_le _, Or.inl ⟨h.trans (configuration_init clock).symm, rfl⟩⟩
  | snoc p next hstep ih =>
    obtain ⟨suffix, hs, hr | hh⟩ := ih (by simpa using h)
    · obtain ⟨he, hlen⟩ := hr
      have hn : machine.Step (configuration clock suffix (some ()) hs) next := he ▸ hstep
      rcases (step_iff hs).mp hn with ⟨bit, hw, hnext⟩ | ⟨hend, hnext⟩
      · exact ⟨bit :: suffix, hw, Or.inl ⟨by simpa using hnext, by simpa using hlen⟩⟩
      · exact ⟨suffix, hs, Or.inr ⟨by simpa using hnext, hend, by simp [← hlen, hend]⟩⟩
    · obtain ⟨he, hlen, htime⟩ := hh
      have hhalt : p.last.Halted := he.symm ▸ (rfl : (configuration clock suffix none hs).Halted)
      have hnext : next = p.last := (step_of_halt hhalt).mp hstep
      exact ⟨suffix, hs, Or.inr ⟨by simpa [hnext] using he, hlen, by simp; omega⟩⟩

theorem runsInTime (clock : List Bool) : machine.RunsInTime clock (clock.length + 1) := by
  intro p htime
  change clock.length + 1 ≤ p.length at htime
  obtain ⟨suffix, hs, ⟨_, hlen⟩ | ⟨hh, _⟩⟩ := path_end p.head_eq
  · omega
  · rw [hh]
    rfl

theorem halted_bank (p : machine.ComputationPath clock) (hh : p.last.Halted) :
    ∃ bits, ∃ h : bits.length = clock.length,
      p.last = configuration clock bits none h.le ∧ clock.length + 1 ≤ p.time := by
  obtain ⟨bits, hs, ⟨hr, _⟩ | ⟨he, hlen, ht⟩⟩ := path_end p.head_eq
  · rw [hr] at hh
    cases hh
  · exact ⟨bits, hlen, he, ht⟩

private theorem reach_running (clock suffix : List Bool) (h : suffix.length ≤ clock.length) :
    ∃ p : machine.ComputationPath clock,
      p.last = configuration clock suffix (some ()) h ∧ p.time = suffix.length := by
  induction suffix with
  | nil =>
    exact ⟨⟨RelSeries.singleton _ (machine.initCfg clock), rfl⟩, (configuration_init clock).symm,
      rfl⟩
  | cons bit suffix ih =>
    have hlt : suffix.length < clock.length := h
    obtain ⟨p, hcfg, htime⟩ := ih hlt.le
    let next := configuration clock (bit :: suffix) (some ()) h
    have hstep : machine.Step p.last next := by
      rw [hcfg, step_iff]
      exact Or.inl ⟨bit, h, rfl⟩
    refine ⟨⟨p.toRunPath.snoc next hstep, by simpa using p.head_eq⟩, by simp [next], ?_⟩
    change p.time + 1 = _
    simp [htime]

theorem reach_halted (h : suffix.length = clock.length) :
    ∃ p : machine.ComputationPath clock,
      p.last = configuration clock suffix none h.le ∧ p.time = clock.length + 1 := by
  obtain ⟨p, hcfg, htime⟩ := reach_running clock suffix h.le
  let next := configuration clock suffix none h.le
  have hstep : machine.Step p.last next := by
    rw [hcfg, step_iff]
    exact Or.inr ⟨h, rfl⟩
  refine ⟨⟨p.toRunPath.snoc next hstep, by simpa using p.head_eq⟩, by simp [next], ?_⟩
  change p.time + 1 = _
  rw [htime, h]

theorem reaches_bank_iff :
    (∃ p : machine.ComputationPath clock, ∃ h : suffix.length ≤ clock.length,
      p.last = configuration clock suffix none h) ↔
    GuessPath clock.length ⟨clock.length, []⟩ ⟨0, suffix⟩ := by
  have hw : GuessPath clock.length ⟨clock.length, []⟩ ⟨0, suffix⟩ ↔
      suffix.length = clock.length := by simp [guessPath_iff]
  rw [hw]
  constructor
  · rintro ⟨p, h, hcfg⟩
    have hh : p.last.Halted := by rw [hcfg]; rfl
    obtain ⟨written, hlen, hhalt, _⟩ := halted_bank p hh
    have hi := congrArg (fun c => c.inputPos.val) (hcfg.symm.trans hhalt)
    change suffix.length + 1 = written.length + 1 at hi
    omega
  · intro h
    obtain ⟨p, hp, _⟩ := reach_halted (clock := clock) h
    exact ⟨p, h.le, hp⟩

theorem bank_getElem (bits : List Bool) (i : Nat) (hi : i < bits.length) :
    bank bits (1 - (bits.length : Int) + (i : Int)) = some bits[i] := by
  induction bits generalizing i with
  | nil => simp at hi
  | cons bit bits ih =>
    cases i with
    | zero =>
      simp only [bank, List.length_cons, Int.natCast_add, Int.cast_ofNat_Int,
        add_zero, List.getElem_cons_zero]
      rw [show (1 : Int) - ((bits.length : Int) + 1) = - (bits.length : Int) by omega]
      simp
    | succ i =>
      have hi' : i < bits.length := by simpa using hi
      have hadd : (1 : Int) - ((bit :: bits).length : Int) + ((i + 1 : Nat) : Int) =
          1 - (bits.length : Int) + (i : Int) := by simp; omega
      rw [hadd]
      simpa [bank, Function.update_of_ne (by omega :
        (1 : Int) - (bits.length : Int) + (i : Int) ≠ - (bits.length : Int))] using ih i hi'

end Silmaril.Computability.FiniteSpectrum.Nondeterministic.GuessTape.Proofs
