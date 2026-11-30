module

public import Silmaril.Computability.BusyBeaver.CellularAutomata.Defs
public import Silmaril.Computability.BusyBeaver.Thms

public section

namespace Silmaril.Computability.BusyBeaver.CellularAutomata.Proofs

open Silmaril.Semantics.Cellular.RadiusOne (step evolve)

variable {Q Γ : Type} [Inhabited Γ]

private theorem encodeWith_head (marker : Head Q) (c : Config Q Γ) :
    encodeWith marker c c.head = ⟨c.tape.head, some marker⟩ := by
  simp [encodeWith]

private theorem encodeWith_other (marker : Head Q) (c : Config Q Γ) {i : Int}
    (hi : i ≠ c.head) :
    encodeWith marker c i = ⟨c.tape.nth (i - c.head), none⟩ := by
  simp [encodeWith, hi]

private theorem encode_moved_write (c : Config Q Γ) (instr : Instruction Q Γ) (i : Int) :
    let nextHead := match instr.move with
      | .left => c.head - 1
      | .right => c.head + 1
    encode ⟨instr.target, nextHead, (c.tape.write instr.write).move instr.move⟩ i =
      ⟨if i = c.head then instr.write else c.tape.nth (i - c.head),
        if i = nextHead then some (.live instr.target) else none⟩ := by
  cases instr.move with
  | left =>
    have shift : i - (c.head - 1) - 1 = i - c.head := by omega
    simp [encode, encodeWith, shift, sub_eq_zero]
  | right =>
    have shift : i - (c.head + 1) + 1 = i - c.head := by omega
    simp [encode, encodeWith, shift, sub_eq_zero]

private theorem incoming_encode (m : Machine Q Γ) (dir : Turing.Dir) (c : Config Q Γ)
    (i : Int) :
    incoming m dir (encode c i) =
      if i = c.head then (m.transition c.state c.tape.head).bind fun instr =>
        if instr.move = dir then some (.live instr.target) else none
      else none := by
  by_cases hi : i = c.head
  · subst i
    simp [encode, encodeWith_head, incoming]
  · simp [encode, encodeWith_other _ c hi, incoming, hi]

theorem encode_inputConfig (q : Q) (input : List Γ) :
    encode (inputConfig q input) = inputRow q input := by
  funext i
  cases i with
  | ofNat n =>
    simp [encode, encodeWith, inputConfig, inputRow, Turing.Tape.mk₁, Turing.Tape.mk₂,
      Turing.ListBlank.nth_mk]
  | negSucc n =>
    simp [encode, encodeWith, inputConfig, inputRow, Turing.Tape.mk₁, Turing.Tape.mk₂,
      Turing.Tape.nth, Turing.ListBlank.nth_mk]

theorem inputRow_eq_blank_of_outside (q : Q) (input : List Γ) (i : Int)
    (hi : i < 0 ∨ (max 1 input.length : Int) ≤ i) :
    inputRow q input i = ⟨default, none⟩ := by
  rcases hi with hi | hi
  · simp [inputRow, hi, show i ≠ 0 by omega]
  · have hi₀ : 0 ≤ i := by omega
    have hi₁ : i ≠ 0 := by omega
    have hlen : input.length ≤ i.toNat := by omega
    simp [inputRow, Int.not_lt.mpr hi₀, hi₁, List.getI_eq_default input hlen]

theorem step_encode (m : Machine Q Γ) (c : Config Q Γ) :
    step (localRule m) (encode c) =
      match m.step c with
      | some next => encode next
      | none => encodeHalted c := by
  funext i
  cases ht : m.transition c.state c.tape.head with
  | none =>
    rw [show m.step c = none by simp [Machine.step, ht]]
    by_cases hc : i = c.head
    · subst i
      simp [step, localRule, encode, encodeHalted, encodeWith_head, ht]
    · simp only [step, show encode c i = _ from encodeWith_other _ c hc,
        localRule, incoming_encode, encodeHalted, encodeWith_other _ c hc]
      simp [ht]
  | some instr =>
    let nextHead := match instr.move with
      | .left => c.head - 1
      | .right => c.head + 1
    let next : Config Q Γ :=
      ⟨instr.target, nextHead, (c.tape.write instr.write).move instr.move⟩
    have hs : m.step c = some next := by
      unfold Machine.step
      rw [ht]
      rfl
    rw [hs]
    change _ = encode next i
    rw [encode_moved_write c instr i]
    by_cases hc : i = c.head
    · subst i
      have hleft : c.head ≠ c.head - 1 := by omega
      have hright : c.head ≠ c.head + 1 := by omega
      cases instr.move with
      | left => simp [step, localRule, encode, encodeWith_head, ht, hleft]
      | right => simp [step, localRule, encode, encodeWith_head, ht, hright]
    · have hl : i - 1 = c.head ↔ i = c.head + 1 := by omega
      have hr : i + 1 = c.head ↔ i = c.head - 1 := by omega
      simp only [step, show encode c i = _ from encodeWith_other _ c hc, localRule,
        incoming_encode, ht, Option.bind_some, hl, hr, ite_eq_right hc]
      cases instr.move with
      | left => by_cases hi : i = c.head - 1 <;> simp [hi]
      | right => by_cases hi : i = c.head + 1 <;> simp [hi]

theorem step_encodeHalted (m : Machine Q Γ) (c : Config Q Γ) :
    step (localRule m) (encodeHalted c) = encodeHalted c := by
  funext i
  by_cases hi : i = c.head
  · subst i
    simp [step, localRule, encodeHalted, encodeWith_head]
  · simp only [step, localRule, encodeHalted, encodeWith_other _ c hi]
    have noIncoming (dir : Turing.Dir) (j : Int) :
        incoming m dir (encodeWith (.halted c.state) c j) = none := by
      by_cases hj : j = c.head
      · subst j
        simp [incoming, encodeWith_head]
      · simp [incoming, encodeWith_other _ c hj]
    rw [noIncoming, noIncoming]
    rfl

private theorem evolve_encodeHalted (m : Machine Q Γ) (n : Nat) (c : Config Q Γ) :
    evolve (localRule m) n (encodeHalted c) = encodeHalted c := by
  induction n with
  | zero => rfl
  | succ n ih => rw [evolve, step_encodeHalted, ih]

theorem evolve_encode (m : Machine Q Γ) (n : Nat) (c : Config Q Γ) :
    evolve (localRule m) n (encode c) =
      match m.runFor n c with
      | .running next => encode next
      | .halted _ last => encodeHalted last := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [evolve, step_encode, Machine.runFor]
    cases hs : m.step c with
    | none => exact evolve_encodeHalted m n c
    | some next => exact ih next

private theorem not_hasHalted_encode (c : Config Q Γ) : ¬ HasHalted (encode c) := by
  rintro ⟨i, q, h⟩
  by_cases hi : i = c.head
  · subst i
    simp [encode, encodeWith_head] at h
  · simp [encode, encodeWith_other _ c hi] at h

private theorem hasHalted_encodeHalted (c : Config Q Γ) : HasHalted (encodeHalted c) :=
  ⟨c.head, c.state, by simp [encodeHalted, encodeWith_head]⟩

theorem hasHalted_evolve_iff (m : Machine Q Γ) (n : Nat) (c : Config Q Γ) :
    HasHalted (evolve (localRule m) n (encode c)) ↔ m.runFrom n c = none := by
  rw [evolve_encode, Machine.runFrom]
  cases m.runFor n c <;> simp [not_hasHalted_encode, hasHalted_encodeHalted]

theorem hasHalted_evolve_iff_within (m : Machine Q Γ) (n : Nat) (c : Config Q Γ) :
    HasHalted (evolve (localRule m) n (encode c)) ↔
      ∃ k, m.FirstHaltFrom c k ∧ k ≤ n := by
  rw [hasHalted_evolve_iff]
  have h : m.runFrom n c = none ↔ m.haltWithinFrom n c ≠ none := by
    unfold Machine.runFrom Machine.haltWithinFrom
    cases m.runFor n c <;> simp
  rw [h, Option.ne_none_iff_exists']
  exact exists_congr (m.haltWithinFrom_eq_some_iff n · c)

theorem firstHalt_evolve_iff (m : Machine Q Γ) (n : Nat) (c : Config Q Γ) :
    (HasHalted (evolve (localRule m) n (encode c)) ∧
      ∀ k < n, ¬ HasHalted (evolve (localRule m) k (encode c))) ↔ m.FirstHaltFrom c n := by
  rw [m.firstHaltFrom_iff_first_none]
  simp only [hasHalted_evolve_iff]

end Silmaril.Computability.BusyBeaver.CellularAutomata.Proofs
