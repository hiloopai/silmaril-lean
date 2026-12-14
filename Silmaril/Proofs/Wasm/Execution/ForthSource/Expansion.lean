module

public import Silmaril.Wasm.Execution.ForthSource.Spec

/-! # Correctness and cost of bounded dictionary expansion -/

namespace Silmaril.Wasm.Execution.ForthSource.Proofs

open Silmaril.Calculi.Forth

private theorem classify_sound (w : Word Cell Nat Concrete.Prim) (result : Op ⊕ Nat)
    (h : classify w = .ok result) : w = result.elim Op.source Word.call := by
  cases w with
  | call => cases h; rfl
  | branch => cases h
  | lit v =>
    simp only [classify] at h
    split at h <;> cases h
    simp [Op.source, BitVec.ofNat_toNat]
  | prim p =>
    cases p with
    | stack s => cases s <;> cases h <;> rfl
    | add | sub | mul => cases h; rfl
    | div | eq | lt | zeroEq => cases h

private theorem classify_source (op : Op) : classify op.source = .ok (.inl op) := by
  cases op with
  | dup | drop | swap | add | sub | mul => rfl
  | lit n =>
    have h := n.isLt
    simp only [classify, Op.source, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show n.val < 2 ^ 32 by omega), h, ↓reduceDIte]

private theorem map_ok {A B : Type} {r : Except Error A} {f : A → B} {b : B}
    (h : r.map f = .ok b) : ∃ a, r = .ok a ∧ b = f a := by
  cases r with
  | error => cases h
  | ok a => cases h; exact ⟨a, rfl, rfl⟩

public theorem expand_sound (src : Source) (n : Nat) (ws : Body) (ks : List Body)
    (p : Program) (h : expand src n ws ks = .ok p) : Expands src ws ks p ∧ p.fuel ≤ n := by
  induction n generalizing ws ks p with
  | zero => cases h
  | succ n ih =>
    cases ws with
    | nil =>
      cases ks with
      | nil => cases h; exact ⟨.halt, Nat.succ_le_succ (Nat.zero_le _)⟩
      | cons k ks =>
        rw [expand] at h
        obtain ⟨q, hq, rfl⟩ := map_ok h
        obtain ⟨e, cost⟩ := ih _ _ _ hq
        exact ⟨.ret e, Nat.succ_le_succ cost⟩
    | cons w ws =>
      rw [expand] at h
      cases hc : classify w with
      | error => simp [hc] at h
      | ok result =>
        have hw := classify_sound w result hc
        cases result with
        | inl op =>
          simp only [hc] at h
          obtain ⟨q, hq, rfl⟩ := map_ok h
          obtain ⟨e, cost⟩ := ih _ _ _ hq
          rw [hw]
          exact ⟨.emit op e, Nat.succ_le_succ cost⟩
        | inr a =>
          cases hd : src.dict a with
          | none => simp [hc, hd] at h
          | some body =>
            simp only [hc, hd] at h
            obtain ⟨q, hq, rfl⟩ := map_ok h
            obtain ⟨e, cost⟩ := ih _ _ _ hq
            rw [hw]
            exact ⟨.call hd e, Nat.succ_le_succ cost⟩

public theorem expand_complete {src : Source} {ws : Body} {ks : List Body} {p : Program}
    (h : Expands src ws ks p) (n : Nat) (cost : p.fuel ≤ n) :
    expand src n ws ks = .ok p := by
  induction h generalizing n <;> cases n
  all_goals try { cases cost }
  case halt.succ => rfl
  case ret.succ e ih n => simp [expand, ih n (Nat.le_of_succ_le_succ cost), Except.map]
  case call.succ hd e ih n =>
    simp [expand, classify, hd, ih n (Nat.le_of_succ_le_succ cost), Except.map]
  case emit.succ op e ih n =>
    simp [expand, classify_source, ih n (Nat.le_of_succ_le_succ cost), Except.map]

private theorem compileProgram_sound {parsed : Concrete.Program} {p : Program}
    (h : compileProgram parsed = .ok p) : Certificate parsed p := by
  unfold compileProgram at h
  cases hs : screenProgram parsed with
  | error => simp [hs, bind, Except.bind] at h
  | ok u =>
    let src := Variants.Signed.compile 32 parsed
    cases he : expand src budget src.main [] with
    | error => simp [hs, bind, Except.bind, he, src] at h
    | ok q =>
      simp only [hs, bind, Except.bind, he, src] at h
      split at h
      · cases h
      · obtain ⟨_, hc, rfl⟩ := map_ok h
        obtain ⟨ex, cost⟩ := expand_sound src budget _ _ _ he
        exact ⟨hs, ex, cost, by omega, hc⟩

public theorem compile_iff {text : String} {p : Program} :
    compile text = .ok p ↔ ∃ parsed, Concrete.parse text = .ok parsed ∧ Certificate parsed p := by
  constructor
  · unfold compile
    cases Concrete.parse text with
    | error => intro h; cases h
    | ok parsed => exact fun h => ⟨parsed, rfl, compileProgram_sound h⟩
  · rintro ⟨parsed, hp, c⟩
    have he := expand_complete c.expansion budget c.cost
    have len : ¬p.ops.length > 8 := Nat.not_lt.mpr c.length
    simp only [compile, hp, compileProgram, c.screened, bind, Except.bind, he, len, ↓reduceIte,
      c.shape, Except.map]

end Silmaril.Wasm.Execution.ForthSource.Proofs
