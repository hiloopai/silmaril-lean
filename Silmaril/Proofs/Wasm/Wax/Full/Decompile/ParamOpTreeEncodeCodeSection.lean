module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeCodeVecThms
public import Silmaril.Wasm.Binaryen.Exe.EncodeBase

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeCodeSection

open Silmaril.Wasm
open Silmaril.Wasm.Binaryen.Exe
open Silmaril.Wasm.Wax.Full.Decompile.Param

theorem encU_length_le_five {n : Nat} (h : n < 2 ^ 32) : (encU n).length ≤ 5 := by
  rw [encU]
  split
  · simp
  · rename_i h₁
    rw [encU]
    split
    · simp
    · rename_i h₂
      rw [encU]
      split
      · simp
      · rename_i h₃
        rw [encU]
        split
        · simp
        · rename_i h₄
          rw [encU]
          split
          · simp
          · rename_i h₅
            have : False := by omega
            contradiction

theorem encCodeSection_tree_eq (t : IntType) (e : OpTree)
    (hsize : instrBound e + 8 < 2 ^ 32) :
    ∃ body, encExpr (e.code t) = .ok body ∧
      encVec encCode (treeMod t (e.code t)).funcs =
        .ok (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body)) ∧
      (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body)).length < 2 ^ 32 ∧
      encSection 10 1 (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body)) =
        .ok ([10] ++ encU (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body)).length ++
          (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body))) := by
  obtain ⟨body, hbody, hcode⟩ := encCodeVec_tree_eq t e (by omega)
  obtain ⟨body0, hbody0, hlen⟩ := encExpr_tree_bound t e
  have heq : body = body0 := by
    apply Except.ok.inj
    exact hbody.symm.trans hbody0
  subst body0
  have hentry : ([0] ++ body).length < 2 ^ 32 := by
    change body.length + 1 < 2 ^ 32
    omega
  have hu : (encU ([0] ++ body).length).length ≤ 5 :=
    encU_length_le_five hentry
  have hcount : (encU 1).length = 1 := by
    rw [encU.eq_1]
    simp
  have hbound :
      (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body)).length < 2 ^ 32 := by
    simp only [List.length_append, List.length_cons, List.length_nil] at *
    omega
  refine ⟨body, hbody, hcode, hbound, ?_⟩
  · unfold encSection
    simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte, encU32]
    split
    · rfl
    · rename_i h
      exact (h hbound).elim

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeCodeSection
