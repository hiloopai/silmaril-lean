module

public import Silmaril.Cerberus.Bmc.CoreStoreValue.Defs

@[expose] public section

namespace Silmaril.Proofs.Cerberus.Bmc.CoreStoreValue

open Silmaril.Cerberus
open Core Core.Dynamics Bmc.CoreStoreValue

private theorem eraseValue_iff (rhs : TypedPure) (p : PE) :
    eraseValue rhs = some p ↔ ErasesValue rhs p := by
  constructor
  · intro h
    unfold eraseValue at h
    split at h <;> first | contradiction | cases h; constructor
  · intro h
    cases h <;> rfl

theorem operand_iff {a : Type} (act : StoreSyntax a) (p : PE) :
    operand act = some p ↔ StoreOperand act p := by
  constructor
  · intro h
    unfold operand at h
    split at h
    · exact .store _ _ _ _ _ _ _ _ _ _ _ ((eraseValue_iff _ _).mp h)
    · contradiction
  · intro h
    cases h with
    | store _ _ _ _ _ _ _ _ _ _ _ hs => exact (eraseValue_iff _ _).mpr hs

private theorem depth_irrelevant {a : Type} {act : StoreSyntax a} {p : PE}
    (h : StoreOperand act p) (file : Program) (env : Env) (depth : Nat) :
    evalUpdate ∅ (depth + 1) file p env = evalUpdate ∅ 1 file p env := by
  cases h with
  | store _ _ _ _ _ _ _ _ _ _ _ hs => cases hs <;> rfl

theorem evaluate_iff {a : Type} (file : Program) (env : Env) (act : StoreSyntax a)
    (n : Int) (depth : Nat) : evaluate file env act = some n ↔
    ∃ p, StoreOperand act p ∧ evalUpdate ∅ (depth + 1) file p env =
      .ok (.loaded (.specified (.integer n))) := by
  constructor
  · intro h
    cases hp : operand act with
    | none => simp [evaluate, hp] at h
    | some p =>
      have hs := (operand_iff act p).mp hp
      refine ⟨p, hs, ?_⟩
      rw [depth_irrelevant hs file env depth]
      simp [evaluate, hp] at h
      split at h
      · rename_i k heval
        cases h
        exact heval
      · contradiction
  · rintro ⟨p, hp, he⟩
    rw [depth_irrelevant hp file env depth] at he
    simp [evaluate, (operand_iff act p).mpr hp, he]

end Silmaril.Proofs.Cerberus.Bmc.CoreStoreValue
