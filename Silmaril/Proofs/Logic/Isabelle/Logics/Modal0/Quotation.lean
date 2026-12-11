module

public import Silmaril.Logic.Isabelle.Logics.Modal0.Consequence

public section

namespace Silmaril.Proofs.Logic.Isabelle.Logics.Modal0

open Silmaril.Logic.Isabelle.Logics.Modal0 Encode

private theorem put_ne (n t : Nat) : put n t ≠ 0 := by
  induction n <;> simp_all [put]; omega

theorem bits_put (n t : Nat) : (put n t).bits = tag n ++ t.bits := by
  induction n with
  | zero => exact Nat.bit1_bits t
  | succ n ih => simp [put, Nat.bit0_bits _ (put_ne n t), ih, tag, List.replicate_succ]

theorem bits_formula (p : Formula) (t : Nat) :
    (formula p t).bits = formulaBits p ++ t.bits := by
  induction p generalizing t <;>
    (unfold formulaBits; simp only [formula, bits_put, Nat.zero_bits, List.append_nil, List.append_assoc, *])

theorem bits_context (L : Context) (t : Nat) :
    (context L t).bits = contextBits L ++ t.bits := by
  induction L generalizing t <;>
    (unfold contextBits; simp only [context, bits_put, bits_formula, Nat.zero_bits, List.append_nil,
      List.append_assoc, *])

end Silmaril.Proofs.Logic.Isabelle.Logics.Modal0
