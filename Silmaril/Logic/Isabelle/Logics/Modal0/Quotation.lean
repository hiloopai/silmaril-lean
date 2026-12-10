module

public import Silmaril.Logic.Isabelle.Logics.Modal0.Consequence
import Silmaril.Proofs.Logic.Isabelle.Logics.Modal0.Quotation

public section

/-! # Expanding a quotation one constructor at a time -/

namespace Silmaril.Logic.Isabelle.Logics.Modal0

theorem quote_injective : Function.Injective quote := by
  rintro ⟨L, R⟩ ⟨L', R'⟩ h
  cases Ground.sentence_injective code h
  rfl

namespace Encode

theorem bits_put (n t : Nat) : (put n t).bits = tag n ++ t.bits :=
  Proofs.Logic.Isabelle.Logics.Modal0.bits_put n t

theorem bits_formula (p : Formula) (t : Nat) :
    (formula p t).bits = formulaBits p ++ t.bits :=
  Proofs.Logic.Isabelle.Logics.Modal0.bits_formula p t

theorem bits_context (L : Context) (t : Nat) :
    (context L t).bits = contextBits L ++ t.bits :=
  Proofs.Logic.Isabelle.Logics.Modal0.bits_context L t

theorem context_cons (p : Formula) (L : Context) :
    contextBits (p :: L) = tag 1 ++ formulaBits p ++ contextBits L := by
  simp only [contextBits, context, bits_put, bits_formula, List.append_assoc]

end Encode

open Encode

/-- The actual Pure term, keeping the two prefix-coded lists separately expandable. -/
theorem quote_val (L R : Context) :
    (quote (L, R)).val = .trueprop (.app (.const (.user 3 []))
      (Ground.numeral (tag 0 ++ contextBits L ++ contextBits R))) := by
  change Pure.Formula.trueprop (.app _ (Ground.numeral (put 0 (context L (context R 0))).bits)) = _
  rw [bits_put, bits_context, List.append_assoc]; rfl

end Silmaril.Logic.Isabelle.Logics.Modal0
