module

public import Silmaril.SSA.LexicalReflection.Iteration.Thms
import Silmaril.Proofs.SSA.LexicalReflection.Preservation

/-! The full λ_iter theory holds after quotation into the unextended lexical rules. -/

public section

namespace SSA.LexicalReflection

open Rgn LexEquations Tm

variable {S : Sig} {Γ L : Ctx S} {A B C D : S.Ty} {a b : Tm S .imp Γ A}

/-- The iteration rules are available in the source derivation only.
Every target inference uses the independent region presentation. -/
theorem quote_exprEq {F : Fragment} (h : ExprEq F a b) : RegionEq (quote a) (quote b) :=
  Proofs.quote_exprEq h

/-- Every λ_iter equation yields a paper-region equation. -/
theorem quote_eqv (h : SSA.Eqv a b) : RegionEq (quote a) (quote b) :=
  Proofs.quote_eqv h

end SSA.LexicalReflection
