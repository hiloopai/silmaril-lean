module

public import Silmaril.SSA.CalculusInstitution.Provability
public import Silmaril.SSA.CalculusInstitution.Translations
public import Silmaril.SSA.Krishnaswami.Trans.Equivalence.Thms

/-! # Recovering the exit judgment after Neel Krishnaswami's D translation

The native λ_iter result type alone does not specify which sum
constructors encode exits. Keep the complete λ_lab judgment.
-/

@[expose] public section
namespace Silmaril.SSA.FreydInstitution

open _root_.SSA CalculusInstitution

variable {S T : Sig} {Γ : Ctx S} {L : S.LTy} {P : S.CTy}

/-- Direct terms at the input and output types computed by D. -/
abbrev Code (Γ : Ctx S) (L : S.LTy) (P : S.CTy) := Tm S .imp (P.ext Γ) L.erase

/-- Use the identity dispatch as continuation. For labels, tabulate
the resulting region over the extra input variable. -/
def restore (L : S.LTy) : (P : S.CTy) → Code Γ L P → LTm S Γ L P
  | .reg, a => a.C (LTm.dispatch L (.var .z) .stoup)
  | .lab M, a => LTm.tab M (a.C (LTm.dispatch L (.var .z) .stoup))

theorem map_ext (f : SigMap S T) (Γ : Ctx S) (P : S.CTy) :
    f.ctx (P.ext Γ) = (f.cty P).ext (f.ctx Γ) := by
  cases P <;> simp [CTy.ext, SigMap.ctx, f.erase]

/-- Transport native signature substitution across the two index equalities. -/
def mapCode (f : SigMap S T) (L : S.LTy) (P : S.CTy) (a : Code Γ L P) :
    Code (f.ctx Γ) (f.lty L) (f.cty P) :=
  cast (congrArg₂ (Tm T .imp) (map_ext f Γ P) (f.erase L).symm) (f.tm a)

abbrev DirectClass (Γ : Ctx S) (A : S.Ty) := Quotient (Eqv.setoid S Γ A)
abbrev CodeClass (Γ : Ctx S) (L : S.LTy) (P : S.CTy) := DirectClass (P.ext Γ) L.erase
abbrev LabelClass (Γ : Ctx S) (L : S.LTy) (P : S.CTy) := Quotient (LEqv.setoid S Γ L P)

end Silmaril.SSA.FreydInstitution
