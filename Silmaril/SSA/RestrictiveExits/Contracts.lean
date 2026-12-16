module

public import Silmaril.SSA.RestrictiveExits.Defs
public import Silmaril.SSA.Conservativity.Defs

/-! # Testing the domain of a restrictive exit contract -/

@[expose] public section
noncomputable section

namespace Silmaril.SSA.RestrictiveExits

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.Nom
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l k : S.LTy} {p : S.CTy}

open _root_.SSA.Conservativity (Refinement)

def entries : {p : S.CTy} → Refinement T Γ p → I.env Γ → Family T (I.lab (shape p))
  | .reg, P, γ => fun _ => P.sat γ
  | .lab _, M, γ => M.at γ

/-- Test only the first program against the requested refinement. Neither a
typing derivation nor annotations on an equational path are part of the test. -/
def Admits (Sg : Specs I) (B : S.Ty) (L : LTyR T.parts Γ l) (u : CTm T Γ l p)
    (P : Refinement T Γ p) : Prop :=
  ∀ γ, entries (p := p) P γ ≤ wp Sg B u γ (L.at γ)

end Silmaril.SSA.RestrictiveExits
