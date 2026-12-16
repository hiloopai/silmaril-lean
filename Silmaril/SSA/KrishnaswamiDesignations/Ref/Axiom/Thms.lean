module

public import Silmaril.SSA.KrishnaswamiDesignations.Ref.Axiom.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Ref.Axiom

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Ref/Axiom.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise

namespace Ref

-- `I♭` is the interpretation of a model `I` with a machine (`I.toInterpretation`).
local postfix:max "♭" => Model.toInterpretation

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {W : Type} [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {Γ Δ : Ctx S} {l : S.LTy}

theorem LTyR.post_substS (L : LTyR I Γ l) (σ : Subst Γ Δ) (δ : I.env Δ) :
    (L.substS σ).post δ = L.post (I.substEnv σ δ) :=
  LTyR.proof_post_substS L σ δ

theorem supp_substEnv (σ : Subst Γ Δ) (δ : I.env Δ) :
    supp (𝔸 := 𝔸) (I.substEnv σ δ) ⊆ supp δ :=
  supp_subset fun π hπ => by rw [← I.substEnv_smul, smul_eq_of_fixes_supp hπ]

theorem LTyR.fx_substS (L : LTyR I Γ l) (σ : Subst Γ Δ) : (L.substS σ).fx = L.fx :=
  LTyR.fx_map _ _ L

variable {I : Model 𝔸 𝒟 W}

theorem ValidReg.substS {m : Mode} {ε : Fx} {L : LTyR I♭ Γ l} {r : RTm I♭ Γ l .reg}
    {P : Assn I♭ Γ} (h : ValidReg m L r P ε) (σ : Subst Γ Δ) :
    ValidReg m (L.substS σ) (r.subst σ) (P.substS σ) ε := fun δ => by
  rw [RTm.den_subst, LTyR.post_substS, LTyR.fx_substS]
  exact (h (I.substEnv σ δ)).monoD (supp_substEnv σ δ)

theorem AgreeReg.substS {r r' : RTm I♭ Γ l .reg} {P : Assn I♭ Γ} (h : AgreeReg r r' P)
    (σ : Subst Γ Δ) : AgreeReg (r.subst σ) (r'.subst σ) (P.substS σ) := fun δ => by
  rw [RTm.den_subst, RTm.den_subst]
  exact h (I.substEnv σ δ)

theorem EqReg.substS {L : LTyR I♭ Γ l} {r r' : RTm I♭ Γ l .reg} {P : Assn I♭ Γ}
    (h : EqReg L r r' P) (σ : Subst Γ Δ) :
    EqReg (L.substS σ) (r.subst σ) (r'.subst σ) (P.substS σ) :=
  ⟨h.1.substS σ, h.2.1.substS σ, h.2.2.substS σ⟩

theorem EqReg.frame (hW1 : NomSepAlg.W1 𝔸 W) {L : LTyR I♭ Γ l} {r r' : RTm I♭ Γ l .reg}
    {P : Assn I♭ Γ} (h : EqReg L r r' P) (F : Assn I♭ Γ) : EqReg (L.star F) r r' (P.star F) :=
  ⟨h.1.frame hW1 F, h.2.1.frame hW1 F, h.2.2.frame F⟩

end Ref

end SSA.Designated
