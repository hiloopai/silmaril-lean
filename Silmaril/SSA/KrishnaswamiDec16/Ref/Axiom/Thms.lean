module

public import Silmaril.SSA.KrishnaswamiDec16.Ref.Axiom.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Ref.Axiom

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/Axiom.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {Γ Δ : Ctx S} {l : S.LTy}

theorem LTyRD16.post_substS (L : LTyRD16 I Γ l) (σ : Subst Γ Δ) (δ : I.env Δ) :
    (L.substS σ).post δ = L.post (I.substEnv σ δ) :=
  LTyRD16.proof_post_substS L σ δ

theorem supp_substEnvD16 (σ : Subst Γ Δ) (δ : I.env Δ) :
    supp (𝔸 := 𝔸) (I.substEnv σ δ) ⊆ supp δ :=
  supp_subset fun π hπ => by rw [← I.substEnv_smul, smul_eq_of_fixes_supp hπ]

theorem LTyRD16.fx_substS (L : LTyRD16 I Γ l) (σ : Subst Γ Δ) : (L.substS σ).fx = L.fx :=
  LTyRD16.fx_map _ _ L

theorem ValidRegD16.substS {m : Mode} {ε : Fx} {L : LTyRD16 I Γ l} {r : RTmD16 I Γ l .reg}
    {P : AssnD16 I Γ} (h : ValidRegD16 m L r P ε) (σ : Subst Γ Δ) :
    ValidRegD16 m (L.substS σ) (r.subst σ) (P.substS σ) ε := fun δ => by
  rw [RTmD16.den_subst, LTyRD16.post_substS, LTyRD16.fx_substS]
  exact (h (I.substEnv σ δ)).monoD (supp_substEnvD16 σ δ)

theorem AgreeRegD16.substS {r r' : RTmD16 I Γ l .reg} {P : AssnD16 I Γ} (h : AgreeRegD16 r r' P)
    (σ : Subst Γ Δ) : AgreeRegD16 (r.subst σ) (r'.subst σ) (P.substS σ) := fun δ => by
  rw [RTmD16.den_subst, RTmD16.den_subst]
  exact h (I.substEnv σ δ)

theorem EqRegD16.substS {L : LTyRD16 I Γ l} {r r' : RTmD16 I Γ l .reg} {P : AssnD16 I Γ}
    (h : EqRegD16 L r r' P) (σ : Subst Γ Δ) :
    EqRegD16 (L.substS σ) (r.subst σ) (r'.subst σ) (P.substS σ) :=
  ⟨h.1.substS σ, h.2.1.substS σ, h.2.2.substS σ⟩

theorem EqRegD16.frame (hW1 : NomSepAlg.W1 𝔸 W) {L : LTyRD16 I Γ l} {r r' : RTmD16 I Γ l .reg}
    {P : AssnD16 I Γ} (h : EqRegD16 L r r' P) (F : AssnD16 I Γ) : EqRegD16 (L.star F) r r' (P.star F) :=
  ⟨h.1.frame hW1 F, h.2.1.frame hW1 F, h.2.2.frame F⟩

end Ref

end SSA
