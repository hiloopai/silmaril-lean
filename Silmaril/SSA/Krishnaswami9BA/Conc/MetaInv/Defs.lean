module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaInv.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.MetaGen.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaInv.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

noncomputable section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {Γ : Ctx S} {ξ : Comp Γ}

theorem MSubst.ofRen_comp {Γ Δ Θ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ} {χ : Comp Θ} (ρ : MRen ξ ζ)
    (ρ' : MRen ζ χ) : (MSubst.ofRen ρ).comp (MSubst.ofRen ρ') = MSubst.ofRen (ρ.comp ρ') :=
  MSubst.ext' (Subst.ofRen_comp ρ.all ρ'.all) (Subst.ofRen_comp ρ.val ρ'.val)

variable {T : ThrModelD16 I} {𝓔 : CEffAlg9BA T} {Sg : SpecsD16 I} {Ax : CAx9BA T}

theorem CTm9BA.ren_ren {Γ Δ Θ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {P : S.CTy} (t : CTm9BA T Γ ξ l P)
    {ζ : Comp Δ} (ρ : MRen ξ ζ) {χ : Comp Θ} (ρ' : MRen ζ χ) : (t.ren ρ).ren ρ' = t.ren
    (ρ.comp ρ') := by
  rw [← CTm9BA.subst_ofRen, ← CTm9BA.subst_ofRen, ← CTm9BA.subst_ofRen, CTm9BA.subst_subst,
    MSubst.ofRen_comp]

theorem CEffAlg9BA.ren_ren {Γ Δ Θ : Ctx S} (ρ : Ren Γ Δ) (ρ' : Ren Δ Θ) (ε : 𝓔.E Γ) :
    𝓔.ren ρ' (𝓔.ren ρ ε) = 𝓔.ren (ρ.comp ρ') ε := by
  simp only [CEffAlg9BA.ren]
  rw [𝓔.subst_subst, Subst.ofRen_comp]

theorem CEffAlg9BA.wk_eq_ren {A : S.Ty} (ε : 𝓔.E Γ) : 𝓔.wk (A := A) ε = 𝓔.ren Ren.wk ε := 𝓔.wk_eq ε

/-- `Ren.swap₁`, for a ghost variable under a computational one: the computational variables
stay. -/
def MRen.swap₁ {Γ : Ctx S} {ξ : Comp Γ} {A Y : S.Ty} :
    MRen ((ξ.g (A := Y)).c (A := A)) ((ξ.c (A := A)).g (A := Y)) :=
  ⟨Ren.swap₁, Ren.id _, fun _ x => by rcases x with _ | x <;> rfl⟩

/-- `Ren.swap₂`, for a ghost variable under two computational ones. -/
def MRen.swap₂ {Γ : Ctx S} {ξ : Comp Γ} {A B Y : S.Ty} :
    MRen (((ξ.g (A := Y)).c (A := A)).c (A := B)) (((ξ.c (A := A)).c (A := B)).g (A := Y)) :=
  ⟨Ren.swap₂, Ren.id _, fun _ x => by rcases x with _ | (_ | x) <;> rfl⟩

end Ref

end SSA
