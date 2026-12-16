module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaTerm.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.Subst.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaTerm.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

public section

namespace SSA

open Nom

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W}

variable {T : ThrModelD16 I}

namespace CTm9BA

theorem proof_subst_ofRen {Γ Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ} {l : S.LTy} {P : S.CTy}
    (t : CTm9BA T Γ ξ l P) (ρ : MRen ξ ζ) : t.subst (MSubst.ofRen ρ) = t.ren ρ := by
  induction t generalizing Δ with
  | stoup => rfl
  | top => rfl
  | fst t ih => simp only [CTm9BA.subst, CTm9BA.ren, ih]
  | snd t ih => simp only [CTm9BA.subst, CTm9BA.ren, ih]
  | pair t s ih ih' => simp only [CTm9BA.subst, CTm9BA.ren, ih, ih']
  | lam r ih => simp only [CTm9BA.subst, CTm9BA.ren, MSubst.liftC_ofRen, ih]
  | fix s t ih ih' => simp only [CTm9BA.subst, CTm9BA.ren, ih, ih']
  | app t v ih => simp only [CTm9BA.subst, CTm9BA.ren, ih, MSubst.ofRen_val, Tm.subst_ofRen]
  | let_ v r ih =>
    simp only [CTm9BA.subst, CTm9BA.ren, MSubst.liftC_ofRen, ih, MSubst.ofRen_val, Tm.subst_ofRen]
  | op f v r ih =>
    simp only [CTm9BA.subst, CTm9BA.ren, MSubst.liftC_ofRen, ih, MSubst.ofRen_val, Tm.subst_ofRen]
  | letpair v r ih =>
    simp only [CTm9BA.subst, CTm9BA.ren, MSubst.liftC_ofRen, ih, MSubst.ofRen_val, Tm.subst_ofRen]
  | case v r₁ r₂ ih ih' =>
    simp only [CTm9BA.subst, CTm9BA.ren, MSubst.liftC_ofRen, ih, ih',
      MSubst.ofRen_val, Tm.subst_ofRen]
  | abort v => simp only [CTm9BA.subst, CTm9BA.ren, MSubst.ofRen_val, Tm.subst_ofRen]
  | slet t u ih ih' => simp only [CTm9BA.subst, CTm9BA.ren, ih, ih']
  | observe A P r ih =>
    simp only [CTm9BA.subst, CTm9BA.ren, MSubst.liftG_ofRen, ih,
      MSubst.ofRen_all, Subst.lift_ofRen, AssnD16.substS_ofRen]
  | fork P Q c r ih ih' =>
    simp only [CTm9BA.subst, CTm9BA.ren, MSubst.liftC_ofRen, ih, ih',
      MSubst.ofRen_all, FmlInD16.subst_ofRen]
  | join v r ih => simp only [CTm9BA.subst, CTm9BA.ren, ih, MSubst.ofRen_val, Tm.subst_ofRen]
  | detach v r ih => simp only [CTm9BA.subst, CTm9BA.ren, ih, MSubst.ofRen_val, Tm.subst_ofRen]
  | newlock R r ih =>
    simp only [CTm9BA.subst, CTm9BA.ren, MSubst.liftC_ofRen, ih,
      MSubst.ofRen_all, FmlInD16.subst_ofRen]
  | acquire v r ih => simp only [CTm9BA.subst, CTm9BA.ren, ih, MSubst.ofRen_val, Tm.subst_ofRen]
  | release v r ih => simp only [CTm9BA.subst, CTm9BA.ren, ih, MSubst.ofRen_val, Tm.subst_ofRen]
  | destroy v r ih => simp only [CTm9BA.subst, CTm9BA.ren, ih, MSubst.ofRen_val, Tm.subst_ofRen]

theorem proof_subst_subst {Γ Δ Θ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ} {χ : Comp Θ} {l : S.LTy}
    {P : S.CTy} (t : CTm9BA T Γ ξ l P) (σ : MSubst ξ ζ) (τ : MSubst ζ χ) :
    (t.subst σ).subst τ = t.subst (σ.comp τ) := by
  induction t generalizing Δ Θ with
  | stoup => rfl
  | top => rfl
  | fst t ih => simp only [CTm9BA.subst, ih]
  | snd t ih => simp only [CTm9BA.subst, ih]
  | pair t s ih ih' => simp only [CTm9BA.subst, ih, ih']
  | lam r ih => simp only [CTm9BA.subst, MSubst.liftC_comp', ih]
  | fix s t ih ih' => simp only [CTm9BA.subst, ih, ih']
  | app t v ih => simp only [CTm9BA.subst, ih, MSubst.comp_val, Tm.subst_subst]
  | let_ v r ih => simp only [CTm9BA.subst, MSubst.liftC_comp', ih, MSubst.comp_val, Tm.subst_subst]
  | op f v r ih => simp only [CTm9BA.subst, MSubst.liftC_comp', ih, MSubst.comp_val, Tm.subst_subst]
  | letpair v r ih =>
    simp only [CTm9BA.subst, MSubst.liftC_comp', ih, MSubst.comp_val, Tm.subst_subst]
  | case v r₁ r₂ ih ih' =>
    simp only [CTm9BA.subst, MSubst.liftC_comp', ih, ih', MSubst.comp_val, Tm.subst_subst]
  | abort v => simp only [CTm9BA.subst, MSubst.comp_val, Tm.subst_subst]
  | slet t u ih ih' => simp only [CTm9BA.subst, ih, ih']
  | observe A P r ih =>
    simp only [CTm9BA.subst, MSubst.liftG_comp', ih, MSubst.comp_all, Subst.lift_comp,
      AssnD16.substS_substS]
  | fork P Q c r ih ih' =>
    simp only [CTm9BA.subst, MSubst.liftC_comp', ih, ih', MSubst.comp_all, FmlInD16.subst_subst]
  | join v r ih => simp only [CTm9BA.subst, ih, MSubst.comp_val, Tm.subst_subst]
  | detach v r ih => simp only [CTm9BA.subst, ih, MSubst.comp_val, Tm.subst_subst]
  | newlock R r ih =>
    simp only [CTm9BA.subst, MSubst.liftC_comp', ih, MSubst.comp_all, FmlInD16.subst_subst]
  | acquire v r ih => simp only [CTm9BA.subst, ih, MSubst.comp_val, Tm.subst_subst]
  | release v r ih => simp only [CTm9BA.subst, ih, MSubst.comp_val, Tm.subst_subst]
  | destroy v r ih => simp only [CTm9BA.subst, ih, MSubst.comp_val, Tm.subst_subst]

end CTm9BA

end Ref

end SSA
