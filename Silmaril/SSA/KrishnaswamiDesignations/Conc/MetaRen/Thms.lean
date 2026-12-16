module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaRen.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Conc.MetaRen

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaRen.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {Γ Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ}

/-- A renaming of a label type is a substitution. -/
theorem LTyR.substS_ofRen (ρ : Ren Γ Δ) : {l : S.LTy} → (L : LTyR I Γ l) →
    L.substS (Subst.ofRen ρ) = L.ren ρ :=
  @LTyR.proof_substS_ofRen 𝔸 _ _ S 𝒟 W _ I Γ Δ ρ

/-- Weakening of an assertion is the renaming that weakens. -/
theorem Assn.wk_eq_ren {A : S.Ty} (P : Assn I Γ) : P.wk (A := A) = P.ren Ren.wk :=
  Assn.proof_wk_eq_ren P

/-- Weakening of a label type is the renaming that weakens. -/
theorem LTyR.wk_eq_ren {A : S.Ty} : {l : S.LTy} → (L : LTyR I Γ l) →
    L.wk (A := A) = L.ren Ren.wk :=
  @LTyR.proof_wk_eq_ren 𝔸 _ _ S 𝒟 W _ I Γ A

variable {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {Sg : Specs I} {Ax : CAx T}

/-- A renaming of a judgement is a substitution. -/
theorem CJudg.subst_ofRen : (j : CJudg T 𝓔) → {Δ : Ctx S} → {ζ : Comp Δ} →
    (ρ : MRen j.mark ζ) → j.subst (MSubst.ofRen ρ) = j.ren ρ :=
  CJudg.proof_subst_ofRen

/-- Weakening of a judgement is the renaming that weakens. -/
theorem CJudg.wk_eq_ren (A : S.Ty) : (j : CJudg T 𝓔) →
    j.wk A = j.ren (ζ := j.mark.c (A := A)) MRen.wkC :=
  CJudg.proof_wk_eq_ren A

/-- Weakening of a judgement by a ghost variable is the renaming that weakens. -/
theorem CJudg.wkG_eq_ren (A : S.Ty) : (j : CJudg T 𝓔) →
    j.wkG A = j.ren (ζ := j.mark.g (A := A)) MRen.wkG :=
  CJudg.proof_wkG_eq_ren A

section On

variable {R : Bool → CRuleD16 → Prop} (hq : R false .conseq)
  (hq' : ∀ b, R b .congOpFresh → R b .eqConseq)
  (hlaw : ∀ b, R b .law → CLaw.SubstClosed 𝓔 Ax)

include hq hq' hlaw

/-- **(S2)**, for a set of rules that has the two rules `conseq`: a judgement derivable with the
rules is derivable with them after a renaming of its value variables. -/
theorem CDerOn.ren {j : CJudg T 𝓔} (h : CDerOn Sg 𝓔 Ax R j) {Δ : Ctx S} {ζ : Comp Δ}
    (ρ : MRen j.mark ζ) :
    CDerOn Sg 𝓔 Ax R (j.ren ρ) := by
  rw [← CJudg.subst_ofRen]
  exact h.subst hq hq' hlaw _

/-- **(S2) Weakening** by one variable, for a set of rules that has the two rules `conseq`. -/
theorem CDerOn.wk {j : CJudg T 𝓔} (h : CDerOn Sg 𝓔 Ax R j) (A : S.Ty) :
    CDerOn Sg 𝓔 Ax R (j.wk A) := by
  rw [CJudg.wk_eq_ren]
  exact h.ren hq hq' hlaw _

/-- **(S2) Weakening** by one ghost variable, for a set of rules that has the two rules `conseq`. -/
theorem CDerOn.wkG {j : CJudg T 𝓔} (h : CDerOn Sg 𝓔 Ax R j) (A : S.Ty) :
    CDerOn Sg 𝓔 Ax R (j.wkG A) := by
  rw [CJudg.wkG_eq_ren]
  exact h.ren hq hq' hlaw _

/-- (S2), for a region. -/
theorem CDerOn.ren_reg {μ : Mode} {l : S.LTy}
    {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L r P ε)) {ζ : Comp Δ} (ρ : MRen ξ ζ) :
    CDerOn Sg 𝓔 Ax R (.reg μ (L.ren ρ.all) (r.ren ρ) (P.ren ρ.all) (𝓔.ren ρ.all ε)) :=
  h.ren hq hq' hlaw ρ

/-- (S2), for a label term. -/
theorem CDerOn.ren_lab {μ : Mode} {l k : S.LTy}
    {L : LTyR T.parts Γ l} {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : CDerOn Sg 𝓔 Ax R (.lab μ L t M)) {ζ : Comp Δ} (ρ : MRen ξ ζ) :
    CDerOn Sg 𝓔 Ax R (.lab μ (L.ren ρ.all) (t.ren ρ) (M.ren ρ.all)) :=
  h.ren hq hq' hlaw ρ

/-- (S2) Weakening by one variable, for a region. -/
theorem CDerOn.wk_reg {μ : Mode} {l : S.LTy}
    {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L r P ε)) (A : S.Ty) :
    CDerOn Sg 𝓔 Ax R (.reg μ (L.wk (A := A)) r.wk P.wk (𝓔.wk ε)) :=
  h.wk hq hq' hlaw A

/-- (S2) Weakening by one ghost variable, for a region. -/
theorem CDerOn.wkG_reg {μ : Mode} {l : S.LTy}
    {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L r P ε)) (A : S.Ty) :
    CDerOn Sg 𝓔 Ax R (.reg μ (L.wk (A := A)) r.wkG P.wk (𝓔.wk ε)) :=
  h.wkG hq hq' hlaw A

/-- (S2) Weakening by one variable, for a label term. -/
theorem CDerOn.wk_lab {μ : Mode} {l k : S.LTy}
    {L : LTyR T.parts Γ l} {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : CDerOn Sg 𝓔 Ax R (.lab μ L t M)) (A : S.Ty) :
    CDerOn Sg 𝓔 Ax R (.lab μ (L.wk (A := A)) t.wk M.wk) :=
  h.wk hq hq' hlaw A

/-- (S2) Weakening by one ghost variable, for a label term. -/
theorem CDerOn.wkG_lab {μ : Mode} {l k : S.LTy}
    {L : LTyR T.parts Γ l} {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : CDerOn Sg 𝓔 Ax R (.lab μ L t M)) (A : S.Ty) :
    CDerOn Sg 𝓔 Ax R (.lab μ (L.wk (A := A)) t.wkG M.wk) :=
  h.wkG hq hq' hlaw A

/-- (S2) Weakening by one variable, for an equation of regions. -/
theorem CDerOn.wk_eqReg {b : Bool} {l : S.LTy}
    {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    (h : CDerOn Sg 𝓔 Ax R (.eqReg b L r r' P)) (A : S.Ty) :
    CDerOn Sg 𝓔 Ax R (.eqReg b (L.wk (A := A)) r.wk r'.wk P.wk) :=
  h.wk hq hq' hlaw A

/-- (S2) Weakening by one ghost variable, for an equation of regions. -/
theorem CDerOn.wkG_eqReg {b : Bool} {l : S.LTy}
    {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    (h : CDerOn Sg 𝓔 Ax R (.eqReg b L r r' P)) (A : S.Ty) :
    CDerOn Sg 𝓔 Ax R (.eqReg b (L.wk (A := A)) r.wkG r'.wkG P.wk) :=
  h.wkG hq hq' hlaw A

/-- (S2) Weakening by one variable, for an equation of label terms. -/
theorem CDerOn.wk_eqLab {b : Bool} {l k : S.LTy}
    {L : LTyR T.parts Γ l} {t t' : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : CDerOn Sg 𝓔 Ax R (.eqLab b L t t' M)) (A : S.Ty) :
    CDerOn Sg 𝓔 Ax R (.eqLab b (L.wk (A := A)) t.wk t'.wk M.wk) :=
  h.wk hq hq' hlaw A

/-- (S2) Weakening by one ghost variable, for an equation of label terms. -/
theorem CDerOn.wkG_eqLab {b : Bool} {l k : S.LTy}
    {L : LTyR T.parts Γ l} {t t' : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : CDerOn Sg 𝓔 Ax R (.eqLab b L t t' M)) (A : S.Ty) :
    CDerOn Sg 𝓔 Ax R (.eqLab b (L.wk (A := A)) t.wkG t'.wkG M.wk) :=
  h.wkG hq hq' hlaw A

end On

/-- **(S2), for typing without `eq-effect`**: for a set of rules that has `conseq` and no rule
`eq-effect`, a typing derivable with the rules is derivable with them after a renaming. -/
theorem CDerOn.ren_typing {R : Bool → CRuleD16 → Prop} (hq : R false .conseq)
    (hE : ¬ R false .eqEffectReg)
    (hE' : ¬ R false .eqEffectLab) {j : CJudg T 𝓔} (h : CDerOn Sg 𝓔 Ax R j) (hj : j.IsTy)
    {Δ : Ctx S} {ζ : Comp Δ} (ρ : MRen j.mark ζ) : CDerOn Sg 𝓔 Ax R (j.ren ρ) := by
  rw [← CJudg.subst_ofRen]
  exact h.subst_typing hq hE hE' hj _

/-- (S2) Weakening by one variable, for typing without `eq-effect`. -/
theorem CDerOn.wk_typing {R : Bool → CRuleD16 → Prop} (hq : R false .conseq)
    (hE : ¬ R false .eqEffectReg)
    (hE' : ¬ R false .eqEffectLab) {j : CJudg T 𝓔} (h : CDerOn Sg 𝓔 Ax R j) (hj : j.IsTy)
    (A : S.Ty) : CDerOn Sg 𝓔 Ax R (j.wk A) := by
  rw [CJudg.wk_eq_ren]
  exact h.ren_typing hq hE hE' hj _

/-- (S2) Weakening by one ghost variable, for typing without `eq-effect`. -/
theorem CDerOn.wkG_typing {R : Bool → CRuleD16 → Prop} (hq : R false .conseq)
    (hE : ¬ R false .eqEffectReg)
    (hE' : ¬ R false .eqEffectLab) {j : CJudg T 𝓔} (h : CDerOn Sg 𝓔 Ax R j) (hj : j.IsTy)
    (A : S.Ty) : CDerOn Sg 𝓔 Ax R (j.wkG A) := by
  rw [CJudg.wkG_eq_ren]
  exact h.ren_typing hq hE hE' hj _

section All

variable (hlaw : CLaw.SubstClosed 𝓔 Ax)

include hlaw

/-- **(S2) Weakening, for every renaming.**  A derivable judgement, of typing or of equality, is
derivable after a renaming of its value variables, if the laws are closed under substitution. -/
theorem CDer.ren {j : CJudg T 𝓔} (h : CDer Sg 𝓔 Ax j) {Δ : Ctx S} {ζ : Comp Δ}
    (ρ : MRen j.mark ζ) : CDer Sg 𝓔 Ax (j.ren ρ) :=
  (h.toOn.ren trivial (fun _ _ => trivial) (fun _ _ => hlaw) ρ).toCDer

/-- **(S2) Weakening** by one variable. -/
theorem CDer.wk {j : CJudg T 𝓔} (h : CDer Sg 𝓔 Ax j) (A : S.Ty) : CDer Sg 𝓔 Ax (j.wk A) :=
  (h.toOn.wk trivial (fun _ _ => trivial) (fun _ _ => hlaw) A).toCDer

/-- **(S2) Weakening** by one ghost variable. -/
theorem CDer.wkG {j : CJudg T 𝓔} (h : CDer Sg 𝓔 Ax j) (A : S.Ty) : CDer Sg 𝓔 Ax (j.wkG A) :=
  (h.toOn.wkG trivial (fun _ _ => trivial) (fun _ _ => hlaw) A).toCDer

/-- (S2) Weakening by one variable, for a region. -/
theorem CDer.wk_reg {μ : Mode} {l : S.LTy} {L : LTyR T.parts Γ l}
    {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ} (h : CDer Sg 𝓔 Ax (.reg μ L r P ε))
    (A : S.Ty) : CDer Sg 𝓔 Ax (.reg μ (L.wk (A := A)) r.wk P.wk (𝓔.wk ε)) :=
  h.wk hlaw A

/-- (S2) Weakening by one ghost variable, for a region. -/
theorem CDer.wkG_reg {μ : Mode} {l : S.LTy} {L : LTyR T.parts Γ l}
    {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ} (h : CDer Sg 𝓔 Ax (.reg μ L r P ε))
    (A : S.Ty) : CDer Sg 𝓔 Ax (.reg μ (L.wk (A := A)) r.wkG P.wk (𝓔.wk ε)) :=
  h.wkG hlaw A

/-- (S2) Weakening by one variable, for a label term. -/
theorem CDer.wk_lab {μ : Mode} {l k : S.LTy} {L : LTyR T.parts Γ l}
    {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k} (h : CDer Sg 𝓔 Ax (.lab μ L t M))
    (A : S.Ty) : CDer Sg 𝓔 Ax (.lab μ (L.wk (A := A)) t.wk M.wk) :=
  h.wk hlaw A

/-- (S2) Weakening by one ghost variable, for a label term. -/
theorem CDer.wkG_lab {μ : Mode} {l k : S.LTy} {L : LTyR T.parts Γ l}
    {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k} (h : CDer Sg 𝓔 Ax (.lab μ L t M))
    (A : S.Ty) : CDer Sg 𝓔 Ax (.lab μ (L.wk (A := A)) t.wkG M.wk) :=
  h.wkG hlaw A

/-- (S2) Weakening by one variable, for an equation of regions. -/
theorem CDer.wk_eqReg {b : Bool} {l : S.LTy} {L : LTyR T.parts Γ l}
    {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ} (h : CDer Sg 𝓔 Ax (.eqReg b L r r' P))
    (A : S.Ty) : CDer Sg 𝓔 Ax (.eqReg b (L.wk (A := A)) r.wk r'.wk P.wk) :=
  h.wk hlaw A

/-- (S2) Weakening by one ghost variable, for an equation of regions. -/
theorem CDer.wkG_eqReg {b : Bool} {l : S.LTy} {L : LTyR T.parts Γ l}
    {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ} (h : CDer Sg 𝓔 Ax (.eqReg b L r r' P))
    (A : S.Ty) : CDer Sg 𝓔 Ax (.eqReg b (L.wk (A := A)) r.wkG r'.wkG P.wk) :=
  h.wkG hlaw A

/-- (S2) Weakening by one variable, for an equation of label terms. -/
theorem CDer.wk_eqLab {b : Bool} {l k : S.LTy} {L : LTyR T.parts Γ l}
    {t t' : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k} (h : CDer Sg 𝓔 Ax (.eqLab b L t t' M))
    (A : S.Ty) : CDer Sg 𝓔 Ax (.eqLab b (L.wk (A := A)) t.wk t'.wk M.wk) :=
  h.wk hlaw A

/-- (S2) Weakening by one ghost variable, for an equation of label terms. -/
theorem CDer.wkG_eqLab {b : Bool} {l k : S.LTy} {L : LTyR T.parts Γ l}
    {t t' : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k} (h : CDer Sg 𝓔 Ax (.eqLab b L t t' M))
    (A : S.Ty) : CDer Sg 𝓔 Ax (.eqLab b (L.wk (A := A)) t.wkG t'.wkG M.wk) :=
  h.wkG hlaw A

end All

end Ref

end SSA.Designated
