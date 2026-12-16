module

public import Silmaril.SSA.KrishnaswamiValidity.Conc.MetaRen.Defs
import Silmaril.Proofs.SSA.KrishnaswamiValidity.Conc.MetaRen

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaRen.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {Γ Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ}

variable {T : ThrModelD16 I} {𝓔 : Graded.CEffAlg T} {Sg : SpecsD16 I} {Ax : CAx9BA T}

/-- A renaming of a judgement is a substitution. -/
theorem Graded.CJudg.subst_ofRen : (j : Graded.CJudg T 𝓔) → {Δ : Ctx S} → {ζ : Comp Δ} →
    (ρ : MRen j.mark ζ) → j.subst (MSubst.ofRen ρ) = j.ren ρ :=
  Graded.CJudg.proof_subst_ofRen

/-- Weakening of a judgement is the renaming that weakens. -/
theorem Graded.CJudg.wk_eq_ren (A : S.Ty) : (j : Graded.CJudg T 𝓔) →
    j.wk A = j.ren (ζ := j.mark.c (A := A)) MRen.wkC :=
  Graded.CJudg.proof_wk_eq_ren A

/-- Weakening of a judgement by a ghost variable is the renaming that weakens. -/
theorem Graded.CJudg.wkG_eq_ren (A : S.Ty) : (j : Graded.CJudg T 𝓔) →
    j.wkG A = j.ren (ζ := j.mark.g (A := A)) MRen.wkG :=
  Graded.CJudg.proof_wkG_eq_ren A

section On

variable {R : Bool → CRuleD16 → Prop} (hq : R false .conseq)
  (hq' : ∀ b, R b .congOpFresh → R b .eqConseq)
  (hlaw : ∀ b, R b .law → Graded.CLaw.SubstClosed 𝓔 Ax)

include hq hq' hlaw

/-- **(S2)**, for a set of rules that has the two rules `conseq`: a judgement derivable with the
rules is derivable with them after a renaming of its value variables. -/
theorem Graded.CDerOn.ren {j : Graded.CJudg T 𝓔} (h : Graded.CDerOn Sg 𝓔 Ax R j) {Δ : Ctx S} {ζ : Comp Δ}
    (ρ : MRen j.mark ζ) :
    Graded.CDerOn Sg 𝓔 Ax R (j.ren ρ) := by
  rw [← Graded.CJudg.subst_ofRen]
  exact h.subst hq hq' hlaw _

/-- **(S2) Weakening** by one variable, for a set of rules that has the two rules `conseq`. -/
theorem Graded.CDerOn.wk {j : Graded.CJudg T 𝓔} (h : Graded.CDerOn Sg 𝓔 Ax R j) (A : S.Ty) :
    Graded.CDerOn Sg 𝓔 Ax R (j.wk A) := by
  rw [Graded.CJudg.wk_eq_ren]
  exact h.ren hq hq' hlaw _

/-- **(S2) Weakening** by one ghost variable, for a set of rules that has the two rules `conseq`. -/
theorem Graded.CDerOn.wkG {j : Graded.CJudg T 𝓔} (h : Graded.CDerOn Sg 𝓔 Ax R j) (A : S.Ty) :
    Graded.CDerOn Sg 𝓔 Ax R (j.wkG A) := by
  rw [Graded.CJudg.wkG_eq_ren]
  exact h.ren hq hq' hlaw _

/-- (S2), for a region. -/
theorem Graded.CDerOn.ren_reg {μ : Mode} {l : S.LTy}
    {L : LTyRD16 T.parts Γ l} {r : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}
    (h : Graded.CDerOn Sg 𝓔 Ax R (.reg μ L r P ε)) {ζ : Comp Δ} (ρ : MRen ξ ζ) :
    Graded.CDerOn Sg 𝓔 Ax R (.reg μ (L.ren ρ.all) (r.ren ρ) (P.ren ρ.all) (𝓔.ren ρ.all ε)) :=
  h.ren hq hq' hlaw ρ

/-- (S2), for a label term. -/
theorem Graded.CDerOn.ren_lab {μ : Mode} {l k : S.LTy}
    {L : LTyRD16 T.parts Γ l} {t : CTm9BA T Γ ξ l (.lab k)} {M : LTyRD16 T.parts Γ k}
    (h : Graded.CDerOn Sg 𝓔 Ax R (.lab μ L t M)) {ζ : Comp Δ} (ρ : MRen ξ ζ) :
    Graded.CDerOn Sg 𝓔 Ax R (.lab μ (L.ren ρ.all) (t.ren ρ) (M.ren ρ.all)) :=
  h.ren hq hq' hlaw ρ

/-- (S2) Weakening by one variable, for a region. -/
theorem Graded.CDerOn.wk_reg {μ : Mode} {l : S.LTy}
    {L : LTyRD16 T.parts Γ l} {r : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}
    (h : Graded.CDerOn Sg 𝓔 Ax R (.reg μ L r P ε)) (A : S.Ty) :
    Graded.CDerOn Sg 𝓔 Ax R (.reg μ (L.wk (A := A)) r.wk P.wk (𝓔.wk ε)) :=
  h.wk hq hq' hlaw A

/-- (S2) Weakening by one ghost variable, for a region. -/
theorem Graded.CDerOn.wkG_reg {μ : Mode} {l : S.LTy}
    {L : LTyRD16 T.parts Γ l} {r : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}
    (h : Graded.CDerOn Sg 𝓔 Ax R (.reg μ L r P ε)) (A : S.Ty) :
    Graded.CDerOn Sg 𝓔 Ax R (.reg μ (L.wk (A := A)) r.wkG P.wk (𝓔.wk ε)) :=
  h.wkG hq hq' hlaw A

/-- (S2) Weakening by one variable, for a label term. -/
theorem Graded.CDerOn.wk_lab {μ : Mode} {l k : S.LTy}
    {L : LTyRD16 T.parts Γ l} {t : CTm9BA T Γ ξ l (.lab k)} {M : LTyRD16 T.parts Γ k}
    (h : Graded.CDerOn Sg 𝓔 Ax R (.lab μ L t M)) (A : S.Ty) :
    Graded.CDerOn Sg 𝓔 Ax R (.lab μ (L.wk (A := A)) t.wk M.wk) :=
  h.wk hq hq' hlaw A

/-- (S2) Weakening by one ghost variable, for a label term. -/
theorem Graded.CDerOn.wkG_lab {μ : Mode} {l k : S.LTy}
    {L : LTyRD16 T.parts Γ l} {t : CTm9BA T Γ ξ l (.lab k)} {M : LTyRD16 T.parts Γ k}
    (h : Graded.CDerOn Sg 𝓔 Ax R (.lab μ L t M)) (A : S.Ty) :
    Graded.CDerOn Sg 𝓔 Ax R (.lab μ (L.wk (A := A)) t.wkG M.wk) :=
  h.wkG hq hq' hlaw A

/-- (S2) Weakening by one variable, for an equation of regions. -/
theorem Graded.CDerOn.wk_eqReg {b : Bool} {l : S.LTy}
    {L : LTyRD16 T.parts Γ l} {r r' : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ}
    (h : Graded.CDerOn Sg 𝓔 Ax R (.eqReg b L r r' P)) (A : S.Ty) :
    Graded.CDerOn Sg 𝓔 Ax R (.eqReg b (L.wk (A := A)) r.wk r'.wk P.wk) :=
  h.wk hq hq' hlaw A

/-- (S2) Weakening by one ghost variable, for an equation of regions. -/
theorem Graded.CDerOn.wkG_eqReg {b : Bool} {l : S.LTy}
    {L : LTyRD16 T.parts Γ l} {r r' : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ}
    (h : Graded.CDerOn Sg 𝓔 Ax R (.eqReg b L r r' P)) (A : S.Ty) :
    Graded.CDerOn Sg 𝓔 Ax R (.eqReg b (L.wk (A := A)) r.wkG r'.wkG P.wk) :=
  h.wkG hq hq' hlaw A

/-- (S2) Weakening by one variable, for an equation of label terms. -/
theorem Graded.CDerOn.wk_eqLab {b : Bool} {l k : S.LTy}
    {L : LTyRD16 T.parts Γ l} {t t' : CTm9BA T Γ ξ l (.lab k)} {M : LTyRD16 T.parts Γ k}
    (h : Graded.CDerOn Sg 𝓔 Ax R (.eqLab b L t t' M)) (A : S.Ty) :
    Graded.CDerOn Sg 𝓔 Ax R (.eqLab b (L.wk (A := A)) t.wk t'.wk M.wk) :=
  h.wk hq hq' hlaw A

/-- (S2) Weakening by one ghost variable, for an equation of label terms. -/
theorem Graded.CDerOn.wkG_eqLab {b : Bool} {l k : S.LTy}
    {L : LTyRD16 T.parts Γ l} {t t' : CTm9BA T Γ ξ l (.lab k)} {M : LTyRD16 T.parts Γ k}
    (h : Graded.CDerOn Sg 𝓔 Ax R (.eqLab b L t t' M)) (A : S.Ty) :
    Graded.CDerOn Sg 𝓔 Ax R (.eqLab b (L.wk (A := A)) t.wkG t'.wkG M.wk) :=
  h.wkG hq hq' hlaw A

end On

/-- **(S2), for typing without `eq-effect`**: for a set of rules that has `conseq` and no rule
`eq-effect`, a typing derivable with the rules is derivable with them after a renaming. -/
theorem Graded.CDerOn.ren_typing {R : Bool → CRuleD16 → Prop} (hq : R false .conseq)
    (hE : ¬ R false .eqEffectReg)
    (hE' : ¬ R false .eqEffectLab) {j : Graded.CJudg T 𝓔} (h : Graded.CDerOn Sg 𝓔 Ax R j) (hj : j.IsTy)
    {Δ : Ctx S} {ζ : Comp Δ} (ρ : MRen j.mark ζ) : Graded.CDerOn Sg 𝓔 Ax R (j.ren ρ) := by
  rw [← Graded.CJudg.subst_ofRen]
  exact h.subst_typing hq hE hE' hj _

/-- (S2) Weakening by one variable, for typing without `eq-effect`. -/
theorem Graded.CDerOn.wk_typing {R : Bool → CRuleD16 → Prop} (hq : R false .conseq)
    (hE : ¬ R false .eqEffectReg)
    (hE' : ¬ R false .eqEffectLab) {j : Graded.CJudg T 𝓔} (h : Graded.CDerOn Sg 𝓔 Ax R j) (hj : j.IsTy)
    (A : S.Ty) : Graded.CDerOn Sg 𝓔 Ax R (j.wk A) := by
  rw [Graded.CJudg.wk_eq_ren]
  exact h.ren_typing hq hE hE' hj _

/-- (S2) Weakening by one ghost variable, for typing without `eq-effect`. -/
theorem Graded.CDerOn.wkG_typing {R : Bool → CRuleD16 → Prop} (hq : R false .conseq)
    (hE : ¬ R false .eqEffectReg)
    (hE' : ¬ R false .eqEffectLab) {j : Graded.CJudg T 𝓔} (h : Graded.CDerOn Sg 𝓔 Ax R j) (hj : j.IsTy)
    (A : S.Ty) : Graded.CDerOn Sg 𝓔 Ax R (j.wkG A) := by
  rw [Graded.CJudg.wkG_eq_ren]
  exact h.ren_typing hq hE hE' hj _

section All

variable (hlaw : Graded.CLaw.SubstClosed 𝓔 Ax)

include hlaw

/-- **(S2) Weakening, for every renaming.**  A derivable judgement, of typing or of equality, is
derivable after a renaming of its value variables, if the laws are closed under substitution. -/
theorem Graded.CDer.ren {j : Graded.CJudg T 𝓔} (h : Graded.CDer Sg 𝓔 Ax j) {Δ : Ctx S} {ζ : Comp Δ}
    (ρ : MRen j.mark ζ) : Graded.CDer Sg 𝓔 Ax (j.ren ρ) :=
  (h.toOn.ren trivial (fun _ _ => trivial) (fun _ _ => hlaw) ρ).toCDer

/-- **(S2) Weakening** by one variable. -/
theorem Graded.CDer.wk {j : Graded.CJudg T 𝓔} (h : Graded.CDer Sg 𝓔 Ax j) (A : S.Ty) : Graded.CDer Sg 𝓔 Ax (j.wk A) :=
  (h.toOn.wk trivial (fun _ _ => trivial) (fun _ _ => hlaw) A).toCDer

/-- **(S2) Weakening** by one ghost variable. -/
theorem Graded.CDer.wkG {j : Graded.CJudg T 𝓔} (h : Graded.CDer Sg 𝓔 Ax j) (A : S.Ty) : Graded.CDer Sg 𝓔 Ax (j.wkG A) :=
  (h.toOn.wkG trivial (fun _ _ => trivial) (fun _ _ => hlaw) A).toCDer

/-- (S2) Weakening by one variable, for a region. -/
theorem Graded.CDer.wk_reg {μ : Mode} {l : S.LTy} {L : LTyRD16 T.parts Γ l}
    {r : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ} (h : Graded.CDer Sg 𝓔 Ax (.reg μ L r P ε))
    (A : S.Ty) : Graded.CDer Sg 𝓔 Ax (.reg μ (L.wk (A := A)) r.wk P.wk (𝓔.wk ε)) :=
  h.wk hlaw A

/-- (S2) Weakening by one ghost variable, for a region. -/
theorem Graded.CDer.wkG_reg {μ : Mode} {l : S.LTy} {L : LTyRD16 T.parts Γ l}
    {r : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ} (h : Graded.CDer Sg 𝓔 Ax (.reg μ L r P ε))
    (A : S.Ty) : Graded.CDer Sg 𝓔 Ax (.reg μ (L.wk (A := A)) r.wkG P.wk (𝓔.wk ε)) :=
  h.wkG hlaw A

/-- (S2) Weakening by one variable, for a label term. -/
theorem Graded.CDer.wk_lab {μ : Mode} {l k : S.LTy} {L : LTyRD16 T.parts Γ l}
    {t : CTm9BA T Γ ξ l (.lab k)} {M : LTyRD16 T.parts Γ k} (h : Graded.CDer Sg 𝓔 Ax (.lab μ L t M))
    (A : S.Ty) : Graded.CDer Sg 𝓔 Ax (.lab μ (L.wk (A := A)) t.wk M.wk) :=
  h.wk hlaw A

/-- (S2) Weakening by one ghost variable, for a label term. -/
theorem Graded.CDer.wkG_lab {μ : Mode} {l k : S.LTy} {L : LTyRD16 T.parts Γ l}
    {t : CTm9BA T Γ ξ l (.lab k)} {M : LTyRD16 T.parts Γ k} (h : Graded.CDer Sg 𝓔 Ax (.lab μ L t M))
    (A : S.Ty) : Graded.CDer Sg 𝓔 Ax (.lab μ (L.wk (A := A)) t.wkG M.wk) :=
  h.wkG hlaw A

/-- (S2) Weakening by one variable, for an equation of regions. -/
theorem Graded.CDer.wk_eqReg {b : Bool} {l : S.LTy} {L : LTyRD16 T.parts Γ l}
    {r r' : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} (h : Graded.CDer Sg 𝓔 Ax (.eqReg b L r r' P))
    (A : S.Ty) : Graded.CDer Sg 𝓔 Ax (.eqReg b (L.wk (A := A)) r.wk r'.wk P.wk) :=
  h.wk hlaw A

/-- (S2) Weakening by one ghost variable, for an equation of regions. -/
theorem Graded.CDer.wkG_eqReg {b : Bool} {l : S.LTy} {L : LTyRD16 T.parts Γ l}
    {r r' : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} (h : Graded.CDer Sg 𝓔 Ax (.eqReg b L r r' P))
    (A : S.Ty) : Graded.CDer Sg 𝓔 Ax (.eqReg b (L.wk (A := A)) r.wkG r'.wkG P.wk) :=
  h.wkG hlaw A

/-- (S2) Weakening by one variable, for an equation of label terms. -/
theorem Graded.CDer.wk_eqLab {b : Bool} {l k : S.LTy} {L : LTyRD16 T.parts Γ l}
    {t t' : CTm9BA T Γ ξ l (.lab k)} {M : LTyRD16 T.parts Γ k} (h : Graded.CDer Sg 𝓔 Ax (.eqLab b L t t' M))
    (A : S.Ty) : Graded.CDer Sg 𝓔 Ax (.eqLab b (L.wk (A := A)) t.wk t'.wk M.wk) :=
  h.wk hlaw A

/-- (S2) Weakening by one ghost variable, for an equation of label terms. -/
theorem Graded.CDer.wkG_eqLab {b : Bool} {l k : S.LTy} {L : LTyRD16 T.parts Γ l}
    {t t' : CTm9BA T Γ ξ l (.lab k)} {M : LTyRD16 T.parts Γ k} (h : Graded.CDer Sg 𝓔 Ax (.eqLab b L t t' M))
    (A : S.Ty) : Graded.CDer Sg 𝓔 Ax (.eqLab b (L.wk (A := A)) t.wkG t'.wkG M.wk) :=
  h.wkG hlaw A

end All

end Ref

end SSA
