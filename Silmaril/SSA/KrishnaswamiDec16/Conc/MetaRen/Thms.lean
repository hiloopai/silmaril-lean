module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaRen.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Conc.MetaRen

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaRen.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {Γ Δ : Ctx S}

/-- A renaming of a label type is a substitution. -/
theorem LTyRD16.substS_ofRen (ρ : Ren Γ Δ) : {l : S.LTy} → (L : LTyRD16 I Γ l) →
    L.substS (Subst.ofRen ρ) = L.ren ρ :=
  @LTyRD16.proof_substS_ofRen 𝔸 _ _ S W _ I Γ Δ ρ

/-- Weakening of an assertion is the renaming that weakens. -/
theorem AssnD16.wk_eq_ren {A : S.Ty} (P : AssnD16 I Γ) : P.wk (A := A) = P.ren Ren.wk :=
  AssnD16.proof_wk_eq_ren P

/-- Weakening of a label type is the renaming that weakens. -/
theorem LTyRD16.wk_eq_ren {A : S.Ty} : {l : S.LTy} → (L : LTyRD16 I Γ l) →
    L.wk (A := A) = L.ren Ren.wk :=
  @LTyRD16.proof_wk_eq_ren 𝔸 _ _ S W _ I Γ A

variable {T : ThrModelD16 I} {𝓔 : CEffAlgD16 T} {Sg : SpecsD16 I} {Ax : CAxD16 T}

/-- A renaming of a judgement is a substitution. -/
theorem CJudgD16.subst_ofRen : (j : CJudgD16 T 𝓔) → {Δ : Ctx S} → (ρ : Ren j.ctx Δ) →
    j.subst (Subst.ofRen ρ) = j.ren ρ :=
  CJudgD16.proof_subst_ofRen

/-- Weakening of a judgement is the renaming that weakens. -/
theorem CJudgD16.wk_eq_ren (A : S.Ty) : (j : CJudgD16 T 𝓔) →
    j.wk A = j.ren (Δ := A :: j.ctx) Ren.wk :=
  CJudgD16.proof_wk_eq_ren A

section On

variable {R : Bool → CRuleD16 → Prop} (hq : R false .conseq)
  (hq' : ∀ b, R b .congOpFresh → R b .eqConseq)
  (hlaw : ∀ b, R b .law → CLawD16.SubstClosed 𝓔 Ax)

include hq hq' hlaw

/-- **(S2)**, for a set of rules that has the two rules `conseq`: a judgement derivable with the
rules is derivable with them after a renaming of its value variables. -/
theorem CDerOnD16.ren {j : CJudgD16 T 𝓔} (h : CDerOnD16 Sg 𝓔 Ax R j) {Δ : Ctx S} (ρ : Ren j.ctx Δ) :
    CDerOnD16 Sg 𝓔 Ax R (j.ren ρ) := by
  rw [← CJudgD16.subst_ofRen]
  exact h.subst hq hq' hlaw _

/-- **(S2) Weakening** by one variable, for a set of rules that has the two rules `conseq`. -/
theorem CDerOnD16.wk {j : CJudgD16 T 𝓔} (h : CDerOnD16 Sg 𝓔 Ax R j) (A : S.Ty) :
    CDerOnD16 Sg 𝓔 Ax R (j.wk A) := by
  rw [CJudgD16.wk_eq_ren]
  exact h.ren hq hq' hlaw _

/-- (S2), for a region. -/
theorem CDerOnD16.ren_reg {μ : Mode} {l : S.LTy}
    {L : LTyRD16 T.parts Γ l} {r : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}
    (h : CDerOnD16 Sg 𝓔 Ax R (.reg μ L r P ε)) (ρ : Ren Γ Δ) :
    CDerOnD16 Sg 𝓔 Ax R (.reg μ (L.ren ρ) (r.ren ρ) (P.ren ρ) (𝓔.ren ρ ε)) :=
  h.ren hq hq' hlaw ρ

/-- (S2), for a label term. -/
theorem CDerOnD16.ren_lab {μ : Mode} {l k : S.LTy}
    {L : LTyRD16 T.parts Γ l} {t : CTmD16 T Γ l (.lab k)} {M : LTyRD16 T.parts Γ k}
    (h : CDerOnD16 Sg 𝓔 Ax R (.lab μ L t M)) (ρ : Ren Γ Δ) :
    CDerOnD16 Sg 𝓔 Ax R (.lab μ (L.ren ρ) (t.ren ρ) (M.ren ρ)) :=
  h.ren hq hq' hlaw ρ

/-- (S2) Weakening by one variable, for a region. -/
theorem CDerOnD16.wk_reg {μ : Mode} {l : S.LTy}
    {L : LTyRD16 T.parts Γ l} {r : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}
    (h : CDerOnD16 Sg 𝓔 Ax R (.reg μ L r P ε)) (A : S.Ty) :
    CDerOnD16 Sg 𝓔 Ax R (.reg μ (L.wk (A := A)) r.wk P.wk (𝓔.wk ε)) :=
  h.wk hq hq' hlaw A

/-- (S2) Weakening by one variable, for a label term. -/
theorem CDerOnD16.wk_lab {μ : Mode} {l k : S.LTy}
    {L : LTyRD16 T.parts Γ l} {t : CTmD16 T Γ l (.lab k)} {M : LTyRD16 T.parts Γ k}
    (h : CDerOnD16 Sg 𝓔 Ax R (.lab μ L t M)) (A : S.Ty) :
    CDerOnD16 Sg 𝓔 Ax R (.lab μ (L.wk (A := A)) t.wk M.wk) :=
  h.wk hq hq' hlaw A

/-- (S2) Weakening by one variable, for an equation of regions. -/
theorem CDerOnD16.wk_eqReg {b : Bool} {l : S.LTy}
    {L : LTyRD16 T.parts Γ l} {r r' : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ}
    (h : CDerOnD16 Sg 𝓔 Ax R (.eqReg b L r r' P)) (A : S.Ty) :
    CDerOnD16 Sg 𝓔 Ax R (.eqReg b (L.wk (A := A)) r.wk r'.wk P.wk) :=
  h.wk hq hq' hlaw A

/-- (S2) Weakening by one variable, for an equation of label terms. -/
theorem CDerOnD16.wk_eqLab {b : Bool} {l k : S.LTy}
    {L : LTyRD16 T.parts Γ l} {t t' : CTmD16 T Γ l (.lab k)} {M : LTyRD16 T.parts Γ k}
    (h : CDerOnD16 Sg 𝓔 Ax R (.eqLab b L t t' M)) (A : S.Ty) :
    CDerOnD16 Sg 𝓔 Ax R (.eqLab b (L.wk (A := A)) t.wk t'.wk M.wk) :=
  h.wk hq hq' hlaw A

end On

/-- **(S2), for typing without `eq-effect`**: for a set of rules that has `conseq` and no rule
`eq-effect`, a typing derivable with the rules is derivable with them after a renaming. -/
theorem CDerOnD16.ren_typing {R : Bool → CRuleD16 → Prop} (hq : R false .conseq)
    (hE : ¬ R false .eqEffectReg)
    (hE' : ¬ R false .eqEffectLab) {j : CJudgD16 T 𝓔} (h : CDerOnD16 Sg 𝓔 Ax R j) (hj : j.IsTy)
    {Δ : Ctx S} (ρ : Ren j.ctx Δ) : CDerOnD16 Sg 𝓔 Ax R (j.ren ρ) := by
  rw [← CJudgD16.subst_ofRen]
  exact h.subst_typing hq hE hE' hj _

/-- (S2) Weakening by one variable, for typing without `eq-effect`. -/
theorem CDerOnD16.wk_typing {R : Bool → CRuleD16 → Prop} (hq : R false .conseq)
    (hE : ¬ R false .eqEffectReg)
    (hE' : ¬ R false .eqEffectLab) {j : CJudgD16 T 𝓔} (h : CDerOnD16 Sg 𝓔 Ax R j) (hj : j.IsTy)
    (A : S.Ty) : CDerOnD16 Sg 𝓔 Ax R (j.wk A) := by
  rw [CJudgD16.wk_eq_ren]
  exact h.ren_typing hq hE hE' hj _

section All

variable (hlaw : CLawD16.SubstClosed 𝓔 Ax)

include hlaw

/-- **(S2) Weakening, for every renaming.**  A derivable judgement, of typing or of equality, is
derivable after a renaming of its value variables, if the laws are closed under substitution. -/
theorem CDerD16.ren {j : CJudgD16 T 𝓔} (h : CDerD16 Sg 𝓔 Ax j) {Δ : Ctx S}
    (ρ : Ren j.ctx Δ) : CDerD16 Sg 𝓔 Ax (j.ren ρ) :=
  (h.toOn.ren trivial (fun _ _ => trivial) (fun _ _ => hlaw) ρ).toCDer

/-- **(S2) Weakening** by one variable. -/
theorem CDerD16.wk {j : CJudgD16 T 𝓔} (h : CDerD16 Sg 𝓔 Ax j) (A : S.Ty) : CDerD16 Sg 𝓔 Ax (j.wk A) :=
  (h.toOn.wk trivial (fun _ _ => trivial) (fun _ _ => hlaw) A).toCDer

/-- (S2) Weakening by one variable, for a region. -/
theorem CDerD16.wk_reg {μ : Mode} {l : S.LTy} {L : LTyRD16 T.parts Γ l}
    {r : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ} (h : CDerD16 Sg 𝓔 Ax (.reg μ L r P ε))
    (A : S.Ty) : CDerD16 Sg 𝓔 Ax (.reg μ (L.wk (A := A)) r.wk P.wk (𝓔.wk ε)) :=
  h.wk hlaw A

/-- (S2) Weakening by one variable, for a label term. -/
theorem CDerD16.wk_lab {μ : Mode} {l k : S.LTy} {L : LTyRD16 T.parts Γ l}
    {t : CTmD16 T Γ l (.lab k)} {M : LTyRD16 T.parts Γ k} (h : CDerD16 Sg 𝓔 Ax (.lab μ L t M))
    (A : S.Ty) : CDerD16 Sg 𝓔 Ax (.lab μ (L.wk (A := A)) t.wk M.wk) :=
  h.wk hlaw A

/-- (S2) Weakening by one variable, for an equation of regions. -/
theorem CDerD16.wk_eqReg {b : Bool} {l : S.LTy} {L : LTyRD16 T.parts Γ l}
    {r r' : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ} (h : CDerD16 Sg 𝓔 Ax (.eqReg b L r r' P))
    (A : S.Ty) : CDerD16 Sg 𝓔 Ax (.eqReg b (L.wk (A := A)) r.wk r'.wk P.wk) :=
  h.wk hlaw A

/-- (S2) Weakening by one variable, for an equation of label terms. -/
theorem CDerD16.wk_eqLab {b : Bool} {l k : S.LTy} {L : LTyRD16 T.parts Γ l}
    {t t' : CTmD16 T Γ l (.lab k)} {M : LTyRD16 T.parts Γ k} (h : CDerD16 Sg 𝓔 Ax (.eqLab b L t t' M))
    (A : S.Ty) : CDerD16 Sg 𝓔 Ax (.eqLab b (L.wk (A := A)) t.wk t'.wk M.wk) :=
  h.wk hlaw A

end All

end Ref

end SSA
