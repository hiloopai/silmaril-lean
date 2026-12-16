module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaRen.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Conc.MetaRen

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaRen.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ Δ : Ctx S}

variable {T : ThrModel I} {𝓔 : CEffAlgRev T} {Sg : Specs I} {Ax : CAx T}

/-- A renaming of a judgement is a substitution. -/
theorem CJudgRev.subst_ofRen : (j : CJudgRev T 𝓔) → {Δ : Ctx S} → (ρ : Ren j.ctx Δ) →
    j.subst (Subst.ofRen ρ) = j.ren ρ :=
  CJudgRev.proof_subst_ofRen

/-- Weakening of a judgement is the renaming that weakens. -/
theorem CJudgRev.wk_eq_ren (A : S.Ty) : (j : CJudgRev T 𝓔) →
    j.wk A = j.ren (Δ := A :: j.ctx) Ren.wk :=
  CJudgRev.proof_wk_eq_ren A

section On

variable {R : CRuleRev → Prop} (hq : R .conseq) (hq' : R .congOpFresh ∨ R .congNew → R .eqConseq)
  (hlaw : R .law → CLawRev.SubstClosed 𝓔 Ax)

include hq hq' hlaw

/-- **(S2)**, for a set of rules that has the two rules `conseq`: a judgement derivable with the
rules is derivable with them after a renaming of its value variables. -/
theorem CDerOnRev.ren {j : CJudgRev T 𝓔} (h : CDerOnRev Sg 𝓔 Ax R j) {Δ : Ctx S} (ρ : Ren j.ctx Δ) :
    CDerOnRev Sg 𝓔 Ax R (j.ren ρ) := by
  rw [← CJudgRev.subst_ofRen]
  exact h.subst hq hq' hlaw _

/-- **(S2) Weakening** by one variable, for a set of rules that has the two rules `conseq`. -/
theorem CDerOnRev.wk {j : CJudgRev T 𝓔} (h : CDerOnRev Sg 𝓔 Ax R j) (A : S.Ty) :
    CDerOnRev Sg 𝓔 Ax R (j.wk A) := by
  rw [CJudgRev.wk_eq_ren]
  exact h.ren hq hq' hlaw _

/-- (S2), for a region. -/
theorem CDerOnRev.ren_reg {μ : Mode} {l : S.LTy}
    {L : LTyR T.parts Γ l} {r : CTm T Γ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CDerOnRev Sg 𝓔 Ax R (.reg μ L r P ε)) (ρ : Ren Γ Δ) :
    CDerOnRev Sg 𝓔 Ax R (.reg μ (L.ren ρ) (r.ren ρ) (P.ren ρ) (𝓔.ren ρ ε)) :=
  h.ren hq hq' hlaw ρ

/-- (S2), for a label term. -/
theorem CDerOnRev.ren_lab {μ : Mode} {l k : S.LTy}
    {L : LTyR T.parts Γ l} {t : CTm T Γ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : CDerOnRev Sg 𝓔 Ax R (.lab μ L t M)) (ρ : Ren Γ Δ) :
    CDerOnRev Sg 𝓔 Ax R (.lab μ (L.ren ρ) (t.ren ρ) (M.ren ρ)) :=
  h.ren hq hq' hlaw ρ

/-- (S2) Weakening by one variable, for a region. -/
theorem CDerOnRev.wk_reg {μ : Mode} {l : S.LTy}
    {L : LTyR T.parts Γ l} {r : CTm T Γ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CDerOnRev Sg 𝓔 Ax R (.reg μ L r P ε)) (A : S.Ty) :
    CDerOnRev Sg 𝓔 Ax R (.reg μ (L.wk (A := A)) r.wk P.wk (𝓔.wk ε)) :=
  h.wk hq hq' hlaw A

/-- (S2) Weakening by one variable, for a label term. -/
theorem CDerOnRev.wk_lab {μ : Mode} {l k : S.LTy}
    {L : LTyR T.parts Γ l} {t : CTm T Γ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : CDerOnRev Sg 𝓔 Ax R (.lab μ L t M)) (A : S.Ty) :
    CDerOnRev Sg 𝓔 Ax R (.lab μ (L.wk (A := A)) t.wk M.wk) :=
  h.wk hq hq' hlaw A

/-- (S2) Weakening by one variable, for an equation of regions. -/
theorem CDerOnRev.wk_eqReg {b : Bool} {l : S.LTy}
    {L : LTyR T.parts Γ l} {r r' : CTm T Γ l .reg} {P : CAssn T Γ}
    (h : CDerOnRev Sg 𝓔 Ax R (.eqReg b L r r' P)) (A : S.Ty) :
    CDerOnRev Sg 𝓔 Ax R (.eqReg b (L.wk (A := A)) r.wk r'.wk P.wk) :=
  h.wk hq hq' hlaw A

/-- (S2) Weakening by one variable, for an equation of label terms. -/
theorem CDerOnRev.wk_eqLab {b : Bool} {l k : S.LTy}
    {L : LTyR T.parts Γ l} {t t' : CTm T Γ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : CDerOnRev Sg 𝓔 Ax R (.eqLab b L t t' M)) (A : S.Ty) :
    CDerOnRev Sg 𝓔 Ax R (.eqLab b (L.wk (A := A)) t.wk t'.wk M.wk) :=
  h.wk hq hq' hlaw A

end On

/-- **(S2), for typing without `eq-effect`**: for a set of rules that has `conseq` and no rule
`eq-effect`, a typing derivable with the rules is derivable with them after a renaming. -/
theorem CDerOnRev.ren_typing {R : CRuleRev → Prop} (hq : R .conseq) (hE : ¬ R .eqEffectReg)
    (hE' : ¬ R .eqEffectLab) {j : CJudgRev T 𝓔} (h : CDerOnRev Sg 𝓔 Ax R j) (hj : j.IsTy)
    {Δ : Ctx S} (ρ : Ren j.ctx Δ) : CDerOnRev Sg 𝓔 Ax R (j.ren ρ) := by
  rw [← CJudgRev.subst_ofRen]
  exact h.subst_typing hq hE hE' hj _

/-- (S2) Weakening by one variable, for typing without `eq-effect`. -/
theorem CDerOnRev.wk_typing {R : CRuleRev → Prop} (hq : R .conseq) (hE : ¬ R .eqEffectReg)
    (hE' : ¬ R .eqEffectLab) {j : CJudgRev T 𝓔} (h : CDerOnRev Sg 𝓔 Ax R j) (hj : j.IsTy)
    (A : S.Ty) : CDerOnRev Sg 𝓔 Ax R (j.wk A) := by
  rw [CJudgRev.wk_eq_ren]
  exact h.ren_typing hq hE hE' hj _

section All

variable (hlaw : CLawRev.SubstClosed 𝓔 Ax)

include hlaw

/-- **(S2) Weakening, for every renaming.**  A derivable judgement, of typing or of equality, is
derivable after a renaming of its value variables, if the laws are closed under substitution. -/
theorem CDerRev.ren {j : CJudgRev T 𝓔} (h : CDerRev Sg 𝓔 Ax j) {Δ : Ctx S}
    (ρ : Ren j.ctx Δ) : CDerRev Sg 𝓔 Ax (j.ren ρ) :=
  (h.toOn.ren trivial (fun _ => trivial) (fun _ => hlaw) ρ).toCDer

/-- **(S2) Weakening** by one variable. -/
theorem CDerRev.wk {j : CJudgRev T 𝓔} (h : CDerRev Sg 𝓔 Ax j) (A : S.Ty) : CDerRev Sg 𝓔 Ax (j.wk A) :=
  (h.toOn.wk trivial (fun _ => trivial) (fun _ => hlaw) A).toCDer

/-- (S2) Weakening by one variable, for a region. -/
theorem CDerRev.wk_reg {μ : Mode} {l : S.LTy} {L : LTyR T.parts Γ l}
    {r : CTm T Γ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ} (h : CDerRev Sg 𝓔 Ax (.reg μ L r P ε))
    (A : S.Ty) : CDerRev Sg 𝓔 Ax (.reg μ (L.wk (A := A)) r.wk P.wk (𝓔.wk ε)) :=
  h.wk hlaw A

/-- (S2) Weakening by one variable, for a label term. -/
theorem CDerRev.wk_lab {μ : Mode} {l k : S.LTy} {L : LTyR T.parts Γ l}
    {t : CTm T Γ l (.lab k)} {M : LTyR T.parts Γ k} (h : CDerRev Sg 𝓔 Ax (.lab μ L t M))
    (A : S.Ty) : CDerRev Sg 𝓔 Ax (.lab μ (L.wk (A := A)) t.wk M.wk) :=
  h.wk hlaw A

/-- (S2) Weakening by one variable, for an equation of regions. -/
theorem CDerRev.wk_eqReg {b : Bool} {l : S.LTy} {L : LTyR T.parts Γ l}
    {r r' : CTm T Γ l .reg} {P : CAssn T Γ} (h : CDerRev Sg 𝓔 Ax (.eqReg b L r r' P))
    (A : S.Ty) : CDerRev Sg 𝓔 Ax (.eqReg b (L.wk (A := A)) r.wk r'.wk P.wk) :=
  h.wk hlaw A

/-- (S2) Weakening by one variable, for an equation of label terms. -/
theorem CDerRev.wk_eqLab {b : Bool} {l k : S.LTy} {L : LTyR T.parts Γ l}
    {t t' : CTm T Γ l (.lab k)} {M : LTyR T.parts Γ k} (h : CDerRev Sg 𝓔 Ax (.eqLab b L t t' M))
    (A : S.Ty) : CDerRev Sg 𝓔 Ax (.eqLab b (L.wk (A := A)) t.wk t'.wk M.wk) :=
  h.wk hlaw A

end All

end Ref

end SSA
