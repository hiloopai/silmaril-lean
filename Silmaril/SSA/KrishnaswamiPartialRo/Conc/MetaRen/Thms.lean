module

public import Silmaril.SSA.KrishnaswamiPartialRo.Conc.MetaRen.Defs
import Silmaril.Proofs.SSA.KrishnaswamiPartialRo.Conc.MetaRen

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaRen.lean
   Revision 60339516e2b6f1faa0aac140207081adfca4c53e. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.V60339516

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Specified.Ref (OpSpecs)

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {Γ Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ}

variable {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {Sg : OpSpecs T} {Ax : CAx T}

theorem CJudg.wkG_eq_ren (A : S.Ty) : (j : CJudg T 𝓔) →
    CJudg.wkG A j = j.ren (ζ := j.mark.g (A := A)) MRen.wkG :=
  CJudg.proof_wkG_eq_ren A

section On

variable {R : Bool → CRuleD16 → Prop} (hq : R false .conseq)
  (hq' : ∀ b, R b .congOpFresh → R b .eqConseq)
  (hlaw : ∀ b, R b .law → Vff77e904.Ref.CLaw.SubstClosed 𝓔 Ax)

include hq hq' hlaw

theorem CDerOn.ren {j : CJudg T 𝓔} (h : CDerOn Sg 𝓔 Ax R j) {Δ : Ctx S} {ζ : Comp Δ}
    (ρ : MRen j.mark ζ) :
    CDerOn Sg 𝓔 Ax R (j.ren ρ) := by
  rw [← Vff77e904.Ref.CJudg.subst_ofRen]
  exact h.subst hq hq' hlaw _

theorem CDerOn.wk {j : CJudg T 𝓔} (h : CDerOn Sg 𝓔 Ax R j) (A : S.Ty) :
    CDerOn Sg 𝓔 Ax R (j.wk A) := by
  rw [Vff77e904.Ref.CJudg.wk_eq_ren]
  exact h.ren hq hq' hlaw _

theorem CDerOn.wkG {j : CJudg T 𝓔} (h : CDerOn Sg 𝓔 Ax R j) (A : S.Ty) :
    CDerOn Sg 𝓔 Ax R (CJudg.wkG A j) := by
  rw [CJudg.wkG_eq_ren]
  exact h.ren hq hq' hlaw _

theorem CDerOn.ren_reg {μ : Mode} {l : S.LTy}
    {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L r P ε)) {ζ : Comp Δ} (ρ : MRen ξ ζ) :
    CDerOn Sg 𝓔 Ax R (.reg μ (L.ren ρ.all) (r.ren ρ) (P.ren ρ.all) (𝓔.ren ρ.all ε)) :=
  h.ren hq hq' hlaw ρ

theorem CDerOn.ren_lab {μ : Mode} {l k : S.LTy}
    {L : LTyR T.parts Γ l} {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : CDerOn Sg 𝓔 Ax R (.lab μ L t M)) {ζ : Comp Δ} (ρ : MRen ξ ζ) :
    CDerOn Sg 𝓔 Ax R (.lab μ (L.ren ρ.all) (t.ren ρ) (M.ren ρ.all)) :=
  h.ren hq hq' hlaw ρ

theorem CDerOn.wk_reg {μ : Mode} {l : S.LTy}
    {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L r P ε)) (A : S.Ty) :
    CDerOn Sg 𝓔 Ax R (.reg μ (L.wk (A := A)) r.wk P.wk (𝓔.wk ε)) :=
  h.wk hq hq' hlaw A

theorem CDerOn.wkG_reg {μ : Mode} {l : S.LTy}
    {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L r P ε)) (A : S.Ty) :
    CDerOn Sg 𝓔 Ax R (.reg μ (L.wk (A := A)) r.wkG P.wk (𝓔.wk ε)) :=
  h.wkG hq hq' hlaw A

theorem CDerOn.wk_lab {μ : Mode} {l k : S.LTy}
    {L : LTyR T.parts Γ l} {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : CDerOn Sg 𝓔 Ax R (.lab μ L t M)) (A : S.Ty) :
    CDerOn Sg 𝓔 Ax R (.lab μ (L.wk (A := A)) t.wk M.wk) :=
  h.wk hq hq' hlaw A

theorem CDerOn.wkG_lab {μ : Mode} {l k : S.LTy}
    {L : LTyR T.parts Γ l} {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : CDerOn Sg 𝓔 Ax R (.lab μ L t M)) (A : S.Ty) :
    CDerOn Sg 𝓔 Ax R (.lab μ (L.wk (A := A)) t.wkG M.wk) :=
  h.wkG hq hq' hlaw A

theorem CDerOn.wk_eqReg {b : Bool} {l : S.LTy}
    {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    (h : CDerOn Sg 𝓔 Ax R (.eqReg b L r r' P)) (A : S.Ty) :
    CDerOn Sg 𝓔 Ax R (.eqReg b (L.wk (A := A)) r.wk r'.wk P.wk) :=
  h.wk hq hq' hlaw A

theorem CDerOn.wkG_eqReg {b : Bool} {l : S.LTy}
    {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    (h : CDerOn Sg 𝓔 Ax R (.eqReg b L r r' P)) (A : S.Ty) :
    CDerOn Sg 𝓔 Ax R (.eqReg b (L.wk (A := A)) r.wkG r'.wkG P.wk) :=
  h.wkG hq hq' hlaw A

theorem CDerOn.wk_eqLab {b : Bool} {l k : S.LTy}
    {L : LTyR T.parts Γ l} {t t' : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : CDerOn Sg 𝓔 Ax R (.eqLab b L t t' M)) (A : S.Ty) :
    CDerOn Sg 𝓔 Ax R (.eqLab b (L.wk (A := A)) t.wk t'.wk M.wk) :=
  h.wk hq hq' hlaw A

theorem CDerOn.wkG_eqLab {b : Bool} {l k : S.LTy}
    {L : LTyR T.parts Γ l} {t t' : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : CDerOn Sg 𝓔 Ax R (.eqLab b L t t' M)) (A : S.Ty) :
    CDerOn Sg 𝓔 Ax R (.eqLab b (L.wk (A := A)) t.wkG t'.wkG M.wk) :=
  h.wkG hq hq' hlaw A

end On

theorem CDerOn.ren_typing {R : Bool → CRuleD16 → Prop} (hq : R false .conseq)
    (hE : ¬ R false .eqEffectReg)
    (hE' : ¬ R false .eqEffectLab) {j : CJudg T 𝓔} (h : CDerOn Sg 𝓔 Ax R j) (hj : j.IsTy)
    {Δ : Ctx S} {ζ : Comp Δ} (ρ : MRen j.mark ζ) : CDerOn Sg 𝓔 Ax R (j.ren ρ) := by
  rw [← Vff77e904.Ref.CJudg.subst_ofRen]
  exact h.subst_typing hq hE hE' hj _

theorem CDerOn.wk_typing {R : Bool → CRuleD16 → Prop} (hq : R false .conseq)
    (hE : ¬ R false .eqEffectReg)
    (hE' : ¬ R false .eqEffectLab) {j : CJudg T 𝓔} (h : CDerOn Sg 𝓔 Ax R j) (hj : j.IsTy)
    (A : S.Ty) : CDerOn Sg 𝓔 Ax R (j.wk A) := by
  rw [Vff77e904.Ref.CJudg.wk_eq_ren]
  exact h.ren_typing hq hE hE' hj _

theorem CDerOn.wkG_typing {R : Bool → CRuleD16 → Prop} (hq : R false .conseq)
    (hE : ¬ R false .eqEffectReg)
    (hE' : ¬ R false .eqEffectLab) {j : CJudg T 𝓔} (h : CDerOn Sg 𝓔 Ax R j) (hj : j.IsTy)
    (A : S.Ty) : CDerOn Sg 𝓔 Ax R (CJudg.wkG A j) := by
  rw [CJudg.wkG_eq_ren]
  exact h.ren_typing hq hE hE' hj _

section All

variable (hlaw : Vff77e904.Ref.CLaw.SubstClosed 𝓔 Ax)

include hlaw

theorem CDer.ren {j : CJudg T 𝓔} (h : CDer Sg 𝓔 Ax j) {Δ : Ctx S} {ζ : Comp Δ}
    (ρ : MRen j.mark ζ) : CDer Sg 𝓔 Ax (j.ren ρ) :=
  (h.toOn.ren trivial (fun _ _ => trivial) (fun _ _ => hlaw) ρ).toCDer

theorem CDer.wk {j : CJudg T 𝓔} (h : CDer Sg 𝓔 Ax j) (A : S.Ty) : CDer Sg 𝓔 Ax (j.wk A) :=
  (h.toOn.wk trivial (fun _ _ => trivial) (fun _ _ => hlaw) A).toCDer

theorem CDer.wkG {j : CJudg T 𝓔} (h : CDer Sg 𝓔 Ax j) (A : S.Ty) : CDer Sg 𝓔 Ax (CJudg.wkG A j) :=
  (h.toOn.wkG trivial (fun _ _ => trivial) (fun _ _ => hlaw) A).toCDer

theorem CDer.wk_reg {μ : Mode} {l : S.LTy} {L : LTyR T.parts Γ l}
    {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ} (h : CDer Sg 𝓔 Ax (.reg μ L r P ε))
    (A : S.Ty) : CDer Sg 𝓔 Ax (.reg μ (L.wk (A := A)) r.wk P.wk (𝓔.wk ε)) :=
  h.wk hlaw A

theorem CDer.wkG_reg {μ : Mode} {l : S.LTy} {L : LTyR T.parts Γ l}
    {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ} (h : CDer Sg 𝓔 Ax (.reg μ L r P ε))
    (A : S.Ty) : CDer Sg 𝓔 Ax (.reg μ (L.wk (A := A)) r.wkG P.wk (𝓔.wk ε)) :=
  h.wkG hlaw A

theorem CDer.wk_lab {μ : Mode} {l k : S.LTy} {L : LTyR T.parts Γ l}
    {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k} (h : CDer Sg 𝓔 Ax (.lab μ L t M))
    (A : S.Ty) : CDer Sg 𝓔 Ax (.lab μ (L.wk (A := A)) t.wk M.wk) :=
  h.wk hlaw A

theorem CDer.wkG_lab {μ : Mode} {l k : S.LTy} {L : LTyR T.parts Γ l}
    {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k} (h : CDer Sg 𝓔 Ax (.lab μ L t M))
    (A : S.Ty) : CDer Sg 𝓔 Ax (.lab μ (L.wk (A := A)) t.wkG M.wk) :=
  h.wkG hlaw A

theorem CDer.wk_eqReg {b : Bool} {l : S.LTy} {L : LTyR T.parts Γ l}
    {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ} (h : CDer Sg 𝓔 Ax (.eqReg b L r r' P))
    (A : S.Ty) : CDer Sg 𝓔 Ax (.eqReg b (L.wk (A := A)) r.wk r'.wk P.wk) :=
  h.wk hlaw A

theorem CDer.wkG_eqReg {b : Bool} {l : S.LTy} {L : LTyR T.parts Γ l}
    {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ} (h : CDer Sg 𝓔 Ax (.eqReg b L r r' P))
    (A : S.Ty) : CDer Sg 𝓔 Ax (.eqReg b (L.wk (A := A)) r.wkG r'.wkG P.wk) :=
  h.wkG hlaw A

theorem CDer.wk_eqLab {b : Bool} {l k : S.LTy} {L : LTyR T.parts Γ l}
    {t t' : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k} (h : CDer Sg 𝓔 Ax (.eqLab b L t t' M))
    (A : S.Ty) : CDer Sg 𝓔 Ax (.eqLab b (L.wk (A := A)) t.wk t'.wk M.wk) :=
  h.wk hlaw A

theorem CDer.wkG_eqLab {b : Bool} {l k : S.LTy} {L : LTyR T.parts Γ l}
    {t t' : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k} (h : CDer Sg 𝓔 Ax (.eqLab b L t t' M))
    (A : S.Ty) : CDer Sg 𝓔 Ax (.eqLab b (L.wk (A := A)) t.wkG t'.wkG M.wk) :=
  h.wkG hlaw A

end All

end Ref

end SSA.V60339516
