module

public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.Rules.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.Embed.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.Embed

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/Generic/Calculus/Conc/Embed.lean`
at `029ee33c7f2a022ced9aab709519aa7b191b8c63`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.V029ee33c

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Designated.Ref.Interpretation 𝔸 𝒟 W}

namespace Ref

variable {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {𝒪 : Specified.Ref.OpSpecs T} {Ax : CAx T} {Γ : Ctx S} {ξ : Comp Γ}
  {l : S.LTy}

theorem _root_.SSA.V029ee33c.LAx.cder_reg {r r' : LTm S Γ l .reg} (h : LAx r r') {b : Bool}
    {L : LTyR T.parts Γ l} {P : CAssn T Γ} {ε ε' : 𝓔.E Γ}
    (h₁ : CDer 𝒪 𝓔 Ax (.reg .part L (Designated.LTm.emb T r) P ε))
    (h₂ : CDer 𝒪 𝓔 Ax (.reg .part L (Designated.LTm.emb T r') P ε')) :
    CDer 𝒪 𝓔 Ax (.eqReg b L (Designated.LTm.emb T r) (Designated.LTm.emb T r') P) :=
  _root_.SSA.V029ee33c.LAx.proof_cder_reg h h₁ h₂

theorem _root_.SSA.V029ee33c.LAx.cder_lab {k : S.LTy} {t t' : LTm S Γ l (.lab k)} (h : LAx t t') {b : Bool}
    {L : LTyR T.parts Γ l} {M : LTyR T.parts Γ k}
    (h₁ : CDer 𝒪 𝓔 Ax (.lab .part L (Designated.LTm.emb T t) M))
    (h₂ : CDer 𝒪 𝓔 Ax (.lab .part L (Designated.LTm.emb T t') M)) :
    CDer 𝒪 𝓔 Ax (.eqLab b L (Designated.LTm.emb T t) (Designated.LTm.emb T t') M) :=
  _root_.SSA.V029ee33c.LAx.proof_cder_lab h h₁ h₂

theorem _root_.SSA.V029ee33c.LTm.Pure.cder_fix_unif {k m m' : S.LTy} {s : Lbl S Γ l k} {h : Lbl S Γ m' m}
    {t : Lbl S Γ (.prod k m) m} {t' : Lbl S Γ (.prod k m') m'} (hp : h.Pure) {b : Bool}
    {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k} {M : LTyR T.parts Γ m}
    {M' : LTyR T.parts Γ m'} (hs : CDer 𝒪 𝓔 Ax (.lab .part L (Designated.LTm.emb T s) K))
    (ht : CDer 𝒪 𝓔 Ax (.lab .part (.prod K M) (Designated.LTm.emb T t) M))
    (ht' : CDer 𝒪 𝓔 Ax (.lab .part (.prod K M') (Designated.LTm.emb T t') M'))
    (hh : CDer 𝒪 𝓔 Ax (.lab .part M' (Designated.LTm.emb T h) M))
    (he : CDer 𝒪 𝓔 Ax (.eqLab b (.prod K M')
      (Designated.LTm.emb T (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup))))) (Designated.LTm.emb T (h.ssubst t')) M)) :
    CDer 𝒪 𝓔 Ax (.eqLab b L (Designated.LTm.emb T (LTm.fix s t)) (Designated.LTm.emb T (h.ssubst (.fix s t'))) M) := by
  simp only [Designated.LTm.emb, Designated.LTm.emb_ssubst] at he ⊢
  exact .fixUnif (Designated.LTm.Pure.emb hp) hs ht ht' hh he

theorem _root_.SSA.V029ee33c.VEqv.cder_subst₁ {A : S.Ty} {v w : Tm S .pure Γ A} (h : VEqv v w)
    (c : LTm S (A :: Γ) l .reg) {b : Bool} {L : LTyR T.parts Γ l} {P : CAssn T Γ} {ε ε' : 𝓔.E Γ}
    (h₁ : CDer 𝒪 𝓔 Ax (.reg .part L (Designated.LTm.emb T (c.subst₁ v)) P ε))
    (h₂ : CDer 𝒪 𝓔 Ax (.reg .part L (Designated.LTm.emb T (c.subst₁ w)) P ε')) :
    CDer 𝒪 𝓔 Ax (.eqReg b L (Designated.LTm.emb T (c.subst₁ v)) (Designated.LTm.emb T (c.subst₁ w)) P) :=
  _root_.SSA.V029ee33c.VEqv.proof_cder_subst₁ h c h₁ h₂

theorem _root_.SSA.V029ee33c.VEqv.cder_app {A : S.Ty} {v w : Tm S .pure Γ A} (h : VEqv v w)
    (t : Lbl S Γ l (.arr A)) {b : Bool} {L : LTyR T.parts Γ l} {P : CAssn T Γ} {ε ε' : 𝓔.E Γ}
    (h₁ : CDer 𝒪 𝓔 Ax (.reg .part L (Designated.LTm.emb T (LTm.app t v)) P ε))
    (h₂ : CDer 𝒪 𝓔 Ax (.reg .part L (Designated.LTm.emb T (LTm.app t w)) P ε')) :
    CDer 𝒪 𝓔 Ax (.eqReg b L (Designated.LTm.emb T (LTm.app t v)) (Designated.LTm.emb T (LTm.app t w)) P) :=
  _root_.SSA.V029ee33c.VEqv.proof_cder_app h t h₁ h₂

end Ref

end SSA.V029ee33c
