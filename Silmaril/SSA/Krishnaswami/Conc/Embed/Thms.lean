module

public import Silmaril.SSA.Krishnaswami.Conc.Embed.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Conc.Embed

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Embed.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W}

open Ref

/-- An axiom is an equation of λ_lab. -/
theorem LAx.leqv {Γ : Ctx S} {L : S.LTy} {P : S.CTy} {u u' : LTm S Γ L P} (h : LAx u u') :
    LEqv u u' :=
  LAx.proof_leqv h

namespace Ref

variable {T : ThrModel I} {𝓔 : CEffAlg T} {Sg : Specs I} {Ax : CAx T} {Γ : Ctx S} {l : S.LTy}

/-- **(S8), one step, for regions.**  An instance `r = r'` of an axiom of λ_lab whose two sides
are typed at `P` in the partial mode, at any effects, is an equation of `CDer` at `P`. -/
theorem _root_.SSA.LAx.cder_reg {r r' : LTm S Γ l .reg} (h : LAx r r') {b : Bool}
    {L : LTyR T.parts Γ l} {P : CAssn T Γ} {ε ε' : 𝓔.E Γ}
    (h₁ : CDer Sg 𝓔 Ax (.reg .part L (r.emb T) P ε))
    (h₂ : CDer Sg 𝓔 Ax (.reg .part L (r'.emb T) P ε')) :
    CDer Sg 𝓔 Ax (.eqReg b L (r.emb T) (r'.emb T) P) :=
  _root_.SSA.LAx.proof_cder_reg h h₁ h₂

/-- **(S8), one step, for label terms.**  An instance `t = t'` of an axiom of λ_lab whose two
sides are typed at `M` in the partial mode is an equation of `CDer` at `M`. -/
theorem _root_.SSA.LAx.cder_lab {k : S.LTy} {t t' : LTm S Γ l (.lab k)} (h : LAx t t') {b : Bool}
    {L : LTyR T.parts Γ l} {M : LTyR T.parts Γ k}
    (h₁ : CDer Sg 𝓔 Ax (.lab .part L (t.emb T) M))
    (h₂ : CDer Sg 𝓔 Ax (.lab .part L (t'.emb T) M)) :
    CDer Sg 𝓔 Ax (.eqLab b L (t.emb T) (t'.emb T) M) :=
  _root_.SSA.LAx.proof_cder_lab h h₁ h₂

/-! ### An equation of values is an instance of `rewrite` -/

/-- Equal values of λ_lab have one value in the model. -/
theorem _root_.SSA.VEqv.val_eq (I : Model 𝔸 S W) {Γ : Ctx S} {A : S.Ty} {v v' : Tm S .pure Γ A}
    (h : VEqv v v') : ∀ γ : I.env Γ, I.val v γ = I.val v' γ :=
  _root_.SSA.VEqv.proof_val_eq I h

/-- **(S8), one step, for an equation of values**: `r[v/z] = r[w/z]` for `v = w` in λ_lab, with
its two sides typed at `P`, is an instance of `rewrite`. -/
theorem _root_.SSA.VEqv.cder_subst₁ {A : S.Ty} {v w : Tm S .pure Γ A} (h : VEqv v w)
    (c : LTm S (A :: Γ) l .reg) {b : Bool} {L : LTyR T.parts Γ l} {P : CAssn T Γ} {ε ε' : 𝓔.E Γ}
    (h₁ : CDer Sg 𝓔 Ax (.reg .part L ((c.subst₁ v).emb T) P ε))
    (h₂ : CDer Sg 𝓔 Ax (.reg .part L ((c.subst₁ w).emb T) P ε')) :
    CDer Sg 𝓔 Ax (.eqReg b L ((c.subst₁ v).emb T) ((c.subst₁ w).emb T) P) :=
  _root_.SSA.VEqv.proof_cder_subst₁ h c h₁ h₂

/-- The congruence of `LEqv` for the value of a jump, one step: `t(v) = t(v')` for `v = v'`. -/
theorem _root_.SSA.VEqv.cder_app {A : S.Ty} {v w : Tm S .pure Γ A} (h : VEqv v w)
    (t : Lbl S Γ l (.arr A)) {b : Bool} {L : LTyR T.parts Γ l} {P : CAssn T Γ} {ε ε' : 𝓔.E Γ}
    (h₁ : CDer Sg 𝓔 Ax (.reg .part L ((LTm.app t v).emb T) P ε))
    (h₂ : CDer Sg 𝓔 Ax (.reg .part L ((LTm.app t w).emb T) P ε')) :
    CDer Sg 𝓔 Ax (.eqReg b L ((LTm.app t v).emb T) ((LTm.app t w).emb T) P) :=
  _root_.SSA.VEqv.proof_cder_app h t h₁ h₂

end Ref

end SSA
