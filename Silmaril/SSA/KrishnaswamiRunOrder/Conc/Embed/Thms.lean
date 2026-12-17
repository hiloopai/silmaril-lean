module

public import Silmaril.SSA.KrishnaswamiStageOps.Conc.Embed.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.Rules.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRunOrder.Conc.Embed

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/Embed.lean
   Revision aec6fb553e800aebde68380dab7b86ef6da49fba. See docs/ssa/ssa-v2/krishnaswami-run-order.md. -/

@[expose] public section

namespace SSA.RunOrder

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Specified.Ref (OpSpecs)

open Nom SepAlg

open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Designated.Ref.Interpretation 𝔸 𝒟 W}

open _root_.SSA.RunOrder.Ref

namespace Ref

variable {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {Sg : OpSpecs T} {Ax : CAx T} {Γ : Ctx S} {ξ : Comp Γ}
  {l : S.LTy}

/-- **(S8), one step, for regions.**  An instance `r = r'` of an axiom of λ_lab whose two sides
are typed at `P` in the partial mode, at any effects, is an equation of `CDer` at `P`. -/
theorem _root_.SSA.RunOrder.LAx.cder_reg {r r' : LTm S Γ l .reg} (h : LAx r r') {b : Bool}
    {L : LTyR T.parts Γ l} {P : CAssn T Γ} {ε ε' : 𝓔.E Γ}
    (h₁ : CDer Sg 𝓔 Ax (.reg .part L (Designated.LTm.emb T r) P ε))
    (h₂ : CDer Sg 𝓔 Ax (.reg .part L (Designated.LTm.emb T r') P ε')) :
    CDer Sg 𝓔 Ax (.eqReg b L (Designated.LTm.emb T r) (Designated.LTm.emb T r') P) :=
  _root_.SSA.RunOrder.LAx.proof_cder_reg h h₁ h₂

/-- **(S8), one step, for label terms.**  An instance `t = t'` of an axiom of λ_lab whose two
sides are typed at `M` in the partial mode is an equation of `CDer` at `M`. -/
theorem _root_.SSA.RunOrder.LAx.cder_lab {k : S.LTy} {t t' : LTm S Γ l (.lab k)} (h : LAx t t') {b : Bool}
    {L : LTyR T.parts Γ l} {M : LTyR T.parts Γ k}
    (h₁ : CDer Sg 𝓔 Ax (.lab .part L (Designated.LTm.emb T t) M))
    (h₂ : CDer Sg 𝓔 Ax (.lab .part L (Designated.LTm.emb T t') M)) :
    CDer Sg 𝓔 Ax (.eqLab b L (Designated.LTm.emb T t) (Designated.LTm.emb T t') M) :=
  _root_.SSA.RunOrder.LAx.proof_cder_lab h h₁ h₂

/-- **(S8), one step, for uniformity.**  Uniformity of λ_lab (`LEqv.fix_unif`) is a rule with a
premise, `t[⟨fst k, h[snd k/k]⟩/k] = h[t'/k]`.  If the premise, embedded, is an equation of `CDer`
at `M` from `K & M'`, and `s`, `t`, `t'` and `h`, embedded, are typed in the partial mode at the
types the loops have there, then the conclusion, embedded, is an equation of `CDer`, by the rule
`fix-unif`. -/
theorem _root_.SSA.RunOrder.LTm.Pure.cder_fix_unif {k m m' : S.LTy} {s : Lbl S Γ l k} {h : Lbl S Γ m' m}
    {t : Lbl S Γ (.prod k m) m} {t' : Lbl S Γ (.prod k m') m'} (hp : h.Pure) {b : Bool}
    {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k} {M : LTyR T.parts Γ m}
    {M' : LTyR T.parts Γ m'} (hs : CDer Sg 𝓔 Ax (.lab .part L (Designated.LTm.emb T s) K))
    (ht : CDer Sg 𝓔 Ax (.lab .part (.prod K M) (Designated.LTm.emb T t) M))
    (ht' : CDer Sg 𝓔 Ax (.lab .part (.prod K M') (Designated.LTm.emb T t') M'))
    (hh : CDer Sg 𝓔 Ax (.lab .part M' (Designated.LTm.emb T h) M))
    (he : CDer Sg 𝓔 Ax (.eqLab b (.prod K M')
      (Designated.LTm.emb T (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup))))) (Designated.LTm.emb T (h.ssubst t')) M)) :
    CDer Sg 𝓔 Ax (.eqLab b L (Designated.LTm.emb T (LTm.fix s t)) (Designated.LTm.emb T (h.ssubst (.fix s t'))) M) := by
  simp only [Designated.LTm.emb, Designated.LTm.emb_ssubst] at he ⊢
  exact .fixUnif (Designated.LTm.Pure.emb hp) hs ht ht' hh he

/-- **(S8), one step, for an equation of values**: `r[v/z] = r[w/z]` for `v = w` in λ_lab, with
its two sides typed at `P`, is an instance of `rewrite`. -/
theorem _root_.SSA.RunOrder.VEqv.cder_subst₁ {A : S.Ty} {v w : Tm S .pure Γ A} (h : VEqv v w)
    (c : LTm S (A :: Γ) l .reg) {b : Bool} {L : LTyR T.parts Γ l} {P : CAssn T Γ} {ε ε' : 𝓔.E Γ}
    (h₁ : CDer Sg 𝓔 Ax (.reg .part L (Designated.LTm.emb T (c.subst₁ v)) P ε))
    (h₂ : CDer Sg 𝓔 Ax (.reg .part L (Designated.LTm.emb T (c.subst₁ w)) P ε')) :
    CDer Sg 𝓔 Ax (.eqReg b L (Designated.LTm.emb T (c.subst₁ v)) (Designated.LTm.emb T (c.subst₁ w)) P) :=
  _root_.SSA.RunOrder.VEqv.proof_cder_subst₁ h c h₁ h₂

/-- The congruence of `LEqv` for the value of a jump, one step: `t(v) = t(v')` for `v = v'`. -/
theorem _root_.SSA.RunOrder.VEqv.cder_app {A : S.Ty} {v w : Tm S .pure Γ A} (h : VEqv v w)
    (t : Lbl S Γ l (.arr A)) {b : Bool} {L : LTyR T.parts Γ l} {P : CAssn T Γ} {ε ε' : 𝓔.E Γ}
    (h₁ : CDer Sg 𝓔 Ax (.reg .part L (Designated.LTm.emb T (LTm.app t v)) P ε))
    (h₂ : CDer Sg 𝓔 Ax (.reg .part L (Designated.LTm.emb T (LTm.app t w)) P ε')) :
    CDer Sg 𝓔 Ax (.eqReg b L (Designated.LTm.emb T (LTm.app t v)) (Designated.LTm.emb T (LTm.app t w)) P) :=
  _root_.SSA.RunOrder.VEqv.proof_cder_app h t h₁ h₂

end Ref

end SSA.RunOrder
