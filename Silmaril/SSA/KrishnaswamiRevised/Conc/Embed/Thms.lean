module

public import Silmaril.SSA.Krishnaswami.Conc.Embed.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.Rules.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Conc.Embed

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Embed.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W}

open Ref

namespace LTm

variable {T : ThrModel I} {Γ Δ : Ctx S} {L L₀ : S.LTy} {P : S.CTy}

/-- The embedding of a pure term is pure. -/
theorem Pure.emb {u : LTm S Γ L P} (h : u.Pure) : (u.emb T).Pure :=
  Pure.proof_emb h

end LTm

namespace Ref

variable {T : ThrModel I} {𝓔 : CEffAlgRev T} {Sg : Specs I} {Ax : CAx T} {Γ : Ctx S} {l : S.LTy}

/-- **(S8), one step, for regions.**  An instance `r = r'` of an axiom of λ_lab whose two sides
are typed at `P` in the partial mode, at any effects, is an equation of `CDer` at `P`. -/
theorem _root_.SSA.LAx.cder_regRev {r r' : LTm S Γ l .reg} (h : LAx r r') {b : Bool}
    {L : LTyR T.parts Γ l} {P : CAssn T Γ} {ε ε' : 𝓔.E Γ}
    (h₁ : CDerRev Sg 𝓔 Ax (.reg .part L (r.emb T) P ε))
    (h₂ : CDerRev Sg 𝓔 Ax (.reg .part L (r'.emb T) P ε')) :
    CDerRev Sg 𝓔 Ax (.eqReg b L (r.emb T) (r'.emb T) P) :=
  _root_.SSA.LAx.proof_cder_regRev h h₁ h₂

/-- **(S8), one step, for label terms.**  An instance `t = t'` of an axiom of λ_lab whose two
sides are typed at `M` in the partial mode is an equation of `CDer` at `M`. -/
theorem _root_.SSA.LAx.cder_labRev {k : S.LTy} {t t' : LTm S Γ l (.lab k)} (h : LAx t t') {b : Bool}
    {L : LTyR T.parts Γ l} {M : LTyR T.parts Γ k}
    (h₁ : CDerRev Sg 𝓔 Ax (.lab .part L (t.emb T) M))
    (h₂ : CDerRev Sg 𝓔 Ax (.lab .part L (t'.emb T) M)) :
    CDerRev Sg 𝓔 Ax (.eqLab b L (t.emb T) (t'.emb T) M) :=
  _root_.SSA.LAx.proof_cder_labRev h h₁ h₂

/-- **(S8), one step, for uniformity.**  Uniformity of λ_lab (`LEqv.fix_unif`) is a rule with a
premise, `t[⟨fst k, h[snd k/k]⟩/k] = h[t'/k]`.  If the premise, embedded, is an equation of `CDer`
at `M` from `K & M'`, and `s`, `t`, `t'` and `h`, embedded, are typed in the partial mode at the
types the loops have there, then the conclusion, embedded, is an equation of `CDer`, by the rule
`fix-unif`. -/
theorem _root_.SSA.LTm.Pure.cder_fix_unif {k m m' : S.LTy} {s : Lbl S Γ l k} {h : Lbl S Γ m' m}
    {t : Lbl S Γ (.prod k m) m} {t' : Lbl S Γ (.prod k m') m'} (hp : h.Pure) {b : Bool}
    {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k} {M : LTyR T.parts Γ m}
    {M' : LTyR T.parts Γ m'} (hs : CDerRev Sg 𝓔 Ax (.lab .part L (s.emb T) K))
    (ht : CDerRev Sg 𝓔 Ax (.lab .part (.prod K M) (t.emb T) M))
    (ht' : CDerRev Sg 𝓔 Ax (.lab .part (.prod K M') (t'.emb T) M'))
    (hh : CDerRev Sg 𝓔 Ax (.lab .part M' (h.emb T) M))
    (he : CDerRev Sg 𝓔 Ax (.eqLab b (.prod K M')
      ((t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))).emb T) ((h.ssubst t').emb T) M)) :
    CDerRev Sg 𝓔 Ax (.eqLab b L ((LTm.fix s t).emb T) ((h.ssubst (.fix s t')).emb T) M) := by
  simp only [LTm.emb, LTm.emb_ssubst] at he ⊢
  exact .fixUnif hp.emb hs ht ht' hh he

/-- **(S8), one step, for an equation of values**: `r[v/z] = r[w/z]` for `v = w` in λ_lab, with
its two sides typed at `P`, is an instance of `rewrite`. -/
theorem _root_.SSA.VEqv.cder_subst₁Rev {A : S.Ty} {v w : Tm S .pure Γ A} (h : VEqv v w)
    (c : LTm S (A :: Γ) l .reg) {b : Bool} {L : LTyR T.parts Γ l} {P : CAssn T Γ} {ε ε' : 𝓔.E Γ}
    (h₁ : CDerRev Sg 𝓔 Ax (.reg .part L ((c.subst₁ v).emb T) P ε))
    (h₂ : CDerRev Sg 𝓔 Ax (.reg .part L ((c.subst₁ w).emb T) P ε')) :
    CDerRev Sg 𝓔 Ax (.eqReg b L ((c.subst₁ v).emb T) ((c.subst₁ w).emb T) P) :=
  _root_.SSA.VEqv.proof_cder_subst₁Rev h c h₁ h₂

/-- The congruence of `LEqv` for the value of a jump, one step: `t(v) = t(v')` for `v = v'`. -/
theorem _root_.SSA.VEqv.cder_appRev {A : S.Ty} {v w : Tm S .pure Γ A} (h : VEqv v w)
    (t : Lbl S Γ l (.arr A)) {b : Bool} {L : LTyR T.parts Γ l} {P : CAssn T Γ} {ε ε' : 𝓔.E Γ}
    (h₁ : CDerRev Sg 𝓔 Ax (.reg .part L ((LTm.app t v).emb T) P ε))
    (h₂ : CDerRev Sg 𝓔 Ax (.reg .part L ((LTm.app t w).emb T) P ε')) :
    CDerRev Sg 𝓔 Ax (.eqReg b L ((LTm.app t v).emb T) ((LTm.app t w).emb T) P) :=
  _root_.SSA.VEqv.proof_cder_appRev h t h₁ h₂

end Ref

end SSA
