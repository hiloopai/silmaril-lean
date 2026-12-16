module

public import Silmaril.SSA.Krishnaswami9BA.Conc.Embed.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.Rules.Thms
import Silmaril.Proofs.SSA.KrishnaswamiValidity.Conc.Embed

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/Embed.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.ModelD16 𝔸 S W}

open Ref

namespace Ref

variable {T : ThrModelD16 I} {𝓔 : Graded.CEffAlg T} {Sg : SpecsD16 I} {Ax : CAx9BA T} {Γ : Ctx S} {ξ : Comp Γ}
  {l : S.LTy}

/-- **(S8), one step, for regions.**  An instance `r = r'` of an axiom of λ_lab whose two sides
are typed at `P` in the partial mode, at any effects, is an equation of `CDer` at `P`. -/
theorem _root_.SSA.LAx.cder_regGraded {r r' : LTm S Γ l .reg} (h : LAx r r') {b : Bool}
    {L : LTyRD16 T.parts Γ l} {P : CAssnD16 T Γ} {ε ε' : 𝓔.E Γ}
    (h₁ : Graded.CDer Sg 𝓔 Ax (.reg .part L (r.emb9BA T) P ε))
    (h₂ : Graded.CDer Sg 𝓔 Ax (.reg .part L (r'.emb9BA T) P ε')) :
    Graded.CDer Sg 𝓔 Ax (.eqReg b L (r.emb9BA T) (r'.emb9BA T) P) :=
  _root_.SSA.LAx.proof_cder_regGraded h h₁ h₂

/-- **(S8), one step, for label terms.**  An instance `t = t'` of an axiom of λ_lab whose two
sides are typed at `M` in the partial mode is an equation of `CDer` at `M`. -/
theorem _root_.SSA.LAx.cder_labGraded {k : S.LTy} {t t' : LTm S Γ l (.lab k)} (h : LAx t t') {b : Bool}
    {L : LTyRD16 T.parts Γ l} {M : LTyRD16 T.parts Γ k}
    (h₁ : Graded.CDer Sg 𝓔 Ax (.lab .part L (t.emb9BA T) M))
    (h₂ : Graded.CDer Sg 𝓔 Ax (.lab .part L (t'.emb9BA T) M)) :
    Graded.CDer Sg 𝓔 Ax (.eqLab b L (t.emb9BA T) (t'.emb9BA T) M) :=
  _root_.SSA.LAx.proof_cder_labGraded h h₁ h₂

/-- **(S8), one step, for uniformity.**  Uniformity of λ_lab (`LEqv.fix_unif`) is a rule with a
premise, `t[⟨fst k, h[snd k/k]⟩/k] = h[t'/k]`.  If the premise, embedded, is an equation of `CDer`
at `M` from `K & M'`, and `s`, `t`, `t'` and `h`, embedded, are typed in the partial mode at the
types the loops have there, then the conclusion, embedded, is an equation of `CDer`, by the rule
`fix-unif`. -/
theorem _root_.SSA.LTm.Pure.cder_fix_unifGraded {k m m' : S.LTy} {s : Lbl S Γ l k} {h : Lbl S Γ m' m}
    {t : Lbl S Γ (.prod k m) m} {t' : Lbl S Γ (.prod k m') m'} (hp : h.Pure) {b : Bool}
    {L : LTyRD16 T.parts Γ l} {K : LTyRD16 T.parts Γ k} {M : LTyRD16 T.parts Γ m}
    {M' : LTyRD16 T.parts Γ m'} (hs : Graded.CDer Sg 𝓔 Ax (.lab .part L (s.emb9BA T) K))
    (ht : Graded.CDer Sg 𝓔 Ax (.lab .part (.prod K M) (t.emb9BA T) M))
    (ht' : Graded.CDer Sg 𝓔 Ax (.lab .part (.prod K M') (t'.emb9BA T) M'))
    (hh : Graded.CDer Sg 𝓔 Ax (.lab .part M' (h.emb9BA T) M))
    (he : Graded.CDer Sg 𝓔 Ax (.eqLab b (.prod K M')
      ((t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))).emb9BA T) ((h.ssubst t').emb9BA T) M)) :
    Graded.CDer Sg 𝓔 Ax (.eqLab b L ((LTm.fix s t).emb9BA T) ((h.ssubst (.fix s t')).emb9BA T) M) := by
  simp only [LTm.emb9BA, LTm.emb_ssubst9BA] at he ⊢
  exact .fixUnif hp.emb9BA hs ht ht' hh he

/-- **(S8), one step, for an equation of values**: `r[v/z] = r[w/z]` for `v = w` in λ_lab, with
its two sides typed at `P`, is an instance of `rewrite`. -/
theorem _root_.SSA.VEqv.cder_subst₁Graded {A : S.Ty} {v w : Tm S .pure Γ A} (h : VEqv v w)
    (c : LTm S (A :: Γ) l .reg) {b : Bool} {L : LTyRD16 T.parts Γ l} {P : CAssnD16 T Γ} {ε ε' : 𝓔.E Γ}
    (h₁ : Graded.CDer Sg 𝓔 Ax (.reg .part L ((c.subst₁ v).emb9BA T) P ε))
    (h₂ : Graded.CDer Sg 𝓔 Ax (.reg .part L ((c.subst₁ w).emb9BA T) P ε')) :
    Graded.CDer Sg 𝓔 Ax (.eqReg b L ((c.subst₁ v).emb9BA T) ((c.subst₁ w).emb9BA T) P) :=
  _root_.SSA.VEqv.proof_cder_subst₁Graded h c h₁ h₂

/-- The congruence of `LEqv` for the value of a jump, one step: `t(v) = t(v')` for `v = v'`. -/
theorem _root_.SSA.VEqv.cder_appGraded {A : S.Ty} {v w : Tm S .pure Γ A} (h : VEqv v w)
    (t : Lbl S Γ l (.arr A)) {b : Bool} {L : LTyRD16 T.parts Γ l} {P : CAssnD16 T Γ} {ε ε' : 𝓔.E Γ}
    (h₁ : Graded.CDer Sg 𝓔 Ax (.reg .part L ((LTm.app t v).emb9BA T) P ε))
    (h₂ : Graded.CDer Sg 𝓔 Ax (.reg .part L ((LTm.app t w).emb9BA T) P ε')) :
    Graded.CDer Sg 𝓔 Ax (.eqReg b L ((LTm.app t v).emb9BA T) ((LTm.app t w).emb9BA T) P) :=
  _root_.SSA.VEqv.proof_cder_appGraded h t h₁ h₂

end Ref

end SSA
