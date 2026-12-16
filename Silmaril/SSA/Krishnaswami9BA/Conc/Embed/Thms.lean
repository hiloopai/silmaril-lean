module

public import Silmaril.SSA.Krishnaswami9BA.Conc.Embed.Defs
import Silmaril.Proofs.SSA.Krishnaswami9BA.Conc.Embed

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Embed.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.ModelD16 𝔸 S W}

open Ref

namespace LTm

variable {T : ThrModelD16 I} {Γ Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ} {L L₀ : S.LTy} {P : S.CTy}

/-- The embedding of a pure term is pure. -/
theorem Pure.emb9BA {u : LTm S Γ L P} (h : u.Pure) : (u.emb9BA T).Pure :=
  Pure.proof_emb9BA h

end LTm

namespace Ref

variable {T : ThrModelD16 I}

variable {Γ Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ} {l : S.LTy} {P : S.CTy}

/-- The erasure of an embedded term is the term, over the variables of `Comp.all Γ`. -/
theorem CTm9BA.erase_emb (u : LTm S Γ l P) : (u.emb9BA T).erase = some (u.ren (Comp.allIn Γ)) := by
  induction u <;> simp_all [LTm.emb9BA, CTm9BA.erase, LTm.ren, Tm.ofAll, Comp.allIn]

/-- Ghost code is erased: the erasure of `observe` is that of its body. -/
theorem CTm9BA.erase_observe {A : S.Ty} (Q : AssnD16 I (A :: Γ)) (r : CTm9BA T (A :: Γ) ξ.g l .reg) :
    (CTm9BA.observe A Q r).erase = r.erase := rfl

/-- The erasure of a renaming is the renaming of the erasure on the computational variables. -/
theorem CTm9BA.erase_ren (t : CTm9BA T Γ ξ l P) (ρ : MRen ξ ζ) :
    (t.ren ρ).erase = t.erase.map (LTm.ren ρ.val) :=
  CTm9BA.proof_erase_ren t ρ

/-- The erasure does not see a ghost variable that is added. -/
theorem CTm9BA.erase_wkG {A : S.Ty} (t : CTm9BA T Γ ξ l P) : (t.wkG (A := A)).erase = t.erase := by
  rw [CTm9BA.wkG, CTm9BA.erase_ren, MRen.wkG_val]
  cases t.erase <;> simp

/-- Ghost code whose variable is not used is erased. -/
theorem CTm9BA.erase_observe_wkG {A : S.Ty} (Q : AssnD16 I (A :: Γ)) (r : CTm9BA T Γ ξ l .reg) :
    (CTm9BA.observe A Q r.wkG).erase = r.erase :=
  CTm9BA.erase_wkG r

end Ref

namespace Ref

variable {T : ThrModelD16 I} {𝓔 : CEffAlg9BA T} {Sg : SpecsD16 I} {Ax : CAx9BA T} {Γ : Ctx S} {ξ : Comp Γ}
  {l : S.LTy}

/-- **(S8), one step, for regions.**  An instance `r = r'` of an axiom of λ_lab whose two sides
are typed at `P` in the partial mode, at any effects, is an equation of `CDer` at `P`. -/
theorem _root_.SSA.LAx.cder_reg9BA {r r' : LTm S Γ l .reg} (h : LAx r r') {b : Bool}
    {L : LTyRD16 T.parts Γ l} {P : CAssnD16 T Γ} {ε ε' : 𝓔.E Γ}
    (h₁ : CDer9BA Sg 𝓔 Ax (.reg .part L (r.emb9BA T) P ε))
    (h₂ : CDer9BA Sg 𝓔 Ax (.reg .part L (r'.emb9BA T) P ε')) :
    CDer9BA Sg 𝓔 Ax (.eqReg b L (r.emb9BA T) (r'.emb9BA T) P) :=
  _root_.SSA.LAx.proof_cder_reg9BA h h₁ h₂

/-- **(S8), one step, for label terms.**  An instance `t = t'` of an axiom of λ_lab whose two
sides are typed at `M` in the partial mode is an equation of `CDer` at `M`. -/
theorem _root_.SSA.LAx.cder_lab9BA {k : S.LTy} {t t' : LTm S Γ l (.lab k)} (h : LAx t t') {b : Bool}
    {L : LTyRD16 T.parts Γ l} {M : LTyRD16 T.parts Γ k}
    (h₁ : CDer9BA Sg 𝓔 Ax (.lab .part L (t.emb9BA T) M))
    (h₂ : CDer9BA Sg 𝓔 Ax (.lab .part L (t'.emb9BA T) M)) :
    CDer9BA Sg 𝓔 Ax (.eqLab b L (t.emb9BA T) (t'.emb9BA T) M) :=
  _root_.SSA.LAx.proof_cder_lab9BA h h₁ h₂

/-- **(S8), one step, for uniformity.**  Uniformity of λ_lab (`LEqv.fix_unif`) is a rule with a
premise, `t[⟨fst k, h[snd k/k]⟩/k] = h[t'/k]`.  If the premise, embedded, is an equation of `CDer`
at `M` from `K & M'`, and `s`, `t`, `t'` and `h`, embedded, are typed in the partial mode at the
types the loops have there, then the conclusion, embedded, is an equation of `CDer`, by the rule
`fix-unif`. -/
theorem _root_.SSA.LTm.Pure.cder_fix_unif9BA {k m m' : S.LTy} {s : Lbl S Γ l k} {h : Lbl S Γ m' m}
    {t : Lbl S Γ (.prod k m) m} {t' : Lbl S Γ (.prod k m') m'} (hp : h.Pure) {b : Bool}
    {L : LTyRD16 T.parts Γ l} {K : LTyRD16 T.parts Γ k} {M : LTyRD16 T.parts Γ m}
    {M' : LTyRD16 T.parts Γ m'} (hs : CDer9BA Sg 𝓔 Ax (.lab .part L (s.emb9BA T) K))
    (ht : CDer9BA Sg 𝓔 Ax (.lab .part (.prod K M) (t.emb9BA T) M))
    (ht' : CDer9BA Sg 𝓔 Ax (.lab .part (.prod K M') (t'.emb9BA T) M'))
    (hh : CDer9BA Sg 𝓔 Ax (.lab .part M' (h.emb9BA T) M))
    (he : CDer9BA Sg 𝓔 Ax (.eqLab b (.prod K M')
      ((t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))).emb9BA T) ((h.ssubst t').emb9BA T) M)) :
    CDer9BA Sg 𝓔 Ax (.eqLab b L ((LTm.fix s t).emb9BA T) ((h.ssubst (.fix s t')).emb9BA T) M) := by
  simp only [LTm.emb9BA, LTm.emb_ssubst9BA] at he ⊢
  exact .fixUnif hp.emb9BA hs ht ht' hh he

/-- **(S8), one step, for an equation of values**: `r[v/z] = r[w/z]` for `v = w` in λ_lab, with
its two sides typed at `P`, is an instance of `rewrite`. -/
theorem _root_.SSA.VEqv.cder_subst₁9BA {A : S.Ty} {v w : Tm S .pure Γ A} (h : VEqv v w)
    (c : LTm S (A :: Γ) l .reg) {b : Bool} {L : LTyRD16 T.parts Γ l} {P : CAssnD16 T Γ} {ε ε' : 𝓔.E Γ}
    (h₁ : CDer9BA Sg 𝓔 Ax (.reg .part L ((c.subst₁ v).emb9BA T) P ε))
    (h₂ : CDer9BA Sg 𝓔 Ax (.reg .part L ((c.subst₁ w).emb9BA T) P ε')) :
    CDer9BA Sg 𝓔 Ax (.eqReg b L ((c.subst₁ v).emb9BA T) ((c.subst₁ w).emb9BA T) P) :=
  _root_.SSA.VEqv.proof_cder_subst₁9BA h c h₁ h₂

/-- The congruence of `LEqv` for the value of a jump, one step: `t(v) = t(v')` for `v = v'`. -/
theorem _root_.SSA.VEqv.cder_app9BA {A : S.Ty} {v w : Tm S .pure Γ A} (h : VEqv v w)
    (t : Lbl S Γ l (.arr A)) {b : Bool} {L : LTyRD16 T.parts Γ l} {P : CAssnD16 T Γ} {ε ε' : 𝓔.E Γ}
    (h₁ : CDer9BA Sg 𝓔 Ax (.reg .part L ((LTm.app t v).emb9BA T) P ε))
    (h₂ : CDer9BA Sg 𝓔 Ax (.reg .part L ((LTm.app t w).emb9BA T) P ε')) :
    CDer9BA Sg 𝓔 Ax (.eqReg b L ((LTm.app t v).emb9BA T) ((LTm.app t w).emb9BA T) P) :=
  _root_.SSA.VEqv.proof_cder_app9BA h t h₁ h₂

end Ref

end SSA
