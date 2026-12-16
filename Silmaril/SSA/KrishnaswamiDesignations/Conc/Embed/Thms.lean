module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Embed.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Conc.Embed

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/Embed.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Ref.Interpretation 𝔸 𝒟 W}

open Ref

namespace LTm

variable {T : ThrModel I 𝒩} {Γ Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ} {L L₀ : S.LTy} {P : S.CTy}

/-- The embedding of a pure term is pure. -/
theorem Pure.emb {u : LTm S Γ L P} (h : u.Pure) : (LTm.emb T u).Pure :=
  Pure.proof_emb h

end LTm

namespace Ref

variable {T : ThrModel I 𝒩}

variable {Γ Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ} {l : S.LTy} {P : S.CTy}

/-- The erasure of an embedded term is the term, over the variables of `Comp.all Γ`. -/
theorem CTm.erase_emb (u : LTm S Γ l P) : (LTm.emb T u).erase = some (u.ren (Comp.allIn Γ)) := by
  induction u <;> simp_all [LTm.emb, CTm.erase, LTm.ren, Tm.ofAll, Comp.allIn]

/-- Ghost code is erased: the erasure of `observe` is that of its body. -/
theorem CTm.erase_observe {A : S.Ty} (Q : Assn I (A :: Γ)) (r : CTm T (A :: Γ) ξ.g l .reg) :
    (CTm.observe A Q r).erase = r.erase := rfl

/-- The erasure of a renaming is the renaming of the erasure on the computational variables. -/
theorem CTm.erase_ren (t : CTm T Γ ξ l P) (ρ : MRen ξ ζ) :
    (t.ren ρ).erase = t.erase.map (LTm.ren ρ.val) :=
  CTm.proof_erase_ren t ρ

/-- The erasure does not see a ghost variable that is added. -/
theorem CTm.erase_wkG {A : S.Ty} (t : CTm T Γ ξ l P) : (t.wkG (A := A)).erase = t.erase := by
  rw [CTm.wkG, CTm.erase_ren, MRen.wkG_val]
  cases t.erase <;> simp

/-- Ghost code whose variable is not used is erased. -/
theorem CTm.erase_observe_wkG {A : S.Ty} (Q : Assn I (A :: Γ)) (r : CTm T Γ ξ l .reg) :
    (CTm.observe A Q r.wkG).erase = r.erase :=
  CTm.erase_wkG r

end Ref

namespace Ref

variable {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {Sg : Specs I} {Ax : CAx T} {Γ : Ctx S} {ξ : Comp Γ}
  {l : S.LTy}

/-- **(S8), one step, for regions.**  An instance `r = r'` of an axiom of λ_lab whose two sides
are typed at `P` in the partial mode, at any effects, is an equation of `CDer` at `P`. -/
theorem _root_.SSA.Designated.LAx.cder_reg {r r' : LTm S Γ l .reg} (h : LAx r r') {b : Bool}
    {L : LTyR T.parts Γ l} {P : CAssn T Γ} {ε ε' : 𝓔.E Γ}
    (h₁ : CDer Sg 𝓔 Ax (.reg .part L (LTm.emb T r) P ε))
    (h₂ : CDer Sg 𝓔 Ax (.reg .part L (LTm.emb T r') P ε')) :
    CDer Sg 𝓔 Ax (.eqReg b L (LTm.emb T r) (LTm.emb T r') P) :=
  _root_.SSA.Designated.LAx.proof_cder_reg h h₁ h₂

/-- **(S8), one step, for label terms.**  An instance `t = t'` of an axiom of λ_lab whose two
sides are typed at `M` in the partial mode is an equation of `CDer` at `M`. -/
theorem _root_.SSA.Designated.LAx.cder_lab {k : S.LTy} {t t' : LTm S Γ l (.lab k)} (h : LAx t t') {b : Bool}
    {L : LTyR T.parts Γ l} {M : LTyR T.parts Γ k}
    (h₁ : CDer Sg 𝓔 Ax (.lab .part L (LTm.emb T t) M))
    (h₂ : CDer Sg 𝓔 Ax (.lab .part L (LTm.emb T t') M)) :
    CDer Sg 𝓔 Ax (.eqLab b L (LTm.emb T t) (LTm.emb T t') M) :=
  _root_.SSA.Designated.LAx.proof_cder_lab h h₁ h₂

/-- **(S8), one step, for uniformity.**  Uniformity of λ_lab (`LEqv.fix_unif`) is a rule with a
premise, `t[⟨fst k, h[snd k/k]⟩/k] = h[t'/k]`.  If the premise, embedded, is an equation of `CDer`
at `M` from `K & M'`, and `s`, `t`, `t'` and `h`, embedded, are typed in the partial mode at the
types the loops have there, then the conclusion, embedded, is an equation of `CDer`, by the rule
`fix-unif`. -/
theorem _root_.SSA.Designated.LTm.Pure.cder_fix_unif {k m m' : S.LTy} {s : Lbl S Γ l k} {h : Lbl S Γ m' m}
    {t : Lbl S Γ (.prod k m) m} {t' : Lbl S Γ (.prod k m') m'} (hp : h.Pure) {b : Bool}
    {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k} {M : LTyR T.parts Γ m}
    {M' : LTyR T.parts Γ m'} (hs : CDer Sg 𝓔 Ax (.lab .part L (LTm.emb T s) K))
    (ht : CDer Sg 𝓔 Ax (.lab .part (.prod K M) (LTm.emb T t) M))
    (ht' : CDer Sg 𝓔 Ax (.lab .part (.prod K M') (LTm.emb T t') M'))
    (hh : CDer Sg 𝓔 Ax (.lab .part M' (LTm.emb T h) M))
    (he : CDer Sg 𝓔 Ax (.eqLab b (.prod K M')
      (LTm.emb T (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup))))) (LTm.emb T (h.ssubst t')) M)) :
    CDer Sg 𝓔 Ax (.eqLab b L (LTm.emb T (LTm.fix s t)) (LTm.emb T (h.ssubst (.fix s t'))) M) := by
  simp only [LTm.emb, LTm.emb_ssubst] at he ⊢
  exact .fixUnif (LTm.Pure.emb hp) hs ht ht' hh he

/-! ### An equation of values is an instance of `rewrite` -/

/-- Equal values of λ_lab have one value in the model. -/
theorem _root_.SSA.Designated.VEqv.val_eq (I : Interpretation 𝔸 𝒟 W) {Γ : Ctx S} {A : S.Ty}
    {v v' : Tm S .pure Γ A}
    (h : VEqv v v') : ∀ γ : I.env Γ, I.val v γ = I.val v' γ :=
  _root_.SSA.Designated.VEqv.proof_val_eq I h

/-- **(S8), one step, for an equation of values**: `r[v/z] = r[w/z]` for `v = w` in λ_lab, with
its two sides typed at `P`, is an instance of `rewrite`. -/
theorem _root_.SSA.Designated.VEqv.cder_subst₁ {A : S.Ty} {v w : Tm S .pure Γ A} (h : VEqv v w)
    (c : LTm S (A :: Γ) l .reg) {b : Bool} {L : LTyR T.parts Γ l} {P : CAssn T Γ} {ε ε' : 𝓔.E Γ}
    (h₁ : CDer Sg 𝓔 Ax (.reg .part L (LTm.emb T (c.subst₁ v)) P ε))
    (h₂ : CDer Sg 𝓔 Ax (.reg .part L (LTm.emb T (c.subst₁ w)) P ε')) :
    CDer Sg 𝓔 Ax (.eqReg b L (LTm.emb T (c.subst₁ v)) (LTm.emb T (c.subst₁ w)) P) :=
  _root_.SSA.Designated.VEqv.proof_cder_subst₁ h c h₁ h₂

/-- The congruence of `LEqv` for the value of a jump, one step: `t(v) = t(v')` for `v = v'`. -/
theorem _root_.SSA.Designated.VEqv.cder_app {A : S.Ty} {v w : Tm S .pure Γ A} (h : VEqv v w)
    (t : Lbl S Γ l (.arr A)) {b : Bool} {L : LTyR T.parts Γ l} {P : CAssn T Γ} {ε ε' : 𝓔.E Γ}
    (h₁ : CDer Sg 𝓔 Ax (.reg .part L (LTm.emb T (LTm.app t v)) P ε))
    (h₂ : CDer Sg 𝓔 Ax (.reg .part L (LTm.emb T (LTm.app t w)) P ε')) :
    CDer Sg 𝓔 Ax (.eqReg b L (LTm.emb T (LTm.app t v)) (LTm.emb T (LTm.app t w)) P) :=
  _root_.SSA.Designated.VEqv.proof_cder_app h t h₁ h₂

end Ref

end SSA.Designated
