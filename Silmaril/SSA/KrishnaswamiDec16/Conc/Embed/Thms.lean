module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.Embed.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Conc.Embed

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Embed.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.ModelD16 𝔸 S W}

open Ref

namespace LTm

variable {T : ThrModelD16 I} {Γ Δ : Ctx S} {L L₀ : S.LTy} {P : S.CTy}

/-- The embedding of a pure term is pure. -/
theorem Pure.embD16 {u : LTm S Γ L P} (h : u.Pure) : (u.embD16 T).Pure :=
  Pure.proof_embD16 h

end LTm

namespace Ref

variable {T : ThrModelD16 I}

variable {Γ : Ctx S} {l : S.LTy} {P : S.CTy}

/-- The erasure of an embedded term is the term. -/
theorem CTmD16.erase_emb (u : LTm S Γ l P) : (u.embD16 T).erase = some u := by
  induction u <;> simp_all [LTm.embD16, CTmD16.erase]

/-- The erasure of ghost code is defined exactly if the erasure of its body is a weakening: the
variable that the ghost code binds does not occur in it. -/
theorem CTmD16.erase_observe_eq_some_iff {A : S.Ty} {Q : AssnD16 I (A :: Γ)}
    {r : CTmD16 T (A :: Γ) l .reg} {u : LTm S Γ l .reg} :
    (CTmD16.observe A Q r).erase = some u ↔ r.erase = some u.wk := by
  simp only [CTmD16.erase, Option.bind_eq_some_iff, LTm.pren_str_eq_some_iff]
  exact ⟨fun ⟨_, h, e⟩ => e ▸ h, fun h => ⟨_, h, rfl⟩⟩

theorem CTmD16.erase_observe_wk {A : S.Ty} (Q : AssnD16 I (A :: Γ)) (u : LTm S Γ l .reg) :
    (CTmD16.observe A Q (u.embD16 T).wk).erase = some u := by
  rw [CTmD16.erase_observe_eq_some_iff]
  exact (congrArg CTmD16.erase (LTm.emb_renD16 u Ren.wk)).symm.trans (CTmD16.erase_emb _)

end Ref

namespace Ref

variable {T : ThrModelD16 I} {𝓔 : CEffAlgD16 T} {Sg : SpecsD16 I} {Ax : CAxD16 T} {Γ : Ctx S} {l : S.LTy}

/-- **(S8), one step, for regions.**  An instance `r = r'` of an axiom of λ_lab whose two sides
are typed at `P` in the partial mode, at any effects, is an equation of `CDer` at `P`. -/
theorem _root_.SSA.LAx.cder_regD16 {r r' : LTm S Γ l .reg} (h : LAx r r') {b : Bool}
    {L : LTyRD16 T.parts Γ l} {P : CAssnD16 T Γ} {ε ε' : 𝓔.E Γ}
    (h₁ : CDerD16 Sg 𝓔 Ax (.reg .part L (r.embD16 T) P ε))
    (h₂ : CDerD16 Sg 𝓔 Ax (.reg .part L (r'.embD16 T) P ε')) :
    CDerD16 Sg 𝓔 Ax (.eqReg b L (r.embD16 T) (r'.embD16 T) P) :=
  _root_.SSA.LAx.proof_cder_regD16 h h₁ h₂

/-- **(S8), one step, for label terms.**  An instance `t = t'` of an axiom of λ_lab whose two
sides are typed at `M` in the partial mode is an equation of `CDer` at `M`. -/
theorem _root_.SSA.LAx.cder_labD16 {k : S.LTy} {t t' : LTm S Γ l (.lab k)} (h : LAx t t') {b : Bool}
    {L : LTyRD16 T.parts Γ l} {M : LTyRD16 T.parts Γ k}
    (h₁ : CDerD16 Sg 𝓔 Ax (.lab .part L (t.embD16 T) M))
    (h₂ : CDerD16 Sg 𝓔 Ax (.lab .part L (t'.embD16 T) M)) :
    CDerD16 Sg 𝓔 Ax (.eqLab b L (t.embD16 T) (t'.embD16 T) M) :=
  _root_.SSA.LAx.proof_cder_labD16 h h₁ h₂

/-- **(S8), one step, for uniformity.**  Uniformity of λ_lab (`LEqv.fix_unif`) is a rule with a
premise, `t[⟨fst k, h[snd k/k]⟩/k] = h[t'/k]`.  If the premise, embedded, is an equation of `CDer`
at `M` from `K & M'`, and `s`, `t`, `t'` and `h`, embedded, are typed in the partial mode at the
types the loops have there, then the conclusion, embedded, is an equation of `CDer`, by the rule
`fix-unif`. -/
theorem _root_.SSA.LTm.Pure.cder_fix_unifD16 {k m m' : S.LTy} {s : Lbl S Γ l k} {h : Lbl S Γ m' m}
    {t : Lbl S Γ (.prod k m) m} {t' : Lbl S Γ (.prod k m') m'} (hp : h.Pure) {b : Bool}
    {L : LTyRD16 T.parts Γ l} {K : LTyRD16 T.parts Γ k} {M : LTyRD16 T.parts Γ m}
    {M' : LTyRD16 T.parts Γ m'} (hs : CDerD16 Sg 𝓔 Ax (.lab .part L (s.embD16 T) K))
    (ht : CDerD16 Sg 𝓔 Ax (.lab .part (.prod K M) (t.embD16 T) M))
    (ht' : CDerD16 Sg 𝓔 Ax (.lab .part (.prod K M') (t'.embD16 T) M'))
    (hh : CDerD16 Sg 𝓔 Ax (.lab .part M' (h.embD16 T) M))
    (he : CDerD16 Sg 𝓔 Ax (.eqLab b (.prod K M')
      ((t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))).embD16 T) ((h.ssubst t').embD16 T) M)) :
    CDerD16 Sg 𝓔 Ax (.eqLab b L ((LTm.fix s t).embD16 T) ((h.ssubst (.fix s t')).embD16 T) M) := by
  simp only [LTm.embD16, LTm.emb_ssubstD16] at he ⊢
  exact .fixUnif hp.embD16 hs ht ht' hh he

/-! ### An equation of values is an instance of `rewrite` -/

/-- Equal values of λ_lab have one value in the model. -/
theorem _root_.SSA.VEqv.val_eqD16 (I : ModelD16 𝔸 S W) {Γ : Ctx S} {A : S.Ty} {v v' : Tm S .pure Γ A}
    (h : VEqv v v') : ∀ γ : I.env Γ, I.val v γ = I.val v' γ :=
  _root_.SSA.VEqv.proof_val_eqD16 I h

/-- **(S8), one step, for an equation of values**: `r[v/z] = r[w/z]` for `v = w` in λ_lab, with
its two sides typed at `P`, is an instance of `rewrite`. -/
theorem _root_.SSA.VEqv.cder_subst₁D16 {A : S.Ty} {v w : Tm S .pure Γ A} (h : VEqv v w)
    (c : LTm S (A :: Γ) l .reg) {b : Bool} {L : LTyRD16 T.parts Γ l} {P : CAssnD16 T Γ} {ε ε' : 𝓔.E Γ}
    (h₁ : CDerD16 Sg 𝓔 Ax (.reg .part L ((c.subst₁ v).embD16 T) P ε))
    (h₂ : CDerD16 Sg 𝓔 Ax (.reg .part L ((c.subst₁ w).embD16 T) P ε')) :
    CDerD16 Sg 𝓔 Ax (.eqReg b L ((c.subst₁ v).embD16 T) ((c.subst₁ w).embD16 T) P) :=
  _root_.SSA.VEqv.proof_cder_subst₁D16 h c h₁ h₂

/-- The congruence of `LEqv` for the value of a jump, one step: `t(v) = t(v')` for `v = v'`. -/
theorem _root_.SSA.VEqv.cder_appD16 {A : S.Ty} {v w : Tm S .pure Γ A} (h : VEqv v w)
    (t : Lbl S Γ l (.arr A)) {b : Bool} {L : LTyRD16 T.parts Γ l} {P : CAssnD16 T Γ} {ε ε' : 𝓔.E Γ}
    (h₁ : CDerD16 Sg 𝓔 Ax (.reg .part L ((LTm.app t v).embD16 T) P ε))
    (h₂ : CDerD16 Sg 𝓔 Ax (.reg .part L ((LTm.app t w).embD16 T) P ε')) :
    CDerD16 Sg 𝓔 Ax (.eqReg b L ((LTm.app t v).embD16 T) ((LTm.app t w).embD16 T) P) :=
  _root_.SSA.VEqv.proof_cder_appD16 h t h₁ h₂

end Ref

end SSA
