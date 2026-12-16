module

public import Silmaril.SSA.KrishnaswamiInterpErasure.Conc.EraseDen.Defs
import Silmaril.Proofs.SSA.KrishnaswamiInterpErasure.Conc.EraseDen

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EraseDen.lean
   Revision 69b13850639d9ae365ce4f883ed3627b6c9ebc0f. See docs/ssa/ssa-v2/krishnaswami-interp-erasure.md. -/

@[expose] public section

universe u

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W}

variable {T : ThrModel I 𝒩}

/-- The tree of an erased term is equivariant in the environment. -/
theorem _root_.SSA.Designated.ETm.tree_smul (π : FinPerm 𝔸) : {Γ : Ctx S} → {l : S.LTy} → {P : S.CTy} →
    (t : ETm 𝒩 Γ l P) → (γ : I.env Γ) →
    ErasedSemRel I π l P (t.tree T γ) (t.tree T (π • γ)) :=
  @_root_.SSA.Designated.ETm.proof_tree_smul 𝔸 _ _ S 𝒟 𝒩 W _ I T π

/-- The names of the environment support the tree of an erased region. -/
theorem _root_.SSA.Designated.ETm.supports_tree {Γ : Ctx S} {l : S.LTy} (r : ETm 𝒩 Γ l .reg)
    (γ : I.env Γ) : Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (r.tree T γ) := fun π hπ => by
  have h : π • r.tree T γ = r.tree T (π • γ) := ETm.tree_smul π r γ
  rw [h, smul_eq_of_fixes_supp hπ]

/-! ## Renaming and substitution -/

/-- The tree of a renamed erased term. -/
theorem _root_.SSA.Designated.ETm.tree_ren : {Γ Δ : Ctx S} → {l : S.LTy} → {P : S.CTy} →
    (t : ETm 𝒩 Γ l P) → (ρ : Ren Γ Δ) → (δ : I.env Δ) →
    (t.ren ρ).tree T δ = t.tree T (I.renEnv ρ δ) :=
  @_root_.SSA.Designated.ETm.proof_tree_ren 𝔸 _ _ S 𝒟 𝒩 W _ I T

theorem _root_.SSA.Designated.ETm.tree_wk {Γ : Ctx S} {l : S.LTy} {P : S.CTy} {A : S.Ty}
    (t : ETm 𝒩 Γ l P) (γ : I.env Γ) (a : I.ty A) :
    (t.wk (B := A)).tree T ((γ, a) : I.env (A :: Γ)) = t.tree T γ := by
  rw [ETm.wk, ETm.tree_ren, I.renEnv_wk]

/-- `⟦e[σ]⟧_δ = ⟦e⟧_(⟦σ⟧_δ)`, for an erased term. -/
theorem _root_.SSA.Designated.ETm.tree_subst : {Γ Δ : Ctx S} → {l : S.LTy} → {P : S.CTy} →
    (t : ETm 𝒩 Γ l P) → (σ : Subst Γ Δ) → (δ : I.env Δ) →
    (t.subst σ).tree T δ = t.tree T (I.substEnv σ δ) :=
  @_root_.SSA.Designated.ETm.proof_tree_subst 𝔸 _ _ S 𝒟 𝒩 W _ I T

/-- `⟦e[v/x]⟧_γ = ⟦e⟧_(γ, ⟦v⟧_γ)`, for an erased term. -/
theorem _root_.SSA.Designated.ETm.tree_subst₁ {Γ : Ctx S} {l : S.LTy} {P : S.CTy} {A : S.Ty}
    (e : ETm 𝒩 (A :: Γ) l P) (v : Tm S .pure Γ A) (γ : I.env Γ) :
    (e.subst₁ v).tree T γ = e.tree T ((γ, I.val v γ) : I.env (A :: Γ)) := by
  rw [ETm.subst₁, ETm.tree_subst, I.substEnv_cons, I.substEnv_id]

/-- The tree of an action of the signature has no ghost node. -/
theorem Interpretation.erases_act (I : Interpretation 𝔸 𝒟 W) (f : S.EOp) (a : I.ty (S.esrc f)) :
    I.Erases (Tree.thr (𝔸 := 𝔸) (I.act f a)) (Tree.thr (𝔸 := 𝔸) (I.act f a)) :=
  Interpretation.proof_erases_act I f a

/-- `observe` followed by a continuation is a ghost node. -/
theorem Interpretation.thr_observe_bind (I : Interpretation 𝔸 𝒟 W) (A : S.Ty) (𝓟 : Fam 𝔸 (I.ty A) W) {X : Type}
    (k : I.ty A → Tree (thrSig 𝔸 I.sig).R X) :
    Tree.bind (Tree.thr (𝔸 := 𝔸) (I.observe A 𝓟)) k =
      Tree.node (⟨.inl (.inr (.observe A)), 𝓟⟩ : (thrSig 𝔸 I.sig).Act) k :=
  Interpretation.proof_thr_observe_bind I A 𝓟 k

/-- **The tree of the erasure of a term is the tree of the term with the formulas forgotten and
the ghost nodes erased**, at the computational part of the environment.  No typing is asked. -/
theorem CTm.den_erased : {Γ : Ctx S} → {ξ : Comp Γ} → {l : S.LTy} → {P : S.CTy} →
    (t : CTm T Γ ξ l P) → (γ : I.env Γ) → ErasureRel T l P (t.den γ) (t.erased.tree T (I.cenv ξ γ)) :=
  @CTm.proof_den_erased 𝔸 _ _ S 𝒟 𝒩 W _ I T

/-- The same for a region, as a statement on trees. -/
theorem CTm.den_erased_reg {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (r : CTm T Γ ξ l .reg)
    (γ : I.env Γ) : I.Erases (Tree.forget (r.den γ)) (r.erased.tree T (I.cenv ξ γ)) :=
  CTm.den_erased r γ

/-- The pool of the erasure of a term is the pool of the term with its ghost steps erased. -/
theorem CTm.perases_erased {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (r : CTm T Γ ξ l .reg)
    (γ : I.env Γ) :
    PErases I.IsGhost (St.init (Tree.forget (r.den γ))) (St.init (r.erased.tree T (I.cenv ξ γ))) :=
  PErases.init ⟨supp γ, Tree.forget_supports (CTm.supports_den r γ)⟩
    ⟨supp (I.cenv ξ γ), ETm.supports_tree r.erased (I.cenv ξ γ)⟩ (CTm.den_erased_reg r γ)

end Ref

end SSA.Designated
