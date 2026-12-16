module

public import Silmaril.SSA.KrishnaswamiSyntax.Conc.EraseDen.Defs
import Silmaril.Proofs.SSA.KrishnaswamiSyntax.Conc.EraseDen

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EraseDen.lean
   Revision 146c6de8f986ac823e6d6bff7aee3a5f86d5a283. See docs/ssa/ssa-v2/krishnaswami-syntax.md. -/

@[expose] public section

universe u

namespace SSA.Interpreted

open _root_.SSA.Ref

open Nom SepAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W}

variable {T : ThrModel I.toInterpretation}

/-- The tree of an erased term is equivariant in the environment. -/
theorem _root_.SSA.Interpreted.ETm.den_smul (π : FinPerm 𝔸) : {Γ : Ctx S} → {l : S.LTy} → {P : S.CTy} →
    (t : ETm S T.tid T.lck Γ l P) → (γ : I.env Γ) →
    ESemRel I π l P (ETm.den T t γ) (ETm.den T t (π • γ)) :=
  @_root_.SSA.Interpreted.ETm.proof_den_smul 𝔸 _ _ S W _ I T π

/-- The names of the environment support the tree of an erased region. -/
theorem _root_.SSA.Interpreted.ETm.supports_den {Γ : Ctx S} {l : S.LTy} (r : ETm S T.tid T.lck Γ l .reg)
    (γ : I.env Γ) : Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (ETm.den T r γ) := fun π hπ => by
  have h : π • ETm.den T r γ = ETm.den T r (π • γ) := ETm.den_smul π r γ
  rw [h, smul_eq_of_fixes_supp hπ]

/-! ## Renaming and substitution -/

/-- The tree of a renamed erased term. -/
theorem _root_.SSA.Interpreted.ETm.den_ren : {Γ Δ : Ctx S} → {l : S.LTy} → {P : S.CTy} →
    (t : ETm S T.tid T.lck Γ l P) → (ρ : Ren Γ Δ) → (δ : I.env Δ) →
    ETm.den T (t.ren ρ) δ = ETm.den T t (I.renEnv ρ δ) :=
  @_root_.SSA.Interpreted.ETm.proof_den_ren 𝔸 _ _ S W _ I T

theorem _root_.SSA.Interpreted.ETm.den_wk {Γ : Ctx S} {l : S.LTy} {P : S.CTy} {A : S.Ty}
    (t : ETm S T.tid T.lck Γ l P) (γ : I.env Γ) (a : I.ty A) :
    ETm.den T (t.wk (B := A)) ((γ, a) : I.env (A :: Γ)) = ETm.den T t γ := by
  rw [ETm.wk, ETm.den_ren, I.renEnv_wk]

/-- `⟦e[σ]⟧_δ = ⟦e⟧_(⟦σ⟧_δ)`, for an erased term. -/
theorem _root_.SSA.Interpreted.ETm.den_subst : {Γ Δ : Ctx S} → {l : S.LTy} → {P : S.CTy} →
    (t : ETm S T.tid T.lck Γ l P) → (σ : Subst Γ Δ) → (δ : I.env Δ) →
    ETm.den T (t.subst σ) δ = ETm.den T t (I.substEnv σ δ) :=
  @_root_.SSA.Interpreted.ETm.proof_den_subst 𝔸 _ _ S W _ I T

/-- `⟦e[v/x]⟧_γ = ⟦e⟧_(γ, ⟦v⟧_γ)`, for an erased term. -/
theorem _root_.SSA.Interpreted.ETm.den_subst₁ {Γ : Ctx S} {l : S.LTy} {P : S.CTy} {A : S.Ty}
    (e : ETm S T.tid T.lck (A :: Γ) l P) (v : Tm S .pure Γ A) (γ : I.env Γ) :
    ETm.den T (e.subst₁ v) γ = ETm.den T e ((γ, I.val v γ) : I.env (A :: Γ)) := by
  rw [ETm.subst₁, ETm.den_subst, I.substEnv_cons, I.substEnv_id]

/-- The tree of an action of the signature has no ghost node. -/
theorem Model.erases_act (I : Model 𝔸 S W) (f : S.EOp) (a : I.ty (S.esrc f)) :
    I.Erases (Tree.thr (𝔸 := 𝔸) (I.act f a)) (Tree.thr (𝔸 := 𝔸) (I.act f a)) :=
  Model.proof_erases_act I f a

/-- `observe` followed by a continuation is a ghost node. -/
theorem Model.thr_observe_bind (I : Model 𝔸 S W) (A : S.Ty) (𝓟 : Fam 𝔸 (I.ty A) W) {X : Type}
    (k : I.ty A → Tree (thrSig 𝔸 I.sig).R X) :
    Tree.bind (Tree.thr (𝔸 := 𝔸) (I.observe A 𝓟)) k =
      Tree.node (⟨.inl (.inr (.observe A)), 𝓟⟩ : (thrSig 𝔸 I.sig).Act) k :=
  Model.proof_thr_observe_bind I A 𝓟 k

/-- **The tree of the erasure of a term is the tree of the term with the formulas forgotten and
the ghost nodes erased**, at the computational part of the environment.  No typing is asked. -/
theorem CTm.den_er : {Γ : Ctx S} → {ξ : Comp Γ} → {l : S.LTy} → {P : S.CTy} →
    (t : CTm T Γ ξ l P) → (γ : I.env Γ) → ErSem T l P (t.den γ) (ETm.den T t.er (I.cenv ξ γ)) :=
  @CTm.proof_den_er 𝔸 _ _ S W _ I T

/-- The same for a region, as a statement on trees. -/
theorem CTm.den_er_reg {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (r : CTm T Γ ξ l .reg)
    (γ : I.env Γ) : I.Erases (Tree.forget (r.den γ)) (ETm.den T r.er (I.cenv ξ γ)) :=
  CTm.den_er r γ

end Ref

end SSA.Interpreted
