module

public import Silmaril.SSA.Krishnaswami9BA.Conc.EraseDen.Defs
import Silmaril.Proofs.SSA.Krishnaswami9BA.Conc.EraseDen

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EraseDen.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

namespace Tree

section Ops

variable {𝔸 : Type u} [DecidableEq 𝔸] {Fml : Type u} [Nominal 𝔸 Fml] {S : ActSig.{u}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {X : Type u}

theorem smul_stop₀ [MulAction (FinPerm 𝔸) X] (π : FinPerm 𝔸) :
    π • (stop₀ : Tree (thrSig 𝔸 S).R X) = stop₀ :=
  proof_smul_stop₀ π

omit [DecidableEq 𝔸] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
/-- A thread node with formulas and its continuation, with the formulas forgotten. -/
theorem forget_thrOp_bind (k : ThrKind.{u}) (v : ThrKind.ArgF 𝔸 Fml k)
    (κ : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X) :
    forget (Tree.bind (thrOp (S := S) k v) κ) =
      Tree.bind (thrOp₀ (S := S) k (ThrKind.forgetArg 𝔸 Fml k v)) fun b => forget (κ b) :=
  proof_forget_thrOp_bind k v κ

omit [DecidableEq 𝔸] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
/-- The tree that stops its thread, with the formulas forgotten. -/
theorem forget_stopT :
    forget (stopT : Tree (thrSigF 𝔸 Fml S).R X) = (stop₀ : Tree (thrSig 𝔸 S).R X) :=
  proof_forget_stopT

end Ops

end Tree

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W}

variable {T : ThrModelD16 I}

/-- The tree of an erased term is equivariant in the environment. -/
theorem _root_.SSA.ETm.den_smul (π : FinPerm 𝔸) : {Γ : Ctx S} → {l : S.LTy} → {P : S.CTy} →
    (t : ETm S T.tid T.lck Γ l P) → (γ : I.env Γ) →
    ESemRel I π l P (t.den T γ) (t.den T (π • γ)) :=
  @_root_.SSA.ETm.proof_den_smul 𝔸 _ _ S W _ I T π

/-- The names of the environment support the tree of an erased region. -/
theorem _root_.SSA.ETm.supports_den {Γ : Ctx S} {l : S.LTy} (r : ETm S T.tid T.lck Γ l .reg)
    (γ : I.env Γ) : Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (r.den T γ) := fun π hπ => by
  have h : π • r.den T γ = r.den T (π • γ) := ETm.den_smul π r γ
  rw [h, smul_eq_of_fixes_supp hπ]

/-! ## Renaming and substitution -/

/-- The tree of a renamed erased term. -/
theorem _root_.SSA.ETm.den_ren : {Γ Δ : Ctx S} → {l : S.LTy} → {P : S.CTy} →
    (t : ETm S T.tid T.lck Γ l P) → (ρ : Ren Γ Δ) → (δ : I.env Δ) →
    (t.ren ρ).den T δ = t.den T (I.renEnv ρ δ) :=
  @_root_.SSA.ETm.proof_den_ren 𝔸 _ _ S W _ I T

theorem _root_.SSA.ETm.den_wk {Γ : Ctx S} {l : S.LTy} {P : S.CTy} {A : S.Ty}
    (t : ETm S T.tid T.lck Γ l P) (γ : I.env Γ) (a : I.ty A) :
    (t.wk (B := A)).den T ((γ, a) : I.env (A :: Γ)) = t.den T γ := by
  rw [ETm.wk, ETm.den_ren, I.renEnv_wk]

/-- `⟦e[σ]⟧_δ = ⟦e⟧_(⟦σ⟧_δ)`, for an erased term. -/
theorem _root_.SSA.ETm.den_subst : {Γ Δ : Ctx S} → {l : S.LTy} → {P : S.CTy} →
    (t : ETm S T.tid T.lck Γ l P) → (σ : Subst Γ Δ) → (δ : I.env Δ) →
    (t.subst σ).den T δ = t.den T (I.substEnv σ δ) :=
  @_root_.SSA.ETm.proof_den_subst 𝔸 _ _ S W _ I T

/-- `⟦e[v/x]⟧_γ = ⟦e⟧_(γ, ⟦v⟧_γ)`, for an erased term. -/
theorem _root_.SSA.ETm.den_subst₁ {Γ : Ctx S} {l : S.LTy} {P : S.CTy} {A : S.Ty}
    (e : ETm S T.tid T.lck (A :: Γ) l P) (v : Tm S .pure Γ A) (γ : I.env Γ) :
    (e.subst₁ v).den T γ = e.den T ((γ, I.val v γ) : I.env (A :: Γ)) := by
  rw [ETm.subst₁, ETm.den_subst, I.substEnv_cons, I.substEnv_id]

/-- The tree of an action of the signature has no ghost node. -/
theorem ModelD16.erases_act (I : ModelD16 𝔸 S W) (f : S.EOp) (a : I.ty (S.esrc f)) :
    I.Erases (Tree.thr (𝔸 := 𝔸) (I.act f a)) (Tree.thr (𝔸 := 𝔸) (I.act f a)) :=
  ModelD16.proof_erases_act I f a

/-- `observe` followed by a continuation is a ghost node. -/
theorem ModelD16.thr_observe_bind (I : ModelD16 𝔸 S W) (A : S.Ty) (𝓟 : Fam 𝔸 (I.ty A) W) {X : Type}
    (k : I.ty A → Tree (thrSig 𝔸 I.sig).R X) :
    Tree.bind (Tree.thr (𝔸 := 𝔸) (I.observe A 𝓟)) k =
      Tree.node (⟨.inl (.inr (.observe A)), 𝓟⟩ : (thrSig 𝔸 I.sig).Act) k :=
  ModelD16.proof_thr_observe_bind I A 𝓟 k

/-- **The tree of the erasure of a term is the tree of the term with the formulas forgotten and
the ghost nodes erased**, at the computational part of the environment.  No typing is asked. -/
theorem CTm9BA.den_er : {Γ : Ctx S} → {ξ : Comp Γ} → {l : S.LTy} → {P : S.CTy} →
    (t : CTm9BA T Γ ξ l P) → (γ : I.env Γ) → ErSem T l P (t.den γ) (t.er.den T (I.cenv ξ γ)) :=
  @CTm9BA.proof_den_er 𝔸 _ _ S W _ I T

/-- The same for a region, as a statement on trees. -/
theorem CTm9BA.den_er_reg {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (r : CTm9BA T Γ ξ l .reg)
    (γ : I.env Γ) : I.Erases (Tree.forget (r.den γ)) (r.er.den T (I.cenv ξ γ)) :=
  CTm9BA.den_er r γ

end Ref

end SSA
