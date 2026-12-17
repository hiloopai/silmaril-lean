module

public import Silmaril.SSA.KrishnaswamiAtomicErasure.RA.Atomic.EraseAct.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/EraseAct.lean
   Revision 689b6d0ecb6b53ec173fd19382d91d3a749f3f63. See docs/ssa/ssa-v2/krishnaswami-atomic-erasure.md. -/

public section

namespace SSA

open Nom SepAlg

namespace Designated.Ref

open _root_.SSA.Ref (actSigOf)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W}

variable {T : ThrModel I 𝒩}

/-- The tree of an action, then a continuation, is the node of the action. -/
private theorem thr_act_bind (f : S.EOp) (a : I.ty (S.esrc f)) {X : Type}
    (k : I.ty (S.etrg f) → Tree (thrSig 𝔸 I.sig).R X) :
    Tree.bind (Tree.thr (𝔸 := 𝔸) (I.act f a)) k =
      Tree.node (⟨.inl (.inl f), a⟩ : (thrSig 𝔸 I.sig).Act) k := by
  have h1 : Tree.thr (𝔸 := 𝔸) (I.act f a) =
      Tree.node (⟨.inl (.inl f), a⟩ : (thrSig 𝔸 I.sig).Act) Tree.ret :=
    (Tree.thr_node (𝔸 := 𝔸) (⟨.inl f, a⟩ : I.sig.Act) Tree.ret).trans
      (congrArg (Tree.node _) (funext fun b => Tree.thr_ret (𝔸 := 𝔸) (S := I.sig) b))
  rw [h1]
  exact (Tree.bind_node (R := (thrSig 𝔸 I.sig).R)
    (⟨.inl (.inl f), a⟩ : (thrSig 𝔸 I.sig).Act) Tree.ret k).trans
    (congrArg (Tree.node _) (funext fun b : I.ty (S.etrg f) =>
      Tree.ret_bind (R := (thrSig 𝔸 I.sig).R) b k))

/-- A thread node, then its continuation, read with the ghost kinds. -/
private theorem incl_thr₀ {X : Type} (k : ThrKind.{0}) (v : ThrKind.Arg 𝔸 k)
    (κ : ThrKind.Ret 𝔸 k → Tree (thrSig 𝔸 (actSigOf S I.base)).R X)
    (κ' : ThrKind.Ret 𝔸 k → Tree (thrSig 𝔸 I.sig).R X)
    (hκ : ∀ b, Tree.relabel₀ I.inclG RAV.ghostIncl_retBij (κ b) = κ' b) :
    Tree.relabel₀ I.inclG RAV.ghostIncl_retBij
        (Tree.bind (Tree.thrOp₀ (S := actSigOf S I.base) k v) κ) =
      Tree.bind (Tree.thrOp₀ (S := I.sig) k v) κ' :=
  (Tree.relabel₀_thrOp₀_bind I.inclG RAV.ghostIncl_retBij k v κ).trans
    (congrArg (Tree.bind _) (funext hκ))

theorem _root_.SSA.Designated.ETm.proof_relabel_den₀ : {Γ : Ctx S} → {l : S.LTy} → {P : S.CTy} →
    (t : ETm 𝒩 Γ l P) → (γ : I.env Γ) → ESemIncl I l P (t.den₀ T γ) (t.tree T γ)
  | _, _, _, .stoup, _ => fun e => Tree.relabel₀_ret _ _ e
  | _, _, _, .fst t, γ => fun e => ETm.proof_relabel_den₀ t γ (.inl e)
  | _, _, _, .snd t, γ => fun e => ETm.proof_relabel_den₀ t γ (.inr e)
  | _, _, _, .pair t s, γ => fun e =>
      match e with
      | .inl e => ETm.proof_relabel_den₀ t γ e
      | .inr e => ETm.proof_relabel_den₀ s γ e
  | _, _, _, .top, _ => fun e => e.elim
  | _, _, _, .lam r, γ => fun a => ETm.proof_relabel_den₀ r (γ, a)
  | _, _, _, .fix s t, γ => fun e => by
      simp only [ETm.tree, ETm.den₀]
      rw [Tree.relabel₀_bind, Tree.relabel₀_dagger,
        funext (ETm.proof_relabel_den₀ t γ), funext (ETm.proof_relabel_den₀ s γ)]
  | _, _, _, .app t v, γ => by
      simp only [ETm.tree, ETm.den₀]
      exact ETm.proof_relabel_den₀ t γ _
  | _, _, _, .let_ v r, γ => by
      simp only [ETm.tree, ETm.den₀]
      exact ETm.proof_relabel_den₀ r (γ, I.val v γ)
  | _, _, _, .op f v r, γ => by
      simp only [ETm.tree, ETm.den₀]
      rw [thr_act_bind]
      exact (Tree.relabel₀_act I.inclG RAV.ghostIncl_retBij f (I.val v γ) _).trans
        (congrArg (Tree.node _) (funext fun a => ETm.proof_relabel_den₀ r (γ, a)))
  | _, _, _, .letpair v r, γ => by
      simp only [ETm.tree, ETm.den₀]
      exact ETm.proof_relabel_den₀ r ((γ, (I.val v γ).1), (I.val v γ).2)
  | _, _, _, .case v r₁ r₂, γ => by
      simp only [ETm.tree, ETm.den₀]
      cases h : I.val v γ with
      | inl a => exact ETm.proof_relabel_den₀ r₁ (γ, a)
      | inr b => exact ETm.proof_relabel_den₀ r₂ (γ, b)
  | _, _, _, .abort v, γ => (I.val v γ).elim
  | _, _, .lab _, .slet t u, γ => fun e => by
      simp only [ETm.tree, ETm.den₀]
      rw [Tree.relabel₀_bind, ETm.proof_relabel_den₀ u γ e, funext (ETm.proof_relabel_den₀ t γ)]
  | _, _, .reg, .slet t u, γ => by
      simp only [ETm.tree, ETm.den₀]
      have h : Tree.relabel₀ I.inclG RAV.ghostIncl_retBij (ETm.den₀ T u γ) = ETm.tree T u γ :=
        ETm.proof_relabel_den₀ u γ
      show Tree.relabel₀ _ _ (Tree.bind _ _) = _
      rw [Tree.relabel₀_bind, h, funext (ETm.proof_relabel_den₀ t γ)]
  | _, _, _, .fork c r, γ => by
      simp only [ETm.tree, ETm.den₀]
      refine incl_thr₀ .fork _ _ _ fun b => ?_
      cases b with
      | inl a => exact ETm.proof_relabel_den₀ r (γ, T.tidN.of a)
      | inr u =>
        have h : Tree.relabel₀ I.inclG RAV.ghostIncl_retBij (ETm.den₀ T c γ) = ETm.tree T c γ :=
          ETm.proof_relabel_den₀ c γ
        show Tree.relabel₀ _ _ (Tree.bind (ETm.den₀ T c γ) fun _ => Tree.stop₀) =
          Tree.bind (ETm.tree T c γ) fun _ => Tree.stop₀
        rw [Tree.relabel₀_bind, h]
        exact congrArg (Tree.bind _) (funext fun _ => Tree.relabel₀_stop₀ _ _)
  | _, _, _, .join v r, γ => by
      simp only [ETm.tree, ETm.den₀]
      exact incl_thr₀ .join _ _ _ fun _ => ETm.proof_relabel_den₀ r γ
  | _, _, _, .detach v r, γ => by
      simp only [ETm.tree, ETm.den₀]
      exact incl_thr₀ .detach _ _ _ fun _ => ETm.proof_relabel_den₀ r γ
  | _, _, _, .newlock r, γ => by
      simp only [ETm.tree, ETm.den₀]
      exact incl_thr₀ .newlock _ _ _ fun ℓ => ETm.proof_relabel_den₀ r (γ, T.lckN.of ℓ)
  | _, _, _, .acquire v r, γ => by
      simp only [ETm.tree, ETm.den₀]
      exact incl_thr₀ .acquire _ _ _ fun _ => ETm.proof_relabel_den₀ r γ
  | _, _, _, .release v r, γ => by
      simp only [ETm.tree, ETm.den₀]
      exact incl_thr₀ .release _ _ _ fun _ => ETm.proof_relabel_den₀ r γ
  | _, _, _, .destroy v r, γ => by
      simp only [ETm.tree, ETm.den₀]
      exact incl_thr₀ .destroy _ _ _ fun _ => ETm.proof_relabel_den₀ r γ

end Designated.Ref

end SSA
