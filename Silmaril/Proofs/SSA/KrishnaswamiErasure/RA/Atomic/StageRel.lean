module

public import Silmaril.SSA.KrishnaswamiErasure.RA.Atomic.StageRel.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/StageRel.lean
   Revision 38a3f6c3eb04c11840c4aebe570a09fdc1219ede. See docs/ssa/ssa-v2/krishnaswami-erasure.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV.Atomic

open _root_.SSA.RAV.Atomic _root_.SSA.RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam : Type} [Nominal 𝔸 Fam]

variable {𝒩 : sig.ThrDes} (T : Ref.ThrModel (interp 𝔸 Fam) 𝒩) (app : Fam → Val 𝔸 → T.Fml)

variable {T app}

theorem proof_observe_bind {A : sig.Ty} (𝓟 : SSA.Fam 𝔸 ((interp 𝔸 Fam).ty A) (StW 𝔸 Fam)) {X : Type}
    (d : (interp 𝔸 Fam).ty A → T.Tr X) :
    Tree.bind (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) ((interp 𝔸 Fam).observe A 𝓟)) d =
      Tree.node (⟨.inl (.inr (.observe A)), 𝓟⟩ : (thrSigF 𝔸 T.Fml (gsigW 𝔸 Fam)).Act) d := by
  have e : Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) ((interp 𝔸 Fam).observe A 𝓟) =
      Tree.node (⟨.inl (.inr (.observe A)), 𝓟⟩ : (thrSigF 𝔸 T.Fml (gsigW 𝔸 Fam)).Act)
        fun b => Tree.thrF (Tree.ret b) :=
    Tree.thrF_node_mk (S := gsigW 𝔸 Fam) (.inr (.observe A)) 𝓟 Tree.ret
  refine (congrArg (fun c => Tree.bind c d) e).trans ((Tree.bind_node _ _ d).trans ?_)
  exact congrArg (Tree.node _) (funext fun x =>
    (congrArg (fun c => Tree.bind c d) (Tree.thrF_ret x)).trans (Tree.ret_bind x d))

theorem proof_aPart_observe : (aPart T app).Observe :=
  fun {Γ l Post A P F} e {γ d} hfun hobs hds hr ρ hq D hD hK => by
  obtain ⟨V, q⟩ := ρ
  have hq0 : ((erasure 𝔸 Fam).eraseP q.1, q.2) ∈
      ((Ref.liftA T (P.subst e)).star F).sat γ := hq
  have hne : (((Ref.liftA T (P.subst e)).star F).sat γ).Nonempty := ⟨_, hq0⟩
  obtain ⟨q₁, f', ⟨hpre, -, -⟩, -, hjq⟩ := hq
  have hsup : Supports (↑D : Set 𝔸)
      (Tree.bind (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) ((interp 𝔸 Fam).observe A (P.fam γ))) d) := by
    have h1 : Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) ((interp 𝔸 Fam).observe A (P.fam γ)) :=
      fun π hπ => by
        rw [Ref.Interpretation.smul_observe, P.fam_smul, smul_eq_of_fixes_supp hπ]
    have h2 := Tree.supports_bind (Tree.thrF_supports (Fml := T.Fml) h1) hds
    rw [Set.union_self] at h2
    exact supports_mono (Finset.coe_subset.2 hD) h2
  show ASafeW ((erasure 𝔸 Fam).semUp T.sem) app _ _ D V _ q.1
  rw [proof_observe_bind] at hsup ⊢
  refine aSafeW_observe (x₀ := (interp 𝔸 Fam).val e γ) (hfun hne) (hobs hne) hsup hK.2.1
    ⟨f'.1.1, q₁.1.1, join_comm hjq.1.1, hpre⟩ fun D' hDD => ?_
  exact hr ((interp 𝔸 Fam).val e γ) (V, q) ⟨hq0, (T.val_eq e γ).symm⟩ D'
    ((Finset.subset_of_eq (Ref.supp_cons_val e γ)).trans (hD.trans hDD)) (aPart_knMono hDD hK)

end RAV.Atomic

end SSA.Designated
