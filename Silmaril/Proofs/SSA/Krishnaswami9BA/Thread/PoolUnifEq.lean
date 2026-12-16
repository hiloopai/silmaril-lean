module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolUnifEq.Thms
public import Silmaril.SSA.Krishnaswami9BA.Thread.PoolLoopCong7.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EqUnif.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolUnifEq.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

section Rules

variable {Γ : Ctx S} {ξ : Comp Γ} {l k m m' : S.LTy}

theorem CTm9BA.proof_keepsNames_of_part {h : CTm9BA T Γ ξ m' (.lab m)} {M : LTyRD16 T.parts Γ m}
    (hM : ∀ (γ : I.env Γ) (e : I.lab m), ∀ q ∈ M.at γ e,
      supp (𝔸 := 𝔸) e ⊆ supp γ ∪ supp q.1) :
    h.KeepsNames M := by
  intro γ e _ q hq _ a ha
  have := hM γ e q hq ha
  simp only [Finset.mem_union] at this ⊢
  tauto

theorem CTm9BA.proof_keepsNames_of_leftInverse {h : CTm9BA T Γ ξ m' (.lab m)} {κ : CTm9BA T Γ ξ m (.lab m')}
    (hκ : κ.Pure) (hinv : ∀ (γ : I.env Γ) (e : I.lab m), (h.ssubst κ).den γ e = Tree.ret e)
    (M : LTyRD16 T.parts Γ m) : h.KeepsNames M := by
  intro γ e e' _ _ he
  obtain ⟨σ, hσ, hσs⟩ := hκ.exists_map γ
  have h1 := hinv γ e
  rw [CTm9BA.den_ssubst_lab, he, Tree.ret_bind, hσ] at h1
  have h2 : supp (𝔸 := 𝔸) e ⊆ supp γ ∪ supp e' := by
    have := supp_subset (hσs.apply e')
    rwa [Tree.ret_inj h1] at this
  exact h2.trans Finset.subset_union_left

end Rules

end Ref

end SSA
