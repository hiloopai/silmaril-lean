module

public import Silmaril.SSA.Krishnaswami9BA.Thread.PoolUnifEq.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqUnif.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Thread.PoolLoopCong7.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolUnifEq.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

theorem _root_.SSA.Designated.SC.EqSem.proof_pool_unifN (T : ThrModel I.toInterpretation 𝒩) (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) :
    (EqSem.pool T hE hI hW1 hL).UnifN := by
  intro X Y Z _ _ _ Q₀ J₀ J₀' sc c c' τ _ hJs _ hc hc' hτ hJJ hN hs hs' hle D x p hsc hx hm
  have hu : ∀ {A : Type} [Nominal 𝔸 A] {K₀ : Set (A × Part 𝔸 W T.Fml)} {t : T.Tr (Y ⊕ A)} {D p},
      I.Mt.SafeDRev T.sem (fun D => sumPost (Machine.namesPost Q₀ D) (Machine.namesPost K₀ D))
        (fun _ => ∅) D t p →
      I.Mt.SafeDRev T.sem (fun D => sumPost Set.univ (Machine.namesPost K₀ D)) (fun _ => ∅) D t p :=
    fun h => h.conseq (fun _ y hy => by
      obtain ⟨y | x, p'⟩ := y
      · exact trivial
      · exact hy) fun _ => subset_rfl
  have H : Pool.UnifHypRev I.Mt T.sem (Machine.namesPost J₀) (Machine.namesPost J₀') sc c c' τ :=
    { hW := hW1
      hM := Model.mt_persAct hL hW1
      hE := Model.mt_equivariant hE
      hI := Model.mt_noInvent hI hW1
      hsem := T.sem_smul
      hJ := fun _ _ h _ he => ⟨he.1, he.2.trans h⟩
      hJ' := fun _ _ h _ he => ⟨he.1, he.2.trans h⟩
      hcs := hc
      hcs' := hc'
      hτs := hτ
      hc := fun D a p h1 h2 h3 => hu (hs D a p h1 h2 h3)
      hc' := fun D a p h1 h2 h3 => hu (hs' D a p h1 h2 h3)
      hτJ := fun _ a p h => ⟨hJJ a p h.1, h.2⟩ }
  have hJ₀ : ∀ π : FinPerm 𝔸, (∀ a ∈ sc, π a = a) → ∀ a p, (a, p) ∈ J₀ → (π • a, π • p) ∈ J₀ :=
    fun π hπ a p h => by
      have e := hJs π fun a ha => hπ a (Finset.mem_coe.1 ha)
      rw [← e]
      exact Set.smul_mem_smul_set h
  have hτx : Supports (↑D : Set 𝔸) (Tree.ret (τ x) : T.Tr Z) :=
    Pool.supports_ret_image hτ hsc hx
  exact ⟨Machine.SafeDRev.dagger hc hs hsc hx hm,
    Machine.SafeDRev.dagger hc' hs' hsc hτx ⟨hJJ x p hm.1, hm.2⟩,
    Pool.EquivRev.unif H hJ₀ hN (fun D a p h1 h2 h3 => (hle D a p h1 h2 h3).2.2) hsc hx hm⟩

section Rules

variable {Γ : Ctx S} {ξ : Comp Γ} {l k m m' : S.LTy}

theorem CTm.proof_keepsNames_of_part {h : CTm T Γ ξ m' (.lab m)} {M : LTyR T.parts Γ m}
    (hM : ∀ (γ : I.env Γ) (e : I.lab m), ∀ q ∈ M.at γ e,
      supp (𝔸 := 𝔸) e ⊆ supp γ ∪ supp q.1) :
    h.KeepsNames M := by
  intro γ e _ q hq _ a ha
  have := hM γ e q hq ha
  simp only [Finset.mem_union] at this ⊢
  tauto

theorem CTm.proof_keepsNames_of_leftInverse {h : CTm T Γ ξ m' (.lab m)} {κ : CTm T Γ ξ m (.lab m')}
    (hκ : κ.Pure) (hinv : ∀ (γ : I.env Γ) (e : I.lab m), (h.ssubst κ).den γ e = Tree.ret e)
    (M : LTyR T.parts Γ m) : h.KeepsNames M := by
  intro γ e e' _ _ he
  obtain ⟨σ, hσ, hσs⟩ := hκ.exists_map γ
  have h1 := hinv γ e
  rw [CTm.den_ssubst_lab, he, Tree.ret_bind, hσ] at h1
  have h2 : supp (𝔸 := 𝔸) e ⊆ supp γ ∪ supp e' := by
    have := supp_subset (hσs.apply e')
    rwa [Tree.ret_inj h1] at this
  exact h2.trans Finset.subset_union_left

end Rules

end Ref

end SSA.Designated
