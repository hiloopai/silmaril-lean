module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLoopCong7.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolUnif2.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqUnif.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolUnifEq.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

theorem EqSemD16.proof_pool_unifN (T : ThrModelD16 I) (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) :
    (EqSemD16.pool T hE hI hW1 hL).UnifN := by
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
      hM := ModelD16.mt_persAct hL hW1
      hE := ModelD16.mt_equivariant hE
      hI := ModelD16.mt_noInvent hI hW1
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

variable {Γ : Ctx S} {l k m m' : S.LTy}

theorem CTmD16.proof_keepsNames_of_part {h : CTmD16 T Γ m' (.lab m)} {M : LTyRD16 T.parts Γ m}
    (hM : ∀ (γ : I.env Γ) (e : I.lab m), ∀ q ∈ M.at γ e,
      supp (𝔸 := 𝔸) e ⊆ supp γ ∪ supp q.1) :
    h.KeepsNames M := by
  intro γ e _ q hq _ a ha
  have := hM γ e q hq ha
  simp only [Finset.mem_union] at this ⊢
  tauto

theorem CTmD16.proof_keepsNames_of_leftInverse {h : CTmD16 T Γ m' (.lab m)} {κ : CTmD16 T Γ m (.lab m')}
    (hκ : κ.Pure) (hinv : ∀ (γ : I.env Γ) (e : I.lab m), (h.ssubst κ).den γ e = Tree.ret e)
    (M : LTyRD16 T.parts Γ m) : h.KeepsNames M := by
  intro γ e e' _ _ he
  obtain ⟨σ, hσ, hσs⟩ := hκ.exists_map γ
  have h1 := hinv γ e
  rw [CTmD16.den_ssubst_lab, he, Tree.ret_bind, hσ] at h1
  have h2 : supp (𝔸 := 𝔸) e ⊆ supp γ ∪ supp e' := by
    have := supp_subset (hσs.apply e')
    rwa [Tree.ret_inj h1] at this
  exact h2.trans Finset.subset_union_left

end Rules

end Ref

end SSA
