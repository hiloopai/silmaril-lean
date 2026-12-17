module

public import Silmaril.SSA.KrishnaswamiUnifRuns.Thread.PoolUnifRuns.Thms
public import Silmaril.SSA.KrishnaswamiLoopRuns.Conc.EqPoolRuns.Thms
public import Silmaril.SSA.KrishnaswamiFixUnifRuns.Conc.EqUnifRuns.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolUnifEqRuns.lean
   Revision 952a19cc2f180390b1094bccffd6788e76e9a6da.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-fix-unif-runs.md. -/

public section

namespace SSA.Designated.Ref

open _root_.SSA.Ref _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

/-- The names that support the body of a loop and its entry support the loop. -/
private theorem supports_dagger_of {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] {sc D : Finset 𝔸}
    {c : X → T.Tr (Y ⊕ X)} (hc : FunSupports (↑sc : Set 𝔸) c) (hsc : sc ⊆ D) {x : X}
    (hx : Supports (↑D : Set 𝔸) (Tree.ret x : T.Tr X)) :
    Supports (↑D : Set 𝔸) (Tree.dagger c x) := fun π hπ => by
  rw [hc.dagger π (fun a ha => hπ a (Finset.mem_coe.2 (hsc (Finset.mem_coe.1 ha)))) x]
  congr 1
  exact Tree.ret_inj ((Tree.smul_ret π x).symm.trans (hx π hπ))

theorem FixUnifProofs.pool_unifN (T : ThrModel I.toInterpretation 𝒩)
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) :
    (EqSemRuns.pool T hE hI hW1 hL).UnifN := by
  intro X Y Z _ _ _ Q₀ J₀ J₀' sc c c' τ _ hJs _ hc hc' hτ hJJ hN hs hs' hle D x p hsc hx hm
  have hτx : Supports (↑D : Set 𝔸) (Tree.ret (τ x) : T.Tr Z) :=
    Pool.supports_ret_image hτ hsc hx
  by_cases hst : Pool.HasStart I.sig Y T.sem D p
  swap
  · -- a part with no start
    have h1 := supports_dagger_of hc hsc hx
    have h2 := supports_dagger_of hc' hsc hτx
    exact ⟨Pool.ValidRuns.of_not_hasStart hst h1, Pool.ValidRuns.of_not_hasStart hst h2,
      Pool.LeR.of_not_hasStart hst h1 h2, Pool.LeR.of_not_hasStart hst h2 h1⟩
  -- a part with a start: the invariants, cut down to the parts that have a start
  have hM : ∀ a, I.Mt.PersAct a := Model.mt_persAct hL hW1
  have hEt : I.Mt.Equivariant := Model.mt_equivariant hE
  have hIt : I.Mt.NoInvent := Model.mt_noInvent hI hW1
  have hmono : ∀ {A : Type} [Nominal 𝔸 A] (K₀ : Set (A × Part 𝔸 W T.Fml)) (D₁ D₂ : Finset 𝔸),
      D₁ ⊆ D₂ → sumPost (Machine.namesPost Q₀ D₁) (Machine.namesPost K₀ D₁) ⊆
        sumPost (Machine.namesPost Q₀ D₂) (Machine.namesPost K₀ D₂) :=
    fun K₀ _ _ h => monotone_sumPost (monotone_namesPost Q₀) (monotone_namesPost K₀) h
  have hu : ∀ {A : Type} [Nominal 𝔸 A] {K₀ : Set (A × Part 𝔸 W T.Fml)} {t : T.Tr (Y ⊕ A)} {D p},
      Pool.ValidRuns I.Mt T.sem
        (fun D => sumPost (Machine.namesPost Q₀ D) (Machine.namesPost K₀ D)) (fun _ => ∅) D t p →
      Pool.ValidRuns I.Mt T.sem
        (fun D => sumPost Set.univ
          (Machine.namesPost {y | y ∈ K₀ ∧ Pool.HasStart I.sig A T.sem ∅ y.2} D))
        (fun _ => ∅) D t p :=
    fun {A} _ K₀ _ _ _ h =>
      (h.hasStart hW1 hM hEt hIt T.sem_smul (hmono K₀)).conseq (fun _ y hy => by
        obtain ⟨y | a, r⟩ := y
        · exact trivial
        · exact ⟨⟨hy.1.1, hy.2.cast⟩, hy.1.2⟩) fun _ => subset_rfl
  have H : Pool.UnifHypR I.Mt T.sem
      (Machine.namesPost {y | y ∈ J₀ ∧ Pool.HasStart I.sig X T.sem ∅ y.2})
      (Machine.namesPost {y | y ∈ J₀' ∧ Pool.HasStart I.sig Z T.sem ∅ y.2}) sc c c' τ :=
    { hW := hW1
      hM := hM
      hE := hEt
      hI := hIt
      hsem := T.sem_smul
      hJ := fun _ _ h _ he => ⟨he.1, he.2.trans h⟩
      hJ' := fun _ _ h _ he => ⟨he.1, he.2.trans h⟩
      hcs := hc
      hcs' := hc'
      hτs := hτ
      hc := fun D a p h1 h2 h3 => hu (hs D a p h1 h2 ⟨h3.1.1, h3.2⟩)
      hc' := fun D a p h1 h2 h3 => hu (hs' D a p h1 h2 ⟨h3.1.1, h3.2⟩)
      hτJ := fun _ a p h => ⟨⟨hJJ a p h.1.1 h.1.2.cast, h.1.2.cast⟩, h.2⟩ }
  have hJ₀ : ∀ π : FinPerm 𝔸, (∀ a ∈ sc, π a = a) → ∀ a p,
      (a, p) ∈ {y : X × Part 𝔸 W T.Fml | y ∈ J₀ ∧ Pool.HasStart I.sig X T.sem ∅ y.2} →
      (π • a, π • p) ∈ {y : X × Part 𝔸 W T.Fml | y ∈ J₀ ∧ Pool.HasStart I.sig X T.sem ∅ y.2} :=
    fun π hπ a p h => by
      have e := hJs π fun a ha => hπ a (Finset.mem_coe.1 ha)
      refine ⟨?_, h.2.smul T.sem_smul π⟩
      rw [← e]
      exact Set.smul_mem_smul_set h.1
  have hmS : (x, p) ∈ Machine.namesPost
      {y : X × Part 𝔸 W T.Fml | y ∈ J₀ ∧ Pool.HasStart I.sig X T.sem ∅ y.2} D :=
    ⟨⟨hm.1, hst.cast.any⟩, hm.2⟩
  exact ⟨Pool.ValidRuns.dagger hW1 hM hEt hIt T.sem_smul
      (fun _ _ h => monotone_namesPost Q₀ h) hc hs hsc hx hm,
    Pool.ValidRuns.dagger hW1 hM hEt hIt T.sem_smul
      (fun _ _ h => monotone_namesPost Q₀ h) hc' hs' hsc hτx
      ⟨hJJ x p hm.1 hst.cast.any, hm.2⟩,
    Pool.EquivRet.unif_runs H hJ₀ (fun a p h => hN a p h.1)
      (fun D a p h1 h2 h3 => (hle D a p h1 h2 ⟨h3.1.1, h3.2⟩).2.2) hsc hx hmS⟩

end SSA.Designated.Ref
