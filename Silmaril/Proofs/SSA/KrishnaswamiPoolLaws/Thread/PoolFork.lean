module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolFork.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Thread.PoolValid.Thms
public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolSync.Thms
public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolUnion.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolFork.lean
   Revision 0073283811a26494f0d9949b79fb87b73d97a6fe. See docs/ssa/ssa-v2/krishnaswami-pool-laws.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q]

theorem ShowsLeS.proof_poolLe₂ (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Sp₁ Sp₂ : Finset 𝔸 → Set (Part 𝔸 W Fml)} {s₁ s₂ D : Finset 𝔸}
    {c₁ c₁' c₂ c₂' : Tree (thrSigF 𝔸 Fml S).R X} {p₁ p₂ : Part 𝔸 W Fml}
    (h₁ : ShowsLeS M sem Sp₁ s₁ c₁ c₁' p₁) (h₂ : ShowsLeS M sem Sp₂ s₂ c₂ c₂' p₂)
    (hc₁ : Supports (↑s₁ : Set 𝔸) c₁') (hc₂ : Supports (↑s₂ : Set 𝔸) c₂')
    (hs₁ : s₁ ⊆ D) (hs₂ : s₂ ⊆ D) {σ : Cfg 𝔸 S W Fml X} {t₁ t₂ : 𝔸} (hne : t₂ ≠ t₁)
    (ht₁ : σ.pool.val t₁ = some (c₁, p₁)) (ht₂ : σ.pool.val t₂ = some (c₂, p₂)) {q : E.Q}
    (hK : Known E D σ q) (hG : Sound M sem E (D, σ, q))
    (hG' : Sound M sem E (D, σ.setThr t₁ c₁' p₁, q))
    (hSp₁ : StopOk sem Sp₁ (σ.tok.val t₁)) (hSp₂ : StopOk sem Sp₂ (σ.tok.val t₂)) :
    PoolLe M sem E D σ ((σ.setThr t₁ c₁' p₁).setThr t₂ c₂' p₂) q :=
  (h₁.poolLe hW hM hE hI hsem hc₁ hs₁ ht₁ hK hG hSp₁).trans
    (h₂.poolLe hW hM hE hI hsem hc₂ hs₂
      (show (σ.setThr t₁ c₁' p₁).pool.val t₂ = some (c₂, p₂) from
        (FMap.val_insert_of_ne _ hne _).trans ht₂)
      (hK.setThr ht₁ (hc₁.mono (Finset.coe_subset.2 hs₁))) hG' hSp₂)

theorem ValidRuns.proof_sound_two (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Post₁ Post₂ : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp₁ Sp₂ : Finset 𝔸 → Set (Part 𝔸 W Fml)} {s₁ s₂ D : Finset 𝔸}
    {c₁ c₂ : Tree (thrSigF 𝔸 Fml S).R X} {p₁ p₂ : Part 𝔸 W Fml}
    (h₁ : ValidRuns M sem Post₁ Sp₁ s₁ c₁ p₁) (h₂ : ValidRuns M sem Post₂ Sp₂ s₂ c₂ p₂)
    (hs₁ : s₁ ⊆ D) (hs₂ : s₂ ⊆ D) {σ : Cfg 𝔸 S W Fml X} {t₁ t₂ : 𝔸}
    (ht₁ : σ.pool.val t₁ = some (c₁, p₁)) (ht₂ : σ.pool.val t₂ = some (c₂, p₂))
    (hdom : σ.pool.dom ⊆ {t₁, t₂}) (hout : σ.out.dom = ∅) {q : E.Q}
    (hK : Known E D σ q) (hfit : Fits sem σ (E.part q))
    (hSp₁ : StopOk sem Sp₁ (σ.tok.val t₁)) (hSp₂ : StopOk sem Sp₂ (σ.tok.val t₂)) :
    Sound M sem E (D, σ, q) :=
  _root_.SSA.Pool.sound_two hW hM hE hI hsem hK hfit ht₁ ht₂ hdom hout
    (fun _ hS hF => Sound.of_known hW (hS.known (h₁.sup.mono (Finset.coe_subset.2 hs₁))) hF
      fun u' hr => (h₁.runs _ D _ t₁ _ _ hs₁ hS hSp₁ hF u'.1 u'.2.1 u'.2.2 hr).nofault)
    (fun _ hS hF => Sound.of_known hW (hS.known (h₂.sup.mono (Finset.coe_subset.2 hs₂))) hF
      fun u' hr => (h₂.runs _ D _ t₂ _ _ hs₂ hS hSp₂ hF u'.1 u'.2.1 u'.2.2 hr).nofault)

theorem ShowsLeS.proof_poolLe₂_valid (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Post₁ Post₂ : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp₁ Sp₂ : Finset 𝔸 → Set (Part 𝔸 W Fml)} {s₁ s₂ D : Finset 𝔸}
    {c₁ c₁' c₂ c₂' : Tree (thrSigF 𝔸 Fml S).R X} {p₁ p₂ : Part 𝔸 W Fml}
    (h₁ : ShowsLeS M sem Sp₁ s₁ c₁ c₁' p₁) (h₂ : ShowsLeS M sem Sp₂ s₂ c₂ c₂' p₂)
    (hv₁ : ValidRuns M sem Post₁ Sp₁ s₁ c₁' p₁) (hv₂ : ValidRuns M sem Post₂ Sp₂ s₂ c₂ p₂)
    (hc₂ : Supports (↑s₂ : Set 𝔸) c₂')
    (hs₁ : s₁ ⊆ D) (hs₂ : s₂ ⊆ D) {σ : Cfg 𝔸 S W Fml X} {t₁ t₂ : 𝔸} (hne : t₂ ≠ t₁)
    (ht₁ : σ.pool.val t₁ = some (c₁, p₁)) (ht₂ : σ.pool.val t₂ = some (c₂, p₂))
    (hdom : σ.pool.dom ⊆ {t₁, t₂}) (hout : σ.out.dom = ∅) {q : E.Q}
    (hK : Known E D σ q) (hG : Sound M sem E (D, σ, q))
    (hSp₁ : StopOk sem Sp₁ (σ.tok.val t₁)) (hSp₂ : StopOk sem Sp₂ (σ.tok.val t₂)) :
    PoolLe M sem E D σ ((σ.setThr t₁ c₁' p₁).setThr t₂ c₂' p₂) q := by
  obtain ⟨g₁, -, -, hrest⟩ := replace_start ht₁ hG.here.fits
  have hdom' : (σ.setThr t₁ c₁' p₁).pool.dom ⊆ {t₁, t₂} := by
    intro x hx
    simp only [Cfg.setThr, FMap.dom_insert, Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · exact Finset.mem_insert_self _ _
    · exact hdom hx
  exact ShowsLeS.proof_poolLe₂ hW hM hE hI hsem h₁ h₂ hv₁.sup hc₂ hs₁ hs₂ hne ht₁ ht₂ hK hG
    (ValidRuns.proof_sound_two hW hM hE hI hsem hv₁ hv₂ hs₁ hs₂
      (show (σ.setThr t₁ c₁' p₁).pool.val t₁ = some (c₁', p₁) from FMap.val_insert_self _ _ _)
      (show (σ.setThr t₁ c₁' p₁).pool.val t₂ = some (c₂, p₂) from
        (FMap.val_insert_of_ne _ hne _).trans ht₂)
      hdom' hout (hK.setThr ht₁ (hv₁.sup.mono (Finset.coe_subset.2 hs₁))) (hrest c₁').2
      hSp₁ hSp₂)
    hSp₁ hSp₂

end Pool

end SSA
