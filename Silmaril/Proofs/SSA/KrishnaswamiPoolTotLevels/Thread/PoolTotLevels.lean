module

public import Silmaril.SSA.KrishnaswamiPoolTotLevels.Thread.PoolTotLevels.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolTotLevels.lean
   Revision 95e9c8ce9ffb4a0ef2b90529e09df2e79f50fad2. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.SC.Pool.LevelProofs

open _root_.SSA.Pool
open Nom SepAlg Machine
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
  {p : Part 𝔸 W Fml} {lvl : Fml → ℕ} {ℓ₁ ℓ₂ : 𝔸} {R₁ R₂ : Fml}

theorem not_safeDTot_acquire_acquire {Q : PostT 𝔸 W Fml X} {SpT : PostP 𝔸 W Fml}
    {m : WithTop ℕ} {O : Finset ℕ} {r : Tree (thrSigF 𝔸 Fml S).R X}
    (h₁ : p.2.2.1.val ℓ₁ = some (LCell.full false R₁))
    (h₂ : p.2.2.1.val ℓ₂ = some (LCell.full false R₂)) (hne : ℓ₁ ≠ ℓ₂)
    (he₁ : emp ∈ sem R₁) (hl : lvl R₁ ≤ lvl R₂) :
    ¬ M.SafeDTotRev True sem lvl Q SpT D (acquireN ℓ₁ (acquireN ℓ₂ r)) p m O := by
  intro hs
  obtain ⟨cl, q₀, hh, hj, -, hall⟩ := hs.unfold.acquire ℓ₁ _ rfl
  have hf : cl.fml = R₁ := (cell_sub_full (Sub.of_join_right hj) h₁).1
  have hs₂ := hall emp (hf ▸ he₁) _ _ (cell_flip_part hj h₁ hh true) (join_emp _)
  obtain ⟨cl₂, q₂, -, hj₂, hb, -⟩ := hs₂.unfold.acquire ℓ₂ _ rfl
  have hv : (p.2.2.1.insert ℓ₁ ((LCell.full false R₁).setHeld true)).val ℓ₂ =
      some (LCell.full false R₂) := by
    rw [FMap.val_insert_of_ne _ hne.symm]
    exact h₂
  have hf₂ : cl₂.fml = R₂ := (cell_sub_full (Sub.of_join_right hj₂) hv).1
  have hlt := (hb trivial).2 _ (Finset.mem_insert_self _ _)
  rw [hf, hf₂] at hlt
  exact absurd hlt (not_lt.2 hl)

theorem precise_of_emp {R : Fml} (hR : ∀ q ∈ sem R, q = emp) : Precise sem R :=
  fun _ q q' hq hq' _ _ => (hR q hq).trans (hR q' hq').symm

theorem safeD_acquire_release {ℓ : 𝔸} {R : Fml} {r : Tree (thrSigF 𝔸 Fml S).R X}
    {p₀ : Part 𝔸 W Fml} (he : emp ∈ sem R) (hR : ∀ q ∈ sem R, q = emp)
    (hfull : Join p₀ (cell W ℓ (LCell.full false R)) p) (hℓ : ℓ ∈ D)
    (hr : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D r p) :
    M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D (acquireN ℓ (releaseN ℓ r)) p := by
  have hsr := hr.unfold.sup
  refine safeD_acquireRev (cl := LCell.full false R)
    (supports_acquireN (Finset.mem_coe.2 hℓ) (supports_releaseN (Finset.mem_coe.2 hℓ) hsr)) rfl
    hfull fun pR hpR p₁ p' hj1 hj2 => ?_
  obtain rfl := hR pR hpR
  obtain rfl := join_func hj2 (join_emp p₁)
  have hD : D ⊆ D ∪ supp (emp : Part 𝔸 W Fml) := Finset.subset_union_left
  refine safeD_releaseRev (cl := (LCell.full false R).setHeld true)
    (supports_releaseN (Finset.mem_coe.2 (hD hℓ)) (hsr.mono (Finset.coe_subset.2 hD))) rfl
    (precise_of_emp hR) hj1 he (join_comm (join_emp p₀)) fun p'' hj'' => ?_
  obtain rfl := join_func hj'' hfull
  exact hr.weaken hD (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)

theorem safeD_release_ret {ℓ : 𝔸} {R : Fml} {x : X} {p₀ : Part 𝔸 W Fml} (he : emp ∈ sem R)
    (hR : ∀ q ∈ sem R, q = emp) (hheld : Join p₀ (cell W ℓ (LCell.full true R)) p) (hℓ : ℓ ∈ D)
    (hx : Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X)) :
    M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D
      (releaseN ℓ (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X)) p :=
  safeD_releaseRev (cl := LCell.full true R) (supports_releaseN (Finset.mem_coe.2 hℓ) hx) rfl
    (precise_of_emp hR) hheld he (join_comm (join_emp p₀)) fun _ _ => safeD_retRev hx trivial

theorem validRuns_acquire_op {ℓ : 𝔸} {R : Fml} (hR : ∀ q ∈ sem R, q = emp)
    (h : p.2.2.1.val ℓ = some (LCell.full false R)) (hℓ : ℓ ∈ D) :
    ValidRuns M sem (fun _ => {e | e.2 = heldAt p ℓ R}) Sp D
      (Tree.op (⟨.inr .acquire, ℓ⟩ : (thrSigF 𝔸 Fml S).Act)) p := by
  have hu : Supports (↑D : Set 𝔸)
      (Tree.ret PUnit.unit : Tree (thrSigF 𝔸 Fml S).R PUnit.{u + 1}) :=
    fun π _ => Tree.smul_ret π _
  have hs : M.SafeDRev sem (fun _ => {e : PUnit.{u + 1} × Part 𝔸 W Fml | e.2 = heldAt p ℓ R})
      (fun _ => ∅) D (acquireN ℓ (Tree.ret PUnit.unit)) p := by
    refine safeD_acquireRev (cl := LCell.full false R) (supports_acquireN (Finset.mem_coe.2 hℓ) hu)
      rfl (join_cell_erase h) fun pR hpR p₁ p' hj1 hj2 => ?_
    obtain rfl := hR pR hpR
    obtain rfl := join_func hj2 (join_emp p₁)
    exact safeD_retRev (hu.mono (Finset.coe_subset.2 Finset.subset_union_left))
      (join_func hj1 (cell_flip (join_cell_erase h) h (Or.inr rfl) true))
  exact (hs.validRuns (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)).conseq
    (fun _ => subset_rfl) (fun _ => Set.empty_subset _)

theorem EquivR.acquire_acquire_release_release (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {x : X} (h₁ : p.2.2.1.val ℓ₁ = some (LCell.full false R₁))
    (h₂ : p.2.2.1.val ℓ₂ = some (LCell.full false R₂)) (hne : ℓ₁ ≠ ℓ₂)
    (he₁ : emp ∈ sem R₁) (hR₁ : ∀ q ∈ sem R₁, q = emp)
    (he₂ : emp ∈ sem R₂) (hR₂ : ∀ q ∈ sem R₂, q = emp) (hℓ₁ : ℓ₁ ∈ D) (hℓ₂ : ℓ₂ ∈ D)
    (hx : Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X)) :
    EquivR M sem Sp D (ar2 ℓ₁ ℓ₂ (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X)) (Tree.ret x) p := by
  have valid : ∀ {D' : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {q : Part 𝔸 W Fml},
      M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D' c q →
      ValidRuns M sem (fun _ => Set.univ) Sp D' c q := fun hs =>
    (hs.validRuns (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)).conseq
      (fun _ => subset_rfl) (fun _ => Set.empty_subset _)
  have k₁ : (heldAt p ℓ₁ R₁).2.2.1.val ℓ₁ = some (LCell.full true R₁) :=
    FMap.val_insert_self _ _ _
  have k₂ : (heldAt p ℓ₁ R₁).2.2.1.val ℓ₂ = some (LCell.full false R₂) :=
    (FMap.val_insert_of_ne _ hne.symm _).trans h₂
  have inner : ∀ D', D ⊆ D' → EquivR M sem Sp D'
      (acquireN ℓ₂ (releaseN ℓ₂ (releaseN ℓ₁ (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X))))
      (releaseN ℓ₁ (Tree.ret x)) (heldAt p ℓ₁ R₁) := by
    intro D' hD
    have hx' := hx.mono (Finset.coe_subset.2 hD)
    have hs := safeD_release_ret (M := M) he₁ hR₁ (join_cell_erase k₁) (hD hℓ₁) hx'
    exact EquivR.acquire_release_runs hW hE hsem (join_cell_erase k₂)
      (valid (safeD_acquire_release he₂ hR₂ (join_cell_erase k₂) (hD hℓ₂) hs)) (valid hs)
  have hsup : Supports (↑D : Set 𝔸)
      (releaseN ℓ₁ (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X)) :=
    supports_releaseN (Finset.mem_coe.2 hℓ₁) hx
  have hsup₂ : Supports (↑D : Set 𝔸)
      (acquireN ℓ₂ (releaseN ℓ₂ (releaseN ℓ₁ (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X)))) :=
    supports_acquireN (Finset.mem_coe.2 hℓ₂) (supports_releaseN (Finset.mem_coe.2 hℓ₂) hsup)
  have hop := validRuns_acquire_op (M := M) (Sp := Sp) hR₁ h₁ hℓ₁
  have outer : EquivR M sem Sp D (ar2 ℓ₁ ℓ₂ (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X))
      (acquireN ℓ₁ (releaseN ℓ₁ (Tree.ret x))) p :=
    ⟨LeR.node_runs hW hM hE hI hsem (sd := D) (fun π hπ _ => hsup₂ π hπ)
        (fun π hπ _ => hsup π hπ) (Finset.Subset.refl D) hop fun D' _ p' hD _ hm => by
          obtain rfl : p' = heldAt p ℓ₁ R₁ := hm
          exact (inner D' hD).1,
      LeR.node_runs hW hM hE hI hsem (sd := D) (fun π hπ _ => hsup π hπ)
        (fun π hπ _ => hsup₂ π hπ) (Finset.Subset.refl D) hop fun D' _ p' hD _ hm => by
          obtain rfl : p' = heldAt p ℓ₁ R₁ := hm
          exact (inner D' hD).2⟩
  have hret : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) p := safeD_retRev hx trivial
  exact outer.trans (EquivR.acquire_release_runs hW hE hsem (join_cell_erase h₁)
    (valid (safeD_acquire_release he₁ hR₁ (join_cell_erase h₁) hℓ₁ hret)) (valid hret))

end SSA.SC.Pool.LevelProofs
