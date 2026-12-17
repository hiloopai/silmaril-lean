module

public import Silmaril.SSA.KrishnaswamiTotalClosures.Thread.PoolTotBelow.Thms
public import Silmaril.SSA.KrishnaswamiPoolTotLevels.Thread.PoolTotLevels.Thms
public import Silmaril.SSA.KrishnaswamiTotalRuns.Thread.PoolAdequacyTot.Thms
import Silmaril.Proofs.SSA.KrishnaswamiTotalRoutine.Thread.PoolTotBelowLaws

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolTotBelowLaws.lean
   Revision 1d6c8bd434038c55485d537832a945dc6a7d673c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.SC.Pool

open _root_.SSA.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
  {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

/-- R3. A closed tree below a total witness at each admitted initial world
has the framed total scheduler triple. The witness may depend on the world. -/
theorem TotBelow.run_tripleTotal [Nonempty Fml] (hE : M.Equivariant) (hI : M.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hnb : ∀ a w, M.step a w ≠ some ∅) {lvl : Fml → ℕ}
    {𝒬 : Set (X × Part 𝔸 W Fml)} {s𝒬 : Finset 𝔸} (h𝒬 : Supports (↑s𝒬 : Set 𝔸) 𝒬)
    {Pre : Set W}
    (H : ∀ h ∈ Pre, ∃ D, supp h ⊆ D ∧
      TotBelow M sem lvl (retPost True 𝒬) D c ((h, emp) : Part 𝔸 W Fml) ⊤ ∅) :
    M.withSched.TripleTotal (run (St.init (Tree.forget c))) Pre (Machine.plus 𝒬) :=
  TotalRoutineProofs.TotBelow.run_tripleTotal hE hI hW1 hnb h𝒬 H

/-- R4. The two-lock tree lies below a total return at every ceiling and
lockset for the universal post. Nondecreasing lock levels preclude threadwise
total safety for any posts or reservation. -/
theorem totBelow_ar2 {lvl : Fml → ℕ} {ℓ₁ ℓ₂ : 𝔸} {R₁ R₂ : Fml} (hW : NomSepAlg.W1 𝔸 W)
    (hM : ∀ a, M.PersAct a) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {x : X} (h₁ : p.2.2.1.val ℓ₁ = some (LCell.full false R₁))
    (h₂ : p.2.2.1.val ℓ₂ = some (LCell.full false R₂)) (hne : ℓ₁ ≠ ℓ₂)
    (he₁ : emp ∈ sem R₁) (hR₁ : ∀ q ∈ sem R₁, q = emp)
    (he₂ : emp ∈ sem R₂) (hR₂ : ∀ q ∈ sem R₂, q = emp) (hℓ₁ : ℓ₁ ∈ D) (hℓ₂ : ℓ₂ ∈ D)
    (hx : Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X))
    (hl : lvl R₁ ≤ lvl R₂) :
    (∀ (m : WithTop ℕ) (O : Finset ℕ), TotBelow M sem lvl (fun _ _ => Set.univ) D
        (ar2 ℓ₁ ℓ₂ (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X)) p m O) ∧
      ∀ (Q : PostT 𝔸 W Fml X) (SpT : PostP 𝔸 W Fml) (D' : Finset 𝔸) (m : WithTop ℕ)
        (O : Finset ℕ), ¬ M.SafeDTotRev True sem lvl Q SpT D'
          (ar2 ℓ₁ ℓ₂ (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X)) p m O := by
  obtain ⟨heq, hret, hnot⟩ := equivR_not_safeDTot (Sp := fun _ => ∅) hW hM hE hI hsem h₁ h₂
    hne he₁ hR₁ he₂ hR₂ hℓ₁ hℓ₂ hx hl
  exact ⟨fun m O => ⟨D, Tree.ret x, subset_rfl, heq.1, hret _ m O⟩, hnot⟩

end SSA.SC.Pool
