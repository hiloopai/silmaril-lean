module

public import Silmaril.SSA.KrishnaswamiPoolTotLevels.Thread.PoolTotLevels.Defs
import Silmaril.Proofs.SSA.KrishnaswamiPoolTotLevels.Thread.PoolTotLevels

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolTotLevels.lean
   Revision 95e9c8ce9ffb4a0ef2b90529e09df2e79f50fad2. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.SC.Pool

open _root_.SSA.Pool
open Nom SepAlg Machine
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
  {p : Part 𝔸 W Fml} {lvl : Fml → ℕ} {ℓ₁ ℓ₂ : 𝔸} {R₁ R₂ : Fml}

/-- Two consecutive acquisitions in nondecreasing level order admit no total triple.
Only the first formula must admit the empty part. The continuation is arbitrary. -/
theorem not_safeDTot_acquire_acquire {Q : PostT 𝔸 W Fml X} {SpT : PostP 𝔸 W Fml}
    {m : WithTop ℕ} {O : Finset ℕ} {r : Tree (thrSigF 𝔸 Fml S).R X}
    (h₁ : p.2.2.1.val ℓ₁ = some (LCell.full false R₁))
    (h₂ : p.2.2.1.val ℓ₂ = some (LCell.full false R₂)) (hne : ℓ₁ ≠ ℓ₂)
    (he₁ : emp ∈ sem R₁) (hl : lvl R₁ ≤ lvl R₂) :
    ¬ M.SafeDTotRev True sem lvl Q SpT D (acquireN ℓ₁ (acquireN ℓ₂ r)) p m O :=
  LevelProofs.not_safeDTot_acquire_acquire h₁ h₂ hne he₁ hl

/-- If every satisfying part is empty, the formula is precise. -/
theorem precise_of_emp {R : Fml} (hR : ∀ q ∈ sem R, q = emp) : Precise sem R :=
  LevelProofs.precise_of_emp hR

/-- Taking and releasing a known whole lock with an empty invariant preserves
partial safety of the continuation at the original part. -/
theorem safeD_acquire_release {ℓ : 𝔸} {R : Fml} {r : Tree (thrSigF 𝔸 Fml S).R X}
    {p₀ : Part 𝔸 W Fml} (he : emp ∈ sem R) (hR : ∀ q ∈ sem R, q = emp)
    (hfull : Join p₀ (cell W ℓ (LCell.full false R)) p) (hℓ : ℓ ∈ D)
    (hr : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D r p) :
    M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D (acquireN ℓ (releaseN ℓ r)) p :=
  LevelProofs.safeD_acquire_release he hR hfull hℓ hr

/-- Partial safety of releasing a held whole lock and returning a supported result. -/
theorem safeD_release_ret {ℓ : 𝔸} {R : Fml} {x : X} {p₀ : Part 𝔸 W Fml} (he : emp ∈ sem R)
    (hR : ∀ q ∈ sem R, q = emp) (hheld : Join p₀ (cell W ℓ (LCell.full true R)) p) (hℓ : ℓ ∈ D)
    (hx : Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X)) :
    M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D
      (releaseN ℓ (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X)) p :=
  LevelProofs.safeD_release_ret he hR hheld hℓ hx

/-- The acquisition is valid on runs with the exact held part as its return post.
This implication about the result does not require an inhabitant of the invariant. -/
theorem validRuns_acquire_op {ℓ : 𝔸} {R : Fml} (hR : ∀ q ∈ sem R, q = emp)
    (h : p.2.2.1.val ℓ = some (LCell.full false R)) (hℓ : ℓ ∈ D) :
    ValidRuns M sem (fun _ => {e | e.2 = heldAt p ℓ R}) Sp D
      (Tree.op (⟨.inr .acquire, ℓ⟩ : (thrSigF 𝔸 Fml S).Act)) p :=
  LevelProofs.validRuns_acquire_op hR h hℓ

/-- Cancel the inner pair under the first acquisition and then the outer pair.
The equation on runs has no level or total-safety premise. -/
theorem EquivR.acquire_acquire_release_release (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {x : X} (h₁ : p.2.2.1.val ℓ₁ = some (LCell.full false R₁))
    (h₂ : p.2.2.1.val ℓ₂ = some (LCell.full false R₂)) (hne : ℓ₁ ≠ ℓ₂)
    (he₁ : emp ∈ sem R₁) (hR₁ : ∀ q ∈ sem R₁, q = emp)
    (he₂ : emp ∈ sem R₂) (hR₂ : ∀ q ∈ sem R₂, q = emp) (hℓ₁ : ℓ₁ ∈ D) (hℓ₂ : ℓ₂ ∈ D)
    (hx : Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X)) :
    EquivR M sem Sp D (ar2 ℓ₁ ℓ₂ (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X)) (Tree.ret x) p :=
  LevelProofs.EquivR.acquire_acquire_release_release hW hM hE hI hsem
    h₁ h₂ hne he₁ hR₁ he₂ hR₂ hℓ₁ hℓ₂ hx

/-- X4 of `notes/concurrent/total-runs.md`. The right side is totally safe for
the universal return post at `D`. The equal-on-runs left side fails for every
return post and every reservation. Both clauses quantify over all stop posts,
level bounds and locksets. -/
theorem equivR_not_safeDTot (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {x : X} (h₁ : p.2.2.1.val ℓ₁ = some (LCell.full false R₁))
    (h₂ : p.2.2.1.val ℓ₂ = some (LCell.full false R₂)) (hne : ℓ₁ ≠ ℓ₂)
    (he₁ : emp ∈ sem R₁) (hR₁ : ∀ q ∈ sem R₁, q = emp)
    (he₂ : emp ∈ sem R₂) (hR₂ : ∀ q ∈ sem R₂, q = emp) (hℓ₁ : ℓ₁ ∈ D) (hℓ₂ : ℓ₂ ∈ D)
    (hx : Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X))
    (hl : lvl R₁ ≤ lvl R₂) :
    EquivR M sem Sp D (ar2 ℓ₁ ℓ₂ (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X)) (Tree.ret x) p ∧
      (∀ (SpT : PostP 𝔸 W Fml) (m : WithTop ℕ) (O : Finset ℕ),
        M.SafeDTotRev True sem lvl (fun _ _ => Set.univ) SpT D
          (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) p m O) ∧
      ∀ (Q : PostT 𝔸 W Fml X) (SpT : PostP 𝔸 W Fml) (D' : Finset 𝔸) (m : WithTop ℕ)
        (O : Finset ℕ), ¬ M.SafeDTotRev True sem lvl Q SpT D'
          (ar2 ℓ₁ ℓ₂ (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X)) p m O :=
  ⟨EquivR.acquire_acquire_release_release hW hM hE hI hsem h₁ h₂ hne he₁ hR₁ he₂ hR₂ hℓ₁ hℓ₂ hx,
    fun _ _ _ => safeDTot_retRev hx trivial,
    fun _ _ _ _ _ => not_safeDTot_acquire_acquire h₁ h₂ hne he₁ hl⟩

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- Overwrite two distinct lock entries in any part without changing its base world. -/
theorem exists_two_cells (p₀ : Part 𝔸 W Fml) (R₁ R₂ : Fml) (hne : ℓ₁ ≠ ℓ₂) :
    ∃ p : Part 𝔸 W Fml, p.1 = p₀.1 ∧ p.2.2.1.val ℓ₁ = some (LCell.full false R₁) ∧
      p.2.2.1.val ℓ₂ = some (LCell.full false R₂) :=
  ⟨(p₀.1, p₀.2.1,
      (p₀.2.2.1.insert ℓ₁ (LCell.full false R₁)).insert ℓ₂ (LCell.full false R₂), p₀.2.2.2),
    rfl, (FMap.val_insert_of_ne _ hne _).trans (FMap.val_insert_self _ _ _),
    FMap.val_insert_self _ _ _⟩

end SSA.SC.Pool
