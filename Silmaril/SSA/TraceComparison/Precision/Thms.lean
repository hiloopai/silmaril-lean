module

public import Silmaril.SSA.TraceComparison.Precision.Defs
import Silmaril.Proofs.SSA.TraceComparison.Precision

/-! New proofs for **Neel Krishnaswami**'s *ssa-v2*, (G5).
The pinned `SafeD` rule can choose a release split. Typed equality
must test *every* split. These results use the original semantics.
-/

public section

universe u

namespace SSA

open Nom SepAlg
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [Nominal 𝔸 X]

namespace Machine

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {p : Part 𝔸 W Fml} {k : ThrKind.{u}} {v : ThrKind.ArgF 𝔸 Fml k}
  {κ κ' : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X}

/-- At matching thread heads, Neel's node rule for typed equality is
necessary as well as sufficient. No precision assumption is needed. -/
theorem TEq.thr_iff :
    M.TEq sem Q Sp D (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ)
      (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ') p ↔
    supp p ⊆ D ∧
      M.SafeD sem Q Sp D (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) p ∧
      M.SafeD sem Q Sp D (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ') p ∧
      ∀ G, D ⊆ G → NodeRel sem (M.TEq sem) Q Sp G k v κ κ' p :=
  ⟨fun h => ⟨h.unfold.part, h.unfold.safe, h.unfold.safe', TraceProofs.nodeRel h⟩,
    fun ⟨hp, hs, hs', hk⟩ => TEq.thr hp hs hs' hk⟩

end Machine

namespace ReleaseTest

/-- The interpretation satisfies the formula-side premise of `TEq.refl`. -/
theorem sem_locksPrecise (φ : Fml) (p : Part 𝔸 W Fml) (hp : p ∈ sem φ) :
    LocksPrecise sem p := by
  intro ℓ c h
  rw [show p.2.2.1 = FMap.empty from hp] at h
  cases h

/-- The owned lock fails the part-side premise of `TEq.refl`. -/
theorem imprecise (i ℓ : 𝔸) (φ : Fml) : ¬ LocksPrecise sem (owns W i ℓ φ true) :=
  Proofs.imprecise i ℓ φ

/-- A totally safe release need not be reflexive in pinned typed equality.
Giving up the handle satisfies the post. Giving up nothing leaves the
handle behind. Both choices satisfy the formula, even on a local machine. -/
theorem not_reflexive (M : Machine 𝔸 S W) (x : X) (i ℓ : 𝔸) (φ : Fml) (lvl : Fml → ℕ) :
    let p := owns W i ℓ φ true
    let D : Finset 𝔸 := insert ℓ (supp x ∪ supp p)
    let c := releaseRet Fml S ℓ x
    M.SafeD sem post (fun _ => ∅) D c p ∧
      M.SafeDTot True sem lvl (fun O D => {y | O = ∅ ∧ y ∈ post D}) (fun _ _ => ∅)
        D c p ⊤ {lvl φ} ∧ ¬ M.TEq sem post (fun _ => ∅) D c c p :=
  Proofs.not_reflexive M x i ℓ φ lvl

end ReleaseTest
end SSA
