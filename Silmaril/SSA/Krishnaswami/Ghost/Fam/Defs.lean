module

public import Silmaril.SSA.Krishnaswami.Run.BehaveIter.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Ghost.Fam.Action

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ghost/Fam.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Families of sets of states

`Fam 𝔸 A W` is a finitely supported family `𝓟 : A → Pow(W)`: the argument of a ghost operation
(lab-assertions-theory.md 3.1).  The permutations act by `(π · 𝓟)(a) = π · 𝓟(π⁻¹ · a)`, and `Fam 𝔸 A W` is a
nominal set.

Also `supp_smul`: `supp (π · x) = π (supp x)`.
-/

@[expose] public section

universe u

namespace SSA

open Nom

open scoped Pointwise

/-- A finitely supported family of sets of states, indexed by `A`. -/
@[ext]
structure Fam (𝔸 : Type*) (A W : Type*) [MulAction (FinPerm 𝔸) A] [MulAction (FinPerm 𝔸) W] where
  /-- the set at an index -/
  sat : A → Set W
  /-- finitely many names support it -/
  fs : ∃ s : Finset 𝔸, FunSupports (↑s : Set 𝔸) sat

namespace Fam

variable {𝔸 : Type*} {A W : Type*} [MulAction (FinPerm 𝔸) A] [MulAction (FinPerm 𝔸) W]

instance : SMul (FinPerm 𝔸) (Fam 𝔸 A W) where
  smul π 𝓟 :=
    { sat := fun a => π • 𝓟.sat (π⁻¹ • a)
      fs := by exact proof_action_fs π 𝓟.sat 𝓟.fs }

theorem smul_sat (π : FinPerm 𝔸) (𝓟 : Fam 𝔸 A W) (a : A) :
    (π • 𝓟).sat a = π • 𝓟.sat (π⁻¹ • a) := rfl

instance : MulAction (FinPerm 𝔸) (Fam 𝔸 A W) where
  one_smul 𝓟 := by
    ext a : 2
    simp [smul_sat]
  mul_smul π σ 𝓟 := by
    ext a : 2
    simp [smul_sat, mul_smul]

instance : Nominal 𝔸 (Fam 𝔸 A W) where
  exists_supports 𝓟 := by
    refine 𝓟.fs.imp fun s hs π hπ => ?_
    ext a : 2
    rw [smul_sat, hs π hπ, smul_inv_smul]

theorem mem_smul_sat {π : FinPerm 𝔸} {𝓟 : Fam 𝔸 A W} {a : A} {p : W} :
    π • p ∈ (π • 𝓟).sat (π • a) ↔ p ∈ 𝓟.sat a := by
  rw [smul_sat, inv_smul_smul, Set.smul_mem_smul_set_iff]

end Fam

end SSA
