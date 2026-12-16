module

public import Silmaril.SSA.KrishnaswamiRunSafety.RA.Atomic.GhostStage.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/GhostStage.lean
   Revision 1df3cb17934d33043540b19d20eeca6dc938c1b3. See docs/ssa/ssa-v2/krishnaswami-run-safety.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]

variable (semR : RSem 𝔸 (CMem 𝔸 Fam) Fml) (app : Fam → Val 𝔸 → Fml)

variable {semR app} {X : Type} [Nominal 𝔸 X]

omit [Infinite 𝔸] in
theorem proof_smul_liftW {A : Type} [MulAction (FinPerm 𝔸) A] (π : FinPerm 𝔸)
    (𝓟 : SSA.Fam 𝔸 A (Heap 𝔸)) : π • liftW Fam 𝓟 = liftW Fam (π • 𝓟) := by
  ext x w
  rw [SSA.Fam.smul_sat, Set.mem_smul_set_iff_inv_smul_mem]
  show (π⁻¹ • w).1 ∈ 𝓟.sat (π⁻¹ • x) ↔ w.1 ∈ (π • 𝓟).sat x
  rw [SSA.Fam.smul_sat, Set.mem_smul_set_iff_inv_smul_mem]
  rfl

end Atomic

end RAV

end SSA
