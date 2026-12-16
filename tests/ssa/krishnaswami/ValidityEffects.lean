module

import Silmaril.SSA.KrishnaswamiValidity.SC.Thms
import Silmaril.SSA.KrishnaswamiValidity.RA.Thms

/-! Silmaril clients of Neel Krishnaswami's B2′ and soundness theorems at `6e048a65`. -/

open SSA Nom SepAlg
open scoped ProdAlg

namespace SSA.Std

variable (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸]

-- These are two separate premises of the generator theorem.
example : SC.Graded.EffGens (Ref.EffSemD16.std equivariantD16 noInventD16 Heap.w1 localActD16)
    (specsD16 𝔸) (SC.Std.Graded.eff 𝔸) :=
  SC.Graded.EffGens.std equivariantD16 noInventD16 Heap.w1 localActD16 specs_validD16
    (Graded.eff 𝔸) (Graded.eff_actValid 𝔸)

-- The same machine and valid specifications admit a different, invalid classification.
example : ¬ ∃ b : Ref.CEffAlg9BA (thrD16 𝔸), b.graded = Graded.unitActions 𝔸 :=
  fun h => Graded.unitActions_not_actValid 𝔸 ((Ref.Graded.CEffAlg.exists_bundle_iff _).1 h)

-- The original standard algebra is recovered by reduction.
example : (Graded.eff 𝔸).bundle (Graded.eff_actValid 𝔸) = eff9BA 𝔸 := rfl

-- Use the total typing of the standard fork/join example on the RA machine.
example :
    (RAV.overT 𝔸).PoolTripleTotalV
      (St.init (SSA.Tree.forget ((prog19BA (𝔸 := 𝔸)).den (PUnit.unit : (modelD16 𝔸).env []))))
      ((RAV.overT 𝔸).upPre {emp})
      (RAV.plusR ((RAV.overT 𝔸).upQ (fun _ => Ref.exitPostTD16 post1D16) ∅)) :=
  RAV.Graded.run_tripleTotal_std (Graded.eff_actValid 𝔸)
    (fun h => h.1 rfl) (fun h => h.2 rfl) (Graded.prog1_der (Ax := fun _ _ _ _ => False) .tot)
    fun _ hh => by obtain rfl := hh; exact ⟨rfl, rfl⟩

end SSA.Std
