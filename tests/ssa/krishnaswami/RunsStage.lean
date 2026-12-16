module

import Silmaril.SSA.KrishnaswamiRuns.RA.Atomic.RelabelRuns.Thms
import Silmaril.SSA.KrishnaswamiValidity.Std.Example.Thms

/-! Instantiate Neel Krishnaswami’s TR2 total theorem on the erased fork/join example. -/

open SSA Nom SepAlg
open scoped ProdAlg

namespace SSA.Std

variable (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸]

example :
    RAV.RPoolTripleTotalV (RAV.Atomic.machG 𝔸)
      (St.init (RAV.Atomic.inStageG ((prog19BA (𝔸 := 𝔸)).er.den (thrD16 𝔸)
        ((modelD16 𝔸).cenv .nil (PUnit.unit : (modelD16 𝔸).env [])))))
      ((RAV.overT 𝔸).upPre {emp})
      (RAV.plusR ((RAV.overT 𝔸).upQ (fun _ => Ref.exitPostTD16 post1D16) ∅)) :=
  RAV.run_tripleTotal_er_stage (Graded.eff_actValid 𝔸)
    (fun h => h.1 rfl) (fun h => h.2 rfl) (Graded.prog1_der (Ax := fun _ _ _ _ => False) .tot)
    fun _ hh => by obtain rfl := hh; exact ⟨rfl, rfl⟩

end SSA.Std
