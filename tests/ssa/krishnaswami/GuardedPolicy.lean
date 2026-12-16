module

import Silmaril.SSA.KrishnaswamiGuarded.Compatibility.Thms
import Silmaril.SSA.KrishnaswamiGuarded.RA.Atomic.GhostStage.Thms

/-! Install Neel Krishnaswami's cell-erasure condition as an observation policy. -/

namespace SSA

open Nom SepAlg RAV.Atomic
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig}
  {CellFamily : Type} [Nominal 𝔸 CellFamily]
  (I : Interpreted.Ref.Interpretation 𝔸 S (StW 𝔸 CellFamily))
  (A : S.Ty) (P : Fam 𝔸 (Ref.TyDen I.base A) (StW 𝔸 CellFamily))

example : (I.withObservable (fun _ => NoCell)).Observable A P ↔
    ∀ x w, w ∈ P.sat x → (w.1, emp) ∈ P.sat x := Iff.rfl

example : (I.withObservable (fun _ => NoCell)).forgetObservable = I :=
  I.forgetObservable_withObservable _

end SSA
