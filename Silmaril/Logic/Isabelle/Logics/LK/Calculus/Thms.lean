module

public import Silmaril.Logic.Isabelle.Logics.LK.Calculus.Defs
import Silmaril.Proofs.Logic.Isabelle.Logics.LK.Calculus.Soundness

public section

namespace Silmaril.Logic.Isabelle.Logics.LK

theorem sound_descriptions : system.LocallySound LK0.FirstOrder.valid :=
  Silmaril.Proofs.Logic.Isabelle.Logics.LK.sound_descriptions

theorem locallySound : system.LocallySound sat :=
  fun M => sound_descriptions (LK0.DescriptionModel.fixed M)

theorem of_lk0 {γ : List Judgment} {j : Judgment} (h : LK0.FirstOrder.system.derives γ j) :
    system.derives γ j := by
  simpa [inclusion] using inclusion.derives h

end Silmaril.Logic.Isabelle.Logics.LK
