module

public import Silmaril.Logic.Isabelle.Logics.LK0.FirstOrder.Defs
import Silmaril.Proofs.Logic.Isabelle.Logics.LK0.FirstOrder.Coding
import Silmaril.Proofs.Logic.Isabelle.Logics.LK0.FirstOrder.Soundness

public section

namespace Silmaril.Logic.Isabelle.Logics.LK0.FirstOrder

theorem number_injective : Function.Injective Judgment.number :=
  Silmaril.Proofs.Logic.Isabelle.Logics.LK0.FirstOrder.number_injective

@[expose] def code : Judgment ↪ ℕ := ⟨Judgment.number, number_injective⟩

theorem sound_descriptions : system.LocallySound valid :=
  Silmaril.Proofs.Logic.Isabelle.Logics.LK0.FirstOrder.sound_descriptions

theorem locallySound : system.LocallySound sat :=
  Silmaril.Proofs.Logic.Isabelle.Logics.LK0.FirstOrder.locallySound

theorem globalSound : system.LocallySound globalSat :=
  Silmaril.Proofs.Logic.Isabelle.Logics.LK0.FirstOrder.globalSound

end Silmaril.Logic.Isabelle.Logics.LK0.FirstOrder
