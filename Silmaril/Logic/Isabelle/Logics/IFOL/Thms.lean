module

public import Silmaril.Logic.Isabelle.Logics.IFOL.Defs
public import Silmaril.Logic.Isabelle.Logics.FOL.Thms
import Silmaril.Proofs.Logic.Isabelle.Logics.IFOL.Basic

/-! # Quantifier order distinguishes two equality sequents -/

@[expose] public section

namespace Silmaril.Logic.Isabelle.Logics.IFOL

universe u

theorem locallySound : system.LocallySound FOL.Seq.ValidIn.{u} :=
  fun M r ps j h => FOL.locallySound M r ps j h.2

theorem all_ex_eq : IFOL.system.derives [] ⟨0, [], .all (.ex (.eq (.var 1) (.var 0)))⟩ :=
  Proofs.Logic.Isabelle.Logics.IFOL.all_ex_eq

theorem not_ex_all_eq : ¬ FOL.system.derives [] ⟨0, [], .ex (.all (.eq (.var 1) (.var 0)))⟩ :=
  Proofs.Logic.Isabelle.Logics.IFOL.not_ex_all_eq

end Silmaril.Logic.Isabelle.Logics.IFOL
