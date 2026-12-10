module

public import Silmaril.Logic.Isabelle.Logics.ILL.Substitution.Defs

public section

namespace Silmaril.Proofs.Logic.Isabelle.Logics.ILL

open Silmaril.Logic.Isabelle.Logics.ILL

theorem map_step (σ : Substitution) {r js j} (h : Step r js j) :
    Step r (js.map σ.judgment) (σ.judgment j) := by
  cases h <;>
    simp only [Substitution.judgment, Substitution.form, List.map_cons, List.map_nil, List.map_append] <;>
    constructor

end Silmaril.Proofs.Logic.Isabelle.Logics.ILL
