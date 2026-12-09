module

public import Silmaril.SSA.Isotope.Institution.Observational.Thms

@[expose] public section

namespace Silmaril.Isotope.Institution.Observational

universe u v a s

/-- Keep the environment and carriers and pull back all three primitive relations. -/
abbrev Model.relabelReduct {Φ : Type u} {Ψ : Type v} {n : Nat}
    (M : Model.{v,a,s} Ψ n) (f : Φ → Ψ) : Model.{u,a,s} Φ n where
  α := M.α
  σ := M.σ
  bound := M.bound
  instr := M.instr ∘ f
  faults := M.faults ∘ f
  prim := M.prim ∘ f

end Silmaril.Isotope.Institution.Observational
