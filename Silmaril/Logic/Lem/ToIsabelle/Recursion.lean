module

public import Silmaril.Logic.Lem.Recursion.Targets.Thms

@[expose] public section

/-! # Recursive groups as closed equations in the Isabelle/HOL family -/

namespace Silmaril.Logic.Lem.ToIsabelle

open Core Recursion

variable {T : TypeModel} {n k : Nat} {F : Fragment} {S : Recursion.Signature n k}
  (g : Group F S) (N : Model (F.sum S.fragment))

/-- In the common family this is literally the comparison of the two
compiled terms, with the pattern variables bound in Pure. -/
theorem clause_translation (i : Fin k) (c : Clause F S (S.dom i) (S.cod i)) :
    (c.isabelleEquation i).toAssertion = comparison (c.lhs i) c.body.lower := rfl

/-- With the auxiliary builtins fixed, totality at every pointed
instantiation gives existence and uniqueness over the old model. -/
theorem recursive_extension (M : Model F) (h : ∀ δ, g.Total M δ) :
    N = g.extend M h ↔ N.reduct Hom.left = M ∧
      ∀ e ∈ g.isabelleEquations, e.holds (expand ⟨T, N.sum builtinModel⟩) :=
  ⟨fun e => e.symm ▸ ⟨rfl, (g.isabelle_iff _).mpr (g.extend_valid M h)⟩,
    fun ⟨old, hv⟩ => g.extend_unique N M h old ((g.isabelle_iff N).mp hv)⟩

end Silmaril.Logic.Lem.ToIsabelle
