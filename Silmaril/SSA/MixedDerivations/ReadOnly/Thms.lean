module

public import Silmaril.SSA.MixedDerivations.Run.Thms
import Silmaril.Proofs.SSA.MixedDerivations.ReadOnly

public section
namespace Silmaril.SSA.MixedDerivations
namespace Allocation
open _root_.SSA SSA.Nom SSA.RAV SSA.SepAlg SSA.Guarded.Ref Silmaril.SSA.MixedSafety
open Silmaril.SSA.MixedDerivations.Allocation
open scoped ProdAlg

local instance : SepAlg (LPart ℕ W threads.Fml) :=
  (inferInstance : NomSepAlg ℕ (LPart ℕ W threads.Fml)).toSepAlg

/-- A real allocation cannot preserve the entire input assertion.
This contradicts read-only invariant strengthening at an inhabited
input, even allowing fresh-name renaming at exit. -/
theorem invalid_strengthening (δ : Fx) :
    ¬ (relation threads actions app).ValidReg
      (((target.and original).star Assn.emp).seq δ) program ((pre.and original).star Assn.emp) :=
  Proofs.SSA.MixedDerivations.Allocation.invalid_strengthening δ

/-- `Compatible` can hold while a syntactically permitted effect
algebra misclassifies allocation as read-only. With this algebra
the full guarded rules derive an invalid typing. -/
theorem read_only_counterexample (μ : Mode) :
    ∃ E : CEffAlg threads, E.pred .ro (grade E) ∧
      CDer specs E laws (.reg μ (((target.and original).star Assn.emp).seq (E.fx (Γ := ctx) E.one))
        program ((pre.and original).star Assn.emp) (E.seq (grade E) E.one)) ∧
      ¬ ReadOrbit (moded compatible) E laws (fun _ _ => True) :=
  Proofs.SSA.MixedDerivations.Allocation.read_only_counterexample μ

end Allocation

end Silmaril.SSA.MixedDerivations
