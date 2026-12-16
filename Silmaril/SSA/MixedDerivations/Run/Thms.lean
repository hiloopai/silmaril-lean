module

public import Silmaril.SSA.MixedDerivations.Program.Thms
import Silmaril.Proofs.SSA.MixedDerivations.Run

public section
namespace Silmaril.SSA.MixedDerivations
namespace Allocation
open _root_.SSA SSA.Nom SSA.RAV SSA.SepAlg SSA.Guarded.Ref Silmaril.SSA.MixedSafety
open Silmaril.SSA.MixedDerivations.Allocation
open scoped ProdAlg

/-- A successful physical run from the same input as `good`.
The allocation uses timestamp one. Observe does not change the
resulting view or memory. The returned name avoids any finite set. -/
theorem exits (d : ℕ) (v : Val ℕ) (avoid : Finset ℕ) :
    ∃ l : ℕ, l ∉ avoid ∧ l ≠ d ∧
      RPoolExitsV (pool ℕ Unit interp.ty)
        (start threads actions replies (program.den (inputs d v)), Views.init (view d v))
        (owned d v).1.1 {l} l ((view d v).set l 1)
        (wr (owned d v).1.1 l 1 Nat.zero_lt_one v (view d v)) :=
  Proofs.SSA.MixedDerivations.Allocation.exits d v avoid

end Allocation

end Silmaril.SSA.MixedDerivations
