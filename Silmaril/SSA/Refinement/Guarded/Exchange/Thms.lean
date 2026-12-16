module

public import Silmaril.SSA.Refinement.Guarded.Exchange.Defs
import Silmaril.Proofs.SSA.Refinement.Guarded.Exchange

/-!
# The guarded calculus is strictly smaller on two valid lock programs

**Neel Krishnaswami**, *ssa-v2*, concurrent refinement §§4.3, 4.12 at
`865fa836e3bbe72b85a7368a80407a1c2f2f4c3c`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Interpreted

open _root_.SSA.Ref
open _root_.SSA.Interpreted.SC Nom SepAlg Refinement
open scoped Pointwise ProdAlg

namespace Ref.Guarded

open _root_.SSA.Std (sigD16)
open SC.Std (thr specs eff ax)

namespace Exchange

/-- Every tested precondition is inhabited on the same two keys. -/
theorem inhabited (x : ℚ) (hx : 0 < x) (hx' : x ≤ 1) :
    ((pre x hx hx').sat ((PUnit.unit, 1), 0)).Nonempty :=
  Proofs.inhabited x hx hx'

/-- The original calculus derives the two-half-share exchange. -/
theorem unguarded : CEq (specs ℕ) (eff ℕ) (ax ℕ) true halves :=
  Proofs.unguarded

/-- A joint stuck endpoint refutes five-observation soundness of the
unrestricted calculus even with the standard heap and its own axioms. -/
theorem fails : ¬ halves.Holds ((Standard.conditions ℕ).outer (thr ℕ)) :=
  Proofs.fails

/-- No sequence of other guarded rewrites can recover the bad exchange. -/
theorem rejected : ¬ Equation (specs ℕ) (eff ℕ) (ax ℕ) halves :=
  fun h => fails (Standard.sound ℕ h)

/-- The repaired calculus derives exchange with a single whole lock. -/
theorem guarded : Equation (specs ℕ) (eff ℕ) (ax ℕ) full :=
  Proofs.guarded

end Exchange

end Ref.Guarded

end SSA.Interpreted
