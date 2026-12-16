module

public import Silmaril.SSA.NonblockingPaths.Op.Defs
public import Silmaril.SSA.PoolBisimCounter.Defs

/-!
# Neel Krishnaswami's reset on additive natural numbers

The counterexample in `Thread/PsiOp` uses a single action. Reuse
Silmaril's discrete additive resources with integer names.
-/

@[expose] public section

namespace SSA.NonblockingPaths.Reset

open scoped Silmaril.SSA.PoolBisimCounter

abbrev sig : ActSig := ⟨Unit, fun _ => Unit, fun _ => Unit⟩

def reset : sig.Act := ⟨(), ()⟩

/-- Return unit with the whole state reset to zero, making no names. -/
def machine : Machine ℤ sig ℕ where
  step _ _ := some {Silmaril.SSA.PoolBisimCounter.result 0}

end SSA.NonblockingPaths.Reset
