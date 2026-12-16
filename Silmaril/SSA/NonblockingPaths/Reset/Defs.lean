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
open Silmaril.SSA.PoolBisimCounter (result)

abbrev sig : ActSig := ⟨Unit, fun _ => Unit, fun _ => Unit⟩

def reset : sig.Act := ⟨(), ()⟩

/-- Return unit with the whole state reset to zero, making no names. -/
def machine : Machine ℤ sig ℕ where
  step _ _ := some {result 0}

/-- A new variant can also leave the whole state unchanged. -/
def mayReset : Machine ℤ sig ℕ where
  step _ w := some {result 0, result w}

end SSA.NonblockingPaths.Reset
