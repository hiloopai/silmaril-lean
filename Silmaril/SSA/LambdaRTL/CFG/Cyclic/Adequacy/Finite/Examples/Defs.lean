module

public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Examples.Defs
public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Finite.Powerset.Defs

/-! # An unbounded family of returns in a single nondeterministic model -/

@[expose] public section
namespace Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Examples

/-- Return zero to stop, or increment the register and go around again. -/
def choose : Model Unit SetM Nat where
  unit := 0
  pair := Nat.pair
  unpair n := pure (Nat.unpair n)
  inl := id
  inr := Nat.succ
  split
    | 0 => pure (.inl 0)
    | n + 1 => pure (.inr (n + 1))
  app _ n := ({0, n + 1} : Set Nat)
  abort _ := (∅ : Set Nat)

def choices : Comparison.PairModel Unit SetM Nat :=
  ⟨choose, ⟨fun x y => congrArg pure (Nat.unpair_pair x y)⟩⟩

/-- The left branch preserves register 0. The right branch overwrites it. -/
def again : Body Nat Bool Unit :=
  .term (.case (.app () (.var 0)) 1 (.br true (.var 0)) 0 (.br false (.var 0)))

def enumerate : CFG Nat Bool Unit := ⟨again, [(false, ⟨0, again⟩)]⟩

end Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Examples
