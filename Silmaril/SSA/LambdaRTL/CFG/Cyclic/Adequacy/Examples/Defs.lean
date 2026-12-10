module

public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.Fuel.Defs
public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.Comparison.Defs
public import Mathlib.Data.Nat.Pairing

/-! # A counted self-loop and a write that is invisible at the exit -/

@[expose] public section
namespace Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Examples

/-- The primitive increments. A positive discriminant carries its predecessor. -/
def counter : Model Unit Option Nat where
  unit := 0
  pair := Nat.pair
  unpair n := some (Nat.unpair n)
  inl := id
  inr := Nat.succ
  split
    | 0 => some (.inl 0)
    | n + 1 => some (.inr n)
  app _ n := some (n + 1)
  abort _ := none

def partialCounter : Comparison.PairModel Unit Part Nat :=
  ⟨toPartModel counter, ⟨fun x y => congrArg Part.some (Nat.unpair_pair x y)⟩⟩

/-- Each visit to label zero increments register 1. Register 0 supplies
the next argument. Label 1 is an exit. -/
def counted : CFG Nat Nat Unit :=
  ⟨.term (.br 0 (.var 0)),
    [(0, ⟨0, .let1 1 (.app () (.var 1)) <|
      .term (.case (.val (.var 0)) 0 (.br 1 (.var 1)) 0 (.br 0 (.var 0)))⟩)]⟩

def input (n : Nat) : Nat → Nat := fun x => if x = 0 then n else 0

/-- Observable exit and the final value of the countdown register. -/
def test (n fuel : Nat) : Option ((Nat × Nat) × Nat) :=
  (fun t => (obs t, t.2.2 0)) <$> runFuel counter counted fuel (input n)

def keep : CFG Nat Nat Unit := ⟨.term (.br 1 .unit), []⟩

def clear : CFG Nat Nat Unit := ⟨.let1 0 (.val .unit) keep.entry, []⟩

end Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Examples
