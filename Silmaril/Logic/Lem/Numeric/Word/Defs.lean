module

public import Silmaril.Logic.Lem.Numeric.Vector.Defs

/-! # Positional views of fixed-size Machine_word operations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Word

variable {w n d : Nat} {Γ : Core.Ctx n d}

/-- Bit zero is the least significant. Nominal `bit` and `bool` remain distinct. -/
def bits (x : BitVec w) (i : Fin w) : Bool := x.getLsbD i.val

/-- Machine_word.word_extract takes an inclusive high endpoint. Adapt it to
the vector primitive's start and *count*. No Size dictionary is synthesized. -/
def extract (lo hi : Nat) (ordered : lo ≤ hi) (inside : hi < w) :
    Core.Term Vector.fragment Γ (.arr (Vector.vec Vector.bit w) (Vector.vec Vector.bit (hi-lo+1))) :=
  Vector.sub Vector.bit w lo (hi-lo+1) (by omega)

end Silmaril.Logic.Lem.Numeric.Word
