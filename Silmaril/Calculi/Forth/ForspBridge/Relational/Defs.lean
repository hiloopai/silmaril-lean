module

public import Silmaril.Calculi.Forth.ForspBridge.Defs
public import Silmaril.Calculi.Forth.Denotation.Relational.Defs
public import Silmaril.Calculi.Forsp.Spec

/-! # An operational primitive relation for the compiled machine -/

@[expose] public section
namespace Silmaril.Calculi.Forth.ForspBridge
open scoped Elgot.Nondet

/-- Administrative requests have a single reply. Each user request
admits exactly the image of the allowed Forth replies. -/
def liftSpec {A N P W : Type} (T : Embedding.Target A N P) (spec : Effects.PrimSpec A P W) :
    Forsp.PrimSpec (Embedding.Symbol N) A (Embedding.Op P) W :=
  fun p st a => a ∈ₘ forward T (Denotation.relational spec) p st

end Silmaril.Calculi.Forth.ForspBridge
