module

public import Silmaril.Calculi.ForspElgot.Defs
public import Silmaril.Semantics.ElgotMonads.Thms

/-! # The powerset interpretation -/

@[expose] public section
namespace Silmaril.Calculi.ForspElgot

open Forsp

/-- Regard an arbitrary operational primitive relation as a set of replies.
No totality, determinism, decidability or finiteness assumption is needed. -/
def relational {S D P W : Type} (spec : PrimSpec S D P W) :
    HandlerM SetM S D P (Env S D P) (Stack S D P) W :=
  fun p st => {a | spec p st a}

end Silmaril.Calculi.ForspElgot
