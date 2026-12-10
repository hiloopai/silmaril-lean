module

public import Silmaril.Calculi.ForspITree.Observe
public import Mathlib.Logic.Small.Basic
import Silmaril.Proofs.Calculi.ForspITree.Small

/-! # The unbounded request semantics of Forsp -/

public section
namespace Silmaril.Calculi.ForspITree
open Forsp Elgot

variable {S D P W A : Type}

/-- Even though the library quantifies over reply types, every Forsp
request has the same small response type. This instance enables Elgot folds. -/
instance : Small.{0} (ITree.Tree (Event S D P W) A) := Proofs.smallTree

end Silmaril.Calculi.ForspITree
